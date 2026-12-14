module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceBlowup
public import IntegrableSystems.BHCC.GlobalO1LevelProp.Fw1CrossKill

/-!
# Master 4-Face Blowup Core & Engine at `k_up = 0` (`FourFaceK0Core.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!
Combines the modular polynomial nonvanishing lemmas in `FourFaceBlowup.lean` to prove
`fourFace_k0_core` and `fourFace_k0_engine` for all degrees `d ≤ 16`.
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

section FourFaceK0Core

variable {K : Type*} [Field K]

private lemma lagW3_eq_iff (a b : Fin 4) : lagW3 a = lagW3 b ↔ a = b := by revert a b; decide

private lemma weight_insertNth_true_eq' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private lemma succAbove_invK0 (r_kill : Fin 4) (s : Fin 3) :
    (if hlt : r_kill.succAbove s < r_kill then (⟨(r_kill.succAbove s).1, by omega⟩ : Fin 3)
      else ⟨(r_kill.succAbove s).1 - 1, by omega⟩) = s := by
  revert r_kill s; decide

private lemma degreeOf_pderiv_le {σ : Type*} [DecidableEq σ]
    (Q : MvPolynomial σ K) (i j : σ) :
    (pderiv i Q).degreeOf j ≤ Q.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hne : Q.coeff (d + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hd (by simp [h0])
  have hle := Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m j) (MvPolynomial.mem_support_iff.mpr hne)
  exact le_trans (by by_cases h : j = i <;> simp [h]) hle

private lemma mv_eq_of_eval_eq' [Infinite K] {n : ℕ} {p q : MvPolynomial (Fin n) K}
    (h : ∀ x : Fin n → K, eval x p = eval x q) : p = q :=
  sub_eq_zero.mp (by
    by_contra hne
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
    exact hx (by rw [map_sub, h x, sub_self]))

private lemma X_sub_C_ne_zero {n : ℕ} (i : Fin n) (c : K) :
    (X i - C c : MvPolynomial (Fin n) K) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (eval (Function.update (0 : Fin n → K) i (c + 1))) h0
  simp at h1

private lemma pderiv_eq_zero_of_degreeOf_zero {σ : Type*} [DecidableEq σ]
    {Q : MvPolynomial σ K} {i : σ} (h0 : Q.degreeOf i = 0) : pderiv i Q = 0 := by
  ext d; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  have hcoeff : Q.coeff (d + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hle := Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m i) (MvPolynomial.mem_support_iff.mpr hne)
    rw [← MvPolynomial.degreeOf_eq_sup, h0] at hle; simp at hle
  simp [hcoeff]

private lemma eval_topProfile_pderiv_lagW3_topA {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) =
      eval y (pderiv m (topA P x₀ x₁ x₂)) := by
  have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) y 1
  have g1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m))
    (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile
      split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  simp only [eval_topA, htp] at h1; linear_combination h1 - g1

private lemma fin4_eq_two_or_three {r : Fin 4} (h0 : r ≠ 0) (h1 : r ≠ 1) : r = 2 ∨ r = 3 := by
  revert r h0 h1; decide

private lemma fin4_ne_two_cases {m : Fin 4} (h : m ≠ 2) : m = 0 ∨ m = 1 ∨ m = 3 := by revert m h; decide
private lemma fin4_ne_three_cases {m : Fin 4} (h : m ≠ 3) : m = 0 ∨ m = 1 ∨ m = 2 := by revert m h; decide
private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide

private lemma succAbove_succ_zero (r : Fin 4) : r.succ.succAbove 0 = 0 := by revert r; decide

private lemma succAbove_succ_ne_zero (r m : Fin 4) (hm : m ≠ 0) :
    r.succ.succAbove m = (r.succAbove ⟨m.1 - 1, by omega⟩).succ := by revert r m hm; decide

def up0OfZK0 (isStage2 : Bool) (g : Fin 24 → K) (z : Fin 4 → K) : Vertex 4 → K := fun v ↦
  if Cube.weight v = 0 then g 1
  else if Cube.weight v = 1 then gE0K0 isStage2 g (lagW1Idx v)
  else if Cube.weight v = 2 then gWK0 g (lagW2Idx v)
  else if Cube.weight v = 3 then z (lagW3Idx v)
  else 0

noncomputable def upRSubK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (g : Fin 24 → K) (z0_val : K) : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
  if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth r_kill.succ true v, hv⟩
    if Cube.weight w5.1 = 0 then C (gX₀K0 g)
    else if Cube.weight w5.1 = 1 then C (gX₁K0 g)
    else if Cube.weight w5.1 = 2 then
      if w5.1 0 then C (gE0K0 isStage2 g (e0Idx5 w5)) else C (gX₂K0 g)
    else
      if w5.1 0 then C (gWK0 g (lagW2Idx (Fin.removeNth 0 w5.1)))
      else C (-eval g (αPolyK0 P isStage2 (u0Idx5 w5)) / eval g (βPolyK0 P isStage2 (u0Idx5 w5)))
  else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
    if h0' : lagW3Idx v = 0 then C z0_val
    else X (r_kill.succAbove ⟨(lagW3Idx v).1 - 1, by omega⟩)
  else 0

private lemma k0_multiaffine_taylor3 {A : MvPolynomial (Vertex 4) K} (hMA_A : IsMultiAffine A)
    (r_kill : Fin 4) (baseLT4 : Vertex 4 → K) (z0_star b0_1 b0_2 q4 : K) (δ0 δ1 δ2 : K) :
    let baseUp : K → K → K → Vertex 4 → K := fun y0 y1 y2 v ↦
      if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then baseLT4 v
      else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
        match lagW3Idx v with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => q4
      else 0
    let b0 := baseUp z0_star b0_1 b0_2
    eval (baseUp (z0_star + δ0) (b0_1 + δ1) (b0_2 + δ2)) A =
      (eval b0 A + eval b0 (pderiv (lagW3 1) A) * δ1 + eval b0 (pderiv (lagW3 2) A) * δ2 +
        eval b0 (pderiv (lagW3 1) (pderiv (lagW3 2) A)) * δ1 * δ2) +
      δ0 * (eval b0 (pderiv (lagW3 0) A) + eval b0 (pderiv (lagW3 0) (pderiv (lagW3 1) A)) * δ1 +
        eval b0 (pderiv (lagW3 0) (pderiv (lagW3 2) A)) * δ2 +
        eval b0 (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A))) * δ1 * δ2) := by
  intro baseUp b0
  have hupd (a b c : K) : baseUp a b c =
      Function.update (Function.update (Function.update b0 (lagW3 0) a) (lagW3 1) b) (lagW3 2) c := by
    funext v; unfold baseUp b0
    by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
    · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ by
        rw [hm, weight_insertNth_true_eq', weight_lagW3_eq] at hv; omega
      simp [hv, b0, baseUp, Function.update_of_ne (hne _)]
    · by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
      · have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
        have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
        rcases fin4_cases (lagW3Idx v) with hm | hm | hm | hm
        · have hv0 : v = lagW3 0 := by rw [hveq, hm]
          subst hv0; simp [hv, h4, b0, baseUp, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
        · have hv1 : v = lagW3 1 := by rw [hveq, hm]
          subst hv1; simp [hv, h4, b0, baseUp, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
        · have hv2 : v = lagW3 2 := by rw [hveq, hm]
          subst hv2; simp [hv, h4, b0, baseUp, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
        · have hv3 : v = lagW3 3 := by rw [hveq, hm]
          subst hv3; simp [hv, h4, b0, baseUp, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
      · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ h4 (by
          rw [hm, weight_insertNth_true_eq', weight_lagW3_eq])
        simp [hv, h4, b0, baseUp, Function.update_of_ne (hne _)]
  have hexp1 {Q : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4} (hQ : Q.degreeOf v₀ ≤ 1)
      (f : Vertex 4 → K) (δ : K) :
      eval (Function.update f v₀ (f v₀ + δ)) Q = eval f Q + δ * eval f (pderiv v₀ Q) := by
    have h1 := eval_update_of_degreeOf_le_one hQ f (f v₀ + δ)
    have h2 := eval_update_of_degreeOf_le_one hQ f (f v₀)
    rw [Function.update_eq_self] at h2; linear_combination h1 - h2
  have hMA_d2 : (pderiv (lagW3 2) A).degreeOf (lagW3 1) ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hMA_A _)
  have hMA_d1 : (pderiv (lagW3 1) A).degreeOf (lagW3 0) ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hMA_A _)
  have hMA_d2' : (pderiv (lagW3 2) A).degreeOf (lagW3 0) ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hMA_A _)
  have hMA_d12 : (pderiv (lagW3 1) (pderiv (lagW3 2) A)).degreeOf (lagW3 0) ≤ 1 :=
    (degreeOf_pderiv_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hMA_A _))
  rw [hupd]
  have hb0_0 : b0 (lagW3 0) = z0_star := by
    have h4 : Cube.weight (Fin.insertNth r_kill.succ true (lagW3 0)) = 4 := by rw [weight_insertNth_true_eq']; decide
    simp [b0, baseUp, h4, lagW3Idx_lagW3]
  have hb0_1 : b0 (lagW3 1) = b0_1 := by
    have h4 : Cube.weight (Fin.insertNth r_kill.succ true (lagW3 1)) = 4 := by rw [weight_insertNth_true_eq']; decide
    simp [b0, baseUp, h4, lagW3Idx_lagW3]
  have hb0_2 : b0 (lagW3 2) = b0_2 := by
    have h4 : Cube.weight (Fin.insertNth r_kill.succ true (lagW3 2)) = 4 := by rw [weight_insertNth_true_eq']; decide
    simp [b0, baseUp, h4, lagW3Idx_lagW3]
  set f01 := Function.update (Function.update b0 (lagW3 0) (z0_star + δ0)) (lagW3 1) (b0_1 + δ1)
  set f0 := Function.update b0 (lagW3 0) (z0_star + δ0)
  have hf01_2 : f01 (lagW3 2) = b0_2 := by simp [f01, f0, Function.update_apply, lagW3_eq_iff, hb0_2]
  have hf0_1 : f0 (lagW3 1) = b0_1 := by simp [f0, Function.update_apply, lagW3_eq_iff, hb0_1]
  rw [show b0_2 + δ2 = f01 (lagW3 2) + δ2 by rw [hf01_2], hexp1 (hMA_A (lagW3 2)) f01 δ2]
  dsimp only [f01]; rw [show b0_1 + δ1 = f0 (lagW3 1) + δ1 by rw [hf0_1], hexp1 (hMA_A (lagW3 1)) f0 δ1, hexp1 hMA_d2 f0 δ1]
  dsimp only [f0]; rw [show z0_star + δ0 = b0 (lagW3 0) + δ0 by rw [hb0_0],
    hexp1 (hMA_A (lagW3 0)) b0 δ0, hexp1 hMA_d1 b0 δ0, hexp1 hMA_d2' b0 δ0, hexp1 hMA_d12 b0 δ0]
  ring

set_option maxHeartbeats 600000 in
lemma k0_Aup_SD_ne [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (r_kill : Fin 4) (isStage2 : Bool) (Ck : MvPolynomial (Fin 16) K)
    (q4 : K) (g : Fin 24 → K) (bMob cMob : Fin 4 → K)
    (A0_k β0_l0 dB0_l0 : K) (j3 : Fin 4)
    (hA0_z : A0Low0PolyRawK0 P isStage2 = 0)
    (hWlow_ne : Wlow0PolyK0 P isStage2 Ck ≠ 0)
    (hβ_g : ∀ r, eval g (βPolyK0 P isStage2 r) ≠ 0)
    (hβ0Low0_g : eval g (β0Low0PolyK0 P isStage2) ≠ 0)
    (hβ0_l0_ne : β0_l0 ≠ 0)
    (hβ0_ev' : eval g (β0Low0PolyK0 P isStage2) =
      (eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) (pderiv top4V P)).totalDegree * β0_l0)
    (hdB0_ev : eval g (dB0Low0PolyK0 P isStage2) =
      (eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) P).totalDegree * dB0_l0)
    (hb1_eq : eval g (dB1BasePolyK0 P isStage2) = -bMob 1 * eval g (βPolyK0 P isStage2 1))
    (hcMob_ne : ∀ r, cMob r ≠ 0)
    (hcMob1_eq : cMob 1 = -eval g (rename (embLowK0 1) Ck) / (eval g (βPolyK0 P isStage2 1)) ^ 2)
    (hQ_branch2_g : eval g (QBranch2K0 P isStage2 r_kill Ck q4) ≠ 0) :
    let linS : MvPolynomial (Fin 3) K := C A0_k + C β0_l0 * X 0
    let D3 : MvPolynomial (Fin 3) K := linS * X 1 * (X 1 - X 0) * X 2
    let z0_star := -dB0_l0 / β0_l0
    let C_W := -(eval g (Wlow0PolyK0 P isStage2 Ck) / (eval g (DβK0 P isStage2)) ^ Ck.totalDegree) / β0_l0
    let upRSub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
      if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
        C (eval 0 (upRSubK0 P isStage2 r_kill g 0 v)) * D3
      else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
        match lagW3Idx v with
        | 0 => (C z0_star * linS + C C_W) * X 1 * (X 1 - X 0) * X 2
        | 1 => (C (bMob 0) * X 1 + C (cMob 0)) * linS * (X 1 - X 0) * X 2
        | 2 => (C (bMob 1) * (X 1 - X 0) + C (cMob 1)) * linS * X 1 * X 2
        | 3 => (C (bMob j3) * X 2 + C (cMob j3)) * linS * X 1 * (X 1 - X 0)
      else 0
    clearEvalMv upRSub3 D3 (pderiv top4V P) ≠ 0 := by
  intro linS D3 z0_star C_W upRSub3 hSD0
  classical
  set A := pderiv top4V P
  have hDβ_g : eval g (DβK0 P isStage2) ≠ 0 := by
    dsimp only [DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_g r
  have hDall_g : eval g (DallK0 P isStage2) ≠ 0 := by
    dsimp only [DallK0, β0Low0sK0]; rw [map_mul, map_mul, map_pow]
    exact mul_ne_zero hDβ_g (mul_ne_zero (pow_ne_zero _ hDβ_g) hβ0Low0_g)
  let D2 : MvPolynomial (Fin 3) K := linS * X 1 * (X 1 - X 0)
  let upRSubZ3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then C (eval 0 (upRSubK0 P isStage2 r_kill g 0 v)) * D2
    else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
      match lagW3Idx v with
      | 0 => (C z0_star * linS + C C_W) * X 1 * (X 1 - X 0)
      | 1 => (C (bMob 0) * X 1 + C (cMob 0)) * linS * (X 1 - X 0)
      | 2 => (C (bMob 1) * (X 1 - X 0) + C (cMob 1)) * linS * X 1
      | 3 => X 2 * D2
    else 0
  let Aup_Z3 : MvPolynomial (Fin 3) K := clearEvalMv upRSubZ3 D2 A
  have hZ3_0 : Aup_Z3 = 0 := by
    have hmul0 : (D2 * (X 2 - C (bMob j3))) * Aup_Z3 = 0 := by
      apply mv_eq_of_eval_eq'; intro p3; rw [map_zero, map_mul, map_mul, map_sub, eval_X, eval_C]
      by_cases hD2 : eval p3 D2 = 0
      · rw [hD2, zero_mul, zero_mul]
      · by_cases hzb : p3 2 - bMob j3 = 0
        · rw [hzb, mul_zero, zero_mul]
        · set dj3 := cMob j3 / (p3 2 - bMob j3)
          have hdj3 : dj3 ≠ 0 := div_ne_zero (hcMob_ne j3) hzb
          have hD3_ev : eval ![p3 0, p3 1, dj3] D3 = eval p3 D2 * dj3 := by
            dsimp only [D3, D2, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hD3_ne : eval ![p3 0, p3 1, dj3] D3 ≠ 0 := by rw [hD3_ev]; exact mul_ne_zero hD2 hdj3
          have hev := congrArg (eval ![p3 0, p3 1, dj3]) hSD0
          rw [map_zero] at hev; rw [clearEvalMv_eval _ _ _ _ hD3_ne] at hev
          have hA0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3_ne)
          dsimp only [Aup_Z3]; rw [clearEvalMv_eval _ _ _ _ hD2]
          have harg : (fun v ↦ eval p3 (upRSubZ3 v) / eval p3 D2) =
              (fun v ↦ eval ![p3 0, p3 1, dj3] (upRSub3 v) / eval ![p3 0, p3 1, dj3] D3) := by
            funext v; unfold upRSubZ3 upRSub3; split_ifs with hv h4
            · simp only [map_mul, eval_C]; field_simp [hD2, hD3_ne]
            · have hp3_2 : (![p3 0, p3 1, dj3] : Fin 3 → K) 2 = dj3 := rfl
              generalize hm : lagW3Idx v = m; fin_cases m
              · rw [hD3_ev]; dsimp only [D2, linS] at hD2 ⊢
                simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hp3_2] at hD2 ⊢
                field_simp [hD2, hdj3]
              · rw [hD3_ev]; dsimp only [D2, linS] at hD2 ⊢
                simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hp3_2] at hD2 ⊢
                field_simp [hD2, hdj3]
              · rw [hD3_ev]; dsimp only [D2, linS] at hD2 ⊢
                simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hp3_2] at hD2 ⊢
                field_simp [hD2, hdj3]
              · rw [hD3_ev]; dsimp only [D2, linS] at hD2 ⊢
                simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hp3_2] at hD2 ⊢
                have hdiv3 : (bMob j3 * dj3 + cMob j3) / dj3 = p3 2 := by dsimp only [dj3] at hdj3 ⊢; field_simp [hdj3, hzb, hcMob_ne j3]; ring
                field_simp [hD2, hdj3]; rw [← hdiv3]; field_simp [hdj3]
            · simp
          rw [harg, hA0, mul_zero, mul_zero]
    have hD2_ne : D2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by
        intro h'; have h1 := congrArg (eval ![(1 - A0_k) / β0_l0, 0, 0]) h'
        dsimp only [linS] at h1; simp only [map_zero, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero] at h1
        field_simp [hβ0_l0_ne] at h1; exact one_ne_zero (by linear_combination h1)) (X_ne_zero 1))
        (by intro h'; have h1 := congrArg (eval ![0, 1, 0]) h'; simp at h1)
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hD2_ne (X_sub_C_ne_zero 2 (bMob j3)))
  let baseUp (y0 y1 y2 : K) : Vertex 4 → K := fun v ↦
    if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval 0 (upRSubK0 P isStage2 r_kill g 0 v)
    else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
      match lagW3Idx v with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => q4
    else 0
  let b0 := baseUp z0_star (bMob 0) (bMob 1)
  set v0_val := eval b0 A
  set v1_val := eval b0 (pderiv (lagW3 1) A)
  set v2_val := eval b0 (pderiv (lagW3 2) A)
  set v12_val := eval b0 (pderiv (lagW3 1) (pderiv (lagW3 2) A))
  set u0_val := eval b0 (pderiv (lagW3 0) A)
  set u1_val := eval b0 (pderiv (lagW3 0) (pderiv (lagW3 1) A))
  set u2_val := eval b0 (pderiv (lagW3 0) (pderiv (lagW3 2) A))
  set u12_val := eval b0 (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A)))
  have htaylor (δ0 δ1 δ2 : K) :
      eval (baseUp (z0_star + δ0) (bMob 0 + δ1) (bMob 1 + δ2)) A =
        (v0_val + v1_val * δ1 + v2_val * δ2 + v12_val * δ1 * δ2) +
        δ0 * (u0_val + u1_val * δ1 + u2_val * δ2 + u12_val * δ1 * δ2) :=
    k0_multiaffine_taylor3 (isMultiAffine_pderiv_top4V hMA) r_kill (fun v ↦ eval 0 (upRSubK0 P isStage2 r_kill g 0 v))
      z0_star (bMob 0) (bMob 1) q4 δ0 δ1 δ2
  have hPSD0 (S : K) (hS : S ≠ 0) (hAkS : A0_k + β0_l0 * S ≠ 0) :
      (-β0_l0 * cMob 0 * v1_val) * S ^ 2 +
      (cMob 0 * (β0_l0 * cMob 1 * v12_val - C_W * u1_val - A0_k * v1_val)) * S +
      (cMob 0 * cMob 1 * (A0_k * v12_val + C_W * u12_val)) = 0 := by
    let qd : Polynomial K :=
      Polynomial.C (A0_k + β0_l0 * S) *
        (Polynomial.C v0_val * Polynomial.X * (Polynomial.X - Polynomial.C S) +
         Polynomial.C (v1_val * cMob 0) * (Polynomial.X - Polynomial.C S) +
         Polynomial.C (v2_val * cMob 1) * Polynomial.X +
         Polynomial.C (v12_val * cMob 0 * cMob 1)) +
      Polynomial.C C_W *
        (Polynomial.C u0_val * Polynomial.X * (Polynomial.X - Polynomial.C S) +
         Polynomial.C (u1_val * cMob 0) * (Polynomial.X - Polynomial.C S) +
         Polynomial.C (u2_val * cMob 1) * Polynomial.X +
         Polynomial.C (u12_val * cMob 0 * cMob 1))
    have hqd_zero : qd = 0 := by
      by_contra hne
      have hinf : Set.Infinite {d0 : K | d0 ≠ 0 ∧ d0 ≠ S ∧ qd.eval d0 ≠ 0} := by
        refine (Set.infinite_univ.sdiff (({0, S} : Finset K) ∪ qd.roots.toFinset).finite_toSet).mono ?_
        intro d0 hd0
        simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, not_or] at hd0
        exact ⟨hd0.1.1, hd0.1.2, hd0.2⟩
      obtain ⟨d0, hd0, hd0S, hqd_ne⟩ := hinf.nonempty
      apply hqd_ne
      have hd1 : d0 - S ≠ 0 := sub_ne_zero.mpr hd0S
      have hD2_ne : eval ![S, d0, q4] D2 ≠ 0 := by
        dsimp only [D2, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact mul_ne_zero (mul_ne_zero hAkS hd0) hd1
      have hev := congrArg (eval ![S, d0, q4]) hZ3_0
      rw [map_zero] at hev; dsimp only [Aup_Z3] at hev; rw [clearEvalMv_eval _ _ _ _ hD2_ne] at hev
      have hA0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD2_ne)
      have harg : (fun v ↦ eval ![S, d0, q4] (upRSubZ3 v) / eval ![S, d0, q4] D2) =
          baseUp (z0_star + C_W / (A0_k + β0_l0 * S)) (bMob 0 + cMob 0 / d0) (bMob 1 + cMob 1 / (d0 - S)) := by
        funext v; unfold upRSubZ3 baseUp; split_ifs with hv h4
        · simp only [map_mul, eval_C]; field_simp [hD2_ne]
        · have hD2_eq : eval ![S, d0, q4] D2 = (A0_k + β0_l0 * S) * d0 * (d0 - S) := by
            dsimp only [D2, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          generalize hm : lagW3Idx v = m; fin_cases m
          · dsimp only [linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hD2_eq]; field_simp [hAkS, hd0, hd1]
          · dsimp only [linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hD2_eq]; field_simp [hAkS, hd0, hd1]
          · dsimp only [linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hD2_eq]
            calc (bMob 1 * (d0 - S) + cMob 1) * (A0_k + β0_l0 * S) * d0 / ((A0_k + β0_l0 * S) * d0 * (d0 - S))
                = (bMob 1 * (d0 - S) + cMob 1) / (d0 - S) := by
                  have h1 : (A0_k + β0_l0 * S) * d0 ≠ 0 := mul_ne_zero hAkS hd0
                  rw [mul_assoc, mul_comm ((A0_k + β0_l0 * S) * d0) (d0 - S), mul_div_mul_right _ _ h1]
              _ = bMob 1 + cMob 1 / (d0 - S) := by field_simp [hd1]
          · simp only [map_mul, eval_X, show (![S, d0, q4] : Fin 3 → K) 2 = q4 from rfl]; field_simp [hD2_ne]
        · simp
      rw [harg, htaylor] at hA0
      have hqd_ev : qd.eval d0 = ((A0_k + β0_l0 * S) * d0 * (d0 - S)) *
          ((v0_val + v1_val * (cMob 0 / d0) + v2_val * (cMob 1 / (d0 - S)) + v12_val * (cMob 0 / d0) * (cMob 1 / (d0 - S))) +
           (C_W / (A0_k + β0_l0 * S)) *
           (u0_val + u1_val * (cMob 0 / d0) + u2_val * (cMob 1 / (d0 - S)) + u12_val * (cMob 0 / d0) * (cMob 1 / (d0 - S)))) := by
        dsimp only [qd]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hAkS, hd0, hd1]
      rw [hqd_ev, hA0, mul_zero]
    have h0 := congrArg (fun f : Polynomial K ↦ f.eval 0) hqd_zero
    dsimp only [qd] at h0; simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h0
    linear_combination h0
  have hqS : (-β0_l0 * cMob 0 * v1_val) = 0 ∧
      (cMob 0 * (β0_l0 * cMob 1 * v12_val - C_W * u1_val - A0_k * v1_val)) = 0 :=
    eq_zero_of_quad_cofinite ({0, -A0_k / β0_l0} : Finset K) fun S hS ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      exact hPSD0 S hS.1 fun h0 ↦ hS.2 (by field_simp [hβ0_l0_ne]; linear_combination h0)
  obtain ⟨hS2, hS1⟩ := hqS
  have hv1_val0 : v1_val = 0 :=
    (mul_eq_zero.mp hS2).resolve_left (mul_ne_zero (neg_ne_zero.mpr hβ0_l0_ne) (hcMob_ne 0))
  rw [hv1_val0, mul_zero, sub_zero] at hS1
  have hE_val0 : β0_l0 * cMob 1 * v12_val - C_W * u1_val = 0 :=
    (mul_eq_zero.mp hS1).resolve_left (hcMob_ne 0)
  have hb0_match (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) :
      (fun v ↦
        if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval g (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval g (DβK0 P isStage2)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g y0 / eval g (DallK0 P isStage2) | 1 => eval g y1 / eval g (DallK0 P isStage2)
          | 2 => eval g y2 / eval g (DallK0 P isStage2) | 3 => eval g y3 / eval g (DallK0 P isStage2)
        else 0) =
      fun v ↦
        if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval 0 (upRSubK0 P isStage2 r_kill g 0 v)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g y0 / eval g (DallK0 P isStage2) | 1 => eval g y1 / eval g (DallK0 P isStage2)
          | 2 => eval g y2 / eval g (DallK0 P isStage2) | 3 => eval g y3 / eval g (DallK0 P isStage2)
        else 0 := by
    funext v; split_ifs with hv h4
    · unfold upSubBaseK0 upRSubK0; rw [dif_pos hv, dif_pos hv]
      by_cases h0' : Cube.weight (Fin.insertNth r_kill.succ true v) = 0
      · simp only [h0', ↓reduceIte, map_mul, eval_X, eval_C, gX₀K0]; field_simp [hDβ_g]
      · by_cases h1' : Cube.weight (Fin.insertNth r_kill.succ true v) = 1
        · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, eval_C, gX₁K0]; field_simp [hDβ_g]
        · by_cases h2' : Cube.weight (Fin.insertNth r_kill.succ true v) = 2
          · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true
            · cases isStage2
              · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gE0K0, gX₂K0]; field_simp [hDβ_g]
              · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, ↓reduceIte, map_mul, eval_X, eval_C, gE0K0]; field_simp [hDβ_g]
            · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gX₂K0]; field_simp [hDβ_g]
          · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true
            · simp only [h0', h1', h2', hb, ↓reduceIte, map_mul, eval_X, eval_C, gWK0]; field_simp [hDβ_g]
            · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte]
              set r' := u0Idx5 ⟨Fin.insertNth r_kill.succ true v, hv⟩
              dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod, eval_C]
              rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r')]
              have hpr : (∏ s ∈ Finset.univ.erase r', eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
              field_simp [hβ_g r', hpr]
    · rfl
    · rfl
  have hz0_ratio : eval g (z0StarNumK0 P isStage2) / eval g (DallK0 P isStage2) = z0_star := by
    dsimp only [z0StarNumK0, DallK0, dB0Low0sK0, β0Low0sK0, z0_star]
    simp only [map_mul, map_neg, map_pow, hdB0_ev, hβ0_ev']
    field_simp [hDβ_g, hβ0_l0_ne]; ring
  have hb1_ratio : eval g (b1NumK0 P isStage2) / eval g (DallK0 P isStage2) = bMob 1 := by
    dsimp only [b1NumK0, DallK0, DβK0]; simp only [map_mul, map_neg, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ (1 : Fin 4))]
    have hpr : (∏ s ∈ Finset.univ.erase (1 : Fin 4), eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
    have hβs : eval g (β0Low0sK0 P isStage2) ≠ 0 := by
      dsimp only [β0Low0sK0]; rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hDβ_g) hβ0Low0_g
    rw [hb1_eq]; field_simp [hβ_g 1, hpr, hβs]
  have hy3_ratio : eval g (y3StarNumK0 P isStage2 q4) / eval g (DallK0 P isStage2) = q4 := by
    dsimp only [y3StarNumK0]; rw [map_mul, eval_C]; field_simp [hDall_g]
  have hupSubB2_ev := k0_upSubB2_ev P isStage2 r_kill
  have hv1_g : eval g (v1PolyK0 P isStage2 r_kill q4) = (eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 1) A).totalDegree * v1_val := by
    dsimp only [v1PolyK0]; rw [hupSubB2_ev g hβ_g hβ0Low0_g]
    have hm1 := hb0_match (z0StarNumK0 P isStage2) 0 (b1NumK0 P isStage2) (y3StarNumK0 P isStage2 q4)
    have he1 : eval (fun v ↦ if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval g (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval g (DβK0 P isStage2)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g (z0StarNumK0 P isStage2) / eval g (DallK0 P isStage2)
          | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2)
          | 2 => eval g (b1NumK0 P isStage2) / eval g (DallK0 P isStage2)
          | 3 => eval g (y3StarNumK0 P isStage2 q4) / eval g (DallK0 P isStage2)
        else 0) (pderiv (lagW3 1) A) = eval b0 (pderiv (lagW3 1) A) := by
      rw [hm1, hz0_ratio, hb1_ratio, hy3_ratio]
      have harg : (fun v ↦ if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval 0 (upRSubK0 P isStage2 r_kill g 0 v)
          else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
            match lagW3Idx v with | 0 => z0_star | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2) | 2 => bMob 1 | 3 => q4
          else 0) = Function.update b0 (lagW3 1) 0 := by
        funext v; simp only [map_zero, zero_div]; unfold b0 baseUp
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · have hne : v ≠ lagW3 1 := fun hm ↦ by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq] at hv; omega
          simp [hv, Function.update_of_ne hne]
        · by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
            have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
            rcases fin4_cases (lagW3Idx v) with hm | hm | hm | hm
            · have hv0 : v = lagW3 0 := by rw [hveq, hm]
              subst hv0; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv1 : v = lagW3 1 := by rw [hveq, hm]
              subst hv1; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv2 : v = lagW3 2 := by rw [hveq, hm]
              subst hv2; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv3 : v = lagW3 3 := by rw [hveq, hm]
              subst hv3; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
          · have hne : v ≠ lagW3 1 := fun hm ↦ h4 (by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq])
            simp [hv, h4, Function.update_of_ne hne]
      rw [harg, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 1)))]
    exact congrArg ((eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 1) A).totalDegree * ·) he1
  have hv12_g : eval g (v12PolyK0 P isStage2 r_kill q4) = (eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 1) (pderiv (lagW3 2) A)).totalDegree * v12_val := by
    dsimp only [v12PolyK0]; rw [hupSubB2_ev g hβ_g hβ0Low0_g]
    have hm2 := hb0_match (z0StarNumK0 P isStage2) 0 0 (y3StarNumK0 P isStage2 q4)
    have he2 : eval (fun v ↦ if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval g (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval g (DβK0 P isStage2)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g (z0StarNumK0 P isStage2) / eval g (DallK0 P isStage2)
          | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2)
          | 3 => eval g (y3StarNumK0 P isStage2 q4) / eval g (DallK0 P isStage2)
        else 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A)) = eval b0 (pderiv (lagW3 1) (pderiv (lagW3 2) A)) := by
      rw [hm2, hz0_ratio, hy3_ratio]
      have harg : (fun v ↦ if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval 0 (upRSubK0 P isStage2 r_kill g 0 v)
          else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
            match lagW3Idx v with | 0 => z0_star | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2) | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2) | 3 => q4
          else 0) = Function.update (Function.update b0 (lagW3 1) 0) (lagW3 2) 0 := by
        funext v; simp only [map_zero, zero_div]; unfold b0 baseUp
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq] at hv; omega
          simp [hv, Function.update_of_ne (hne _)]
        · by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
            have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
            rcases fin4_cases (lagW3Idx v) with hm | hm | hm | hm
            · have hv0 : v = lagW3 0 := by rw [hveq, hm]
              subst hv0; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv1 : v = lagW3 1 := by rw [hveq, hm]
              subst hv1; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv2 : v = lagW3 2 := by rw [hveq, hm]
              subst hv2; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv3 : v = lagW3 3 := by rw [hveq, hm]
              subst hv3; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
          · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ h4 (by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq])
            simp [hv, h4, Function.update_of_ne (hne _)]
      have hd2 : (pderiv (lagW3 1) (pderiv (lagW3 2) A)).degreeOf (lagW3 2) = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans (le_of_eq (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 2)))))
      have hd1 : (pderiv (lagW3 1) (pderiv (lagW3 2) A)).degreeOf (lagW3 1) = 0 :=
        degreeOf_pderiv_self_zero ((degreeOf_pderiv_le _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 1)))
      rw [harg, eval_update_of_degreeOf_zero' hd2, eval_update_of_degreeOf_zero' hd1]
    exact congrArg ((eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 1) (pderiv (lagW3 2) A)).totalDegree * ·) he2
  have hu1_g : eval g (u1PolyK0 P isStage2 r_kill q4) = (eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 0) (pderiv (lagW3 1) A)).totalDegree * u1_val := by
    dsimp only [u1PolyK0]; rw [hupSubB2_ev g hβ_g hβ0Low0_g]
    have hm3 := hb0_match 0 0 (b1NumK0 P isStage2) (y3StarNumK0 P isStage2 q4)
    have he3 : eval (fun v ↦ if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval g (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval g (DβK0 P isStage2)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2)
          | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2)
          | 2 => eval g (b1NumK0 P isStage2) / eval g (DallK0 P isStage2)
          | 3 => eval g (y3StarNumK0 P isStage2 q4) / eval g (DallK0 P isStage2)
        else 0) (pderiv (lagW3 0) (pderiv (lagW3 1) A)) = eval b0 (pderiv (lagW3 0) (pderiv (lagW3 1) A)) := by
      rw [hm3, hb1_ratio, hy3_ratio]
      have harg : (fun v ↦ if Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then eval 0 (upRSubK0 P isStage2 r_kill g 0 v)
          else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
            match lagW3Idx v with | 0 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2) | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (DallK0 P isStage2) | 2 => bMob 1 | 3 => q4
          else 0) = Function.update (Function.update b0 (lagW3 0) 0) (lagW3 1) 0 := by
        funext v; simp only [map_zero, zero_div]; unfold b0 baseUp
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq] at hv; omega
          simp [hv, Function.update_of_ne (hne _)]
        · by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
            have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
            rcases fin4_cases (lagW3Idx v) with hm | hm | hm | hm
            · have hv0 : v = lagW3 0 := by rw [hveq, hm]
              subst hv0; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv1 : v = lagW3 1 := by rw [hveq, hm]
              subst hv1; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv2 : v = lagW3 2 := by rw [hveq, hm]
              subst hv2; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
            · have hv3 : v = lagW3 3 := by rw [hveq, hm]
              subst hv3; simp [hv, h4, lagW3Idx_lagW3, Function.update_apply, lagW3_eq_iff]
          · have hne (m : Fin 4) : v ≠ lagW3 m := fun hm ↦ h4 (by rw [hm, weight_insertNth_true_eq', weight_lagW3_eq])
            simp [hv, h4, Function.update_of_ne (hne _)]
      have hd1 : (pderiv (lagW3 0) (pderiv (lagW3 1) A)).degreeOf (lagW3 1) = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans (le_of_eq (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 1)))))
      have hd0 : (pderiv (lagW3 0) (pderiv (lagW3 1) A)).degreeOf (lagW3 0) = 0 :=
        degreeOf_pderiv_self_zero ((degreeOf_pderiv_le _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 0)))
      rw [harg, eval_update_of_degreeOf_zero' hd1, eval_update_of_degreeOf_zero' hd0]
    exact congrArg ((eval g (DallK0 P isStage2)) ^ (pderiv (lagW3 0) (pderiv (lagW3 1) A)).totalDegree * ·) he3
  dsimp only [QBranch2K0] at hQ_branch2_g
  rw [if_pos ⟨hA0_z, hWlow_ne⟩] at hQ_branch2_g
  split_ifs at hQ_branch2_g with hv1_ne
  · rw [hv1_g, hv1_val0, mul_zero] at hQ_branch2_g; exact hQ_branch2_g rfl
  · apply hQ_branch2_g; dsimp only [badEPolyK0, u1sK0, v12sK0]
    simp only [map_sub, map_mul, map_pow, hu1_g, hv12_g, hβ0_ev']
    rw [hcMob1_eq] at hE_val0; dsimp only [C_W] at hE_val0
    have hD_pow : (eval g (DβK0 P isStage2)) ^ Ck.totalDegree ≠ 0 := pow_ne_zero _ hDβ_g
    have hβ1_ne := hβ_g 1
    have hrel : (eval g (DβK0 P isStage2)) ^ (2 * (pderiv (lagW3 0) A).totalDegree) * eval g (Wlow0PolyK0 P isStage2 Ck) * (eval g (βPolyK0 P isStage2 1)) ^ 2 * u1_val -
        (eval g (DβK0 P isStage2)) ^ Ck.totalDegree * eval g (rename (embLowK0 1) Ck) * ((eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) A).totalDegree * β0_l0) ^ 2 * v12_val = 0 := by
      have hcle := congrArg (fun x ↦ x * ((eval g (DβK0 P isStage2)) ^ (Ck.totalDegree + 2 * (pderiv (lagW3 0) A).totalDegree) * β0_l0 * (eval g (βPolyK0 P isStage2 1)) ^ 2)) hE_val0
      simp only [zero_mul] at hcle
      have hp2 : (eval g (DβK0 P isStage2)) ^ (Ck.totalDegree + 2 * (pderiv (lagW3 0) A).totalDegree) =
          (eval g (DβK0 P isStage2)) ^ Ck.totalDegree * (eval g (DβK0 P isStage2)) ^ (2 * (pderiv (lagW3 0) A).totalDegree) := pow_add _ _ _
      rw [hp2] at hcle
      field_simp [hβ0_l0_ne, hβ1_ne, hD_pow] at hcle
      have hp3 : ((eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) A).totalDegree) ^ 2 = (eval g (DβK0 P isStage2)) ^ (2 * (pderiv (lagW3 0) A).totalDegree) := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow, hp3]
      linear_combination hcle
    linear_combination (eval g (DallK0 P isStage2)) ^ ((pderiv (lagW3 0) (pderiv (lagW3 1) A)).totalDegree + (pderiv (lagW3 1) (pderiv (lagW3 2) A)).totalDegree) * hrel

set_option maxHeartbeats 1500000 in
/-- Internal unified engine at `k_up = 0`:
- `isStage2 = true, checkAupOnly = false`: proves `False` from `OmegaZeroOnPin P F_w1 0`.
- `isStage2 = false, checkAupOnly = false`: proves `False` from `¬ OmegaZeroOnPin P F_w1 0` and `¬ OmegaZeroOnPin P F_w1 r_kill`.
- `isStage2 = false, checkAupOnly = true`: proves `False` from `¬ OmegaZeroOnPin P F_w1 0` and `aeval subW1 (upperA4 (polyFn P) r_kill.succ) = 0`. -/
private theorem fourFace_k0_core_aux [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) (r_kill : Fin 4)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (hOm0 : OmegaZeroOnPin P Finset.univ 0)
    (hlower0_indep :
      (∃ (x₀ x₁ x₂ : K) (w : Fin 6 → K),
        (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) ≠ 0) ∧
        eval (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) /
            eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) (topA P x₀ x₁ x₂) ≠ 0) ∨
      (r_kill ≠ 0 ∧ r_kill ≠ 1 ∧
        ∀ x₀ x₁ x₂ : K,
          ∃ HA HB : MvPolynomial (Fin 4) K,
            HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧
            HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
            topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧
            topB P x₀ x₁ x₂ = (X 0 - X 1) * HB))
    (isStage2 : Bool)
    (hStage : if isStage2 then OmegaZeroOnPin P F_w1 0 else ¬ OmegaZeroOnPin P F_w1 0)
    (checkAupOnly : Bool)
    (hchk_stage : checkAupOnly = true → isStage2 = false)
    (hGoal : if isStage2 then True
      else if checkAupOnly then aeval (subW1 (K := K)) (upperA4 (polyFn P) r_kill.succ) = 0
      else ¬ OmegaZeroOnPin P F_w1 r_kill) :
    False := by
  classical
  have hMA := h.multiAffine
  set A := pderiv top4V P
  set W₀ := solveWronskian P (lagW3 0)
  set Wk := solveWronskian P (lagW3 r_kill)
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2
  obtain ⟨k, hk_pos, hCk_lt, hCk_ne⟩ := k0_trailing_order h hOm0 isStage2 hStage
  set Ck : MvPolynomial (Fin 16) K := (evalLinPoly aL bL W₀).coeff k
  let embLow := embLowK0; have hembLow_inj := embLowK0_injective
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  let βPoly := βPolyK0 P isStage2; let αPoly := αPolyK0 P isStage2
  let Dβ := DβK0 P isStage2; let tNum := tNumK0 P isStage2
  let β0Low0Poly := β0Low0PolyK0 P isStage2
  let A0Low0Poly_raw := A0Low0PolyRawK0 P isStage2
  let A0Low0Poly : MvPolynomial (Fin 24) K := if A0Low0Poly_raw = 0 then 1 else A0Low0Poly_raw
  have hA0Low0_ne : A0Low0Poly ≠ 0 := by dsimp only [A0Low0Poly]; split_ifs with h0; exact one_ne_zero; exact h0
  let CkPoly (r : Fin 4) : MvPolynomial (Fin 24) K := rename (embLow r) Ck
  have hCkPoly_ne (r : Fin 4) : CkPoly r ≠ 0 := fun h0 ↦
    hCk_ne (MvPolynomial.rename_injective (embLow r) (hembLow_inj r) (by simpa [CkPoly] using h0))
  have hβPoly_ev := k0_βPoly_ev P isStage2
  have hβPoly_ne := k0_βPoly_ne hMA hdiag0 isStage2
  have hαPoly_ev := k0_αPoly_ev P isStage2
  have hβ0Low0_ev := k0_β0Low0_ev P isStage2
  have hβ0Low0_ne := k0_β0Low0_ne hMA hL hdiag0 isStage2
  obtain ⟨q, hqA, hqB⟩ := k0_exists_diag_q hMA hdiag0
  let upSubBase := upSubBaseK0 P isStage2 r_kill
  let upPolyA := upPolyAK0 P isStage2 r_kill
  obtain ⟨u_up, v_up, hdetUp_ne⟩ := k0_exists_detUp hMA hL isStage2 r_kill q hqA hqB
  let detUpPoly : MvPolynomial (Fin 24) K :=
    upPolyA ![0, u_up 0, u_up 1, u_up 2] * upPolyA ![1, v_up 0, v_up 1, v_up 2] -
    upPolyA ![0, v_up 0, v_up 1, v_up 2] * upPolyA ![1, u_up 0, u_up 1, u_up 2]
  let up0Sub28 := up0Sub28K0 (K := K) isStage2
  let WkillPoly : MvPolynomial (Fin 28) K := if checkAupOnly then 1 else WkillPolyK0 P isStage2 r_kill
  have hWkill_ne : WkillPoly ≠ 0 := by
    cases hc : checkAupOnly
    · dsimp only [WkillPoly]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact k0_Wkill_ne h isStage2 r_kill (by cases isStage2 <;> simpa [hc] using hGoal)
    · simp [WkillPoly, hc]
  let sub16Low0 := sub16Low0K0 P isStage2
  let Wlow0Poly := Wlow0PolyK0 P isStage2 Ck
  let dB0Low0Poly := dB0Low0PolyK0 P isStage2
  let dB1BasePoly := dB1BasePolyK0 P isStage2
  let β0Low0_s := β0Low0sK0 P isStage2
  let dB0Low0_s := dB0Low0sK0 P isStage2
  let Dall := DallK0 P isStage2
  let z0StarNum := z0StarNumK0 P isStage2
  let b1Num := b1NumK0 P isStage2
  let y3StarNum := y3StarNumK0 P isStage2 (q 4)
  let upSubB2 := upSubB2K0 P isStage2 r_kill
  let v1Poly := v1PolyK0 P isStage2 r_kill (q 4)
  let v12Poly := v12PolyK0 P isStage2 r_kill (q 4)
  let u1Poly := u1PolyK0 P isStage2 r_kill (q 4)
  let v12_s := v12sK0 P isStage2 r_kill (q 4)
  let u1_s := u1sK0 P isStage2 r_kill (q 4)
  let badEPoly := badEPolyK0 P isStage2 r_kill Ck (q 4)
  let Q_branch2 := QBranch2K0 P isStage2 r_kill Ck (q 4)
  have hupSubB2_ev := k0_upSubB2_ev P isStage2 r_kill
  have hCk_inv_36 : isStage2 = false → ∀ (s : Fin 16), 3 ≤ s.1 ∧ s.1 < 7 →
      ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck := by
    intro hst s hs p c
    have hmap1 := congrArg (fun f : Polynomial K ↦ f.coeff k) (map_eval_evalLinPoly aL bL W₀ (Function.update p s c))
    have hmap2 := congrArg (fun f : Polynomial K ↦ f.coeff k) (map_eval_evalLinPoly aL bL W₀ p)
    rw [Polynomial.coeff_map] at hmap1 hmap2
    dsimp only [Ck]; rw [hmap1, hmap2]
    refine congrArg (fun f ↦ (SmoothRat.evalMv f W₀).num.coeff k) (funext fun v ↦ congrArg₂ SmoothRat.lin ?_ ?_)
    · dsimp only [aL, aLK0]; simp only [hst, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp <;>
      · rw [Function.update_of_ne]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · dsimp only [bL, bLK0]; simp only [hst, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp <;>
      · rw [Function.update_of_ne]; intro he; have := congrArg Fin.val he; dsimp at this; omega
  have hQ_branch2_ne := k0_Q_branch2_ne h hL r_kill hlower0_indep isStage2 Ck hCk_inv_36 q hqA hqB
  -- Step 4: Multiply ALL nonzero polynomials on `Fin 28` and pick ONE single generic `G : Fin 28 → K`!
  let emb24 : Fin 24 → Fin 28 := fun i ↦ ⟨i.1, by omega⟩
  have hemb24 : Function.Injective emb24 := fun a b h' ↦ Fin.ext (by simpa [emb24] using congrArg Fin.val h')
  let big24 : MvPolynomial (Fin 24) K :=
    (∏ r : Fin 4, βPoly r) * (∏ r : Fin 4, CkPoly r) * β0Low0Poly * A0Low0Poly * detUpPoly * Q_branch2
  have hbig24_ne : big24 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hβ0Low0_ne) hA0Low0_ne) hdetUp_ne) hQ_branch2_ne
    · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβPoly_ne r
    · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hCkPoly_ne r
  obtain ⟨G, hG⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (fun h0 ↦ hbig24_ne (MvPolynomial.rename_injective emb24 hemb24 (by simpa using h0))) hWkill_ne)
  rw [map_mul, eval_rename] at hG
  set g : Fin 24 → K := G ∘ emb24
  have hbig_g : eval g big24 ≠ 0 := left_ne_zero_of_mul hG
  have hWk_G : eval G WkillPoly ≠ 0 := right_ne_zero_of_mul hG
  simp only [big24, map_mul, map_prod] at hbig_g
  have hβ_g (r : Fin 4) : eval g (βPoly r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))))) r (Finset.mem_univ r)
  have hCk_g (r : Fin 4) : eval g (CkPoly r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))))) r (Finset.mem_univ r)
  have hβ0Low0_g : eval g β0Low0Poly ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)))
  have hA0Low0_g : eval g A0Low0Poly ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))
  have hdetUp_g : eval g detUpPoly ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)
  have hQ_branch2_g : eval g Q_branch2 ≠ 0 := right_ne_zero_of_mul hbig_g
  -- Step 5: Assemble the 5-cube `SmoothRat` curve `a_d` parameterized ONLY by `d : Fin 4 → K`!
  let base (r : Fin 4) := baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r
  have hβ_num0 (r : Fin 4) : (SmoothRat.evalMv (base r) (pderiv (lagW3 0) A)).num.eval 0 ≠ 0 := by
    rw [← hβPoly_ev g r]; exact hβ_g r
  have hW_lt_r (r : Fin 4) (j : ℕ) (hj : j < k) :
      (SmoothRat.evalMv (base r) W₀).num.coeff j = 0 := by
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) :=
      funext (hbase_eq_lin g r)
    rw [hfun, ← map_eval_evalLinPoly aL bL W₀ (g ∘ embLow r), Polynomial.coeff_map, hCk_lt j hj, map_zero]
  have hW_k_r (r : Fin 4) : (SmoothRat.evalMv (base r) W₀).num.coeff k ≠ 0 := by
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) :=
      funext (hbase_eq_lin g r)
    rw [hfun, ← map_eval_evalLinPoly aL bL W₀ (g ∘ embLow r), Polynomial.coeff_map]
    have h1 := hCk_g r; dsimp only [CkPoly] at h1; rwa [eval_rename] at h1
  let αSR (r : Fin 4) := SmoothRat.evalMv (Function.update (base r) (lagW3 0) (SmoothRat.const 0)) A
  let βSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 0) A)
  let dBSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 0) P)
  let WSR (r : Fin 4) := SmoothRat.evalMv (base r) W₀
  let rootSR (r : Fin 4) : SmoothRat K := SmoothRat.div (SmoothRat.neg (αSR r)) (βSR r) (hβ_num0 r)
  -- The `d`-parameterized 5-cube `SmoothRat` initial data `aCurve d`:
  let aCurve (d : Fin 4 → K) : Cube.InitialVertex 4 → SmoothRat K := fun w5 ↦
    if Cube.weight w5.1 = 0 then SmoothRat.const (gX₀ g)
    else if Cube.weight w5.1 = 1 then SmoothRat.lin (gX₁ g) (gDv g (w1Idx5 w5))
    else if Cube.weight w5.1 = 2 then
      if w5.1 0 then SmoothRat.lin (gE0 g (e0Idx5 w5)) (gDe0 g (e0Idx5 w5))
      else SmoothRat.lin (gX₂ g) (gDe g (lagW2Idx (Fin.removeNth 0 w5.1)))
    else -- weight = 3
      if w5.1 0 then SmoothRat.const (gW g (lagW2Idx (Fin.removeNth 0 w5.1)))
      else SmoothRat.add (rootSR (u0Idx5 w5)) (SmoothRat.powX k (d (u0Idx5 w5)))
  -- Key agreement: `lowerFaceSR (aCurve d) r.succ` is EXACTLY `Function.update (base r) (lagW3 0) (add (rootSR r) (powX k (d r)))`!
  have hlow_succ (d : Fin 4 → K) (r : Fin 4) :
      SmoothRat.lowerFaceSR (aCurve d) r.succ =
        Function.update (base r) (lagW3 0) (SmoothRat.add (rootSR r) (SmoothRat.powX k (d r))) := by
    funext v; unfold SmoothRat.lowerFaceSR
    by_cases hv : Cube.weight (Fin.insertNth r.succ false v) < 4
    · rw [dif_pos hv]
      by_cases hv0 : v = lagW3 0
      · subst hv0; rw [Function.update_self]
        dsimp only [aCurve]
        have hwt : Cube.weight (Fin.insertNth r.succ false (lagW3 0)) = 3 := by rw [weight_insertNth_false_eq, weight_lagW3_eq]
        have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 0) 0 = false := by clear hv; revert r; decide
        have hidx : u0Idx5 ⟨Fin.insertNth r.succ false (lagW3 0), hv⟩ = r := u0Idx5_insertNth_false_succ_lagW3_0 r
        simp [hwt, hbit, hidx]
      · rw [Function.update_of_ne hv0]
        dsimp only [aCurve, base, baseLowerSRK0]
        rw [dif_pos hv]
        have hnot30 : ¬ (Cube.weight (Fin.insertNth r.succ false v) = 3 ∧ Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false) :=
          fun hc ↦ hv0 ((insertNth_false_succ_eq_u0_iff r v hv).mp hc)
        split_ifs with h0' h1' h2' hb
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso
          have hwt3 : Cube.weight (Fin.insertNth r.succ false v) = 3 := by omega
          exact hnot30 ⟨hwt3, by cases h : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 <;> simp_all⟩
    · rw [dif_neg hv]
      have hne0 : v ≠ lagW3 0 := fun h0' ↦ hv (by rw [h0', weight_insertNth_false_eq, weight_lagW3_eq]; omega)
      rw [Function.update_of_ne hne0]; dsimp only [base, baseLowerSRK0]; rw [dif_neg hv]
  -- Exact Möbius formula for `(z r.succ).val0` as a function of `d r ≠ 0`:
  let cMob (r : Fin 4) : K := -((WSR r).num.coeff k / (WSR r).den.eval 0) / ((βSR r).val0 ^ 2)
  let bMob (r : Fin 4) : K := -(dBSR r).val0 / (βSR r).val0
  have hcMob_ne (r : Fin 4) : cMob r ≠ 0 := by
    dsimp only [cMob]
    have hβv : (βSR r).val0 ≠ 0 := div_ne_zero (hβ_num0 r) (βSR r).hden0
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (hW_k_r r) (WSR r).hden0)) (pow_ne_zero 2 hβv)
  -- For ANY `d : Fin 4 → K` with `∀ r, d r ≠ 0`, build `zSucc d r : SmoothRat K`!
  have hzSucc_props (d : Fin 4 → K) (hd : ∀ r, d r ≠ 0) (r : Fin 4) :
      let A_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) r.succ) A
      let B_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) r.succ) P
      ∃ (hA_lt : ∀ j < k, A_r.num.coeff j = 0) (hB_lt : ∀ j < k, B_r.num.coeff j = 0)
        (hAk : A_r.num.coeff k ≠ 0),
        (SmoothRat.solveOrderK k A_r B_r hA_lt hB_lt hAk).val0 = cMob r / d r + bMob r := by
    intro A_r B_r
    have hp := solveRootSR_props hMA 0 (base r) (baseLowerSRK0_top4V _ _ _ _ _ _ _ _ r) k (d r) (hd r)
      (hβ_num0 r) (hW_lt_r r)
    dsimp only at hp; rw [← hlow_succ d r] at hp
    obtain ⟨hAlt, hAk_div, hAk, hBlt, hBk_div⟩ := hp
    refine ⟨hAlt, hBlt, hAk, ?_⟩
    rw [SmoothRat.solveOrderK_val0, hAk_div, hBk_div]
    dsimp only [cMob, bMob, WSR, βSR, dBSR, A, W₀]
    have hβv : (SmoothRat.evalMv (base r) (pderiv (lagW3 0) (pderiv top4V P))).val0 ≠ 0 := div_ne_zero (hβ_num0 r) (βSR r).hden0
    field_simp [hd r, hβv]; ring
  -- Check `β_0(lower_0)` at `ε = 0` is nonzero for EVERY `d`:
  have hlow0_val0 (d : Fin 4 → K) :
      (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d) 0 v).val0) =
        topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPoly r) / eval g (βPoly r)) 0 := by
    funext v; unfold SmoothRat.lowerFaceSR topProfile
    by_cases hv : Cube.weight (Fin.insertNth 0 false v) < 4
    · rw [dif_pos hv]
      have hwt := weight_insertNth_false_eq 0 v
      have hbit0 : Fin.insertNth (α := fun _ ↦ Bool) 0 false v 0 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 false v
      dsimp only [aCurve]; rw [hwt]
      by_cases h0' : Cube.weight v = 0
      · simp [h0', gX₀, gX₀K0, SmoothRat.val0_const]
      · by_cases h1' : Cube.weight v = 1
        · simp [h0', h1', gX₁, gX₁K0, SmoothRat.val0_lin]
        · by_cases h2' : Cube.weight v = 2
          · simp [h0', h1', h2', hbit0, gX₂, gX₂K0, SmoothRat.val0_lin]
          · have hle := Cube.CountingCompletion.weight_le v
            have h3' : Cube.weight v = 3 := by omega
            have hidx := u0Idx5_insertNth_false_zero v h3'
            simp only [h0', h1', h2', h3', show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hbit0, Bool.false_eq_true, hidx]
            set r := lagW3Idx v
            have hadd0 : (SmoothRat.add (rootSR r) (SmoothRat.powX k (d r))).val0 = (rootSR r).val0 := by
              unfold SmoothRat.add SmoothRat.powX SmoothRat.val0
              simp [zero_pow (by omega : k ≠ 0), (rootSR r).hden0]
            rw [hadd0]; dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0]
            simp only [Polynomial.eval_mul, Polynomial.eval_neg]
            have hαv := hαPoly_ev g r
            have hβv := hβPoly_ev g r
            have hαd := (αSR r).hden0; have hβn := hβ_num0 r
            have hβden1 : (βSR r).den = 1 := by
              dsimp only [βSR]; rw [show base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) from funext (hbase_eq_lin g r)]
              simp [SmoothRat.evalMv, SmoothRat.lin]
            rw [hαv, hβv]; dsimp only [SmoothRat.val0]; simp only [hβden1, Polynomial.eval_one, div_one, mul_one]
            dsimp only [αSR, βSR, A, base, gX₀, gX₁, gX₂, gDv, gE0, gDe0, gDe, gW] at hαd hβn ⊢; field_simp [hαd, hβn]
    · rw [dif_neg hv, SmoothRat.val0_const]
      have hwt4 : Cube.weight v = 4 := by have := weight_insertNth_false_eq 0 v; have := Cube.CountingCompletion.weight_le v; omega
      simp [hwt4]
  have hβ0_low0_ne (d : Fin 4 → K) :
      (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) (pderiv (lagW3 0) A)).num.eval 0 ≠ 0 := by
    have hv0 := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d) 0) (pderiv (lagW3 0) A)
    rw [hlow0_val0 d] at hv0
    have hne : eval (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPoly r) / eval g (βPoly r)) 0) (pderiv (lagW3 0) A) ≠ 0 := by
      have h1 := hβ0Low0_ev g hβ_g
      intro h0'; rw [h0', mul_zero] at h1; exact hβ0Low0_g h1
    intro h0'; unfold SmoothRat.val0 at hv0; rw [h0', zero_div] at hv0; exact hne hv0.symm
  -- Step 6: Build `W4` and `Aup4`, plus `hW_low0_props`!
  let up0OfZ := up0OfZK0 isStage2 g
  let W4 : MvPolynomial (Fin 4) K :=
    if checkAupOnly then 1
    else aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C (g 1)
      else if Cube.weight v = 1 then C (gE0 g (lagW1Idx v))
      else if Cube.weight v = 2 then C (gW g (lagW2Idx v))
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) Wk
  have hW4_ev (hc : checkAupOnly = false) (z : Fin 4 → K) : eval z W4 = eval (up0OfZ z) Wk := by
    dsimp only [W4]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, eval_aeval_eq]
    congr 2; funext v; unfold up0OfZ up0OfZK0; split_ifs <;> simp [gE0, gW]
  have hW4_ne : W4 ≠ 0 := by
    cases hc : checkAupOnly
    · intro h0; have hev := congrArg (eval (fun r : Fin 4 ↦ G ⟨24 + r.1, by omega⟩)) h0
      rw [map_zero, hW4_ev hc] at hev; apply hWk_G
      dsimp only [WkillPoly]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [WkillPolyK0]; rw [eval_aeval_eq]
      have harg : (fun v ↦ eval G (up0Sub28 v)) = up0OfZ (fun r ↦ G ⟨24 + r.1, by omega⟩) := by
        funext v; unfold up0Sub28 up0Sub28K0 up0OfZ up0OfZK0 gE0K0 gWK0 g emb24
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
  -- For any `z0_val : K`, let `Aup3 z0_val : MvPolynomial (Fin 4) K` be `A` on `upper_{r_kill.succ}` as a poly in `z : Fin 4 → K`!
  -- Specifically, `Aup3 z0_val` uses `z0_val` in slot 0 and `z (r_kill.succAbove s)` in slot `s.succ`!
  let upRSub := upRSubK0 P isStage2 r_kill g
  let Aup4 (z0_val : K) : MvPolynomial (Fin 4) K := aeval (upRSub z0_val) A
  -- Upgrade `hW_low0_lt` to also extract `W_k_low0`:
  have hDβ_g : eval g Dβ ≠ 0 := by
    dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_g r
  have hW_low0_props (d : Fin 4 → K) :
      (∀ j < k, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) W₀).num.coeff j = 0) ∧
      ((SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) W₀).num.coeff k /
       (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) W₀).den.eval 0 =
       eval g Wlow0Poly / (eval g Dβ) ^ Ck.totalDegree) := by
    let sub16 : Fin 16 → SmoothRat K := fun i ↦
      if i.1 = 0 then SmoothRat.const (gX₀ g)
      else if i.1 = 1 then SmoothRat.const (gX₁ g)
      else if i.1 = 2 then SmoothRat.const (gX₂ g)
      else if h1 : i.1 < 7 then SmoothRat.const (gDv g ⟨i.1 - 3 + 1, by omega⟩)
      else if h2 : i.1 < 10 then SmoothRat.const (gDe g ⟨i.1 - 7, by omega⟩)
      else if h3 : i.1 < 13 then
        if isStage2 then SmoothRat.lin (gX₂ g) (gDe g ⟨i.1 - 7, by omega⟩)
        else SmoothRat.const (gDe g ⟨i.1 - 7, by omega⟩)
      else SmoothRat.add (rootSR ⟨i.1 - 12, by omega⟩) (SmoothRat.powX k (d ⟨i.1 - 12, by omega⟩))
    let pW := evalLinPoly aL bL W₀
    let termSR (n : ℕ) : SmoothRat K :=
      SmoothRat.mul (SmoothRat.powX n 1) (SmoothRat.evalMv sub16 (pW.coeff n))
    have hsum_exists (S : Finset ℕ) (hS : ∀ n ∈ S, k ≤ n) :
        ∃ R : SmoothRat K,
          (∀ j' < k, R.num.coeff j' = 0) ∧
          (R.num.coeff k / R.den.eval 0 = if k ∈ S then eval (fun i ↦ (sub16 i).val0) Ck else 0) ∧
          (∀ ε : K, (∀ i, (sub16 i).den.eval ε ≠ 0) → R.den.eval ε ≠ 0 →
            R.evalAt ε = ∑ n ∈ S, ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n)) := by
      induction S using Finset.induction with
      | empty =>
        refine ⟨SmoothRat.const 0, fun _ _ ↦ by simp [SmoothRat.const], by simp [SmoothRat.const],
          fun ε _ _ ↦ by simp [SmoothRat.evalAt_const]⟩
      | @insert n S hn ih =>
        obtain ⟨R₀, hR₀_lt, hR₀_k, hR₀_ev⟩ := ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)
        have hkn : k ≤ n := hS n (Finset.mem_insert_self n S)
        let T := termSR n
        let R := SmoothRat.add T R₀
        have hT_lt : ∀ j'' < k, T.num.coeff j'' = 0 := fun j'' hj'' ↦ by
          dsimp only [T, termSR, SmoothRat.mul, SmoothRat.powX]
          rw [map_one, one_mul, mul_comm (Polynomial.X ^ n), Polynomial.coeff_mul_X_pow',
              if_neg (not_le.mpr (lt_of_lt_of_le hj'' hkn))]
        have hT_k : T.num.coeff k / T.den.eval 0 = if n = k then eval (fun i ↦ (sub16 i).val0) Ck else 0 := by
          dsimp only [T, termSR, SmoothRat.mul, SmoothRat.powX]
          rw [map_one, one_mul, mul_comm (Polynomial.X ^ n), Polynomial.coeff_mul_X_pow']
          by_cases hnk : n = k
          · subst hnk; simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_one, one_mul]
            exact SmoothRat.evalMv_val0 sub16 Ck
          · have hgt : k < n := lt_of_le_of_ne hkn (Ne.symm hnk)
            simp [hnk, not_le.mpr hgt]
        have hsum_k (r s : Polynomial K) (hr : ∀ j < k, r.coeff j = 0) :
            (r * s).coeff k = r.coeff k * s.eval 0 := by
          rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (k, 0) ∈ Finset.antidiagonal k by simp)]
          have hrest : ∑ x ∈ (Finset.antidiagonal k).erase (k, 0), r.coeff x.1 * s.coeff x.2 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
              have hne := (Finset.mem_erase.mp hx).1
              have hlt : x.1 < k := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
              rw [hr x.1 hlt, zero_mul]
          rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
        refine ⟨R, fun j' hj' ↦ ?_, ?_, fun ε hsub_d hRd ↦ ?_⟩
        · dsimp only [R, SmoothRat.add]
          rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
          have hs1 : ∑ x ∈ Finset.antidiagonal j', T.num.coeff x.1 * R₀.den.coeff x.2 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hle : x.1 ≤ j' := by have := Finset.mem_antidiagonal.mp hx; omega
              rw [hT_lt x.1 (lt_of_le_of_lt hle hj'), zero_mul]
          have hs2 : ∑ x ∈ Finset.antidiagonal j', R₀.num.coeff x.1 * T.den.coeff x.2 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hle : x.1 ≤ j' := by have := Finset.mem_antidiagonal.mp hx; omega
              rw [hR₀_lt x.1 (lt_of_le_of_lt hle hj'), zero_mul]
          rw [hs1, hs2, add_zero]
        · have hRk : R.num.coeff k / R.den.eval 0 = T.num.coeff k / T.den.eval 0 + R₀.num.coeff k / R₀.den.eval 0 := by
            dsimp only [R, SmoothRat.add]
            rw [Polynomial.coeff_add, hsum_k T.num R₀.den hT_lt, hsum_k R₀.num T.den hR₀_lt, Polynomial.eval_mul]
            have hTd0 := T.hden0; have hR0d0 := R₀.hden0; field_simp [hTd0, hR0d0]
          rw [hRk, hT_k, hR₀_k]
          by_cases hnk : n = k
          · subst hnk; simp [hn]
          · simp [hnk, Finset.mem_insert, Ne.symm hnk]
        · dsimp only [R, SmoothRat.add] at hRd
          rw [Polynomial.eval_mul] at hRd
          have hTd := left_ne_zero_of_mul hRd
          have hR0d := right_ne_zero_of_mul hRd
          have hAdd : R.evalAt ε = T.evalAt ε + R₀.evalAt ε := by
            unfold R SmoothRat.add SmoothRat.evalAt; simp only [Polynomial.eval_add, Polynomial.eval_mul]
            field_simp [hTd, hR0d]
          have hTev : T.evalAt ε = ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n) := by
            dsimp only [T, termSR]
            unfold SmoothRat.mul SmoothRat.powX SmoothRat.evalAt
            simp only [Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_mul]
            rw [mul_div_assoc, ← SmoothRat.evalAt, SmoothRat.evalMv_evalAt sub16 (pW.coeff n) ε hsub_d]
            rfl
          rw [Finset.sum_insert hn, hAdd, hTev, hR₀_ev ε hsub_d hR0d]
    obtain ⟨R, hR_lt, hR_k, hR_ev⟩ := hsum_exists pW.support fun n hn ↦ by
      by_contra hlt; push Not at hlt
      exact (Polynomial.mem_support_iff.mp hn) (hCk_lt n hlt)
    let bad0 : Polynomial K := (∏ i : Fin 16, (sub16 i).den) * (∏ v : Vertex 4, (SmoothRat.lowerFaceSR (aCurve d) 0 v).den)
    have hbad0_ne : bad0 ≠ 0 := mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ (sub16 i).hden0 (by rw [h0, Polynomial.eval_zero]))
      (Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (SmoothRat.lowerFaceSR (aCurve d) 0 v).hden0 (by rw [h0, Polynomial.eval_zero]))
    have hpoly0 : R.num * (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) W₀).den =
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) W₀).num * R.den := by
      refine smoothRat_poly_eq_of_cofinite bad0 hbad0_ne fun ε hb hRd _ ↦ ?_
      simp only [bad0, Polynomial.eval_mul, Polynomial.eval_prod] at hb
      have hsub_d : ∀ i, (sub16 i).den.eval ε ≠ 0 := fun i ↦
        Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hb) i (Finset.mem_univ i)
      have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d) 0 v).den.eval ε ≠ 0 := fun v ↦
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb) v (Finset.mem_univ v)
      rw [hR_ev ε hsub_d hRd, SmoothRat.evalMv_evalAt _ _ ε hlow_d]
      have hsum_eq : ∑ n ∈ pW.support, ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n) =
          (pW.map (eval (fun i ↦ (sub16 i).evalAt ε))).eval ε := by
        rw [Polynomial.eval_eq_sum_range' (n := pW.natDegree + 1)
          (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
        rw [← Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn)))]
        · refine Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_map, mul_comm]
        · intro n _ hns; rw [Polynomial.coeff_map, Polynomial.notMem_support_iff.mp hns, map_zero, zero_mul]
      rw [hsum_eq, map_eval_evalLinPoly aL bL W₀ (fun i ↦ (sub16 i).evalAt ε)]
      have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aL v))
          (eval (fun i ↦ (sub16 i).evalAt ε) (bL v))) W₀).den = 1 := by
        simp [SmoothRat.evalMv, SmoothRat.lin]
      have hlin_ev : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aL v))
          (eval (fun i ↦ (sub16 i).evalAt ε) (bL v))) W₀).num.eval ε =
          eval (fun v ↦ eval (fun i ↦ (sub16 i).evalAt ε) (aL v) + eval (fun i ↦ (sub16 i).evalAt ε) (bL v) * ε) W₀ := by
        have h1 := SmoothRat.evalMv_evalAt (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aL v))
            (eval (fun i ↦ (sub16 i).evalAt ε) (bL v))) W₀ ε (fun _ ↦ by simp [SmoothRat.lin])
        rw [SmoothRat.evalAt, hden1, Polynomial.eval_one, div_one] at h1
        simpa [SmoothRat.evalAt_lin] using h1
      rw [hlin_ev]
      have harg : (fun v ↦ eval (fun i ↦ (sub16 i).evalAt ε) (aL v) + eval (fun i ↦ (sub16 i).evalAt ε) (bL v) * ε) =
          Function.update (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d) 0 v).evalAt ε) (lagW3 0) 0 := by
        funext v; by_cases hv0 : Cube.weight v = 0
        · have hneL : v ≠ lagW3 0 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv0; omega
          rw [Function.update_of_ne hneL]
          have hlt : Cube.weight (Fin.insertNth 0 false v) < 4 := by rw [weight_insertNth_false_eq]; omega
          simp only [aL, aLK0, bL, bLK0, hv0, ↓reduceIte, map_zero, zero_mul, add_zero, eval_X, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, sub16, SmoothRat.evalAt_const, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) < 4 by omega, Fin.val_zero]
        · by_cases hv1 : Cube.weight v = 1
          · have hneL : v ≠ lagW3 0 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv1; omega
            rw [Function.update_of_ne hneL]
            have hlt : Cube.weight (Fin.insertNth 0 false v) < 4 := by rw [weight_insertNth_false_eq]; omega
            have hw1_id : w1Idx5 ⟨Fin.insertNth 0 false v, hlt⟩ = (lagW1Idx v).succ := by clear hv0 hneL; revert v hlt hv1; decide
            simp only [aL, aLK0, bL, bLK0, hv0, hv1, ↓reduceIte, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hw1_id, SmoothRat.evalAt_lin]
            cases isStage2
            · simp [sub16, SmoothRat.evalAt_const, SmoothRat.evalAt_lin, gDv, gDvK0]
            · simp only [↓reduceIte, eval_X, sub16, Fin.val_one, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) < 4 by omega, SmoothRat.evalAt_const, SmoothRat.evalAt_lin]
              have hcond : 3 + (lagW1Idx v).1 ≠ 0 ∧ 3 + (lagW1Idx v).1 ≠ 1 ∧ 3 + (lagW1Idx v).1 ≠ 2 ∧ 3 + (lagW1Idx v).1 < 7 := by omega
              simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, ↓reduceIte, ↓reduceDIte, SmoothRat.evalAt_const]
              have hidx : (⟨3 + (lagW1Idx v).1 - 3 + 1, by omega⟩ : Fin 5) = (lagW1Idx v).succ := Fin.ext (by dsimp; omega)
              rw [hidx]; exact (SmoothRat.evalAt_lin _ _ _).symm
          · by_cases hv2 : Cube.weight v = 2
            · have hneL : v ≠ lagW3 0 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv2; omega
              rw [Function.update_of_ne hneL]
              have hlt : Cube.weight (Fin.insertNth 0 false v) < 4 := by rw [weight_insertNth_false_eq]; omega
              have hbit0 : Fin.insertNth (α := fun _ ↦ Bool) 0 false v 0 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 false v
              have hrem : Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 0 false v) = v := Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 false v
              simp only [aL, aLK0, bL, bLK0, hv0, hv1, hv2, ↓reduceIte, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hbit0, Bool.false_eq_true, hrem, SmoothRat.evalAt_lin]
              by_cases hs : (lagW2Idx v).1 < 3
              · have hcond : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 ∧
                    ¬ 7 + (lagW2Idx v).1 < 7 ∧ 7 + (lagW2Idx v).1 < 10 := by omega
                have hfin : (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
                simp [hs, sub16, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hfin, SmoothRat.evalAt_const, SmoothRat.evalAt_lin]
              · have hcond : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 ∧
                    ¬ 7 + (lagW2Idx v).1 < 7 ∧ ¬ 7 + (lagW2Idx v).1 < 10 ∧ 7 + (lagW2Idx v).1 < 13 := by omega
                have hfin : (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
                cases isStage2
                · simp [hs, sub16, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2, hfin, SmoothRat.evalAt_const, SmoothRat.evalAt_lin]
                · simp [hs, sub16, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2, hfin, SmoothRat.evalAt_lin]
            · by_cases hv3 : Cube.weight v = 3
              · by_cases hm0 : lagW3Idx v = 0
                · have hv_eq : v = lagW3 0 := by rw [← lagW3_lagW3Idx hv3, hm0]
                  subst hv_eq; simp [aL, aLK0, bL, bLK0, hv0, hv1, hv2, hv3, hm0]
                · have hneL : v ≠ lagW3 0 := fun hL' ↦ hm0 (by rw [hL', lagW3Idx_lagW3])
                  rw [Function.update_of_ne hneL]
                  have hlt : Cube.weight (Fin.insertNth 0 false v) < 4 := by rw [weight_insertNth_false_eq]; omega
                  have hbit0 : Fin.insertNth (α := fun _ ↦ Bool) 0 false v 0 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 false v
                  have hidx := u0Idx5_insertNth_false_zero v hv3
                  have hcond : 12 + (lagW3Idx v).1 ≠ 0 ∧ 12 + (lagW3Idx v).1 ≠ 1 ∧ 12 + (lagW3Idx v).1 ≠ 2 ∧
                      ¬ 12 + (lagW3Idx v).1 < 7 ∧ ¬ 12 + (lagW3Idx v).1 < 10 ∧ ¬ 12 + (lagW3Idx v).1 < 13 := by
                    have : (lagW3Idx v).1 ≥ 1 := Nat.pos_of_ne_zero fun h0' ↦ hm0 (Fin.ext h0'); omega
                  have hfin : (⟨12 + (lagW3Idx v).1 - 12, by omega⟩ : Fin 4) = lagW3Idx v := Fin.ext (by dsimp; omega)
                  simp only [aL, aLK0, bL, bLK0, hv0, hv1, hv2, hv3, hm0, ↓reduceIte, map_zero, zero_mul, add_zero, eval_X, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hbit0, Bool.false_eq_true, hidx, sub16, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2, hfin, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) < 4 by omega]
              · have hle := Cube.CountingCompletion.weight_le v
                have h4v : Cube.weight v = 4 := by omega
                have hT : v = top4V := (weight_eq_four_iff v).mp h4v
                subst hT
                have hlt : ¬ Cube.weight (Fin.insertNth 0 false top4V) < 4 := by decide
                simp only [aL, aLK0, bL, bLK0, hv0, hv1, hv2, hv3, ↓reduceIte, map_zero, zero_mul, add_zero, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, SmoothRat.evalAt_const, Function.update_of_ne (lagW3_ne_top4V 0).symm]
      rw [harg, eval_update_solveWronskian_self hMA (lagW3 0)]
    refine ⟨smoothRat_coeff_eq_zero_of_poly_eq hpoly0 hR_lt, ?_⟩
    rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpoly0 hR_lt, hR_k, if_pos (Polynomial.mem_support_iff.mpr hCk_ne)]
    dsimp only [Wlow0Poly, Wlow0PolyK0]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, mul_div_cancel_left₀ _ (pow_ne_zero _ hDβ_g)]
    have hDβ_g' : eval g (DβK0 P isStage2) ≠ 0 := hDβ_g
    congr 2; funext i; dsimp only [sub16, sub16Low0, sub16Low0K0, Dβ]
    by_cases h0' : i.1 = 0
    · simp only [h0', ↓reduceIte, SmoothRat.val0_const, map_mul, eval_X, gX₀, gX₀K0]; field_simp [hDβ_g']
    · by_cases h1' : i.1 = 1
      · simp [h1', SmoothRat.val0_const, gX₁, gX₁K0, hDβ_g']
      · by_cases h2' : i.1 = 2
        · simp [h2', SmoothRat.val0_const, gX₂, gX₂K0, hDβ_g']
        · by_cases h3' : i.1 < 7
          · simp only [h0', h1', h2', h3', ↓reduceIte, ↓reduceDIte]
            cases isStage2
            · simp [SmoothRat.val0_const, gDv, gDvK0]
            · simp only [↓reduceIte, SmoothRat.val0_const, map_mul, eval_X, gDv, gDvK0]; field_simp [hDβ_g']
          · by_cases h4' : i.1 < 10
            · simp only [h0', h1', h2', h3', h4', ↓reduceIte, ↓reduceDIte, SmoothRat.val0_const, map_mul, eval_X, gDe, gDeK0]; field_simp [hDβ_g']
            · by_cases h5' : i.1 < 13
              · simp only [h0', h1', h2', h3', h4', h5', ↓reduceIte, ↓reduceDIte]
                cases isStage2
                · simp only [Bool.false_eq_true, ↓reduceIte, SmoothRat.val0_const, map_mul, eval_X, gDe, gDeK0]; field_simp [hDβ_g']
                · simp only [↓reduceIte, SmoothRat.val0_lin, map_mul, eval_X, gX₂, gX₂K0]; field_simp [hDβ_g']
              · simp only [h0', h1', h2', h3', h4', h5', ↓reduceIte, ↓reduceDIte]
                set r : Fin 4 := ⟨i.1 - 12, by omega⟩
                have hadd0 : (SmoothRat.add (rootSR r) (SmoothRat.powX k (d r))).val0 = (rootSR r).val0 := by
                  unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k ≠ 0), (rootSR r).hden0]
                rw [hadd0]; dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0, tNumK0, DβK0]
                simp only [Polynomial.eval_mul, Polynomial.eval_neg, map_mul, map_neg, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
                have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                have hβden1 : (βSR r).den = 1 := by
                  dsimp only [βSR]; rw [show base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) from funext (hbase_eq_lin g r)]
                  simp [SmoothRat.evalMv, SmoothRat.lin]
                have hαv := hαPoly_ev g r; have hβv := hβPoly_ev g r
                rw [hαv, hβv]; dsimp only [SmoothRat.val0]; simp only [hβden1, Polynomial.eval_one, div_one, mul_one]
                have hαd := (αSR r).hden0; have hβn := hβ_num0 r; dsimp only [αSR, βSR, A, base, gX₀, gX₁, gX₂, gDv, gE0, gDe0, gDe, gW] at hαd hβn ⊢; field_simp [hαd, hβn, hpr]
  -- Finish `hAup4_ne`!
  have hAup4_ne (z0_val : K) : Aup4 z0_val ≠ 0 := by
    have hup_ev (y : Fin 4 → K) (z : Fin 4 → K) (hz : ∀ s : Fin 3, z (r_kill.succAbove s) = y s.succ) :
        eval g (upPolyA y) = (eval g Dβ) ^ A.totalDegree * eval z (Aup4 (y 0)) := by
      dsimp only [upPolyA, upPolyAK0, Aup4]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, eval_aeval_eq]; congr 1
      have hDβ_g' : eval g (DβK0 P isStage2) ≠ 0 := hDβ_g
      have harg : (fun v ↦ eval g (upSubBase y v) / eval g Dβ) = (fun v ↦ eval z (upRSub (y 0) v)) := by
        funext v; dsimp only [Dβ]; unfold upSubBase upSubBaseK0 upRSub upRSubK0
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · rw [dif_pos hv, dif_pos hv]
          by_cases h0' : Cube.weight (Fin.insertNth r_kill.succ true v) = 0
          · simp only [h0', ↓reduceIte, map_mul, eval_X, eval_C, gX₀K0]; field_simp [hDβ_g']
          · by_cases h1' : Cube.weight (Fin.insertNth r_kill.succ true v) = 1
            · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, eval_C, gX₁K0]; field_simp [hDβ_g']
            · by_cases h2' : Cube.weight (Fin.insertNth r_kill.succ true v) = 2
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true
                · cases isStage2
                  · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gE0K0, gX₂K0]; field_simp [hDβ_g']
                  · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, ↓reduceIte, map_mul, eval_X, eval_C, gE0K0]; field_simp [hDβ_g']
                · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gX₂K0]; field_simp [hDβ_g']
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true
                · simp only [h0', h1', h2', hb, ↓reduceIte, map_mul, eval_X, eval_C, gWK0]; field_simp [hDβ_g']
                · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte]
                  set r' := u0Idx5 ⟨Fin.insertNth r_kill.succ true v, hv⟩
                  dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod, eval_C]
                  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r')]
                  have hpr : (∏ s ∈ Finset.univ.erase r', eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                  field_simp [hβ_g r', hpr]
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · rw [if_pos h4, if_pos h4]
            by_cases hm0 : lagW3Idx v = 0
            · rw [dif_pos hm0]; simp only [map_mul, eval_C, hm0]; field_simp [hDβ_g']
            · rw [dif_neg hm0]; simp only [map_mul, eval_C, eval_X]
              have hdiv : y (lagW3Idx v) * eval g (DβK0 P isStage2) / eval g (DβK0 P isStage2) = y (lagW3Idx v) := by field_simp [hDβ_g']
              rw [hdiv, hz ⟨(lagW3Idx v).1 - 1, by omega⟩]
              congr 1; ext; simp; have : (lagW3Idx v).1 ≥ 1 := Nat.pos_of_ne_zero fun h' ↦ hm0 (Fin.ext h'); omega
          · rw [if_neg h4, if_neg h4]; simp
      rw [harg]
    intro h0
    let zu : Fin 4 → K := fun s ↦ if h : s = r_kill then 0 else u_up (if hlt : s < r_kill then ⟨s.1, by omega⟩ else ⟨s.1 - 1, by omega⟩)
    let zv : Fin 4 → K := fun s ↦ if h : s = r_kill then 0 else v_up (if hlt : s < r_kill then ⟨s.1, by omega⟩ else ⟨s.1 - 1, by omega⟩)
    have hzu_s (s : Fin 3) : zu (r_kill.succAbove s) = u_up s := by
      dsimp only [zu]; rw [dif_neg (Fin.succAbove_ne r_kill s)]; exact congrArg u_up (succAbove_invK0 r_kill s)
    have hzv_s (s : Fin 3) : zv (r_kill.succAbove s) = v_up s := by
      dsimp only [zv]; rw [dif_neg (Fin.succAbove_ne r_kill s)]; exact congrArg v_up (succAbove_invK0 r_kill s)
    have hlin_up (w : Fin 3 → K) :
        eval g (upPolyA ![z0_val, w 0, w 1, w 2]) =
          (1 - z0_val) * eval g (upPolyA ![0, w 0, w 1, w 2]) + z0_val * eval g (upPolyA ![1, w 0, w 1, w 2]) := by
      dsimp only [upPolyA, upPolyAK0]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, clearEvalMv_eval _ _ _ _ hDβ_g, clearEvalMv_eval _ _ _ _ hDβ_g]
      have harg_c (c : K) : (fun v ↦ eval g (upSubBase ![c, w 0, w 1, w 2] v) / eval g Dβ) =
          Function.update (fun v ↦ eval g (upSubBase ![0, w 0, w 1, w 2] v) / eval g Dβ) (lagW3 0) c := by
        funext v; by_cases hv : v = lagW3 0
        · subst hv; rw [Function.update_self]; dsimp only [Dβ]; unfold upSubBase upSubBaseK0
          have hwt : Cube.weight (Fin.insertNth r_kill.succ true (lagW3 0)) = 4 := by
            rw [weight_insertNth_true_eq']; decide
          have hDβ_g' : eval g (DβK0 P isStage2) ≠ 0 := hDβ_g
          simp [hwt, lagW3Idx_lagW3, hDβ_g']
        · rw [Function.update_of_ne hv]; unfold upSubBase upSubBaseK0
          by_cases h1 : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
          · rw [dif_pos h1, dif_pos h1]
          · rw [dif_neg h1, dif_neg h1]
            by_cases h2 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
            · rw [if_pos h2, if_pos h2]
              have hne0 : lagW3Idx v ≠ 0 := fun h0' ↦ hv (by
                have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
                rw [← lagW3_lagW3Idx h3, h0'])
              have heq : (![c, w 0, w 1, w 2] : Fin 4 → K) (lagW3Idx v) = (![0, w 0, w 1, w 2] : Fin 4 → K) (lagW3Idx v) := by
                generalize hidx : lagW3Idx v = m; fin_cases m
                · exact absurd hidx hne0
                · rfl
                · rfl
                · rfl
              rw [heq]
            · rw [if_neg h2, if_neg h2]
      rw [harg_c z0_val, harg_c 1]
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 0))
        (fun v ↦ eval g (upSubBase ![0, w 0, w 1, w 2] v) / eval g Dβ) z0_val
      have h2 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 0))
        (fun v ↦ eval g (upSubBase ![0, w 0, w 1, w 2] v) / eval g Dβ) 1
      have h0' : Function.update (fun v ↦ eval g (upSubBase ![0, w 0, w 1, w 2] v) / eval g Dβ) (lagW3 0) 0 =
          (fun v ↦ eval g (upSubBase ![0, w 0, w 1, w 2] v) / eval g Dβ) := by
        rw [← harg_c 0]
      rw [h0'] at h1 h2
      linear_combination (eval g Dβ) ^ A.totalDegree * (h1 - z0_val * h2)
    have hu_z0 : eval g (upPolyA ![z0_val, u_up 0, u_up 1, u_up 2]) = 0 := by
      rw [hup_ev ![z0_val, u_up 0, u_up 1, u_up 2] zu (fun s ↦ by rw [hzu_s s]; fin_cases s <;> rfl)]
      simp [h0]
    have hv_z0 : eval g (upPolyA ![z0_val, v_up 0, v_up 1, v_up 2]) = 0 := by
      rw [hup_ev ![z0_val, v_up 0, v_up 1, v_up 2] zv (fun s ↦ by rw [hzv_s s]; fin_cases s <;> rfl)]
      simp [h0]
    rw [hlin_up u_up] at hu_z0; rw [hlin_up v_up] at hv_z0
    apply hdetUp_g; dsimp only [detUpPoly]; rw [map_sub, map_mul, map_mul]
    by_cases hz1 : z0_val = 0
    · rw [hz1] at hu_z0 hv_z0; simp at hu_z0 hv_z0; rw [hu_z0, hv_z0]; ring
    · have hcomb : z0_val * (eval g (upPolyA ![0, u_up 0, u_up 1, u_up 2]) * eval g (upPolyA ![1, v_up 0, v_up 1, v_up 2]) -
          eval g (upPolyA ![0, v_up 0, v_up 1, v_up 2]) * eval g (upPolyA ![1, u_up 0, u_up 1, u_up 2])) = 0 := by
        linear_combination eval g (upPolyA ![0, u_up 0, u_up 1, u_up 2]) * hv_z0 -
          eval g (upPolyA ![0, v_up 0, v_up 1, v_up 2]) * hu_z0
      exact (mul_eq_zero.mp hcomb).resolve_left hz1
  -- Shared final contradiction helper: given `d_base : Fin 4 → K` (with `∀ j ≠ r_kill, d_base j ≠ 0`) and
  -- `z0_val : K`, `m₀ ≤ k`, such that for TWO values `d₁ ≠ d₂` (both nonzero!) of `d r_kill`:
  -- `z_0(d_i)` is well-defined at order `m₀` with `.val0 = z0_val`, `W4(z) ≠ 0`, and `Aup4 z0_val (z) ≠ 0`,
  -- derive `False` via `smoothRat_upper_cross_eq` + `eval_solveWronskian_eq_zero_of_two_points`!
  have hfinish (d_base : Fin 4 → K) (hd_other : ∀ j ≠ r_kill, d_base j ≠ 0) (z0_val : K) (m₀ : ℕ) (hm₀_le : m₀ ≤ k)
      (hW4_ne_d : eval (fun r ↦ cMob r / d_base r + bMob r) W4 ≠ 0)
      (hAup_ne_d : eval (fun r ↦ cMob r / d_base r + bMob r) (Aup4 z0_val) ≠ 0)
      (hz0_of_drk : ∀ dr : K, dr ≠ 0 →
        let d' := Function.update d_base r_kill dr
        let A0 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A
        let B0 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) P
        ∃ (hA_lt : ∀ j < m₀, A0.num.coeff j = 0) (hB_lt : ∀ j < m₀, B0.num.coeff j = 0) (hAm : A0.num.coeff m₀ ≠ 0),
          (SmoothRat.solveOrderK m₀ A0 B0 hA_lt hB_lt hAm).val0 = z0_val) : False := by
    cases hc : checkAupOnly with
    | true =>
      have hst : isStage2 = false := hchk_stage hc
      have hAup_subW1_zero : aeval (subW1 (K := K)) (upperA4 (polyFn P) r_kill.succ) = 0 := by
        simpa [hst, hc] using hGoal
      let dr : K := 1
      have hdr : dr ≠ 0 := one_ne_zero
      let d' := Function.update d_base r_kill dr
      have hd'_ne (r : Fin 4) : d' r ≠ 0 := by
        by_cases hr : r = r_kill
        · subst hr; simp [d', hdr]
        · simp [d', Function.update_of_ne hr, hd_other r hr]
      obtain ⟨hA0_lt, hB0_lt, hA0_m, hz0_eq⟩ := hz0_of_drk dr hdr
      let zSR0 := SmoothRat.solveOrderK m₀
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A)
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) P) hA0_lt hB0_lt hA0_m
      let zSR (f : Fin 5) : SmoothRat K :=
        f.cases zSR0 (fun r ↦ SmoothRat.solveOrderK k
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') r.succ) A)
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') r.succ) P)
          (hzSucc_props d' hd'_ne r).choose
          (hzSucc_props d' hd'_ne r).choose_spec.choose
          (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose)
      let u := cMob r_kill / dr + bMob r_kill
      let z_vec := Function.update (fun r ↦ cMob r / d_base r + bMob r) r_kill u
      have hzSR_val0_0 : (zSR 0).val0 = z0_val := hz0_eq
      have hzSR_val0_s (r : Fin 4) : (zSR r.succ).val0 = z_vec r := by
        have h1 := (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose_spec
        dsimp only [zSR]; rw [Fin.cases_succ, h1]; dsimp only [z_vec, d', u]
        by_cases hr : r = r_kill
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      have hupR_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ v).val0) =
          (fun v ↦ eval z_vec (upRSub z0_val v)) := by
        funext v; unfold SmoothRat.upperFaceSR upRSub upRSubK0
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · rw [dif_pos hv, dif_pos hv]; dsimp only [aCurve]
          split_ifs with h0' h1' h2' hb
          · simp [SmoothRat.val0_const, gX₀, gX₀K0]
          · simp [SmoothRat.val0_lin, gX₁, gX₁K0]
          · simp [SmoothRat.val0_lin, gE0, gE0K0]
          · simp [SmoothRat.val0_lin, gX₂, gX₂K0]
          · simp [SmoothRat.val0_const, gW, gWK0]
          · set r' := u0Idx5 ⟨Fin.insertNth r_kill.succ true v, hv⟩
            have hadd0 : (SmoothRat.add (rootSR r') (SmoothRat.powX k (d' r'))).val0 = (rootSR r').val0 := by
              unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k ≠ 0), (rootSR r').hden0]
            rw [hadd0, eval_C]; dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0]
            simp only [Polynomial.eval_mul, Polynomial.eval_neg]
            have hβden1 : (βSR r').den = 1 := by
              dsimp only [βSR]; rw [show base r' = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r') (aL v)) (eval (g ∘ embLow r') (bL v)) from funext (hbase_eq_lin g r')]
              simp [SmoothRat.evalMv, SmoothRat.lin]
            rw [hαPoly_ev g r', hβPoly_ev g r']; dsimp only [SmoothRat.val0]; simp only [hβden1, Polynomial.eval_one, div_one, mul_one]
            have hαd := (αSR r').hden0; have hβn := hβ_num0 r'; dsimp only [αSR, βSR, A, base, gX₀, gX₁, gX₂, gDv, gE0, gDe0, gDe, gW] at hαd hβn ⊢; field_simp [hαd, hβn]
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · rw [if_pos h4, if_pos h4]
            have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
            rw [missCoord_insertNth_true_eq r_kill.succ v h3]
            by_cases hm0 : lagW3Idx v = 0
            · rw [dif_pos hm0, hm0, succAbove_succ_zero r_kill, eval_C]; exact hzSR_val0_0
            · rw [dif_neg hm0, eval_X, succAbove_succ_ne_zero r_kill (lagW3Idx v) hm0, hzSR_val0_s]
          · rw [if_neg h4, if_neg h4, SmoothRat.val0_const, map_zero]
      have hupR_indep (v : Vertex 4) :
          eval z_vec (upRSub z0_val v) = eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v) := by
        unfold upRSub upRSubK0
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · rw [dif_pos hv]
          by_cases h0' : Cube.weight (Fin.insertNth r_kill.succ true v) = 0
          · simp [h0']
          · by_cases h1' : Cube.weight (Fin.insertNth r_kill.succ true v) = 1
            · simp [h0', h1']
            · by_cases h2' : Cube.weight (Fin.insertNth r_kill.succ true v) = 2
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
        · rw [dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · rw [if_pos h4]; by_cases hm0 : lagW3Idx v = 0
            · rw [dif_pos hm0]; simp
            · rw [dif_neg hm0]; simp [z_vec, Function.update_of_ne (Fin.succAbove_ne r_kill _)]
          · rw [if_neg h4]; simp
      let U_A := SmoothRat.evalMv (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ) A
      have hUA_num_ne : U_A.num ≠ 0 := by
        intro h0
        have hv0 := SmoothRat.evalMv_val0 (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ) A
        rw [hupR_eq] at hv0
        have harg : (fun v ↦ eval z_vec (upRSub z0_val v)) = (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v)) :=
          funext hupR_indep
        rw [harg, ← eval_aeval_eq] at hv0
        have hval0 : U_A.val0 = 0 := by unfold SmoothRat.val0; rw [h0, Polynomial.eval_zero, zero_div]
        exact hAup_ne_d (by rw [← hv0]; exact hval0)
      have hlowA_ne (f : Fin 5) : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num ≠ 0 := by
        refine f.cases ?_ (fun r ↦ ?_)
        · intro h0; apply hA0_m; rw [h0, Polynomial.coeff_zero]
        · intro h0; apply (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose; rw [h0, Polynomial.coeff_zero]
      let badPoly : Polynomial K :=
        Polynomial.X *
        (∏ w : Cube.InitialVertex 4, (aCurve d' w).den) *
        (∏ f : Fin 5, (zSR f).den) *
        (∏ f : Fin 5, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num) *
        U_A.num
      have hbad_ne : badPoly ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_) ?_) hUA_num_ne
        · exact Finset.prod_ne_zero_iff.mpr fun w _ h0 ↦ (aCurve d' w).hden0 (by rw [h0, Polynomial.eval_zero])
        · exact Finset.prod_ne_zero_iff.mpr fun f _ h0 ↦ (zSR f).hden0 (by rw [h0, Polynomial.eval_zero])
        · exact Finset.prod_ne_zero_iff.mpr fun f _ ↦ hlowA_ne f
      obtain ⟨ε, hε⟩ : ∃ ε : K, badPoly.eval ε ≠ 0 := by
        by_contra hall; push Not at hall
        have hsub : (Set.univ : Set K) ⊆ ↑badPoly.roots.toFinset := fun x _ ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr (hall x))
        exact Set.infinite_univ (badPoly.roots.toFinset.finite_toSet.subset hsub)
      simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hε
      have hε0 : ε ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))
      have ha_d (w : Cube.InitialVertex 4) : (aCurve d' w).den.eval ε ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))) w (Finset.mem_univ w)
      have hz_d (f : Fin 5) : (zSR f).den.eval ε ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε))) f (Finset.mem_univ f)
      have hlowA_ev (f : Fin 5) : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num.eval ε ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hε)) f (Finset.mem_univ f)
      have hUA_ev : U_A.num.eval ε ≠ 0 := right_ne_zero_of_mul hε
      let a_ε : Cube.InitialData 4 K := fun w ↦ (aCurve d' w).evalAt ε
      have ha_w1 : a_ε = aW1 (gX₁ g) a_ε := by
        funext w; unfold aW1; split_ifs with h1
        · dsimp only [a_ε, aCurve]; rw [if_neg (by omega), if_pos h1, SmoothRat.evalAt_lin]
          dsimp only [gDv, gDvK0]; rw [hst]; simp
        · rfl
      have hlow_d (f : Fin 5) (v : Vertex 4) : (SmoothRat.lowerFaceSR (aCurve d') f v).den.eval ε ≠ 0 := by
        unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
      have hden_ev (f : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) Q).den.eval ε ≠ 0 := by
        dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d f v)
      have hA_low_ne (f : Fin 5) : eval (lower4 a_ε f) A ≠ 0 := by
        have h1 := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') f) A ε (hlow_d f)
        rw [SmoothRat.lowerFaceSR_evalAt] at h1
        intro h0; rw [h0] at h1; unfold SmoothRat.evalAt at h1
        exact hlowA_ev f ((div_eq_zero_iff.mp h1).resolve_right (hden_ev f A))
      have hslope_ne (f : Fin 5) : slope4 (polyFn P) (lower4 a_ε f) ≠ 0 := by
        have hs : slope4 (polyFn P) (lower4 a_ε f) = eval (lower4 a_ε f) A := by
          unfold slope4 polyFn
          have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a_ε f) 1
          rw [lower4_update_top] at hu ⊢; linear_combination hu
        rw [hs]; exact hA_low_ne f
      have hz_eq (f : Fin 5) : (zSR f).evalAt ε = lowerVal4 (polyFn P) a_ε f := by
        have hsolve : (zSR f).evalAt ε = -eval (lower4 a_ε f) P / eval (lower4 a_ε f) A := by
          cases f using Fin.cases with
          | zero =>
            have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') 0) A ε (hlow_d 0)
            have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') 0) P ε (hlow_d 0)
            rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
            exact (SmoothRat.solveOrderK_evalAt m₀ _ _ hA0_lt hB0_lt hA0_m ε hε0 (hden_ev 0 A) (hden_ev 0 P) (hlowA_ev 0)).trans (by rw [hA_ev, hB_ev])
          | succ r =>
            have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') r.succ) A ε (hlow_d r.succ)
            have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') r.succ) P ε (hlow_d r.succ)
            rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
            exact (SmoothRat.solveOrderK_evalAt k _ _
              (hzSucc_props d' hd'_ne r).choose
              (hzSucc_props d' hd'_ne r).choose_spec.choose
              (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose ε hε0 (hden_ev r.succ A) (hden_ev r.succ P) (hlowA_ev r.succ)).trans (by rw [hA_ev, hB_ev])
        rw [hsolve]; unfold lowerVal4 solve4
        have hs : slope4 (polyFn P) (lower4 a_ε f) = eval (lower4 a_ε f) A := by
          unfold slope4 polyFn
          have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a_ε f) 1
          rw [lower4_update_top] at hu ⊢; linear_combination hu
        rw [hs, lower4_update_top]; rfl
      have hup_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ v).evalAt ε) = upper4 (polyFn P) a_ε r_kill.succ := by
        funext v; unfold SmoothRat.upperFaceSR upper4 ext1
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · simp [hv, a_ε]
        · by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · simp [hv, h4, hz_eq]
          · simp [hv, h4, SmoothRat.evalAt_const]
      have hup_d (v : Vertex 4) : (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ v).den.eval ε ≠ 0 := by
        unfold SmoothRat.upperFaceSR; split_ifs; exact ha_d _; exact hz_d _; simp [SmoothRat.const]
      have hA_up_ne : eval (upper4 (polyFn P) a_ε r_kill.succ) A ≠ 0 := by
        have h1 := SmoothRat.evalMv_evalAt (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ) A ε hup_d
        rw [hup_eq] at h1
        intro h0; rw [h0] at h1; unfold SmoothRat.evalAt at h1
        have hUd : U_A.den.eval ε ≠ 0 := by
          dsimp only [U_A, SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
          exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hup_d v)
        exact hUA_ev ((div_eq_zero_iff.mp h1).resolve_right hUd)
      have hsu_ne : slope4 (polyFn P) (upper4 (polyFn P) a_ε r_kill.succ) ≠ 0 := by
        have h0 : Function.update (upper4 (polyFn P) a_ε r_kill.succ) top4V 0 = upper4 (polyFn P) a_ε r_kill.succ := by
          funext u; by_cases hu : u = top4V
          · subst hu
            have hwt5 : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true top4V) = 5 := by
              rw [weight_insertNth_true_eq', weight_top4V_eq]
            simp [upper4, ext1, hwt5]
          · simp [hu]
        have hs : slope4 (polyFn P) (upper4 (polyFn P) a_ε r_kill.succ) = eval (upper4 (polyFn P) a_ε r_kill.succ) A := by
          have hu := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) a_ε r_kill.succ) 1
          rw [h0] at hu
          change eval (Function.update (upper4 (polyFn P) a_ε r_kill.succ) top4V 1) P -
            eval (Function.update (upper4 (polyFn P) a_ε r_kill.succ) top4V 0) P = eval (upper4 (polyFn P) a_ε r_kill.succ) A
          rw [h0]; linear_combination hu
        rw [hs]; exact hA_up_ne
      have hQ : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
      have hev_ne : eval a_ε (upperA4 (polyFn P) r_kill.succ) ≠ 0 := by
        rw [eval_upperA4 hQ a_ε hslope_ne r_kill.succ]
        exact mul_ne_zero (upperScale4_ne_zero hQ a_ε hslope_ne r_kill.succ) hsu_ne
      apply hev_ne
      rw [ha_w1, ← eval_aeval_subW1, hAup_subW1_zero, map_zero]
    | false =>
    -- Pick two distinct nonzero values `d₁ = 1, d₂ = 2` (in `CharZero K`, `1 ≠ 0, 2 ≠ 0, 1 ≠ 2`!)
    have hrun (dr : K) (hdr : dr ≠ 0) :
        let u := cMob r_kill / dr + bMob r_kill
        let z_vec := Function.update (fun r ↦ cMob r / d_base r + bMob r) r_kill u
        eval (up0OfZ z_vec) P * eval (fun v ↦ eval z_vec (upRSub z0_val v)) A =
          eval (fun v ↦ eval z_vec (upRSub z0_val v)) P * eval (up0OfZ z_vec) A := by
      intro u z_vec
      let d' := Function.update d_base r_kill dr
      have hd'_ne (r : Fin 4) : d' r ≠ 0 := by
        by_cases hr : r = r_kill
        · subst hr; simp [d', hdr]
        · simp [d', Function.update_of_ne hr, hd_other r hr]
      obtain ⟨hA0_lt, hB0_lt, hA0_m, hz0_eq⟩ := hz0_of_drk dr hdr
      let zSR0 := SmoothRat.solveOrderK m₀
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A)
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) P) hA0_lt hB0_lt hA0_m
      let zSR (f : Fin 5) : SmoothRat K :=
        f.cases zSR0 (fun r ↦ SmoothRat.solveOrderK k
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') r.succ) A)
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') r.succ) P)
          (hzSucc_props d' hd'_ne r).choose
          (hzSucc_props d' hd'_ne r).choose_spec.choose
          (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose)
      have hzSR_val0_0 : (zSR 0).val0 = z0_val := hz0_eq
      have hzSR_val0_s (r : Fin 4) : (zSR r.succ).val0 = z_vec r := by
        have h1 := (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose_spec
        dsimp only [zSR]; rw [Fin.cases_succ, h1]; dsimp only [z_vec, d', u]
        by_cases hr : r = r_kill
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      have hcross := SmoothRat.smoothRat_upper_cross_eq h (aCurve d') zSR
        (fun f ↦ by
          refine f.cases ?_ (fun r ↦ ?_)
          · intro h0; apply hA0_m; rw [h0, Polynomial.coeff_zero]
          · intro h0; apply (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose; rw [h0, Polynomial.coeff_zero])
        (fun f ε hε0 ha_d hz_d hA_ne ↦ by
          cases f using Fin.cases with
          | zero =>
            have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d') 0 v).den.eval ε ≠ 0 := fun v ↦ by
              unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
            have hden_ev (Q : MvPolynomial (Vertex 4) K) :
                (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) Q).den.eval ε ≠ 0 := by
              dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
              exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d v)
            have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') 0) A ε hlow_d
            have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') 0) P ε hlow_d
            rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
            exact (SmoothRat.solveOrderK_evalAt m₀ _ _ hA0_lt hB0_lt hA0_m ε hε0 (hden_ev A) (hden_ev P) (by
              intro hnum0; apply hA_ne; rw [← hA_ev]; unfold SmoothRat.evalAt; rw [hnum0, zero_div])).trans (by rw [hA_ev, hB_ev])
          | succ r =>
            have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d') r.succ v).den.eval ε ≠ 0 := fun v ↦ by
              unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
            have hden_ev (Q : MvPolynomial (Vertex 4) K) :
                (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') r.succ) Q).den.eval ε ≠ 0 := by
              dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
              exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d v)
            have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') r.succ) A ε hlow_d
            have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') r.succ) P ε hlow_d
            rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
            exact (SmoothRat.solveOrderK_evalAt k _ _
              (hzSucc_props d' hd'_ne r).choose
              (hzSucc_props d' hd'_ne r).choose_spec.choose
              (hzSucc_props d' hd'_ne r).choose_spec.choose_spec.choose ε hε0 (hden_ev A) (hden_ev P) (by
              intro hnum0; apply hA_ne; rw [← hA_ev]; unfold SmoothRat.evalAt; rw [hnum0, zero_div])).trans (by rw [hA_ev, hB_ev]))
        0 r_kill.succ
      have hup0_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR 0 v).val0) = up0OfZ z_vec := by
        funext v; unfold SmoothRat.upperFaceSR up0OfZ up0OfZK0
        have hwt_t : Cube.weight (Fin.insertNth 0 true v) = Cube.weight v + 1 := weight_insertNth_true_eq' 0 v
        by_cases h0' : Cube.weight v = 0
        · have hlt : Cube.weight (Fin.insertNth 0 true v) < 4 := by omega
          simp only [hlt, ↓reduceDIte, hwt_t, h0', zero_add, show (1 : ℕ) < 4 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, aCurve, gX₁, gX₁K0, SmoothRat.val0_lin]
        · by_cases h1' : Cube.weight v = 1
          · have hlt : Cube.weight (Fin.insertNth 0 true v) < 4 := by omega
            have hb0 : Fin.insertNth (α := fun _ ↦ Bool) 0 true v 0 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 true v
            have he0 := e0Idx5_insertNth_true_zero v h1'
            simp only [hlt, ↓reduceDIte, hwt_t, h0', h1', show (1 + 1 : ℕ) < 4 by omega, show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega, show (1 + 1 : ℕ) = 2 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, aCurve, hb0, he0, gE0, SmoothRat.val0_lin]
          · by_cases h2' : Cube.weight v = 2
            · have hlt : Cube.weight (Fin.insertNth 0 true v) < 4 := by omega
              have hb0 : Fin.insertNth (α := fun _ ↦ Bool) 0 true v 0 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 true v
              have hrem : Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 0 true v) = v := Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 true v
              simp only [hlt, ↓reduceDIte, hwt_t, h0', h1', h2', show (2 + 1 : ℕ) < 4 by omega, show (2 + 1 : ℕ) ≠ 0 by omega, show (2 + 1 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, aCurve, hb0, hrem, gW, SmoothRat.val0_const]
            · by_cases h3' : Cube.weight v = 3
              · have h4 : Cube.weight (Fin.insertNth 0 true v) = 4 := by omega
                have hlt : ¬ Cube.weight (Fin.insertNth 0 true v) < 4 := by omega
                have hmiss := missCoord_insertNth_true_eq 0 v h3'
                simp only [hlt, ↓reduceDIte, h4, h0', h1', h2', h3', show ¬ (4 : ℕ) < 4 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hmiss, Fin.succAbove_zero, hzSR_val0_s]
              · have hle := Cube.CountingCompletion.weight_le v
                have h4v : Cube.weight v = 4 := by omega
                have hlt : ¬ Cube.weight (Fin.insertNth 0 true v) < 4 := by omega
                have hne4 : Cube.weight (Fin.insertNth 0 true v) ≠ 4 := by omega
                simp only [hlt, ↓reduceDIte, hne4, h0', h1', h2', h3', ↓reduceIte, SmoothRat.val0_const]
      have hupR_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR r_kill.succ v).val0) =
          (fun v ↦ eval z_vec (upRSub z0_val v)) := by
        funext v; unfold SmoothRat.upperFaceSR upRSub upRSubK0
        by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
        · rw [dif_pos hv, dif_pos hv]; dsimp only [aCurve]
          split_ifs with h0' h1' h2' hb
          · simp [SmoothRat.val0_const, gX₀, gX₀K0]
          · simp [SmoothRat.val0_lin, gX₁, gX₁K0]
          · simp [SmoothRat.val0_lin, gE0, gE0K0]
          · simp [SmoothRat.val0_lin, gX₂, gX₂K0]
          · simp [SmoothRat.val0_const, gW, gWK0]
          · set r' := u0Idx5 ⟨Fin.insertNth r_kill.succ true v, hv⟩
            have hadd0 : (SmoothRat.add (rootSR r') (SmoothRat.powX k (d' r'))).val0 = (rootSR r').val0 := by
              unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k ≠ 0), (rootSR r').hden0]
            rw [hadd0, eval_C]; dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0]
            simp only [Polynomial.eval_mul, Polynomial.eval_neg]
            have hβden1 : (βSR r').den = 1 := by
              dsimp only [βSR]; rw [show base r' = fun v ↦ SmoothRat.lin (eval (g ∘ embLow r') (aL v)) (eval (g ∘ embLow r') (bL v)) from funext (hbase_eq_lin g r')]
              simp [SmoothRat.evalMv, SmoothRat.lin]
            rw [hαPoly_ev g r', hβPoly_ev g r']; dsimp only [SmoothRat.val0]; simp only [hβden1, Polynomial.eval_one, div_one, mul_one]
            have hαd := (αSR r').hden0; have hβn := hβ_num0 r'; dsimp only [αSR, βSR, A, base, gX₀, gX₁, gX₂, gDv, gE0, gDe0, gDe, gW] at hαd hβn ⊢; field_simp [hαd, hβn]
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
          · rw [if_pos h4, if_pos h4]
            have h3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' r_kill.succ v; omega
            rw [missCoord_insertNth_true_eq r_kill.succ v h3]
            by_cases hm0 : lagW3Idx v = 0
            · rw [dif_pos hm0, hm0, succAbove_succ_zero r_kill, eval_C]; exact hzSR_val0_0
            · rw [dif_neg hm0, eval_X, succAbove_succ_ne_zero r_kill (lagW3Idx v) hm0, hzSR_val0_s]
          · rw [if_neg h4, if_neg h4, SmoothRat.val0_const, map_zero]
      rw [hup0_eq, hupR_eq] at hcross; exact hcross
    have h1 := hrun 1 one_ne_zero
    have h2 := hrun 2 (by norm_num)
    have hu_ne : cMob r_kill / 1 + bMob r_kill ≠ cMob r_kill / 2 + bMob r_kill := by
      intro heq; apply hcMob_ne r_kill
      have h2ne : (2 : K) ≠ 0 := by norm_num
      have hsub : cMob r_kill / 1 - cMob r_kill / 2 = 0 := by linear_combination heq
      field_simp [h2ne] at hsub; linear_combination hsub
    have hupR_indep (u : K) (v : Vertex 4) :
        eval (Function.update (fun r ↦ cMob r / d_base r + bMob r) r_kill u) (upRSub z0_val v) =
          eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v) := by
      unfold upRSub upRSubK0
      by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
      · rw [dif_pos hv]
        by_cases h0' : Cube.weight (Fin.insertNth r_kill.succ true v) = 0
        · simp [h0']
        · by_cases h1' : Cube.weight (Fin.insertNth r_kill.succ true v) = 1
          · simp [h0', h1']
          · by_cases h2' : Cube.weight (Fin.insertNth r_kill.succ true v) = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
      · rw [dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
        · rw [if_pos h4]; by_cases hm0 : lagW3Idx v = 0
          · rw [dif_pos hm0]; simp
          · rw [dif_neg hm0]; simp [Function.update_of_ne (Fin.succAbove_ne r_kill _)]
        · rw [if_neg h4]; simp
    simp only [hupR_indep] at h1 h2
    have hAup_ne' : eval (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v)) A ≠ 0 := by
      rwa [← eval_aeval_eq]
    have hup0_upd (u : K) : up0OfZ (Function.update (fun r ↦ cMob r / d_base r + bMob r) r_kill u) =
        Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) u := by
      funext v; by_cases hv : v = lagW3 r_kill
      · subst hv; dsimp only [up0OfZ, up0OfZK0]
        simp only [weight_lagW3_eq r_kill, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, lagW3Idx_lagW3, Function.update_self]
      · rw [Function.update_of_ne hv]; dsimp only [up0OfZ, up0OfZK0]
        by_cases h0' : Cube.weight v = 0
        · simp only [h0', ↓reduceIte]
        · by_cases h1' : Cube.weight v = 1
          · simp only [h0', h1', ↓reduceIte]
          · by_cases h2' : Cube.weight v = 2
            · simp only [h0', h1', h2', ↓reduceIte]
            · by_cases h3' : Cube.weight v = 3
              · simp only [h0', h1', h2', h3', ↓reduceIte]
                have hne : lagW3Idx v ≠ r_kill := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
                rw [Function.update_of_ne hne]
              · simp only [h0', h1', h2', h3', ↓reduceIte]
    rw [hup0_upd] at h1 h2
    have htop0 : up0OfZ (fun r ↦ cMob r / d_base r + bMob r) top4V = 0 := by
      simp [up0OfZ, up0OfZK0, weight_top4V_eq]
    have hcross12 : eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 1 + bMob r_kill)) P *
        eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 2 + bMob r_kill)) A =
      eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 2 + bMob r_kill)) P *
        eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 1 + bMob r_kill)) A := by
      apply mul_left_cancel₀ hAup_ne'
      linear_combination eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 2 + bMob r_kill)) A * h1 -
        eval (Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) (cMob r_kill / 1 + bMob r_kill)) A * h2
    have hWk0 := eval_solveWronskian_eq_zero_of_two_points hMA r_kill htop0 hu_ne hcross12
    rw [← hW4_ev hc] at hWk0; exact hW4_ne_d hWk0
  -- **CASE SPLIT ON `A0Low0Poly_raw = 0`!**
  by_cases hA0_z : A0Low0Poly_raw = 0
  · -- **CASE 2 (`A0Low0Poly_raw = 0`)**: Extract Branch 2 factorization `topA = (X 0 - X 1) * HA, topB = (X 0 - X 1) * HB`!
    have hB2 : r_kill ≠ 0 ∧ r_kill ≠ 1 ∧ ∀ x₀ x₁ x₂ : K,
        ∃ HA HB : MvPolynomial (Fin 4) K,
          HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
          topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB := by
      rcases hlower0_indep with ⟨x₀, x₁, x₂, w, hβw, hAw⟩ | hB2
      · exfalso
        let gw : Fin 24 → K := fun i ↦
          if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂
          else if i.1 < 8 then 0 else if i.1 < 12 then x₂ else if i.1 < 18 then 0 else w ⟨i.1 - 18, by omega⟩
        have hβ_gw (r : Fin 4) : eval gw (βPoly r) = eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) := by
          rw [hβPoly_ev]
          have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ gw) (gX₁ gw) (gX₂ gw) (gDv gw) (gE0 gw) (gDe0 gw) (gDe gw) (gW gw) r)
              (pderiv (lagW3 0) A)).den = 1 := by
            rw [show baseLowerSRK0 (gX₀ gw) (gX₁ gw) (gX₂ gw) (gDv gw) (gE0 gw) (gDe0 gw) (gDe gw) (gW gw) r =
                fun v ↦ SmoothRat.lin (eval (gw ∘ embLow r) (aL v)) (eval (gw ∘ embLow r) (bL v)) from funext (hbase_eq_lin gw r)]
            simp [SmoothRat.evalMv, SmoothRat.lin]
          have hv0 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ gw) (gX₁ gw) (gX₂ gw) (gDv gw) (gE0 gw) (gDe0 gw) (gDe gw) (gW gw) r)
              (pderiv (lagW3 0) A)).num.eval 0 =
              eval (fun v ↦ (baseLowerSRK0 (gX₀ gw) (gX₁ gw) (gX₂ gw) (gDv gw) (gE0 gw) (gDe0 gw) (gDe gw) (gW gw) r v).val0)
                (pderiv (lagW3 0) A) := by
            rw [← div_one ((SmoothRat.evalMv _ _).num.eval 0), ← Polynomial.eval_one (x := (0 : K)), ← hden1]
            exact SmoothRat.evalMv_val0 _ _
          rw [hv0]
          have hgE0 : gE0 gw = fun _ ↦ x₂ := funext fun j ↦ by
            dsimp only [gE0, gE0K0, gw]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
          have hgW : gW gw = w := funext fun s ↦ by
            dsimp only [gW, gWK0, gw]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
          rw [show gX₀ gw = x₀ from rfl, show gX₁ gw = x₁ from rfl, show gX₂ gw = x₂ from rfl, hgE0, hgW,
              baseLowerSRK0_val0_stage1]
          exact eval_topProfile_pderiv_lagW3_topA hMA x₀ x₁ x₂ (wSliceK0 w r 0) 0
        have hα_gw (r : Fin 4) : eval gw (αPoly r) = eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) := by
          rw [hαPoly_ev, SmoothRat.evalMv_val0, eval_topA]
          have hgE0 : gE0K0 isStage2 gw = fun _ ↦ x₂ := funext fun j ↦ by
            dsimp only [gE0K0, gw]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
          have hgW : gWK0 gw = w := funext fun s ↦ by
            dsimp only [gWK0, gw]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
          congr 2; funext v; by_cases hv : v = lagW3 0
          · subst hv; simp [SmoothRat.val0_const, topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv, show gX₀K0 gw = x₀ from rfl, show gX₁K0 gw = x₁ from rfl, show gX₂K0 gw = x₂ from rfl, hgE0, hgW]
            exact congrFun (baseLowerSRK0_val0_stage1 x₀ x₁ x₂ (gDvK0 isStage2 gw) (gDe0K0 isStage2 gw) (gDeK0 gw) w r) v
        have hDβ_gw : eval gw Dβ ≠ 0 := by
          dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [hβ_gw r]; exact hβw r
        have hev := congrArg (eval gw) hA0_z
        rw [map_zero] at hev; dsimp only [A0Low0Poly_raw, A0Low0PolyRawK0] at hev; rw [clearEvalMv_eval _ _ _ _ hDβ_gw] at hev
        have harg : (fun v ↦ eval gw (if Cube.weight v = 0 then X 0 * Dβ else if Cube.weight v = 1 then X 1 * Dβ
            else if Cube.weight v = 2 then X 2 * Dβ else if Cube.weight v = 3 then tNum (lagW3Idx v) else 0) / eval gw Dβ) =
            topProfile x₀ x₁ x₂ (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) / eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) 0 := by
          funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
          · simp only [map_mul, eval_X, show gw 0 = x₀ from rfl]; field_simp [hDβ_gw]
          · simp only [map_mul, eval_X, show gw 1 = x₁ from rfl]; field_simp [hDβ_gw]
          · simp only [map_mul, eval_X, show gw 2 = x₂ from rfl]; field_simp [hDβ_gw]
          · set r := lagW3Idx v; dsimp only [tNum, tNumK0, Dβ, DβK0]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gw (βPoly s)) (Finset.mem_univ r)]
            have hpr : (∏ s ∈ Finset.univ.erase r, eval gw (βPoly s)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun s _ ↦ by rw [hβ_gw s]; exact hβw s
            rw [show -eval gw (αPoly r) * (∏ s ∈ Finset.univ.erase r, eval gw (βPoly s)) /
                (eval gw (βPoly r) * ∏ s ∈ Finset.univ.erase r, eval gw (βPoly s)) =
                -eval gw (αPoly r) / eval gw (βPoly r) by field_simp [show eval gw (βPoly r) ≠ 0 by rw [hβ_gw r]; exact hβw r, hpr],
              hα_gw r, hβ_gw r]
          · simp
        rw [harg, ← eval_topA] at hev
        exact hAw ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDβ_gw))
      · exact hB2
    obtain ⟨hrk0, hrk1, hfact01⟩ := hB2
    obtain ⟨HAg, HBg, hHAg0, hHAg1, hHBg0, hHBg1, htopAg, htopBg⟩ := hfact01 (g 0) (g 1) (g 2)
    -- At `g`, `t_0 = t_1` (since `A0Low0Poly_raw = 0` and `HA(t_2, t_3) = β_0(low0) ≠ 0`)!
    set t_g : Fin 4 → K := fun r ↦ -eval g (αPoly r) / eval g (βPoly r)
    have hβ0_l0_ne : eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) A) ≠ 0 := by
      have h1 := hβ0Low0_ev g hβ_g
      intro h0'; rw [h0', mul_zero] at h1; exact hβ0Low0_g h1
    have hpderiv_tg_A (m : Fin 4) :
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 m) A) = eval t_g (pderiv m (topA P (g 0) (g 1) (g 2))) :=
      eval_topProfile_pderiv_lagW3_topA hMA (g 0) (g 1) (g 2) t_g m
    have hpderiv_tg_B (m : Fin 4) :
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 m) P) = eval t_g (pderiv m (topB P (g 0) (g 1) (g 2))) := by
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA (g 0) (g 1) (g 2) m) t_g 1
      have g1 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (topProfile (g 0) (g 1) (g 2) t_g 0) 1
      have htp (c : K) : topProfile (g 0) (g 1) (g 2) (Function.update t_g m c) 0 =
          Function.update (topProfile (g 0) (g 1) (g 2) t_g 0) (lagW3 m) c := by
        funext v; by_cases hv : v = lagW3 m
        · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
            simp [hne]
          · rfl
      simp only [eval_topB, htp] at h1; linear_combination h1 - g1
    have ht01_eq : t_g 0 = t_g 1 := by
      have hev := congrArg (eval g) hA0_z
      rw [map_zero] at hev; dsimp only [A0Low0Poly_raw, A0Low0PolyRawK0] at hev; rw [clearEvalMv_eval _ _ _ _ hDβ_g] at hev
      have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * Dβ else if Cube.weight v = 1 then X 1 * Dβ
          else if Cube.weight v = 2 then X 2 * Dβ else if Cube.weight v = 3 then tNum (lagW3Idx v) else 0) / eval g Dβ) =
          topProfile (g 0) (g 1) (g 2) t_g 0 := by
        funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · set r := lagW3Idx v; dsimp only [tNum, tNumK0, Dβ, DβK0, t_g, αPoly, βPoly]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
          field_simp [hβ_g r, hpr]
        · simp
      rw [harg, ← eval_topA, htopAg, map_mul, map_sub, eval_X, eval_X] at hev
      have hHA_ne : eval t_g HAg ≠ 0 := by
        have hd0 : pderiv (0 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HAg := by
          rw [htopAg, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHAg0, smul_zero, zero_add]; simp [pderiv_X]
        rw [← hd0, ← hpderiv_tg_A 0]; exact hβ0_l0_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDβ_g))).resolve_right hHA_ne)
    -- Partial derivatives at `t_g`: `∂_1 = -∂_0`, `∂_2 = ∂_3 = 0` for BOTH `A` and `P`!
    have hd_tg_A :
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) A) =
          -eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) A) ∧
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 2) A) = 0 ∧
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 3) A) = 0 := by
      rw [hpderiv_tg_A 0, hpderiv_tg_A 1, hpderiv_tg_A 2, hpderiv_tg_A 3, htopAg]
      refine ⟨?_, ?_, ?_⟩
      · simp [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHAg0, pderiv_eq_zero_of_degreeOf_zero hHAg1, pderiv_X, smul_eq_mul]
      · simp [Derivation.leibniz, pderiv_X, smul_eq_mul, ht01_eq]
      · simp [Derivation.leibniz, pderiv_X, smul_eq_mul, ht01_eq]
    have hd_tg_B :
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) P) =
          -eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) P) ∧
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 2) P) = 0 ∧
        eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 3) P) = 0 := by
      rw [hpderiv_tg_B 0, hpderiv_tg_B 1, hpderiv_tg_B 2, hpderiv_tg_B 3, htopBg]
      refine ⟨?_, ?_, ?_⟩
      · simp [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHBg0, pderiv_eq_zero_of_degreeOf_zero hHBg1, pderiv_X, smul_eq_mul]
      · simp [Derivation.leibniz, pderiv_X, smul_eq_mul, ht01_eq]
      · simp [Derivation.leibniz, pderiv_X, smul_eq_mul, ht01_eq]
    -- Apply `evalMv_update_powX_props` 4 times from `d = 0` to arbitrary `d : Fin 4 → K`!
    let A0_base := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve 0) 0) A
    let B0_base := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve 0) 0) P
    have hlow0_step (d : Fin 4 → K) (Q : MvPolynomial (Vertex 4) K) (hMAQ : IsMultiAffine Q) :
        let Q0 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve 0) 0) Q
        let Qd := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 0) Q
        (∀ m₀ ≤ k, (∀ j < m₀, Q0.num.coeff j = 0) →
          (∀ j < m₀, Qd.num.coeff j = 0) ∧
          (m₀ < k → Qd.num.coeff m₀ / Qd.den.eval 0 = Q0.num.coeff m₀ / Q0.den.eval 0)) ∧
        ((∀ j < k, Q0.num.coeff j = 0) →
          Qd.num.coeff k / Qd.den.eval 0 = Q0.num.coeff k / Q0.den.eval 0 +
            ∑ r : Fin 4, d r * eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 r) Q)) := by
      -- Chain 4 single-variable `evalMv_update_powX_props` steps on `lagW3 0, lagW3 1, lagW3 2, lagW3 3`!
      intro Q0 Qd
      let f0 := SmoothRat.lowerFaceSR (aCurve 0) 0
      let f1 := Function.update f0 (lagW3 0) (SmoothRat.add (f0 (lagW3 0)) (SmoothRat.powX k (d 0)))
      let f2 := Function.update f1 (lagW3 1) (SmoothRat.add (f1 (lagW3 1)) (SmoothRat.powX k (d 1)))
      let f3 := Function.update f2 (lagW3 2) (SmoothRat.add (f2 (lagW3 2)) (SmoothRat.powX k (d 2)))
      let f4 := Function.update f3 (lagW3 3) (SmoothRat.add (f3 (lagW3 3)) (SmoothRat.powX k (d 3)))
      have hf4_eq : f4 = SmoothRat.lowerFaceSR (aCurve d) 0 := by
        funext v; unfold SmoothRat.lowerFaceSR
        by_cases hv : Cube.weight (Fin.insertNth 0 false v) < 4
        · have hwt : Cube.weight v < 4 := by rwa [weight_insertNth_false_eq] at hv
          by_cases h3 : Cube.weight v = 3
          · have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
            have hidx := u0Idx5_insertNth_false_zero v h3
            have hbit : Fin.insertNth (α := fun _ ↦ Bool) 0 false v 0 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 false v
            have hadd_z (r : Fin 4) : SmoothRat.add (SmoothRat.add (rootSR r) (SmoothRat.powX k 0)) (SmoothRat.powX k (d r)) =
                SmoothRat.add (rootSR r) (SmoothRat.powX k (d r)) := by
              cases rootSR r; simp [SmoothRat.add, SmoothRat.powX]
            generalize hr : lagW3Idx v = m; fin_cases m <;> (
              rw [hv_eq, hr]
              simp only [f4, f3, f2, f1, f0, SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq, h3, hbit, hidx, hr, Function.update_apply, lagW3_eq_iff, Fin.reduceEq, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, Bool.false_eq_true]
              exact hadd_z _)
          · have hne (r : Fin 4) : v ≠ lagW3 r := fun hr ↦ h3 (by rw [hr, weight_lagW3_eq])
            simp only [f4, f3, f2, f1, f0, Function.update_of_ne (hne _), SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq]
            split_ifs <;> first | rfl | omega
        · have hne (r : Fin 4) : v ≠ lagW3 r := fun hr ↦ hv (by rw [hr, weight_insertNth_false_eq, weight_lagW3_eq]; omega)
          simp only [f4, f3, f2, f1, f0, Function.update_of_ne (hne _), SmoothRat.lowerFaceSR, hv, ↓reduceDIte]
      have hf_val0 (f' : Vertex 4 → SmoothRat K) (hf' : ∀ v, (f' v).val0 = topProfile (g 0) (g 1) (g 2) t_g 0 v)
          (r : Fin 4) (Δ : K) :
          ∀ v, (Function.update f' (lagW3 r) (SmoothRat.add (f' (lagW3 r)) (SmoothRat.powX k Δ)) v).val0 =
            topProfile (g 0) (g 1) (g 2) t_g 0 v := fun v ↦ by
        by_cases hv : v = lagW3 r
        · subst hv; rw [Function.update_self]; unfold SmoothRat.add SmoothRat.powX SmoothRat.val0
          simp [zero_pow (by omega : k ≠ 0), (f' _).hden0]; exact hf' _
        · rw [Function.update_of_ne hv]; exact hf' v
      have h0_v0 : ∀ v, (f0 v).val0 = topProfile (g 0) (g 1) (g 2) t_g 0 v := congrFun (hlow0_val0 0)
      have h1_v0 := hf_val0 f0 h0_v0 0 (d 0)
      have h2_v0 := hf_val0 f1 h1_v0 1 (d 1)
      have h3_v0 := hf_val0 f2 h2_v0 2 (d 2)
      have hp1 := evalMv_update_powX_props (hMAQ (lagW3 0)) f0 k (d 0)
      have hp2 := evalMv_update_powX_props (hMAQ (lagW3 1)) f1 k (d 1)
      have hp3 := evalMv_update_powX_props (hMAQ (lagW3 2)) f2 k (d 2)
      have hp4 := evalMv_update_powX_props (hMAQ (lagW3 3)) f3 k (d 3)
      have hQd_eq : Qd = SmoothRat.evalMv f4 Q := by dsimp only [Qd]; rw [hf4_eq]
      rw [hQd_eq]
      constructor
      · intro m₀ hle h0lt
        have ⟨h1lt, h1eq⟩ := hp1.1 m₀ hle h0lt
        have ⟨h2lt, h2eq⟩ := hp2.1 m₀ hle h1lt
        have ⟨h3lt, h3eq⟩ := hp3.1 m₀ hle h2lt
        have ⟨h4lt, h4eq⟩ := hp4.1 m₀ hle h3lt
        exact ⟨h4lt, fun hlt ↦ (h4eq hlt).trans ((h3eq hlt).trans ((h2eq hlt).trans (h1eq hlt)))⟩
      · intro h0lt
        have h1lt := (hp1.1 k le_rfl h0lt).1
        have h2lt := (hp2.1 k le_rfl h1lt).1
        have h3lt := (hp3.1 k le_rfl h2lt).1
        rw [hp4.2 h3lt, hp3.2 h2lt, hp2.2 h1lt, hp1.2 h0lt,
          SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, SmoothRat.evalMv_val0,
          funext h3_v0, funext h2_v0, funext h1_v0, funext h0_v0, Fin.sum_univ_four]
        ring
    -- Split on whether `A0_base` already has a nonzero coefficient `< k`!
    by_cases hA0_lt_k : ∃ m₀ < k, A0_base.num.coeff m₀ ≠ 0
    · -- **Subcase 2i (`m₀ < k`)**: minimal `m₀ < k` gives CONSTANT `z0_val` independent of ALL `d`!
      obtain ⟨m₀, hm₀_lt, hA0_m0_lt, hA0_m0_ne⟩ : ∃ m₀ < k, (∀ j < m₀, A0_base.num.coeff j = 0) ∧ A0_base.num.coeff m₀ ≠ 0 := by
        let m₀ := Nat.find hA0_lt_k
        have hm := Nat.find_spec hA0_lt_k
        exact ⟨m₀, hm.1, fun j hj ↦ by by_contra hne; exact Nat.find_min hA0_lt_k hj ⟨lt_trans hj hm.1, hne⟩, hm.2⟩
      have hB0_m0_lt : ∀ j < m₀, B0_base.num.coeff j = 0 :=
        lower0_B_lt_of_W_order hMA 0 (SmoothRat.lowerFaceSR (aCurve 0) 0)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) (le_of_lt hm₀_lt) (hβ0_low0_ne 0)
          (hW_low0_props 0).1 hA0_m0_lt
      let z0_val := (SmoothRat.solveOrderK m₀ A0_base B0_base hA0_m0_lt hB0_m0_lt hA0_m0_ne).val0
      -- Pick `z : Fin 4 → K` avoiding `W4 = 0`, `Aup4 z0_val = 0`, and `∏ r, (X r - C (bMob r)) = 0`!
      have hprod_ne : W4 * Aup4 z0_val * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z0_val))
          (Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r (bMob r))
      obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
      simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
      have hW4_z : eval z_t W4 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
      have hAup_z : eval z_t (Aup4 z0_val) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
      have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
      let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
      have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
      have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by
        dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
      exact hfinish d_base (fun j _ ↦ hd_base_ne j) z0_val m₀ (le_of_lt hm₀_lt) (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun dr _ ↦ by
        let d' := Function.update d_base r_kill dr
        have hA_st := (hlow0_step d' A (isMultiAffine_pderiv_top4V hMA)).1 m₀ (le_of_lt hm₀_lt) hA0_m0_lt
        have hB_st := (hlow0_step d' P hMA).1 m₀ (le_of_lt hm₀_lt) hB0_m0_lt
        have hAm : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A).num.coeff m₀ ≠ 0 := by
          intro h0; apply hA0_m0_ne
          have h1 := hA_st.2 hm₀_lt; rw [h0, zero_div] at h1
          exact (div_eq_zero_iff.mp h1.symm).resolve_right A0_base.hden0
        refine ⟨hA_st.1, hB_st.1, hAm, ?_⟩
        rw [SmoothRat.solveOrderK_val0, hB_st.2 hm₀_lt, hA_st.2 hm₀_lt]; exact (SmoothRat.solveOrderK_val0 _ _ _ _ _ _).symm
    · -- **Subcase 2ii (`∀ j < k, A0_base.num.coeff j = 0`)**: order `m₀ = k`!
      push Not at hA0_lt_k
      have hB0_lt_k : ∀ j < k, B0_base.num.coeff j = 0 :=
        lower0_B_lt_of_W_order hMA 0 (SmoothRat.lowerFaceSR (aCurve 0) 0)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) le_rfl (hβ0_low0_ne 0)
          (hW_low0_props 0).1 hA0_lt_k
      set β0_l0 := eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) A)
      set dB0_l0 := eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) P)
      set A0_k := A0_base.num.coeff k / A0_base.den.eval 0
      set z0_star := -dB0_l0 / β0_l0
      set W_k_l0 := eval g Wlow0Poly / (eval g Dβ) ^ Ck.totalDegree
      set C_W := -W_k_l0 / β0_l0
      -- Exact formula for `A(lower_0)` and `z_0(d)` at order `k` for ANY `d` with `A0_k + β0_l0 * (d 0 - d 1) ≠ 0`!
      have hz0_k_formula (d' : Fin 4 → K) (hAk_ne : A0_k + β0_l0 * (d' 0 - d' 1) ≠ 0) :
          let A0 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A
          let B0 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) P
          ∃ (hA_lt : ∀ j < k, A0.num.coeff j = 0) (hB_lt : ∀ j < k, B0.num.coeff j = 0) (hAm : A0.num.coeff k ≠ 0),
            (SmoothRat.solveOrderK k A0 B0 hA_lt hB_lt hAm).val0 = z0_star + C_W / (A0_k + β0_l0 * (d' 0 - d' 1)) := by
        intro A0 B0
        have hA_st := hlow0_step d' A (isMultiAffine_pderiv_top4V hMA)
        have hA_lt := (hA_st.1 k le_rfl hA0_lt_k).1
        have hA_k : A0.num.coeff k / A0.den.eval 0 = A0_k + β0_l0 * (d' 0 - d' 1) := by
          rw [hA_st.2 hA0_lt_k, Fin.sum_univ_four, hd_tg_A.1, hd_tg_A.2.1, hd_tg_A.2.2]; ring
        have hAm : A0.num.coeff k ≠ 0 := fun h0 ↦ hAk_ne (by rw [← hA_k, h0, zero_div])
        have hB_lt : ∀ j < k, B0.num.coeff j = 0 :=
          lower0_B_lt_of_W_order hMA 0 (SmoothRat.lowerFaceSR (aCurve d') 0)
            (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) le_rfl (hβ0_low0_ne d')
            (hW_low0_props d').1 hA_lt
        have hk_id := lower0_k_coeff_of_W_order hMA 0 (SmoothRat.lowerFaceSR (aCurve d') 0)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) k (hW_low0_props d').1 hA_lt hB_lt
        dsimp only at hk_id
        rw [SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, hlow0_val0 d', (hW_low0_props d').2] at hk_id
        refine ⟨hA_lt, hB_lt, hAm, ?_⟩
        rw [SmoothRat.solveOrderK_val0, hA_k]
        have hB_k : B0.num.coeff k / B0.den.eval 0 = (dB0_l0 * (A0_k + β0_l0 * (d' 0 - d' 1)) + W_k_l0) / β0_l0 := by
          rw [← hA_k]; field_simp [hβ0_l0_ne]; linear_combination hk_id
        rw [hB_k]; dsimp only [z0_star, C_W]; field_simp [hβ0_l0_ne, hAk_ne]; ring
      -- Split on whether `Wlow0Poly = 0` (`C_W = 0`) vs `Wlow0Poly ≠ 0` (`Q_branch2` guarantees `P_SD ≠ 0`!)!
      by_cases hWlow_z : Wlow0Poly = 0
      · -- `C_W = 0`! So `z_0 = z0_star` is CONSTANT in `d`, just avoid `A0_k + β0_l0 * (d 0 - d 1) = 0`!
        have hCW0 : C_W = 0 := by simp [C_W, W_k_l0, hWlow_z]
        -- Express `A0_k + β0_l0 * (cMob 0 / (z 0 - bMob 0) - cMob 1 / (z 1 - bMob 1)) ≠ 0` as a nonzero poly in `z : Fin 4 → K`!
        let linAk : MvPolynomial (Fin 4) K :=
          C A0_k * (X 0 - C (bMob 0)) * (X 1 - C (bMob 1)) +
          C (β0_l0 * cMob 0) * (X 1 - C (bMob 1)) -
          C (β0_l0 * cMob 1) * (X 0 - C (bMob 0))
        have hlinAk_ne : linAk ≠ 0 := by
          intro h0; have hev := congrArg (eval (fun r ↦ if r = 0 then bMob 0 else bMob 1 + 1)) h0
          simp only [map_zero, linAk, map_sub, map_add, map_mul, eval_C, eval_X, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, sub_self, mul_zero, zero_mul, zero_add, add_sub_cancel_left, mul_one, sub_zero] at hev
          exact mul_ne_zero hβ0_l0_ne (hcMob_ne 0) hev
        have hprod_ne : W4 * Aup4 z0_star * linAk * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z0_star)) hlinAk_ne)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r (bMob r))
        obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
        simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
        have hW4_z : eval z_t W4 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz_t))
        have hAup_z : eval z_t (Aup4 z0_star) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz_t))
        have hlin_z : eval z_t linAk ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
        have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
        let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
        have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
        have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by
          dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
        have hAk_d : A0_k + β0_l0 * (d_base 0 - d_base 1) ≠ 0 := by
          intro h0; apply hlin_z; dsimp only [linAk, d_base] at h0 ⊢
          simp only [map_sub, map_add, map_mul, eval_C, eval_X]
          have h00 := hzb_ne 0; have h11 := hzb_ne 1
          field_simp [h00, h11] at h0; linear_combination h0
        exact hfinish d_base (fun j _ ↦ hd_base_ne j) z0_star k le_rfl (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun dr _ ↦ by
          have hupd01 : Function.update d_base r_kill dr 0 = d_base 0 ∧ Function.update d_base r_kill dr 1 = d_base 1 :=
            ⟨Function.update_of_ne hrk0.symm _ _, Function.update_of_ne hrk1.symm _ _⟩
          have hAk' : A0_k + β0_l0 * (Function.update d_base r_kill dr 0 - Function.update d_base r_kill dr 1) ≠ 0 := by
            rw [hupd01.1, hupd01.2]; exact hAk_d
          obtain ⟨hAlt, hBlt, hAm, hval⟩ := hz0_k_formula (Function.update d_base r_kill dr) hAk'
          exact ⟨hAlt, hBlt, hAm, by rw [hval, hCW0, zero_div, add_zero]⟩
      · -- `Wlow0Poly ≠ 0`: build cleared polynomials `W4_SD` and `Aup_SD` in `(S, d_0, d_j3)` (`Fin 3`)!
        -- `r_kill ∈ {2, 3}`, so let `j3 : Fin 4 := if r_kill = 2 then 3 else 2` (the 3rd free coordinate besides `0, 1`!).
        let j3 : Fin 4 := if r_kill = 2 then 3 else 2
        have hj3_props : j3 ≠ 0 ∧ j3 ≠ 1 ∧ j3 ≠ r_kill ∧ r_kill.succAbove 0 = 0 ∧ r_kill.succAbove 1 = 1 ∧ r_kill.succAbove 2 = j3 := by
          have hrk23 : r_kill = 2 ∨ r_kill = 3 := fin4_eq_two_or_three hrk0 hrk1
          rcases hrk23 with rfl | rfl <;> decide
        -- Substitute `z 0 = bMob 0 + cMob 0 / d_0`, `z 1 = bMob 1 + cMob 1 / (d_0 - S)`, `z j3 = bMob j3 + cMob j3 / d_j3`,
        -- `z_0 = z0_star + C_W / (A0_k + β0_l0 * S)` over common denom `D3 := (A0_k + β0_l0 * S) * d_0 * (d_0 - S) * d_j3`!
        let linS : MvPolynomial (Fin 3) K := C A0_k + C β0_l0 * X 0
        let D3 : MvPolynomial (Fin 3) K := linS * X 1 * (X 1 - X 0) * X 2
        let z0Num3 : MvPolynomial (Fin 3) K := (C z0_star * linS + C C_W) * X 1 * (X 1 - X 0) * X 2
        let z1Num3 : MvPolynomial (Fin 3) K := (C (bMob 0) * X 1 + C (cMob 0)) * linS * (X 1 - X 0) * X 2
        let z2Num3 : MvPolynomial (Fin 3) K := (C (bMob 1) * (X 1 - X 0) + C (cMob 1)) * linS * X 1 * X 2
        let z3Num3 : MvPolynomial (Fin 3) K := (C (bMob j3) * X 2 + C (cMob j3)) * linS * X 1 * (X 1 - X 0)
        let subZ3 (r : Fin 4) : MvPolynomial (Fin 3) K :=
          if r = 0 then z1Num3 else if r = 1 then z2Num3 else if r = j3 then z3Num3 else 0
        let W4_SD : MvPolynomial (Fin 3) K := clearEvalMv subZ3 D3 W4
        let upRSub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
          if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
            C (eval 0 (upRSub 0 v)) * D3
          else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
            match lagW3Idx v with
            | 0 => z0Num3 | 1 => z1Num3 | 2 => z2Num3 | 3 => z3Num3
          else 0
        let Aup_SD : MvPolynomial (Fin 3) K := clearEvalMv upRSub3 D3 A
        -- (i) `W4_SD ≠ 0`! Because for any `z_t` with `eval z_t W4 ≠ 0` and `z_t r ≠ bMob r`,
        -- setting `d_0 = cMob 0 / (z_t 0 - bMob 0)`, `d_1 = cMob 1 / (z_t 1 - bMob 1)`, `S = d_0 - d_1`, `d_j3 = cMob j3 / (z_t j3 - bMob j3)`
        -- has `D3 ≠ 0` (avoiding `linAk = 0`) and `eval ![S, d_0, d_j3] W4_SD = D3^deg * eval z_t W4 ≠ 0`!
        have hW4_SD_ne : W4_SD ≠ 0 := by
          cases hc : checkAupOnly with
          | true =>
            have hlinS_ne : linS ≠ 0 := by
              intro h0
              have h1 := congrArg (eval ![0, 0, 0]) h0; have h2 := congrArg (eval ![1, 0, 0]) h0
              simp only [linS, map_zero, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, mul_zero, add_zero, mul_one] at h1 h2
              rw [h1, zero_add] at h2; exact hβ0_l0_ne h2
            have hD3_ne : D3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hlinS_ne (X_ne_zero 1))
              (fun h0 ↦ by have := congrArg (eval ![0, 1, 0]) h0; simp at this)) (X_ne_zero 2)
            obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hD3_ne
            intro h0; have hev := congrArg (eval p) h0
            rw [map_zero] at hev; dsimp only [W4_SD] at hev; rw [clearEvalMv_eval _ _ _ _ hp] at hev
            dsimp only [W4] at hev; rw [hc] at hev; simp only [↓reduceIte, map_one, mul_one] at hev
            exact pow_ne_zero _ hp hev
          | false =>
          let linAk : MvPolynomial (Fin 4) K :=
            C A0_k * (X 0 - C (bMob 0)) * (X 1 - C (bMob 1)) +
            C (β0_l0 * cMob 0) * (X 1 - C (bMob 1)) -
            C (β0_l0 * cMob 1) * (X 0 - C (bMob 0))
          have hlinAk_ne : linAk ≠ 0 := by
            intro h0; have hev := congrArg (eval (fun r ↦ if r = 0 then bMob 0 else bMob 1 + 1)) h0
            simp only [map_zero, linAk, map_sub, map_add, map_mul, eval_C, eval_X, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, sub_self, mul_zero, zero_mul, zero_add, add_sub_cancel_left, mul_one, sub_zero] at hev
            exact mul_ne_zero hβ0_l0_ne (hcMob_ne 0) hev
          obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr
            (mul_ne_zero (mul_ne_zero hW4_ne hlinAk_ne) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r (bMob r)))
          simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
          have hWz : eval z_t W4 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
          have hLz : eval z_t linAk ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
          have hzb (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
          set d0 := cMob 0 / (z_t 0 - bMob 0)
          set d1 := cMob 1 / (z_t 1 - bMob 1)
          set dj3 := cMob j3 / (z_t j3 - bMob j3)
          set S := d0 - d1
          have hd0 : d0 ≠ 0 := div_ne_zero (hcMob_ne 0) (hzb 0)
          have hd1 : d1 ≠ 0 := div_ne_zero (hcMob_ne 1) (hzb 1)
          have hdj3 : dj3 ≠ 0 := div_ne_zero (hcMob_ne j3) (hzb j3)
          have hlinS : A0_k + β0_l0 * S ≠ 0 := by
            intro h0; apply hLz; dsimp only [linAk, S, d0, d1] at h0 ⊢
            simp only [map_sub, map_add, map_mul, eval_C, eval_X]
            have h00 := hzb 0; have h11 := hzb 1; field_simp [h00, h11] at h0; linear_combination h0
          have hD3 : eval ![S, d0, dj3] D3 ≠ 0 := by
            dsimp only [D3, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [show d0 - S = d1 by dsimp only [S]; ring]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlinS hd0) hd1) hdj3
          intro h0; have hev := congrArg (eval ![S, d0, dj3]) h0
          rw [map_zero] at hev; dsimp only [W4_SD] at hev; rw [clearEvalMv_eval _ _ _ _ hD3] at hev
          have hW4_indep : (eval (fun r ↦ eval ![S, d0, dj3] (subZ3 r) / eval ![S, d0, dj3] D3) W4) = eval z_t W4 := by
            rw [hW4_ev hc, hW4_ev hc]
            have harg : up0OfZ (fun r ↦ eval ![S, d0, dj3] (subZ3 r) / eval ![S, d0, dj3] D3) =
                Function.update (up0OfZ z_t) (lagW3 r_kill) 0 := by
              funext v; by_cases hv : v = lagW3 r_kill
              · subst hv; rw [Function.update_self]; unfold up0OfZ up0OfZK0
                have h3 : Cube.weight (lagW3 r_kill) = 3 := weight_lagW3_eq r_kill
                simp [h3, lagW3Idx_lagW3, subZ3, hrk0, hrk1, hj3_props.2.2.1.symm]
              · rw [Function.update_of_ne hv]; unfold up0OfZ up0OfZK0; split_ifs with h0' h1' h2' h3'
                · rfl
                · rfl
                · rfl
                · have hne : lagW3Idx v ≠ r_kill := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
                  have hcases : lagW3Idx v = 0 ∨ lagW3Idx v = 1 ∨ lagW3Idx v = j3 := by
                    have hrk23 : r_kill = 2 ∨ r_kill = 3 := fin4_eq_two_or_three hrk0 hrk1
                    rcases hrk23 with rfl | rfl
                    · exact fin4_ne_two_cases hne
                    · exact fin4_ne_three_cases hne
                  have hD3_eq : eval ![S, d0, dj3] D3 = (A0_k + β0_l0 * S) * d0 * d1 * dj3 := by
                    dsimp only [D3, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                    rw [show d0 - S = d1 by dsimp only [S]; ring]
                  rcases hcases with h0'' | h1'' | h3''
                  · rw [h0'']; dsimp only [subZ3, z1Num3, linS]; simp only [↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                    rw [hD3_eq, show d0 - S = d1 by dsimp only [S]; ring]
                    have h00 := hzb 0; have hc0 := hcMob_ne 0; dsimp only [d0] at hd0 ⊢; field_simp [hlinS, hd0, hd1, hdj3, h00, hc0]; ring
                  · rw [h1'']; dsimp only [subZ3, z2Num3, linS]; simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                    rw [hD3_eq, show d0 - S = d1 by dsimp only [S]; ring]
                    have h11 := hzb 1; have hc1 := hcMob_ne 1; dsimp only [d1] at hd1 ⊢; field_simp [hlinS, hd0, hd1, hdj3, h11, hc1]; ring
                  · rw [h3'']; dsimp only [subZ3, z3Num3, linS]; simp only [hj3_props.1, hj3_props.2.1, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                    rw [hD3_eq, show d0 - S = d1 by dsimp only [S]; ring]
                    have h33 := hzb j3; have hc3 := hcMob_ne j3; dsimp only [dj3] at hdj3 ⊢; field_simp [hlinS, hd0, hd1, hdj3, h33, hc3]; ring
                · rfl
            rw [harg, eval_update_solveWronskian_self hMA (lagW3 r_kill)]
          rw [hW4_indep] at hev
          exact hWz ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3))
        -- (ii) `Aup_SD ≠ 0`! Evaluate at `d_0 = 0`, `d_j3 = cMob j3 / (q 4 - bMob j3)` (Wait: `q 4` might equal `bMob j3`!
        -- Instead, `Aup_SD` at `d_0 = 0` is a polynomial in `(S, d_j3)`! Look at its value as `z_3` hits `q 4`:
        -- EVEN SIMPLER: `Aup_SD` at `z_3` = `q 4` (i.e. evaluate `clearEvalMv upRSub3 D3 A` on `X 2 := cMob j3 / (q 4 - bMob j3)` — NO,
        -- DON'T even invert `z_3 = q 4`! Just write `Aup_Z3(S, d_0, z_3)` in `(S, d_0, z_3)` with `z_3` DIRECTLY as a variable!!
        -- Notice `Aup_SD` = `(d_j3)^deg * Aup_Z3(S, d_0, bMob j3 + cMob j3 / d_j3)`, so `Aup_SD = 0` ↔ `Aup_Z3 = 0`!)!
        have hAup_SD_ne : Aup_SD ≠ 0 := by
          have hdB0_ev : eval g (dB0Low0PolyK0 P isStage2) = (eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) P).totalDegree * dB0_l0 := by
            dsimp only [dB0Low0PolyK0]; rw [clearEvalMv_eval _ _ _ _ hDβ_g]; congr 1
            have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK0 P isStage2 else if Cube.weight v = 1 then X 1 * DβK0 P isStage2
                else if Cube.weight v = 2 then X 2 * DβK0 P isStage2 else if Cube.weight v = 3 then tNumK0 P isStage2 (lagW3Idx v) else 0) / eval g (DβK0 P isStage2)) =
                topProfile (g 0) (g 1) (g 2) t_g 0 := by
              have hDβ_g' : eval g (DβK0 P isStage2) ≠ 0 := hDβ_g
              funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
              · simp only [map_mul, eval_X]; field_simp [hDβ_g']
              · simp only [map_mul, eval_X]; field_simp [hDβ_g']
              · simp only [map_mul, eval_X]; field_simp [hDβ_g']
              · set r := lagW3Idx v; dsimp only [tNumK0, DβK0, t_g, αPoly, βPoly]; simp only [map_mul, map_neg, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
                have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                field_simp [hβ_g r, hpr]
              · simp
            rw [harg]
          have hb1_eq : eval g (dB1BasePolyK0 P isStage2) = -bMob 1 * eval g (βPolyK0 P isStage2 1) := by
            have hdB1_ev : eval g (dB1BasePolyK0 P isStage2) = (dBSR 1).val0 := by
              rw [SmoothRat.evalMv_val0]; dsimp only [dB1BasePolyK0]; rw [eval_aeval_eq]
              congr 2; funext v; dsimp only [base]; rw [hbase_eq_lin g 1 v, SmoothRat.val0_lin, eval_rename]
            have hβ1_ev : eval g (βPolyK0 P isStage2 1) = (βSR 1).val0 := by
              rw [hβPoly_ev]; dsimp only [βSR, SmoothRat.val0]
              have hden1 : (SmoothRat.evalMv (base 1) (pderiv (lagW3 0) A)).den = 1 := by
                rw [show base 1 = fun v ↦ SmoothRat.lin (eval (g ∘ embLow 1) (aL v)) (eval (g ∘ embLow 1) (bL v)) from funext (hbase_eq_lin g 1)]
                simp [SmoothRat.evalMv, SmoothRat.lin]
              rw [hden1, Polynomial.eval_one, div_one]
            rw [hdB1_ev, hβ1_ev]; dsimp only [bMob]
            have hβ1v : (βSR 1).val0 ≠ 0 := by rw [← hβ1_ev]; exact hβ_g 1
            field_simp [hβ1v]
          have hcMob1_eq : cMob 1 = -eval g (rename (embLowK0 1) Ck) / (eval g (βPolyK0 P isStage2 1)) ^ 2 := by
            dsimp only [cMob, WSR, βSR]
            have hfun : base 1 = fun v ↦ SmoothRat.lin (eval (g ∘ embLow 1) (aL v)) (eval (g ∘ embLow 1) (bL v)) :=
              funext (hbase_eq_lin g 1)
            have hWden1 : (SmoothRat.evalMv (base 1) W₀).den = 1 := by rw [hfun]; simp [SmoothRat.evalMv, SmoothRat.lin]
            have hβden1 : (SmoothRat.evalMv (base 1) (pderiv (lagW3 0) A)).den = 1 := by rw [hfun]; simp [SmoothRat.evalMv, SmoothRat.lin]
            have hWk1 : (SmoothRat.evalMv (base 1) W₀).num.coeff k = eval g (rename (embLowK0 1) Ck) := by
              rw [hfun, ← map_eval_evalLinPoly aL bL W₀ (g ∘ embLow 1), Polynomial.coeff_map, eval_rename]
            have hβ1v : (SmoothRat.evalMv (base 1) (pderiv (lagW3 0) A)).val0 = eval g (βPolyK0 P isStage2 1) := by
              rw [hβPoly_ev g 1]; unfold SmoothRat.val0; rw [hβden1, Polynomial.eval_one, div_one]
            rw [hWden1, Polynomial.eval_one, div_one, hWk1, hβ1v]
          exact k0_Aup_SD_ne hMA r_kill isStage2 Ck (q 4) g bMob cMob A0_k β0_l0 dB0_l0 j3
            hA0_z hWlow_z hβ_g hβ0Low0_g hβ0_l0_ne (hβ0Low0_ev g hβ_g) hdB0_ev hb1_eq hcMob_ne hcMob1_eq hQ_branch2_g
        -- (iii) Pick ONE `(S, d_0, d_j3)` avoiding `D3 = 0`, `W4_SD = 0`, `Aup_SD = 0` and apply `hfinish`!
        have hD3_ne : D3 ≠ 0 := by
          have hlinS_ne : linS ≠ 0 := fun h' ↦ by
            have h1 := congrArg (eval ![(1 - A0_k) / β0_l0, 0, 0]) h'
            dsimp only [linS] at h1; simp only [map_zero, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero] at h1
            field_simp [hβ0_l0_ne] at h1; exact one_ne_zero (by linear_combination h1)
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlinS_ne (X_ne_zero 1))
            (by intro h'; have h1 := congrArg (eval ![0, 1, 0]) h'; simp at h1)) (X_ne_zero 2)
        obtain ⟨p3, hp3⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hD3_ne hW4_SD_ne) hAup_SD_ne)
        simp only [map_mul] at hp3
        have hD3_p : eval p3 D3 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp3)
        have hW4_p : eval p3 W4_SD ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp3)
        have hAup_p : eval p3 Aup_SD ≠ 0 := right_ne_zero_of_mul hp3
        set S := p3 0; set d0 := p3 1; set dj3 := p3 2; set d1 := d0 - S
        have hD3_unpack : (A0_k + β0_l0 * S) ≠ 0 ∧ d0 ≠ 0 ∧ d1 ≠ 0 ∧ dj3 ≠ 0 := by
          dsimp only [D3, linS] at hD3_p; simp only [map_mul, map_add, map_sub, eval_C, eval_X] at hD3_p
          exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD3_p)),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD3_p)),
            right_ne_zero_of_mul (left_ne_zero_of_mul hD3_p), right_ne_zero_of_mul hD3_p⟩
        let d_base : Fin 4 → K := fun r ↦ if r = 0 then d0 else if r = 1 then d1 else if r = j3 then dj3 else 1
        have hd_other (j : Fin 4) (hj : j ≠ r_kill) : d_base j ≠ 0 := by
          dsimp only [d_base]; split_ifs
          · exact hD3_unpack.2.1
          · exact hD3_unpack.2.2.1
          · exact hD3_unpack.2.2.2
          · exact one_ne_zero
        set z0_val := z0_star + C_W / (A0_k + β0_l0 * S)
        have hW4_d : eval (fun r ↦ cMob r / d_base r + bMob r) W4 ≠ 0 := by
          cases hc : checkAupOnly with
          | true => simp [W4, hc]
          | false =>
          dsimp only [W4_SD] at hW4_p; rw [clearEvalMv_eval _ _ _ _ hD3_p] at hW4_p
          have hW_p0 : eval (fun r ↦ eval p3 (subZ3 r) / eval p3 D3) W4 ≠ 0 := fun h0 ↦ hW4_p (by rw [h0, mul_zero])
          rw [hW4_ev hc] at hW_p0 ⊢
          have harg : up0OfZ (fun r ↦ eval p3 (subZ3 r) / eval p3 D3) =
              Function.update (up0OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 r_kill) 0 := by
            funext v; by_cases hv : v = lagW3 r_kill
            · subst hv; rw [Function.update_self]; unfold up0OfZ up0OfZK0
              have h3 : Cube.weight (lagW3 r_kill) = 3 := weight_lagW3_eq r_kill
              simp [h3, lagW3Idx_lagW3, subZ3, hrk0, hrk1, hj3_props.2.2.1.symm]
            · rw [Function.update_of_ne hv]; unfold up0OfZ up0OfZK0; split_ifs with h0' h1' h2' h3'
              · rfl
              · rfl
              · rfl
              · have hne : lagW3Idx v ≠ r_kill := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
                have hcases : lagW3Idx v = 0 ∨ lagW3Idx v = 1 ∨ lagW3Idx v = j3 := by
                  have hrk23 : r_kill = 2 ∨ r_kill = 3 := fin4_eq_two_or_three hrk0 hrk1
                  rcases hrk23 with rfl | rfl
                  · exact fin4_ne_two_cases hne
                  · exact fin4_ne_three_cases hne
                have hD3_eq : eval p3 D3 = (A0_k + β0_l0 * S) * d0 * d1 * dj3 := by
                  dsimp only [D3, linS, S, d0, d1, dj3]; simp only [map_mul, map_add, map_sub, eval_C, eval_X]
                rcases hcases with h0'' | h1'' | h3''
                · rw [h0'']; dsimp only [subZ3, z1Num3, linS, d_base]; simp only [↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                · rw [h1'']; dsimp only [subZ3, z2Num3, linS, d_base]; simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢
                  have h1u := hD3_unpack.1; have h2u := hD3_unpack.2.1; have h3u := hD3_unpack.2.2.1; have h4u := hD3_unpack.2.2.2
                  have hfac : (A0_k + β0_l0 * p3 0) * p3 1 * p3 2 ≠ 0 := mul_ne_zero (mul_ne_zero h1u h2u) h4u
                  have hnum : (bMob 1 * (p3 1 - p3 0) + cMob 1) * (A0_k + β0_l0 * p3 0) * p3 1 * p3 2 =
                      (bMob 1 * (p3 1 - p3 0) + cMob 1) * ((A0_k + β0_l0 * p3 0) * p3 1 * p3 2) := by ring
                  have hden : (A0_k + β0_l0 * p3 0) * p3 1 * (p3 1 - p3 0) * p3 2 =
                      (p3 1 - p3 0) * ((A0_k + β0_l0 * p3 0) * p3 1 * p3 2) := by ring
                  rw [hnum, hden, mul_div_mul_right _ _ hfac]; field_simp [h3u]; ring
                · rw [h3'']; dsimp only [subZ3, z3Num3, linS, d_base]; simp only [hj3_props.1, hj3_props.2.1, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
              · rfl
          rwa [harg, eval_update_solveWronskian_self hMA (lagW3 r_kill)] at hW_p0
        have hAup_d : eval (fun r ↦ cMob r / d_base r + bMob r) (Aup4 z0_val) ≠ 0 := by
          dsimp only [Aup_SD] at hAup_p; rw [clearEvalMv_eval _ _ _ _ hD3_p] at hAup_p
          have hA_p0 : eval (fun v ↦ eval p3 (upRSub3 v) / eval p3 D3) A ≠ 0 := fun h0 ↦ hAup_p (by rw [h0, mul_zero])
          dsimp only [Aup4]; rw [eval_aeval_eq]
          have hD3_eq : eval p3 D3 = (A0_k + β0_l0 * S) * d0 * d1 * dj3 := by
            dsimp only [D3, linS, S, d0, d1, dj3]; simp only [map_mul, map_add, map_sub, eval_C, eval_X]
          have harg : (fun v ↦ eval p3 (upRSub3 v) / eval p3 D3) = (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v)) := by
            funext v
            by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
            · dsimp only [upRSub3]; rw [dif_pos hv]; simp only [map_mul, eval_C]
              have hsame : eval 0 (upRSub 0 v) = eval (fun r ↦ cMob r / d_base r + bMob r) (upRSub z0_val v) := by
                dsimp only [upRSub, upRSubK0]; rw [dif_pos hv, dif_pos hv]
                by_cases h0' : Cube.weight (Fin.insertNth r_kill.succ true v) = 0
                · simp [h0']
                · by_cases h1' : Cube.weight (Fin.insertNth r_kill.succ true v) = 1
                  · simp [h0', h1']
                  · by_cases h2' : Cube.weight (Fin.insertNth r_kill.succ true v) = 2
                    · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
                    · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true <;> simp [h0', h1', h2', hb]
              rw [hsame]; field_simp [hD3_p]
            · dsimp only [upRSub3, upRSub, upRSubK0]; rw [dif_neg hv, dif_neg hv]
              by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
              · rw [if_pos h4, if_pos h4]
                rcases fin4_cases (lagW3Idx v) with hm | hm | hm | hm
                · simp only [hm, ↓reduceDIte, eval_C]; dsimp only [z0Num3, linS, z0_val]; simp only [map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢
                  have h1u := hD3_unpack.1; have h2u := hD3_unpack.2.1; have h3u := hD3_unpack.2.2.1; have h4u := hD3_unpack.2.2.2
                  field_simp [h1u, h2u, h3u, h4u]
                · simp only [hm, Fin.reduceEq, ↓reduceDIte, eval_X]
                  rw [show (⟨(1 : Fin 4).1 - 1, by omega⟩ : Fin 3) = 0 from rfl, hj3_props.2.2.2.1]
                  dsimp only [z1Num3, linS, d_base]; simp only [↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢
                  have h1u := hD3_unpack.1; have h2u := hD3_unpack.2.1; have h3u := hD3_unpack.2.2.1; have h4u := hD3_unpack.2.2.2
                  field_simp [h1u, h2u, h3u, h4u]; ring
                · simp only [hm, Fin.reduceEq, ↓reduceDIte, eval_X]
                  rw [show (⟨(2 : Fin 4).1 - 1, by omega⟩ : Fin 3) = 1 from rfl, hj3_props.2.2.2.2.1]
                  dsimp only [z2Num3, linS, d_base]; simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢
                  have h1u := hD3_unpack.1; have h2u := hD3_unpack.2.1; have h3u := hD3_unpack.2.2.1; have h4u := hD3_unpack.2.2.2
                  have hfac : (A0_k + β0_l0 * p3 0) * p3 1 * p3 2 ≠ 0 := mul_ne_zero (mul_ne_zero h1u h2u) h4u
                  have hnum : (bMob 1 * (p3 1 - p3 0) + cMob 1) * (A0_k + β0_l0 * p3 0) * p3 1 * p3 2 =
                      (bMob 1 * (p3 1 - p3 0) + cMob 1) * ((A0_k + β0_l0 * p3 0) * p3 1 * p3 2) := by ring
                  have hden : (A0_k + β0_l0 * p3 0) * p3 1 * (p3 1 - p3 0) * p3 2 =
                      (p3 1 - p3 0) * ((A0_k + β0_l0 * p3 0) * p3 1 * p3 2) := by ring
                  rw [hnum, hden, mul_div_mul_right _ _ hfac]; field_simp [h3u]; ring
                · simp only [hm, Fin.reduceEq, ↓reduceDIte, eval_X]
                  rw [show (⟨(3 : Fin 4).1 - 1, by omega⟩ : Fin 3) = 2 from rfl, hj3_props.2.2.2.2.2]
                  dsimp only [z3Num3, linS, d_base]; simp only [hj3_props.1, hj3_props.2.1, ↓reduceIte, map_mul, map_add, map_sub, eval_C, eval_X]
                  rw [hD3_eq]; dsimp only [S, d0, d1, dj3] at hD3_unpack ⊢
                  have h1u := hD3_unpack.1; have h2u := hD3_unpack.2.1; have h3u := hD3_unpack.2.2.1; have h4u := hD3_unpack.2.2.2
                  field_simp [h1u, h2u, h3u, h4u]; ring
              · rw [if_neg h4, if_neg h4]; simp
          rwa [harg] at hA_p0
        exact hfinish d_base hd_other z0_val k le_rfl hW4_d hAup_d fun dr _ ↦ by
          have hupd01 : Function.update d_base r_kill dr 0 = d0 ∧ Function.update d_base r_kill dr 1 = d1 := by
            rw [Function.update_of_ne hrk0.symm, Function.update_of_ne hrk1.symm]
            exact ⟨by simp [d_base], by simp [d_base]⟩
          have hAk' : A0_k + β0_l0 * (Function.update d_base r_kill dr 0 - Function.update d_base r_kill dr 1) = A0_k + β0_l0 * S := by
            rw [hupd01.1, hupd01.2]; dsimp only [d1]; ring
          obtain ⟨hAlt, hBlt, hAm, hval⟩ := hz0_k_formula (Function.update d_base r_kill dr) (by rw [hAk']; exact hD3_unpack.1)
          exact ⟨hAlt, hBlt, hAm, by rw [hval, hAk']⟩
  · -- **CASE 1 (`A0Low0Poly_raw ≠ 0`)**: `eval g A0Low0Poly_raw ≠ 0`, so `m₀ = 0` and `z0_val` is CONSTANT in `d`!
    have hA0_raw_g : eval g A0Low0Poly_raw ≠ 0 := by
      dsimp only [A0Low0Poly] at hA0Low0_g; rwa [if_neg hA0_z] at hA0Low0_g
    set t_g : Fin 4 → K := fun r ↦ -eval g (αPoly r) / eval g (βPoly r)
    have hA0_val_ne : eval (topProfile (g 0) (g 1) (g 2) t_g 0) A ≠ 0 := by
      intro h0; apply hA0_raw_g; dsimp only [A0Low0Poly_raw, A0Low0PolyRawK0]; rw [clearEvalMv_eval _ _ _ _ hDβ_g]
      have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * Dβ else if Cube.weight v = 1 then X 1 * Dβ
          else if Cube.weight v = 2 then X 2 * Dβ else if Cube.weight v = 3 then tNum (lagW3Idx v) else 0) / eval g Dβ) =
          topProfile (g 0) (g 1) (g 2) t_g 0 := by
        funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · set r := lagW3Idx v; dsimp only [tNum, tNumK0, Dβ, DβK0, t_g, αPoly, βPoly]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
          field_simp [hβ_g r, hpr]
        · simp
      rw [harg, h0, mul_zero]
    set z0_val := -eval (topProfile (g 0) (g 1) (g 2) t_g 0) P / eval (topProfile (g 0) (g 1) (g 2) t_g 0) A
    have hprod_ne : W4 * Aup4 z0_val * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z0_val))
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r (bMob r))
    obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
    simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
    have hW4_z : eval z_t W4 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
    have hAup_z : eval z_t (Aup4 z0_val) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
    have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
    let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
    have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
    have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by
      dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
    exact hfinish d_base (fun j _ ↦ hd_base_ne j) z0_val 0 (Nat.zero_le k) (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun dr _ ↦ by
      let d' := Function.update d_base r_kill dr
      have hA0_ne : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 0) A).num.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hv0 := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 0) A
        rw [hlow0_val0 d'] at hv0
        intro h0; unfold SmoothRat.val0 at hv0; rw [h0, zero_div] at hv0; exact hA0_val_ne hv0.symm
      refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, fun j hj ↦ (Nat.not_lt_zero j hj).elim, hA0_ne, ?_⟩
      rw [SmoothRat.solveOrderK_val0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      have hvA := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 0) A
      have hvB := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 0) P
      rw [hlow0_val0 d'] at hvA hvB
      unfold SmoothRat.val0 at hvA hvB; rw [hvA, hvB]


/-- **THE MASTER 4-FACE `SmoothRat` ENGINE AT `k_up = 0` (`fourFace_k0_core`)**:
Simultaneously proves:
- **Stage 1 (`isStage2 = false`):** if `¬ OmegaZeroOnPin P F_w1 0`, then `OmegaZeroOnPin P F_w1 r_kill`!
- **Stage 2 (`isStage2 = true`):** if `OmegaZeroOnPin P F_w1 0`, then `False`! -/
theorem fourFace_k0_core [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) (r_kill : Fin 4)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (hOm0 : OmegaZeroOnPin P Finset.univ 0)
    (hlower0_indep :
      (∃ (x₀ x₁ x₂ : K) (w : Fin 6 → K),
        (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) ≠ 0) ∧
        eval (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) /
            eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) (topA P x₀ x₁ x₂) ≠ 0) ∨
      (r_kill ≠ 0 ∧ r_kill ≠ 1 ∧
        ∀ x₀ x₁ x₂ : K,
          ∃ HA HB : MvPolynomial (Fin 4) K,
            HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧
            HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
            topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧
            topB P x₀ x₁ x₂ = (X 0 - X 1) * HB))
    (isStage2 : Bool)
    (hStage : if isStage2 then OmegaZeroOnPin P F_w1 0 else ¬ OmegaZeroOnPin P F_w1 0) :
    if isStage2 then False else OmegaZeroOnPin P F_w1 r_kill := by
  cases isStage2
  · by_contra hnot
    exact fourFace_k0_core_aux h hL r_kill hdiag0 hOm0 hlower0_indep false hStage false (by simp) hnot
  · exact fourFace_k0_core_aux h hL r_kill hdiag0 hOm0 hlower0_indep true hStage false (by simp) trivial

/-- **MASTER 4-FACE ENGINE COROLLARY AT `k_up = 0` (`fourFace_k0_engine`)**:
Combines Stage 1 (`isStage2 = false`) and Stage 2 (`isStage2 = true`) of `fourFace_k0_core`:
Under `hdiag0`, `hOm0`, `hlower0_indep`:
1. Unconditionally `OmegaZeroOnPin P F_w1 r_kill` holds!
2. Furthermore, `¬ OmegaZeroOnPin P F_w1 0` (so if `OmegaZeroOnPin P F_w1 0` holds, `False`)! -/
theorem fourFace_k0_engine [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) (r_kill : Fin 4)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (hOm0 : OmegaZeroOnPin P Finset.univ 0)
    (hlower0_indep :
      (∃ (x₀ x₁ x₂ : K) (w : Fin 6 → K),
        (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) ≠ 0) ∧
        eval (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) /
            eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) (topA P x₀ x₁ x₂) ≠ 0) ∨
      (r_kill ≠ 0 ∧ r_kill ≠ 1 ∧
        ∀ x₀ x₁ x₂ : K,
          ∃ HA HB : MvPolynomial (Fin 4) K,
            HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧
            HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
            topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧
            topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)) :
    ¬ OmegaZeroOnPin P F_w1 0 ∧ OmegaZeroOnPin P F_w1 r_kill := by
  have hnot0 : ¬ OmegaZeroOnPin P F_w1 0 := fun h0 ↦
    fourFace_k0_core h hL r_kill hdiag0 hOm0 hlower0_indep true h0
  exact ⟨hnot0, fourFace_k0_core h hL r_kill hdiag0 hOm0 hlower0_indep false hnot0⟩

/-- **COMPLETE `k_up = 0` EXCLUSION (`fourFace_k0_false`)**:
Closes EVERY `k_up = 0` configuration unconditionally to `False`!
- First disjunct (`lower_0` independent): `fourFace_k0_engine` at `r_kill = 0` gives `¬ Ω(F_w1, 0) ∧ Ω(F_w1, 0)`!
- Second disjunct (`topA = (X 0 - X 1) * HA, topB = (X 0 - X 1) * HB`): `fourFace_k0_engine` +
  `fourFace_k0_core_aux (checkAupOnly := true)` at `r_kill = 3` gives `¬ Ω(F_w1, 0)`, `Ω(F_w1, 3)`, and
  `aeval subW1 (upperA4 (polyFn P) 4) ≠ 0`, which `Fw1CrossKill.not_omegaZeroOnPin_F_w1_pair (k₁ := 0) (k₂ := 4)` kills! -/
theorem fourFace_k0_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (hOm0 : OmegaZeroOnPin P Finset.univ 0)
    (hlower0_indep :
      (∃ (x₀ x₁ x₂ : K) (w : Fin 6 → K),
        (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) ≠ 0) ∧
        eval (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) /
            eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) (topA P x₀ x₁ x₂) ≠ 0) ∨
      (∀ x₀ x₁ x₂ : K,
        ∃ HA HB : MvPolynomial (Fin 4) K,
          HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧
          HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
          topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧
          topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)) :
    False := by
  rcases hlower0_indep with h1 | h2
  · obtain ⟨hnot0, h0⟩ := fourFace_k0_engine h hL 0 hdiag0 hOm0 (Or.inl h1)
    exact hnot0 h0
  · obtain ⟨hnot0, h3⟩ := fourFace_k0_engine h hL 3 hdiag0 hOm0 (Or.inr ⟨by decide, by decide, h2⟩)
    have hUA4 : aeval (subW1 (K := K)) (upperA4 (polyFn P) 4) ≠ 0 := fun h0 ↦
      fourFace_k0_core_aux h hL 3 hdiag0 hOm0 (Or.inr ⟨by decide, by decide, h2⟩) false hnot0 true (fun _ ↦ rfl) h0
    refine not_omegaZeroOnPin_F_w1_pair h (k₁ := 0) (k₂ := 4) (by decide) ?_ ?_ ?_ hUA4
    · simpa [show slotOfFace (0 : Fin 5) 4 = 3 by decide] using h3
    · simpa [show slotOfFace (4 : Fin 5) 0 = 0 by decide] using hnot0
    · intro m hm
      have hslot : slotOfFace ((0 : Fin 5).succAbove m) 0 = 0 := by revert m; decide
      rwa [hslot]

end FourFaceK0Core

end IntegrableSystems.BHCC.GlobalO1LevelProp

