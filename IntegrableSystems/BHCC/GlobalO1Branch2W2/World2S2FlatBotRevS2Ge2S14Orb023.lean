module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PolePathBase
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1

/-! The standalone DPV support closure, retained outside the solution's cone. -/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

set_option maxHeartbeats 800000 in
/-- Crisp 60-line classification for `a = 0` on `{0, 2, 3}` when `pderiv k₀ P = 0` (using the
exact monomial-determinant 9-vector basis of `H9` from `e10 3`!). -/
private theorem multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 [CharZero K]
    {g : Fin 4 → K} (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hTsemi : ∀ i ∈ S1N1, ∀ j ∈ S1N1, aeval (T10Poly g i j) P = C (c i / c j) * P)
    (k₀ : Fin 10) (hpk0 : pderiv k₀ P = 0) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  -- Submodule `V := {v : Fin 10 → K | ∑ a, C (v a) * pderiv a P = 0}`!
  let V : Submodule K (Fin 10 → K) :=
    { carrier := {v | ∑ a : Fin 10, C (v a) * pderiv a P = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        show ∑ a : Fin 10, C (u a + v a) * pderiv a P = 0
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]; rw [hu, hv, add_zero]
      smul_mem' := fun r {v} hv ↦ by
        show ∑ a : Fin 10, C (r * v a) * pderiv a P = 0
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]; rw [hv, mul_zero] }
  have hT_exp {i j : Fin 5} (_hi : i ∈ S1N1) (_hj : j ∈ S1N1) (v : Fin 10 → K) (a : Fin 10) :
      T10 g i j v a = ∑ k : Fin 10, v k * T10 g i j (e10 k) a := by
    have h := eval_aeval_T10Poly g i j (X a) v
    simp only [aeval_X, T10Poly, linPoly10, map_sum, map_mul, eval_C, eval_X] at h
    rw [← h]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hT_mem {v : Fin 10 → K} (hv : v ∈ V) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
      T10 g i j v ∈ V := by
    show ∑ a : Fin 10, C (T10 g i j v a) * pderiv a P = 0
    -- Chain rule on `aeval (T10Poly g i j) P = C (c i / c j) * P`!
    have hpd_chain_gen (k : Fin 10) (F : MvPolynomial (Fin 10) K) :
        pderiv k (aeval (T10Poly g i j) F) =
          ∑ a : Fin 10, C (T10 g i j (e10 k) a) * aeval (T10Poly g i j) (pderiv a F) := by
      have hT_pd (a : Fin 10) : pderiv k (T10Poly g i j a) = C (T10 g i j (e10 k) a) := by
        unfold T10Poly linPoly10
        rw [map_sum]; simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
      | mul_X p b ih =>
        simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, hT_pd,
          map_add, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
          · intro h; exact absurd (Finset.mem_univ b) h
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hpd_chain (k : Fin 10) := hpd_chain_gen k P
    have hinv_T (F : MvPolynomial (Fin 10) K) : aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
      refine MvPolynomial.funext fun w ↦ ?_
      have hev (i' j' : Fin 5) (hi' : i' ∈ S1N1) (hj' : j' ∈ S1N1) (w' : Fin 10 → K) (a : Fin 10) :
          eval w' (T10Poly g i' j' a) = T10 g i' j' w' a := by
        unfold T10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
        rw [hT_exp hi' hj' w' a]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [eval_aeval_s14]
      have h1' : (fun a ↦ eval w (T10Poly g j i a)) = T10 g j i w := funext (hev j i hj hi w)
      rw [h1', eval_aeval_s14]
      have h2' : (fun a ↦ eval (T10 g j i w) (T10Poly g i j a)) = T10 g i j (T10 g j i w) :=
        funext (hev i j hi hj _)
      rw [h2']; unfold T10; rw [A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hj, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]
    have hsum0 : ∑ a : Fin 10, C (T10 g i j v a) * aeval (T10Poly g i j) (pderiv a P) = 0 := by
      have h1 : ∑ k : Fin 10, C (v k) * pderiv k (aeval (T10Poly g i j) P) = 0 := by
        rw [hTsemi i hi j hj]
        have h2 : ∑ k : Fin 10, C (v k) * pderiv k (C (c i / c j) * P) =
            C (c i / c j) * ∑ k : Fin 10, C (v k) * pderiv k P := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]; ring
        rw [h2, hv, mul_zero]
      rw [← h1]
      simp_rw [hpd_chain, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hT_exp hi hj v a, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    have h2 := congrArg (aeval (T10Poly g j i)) hsum0
    rw [map_zero, map_sum] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, hinv_T]
  have he10_same (a : Fin 10) : e10 (K := K) a a = 1 := by fin_cases a <;> rfl
  have he10_ne (a b : Fin 10) (h : b ≠ a) : e10 (K := K) a b = 0 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
  -- `e10 k₀ ∈ V`!
  have hk0_mem : e10 k₀ ∈ V := by
    show ∑ a : Fin 10, C (e10 k₀ a) * pderiv a P = 0
    rw [Finset.sum_eq_single k₀]
    · rw [he10_same, map_one, one_mul, hpk0]
    · intro a _ ha; rw [he10_ne k₀ a ha, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  -- First show `e10 3 ∈ V` from ANY `k₀ : Fin 10` (1-2 lines each, pure monomials in `g 0, g 2, g 3`)!
  have he4_to_e3 (he4 : e10 4 ∈ V) : e10 3 ∈ V := by
    have h1 : T10 g 0 3 (T10 g 4 0 (e10 4)) ∈ V := hT_mem (hT_mem he4 hS4 hS0) hS0 hS3
    have heq : T10 g 0 3 (T10 g 4 0 (e10 4)) = (g 3 / g 2) • e10 3 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at h1
    have h2' := V.smul_mem (g 2 / g 3) h1
    rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h2, one_smul] at h2'
  have he8_to_e4 (he8 : e10 8 ∈ V) : e10 4 ∈ V := by
    have hv1 : T10 g 0 3 (e10 8) - e10 8 ∈ V := V.sub_mem (hT_mem he8 hS0 hS3) he8
    have hv2 : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) ∈ V :=
      V.sub_mem (hT_mem hv1 hS4 hS3) hv1
    have heq : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) = (g 2)⁻¹ • e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at hv2
    have h2' := V.smul_mem (g 2) hv2
    rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
  have he2_to_e4 (he2 : e10 2 ∈ V) : e10 4 ∈ V := by
    have hv : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) ∈ V :=
      V.sub_mem (hT_mem he2 hS3 hS0) (hT_mem he2 hS4 hS0)
    have heq : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) = e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rwa [heq] at hv
  have he3_mem : e10 3 ∈ V := by
    have hk0_cases : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 4 ∨
        k₀ = 5 ∨ k₀ = 6 ∨ k₀ = 7 ∨ k₀ = 8 ∨ k₀ = 9 :=
      (by decide : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
        k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) k₀
    rcases hk0_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hT_mem hk0_mem hS3 hS0
      have heq : T10 g 3 0 (e10 0) = e10 3 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at h1
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)
      have heq : T10 g 4 0 (e10 1) - T10 g 3 0 (e10 1) = e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at hv
    · exact he4_to_e3 (he2_to_e4 hk0_mem)
    · exact hk0_mem
    · exact he4_to_e3 hk0_mem
    · refine he4_to_e3 ?_
      have hv1 := hT_mem hk0_mem hS3 hS0
      have hv2 := V.sub_mem (hT_mem hv1 hS4 hS0) (hT_mem hv1 hS3 hS0)
      have heq : T10 g 4 0 (T10 g 3 0 (e10 5)) - T10 g 3 0 (T10 g 3 0 (e10 5)) = (g 3 / g 0) • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv2
      have h2' := V.smul_mem (g 0 / g 3) hv2
      rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h0, one_smul] at h2'
    · refine he4_to_e3 (he8_to_e4 ?_)
      have hv := hT_mem hk0_mem hS0 hS3
      have heq : T10 g 0 3 (e10 6) = (g 0 / g 2) • e10 8 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2 / g 0) hv
      rwa [smul_smul, div_mul_div_cancel₀ h0, div_self h2, one_smul] at h2'
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS3) hk0_mem
      have heq : T10 g 4 3 (e10 7) - e10 7 = (g 2)⁻¹ • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2) hv
      rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
    · exact he4_to_e3 (he8_to_e4 hk0_mem)
    · refine he4_to_e3 (he2_to_e4 ?_)
      have hv := V.add_mem (V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)) hk0_mem
      have heq : (T10 g 4 0 (e10 9) - T10 g 3 0 (e10 9)) + e10 9 = -(g 0)⁻¹ • e10 2 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (-g 0) hv
      rwa [smul_smul, neg_mul_neg, mul_inv_cancel₀ h0, one_smul] at h2'
  -- From `e10 3 ∈ V`, our 9 explicit vectors in `V` span ALL of `H9 := ker(uCov10 g)`!
  -- Prove `∀ v : Fin 10 → K, ∑ a, uCov10 g a * v a = 0 → v ∈ V` via duality (every `u ∈ V^⊥` is `λ • uCov10 g`)!
  let v1 := e10 (K := K) 3
  let v2 := T10 g 0 3 v1
  let v3 := T10 g 3 0 v1
  let v4 := T10 g 4 0 v1
  let v5 := T10 g 0 3 v2
  let v6 := T10 g 4 3 v2
  let v7 := T10 g 0 4 v2
  let v8 := T10 g 3 0 v3
  let v9 := T10 g 3 0 v4
  have hv_mem : v1 ∈ V ∧ v2 ∈ V ∧ v3 ∈ V ∧ v4 ∈ V ∧ v5 ∈ V ∧ v6 ∈ V ∧ v7 ∈ V ∧ v8 ∈ V ∧ v9 ∈ V :=
    ⟨he3_mem, hT_mem he3_mem hS0 hS3, hT_mem he3_mem hS3 hS0, hT_mem he3_mem hS4 hS0,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS3, hT_mem (hT_mem he3_mem hS0 hS3) hS4 hS3,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS4, hT_mem (hT_mem he3_mem hS3 hS0) hS3 hS0,
     hT_mem (hT_mem he3_mem hS4 hS0) hS3 hS0⟩
  have hH9_sub : ∀ w : Fin 10 → K, (∑ a : Fin 10, uCov10 g a * w a = 0) → w ∈ V := by
    intro w hw_orth
    by_contra hnot
    have hq_ne : V.mkQ w ≠ 0 := fun h0' ↦ hnot ((Submodule.Quotient.mk_eq_zero V).mp h0')
    let bQ := Module.Basis.ofVectorSpace K ((Fin 10 → K) ⧸ V)
    have hex : ∃ idx, bQ.repr (V.mkQ w) idx ≠ 0 := by
      by_contra hall; push Not at hall; apply hq_ne
      exact bQ.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm)
    obtain ⟨idx, hidx⟩ := hex
    let φ : (Fin 10 → K) →ₗ[K] K := ((Finsupp.lapply idx).comp bQ.repr.toLinearMap).comp V.mkQ
    let u : Fin 10 → K := fun a ↦ φ (e10 a)
    have hφ_eq (x : Fin 10 → K) : φ x = ∑ a : Fin 10, u a * x a := by
      have hx : x = ∑ a : Fin 10, x a • e10 a := by
        funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp [he10_same]
        · intro a _ hab; simp [he10_ne a b (Ne.symm hab)]
        · intro h; exact absurd (Finset.mem_univ b) h
      conv_lhs => rw [hx]
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hu_V (x : Fin 10 → K) (hx : x ∈ V) : ∑ a : Fin 10, u a * x a = 0 := by
      rw [← hφ_eq]; dsimp only [φ]
      rw [LinearMap.comp_apply]
      change ((Finsupp.lapply idx).comp bQ.repr.toLinearMap) (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero]
    have hv2_eq : v2 = e10 0 := by
      funext a; fin_cases a <;> simp [v2, v1, T10, A10Mat, A10MatInv, e10, hg1]
    have hv3_eq : v3 = ![0, -(g 2 / g 0), 0, 0, 0, 0, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v3, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    have hv4_eq : v4 = ![0, -(g 2 / g 0), -(g 2 / g 0), 0, 0, 1, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v4, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    -- The 9 equations `u · v_k = 0` (`k = 1..9`) uniquely pin `u = (u 9 / g 3) • uCov10 g`!
    have e1 := hu_V v1 hv_mem.1
    have e2 := hu_V v2 hv_mem.2.1
    have e3 := hu_V v3 hv_mem.2.2.1
    have e4 := hu_V v4 hv_mem.2.2.2.1
    have e5 := hu_V v5 hv_mem.2.2.2.2.1
    have e6 := hu_V v6 hv_mem.2.2.2.2.2.1
    have e7 := hu_V v7 hv_mem.2.2.2.2.2.2.1
    have e8 := hu_V v8 hv_mem.2.2.2.2.2.2.2.1
    have e9 := hu_V v9 hv_mem.2.2.2.2.2.2.2.2
    rw [hv2_eq] at e2
    rw [hv3_eq] at e3
    rw [hv4_eq] at e4
    simp only [v5, v6, v7, v8, v9, hv2_eq, hv3_eq, hv4_eq] at e5 e6 e7 e8 e9
    simp [Fin.sum_univ_def, hfr10, v1, T10, A10Mat, A10MatInv, e10, hg1] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    -- `u = (u 9 / g 3) • uCov10 g`!
    set l : K := u 9 / g 3
    have hu_eq (a : Fin 10) : u a = l * uCov10 g a := by
      have hu3 : u 3 = 0 := by linear_combination e1
      have hu0 : u 0 = 0 := by linear_combination e2
      have hu7 : u 7 = 0 := by
        have h1 : (-(g 2 ^ 2 * g 0)) * u 7 = 0 := by field_simp [h0, h2, h3] at e8; linear_combination e8
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) h0))
      have hu2 : u 2 = -(g 0 * u 9) := by
        have h1 : (-(g 0 / g 3)) * (u 2 + g 0 * u 9) = 0 := by
          field_simp [h0, h2, h3] at e7 ⊢; linear_combination e7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h3))
        linear_combination h2'
      have hu4 : u 4 = 0 := by
        have h1 : (-g 0) * u 4 = 0 := by
          field_simp [h0, h2, h3] at e6; linear_combination e6 - g 2 * hu0 + g 0 * hu2
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h0)
      have hu6 : u 6 = g 0 * l := by
        have h1 : (-(g 0 * g 3)) * (g 3 * u 6 + u 2) = 0 := by
          field_simp [h0, h2, h3] at e9
          linear_combination e9 - g 2 * g 3 * hu0 + g 0 * g 2 * hu4 + g 0 * g 2 ^ 2 * hu7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero h0 h3))
        dsimp only [l]; field_simp [h3]; linear_combination h2' - hu2
      have hu1 : u 1 = -(g 0 * g 2 * l) := by
        have h1 : (-(g 2 / g 0)) * (u 1 + g 2 * u 6) = 0 := by
          field_simp [h0, h2, h3] at e3 ⊢; linear_combination e3
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h2 h0))
        linear_combination h2' - g 2 * hu6
      have hu8 : u 8 = g 2 * l := by
        have h1 : (-(g 0 / g 2)) * (u 1 + g 0 * u 8) = 0 := by
          field_simp [h0, h2, h3] at e5 ⊢; linear_combination e5
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h2))
        have h3' : g 0 * (u 8 - g 2 * l) = 0 := by linear_combination h2' - hu1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left h0)
      have hu5 : u 5 = -(g 2 * g 3 * l) := by
        have h1 : u 5 - (g 2 / g 0) * u 2 = 0 := by
          field_simp [h0, h2, h3] at e4 e3 ⊢; linear_combination e4 - e3
        have h2' : u 5 = (g 2 / g 0) * u 2 := sub_eq_zero.mp h1
        rw [h2', hu2]; dsimp only [l]; field_simp [h0, h3]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
          a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 :=
        (by decide : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
          x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) a
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [uCov10]
      · rw [hu0, hg1]; ring
      · rw [hu1]; ring
      · rw [hu2]; dsimp only [l]; field_simp [h3]
      · rw [hu3, hg1]; ring
      · rw [hu4, hg1]; ring
      · rw [hu5]; ring
      · rw [hu6]; ring
      · rw [hu7, hg1]; ring
      · rw [hu8]; ring
      · dsimp only [l]; field_simp [h3]
    apply hidx
    change φ w = 0
    rw [hφ_eq w]
    calc ∑ a : Fin 10, u a * w a = l * ∑ a : Fin 10, uCov10 g a * w a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_eq a]; ring
      _ = 0 := by rw [hw_orth, mul_zero]
  -- Now `H9 ≤ V` implies `P = C (eval (e10 6) P / g 0 ^ d) * (P1Poly g) ^ d`!
  have hhom_ev_smul (t : K) (x : Fin 10 → K) : eval (t • x) P = t ^ d * eval x P := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s.sum (fun _ k ↦ k) = d := isHomog_sum_eq_s14 hPhom (MvPolynomial.mem_support_iff.mp hs)
    have hprod : (∏ a : Fin 10, (t * x a) ^ s a) = t ^ d * ∏ a : Fin 10, x a ^ s a := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ a : Fin 10, s a = d := by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsd
      rw [hsum]
    simp only [Pi.smul_apply, smul_eq_mul, hprod]; ring
  have htrans (w : Fin 10 → K) (hw : ∑ a : Fin 10, uCov10 g a * w a = 0) (x : Fin 10 → K) :
      eval (x + w) P = eval x P := by
    let f : Polynomial K :=
      MvPolynomial.eval₂ Polynomial.C (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) P
    have hpe (F : MvPolynomial (Fin 10) K) (t : K) :
        (MvPolynomial.eval₂ Polynomial.C
          (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).eval t =
          eval (x + t • w) F := by
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p a ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
        ring
    have hf_ev (t : K) : f.eval t = eval (x + t • w) P := hpe P t
    have hd_ev_gen (F : MvPolynomial (Fin 10) K) (t : K) :
        (MvPolynomial.eval₂ Polynomial.C
          (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).derivative.eval t =
          eval (x + t • w) (∑ a : Fin 10, C (w a) * pderiv a F) := by
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq =>
        simp only [eval₂_add, Polynomial.derivative_add, Polynomial.eval_add, map_add,
          mul_add, Finset.sum_add_distrib, hp, hq]
      | mul_X p b ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Polynomial.derivative_add,
          Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one, mul_zero,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_zero, zero_mul, ih, hpe, Derivation.leibniz, pderiv_X, smul_eq_mul,
          map_sum, map_add, map_mul, eval_C, eval_X]
        have hsum_split :
            ∑ a : Fin 10, w a * (MvPolynomial.eval (x + t • w) p *
              MvPolynomial.eval (x + t • w) (Pi.single (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) a 1 b) +
              (x b + t * w b) * MvPolynomial.eval (x + t • w) (pderiv a p)) =
            MvPolynomial.eval (x + t • w) p * w b +
              (x b + t * w b) * ∑ a : Fin 10, w a * MvPolynomial.eval (x + t • w) (pderiv a p) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single b]
            · simp [mul_comm]
            · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
            · intro h; exact absurd (Finset.mem_univ b) h
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_split ⊢
        rw [hsum_split]; ring
    have hf_deriv : f.derivative = 0 := Polynomial.funext fun t ↦ by
      rw [hd_ev_gen P t, hH9_sub w hw, map_zero, Polynomial.eval_zero]
    have hf_const : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hf_deriv
    have h1 := congrArg (Polynomial.eval 1) hf_const
    rw [hf_ev 1, one_smul, Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero, hf_ev 0,
      zero_smul, add_zero] at h1
    exact h1
  have hP_eq : P = C (eval (e10 6) P / g 0 ^ d) * (P1Poly g) ^ d := by
    refine MvPolynomial.funext fun x ↦ ?_
    set lam : K := eval x (P1Poly g) / g 0
    have hw_orth : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) = 0 := by
      have hP1 : eval x (P1Poly g) = ∑ a : Fin 10, uCov10 g a * x a := by
        unfold P1Poly; simp only [map_sum, map_mul, eval_C, eval_X]
      have h6 : uCov10 g 6 = g 0 := rfl
      have hsum : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) =
          (∑ a : Fin 10, uCov10 g a * x a) - lam * uCov10 g 6 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_eq_single 6]
        · simp [he10_same]; ring
        · intro a _ ha; simp [he10_ne 6 a ha]
        · intro h; exact absurd (Finset.mem_univ 6) h
      rw [hsum, ← hP1, h6]; dsimp only [lam]; rw [div_mul_cancel₀ _ h0, sub_self]
    have htr := htrans (x - lam • e10 6) hw_orth (lam • e10 6)
    rw [add_sub_cancel] at htr
    rw [htr, hhom_ev_smul lam (e10 6), map_mul, map_pow, eval_C]
    dsimp only [lam]; rw [div_pow]; ring
  have he6_ne : eval (e10 6) P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
  -- Evaluating at `t • e10 6` shows `degreeOf 6 P = d`, so `d ≤ 1` by `hMA 6`!
  have hd_le1 : d ≤ 1 := by
    have hcoeff_d : P.coeff (Finsupp.single 6 d) = eval (e10 6) P := by
      let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
        (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) P
      have hf_ev_gen (F : MvPolynomial (Fin 10) K) (t : K) :
          (MvPolynomial.eval₂ Polynomial.C
            (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) F).eval t =
            eval (t • e10 6) F := by
        induction F using MvPolynomial.induction_on with
        | C α => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p a ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          by_cases ha : a = 6
          · subst ha; simp [he10_same]
          · simp [ha, he10_ne 6 a ha]
      have hf_ev (t : K) : f.eval t = t ^ d * eval (e10 6) P := by
        rw [hf_ev_gen P t, hhom_ev_smul t (e10 6)]
      have hf_eq : f = Polynomial.C (eval (e10 6) P) * Polynomial.X ^ d :=
        Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      have hf_coeff : f.coeff d = P.coeff (Finsupp.single 6 d) := by
        dsimp only [f]; conv_lhs => rw [P.as_sum]
        rw [eval₂_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (Finsupp.single 6 d)]
        · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro s hs hne
          rw [eval₂_monomial]
          by_cases hother : ∃ a : Fin 10, a ≠ 6 ∧ s a ≠ 0
          · obtain ⟨a, ha6, hsa⟩ := hother
            have hprod0 : (s.prod fun b e ↦ (if b = 6 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsa)
                (by dsimp only; rw [ite_eq_right ha6, zero_pow hsa])
            rw [hprod0, mul_zero, Polynomial.coeff_zero]
          · push Not at hother
            have hs_eq : s = Finsupp.single 6 (s 6) := by
              ext a; by_cases ha : a = 6
              · subst ha; simp
              · rw [Finsupp.single_eq_of_ne ha]; exact hother a ha
            have hsd : s 6 ≠ d := fun heq ↦ hne (by rw [hs_eq, heq])
            rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
        · intro hnot
          have h0' : P.coeff (Finsupp.single 6 d) = 0 := MvPolynomial.notMem_support_iff.mp hnot
          rw [h0', eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
      rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hmem : Finsupp.single (6 : Fin 10) d ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_d]; exact he6_ne)
    have hle := (MvPolynomial.monomial_le_degreeOf (6 : Fin 10) hmem).trans (hMA 6)
    simpa [Finsupp.single_eq_same] using hle
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · left; refine ⟨rfl, eval (e10 6) P, he6_ne, ?_⟩
    simpa using hP_eq
  · right; refine ⟨rfl, eval (e10 6) P / g 0, div_ne_zero he6_ne h0, ?_⟩
    simpa using hP_eq

private theorem w3Spill_eq_lookup_s14 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5)
    (c : Fin 4 → Option (Fin 6))
    (hc : ∀ (q : Fin 4) (r : Fin 6), Fin.insertNth (m.succAbove q) false (w2V r) = u₅ ↔ c q = some r) :
    w3Spill a u₅ m = ![0, 0, 0, 0, 0, 0, (c 0).elim 0 a, (c 1).elim 0 a, (c 2).elim 0 a, (c 3).elim 0 a] := by
  have hq (q : Fin 4) : w3SpillQ a u₅ m q = (c q).elim 0 a := by
    unfold w3SpillQ; simp only [decide_eq_true_eq]
    cases hcq : c q with
    | none =>
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ ?_
      have hnone := (hc q r).mp heq; rw [hcq] at hnone; cases hnone
    | some r₀ =>
      rw [Finset.sum_eq_single r₀]
      · exact ite_eq_left ((hc q r₀).mpr hcq)
      · intro r _ hne
        exact ite_eq_right fun heq ↦ hne (Option.some.inj (hcq.symm.trans ((hc q r).mp heq))).symm
      · intro h; exact absurd (Finset.mem_univ r₀) h
  funext k; fin_cases k <;> simp [w3Spill, hq]

private def ins5_s14 (m : Fin 5) (val : Bool) (v : Vertex 4) : Vertex 5 :=
  match m with
  | 0 => ![val, v 0, v 1, v 2, v 3]
  | 1 => ![v 0, val, v 1, v 2, v 3]
  | 2 => ![v 0, v 1, val, v 2, v 3]
  | 3 => ![v 0, v 1, v 2, val, v 3]
  | 4 => ![v 0, v 1, v 2, v 3, val]

private theorem insertNth_eq_ins5_s14 (m : Fin 5) (val : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) m val v = ins5_s14 m val v := by
  revert m val v; decide

private theorem eval_tauUp_uCov15N1_special_s14 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (ha5 : a 5 * g 0 = a 2 * g 2) (ha1 : a 1 * g 3 = a 2 * g 2)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (η : Vertex 5 → K) :
    eval (tauUp R b η i) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) =
      eval (tauUp R b η 0) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) := by
  have hu_sing (p : Fin 4) : uCov15N1 g a (singV p) = if p = 1 then -(a 2 * g 2) else 0 := by
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
    have hs03 := w3Spill_eq_lookup_s14 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have hs00 := w3Spill_eq_lookup_s14 a ![true, true, false, false, false] 0 ![none, some 5, some 5, some 5] (by decide)
    have hs13 := w3Spill_eq_lookup_s14 a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hs10 := w3Spill_eq_lookup_s14 a ![true, false, true, false, false] 0 ![some 5, none, some 4, some 4] (by decide)
    have hs24 := w3Spill_eq_lookup_s14 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have hs20 := w3Spill_eq_lookup_s14 a ![true, false, false, true, false] 0 ![some 4, some 4, none, some 3] (by decide)
    have hs33 := w3Spill_eq_lookup_s14 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hs30 := w3Spill_eq_lookup_s14 a ![true, false, false, false, true] 0 ![some 3, some 3, some 3, none] (by decide)
    fin_cases p
    · change uCov15N1 g a (singV 0) = 0; unfold uCov15N1
      rw [ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs03, hs00, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 1) = -(a 2 * g 2); unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs13, hs10, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha4, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 2) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs24, hs20, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3, ha4]; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 3) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs33, hs30, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3]; field_simp [h0, h2, h3]; ring
  have hev_m (m : Fin 5) :
      eval (tauUp R b η m) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) =
        -(a 2 * g 2) * tauUp R b η m (singV 1) +
        ∑ k : Fin 10, uCov10 g k * tauUp R b η m (w23V k) := by
    rw [map_sum]; simp only [map_mul, eval_C, eval_X]
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        ({bot4V, top4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
    have hd1 : Disjoint ({bot4V, top4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
        (Finset.univ.image w23V) := by decide
    have hd2 : Disjoint ({bot4V, top4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have h01 : ∑ u ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a u * tauUp R b η m u = 0 := by
      rw [Finset.sum_pair (by decide : bot4V ≠ top4V), uCov15N1_bot, uCov15N1_top]; ring
    have h02 : ∑ u ∈ Finset.univ.image singV, uCov15N1 g a u * tauUp R b η m u =
        -(a 2 * g 2) * tauUp R b η m (singV 1) := by
      rw [Finset.sum_image (fun p _ q _ h ↦ by revert p q h; decide), Fin.sum_univ_four]
      simp [hu_sing]
    rw [h01, h02, zero_add, Finset.sum_image (fun j _ k _ h ↦ w23V_injective h)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [uCov15N1_apply_w23V]
  rw [hev_m i, hev_m 0]
  have htau_le2 (m : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
      tauUp R b η m v = η (Fin.insertNth m true v) := by
    have hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by revert m v hv; decide
    unfold tauUp; rw [ite_eq_left hlt4]
  have h1' : a 1 = a 2 * g 2 / g 3 := eq_div_of_mul_eq h3 ha1
  have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, w23V]
  simp only [htau_le2 _ (singV 1) (by decide), htau_le2 _ (w2V 0) (by decide),
    htau_le2 _ (w2V 1) (by decide), htau_le2 _ (w2V 2) (by decide),
    htau_le2 _ (w2V 3) (by decide), htau_le2 _ (w2V 4) (by decide),
    htau_le2 _ (w2V 5) (by decide), hW23, Fin.sum_univ_six, Fin.sum_univ_four,
    insertNth_eq_ins5_s14]
  dsimp [uCov10]
  rw [hg1, ha0, ha3, ha4, h1', h5']
  fin_cases i
  · rfl
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring

set_option maxHeartbeats 800000 in
/-- **Unconditional `{0, 2, 3}` `r ≥ 2` Closure (`false_of_w3SuppEq_023_r_ge_2`):**
closes the `{0, 2, 3}` (and by `revDirPoly`, `{0, 1, 3}`) orbit unconditionally at ALL `r ≥ 2`! -/
theorem false_of_w3SuppEq_023_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 2, 3})
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1) :
    False := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  set r := globalMinOrderBT hCR
  have hg1 : clearedGradX R (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hg2 : clearedGradX R (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  have hg3 : clearedGradX R (lagW3 3) ≠ 0 := (hT 3).mpr (by decide)
  -- Get `hTR3` on a Zariski-open `P_open` AND `Dr ≠ 0` on `Dp`!
  obtain ⟨_, P_open, hP_open_ne, hP_open_spec⟩ :=
    n1_Dr_data_of_doublePoleVanish h.hQ h.hα h.hΔ h.hW0R h.hA1R h.hB1R h.hW2R h.hvanQ h.hvanR
      hg1 hg0 hg2 hg3
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  -- Pick ONE generic point `x : Fin 4 → K` avoiding `allDegAlpha R`, `allDegA R`, `P_open`,
  -- `rename Fin.rev (wronskian2 Q)`, and `clearedGradX R (lagW3 0, 2, 3)`!
  have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename Fin.succ F ≠ 0 := fun h0 ↦
    hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2Q_rev_ne : rename Fin.rev (wronskian2 Q) ≠ 0 := fun h0 ↦
    h.hW2Q (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hA_ne : allDegA R ≠ 0 := by
    intro h0
    have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha R) * x' 0 +
        eval (midTriple x') (allDegGamma R) = 0 := by
      have hx' := congrArg (MvPolynomial.eval x') h0
      unfold allDegA at hx'
      have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
      simpa [eval_rename, hmx] using hx'
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
    have h1 := hev ![1, m 0, m 1, m 2]
    have h2 := hev ![0, m 0, m 1, m 2]
    have hmid1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    have hmid2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    rw [hmid1] at h1; rw [hmid2] at h2
    simp only [Matrix.cons_val_zero] at h1 h2
    exact hm (by linear_combination h1 - h2)
  let P_big : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ P_open *
    rename Fin.succ Dp *
    rename Fin.succ (rename Fin.rev (wronskian2 Q)) *
    clearedGradX R (lagW3 0) * clearedGradX R (lagW3 2) * clearedGradX R (lagW3 3)
  have hP_big_ne : P_big ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hren_ne hαR) hA_ne) (hren_ne hP_open_ne)) (hren_ne hDp_ne)) (hren_ne hW2Q_rev_ne)) hg0) hg2) hg3
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_big_ne
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [P_big, map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hαx, hAx⟩, hP_m⟩, hDp_m⟩, hW2Q_m⟩, hgx0⟩, hgx2⟩, hgx3⟩ := hx
  have hDr_ne_x : homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) ≠ 0 :=
    hDp_spec (midTriple x) hDp_m
  have hTR3 : ∀ v : Vertex 4, v 3 = true →
      (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))).degreeOf v = 0 :=
    (hP_open_spec (midTriple x) hP_m).1
  have hW2Q_sum : ∑ q : Fin 4,
      eval (poleZ (xShift0 R x 0)) (pderiv (singV q) (pderiv top4V R)) ≠ 0 := by
    intro hsum0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    rw [hsum0, mul_zero, eval_rename] at heq
    exact hW2Q_m heq
  -- Set up `b`, `U`, `a`, `g` at `x`!
  set b : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
  set U : Vertex 4 → K := oneStepProfY R x 0
  set a : Fin 6 → K := fun k ↦ -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hg_1 : g 1 = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg1
    rw [map_zero, eval_clearedGradX R (lagW3 1) x hαx] at hcg
    have hsp1 : eval (splitProfX R x) (pderiv (lagW3 1) R) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    dsimp only [g]; rw [hsp1, neg_zero, zero_div]
  have hg_0 : g 0 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 0) x hαx] at hgx0
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx0)) hAx
  have hg_2 : g 2 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 2) x hαx] at hgx2
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx2)) hAx
  have hg_3 : g 3 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 3) x hαx] at hgx3
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx3)) hAx
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hαx hAx
  have hU_layU : U = layU R (x 0) (x 1) (x 2) (x 3) := by
    have hx_eq : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
    funext v; unfold U oneStepProfY layU topProfile
    rw [hx_eq]
    have hle := Cube.CountingCompletion.weight_le v
    have hwf : (weightFin5 v : ℕ) = Cube.weight v :=
      (by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h' | h' | h' | h' | h' <;>
      simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext hwf, h']
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR h.hW0R h.hA1R h.hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).2; rwa [update_eq_self] at this
  have hreg (j : Fin 5) : eval (lower4 b j) (pderiv top4V R) ≠ 0 := by
    rw [(eval_layB_A_B hMAR x j).1]; exact hAx
  have hU_eq (i : Fin 5) : upLimB b (lowVal R b) i = U := by
    rw [hU_layU]; exact upLimB_layB_eq_layU hMAR hΔR hαx hAx i
  -- Off the 1-parameter special locus, `false_of_n1_off_special_locus` kills immediately!
  by_cases hsp : a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2
  · obtain ⟨ha0, ha3, ha4, ha52, ha12⟩ := hsp
    have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
    have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
    have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
    have hSURJ : ∀ i ∈ S1N1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun _ hi ↦
      surj_n1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 hi
    have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
      fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hn (midTriple x)
    have hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0 :=
      eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
    -- `infUpSer` coeff 1 = `tauUp R b η' m'`!
    have hinf_tau (η' : Vertex 5 → K) (m' : Fin 5) :
        (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v - PowerSeries.C (U v))) =
          tauUp R b η' m' := by
      -- Matches `genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v` at coeff 1 since `r ≥ 2`!
      have hAs1 : eval (xShift0 R x 1) (allDegA R) ≠ 0 := by
        rw [eval_allDegA_xShift0 R hαx 1, mul_one]; exact hαx
      have hL0_eq (v : Vertex 4) :
          -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
            -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
        set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
        have hxs : x = xShift0 R x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
        have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
        have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
          conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
        have hsp' : eval (splitProfX R x) (pderiv v R) =
            t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
          have hlin := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
          have hlin0 := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
          have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
            conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
          rw [← h1] at hlin; rw [update_eq_self, hvanQ_pole v] at hlin0
          linear_combination hlin - hlin0
        rw [hAt, hsp']; field_simp [hαx, ht₀]
      have hth1 (m : Fin 5) : theta1 R (xShift0 R x 1) η' m =
          ∑ k : Fin 6, a k * η' (Fin.insertNth m false (w2V k)) +
          ∑ p : Fin 4, g p * η' (Fin.insertNth m false (lagW3 p)) := by
        rw [theta1_xShift0 hMAR hΔR hαx one_ne_zero η' m]
        have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
            (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
              (1 : K)⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
              η' (Fin.insertNth m false v)) =
            ∑ v ∈ Finset.univ.erase top4V,
              (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hv), hvanQ_pole v, neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
        rw [hrew]
        have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
            ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
        have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
            (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
        have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
        have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by decide
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
        have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
          rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_s14 hCQ.multiAffine h.hvanQ hαx]; ring
        have h0_w1 : ∑ v ∈ Finset.univ.image singV,
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
          rw [Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h')]
          exact Finset.sum_eq_zero fun p _ ↦ by
            rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hαx p]; ring
        rw [h0_bot, h0_w1, zero_add, zero_add,
          Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h'),
          Finset.sum_image (fun a' _ b' _ h' ↦ lagW3_injective h')]
      have hgen1 : (fun v ↦ PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v - PowerSeries.C (U v))) =
          tauUp R b η' m' := by
        funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
        by_cases hvt : v = top4V
        · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
        · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
          by_cases hv3 : Cube.weight v = 3
          · obtain ⟨q, rfl⟩ := (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
            have hidx : PoleJetGood.lagIdx (lagW3 q) = q := (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
            rw [ite_eq_left hv3, hidx]; dsimp only; rw [hth1, hW23]
          · have hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 :=
              (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
                Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) m' v hvt hv3
            rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
      rw [← hgen1]; funext v
      have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η' M) = 0 := fun M ↦ by simp [etaSer]
      have hagree : PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v) =
          PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v) := by
        unfold infUpSer genUpSer
        by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
        · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
            have := (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight (Fin.insertNth i' true v' : Vertex 5) = Cube.weight v' + 1) m' v
            omega
          rw [dite_eq_left hlt, dite_eq_left hlt, oneStepBg5_xShift0_eq R x 1 ⟨_, hlt⟩ hne0]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
          by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
          · rw [ite_eq_left heq4, ite_eq_left heq4]
            exact ((coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van one_ne_zero hu0 _).1 1 (by omega)).symm
          · rw [ite_eq_right heq4, ite_eq_right heq4]
      simp only [map_sub, hagree]
    -- Define `Λ := ∑ v, C (uCov15N1 g a v) * X v`!
    let Λ : MvPolynomial (Vertex 4) K := ∑ v : Vertex 4, C (uCov15N1 g a v) * X v
    have hΛ_hom : Λ.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ ↦ by
        simpa using (isHomogeneous_C (Vertex 4) (uCov15N1 g a v)).mul (isHomogeneous_X K v)
    have hΛ_top : Λ.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun v _ ↦ ?_))
      by_cases hv : v = top4V
      · subst hv; rw [uCov15N1_top, map_zero, zero_mul, MvPolynomial.degreeOf_zero]
      · exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X, ite_eq_right (Ne.symm hv)])
    have hΛ_w3 (q : Fin 4) : pderiv (lagW3 q) Λ = C (g q) := by
      dsimp only [Λ]; rw [map_sum, Finset.sum_eq_single (lagW3 q)]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, mul_one,
          show lagW3 q = w23V ⟨q.1 + 6, by omega⟩ from by fin_cases q <;> rfl,
          uCov15N1_apply_w23V]
        fin_cases q <;> simp [uCov10, hg_1]
      · intro v _ hv
        rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hv, smul_eq_mul, smul_eq_mul,
          mul_zero, mul_zero, add_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hΛ_inv (i : Fin 5) (η : Vertex 5 → K) : eval (tauUp R b η i) Λ = eval (tauUp R b η 0) Λ :=
      eval_tauUp_uCov15N1_special_s14 R b a g hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23 i η
    -- Minimal order `a_ord` and leading part `L` of `shiftPolyBT U (pderiv top4V R)`
    have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_aw3 hCR))
    set a_ord : ℕ := Nat.find hexA
    have hL_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hexA
    have ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hexA hn hne
    have ha1 : 1 ≤ a_ord := by
      by_contra h0; have : a_ord = 0 := by omega
      rw [this] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hA0)
    set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
    have hLhom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
    have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
      (degreeOf_homogPartBT_le a_ord v _).trans
        (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
    have hL_top : L.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans_eq
        (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
    -- Core step at any shift `c`: either we get `False` via `polePath` + `false_of_poleC_023_residue`,
    -- or `H = C μ * L`!
    have hcore (c : K) (k : ℕ) (hk_ne : homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0)
        (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c R)) = 0) :
        False ∨ ∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L := by
      set H := homogPartBT k (shiftPolyBT U (topAt c R))
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        dsimp only [H] at hk_ne
        rw [this] at hk_ne
        have htop0 : eval U (topAt c R) = 0 := by simp [topAt, hB0, hA0]
        exact hk_ne (homogPart_zero_shift_eq_zero _ U htop0)
      have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
      have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
        refine (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U ?_)
        unfold topAt
        refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le (degreeOf_killVarBT_le (hMAR v)) ?_)
        exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v R).trans (hMAR v))
      have hH_top : H.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero U ?_))
        unfold topAt
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le top4V _ _).trans (max_le
          (Nat.le_of_eq (degreeOf_killVarBT_self top4V R)) ?_))
        exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)])
      -- Pairwise leading cross identity `H(τ_i) * L(τ_j) = H(τ_j) * L(τ_i)` for ALL `i, j : Fin 5`!
      have hpair_all (i j : Fin 5) (η : Vertex 5 → K) :
          eval (tauUp R b η i) H * eval (tauUp R b η j) L =
            eval (tauUp R b η j) H * eval (tauUp R b η i) L := by
        have hcr := leading_cross_of_topAt hCR b hreg U hU_eq c k a_ord hk_lt ha_lt η i j
        exact hcr
      -- Factor `G = gcd(H, L)`:
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      obtain ⟨H', L', hH_eq, hL_eq, hgcd_u⟩ := extract_gcd H L
      set G := gcd H L
      have hrel : IsRelPrime H' L' := gcd_isUnit_iff_isRelPrime.mp hgcd_u
      have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
      have hH'_ne : H' ≠ 0 := fun h0 ↦ hk_ne (by rw [hH_eq, h0, mul_zero])
      have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
      obtain ⟨dG, dH', _, hGhom, hH'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hHhom)
      obtain ⟨dG2, dL', _, hGhom2, hL'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hLhom)
      have hG_MA (v : Vertex 4) : G.degreeOf v ≤ 1 := by
        have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
      have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
        have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
      have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
        have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
      have hG_top : G.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      have hH'_top : H'.degreeOf top4V = 0 := by
        have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
      have hL'_top : L'.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      have hG_poly_ne (m' : Fin 5) (hm' : m' ∈ S1N1) : aeval (tauUpPoly R b m') G ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
        obtain ⟨η, hη⟩ := hSURJ m' hm' w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_s14] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' := funext fun v ↦ eval_tauUpPoly R b η m' v
        rw [hτ] at hev
        have hagree : eval (tauUp R b η m') G = eval w G := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hv : v = top4V
          · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hG_top ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
            rw [h0', pow_zero, pow_zero]
          · rw [hη v hv]
        rw [hagree] at hev; exact hw hev
      -- Helper closing `False` once `(H', L') = (C αH, C αL * Λ)` or `(C αH * Λ, C αL)`!
      have hclose_of_Λ {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
          (hpair_Λ : (H' = C αH ∧ L' = C αL * Λ) ∨ (H' = C αH * Λ ∧ L' = C αL)) : False := by
        have hHL : (H = G * C αH ∧ L = G * (C αL * Λ)) ∨ (H = G * (C αH * Λ) ∧ L = G * C αL) := by
          rcases hpair_Λ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [hH_eq, h1], by rw [hL_eq, h2]⟩
          · exact Or.inr ⟨by rw [hH_eq, h1], by rw [hL_eq, h2]⟩
        let P_eta : MvPolynomial (Vertex 5) K :=
          aeval (tauUpPoly R b 0) G * aeval (tauUpPoly R b 3) G * aeval (tauUpPoly R b 4) G
        have hP_eta_ne : P_eta ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hG_poly_ne 0 hS0) (hG_poly_ne 3 hS3)) (hG_poly_ne 4 hS4)
        have hG_ev (m' : Fin 5) (η : Vertex 5 → K) :
            eval η (aeval (tauUpPoly R b m') G) = eval (tauUp R b η m') G := by
          rw [eval_aeval_s14]; exact congrArg (fun f ↦ eval f G) (funext fun v ↦ eval_tauUpPoly R b η m' v)
        refine false_of_poleC_023_residue h hαx hW2Q_sum hr2 rfl hDr_ne_x hg_0 hg_1 hg_2 hg_3 hTR3 hP_eta_ne
          (fun η hη ↦ ?_) (fun η hη ↦ ?_)
        · simp only [P_eta, map_mul, hG_ev, mul_ne_zero_iff] at hη
          obtain ⟨K_c, B, hvan⟩ := polePath_partialFrac_of_P1_pair hMAR hCR.consistent hΔR hαx hAx
            h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top
            hΛ_hom hΛ_top hΛ_w3 hHL (i := 3) (j := 4)
            (fun η' ↦ by rw [hΛ_inv 3 η', hΛ_inv 4 η']) hinf_tau hη.1.2 hη.2
          refine ⟨K_c, B, fun t htB ht_good ↦ ?_⟩
          have h0 := hvan t htB ht_good
          simp only [Fin.sum_univ_four, hg_1, zero_mul, zero_div] at h0
          have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
          have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
          have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
          have hs40 : (4 : Fin 5).succAbove 0 = 0 := by decide
          have hs42 : (4 : Fin 5).succAbove 2 = 2 := by decide
          have hs43 : (4 : Fin 5).succAbove 3 = 3 := by decide
          rw [hs30, hs32, hs33, hs40, hs42, hs43] at h0
          linear_combination h0
        · simp only [P_eta, map_mul, hG_ev, mul_ne_zero_iff] at hη
          obtain ⟨K_c, B, hvan⟩ := polePath_partialFrac_of_P1_pair hMAR hCR.consistent hΔR hαx hAx
            h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top
            hΛ_hom hΛ_top hΛ_w3 hHL (i := 0) (j := 3)
            (fun η' ↦ by rw [hΛ_inv 0 η', hΛ_inv 3 η']) hinf_tau hη.1.1 hη.1.2
          refine ⟨K_c, B, fun t htB ht_good ↦ ?_⟩
          have h0 := hvan t htB ht_good
          simp only [Fin.sum_univ_four, hg_1, zero_mul, zero_div] at h0
          have hs00 : (0 : Fin 5).succAbove 0 = 1 := by decide
          have hs02 : (0 : Fin 5).succAbove 2 = 3 := by decide
          have hs03 : (0 : Fin 5).succAbove 3 = 4 := by decide
          have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
          have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
          have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
          rw [hs00, hs02, hs03, hs30, hs32, hs33] at h0
          linear_combination h0
      -- Classify `(H', L')` in BOTH subcases (`a ≠ 0` vs `a = 0`)!
      have hpair_S1N1 (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) (η : Vertex 5 → K) :
          eval (tauUp R b η i) H' * eval (tauUp R b η j) L' =
            eval (tauUp R b η j) H' * eval (tauUp R b η i) L' := by
        have hpoly0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b j) G) *
            (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b j) L' -
              aeval (tauUpPoly R b j) H' * aeval (tauUpPoly R b i) L') = 0 := by
          refine MvPolynomial.funext fun η' ↦ ?_
          simp only [map_mul, map_sub, map_zero, eval_aeval_s14]
          have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
            funext fun v ↦ eval_tauUpPoly R b η' m' v
          simp only [hτ]
          have h1 := hpair_all i j η'
          rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
          linear_combination h1
        have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero (hG_poly_ne i hi) (hG_poly_ne j hj))
        have hev := congrArg (MvPolynomial.eval η) hdiff0
        simp only [map_sub, map_mul, map_zero, eval_aeval_s14] at hev
        have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
          funext fun v ↦ eval_tauUpPoly R b η m' v
        simp only [hτ] at hev
        exact sub_eq_zero.mp hev
      have hL'_S1N1_ne (j : Fin 5) (hj : j ∈ S1N1) : aeval (tauUpPoly R b j) L' ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL'_ne
        obtain ⟨η, hη⟩ := hSURJ j hj w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_s14] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly R b j v)) = tauUp R b η j := funext fun v ↦ eval_tauUpPoly R b η j v
        rw [hτ] at hev
        have hagree : eval (tauUp R b η j) L' = eval w L' := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hv : v = top4V
          · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hL'_top ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
            rw [h0', pow_zero, pow_zero]
          · rw [hη v hv]
        rw [hagree] at hev; exact hw hev
      have htrans_S1N1 := transInv_of_hpair_asym (S_out := S1N1) (S_in := S1N1) (R := R) (b := b)
        hSURJ hH'_top hL'_top hL'_ne hrel hL'_S1N1_ne hpair_S1N1
      rw [← kerImgClosure_eq_asym] at htrans_S1N1
      by_cases ha_ne : ∃ k' : Fin 6, a k' ≠ 0
      · -- `a ≠ 0` on the special locus: `uCov15N1_codim1` pins `H', L'` to `{C α, C α * Λ}`!
        have hcodim := uCov15N1_codim1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 ha_ne
        have hpoly_Λ (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous dP)
            (hPMA : ∀ v, P.degreeOf v ≤ 1) (hPtop : P.degreeOf top4V = 0)
            (hP_tr : ∀ v ∈ kerImgClosure S1N1 R b, ∀ w, eval (w + v) P = eval w P) :
            (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * Λ) := by
          let e0 : Vertex 4 → K := Pi.single (lagW3 0) 1
          have hP_smul (t : K) (x : Vertex 4 → K) : eval (t • x) P = t ^ dP * eval x P := by
            rw [eval_eq', eval_eq', Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsd : s.sum (fun _ k ↦ k) = dP := isHomog_sum_eq_s14 hPhom (MvPolynomial.mem_support_iff.mp hs)
            have hprod : (∏ v : Vertex 4, (t * x v) ^ s v) = t ^ dP * ∏ v : Vertex 4, x v ^ s v := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              have hsum : ∑ v : Vertex 4, s v = dP := by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsd
              rw [hsum]
            simp only [Pi.smul_apply, smul_eq_mul, hprod]; ring
          have hΛ_e0 : eval e0 Λ = g 0 := by
            dsimp only [Λ]; rw [map_sum, Finset.sum_eq_single (lagW3 0)]
            · simp [e0, show lagW3 0 = w23V 6 from rfl, uCov15N1_apply_w23V, uCov10]
            · intro v _ hv; simp [e0, Pi.single_eq_of_ne hv]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have hP_eq : P = C (eval e0 P / g 0 ^ dP) * Λ ^ dP := by
            refine MvPolynomial.funext fun w ↦ ?_
            set lam : K := eval w Λ / g 0
            let u : Vertex 4 → K := update (w - lam • e0) top4V 0
            have hu_top : u top4V = 0 := update_self _ _ _
            have hu_orth : ∑ v : Vertex 4, uCov15N1 g a v * u v = 0 := by
              have hΛw : eval w Λ = ∑ v : Vertex 4, uCov15N1 g a v * w v := by
                dsimp only [Λ]; rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ by simp
              have hsum : ∑ v : Vertex 4, uCov15N1 g a v * u v =
                  (∑ v : Vertex 4, uCov15N1 g a v * w v) - lam * g 0 := by
                have hrep (v : Vertex 4) : uCov15N1 g a v * u v =
                    uCov15N1 g a v * w v - lam * (uCov15N1 g a v * e0 v) := by
                  by_cases hv : v = top4V
                  · subst hv; rw [uCov15N1_top]; ring
                  · dsimp only [u]; rw [update_of_ne hv]; simp [Pi.sub_apply, Pi.smul_apply]; ring
                simp_rw [hrep, Finset.sum_sub_distrib, ← Finset.mul_sum]
                congr 1; congr 1
                rw [Finset.sum_eq_single (lagW3 0)]
                · simp [e0, show lagW3 0 = w23V 6 from rfl, uCov15N1_apply_w23V, uCov10]
                · intro v _ hv; simp [e0, Pi.single_eq_of_ne hv]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              rw [hsum, ← hΛw]; dsimp only [lam]; rw [div_mul_cancel₀ _ hg_0, sub_self]
            have htr := hP_tr u (hcodim u hu_top hu_orth) (lam • e0)
            have hagree : eval (lam • e0 + u) P = eval w P := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
              congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hv : v = top4V
              · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hPtop ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
                rw [h0', pow_zero, pow_zero]
              · dsimp only [u]; simp [update_of_ne hv]
            rw [hagree, hP_smul lam e0] at htr
            rw [htr, map_mul, map_pow, eval_C]
            dsimp only [lam]; rw [div_pow]; ring
          have he0_ne : eval e0 P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
          have hd_le1 : dP ≤ 1 := by
            let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
              (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) P
            have hf_ev (t : K) : f.eval t = t ^ dP * eval e0 P := by
              have h1_gen (F' : MvPolynomial (Vertex 4) K) :
                  (MvPolynomial.eval₂ Polynomial.C
                    (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) F').eval t = eval (t • e0) F' := by
                induction F' using MvPolynomial.induction_on with
                | C α => simp
                | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
                | mul_X p v ih =>
                  simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
                  by_cases hv : v = lagW3 0
                  · subst hv; simp [e0]
                  · simp [hv, e0, Pi.single_eq_of_ne hv]
              rw [h1_gen P, hP_smul t e0]
            have hf_eq : f = Polynomial.C (eval e0 P) * Polynomial.X ^ dP :=
              Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
            have hf_coeff : f.coeff dP = P.coeff (Finsupp.single (lagW3 0) dP) := by
              dsimp only [f]; conv_lhs => rw [P.as_sum]
              rw [eval₂_sum, Polynomial.finsetSum_coeff]
              rw [Finset.sum_eq_single (Finsupp.single (lagW3 0) dP)]
              · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                  Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
              · intro s hs hne; rw [eval₂_monomial]
                by_cases hother : ∃ v : Vertex 4, v ≠ lagW3 0 ∧ s v ≠ 0
                · obtain ⟨v, hv0, hsv⟩ := hother
                  have hprod0 : (s.prod fun u e ↦ (if u = lagW3 0 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
                    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsv) (by dsimp only; rw [ite_eq_right hv0, zero_pow hsv])
                  rw [hprod0, mul_zero, Polynomial.coeff_zero]
                · push Not at hother
                  have hs_eq : s = Finsupp.single (lagW3 0) (s (lagW3 0)) := by
                    ext v; by_cases hv : v = lagW3 0
                    · subst hv; simp
                    · rw [Finsupp.single_eq_of_ne hv]; exact hother v hv
                  have hsd : s (lagW3 0) ≠ dP := fun heq ↦ hne (by rw [hs_eq, heq])
                  rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                    Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
              · intro hnot
                rw [MvPolynomial.notMem_support_iff.mp hnot, eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
            have hmem : Finsupp.single (lagW3 0) dP ∈ P.support :=
              MvPolynomial.mem_support_iff.mpr (by rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]; exact he0_ne)
            simpa [Finsupp.single_eq_same] using (MvPolynomial.monomial_le_degreeOf (lagW3 0) hmem).trans (hPMA _)
          rcases (show dP = 0 ∨ dP = 1 by omega) with rfl | rfl
          · exact Or.inl ⟨rfl, eval e0 P, he0_ne, by simpa using hP_eq⟩
          · exact Or.inr ⟨rfl, eval e0 P / g 0, div_ne_zero he0_ne hg_0, by simpa using hP_eq⟩
        rcases hpoly_Λ H' dH' hH'_ne hH'hom hH'_MA hH'_top (fun v hv w ↦ (htrans_S1N1 v hv w).1) with
            ⟨_, αH, hαH, hH'C⟩ | ⟨_, αH, hαH, hH'Λ⟩ <;>
        rcases hpoly_Λ L' dL' hL'_ne hL'hom hL'_MA hL'_top (fun v hv w ↦ (htrans_S1N1 v hv w).2) with
            ⟨_, αL, hαL, hL'C⟩ | ⟨_, αL, hαL, hL'Λ⟩
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          rw [hH_eq, hL_eq, hH'C, hL'C, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inl ⟨hH'C, hL'Λ⟩))
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inr ⟨hH'Λ, hL'C⟩))
        · exfalso
          have hu : IsUnit Λ := hrel ⟨C αH, by rw [hH'Λ, mul_comm]⟩ ⟨C αL, by rw [hL'Λ, mul_comm]⟩
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hw
          simp [Λ] at hev
      · -- `a = 0`: `bot4V` and `singV 0..3` are killed by `kerImgClosure S1N1 R b`, reducing to `Fin 10`!
        push Not at ha_ne
        have hW23_0 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
            tauUp R b η i (lagW3 q) =
              ∑ r' : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r')) +
              ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
          intro η i q; rw [hW23 η i q]; simp_rw [ha_ne]
        have hbot_ker : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b :=
          bot4V_mem_kerImgClosure_n1 R b (fun _ ↦ 0) g hW23_0
        have hsing_ker (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b := by
          have hsp0 : ∀ u₅ i' j', vw2Vec g (fun _ : Fin 6 ↦ (0 : K)) u₅ j' i' = 0 := by
            have hw0 (u₅ : Vertex 5) (m' : Fin 5) : w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ m' = 0 := by
              funext k'; fin_cases k' <;> simp [w3Spill, w3SpillQ]
            have hA0 (m' : Fin 5) : A10Mat g m' 0 = 0 := by
              funext k'; fin_cases m' <;> fin_cases k' <;> simp [A10Mat]
            have hAi0 (m' : Fin 5) : A10MatInv g m' 0 = 0 := by
              funext k'; fin_cases m' <;> fin_cases k' <;> simp [A10MatInv]
            intro u₅ i' j'; unfold vw2Vec T10; rw [hw0, hw0, hAi0, hA0, sub_self]
          fin_cases p
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![true, false, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![true, false, false, false, true] = singV 0 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, true, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] = singV 1 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, false, true, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![false, false, true, false, true] = singV 2 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS3 hS0 (u₅ := ![false, false, false, true, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (3 : Fin 5) ![false, false, false, true, true] = singV 3 by decide] at h1
        have hdeg0_ker (v : Vertex 4) (hv : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          have hkill (P : MvPolynomial (Vertex 4) K) (hPMA : P.degreeOf v ≤ 1)
              (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
              P.degreeOf v = 0 := by
            have heq : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
              rw [eval_killVarBT]
              have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
                funext u; by_cases hu : u = v
                · subst hu; simp [update_self]
                · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
              rw [← hupd]; exact hPtr w
            rw [← heq]; exact degreeOf_killVarBT_self v P
          exact ⟨hkill H' (hH'_MA v) fun w ↦ (htrans_S1N1 _ (Submodule.smul_mem _ (-w v) hv) w).1,
                 hkill L' (hL'_MA v) fun w ↦ (htrans_S1N1 _ (Submodule.smul_mem _ (-w v) hv) w).2⟩
        obtain ⟨hH'_bot, hL'_bot⟩ := hdeg0_ker bot4V hbot_ker
        have hH'_w1 (p : Fin 4) : H'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).1
        have hL'_w1 (p : Fin 4) : L'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).2
        set P_H := restrictW23 H'
        set P_L := restrictW23 L'
        have hH'_ren : rename w23V P_H = H' := rename_w23V_restrictW23 hH'_bot hH'_top hH'_w1
        have hL'_ren : rename w23V P_L = L' := rename_w23V_restrictW23 hL'_bot hL'_top hL'_w1
        have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_ren, h0, map_zero])
        have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_ren, h0, map_zero])
        have hPH_hom : P_H.IsHomogeneous dH' := isHomogeneous_of_rename_w23V (by rw [hH'_ren]; exact hH'hom)
        have hPL_hom : P_L.IsHomogeneous dL' := isHomogeneous_of_rename_w23V (by rw [hL'_ren]; exact hL'hom)
        have hPH_MA (k' : Fin 10) : P_H.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hH'_ren]; exact hH'_MA (w23V k')
        have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hL'_ren]; exact hL'_MA (w23V k')
        have hrel10 : IsRelPrime P_H P_L := by
          intro D hDH hDL
          have hD_H' : rename w23V D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hH'_ren]⟩
          have hD_L' : rename w23V D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hL'_ren]⟩
          obtain ⟨W, hW⟩ := (hrel hD_H' hD_L').exists_right_inv
          refine isUnit_iff_exists_inv.mpr ⟨restrictW23 W, ?_⟩
          have h1 := congrArg restrictW23 hW
          unfold restrictW23 at h1 ⊢
          rw [map_mul, map_one] at h1
          exact (restrictW23_rename_w23V D ▸ h1)
        have hP1_eq_Λ : rename w23V (P1Poly g) = Λ := by
          refine MvPolynomial.funext fun w ↦ ?_
          rw [eval_rename]; dsimp only [Λ]; rw [map_sum]
          have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
          have hset : (Finset.univ : Finset (Vertex 4)) =
              ({top4V, bot4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
          have hd1 : Disjoint ({top4V, bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
              (Finset.univ.image w23V) := by decide
          have hd2 : Disjoint ({top4V, bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
          rw [hset, Finset.sum_union hd1, Finset.sum_union hd2]
          have h0_tb : ∑ v ∈ ({top4V, bot4V} : Finset (Vertex 4)), MvPolynomial.eval w (C (uCov15N1 g a v) * X v) = 0 := by
            rw [Finset.sum_pair (by decide : top4V ≠ bot4V)]
            simp [uCov15N1_top, uCov15N1_bot]
          have h0_s : ∑ v ∈ Finset.univ.image singV, MvPolynomial.eval w (C (uCov15N1 g a v) * X v) = 0 := by
            have ha_fun : a = fun _ ↦ 0 := funext ha_ne
            have hsp0 : ∀ u₅ i, w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ i = 0 := fun u₅ i ↦ by
              ext k; fin_cases k <;> simp [w3Spill, w3SpillQ]
            have hvw0 : ∀ u₅ j i k, vw2Vec g (fun _ : Fin 6 ↦ (0 : K)) u₅ j i k = 0 := fun u₅ j i k ↦ by
              have hinv0 : A10MatInv g j 0 = 0 := by
                ext r; fin_cases j <;> fin_cases r <;> simp [A10MatInv]
              have hmat0 : A10Mat g i 0 = 0 := by
                ext r; fin_cases i <;> fin_cases r <;> simp [A10Mat]
              simp [vw2Vec, hsp0, T10, hinv0, hmat0]
            rw [Finset.sum_image (fun x' _ y' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) x' y' h'), ha_fun]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            fin_cases p <;> simp [uCov15N1, hvw0]
          rw [h0_tb, h0_s, zero_add, zero_add, Finset.sum_image (fun x' _ y' _ h' ↦ w23V_injective h')]
          unfold P1Poly; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_mul, eval_C, eval_X, Function.comp_apply, uCov15N1_apply_w23V]
        -- Factor `aeval (A10Poly g i) P_H` / `P_L` whenever `aeval (tauUpPoly R b i) G ≠ 0`!
        have hA_ev (m' : Fin 5) (P : MvPolynomial (Fin 10) K) (z : Fin 10 → K) :
            eval (tauUp R b (embedEdge z) m') (rename w23V P) = eval z (aeval (A10Poly g m') P) := by
          rw [eval_rename, eval_aeval_A10Poly]
          exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun k' ↦ by
            have hτ := tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23_0 z m'
            have hk := congrFun hτ (w23V k')
            exact hk.trans (embed10_apply_w23V _ k'))
        have hfac_of_G (i : Fin 5) (hGi : aeval (tauUpPoly R b i) G ≠ 0) :
            ∃ ci : K, aeval (A10Poly g i) P_H = C ci * aeval (A10Poly g 0) P_H ∧
                      aeval (A10Poly g i) P_L = C ci * aeval (A10Poly g 0) P_L := by
          have hcr : aeval (A10Poly g i) P_H * aeval (A10Poly g 0) P_L =
              aeval (A10Poly g 0) P_H * aeval (A10Poly g i) P_L := by
            have hpoly0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 0) G) *
                (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' -
                  aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L') = 0 := by
              refine MvPolynomial.funext fun η' ↦ ?_
              simp only [map_mul, map_sub, map_zero, eval_aeval_s14]
              have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
                funext fun v ↦ eval_tauUpPoly R b η' m' v
              simp only [hτ]
              have h1 := hpair_all i 0 η'
              rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
              linear_combination h1
            have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero hGi (hG_poly_ne 0 hS0))
            refine MvPolynomial.funext fun z ↦ ?_
            have hev := congrArg (MvPolynomial.eval (embedEdge z)) hdiff0
            simp only [map_sub, map_mul, map_zero, eval_aeval_s14] at hev
            have hτ (m' : Fin 5) : (fun v ↦ eval (embedEdge z) (tauUpPoly R b m' v)) = tauUp R b (embedEdge z) m' :=
              funext fun v ↦ eval_tauUpPoly R b (embedEdge z) m' v
            simp only [hτ, ← hH'_ren, ← hL'_ren, hA_ev] at hev
            simp only [map_mul]; exact sub_eq_zero.mp hev
          -- `aeval (A10Poly g 0) P_H` and `aeval (A10Poly g 0) P_L` are coprime (invertible `A10Mat g 0`)!
          have hrel0 : IsRelPrime (aeval (A10Poly g 0) P_H) (aeval (A10Poly g 0) P_L) := by
            intro D hDH hDL
            have hinv0 (P : MvPolynomial (Fin 10) K) : aeval (A10InvPoly g 0) (aeval (A10Poly g 0) P) = P :=
              aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hS0 P
            have hD1 : aeval (A10InvPoly g 0) D ∣ P_H := by
              obtain ⟨M, hM⟩ := hDH; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hinv0]⟩
            have hD2 : aeval (A10InvPoly g 0) D ∣ P_L := by
              obtain ⟨M, hM⟩ := hDL; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hinv0]⟩
            obtain ⟨W, hW⟩ := (hrel10 hD1 hD2).exists_right_inv
            refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g 0) W, ?_⟩
            have h1 := congrArg (aeval (A10Poly g 0)) hW
            rw [map_mul, map_one, aeval_A10Poly_A10InvPoly_s14 hg_1 hg_0 hg_2 hg_3 hS0 D] at h1
            exact h1
          have hA0L_ne : aeval (A10Poly g 0) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
            rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hS0 P_L, h0, map_zero])
          have hdvd : aeval (A10Poly g 0) P_L ∣ aeval (A10Poly g i) P_L :=
            hrel0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) P_H, by rw [← hcr, mul_comm]⟩
          obtain ⟨M, hM⟩ := hdvd
          have hM_hom : M.IsHomogeneous 0 := by
            by_cases hM0 : M = 0
            · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
            · obtain ⟨d1, d2, hsum, h1, h2⟩ := isHomogeneous_of_mul_isHomogeneous hA0L_ne hM0
                (by rw [← hM]; exact aeval_linPoly10_isHomogeneous_s14 (A10Mat g i) hPL_hom)
              obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0L_ne
              have hd1a := isHomog_sum_eq_s14 h1 (MvPolynomial.mem_support_iff.mp hs)
              have hd1b := isHomog_sum_eq_s14 (aeval_linPoly10_isHomogeneous_s14 (A10Mat g 0) hPL_hom) (MvPolynomial.mem_support_iff.mp hs)
              have hd20 : d2 = 0 := by omega
              rwa [hd20] at h2
          set m₀ : K := M.coeff 0
          have hM_C : M = C m₀ := by
            ext s; rw [coeff_C]
            by_cases hs : s = 0
            · subst hs; simp [m₀]
            · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
              have hsd := isHomog_sum_eq_s14 hM_hom hne
              obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
              have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
              have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
              omega
          refine ⟨m₀, ?_, by rw [hM, hM_C, mul_comm]⟩
          rw [hM, hM_C] at hcr
          exact mul_right_cancel₀ hA0L_ne (by linear_combination hcr)
        have hclass_both :
            ((dH' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α) ∨ (dH' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α * P1Poly g)) ∧
            ((dL' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α) ∨ (dL' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α * P1Poly g)) := by
          by_cases hG12 : aeval (tauUpPoly R b 1) G ≠ 0 ∧ aeval (tauUpPoly R b 2) G ≠ 0
          · have hG_all (i : Fin 5) : aeval (tauUpPoly R b i) G ≠ 0 := by
              fin_cases i
              · exact hG_poly_ne 0 hS0
              · exact hG12.1
              · exact hG12.2
              · exact hG_poly_ne 3 hS3
              · exact hG_poly_ne 4 hS4
            choose c_fac hcH hcL using fun i : Fin 5 ↦ hfac_of_G i (hG_all i)
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [hcL i, h0', map_zero, zero_mul]
              rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hi P_L, h0L, map_zero])
            exact ⟨multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
                (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcH,
              multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
                (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcL⟩
          · -- `G(τ_1) = 0 ∨ G(τ_2) = 0` → `G` depends on some `w23V k₀`, so `pderiv k₀ P_H = 0, pderiv k₀ P_L = 0`!
            have hG_dep : ∃ k₀ : Fin 10, 1 ≤ G.degreeOf (w23V k₀) := by
              by_contra hall0; push Not at hall0
              obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, aeval (tauUpPoly R b i₀) G = 0 := by
                by_cases h1 : aeval (tauUpPoly R b 1) G = 0
                · exact ⟨1, h1⟩
                · exact ⟨2, by by_contra h2; exact hG12 ⟨h1, h2⟩⟩
              obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
              let η : Vertex 5 → K := fun u₅ ↦ if u₅ i₀ = true then w (Fin.removeNth i₀ u₅) else 0
              have hagree (v : Vertex 4) (hv : Cube.weight v ≤ 1) : tauUp R b η i₀ v = w v := by
                have hlt4 : Cube.weight (Fin.insertNth i₀ true v : Vertex 5) < 4 :=
                  (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight v' ≤ 1 →
                    Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i₀ v hv
                unfold tauUp; rw [ite_eq_left hlt4]
                dsimp only [η]; rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i₀ true v),
                  Fin.removeNth_insertNth]
              have hev := congrArg (MvPolynomial.eval η) hi₀
              rw [map_zero, eval_aeval_s14] at hev
              have hτ : (fun v ↦ eval η (tauUpPoly R b i₀ v)) = tauUp R b η i₀ :=
                funext fun v ↦ eval_tauUpPoly R b η i₀ v
              rw [hτ] at hev
              have hG_eq : eval (tauUp R b η i₀) G = eval w G := by
                rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
                congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
                by_cases hv : Cube.weight v ≤ 1
                · rw [hagree v hv]
                · have hdeg0 : G.degreeOf v = 0 := by
                    by_cases hvt : v = top4V
                    · exact hvt ▸ hG_top
                    · obtain ⟨k', rfl⟩ : ∃ k' : Fin 10, w23V k' = v := by
                        have hmem : v ∈ Finset.univ.image w23V := by
                          have hall := (by decide : ∀ u : Vertex 4, ¬ Cube.weight u ≤ 1 → u ≠ top4V →
                            u ∈ Finset.univ.image w23V) v hv hvt
                          exact hall
                        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
                        exact ⟨k', hk'⟩
                      have := hall0 k'; omega
                  have h0' : s v = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ MvPolynomial.monomial_le_degreeOf v hs)
                  rw [h0', pow_zero, pow_zero]
              rw [hG_eq] at hev; exact hw hev
            obtain ⟨k₀, hk₀⟩ := hG_dep
            have hpH0 : pderiv k₀ P_H = 0 := by
              have h1 := hH_MA (w23V k₀); rw [hH_eq, degreeOf_mul_eq_aw3 _ hG_ne hH'_ne] at h1
              have h0' : P_H.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hH'_ren]; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero h0'
            have hpL0 : pderiv k₀ P_L = 0 := by
              have h1 := hL_MA (w23V k₀); rw [hL_eq, degreeOf_mul_eq_aw3 _ hG_ne hL'_ne] at h1
              have h0' : P_L.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hL'_ren]; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero h0'
            let c_fac : Fin 5 → K := fun i ↦
              if hi : i ∈ S1N1 then Classical.choose (hfac_of_G i (hG_poly_ne i hi)) else 0
            have hcS (i : Fin 5) (hi : i ∈ S1N1) :
                aeval (A10Poly g i) P_H = C (c_fac i) * aeval (A10Poly g 0) P_H ∧
                aeval (A10Poly g i) P_L = C (c_fac i) * aeval (A10Poly g 0) P_L := by
              dsimp only [c_fac]; rw [dite_eq_left hi]; exact Classical.choose_spec (hfac_of_G i (hG_poly_ne i hi))
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [(hcS i hi).2, h0', map_zero, zero_mul]
              rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hi P_L, h0L, map_zero])
            have hTsemi_of (P : MvPolynomial (Fin 10) K)
                (hA : ∀ i ∈ S1N1, aeval (A10Poly g i) P = C (c_fac i) * aeval (A10Poly g 0) P)
                (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) :
                aeval (T10Poly g i j) P = C (c_fac i / c_fac j) * P := by
              refine MvPolynomial.funext fun w ↦ ?_
              have h1 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA i hi)
              have h2 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA j hj)
              rw [eval_aeval_A10Poly, map_mul, eval_C, eval_aeval_A10Poly] at h1 h2
              rw [A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hj] at h2
              have hevT : eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P :=
                eval_aeval_T10Poly g i j P w
              rw [hevT, map_mul, eval_C]; unfold T10; rw [h1]
              have hcj := hc_ne j hj
              field_simp [hcj]; linear_combination -c_fac i * h2
            exact ⟨multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 hg_1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
                (hTsemi_of P_H fun i hi ↦ (hcS i hi).1) k₀ hpH0,
              multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 hg_1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
                (hTsemi_of P_L fun i hi ↦ (hcS i hi).2) k₀ hpL0⟩
        rcases hclass_both with ⟨⟨_, αH, hαH, hPH_eq⟩ | ⟨_, αH, hαH, hPH_eq⟩,
            ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩⟩
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          have hH'C : H' = C αH := by rw [← hH'_ren, hPH_eq, rename_C]
          have hL'C : L' = C αL := by rw [← hL'_ren, hPL_eq, rename_C]
          rw [hH_eq, hL_eq, hH'C, hL'C, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inl ⟨by rw [← hH'_ren, hPH_eq, rename_C],
            by rw [← hL'_ren, hPL_eq, map_mul, rename_C, hP1_eq_Λ]⟩))
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inr ⟨by rw [← hH'_ren, hPH_eq, map_mul, rename_C, hP1_eq_Λ],
            by rw [← hL'_ren, hPL_eq, rename_C]⟩))
        · exfalso
          have hu : IsUnit (P1Poly g) := hrel10 ⟨C αH, by rw [hPH_eq, mul_comm]⟩ ⟨C αL, by rw [hPL_eq, mul_comm]⟩
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hw
          simp [P1Poly] at hev
    -- Run `hcore` at `c = 0`; if proportional (`H = C μ * L`), shift to `c = -μ` (`k₁ > a_ord`)!
    have hex_k0 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt 0 R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR 0 h0))
    set k₀ : ℕ := Nat.find hex_k0
    have hk0_ne : homogPartBT k₀ (shiftPolyBT U (topAt 0 R)) ≠ 0 := Nat.find_spec hex_k0
    have hk0_lt : ∀ n < k₀, homogPartBT n (shiftPolyBT U (topAt 0 R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hex_k0 hn hne
    rcases hcore 0 k₀ hk0_ne hk0_lt with hF | ⟨μ, hμ_ne, hprop⟩
    · exact hF
    · have hsh_eq : shiftPolyBT U (topAt (-μ) R) =
          shiftPolyBT U (topAt 0 R) - C μ * shiftPolyBT U (pderiv top4V R) := by
        have htop_eq : topAt (-μ) R = topAt 0 R - C μ * pderiv top4V R := by
          unfold topAt; simp [map_neg]; ring
        rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
      have hex_k1 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt (-μ) R)) ≠ 0 :=
        exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR (-μ) h0))
      set k₁ : ℕ := Nat.find hex_k1
      have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := Nat.find_spec hex_k1
      have hk1_lt : ∀ n < k₁, homogPartBT n (shiftPolyBT U (topAt (-μ) R)) = 0 := fun n hn ↦ by
        by_contra hne; exact Nat.find_min hex_k1 hn hne
      have hk0_eq_a : k₀ = a_ord := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk0_ne
        have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₀ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_s14 (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
      have hk1_gt : a_ord < k₁ := by
        by_contra hle; push Not at hle
        have hhom_sub (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) R)) =
            homogPartBT n (shiftPolyBT U (topAt 0 R)) - C μ * homogPartBT n (shiftPolyBT U (pderiv top4V R)) := by
          rw [hsh_eq]; ext s
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
            coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
            MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
          split_ifs <;> ring
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hk1_ne (by rw [hhom_sub, hk0_lt k₁ (by omega), ha_lt k₁ hlt, mul_zero, sub_self])
        · rw [heq, hhom_sub] at hk1_ne
          have hL' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = L := rfl
          rw [hL', ← hk0_eq_a, hprop, sub_self] at hk1_ne; exact hk1_ne rfl
      rcases hcore (-μ) k₁ hk1_ne hk1_lt with hF | ⟨μ', _, hprop'⟩
      · exact hF
      · obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk1_ne
        have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₁ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ' * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ').mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_s14 (hprop' ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
  · exact false_of_n1_off_special_locus hCR b hreg U hU_eq hA0 hB0 a g
      hg_1 hg_0 hg_2 hg_3 hW23 hsp


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
