/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingMasterM

/-!
# The derivative-free core of Master M

The collapse and three-slot peeling arguments use only the five core hypotheses.
This module ports those arguments into a separate namespace without changing the original
Master M module or assuming a vanishing weight-two derivative.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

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

variable {K : Type*} [Field K]

/-- Lift a univariate polynomial `f : Polynomial K` into `MvPolynomial σ K` at variable `v : σ`. -/
def liftVar {σ : Type*} (v : σ) (f : Polynomial K) : MvPolynomial σ K :=
  Polynomial.aeval (X v : MvPolynomial σ K) f

private theorem eval_liftVar {σ : Type*} (v : σ) (f : Polynomial K) (g : σ → K) :
    eval g (liftVar v f) = f.eval (g v) := by
  unfold liftVar
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem rename_liftVar {σ τ : Type*} (e : σ → τ) (v : σ) (f : Polynomial K) :
    rename e (liftVar v f) = liftVar (e v) f := by
  unfold liftVar
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private theorem liftVar_ne_zero [Infinite K] {σ : Type*} [DecidableEq σ] (v : σ)
    {f : Polynomial K} (hf : f ≠ 0) : liftVar v f ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ : ∃ t : K, f.eval t ≠ 0 := by
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    exact ⟨t, fun h ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr h))⟩
  have he := congrArg (MvPolynomial.eval (fun _ : σ ↦ t)) h0
  rw [eval_liftVar, map_zero] at he
  exact ht he

private theorem vars_liftVar_subset {σ : Type*} [DecidableEq σ] (v : σ) (f : Polynomial K) :
    (liftVar v f).vars ⊆ {v} := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    intro u hu
    rw [liftVar, map_add] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
    · exact hp h1
    · exact hq h2
  | monomial n a =>
    intro u hu
    rw [liftVar, Polynomial.aeval_monomial] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h1 | h2
    · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at h1
      exact False.elim (Finset.notMem_empty u h1)
    · have h3 := MvPolynomial.vars_pow (X v : MvPolynomial σ K) n h2
      rwa [MvPolynomial.vars_X] at h3

private theorem eval_aeval_eq_M {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K)
    (P : MvPolynomial σ K) :
    eval g (MvPolynomial.aeval f P) = eval (fun w ↦ eval g (f w)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp => simp only [map_mul, MvPolynomial.aeval_X, eval_X, hp]

private theorem notMem_vars_liftVar_of_ne {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v)
    (f : Polynomial K) : u ∉ (liftVar v f).vars := fun hm ↦
  huv (Finset.mem_singleton.mp (vars_liftVar_subset v f hm))

/-- The five hypotheses used by the collapse and peeling arguments. -/
structure MasterMCore (Q : MvPolynomial (Vertex 4) K) (p q : Polynomial K) : Prop where
  cand : AllDegCandidate Q
  hq_ne : q ≠ 0
  hcop_pq : ∀ r : Polynomial K, r ∣ p → r ∣ q → IsUnit r
  wLowA_ne : rename wLowCollapse (topASub Q) ≠ 0
  topB_phi_zero : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
    q.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
      p.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0

theorem MasterMCore.s1A_ne {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMCore Q p q) : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ h.wLowA_ne <| by
  have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
    funext fun v ↦ (wLowCollapse_comp_s1Collapse4 v).symm
  rw [hc, ← rename_rename, h0, map_zero]

theorem MasterMCore.wLow_phi_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMCore Q p q) :
    liftVar (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
      liftVar (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, hx,
    eval_rename_wLowCollapse, eval_rename_wLowCollapse,
    eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv]
  have hprof : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 =
      topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
    funext v; unfold extTop4 wLowNonTop wLowCollapse topProfile
    fin_cases v <;> rfl
  rw [hprof]
  exact h.topB_phi_zero (x 0) (x 1) (x 2) (fun _ ↦ x 3)

theorem MasterMCore.topProf_phi_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMCore Q p q) :
    liftVar (w2Sub 0 1 (by decide)) q * rename topProfCollapse (topBSub Q) +
      liftVar (w2Sub 0 1 (by decide)) p * rename topProfCollapse (topASub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, eval_rename, eval_rename,
    eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv]
  have hprof : extTop4 (g ∘ topProfCollapse) 0 =
      topProfile (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] 0 := by
    funext v; unfold extTop4 topProfCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv, Function.comp_apply]
      have hcases : ∀ u : NonTop4,
          (if Cube.weight u.1 = 1 then w1Sub 0 else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide) else u) =
          (if Cube.weight u.1 = 0 then bSub else if Cube.weight u.1 = 1 then w1Sub 0
           else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
           else ![w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3] (GlobalO1LevelIdeal.lagW3Idx u.1)) := by decide
      have hu := hcases ⟨v, hv⟩
      dsimp only at hu; rw [hu]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      by_cases h0 : Cube.weight v = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v = 1
        · simp [h1]
        · by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · have h3 : Cube.weight v = 3 := by omega
            simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
            generalize GlobalO1LevelIdeal.lagW3Idx v = idx; fin_cases idx <;> rfl
  rw [hprof]
  exact h.topB_phi_zero _ _ _ _

private theorem bL0_lower0_eq_M : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) = lowerInitSub 0 (topProfCollapse u) := by decide

private theorem bL0_lower_succ_fac_M : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub k u) =
      collEmb bL0Collapse s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_bL0_injective_M : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb bL0Collapse s1Collapse4 k) := by decide

private theorem bL0_upper0_fixed_M : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth 0 true u.1, hw⟩ = ⟨Fin.insertNth 0 true u.1, hw⟩ := by decide

private theorem bL0_edgeY5_0_fixed_M : ∀ k : Fin 5, (hk : k ≠ 0) →
    bL0Collapse (edgeY5 0 k hk.symm) = edgeY5 0 k hk.symm := by decide

private theorem bL0_edgeY5_0_not_in_other_M : ∀ k m : Fin 5, (hk : k ≠ 0) →
    m ≠ 0 → m ≠ k → ∀ u : NonTop4, bL0Collapse (lowerInitSub m u) ≠ edgeY5 0 k hk.symm := by decide

private theorem bL0_edgeY5_0_not_in_up_M : ∀ k r : Fin 5, (hk : k ≠ 0) →
    (r = 0 ∨ r = k) → ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth r true u.1, hw⟩ ≠ edgeY5 0 k hk.symm := by decide

private theorem bL0_lower0_A_ne_zero_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q) :
    rename bL0Collapse (lowerA4 (polyFn Q) 0) ≠ 0 := by
  rw [rename_lowerA4_eq h.cand.multiAffine]
  refine lower_rename_ne_zero_of_fac bL0_lower0_eq_M (lowerInitSub_injective 0) ?_
  intro h0; apply h.wLowA_ne
  have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse :=
    funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
  rw [hc, ← rename_rename, h0, map_zero]

private theorem bL0_lower0_phi_zero_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q) :
    liftVar (w2Init 1 2 (by decide)) q * rename bL0Collapse (lowerB4 (polyFn Q) 0) +
      liftVar (w2Init 1 2 (by decide)) p * rename bL0Collapse (lowerA4 (polyFn Q) 0) = 0 := by
  rw [lowerB4_eq_rename_topBSub h.cand.multiAffine, rename_lowerA4_eq h.cand.multiAffine, rename_rename]
  have hcomp : bL0Collapse ∘ lowerInitSub 0 = lowerInitSub 0 ∘ topProfCollapse :=
    funext bL0_lower0_eq_M
  rw [hcomp, ← rename_rename, ← rename_rename]
  have hL0 : lowerInitSub 0 (w2Sub 0 1 (by decide)) = w2Init 1 2 (by decide) := by decide
  rw [← hL0, ← rename_liftVar (lowerInitSub 0), ← rename_liftVar (lowerInitSub 0),
    ← map_mul, ← map_mul, ← map_add, h.topProf_phi_zero, map_zero]

private theorem phi_lowerZ0_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    {φ : InitialVertex 4 → InitialVertex 4} (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
    (hφ_x2 : φ (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide))
    (a : InitialData 4 K)
    (hA0 : eval (a ∘ φ) (lowerA4 (polyFn Q) 0) ≠ 0)
    (hqx2 : q.eval (a (w2Init 1 2 (by decide))) ≠ 0) :
    lowerZ Q id (a ∘ φ) 0 = p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))) := by
  have hrel : liftVar (w2Init 1 2 (by decide)) q * rename φ (lowerB4 (polyFn Q) 0) +
      liftVar (w2Init 1 2 (by decide)) p * rename φ (lowerA4 (polyFn Q) 0) = 0 := by
    have h1 := congrArg (rename φ) (bL0_lower0_phi_zero_M h)
    rw [map_zero, map_add, map_mul, map_mul, rename_liftVar, rename_liftVar, hφ_x2,
      rename_rename, rename_rename] at h1
    have hc : φ ∘ bL0Collapse = φ := funext fun w ↦ (hφ_comp w).symm
    rwa [hc] at h1
  have hev := congrArg (MvPolynomial.eval a) hrel
  rw [map_zero, map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, eval_rename, eval_rename] at hev
  unfold lowerZ; simp only [Function.comp_id]
  rw [div_eq_div_iff hA0 hqx2]
  linear_combination -hev

/-! ## Section 2. Step 1 — Unconditional Proof of `W_{y₀}|_{S₁^{(0)}} = 0` under `MasterMCore` -/

set_option maxHeartbeats 800000 in
/-- **Step 1.1 (Rational-`φ`):** If `W_{y₀}|_{S₁^{(0)}} ≠ 0`, then on `bL0Collapse` both
`A(U_k')` and `B(U_k')` vanish identically for every `k ∈ {1, 2, 3, 4}`. -/
theorem collapse_bL0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename bL0Collapse (clearedUpperEval Q k (topASub Q)) = 0 ∧
      rename bL0Collapse (clearedUpperEval Q k (topBSub Q)) = 0 := by
  have hMA := h.cand.multiAffine
  have hA_ne (m : Fin 5) : rename bL0Collapse (lowerA4 (polyFn Q) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; exact bL0_lower0_A_ne_zero_M h
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_M m hm) (collEmb_bL0_injective_M m hm) h.s1A_ne
  have hW_ne (m : Fin 5) (hm : m ≠ 0) :
      rename (bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (bL0_lower_succ_fac_M m hm) (collEmb_bL0_injective_M m hm) hWy0
  have huniq_bL0 : ∀ (m : Fin 5) (hm : m ≠ 0) (u : NonTop4),
      bL0Collapse (lowerInitSub m u) = edgeY5 0 m hm.symm ↔ u = w3Sub 0 := by decide
  have hqx2_ne : liftVar (w2Init 1 2 (by decide)) q ≠ 0 := liftVar_ne_zero _ h.hq_ne
  have hkill (R : MvPolynomial NonTop4 K) (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_eq : R = topASub Q ∨ R = topBSub Q) :
      rename bL0Collapse (clearedUpperEval Q k R) = 0 := by
    by_contra hR_ne
    let H : MvPolynomial (InitialVertex 4) K :=
      rename bL0Collapse (clearedUpperEval Q k R) *
        liftVar (w2Init 1 2 (by decide)) q *
        (∏ m : Fin 5, rename bL0Collapse (lowerA4 (polyFn Q) m)) *
        (∏ m ∈ Finset.univ.erase 0, rename (bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)))
    have hH_ne : H ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hR_ne hqx2_ne)
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hW_ne m (Finset.mem_erase.mp hm).1)
    have hWup0 : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q (upSlot 0 k)) = 0 := by
      intro a ha
      dsimp only [H] at ha
      rw [map_mul, map_mul, map_mul, map_prod, map_prod, eval_liftVar] at ha
      have haW : ∀ m : Fin 5, m ≠ 0 →
          eval (a ∘ bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)) ≠ 0 := fun m hm ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
        rwa [eval_rename] at h1
      have h3 := left_ne_zero_of_mul ha
      have haA : ∀ m : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h3)) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have h2 := left_ne_zero_of_mul h3
      have hqx2 : q.eval (a (w2Init 1 2 (by decide))) ≠ 0 := right_ne_zero_of_mul h2
      have haR : eval a (rename bL0Collapse (clearedUpperEval Q k R)) ≠ 0 := left_ne_zero_of_mul h2
      have hRUk_ne : eval (upperProf Q (a ∘ bL0Collapse) k) R ≠ 0 := by
        rw [eval_rename, eval_clearedUpperEval k hR_deg (a ∘ bL0Collapse) (fun m _ ↦ haA m)] at haR
        exact right_ne_zero_of_mul haR
      let e := edgeY5 0 k hk.symm
      have he_ne_x2 : e ≠ w2Init 1 2 (by decide) :=
        (show ∀ (j : Fin 5) (hj : j ≠ 0), edgeY5 0 j hj.symm ≠ w2Init 1 2 (by decide) by decide) k hk
      let g := a ∘ bL0Collapse ∘ lowerInitSub k
      have hdet : (-eval g (pderiv (w3Sub 0) (topBSub Q))) * eval g (evalZeroVar (w3Sub 0) (topASub Q)) -
          (-eval g (evalZeroVar (w3Sub 0) (topBSub Q))) * eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0 := by
        rw [mobius_det_eq_wronskianSub hMA]; exact haW k hk
      let q0 : Polynomial K := polyInVar e a (rename bL0Collapse (lowerA4 (polyFn Q) 0))
      have hq0_ne : q0 ≠ 0 := fun h0 ↦ haA 0 (by
        have he := congrArg (fun r : Polynomial K ↦ r.eval (a e)) h0
        rw [Polynomial.eval_zero, eval_polyInVar, update_eq_self, eval_rename] at he
        exact he)
      obtain ⟨t₁, t₂, hd1, hq1, hd2, hq2, hzne⟩ := mobius_two_points
        (-eval g (evalZeroVar (w3Sub 0) (topBSub Q))) (-eval g (pderiv (w3Sub 0) (topBSub Q)))
        (eval g (evalZeroVar (w3Sub 0) (topASub Q))) (eval g (pderiv (w3Sub 0) (topASub Q)))
        hdet q0 hq0_ne
      have hprof_t (t : K) (hdt : eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
            t * eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0)
          (hqt : q0.eval t ≠ 0) :
          (∀ m : Fin 5, eval (update a e t ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0) ∧
          upperProf Q (update a e t ∘ bL0Collapse) k = upperProf Q (a ∘ bL0Collapse) k ∧
          upperProf Q (update a e t ∘ bL0Collapse) 0 =
            update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k)
              ((-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
                (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t) /
                (eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
                  eval g (pderiv (w3Sub 0) (topASub Q)) * t)) := by
        have hLm_eq (m : Fin 5) (hm0 : m ≠ 0) (hmk : m ≠ k) :
            update a e t ∘ bL0Collapse ∘ lowerInitSub m = a ∘ bL0Collapse ∘ lowerInitSub m := by
          funext u; dsimp only [Function.comp_apply]
          exact update_of_ne (bL0_edgeY5_0_not_in_other_M k m hk hm0 hmk u) t a
        have hAm : ∀ m : Fin 5, eval (update a e t ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := by
          intro m
          by_cases hm0 : m = 0
          · subst hm0; dsimp only [q0] at hqt; rwa [eval_polyInVar, eval_rename] at hqt
          · by_cases hmk : m = k
            · subst hmk
              rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              have hmob := (lowerZ_update_mobius hMA (huniq_bL0 m hk) a t).1
              change eval (update a e t ∘ bL0Collapse ∘ lowerInitSub m) (topASub Q) ≠ 0
              rw [hmob]; exact hdt
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              change eval (update a e t ∘ bL0Collapse ∘ lowerInitSub m) (topASub Q) ≠ 0
              rw [hLm_eq m hm0 hmk]
              have := haA m; rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
        have hUk : upperProf Q (update a e t ∘ bL0Collapse) k = upperProf Q (a ∘ bL0Collapse) k := by
          funext u
          by_cases hw : Cube.weight (Fin.insertNth k true u.1) < 4
          · rw [upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (bL0_edgeY5_0_not_in_up_M k k hk (Or.inr rfl) u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt k u hw
            rw [heq, upperProf_upSlot _ _ hne, upperProf_upSlot _ _ hne]
            by_cases hm0 : missCoord (Fin.insertNth k true u.1) = 0
            · rw [hm0]
              have hqx2_t : q.eval (update a e t (w2Init 1 2 (by decide))) ≠ 0 := by
                rwa [update_of_ne he_ne_x2.symm]
              rw [phi_lowerZ0_eq h (by decide : ∀ w, bL0Collapse w = bL0Collapse (bL0Collapse w))
                  (by decide) (update a e t) (hAm 0) hqx2_t,
                phi_lowerZ0_eq h (by decide : ∀ w, bL0Collapse w = bL0Collapse (bL0Collapse w))
                  (by decide) a (haA 0) hqx2,
                update_of_ne he_ne_x2.symm]
            · rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
              change -eval (update a e t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
                eval (update a e t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
              rw [hLm_eq _ hm0 hne]; rfl
        have hU0 : upperProf Q (update a e t ∘ bL0Collapse) 0 =
            update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k)
              ((-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
                (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t) /
                (eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
                  eval g (pderiv (w3Sub 0) (topASub Q)) * t)) := by
          funext u
          by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
          · have hne : u ≠ upSlot 0 k := fun hu ↦ not_lt_upSlot hk (hu ▸ hw)
            rw [update_of_ne hne, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (bL0_edgeY5_0_not_in_up_M k 0 hk (Or.inl rfl) u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt 0 u hw
            rw [heq, upperProf_upSlot _ _ hne]
            by_cases hmk : missCoord (Fin.insertNth 0 true u.1) = k
            · rw [hmk, update_self, lowerZ_id_eq hMA]
              have hmob := lowerZ_update_mobius hMA (huniq_bL0 k hk) a t
              change -eval (update a e t ∘ bL0Collapse ∘ lowerInitSub k) (topBSub Q) /
                eval (update a e t ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) = _
              rw [hmob.1, hmob.2]; ring
            · have hune : upSlot 0 (missCoord (Fin.insertNth 0 true u.1)) ≠ upSlot 0 k :=
                fun hu ↦ hmk (upSlot_injective 0 hne hk hu)
              rw [update_of_ne hune, upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
              change -eval (update a e t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
                eval (update a e t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
              rw [hLm_eq _ hne hmk]; rfl
        exact ⟨hAm, hUk, hU0⟩
      set z₁ := (-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
          (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t₁) /
          (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + eval g (pderiv (w3Sub 0) (topASub Q)) * t₁)
      set z₂ := (-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
          (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t₂) /
          (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + eval g (pderiv (w3Sub 0) (topASub Q)) * t₂)
      obtain ⟨hAm1, hUk1, hU01⟩ := hprof_t t₁ (by rwa [mul_comm t₁]) hq1
      obtain ⟨hAm2, hUk2, hU02⟩ := hprof_t t₂ (by rwa [mul_comm t₂]) hq2
      have hcr1 := cross_upperProf h.cand (update a e t₁ ∘ bL0Collapse) 0 k hAm1
      have hcr2 := cross_upperProf h.cand (update a e t₂ ∘ bL0Collapse) 0 k hAm2
      rw [hUk1, hU01] at hcr1; rw [hUk2, hU02] at hcr2
      have hlinA1 := eval_update_linear (degreeOf_topASub_le_one hMA (upSlot 0 k)) (upperProf Q (a ∘ bL0Collapse) 0) z₁
      have hlinB1 := eval_update_linear (degreeOf_topBSub_le_one hMA (upSlot 0 k)) (upperProf Q (a ∘ bL0Collapse) 0) z₁
      have hlinA2 := eval_update_linear (degreeOf_topASub_le_one hMA (upSlot 0 k)) (upperProf Q (a ∘ bL0Collapse) 0) z₂
      have hlinB2 := eval_update_linear (degreeOf_topBSub_le_one hMA (upSlot 0 k)) (upperProf Q (a ∘ bL0Collapse) 0) z₂
      have hcross_z :
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
            eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) -
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
            eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q) = 0 := by
        rcases hR_eq with rfl | rfl
        · have h1 : eval (upperProf Q (a ∘ bL0Collapse) k) (topASub Q) *
              (eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q)) = 0 := by
            linear_combination
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) * hcr2 -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) * hcr1
          exact (mul_eq_zero.mp h1).resolve_left hRUk_ne
        · have h1 : eval (upperProf Q (a ∘ bL0Collapse) k) (topBSub Q) *
              (eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q)) = 0 := by
            linear_combination
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q) * hcr2 -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) * hcr1
          exact (mul_eq_zero.mp h1).resolve_left hRUk_ne
      rw [hlinA1, hlinB1, hlinA2, hlinB2] at hcross_z
      have hW_eq : eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q (upSlot 0 k)) =
          eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv (upSlot 0 k) (topASub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar (upSlot 0 k) (topBSub Q)) -
          eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar (upSlot 0 k) (topASub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv (upSlot 0 k) (topBSub Q)) := by
        have hlinA := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (upSlot 0 k))
        have hlinB := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (upSlot 0 k))
        have halg : wronskianSub Q (upSlot 0 k) =
            pderiv (upSlot 0 k) (topASub Q) * evalZeroVar (upSlot 0 k) (topBSub Q) -
            evalZeroVar (upSlot 0 k) (topASub Q) * pderiv (upSlot 0 k) (topBSub Q) := by
          unfold wronskianSub
          linear_combination pderiv (upSlot 0 k) (topASub Q) * hlinB -
            pderiv (upSlot 0 k) (topBSub Q) * hlinA
        rw [halg, map_sub, map_mul, map_mul]
      rw [hW_eq]
      have hfac : (z₁ - z₂) *
          (eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv (upSlot 0 k) (topASub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar (upSlot 0 k) (topBSub Q)) -
          eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar (upSlot 0 k) (topASub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv (upSlot 0 k) (topBSub Q))) = 0 := by
        linear_combination hcross_z
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne)
    -- Peel all four weight-3 slots of `U₀'` using `a₀₁, a₀₂, a₀₃, a₀₄` to kill `W_{upSlot 0 k}` on `K¹⁵`!
    have hpeel_prof : ∀ (m : Fin 5) (hm : m ≠ 0) (a : InitialData 4 K) (t : K),
        upperProf Q (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse) 0 =
          update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 m)
            (lowerZ Q id (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse) m) := by
      intro m hm a t; funext u
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · have hne : u ≠ upSlot 0 m := fun hu ↦ not_lt_upSlot hm (hu ▸ hw)
        rw [update_of_ne hne, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (bL0_edgeY5_0_not_in_up_M m 0 hm (Or.inl rfl) u hw) t a
      · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt 0 u hw
        rw [heq, upperProf_upSlot _ _ hne]
        by_cases hmm : missCoord (Fin.insertNth 0 true u.1) = m
        · rw [hmm, update_self]
        · have hune : upSlot 0 (missCoord (Fin.insertNth 0 true u.1)) ≠ upSlot 0 m :=
            fun hu ↦ hmm (upSlot_injective 0 hne hm hu)
          rw [update_of_ne hune, upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL : update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) =
              a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) := by
            funext v; dsimp only [Function.comp_apply]
            exact update_of_ne (bL0_edgeY5_0_not_in_other_M m _ hm hne hmm v) t a
          change -eval (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
          rw [hL]; rfl
    have hpeel_const : ∀ (m : Fin 5) (hm : m ≠ 0) (u : NonTop4),
        Cube.weight (Fin.insertNth 0 true u.1) < 4 →
        ∀ a : InitialData 4 K, ∀ t : K,
          upperProf Q (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse) 0 u =
            upperProf Q (a ∘ bL0Collapse) 0 u := by
      intro m hm u hw a t
      rw [upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
      exact update_of_ne (bL0_edgeY5_0_not_in_up_M m 0 hm (Or.inl rfl) u hw) t a
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_slot (α := Unit) (u_slot := w3Sub 0) hMA (huniq_bL0 1 (by decide))
      (hW_ne 1 (by decide)) hH_ne (fun _ a ↦ upperProf Q (a ∘ bL0Collapse) 0)
      (fun _ a t _ ↦ by rw [hpeel_prof 1 (by decide) a t, show upSlot 0 1 = w3Sub 0 by decide]) (fun a ha _ ↦ hWup0 a ha)
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_slot (α := K) (u_slot := w3Sub 1) hMA (huniq_bL0 2 (by decide))
      (hW_ne 2 (by decide)) hG₁ (fun z0 a ↦ update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) z0)
      (fun z0 a t _ ↦ by
        rw [hpeel_prof 2 (by decide) a t, show upSlot 0 2 = w3Sub 1 by decide,
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 1)])
      (fun a ha z0 ↦ hv1 a ha () z0)
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_slot (α := K × K) (u_slot := w3Sub 2) hMA (huniq_bL0 3 (by decide))
      (hW_ne 3 (by decide)) hG₂
      (fun p a ↦ update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) p.1) (w3Sub 1) p.2)
      (fun p a t _ ↦ by
        rw [hpeel_prof 3 (by decide) a t, show upSlot 0 3 = w3Sub 2 by decide,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2),
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 2)])
      (fun a ha p ↦ hv2 a ha p.1 p.2)
    obtain ⟨G₄, hG₄, hv4⟩ := peel_mobius_slot (α := (K × K) × K) (u_slot := w3Sub 3) hMA (huniq_bL0 4 (by decide))
      (hW_ne 4 (by decide)) hG₃
      (fun p a ↦ update (update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) p.1.1) (w3Sub 1) p.1.2) (w3Sub 2) p.2)
      (fun p a t _ ↦ by
        rw [hpeel_prof 4 (by decide) a t, show upSlot 0 4 = w3Sub 3 by decide,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 3)])
      (fun a ha p ↦ hv3 a ha p.1 p.2)
    -- Now `wronskianSub Q (upSlot 0 k) = 0` on all of `K¹⁵`, contradicting Lemma 0!
    apply wronskianSub_ne_zero h.cand.irreducible h.cand.fullSupport hMA (upSlot 0 k)
    let U0_nz : MvPolynomial NonTop4 K :=
      MvPolynomial.aeval (fun w : InitialVertex 4 ↦
        if h0 : w.1 0 = true then
          X ⟨Fin.removeNth 0 w.1, by
            intro heq
            have hwt4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [heq]; decide
            have hwt : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
              have h1 : ∀ v : Vertex 5, v 0 = true → Cube.weight v = Cube.weight (Fin.removeNth 0 v) + 1 := by decide
              exact h1 w.1 h0
            have hlt := w.2; omega⟩
        else (0 : MvPolynomial NonTop4 K)) G₄
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG₄
    let g_base : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦
      if h0 : w.1 0 = true then
        X ⟨Fin.removeNth 0 w.1, by
          intro heq
          have hwt4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [heq]; decide
          have hwt : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
            have h1 : ∀ v : Vertex 5, v 0 = true → Cube.weight v = Cube.weight (Fin.removeNth 0 v) + 1 := by decide
            exact h1 w.1 h0
          have hlt := w.2; omega⟩
      else C (a₀ w)
    let G_sub : MvPolynomial NonTop4 K := MvPolynomial.aeval g_base G₄
    have hG_sub_ev (g : NonTop4 → K) : eval g G_sub =
        eval (fun w : InitialVertex 4 ↦
          if h0 : w.1 0 = true then
            g ⟨Fin.removeNth 0 w.1, by
              intro heq
              have hwt4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [heq]; decide
              have hwt : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
                have h1 : ∀ v : Vertex 5, v 0 = true → Cube.weight v = Cube.weight (Fin.removeNth 0 v) + 1 := by decide
                exact h1 w.1 h0
              have hlt := w.2; omega⟩
          else a₀ w) G₄ := by
      rw [eval_aeval_eq_M]
      refine congrArg (fun f ↦ eval f G₄) (funext fun w ↦ by dsimp only [g_base]; split_ifs <;> simp)
    have hG_sub_ne : G_sub ≠ 0 := by
      intro h0
      let g₀ : NonTop4 → K := fun u ↦
        if hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 then a₀ ⟨Fin.insertNth 0 true u.1, hw⟩ else 0
      have he := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, hG_sub_ev] at he
      have harg : (fun w : InitialVertex 4 ↦
          if h0 : w.1 0 = true then
            g₀ ⟨Fin.removeNth 0 w.1, by
              intro heq
              have hwt4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [heq]; decide
              have hwt : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
                have h1 : ∀ v : Vertex 5, v 0 = true → Cube.weight v = Cube.weight (Fin.removeNth 0 v) + 1 := by decide
                exact h1 w.1 h0
              have hlt := w.2; omega⟩
          else a₀ w) = a₀ := by
        funext w; split_ifs with h0'
        · dsimp only [g₀]
          have hins : Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 w.1) = w.1 :=
            (show ∀ v : Vertex 5, v 0 = true → Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 v) = v by decide) w.1 h0'
          have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true (Fin.removeNth 0 w.1)) < 4 := by
            rw [hins]; exact w.2
          rw [dif_pos hlt]; congr 1; exact Subtype.ext hins
        · rfl
      rw [harg] at he; exact ha₀ he
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_sub_ne fun g hg ↦ ?_
    rw [hG_sub_ev] at hg
    let a : InitialData 4 K := fun w ↦
      if h0 : w.1 0 = true then
        g ⟨Fin.removeNth 0 w.1, by
          intro heq
          have hwt4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [heq]; decide
          have hwt : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
            have h1 : ∀ v : Vertex 5, v 0 = true → Cube.weight v = Cube.weight (Fin.removeNth 0 v) + 1 := by decide
            exact h1 w.1 h0
          have hlt := w.2; omega⟩
      else a₀ w
    have hvan := hv4 a hg ((g (w3Sub 0), g (w3Sub 1)), g (w3Sub 2)) (g (w3Sub 3))
    have hprof_eq : update (update (update (update (upperProf Q (a ∘ bL0Collapse) 0)
        (w3Sub 0) (g (w3Sub 0))) (w3Sub 1) (g (w3Sub 1))) (w3Sub 2) (g (w3Sub 2))) (w3Sub 3) (g (w3Sub 3)) = g := by
      funext u
      by_cases h3 : u = w3Sub 3
      · subst h3; simp
      · by_cases h2 : u = w3Sub 2
        · subst h2; simp [h3]
        · by_cases h1 : u = w3Sub 1
          · subst h1; simp [h3, h2]
          · by_cases h0 : u = w3Sub 0
            · subst h0; simp [h3, h2, h1]
            · rw [update_of_ne h3, update_of_ne h2, update_of_ne h1, update_of_ne h0]
              have hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
                have hc : ∀ v : NonTop4, v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth 0 true v.1) < 4 := by decide
                exact hc u h0 h1 h2 h3
              rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
              rw [bL0_upper0_fixed_M u hw]; dsimp only [a]
              have hbit : (Fin.insertNth (0 : Fin 5) true u.1 : Vertex 5) 0 = true := by
                exact (show ∀ v : Vertex 4, (Fin.insertNth (0 : Fin 5) true v : Vertex 5) 0 = true by decide) u.1
              rw [dif_pos hbit]; congr 1
    rwa [hprof_eq] at hvan
  exact ⟨hkill (topASub Q) (degreeOf_topASub_le_one hMA) (Or.inl rfl),
    hkill (topBSub Q) (degreeOf_topBSub_le_one hMA) (Or.inr rfl)⟩

/-- **3-line rational graph kill:** If `A|_{S₁^{(0)}}` and `B|_{S₁^{(0)}}` BOTH vanish on the
rational graph `{y₀ = p(x₁)/q(x₁)}`, then `W_{y₀}|_{S₁^{(0)}} = 0`! (Zero UFD needed!) -/
private theorem wronskianSub_y0_s1_eq_zero_of_rat_graph_vanish [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) {p q : Polynomial K} (hq : q ≠ 0)
    (hA : ∀ g : NonTop4 → K, q.eval (g (w1Sub 1)) ≠ 0 →
      eval (update g (w3Sub 0) (p.eval (g (w1Sub 1)) / q.eval (g (w1Sub 1)))) (rename s1Collapse4 (topASub Q)) = 0)
    (hB : ∀ g : NonTop4 → K, q.eval (g (w1Sub 1)) ≠ 0 →
      eval (update g (w3Sub 0) (p.eval (g (w1Sub 1)) / q.eval (g (w1Sub 1)))) (rename s1Collapse4 (topBSub Q)) = 0) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := by
  have huniq : ∀ u : NonTop4, s1Collapse4 u = s1Collapse4 (w3Sub 0) ↔ u = w3Sub 0 := by decide
  have hdeg_s1 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0) (fun u hu ↦ (huniq u).mp hu)
    rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
    exact h1.trans hR
  have hdegA := hdeg_s1 (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hdegB := hdeg_s1 (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hW_ren : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) =
      pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q)) * evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q)) -
      evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) * pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) := by
    unfold wronskianSub
    have hpdA := pderiv_rename_of_unique_preimage' s1Collapse4 (w3Sub 0) huniq (topASub Q)
    have hpdB := pderiv_rename_of_unique_preimage' s1Collapse4 (w3Sub 0) huniq (topBSub Q)
    rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at hpdA hpdB
    rw [map_sub, map_mul, map_mul, ← hpdA, ← hpdB]
    have hlinA := eq_X_mul_pderiv_add_evalZeroVar hdegA
    have hlinB := eq_X_mul_pderiv_add_evalZeroVar hdegB
    linear_combination pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q)) * hlinB -
      pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) * hlinA
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := liftVar (w1Sub 1) q)
    (liftVar_ne_zero _ hq) fun g hg ↦ ?_
  rw [eval_liftVar] at hg
  have hAg := hA g hg
  have hBg := hB g hg
  rw [eval_update_linear hdegA] at hAg
  rw [eval_update_linear hdegB] at hBg
  have hAq : q.eval (g (w1Sub 1)) * eval g (evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q))) +
      p.eval (g (w1Sub 1)) * eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))) = 0 := by
    field_simp [hg] at hAg; linear_combination hAg
  have hBq : q.eval (g (w1Sub 1)) * eval g (evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q))) +
      p.eval (g (w1Sub 1)) * eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q))) = 0 := by
    field_simp [hg] at hBg; linear_combination hBg
  rw [hW_ren, map_sub, map_mul, map_mul]
  have hmul : q.eval (g (w1Sub 1)) *
      (eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))) *
        eval g (evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q))) -
      eval g (evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q))) *
        eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)))) = 0 := by
    linear_combination
      eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))) * hBq -
      eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q))) * hAq
  exact (mul_eq_zero.mp hmul).resolve_left hg

private theorem fin5_cover_three_M :
    ∀ r k₁ k₂ k₃ m : Fin 5, r ≠ 0 → k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
    k₁ ≠ r → k₂ ≠ r → k₃ ≠ r → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
    m ≠ 0 → m ≠ r → m ≠ k₁ → m ≠ k₂ → m = k₃ := by
  intro r k₁ k₂ k₃ m hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ hm0 hmr hm1 hm2
  have := r.isLt; have := k₁.isLt; have := k₂.isLt; have := k₃.isLt; have := m.isLt
  have : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
  have : k₁.val ≠ 0 := fun h ↦ hk₁ (Fin.ext h)
  have : k₂.val ≠ 0 := fun h ↦ hk₂ (Fin.ext h)
  have : k₃.val ≠ 0 := fun h ↦ hk₃ (Fin.ext h)
  have : k₁.val ≠ r.val := fun h ↦ hk₁r (Fin.ext h)
  have : k₂.val ≠ r.val := fun h ↦ hk₂r (Fin.ext h)
  have : k₃.val ≠ r.val := fun h ↦ hk₃r (Fin.ext h)
  have : k₁.val ≠ k₂.val := fun h ↦ hk₁₂ (Fin.ext h)
  have : k₁.val ≠ k₃.val := fun h ↦ hk₁₃ (Fin.ext h)
  have : k₂.val ≠ k₃.val := fun h ↦ hk₂₃ (Fin.ext h)
  have : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h)
  have : m.val ≠ r.val := fun h ↦ hmr (Fin.ext h)
  have : m.val ≠ k₁.val := fun h ↦ hm1 (Fin.ext h)
  have : m.val ≠ k₂.val := fun h ↦ hm2 (Fin.ext h)
  exact Fin.ext (by omega)

set_option maxHeartbeats 1200000 in
/-- **Steps 1.2–1.3 (Rational-`φ`):** Uniform 3-slot Möbius-peeling engine on upper face `U_r'`
under a collapse `φ` factoring through `bL0Collapse` with `φ (upperInitMap r (w1Sub 1)) = w2Init 1 2`! -/
private theorem step12_13_kill_of_three_slots_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (r : Fin 5) (hr : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
    (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
    (hφ_x2 : φ (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide))
    (hφ_w1 : φ (upperInitMap r (w1Sub 1)) = w2Init 1 2 (by decide))
    (hφ_A0_ne : rename φ (lowerA4 (polyFn Q) 0) ≠ 0)
    (hφ_facS : ∀ m : Fin 5, m ≠ 0 → ∀ u, φ (lowerInitSub m u) = collEmb φ s1Collapse4 m (s1Collapse4 u))
    (hφ_injS : ∀ m : Fin 5, m ≠ 0 → Injective (collEmb φ s1Collapse4 m))
    (hφ_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ (upperInitMap r (s1Collapse4 u)))
    (hφ_injU : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
      s1Collapse4 u = u → s1Collapse4 v = v →
      φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
    (k₁ k₂ k₃ : Fin 5) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (hk₁r : k₁ ≠ r) (hk₂r : k₂ ≠ r) (hk₃r : k₃ ≠ r)
    (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (e₁ e₂ e₃ : InitialVertex 4) (s₁ s₂ s₃ : NonTop4)
    (he₁_ne_x2 : e₁ ≠ w2Init 1 2 (by decide))
    (he₂_ne_x2 : e₂ ≠ w2Init 1 2 (by decide))
    (he₃_ne_x2 : e₃ ≠ w2Init 1 2 (by decide))
    (hslot1 : upSlot r k₁ = w3Sub 1 ∨ upSlot r k₁ = w3Sub 2 ∨ upSlot r k₁ = w3Sub 3)
    (hslot2 : upSlot r k₂ = w3Sub 1 ∨ upSlot r k₂ = w3Sub 2 ∨ upSlot r k₂ = w3Sub 3)
    (hslot3 : upSlot r k₃ = w3Sub 1 ∨ upSlot r k₃ = w3Sub 2 ∨ upSlot r k₃ = w3Sub 3)
    (huniq1 : ∀ u : NonTop4, φ (lowerInitSub k₁ u) = e₁ ↔ u = s₁)
    (huniq2 : ∀ u : NonTop4, φ (lowerInitSub k₂ u) = e₂ ↔ u = s₂)
    (huniq3 : ∀ u : NonTop4, φ (lowerInitSub k₃ u) = e₃ ↔ u = s₃)
    (hnot1_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₁)
    (hnot2_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₂)
    (hnot3_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₃)
    (hnot1_L : ∀ m : Fin 5, m ≠ 0 → m ≠ r → m ≠ k₁ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₁)
    (hnot2_L : ∀ m : Fin 5, m ≠ 0 → m ≠ r → m ≠ k₁ → m ≠ k₂ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₂)
    (hW1 : rename s1Collapse4 (wronskianSub Q s₁) ≠ 0)
    (hW2 : rename s1Collapse4 (wronskianSub Q s₂) ≠ 0)
    (hW3 : rename s1Collapse4 (wronskianSub Q s₃) ≠ 0) :
    False := by
  have hMA := h.cand.multiAffine
  have hA_ne (m : Fin 5) : rename φ (lowerA4 (polyFn Q) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; exact hφ_A0_ne
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (hφ_facS m hm) (hφ_injS m hm) h.s1A_ne
  have hW_ne (m : Fin 5) (hm : m ≠ 0) (s : NonTop4) (hWs : rename s1Collapse4 (wronskianSub Q s) ≠ 0) :
      rename (φ ∘ lowerInitSub m) (wronskianSub Q s) ≠ 0 :=
    lower_rename_ne_zero_of_fac (hφ_facS m hm) (hφ_injS m hm) hWs
  have hUp0 : upSlot r 0 = w3Sub 0 := upSlot_zero_eq_w3Sub_0 r hr
  have hkillR (R : MvPolynomial NonTop4 K) (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_zero : rename bL0Collapse (clearedUpperEval Q r R) = 0) :
      ∀ g : NonTop4 → K, q.eval (g (w1Sub 1)) ≠ 0 →
        eval (update g (w3Sub 0) (p.eval (g (w1Sub 1)) / q.eval (g (w1Sub 1)))) (rename s1Collapse4 R) = 0 := by
    have hR_phi : rename φ (clearedUpperEval Q r R) = 0 := by
      have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
      rw [hc, ← rename_rename, hR_zero, map_zero]
    let H : MvPolynomial (InitialVertex 4) K :=
      liftVar (w2Init 1 2 (by decide)) q * ∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)
    have hH_ne : H ≠ 0 := mul_ne_zero (liftVar_ne_zero _ h.hq_ne)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
    have hbase : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (update (upperProf Q (a ∘ φ) r) (w3Sub 0)
          (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))))) R = 0 := by
      intro a ha
      dsimp only [H] at ha; rw [map_mul, eval_liftVar, map_prod] at ha
      have hqx2 : q.eval (a (w2Init 1 2 (by decide))) ≠ 0 := left_ne_zero_of_mul ha
      have haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have h0 := congrArg (MvPolynomial.eval a) hR_phi
      rw [map_zero, eval_rename, eval_clearedUpperEval r hR_deg (a ∘ φ) (fun m _ ↦ haA m)] at h0
      have hR0 : eval (upperProf Q (a ∘ φ) r) R = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
      have hz0 : upperProf Q (a ∘ φ) r (w3Sub 0) =
          p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))) := by
        rw [← hUp0, upperProf_upSlot Q (a ∘ φ) hr.symm]
        exact phi_lowerZ0_eq h hφ_comp hφ_x2 a (haA 0) hqx2
      have harg : update (upperProf Q (a ∘ φ) r) (w3Sub 0)
          (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide)))) =
          upperProf Q (a ∘ φ) r := by rw [← hz0, update_eq_self]
      rw [harg]; exact hR0
    have hne01 : upSlot r k₁ ≠ w3Sub 0 := by rcases hslot1 with h | h | h <;> rw [h] <;> decide
    have hne02 : upSlot r k₂ ≠ w3Sub 0 := by rcases hslot2 with h | h | h <;> rw [h] <;> decide
    have hne03 : upSlot r k₃ ≠ w3Sub 0 := by rcases hslot3 with h | h | h <;> rw [h] <;> decide
    have hne12 : upSlot r k₁ ≠ upSlot r k₂ := fun he ↦ hk₁₂ (upSlot_injective r hk₁r hk₂r he)
    have hne13 : upSlot r k₁ ≠ upSlot r k₃ := fun he ↦ hk₁₃ (upSlot_injective r hk₁r hk₃r he)
    have hne23 : upSlot r k₂ ≠ upSlot r k₃ := fun he ↦ hk₂₃ (upSlot_injective r hk₂r hk₃r he)
    -- Peel `e₁`, `e₂`, `e₃` (none of which touches `w2Init 1 2`, so `z₀ = p(a x₂)/q(a x₂)` stays fixed!)
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_slot (α := Unit) (u_slot := upSlot r k₁) hMA huniq1
      (hW_ne k₁ hk₁ s₁ hW1) hH_ne
      (fun _ a ↦ update (upperProf Q (a ∘ φ) r) (w3Sub 0)
        (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide)))))
      (fun _ a t _ ↦ by
        funext u
        by_cases hu0 : u = w3Sub 0
        · subst hu0; simp [hne01.symm, update_of_ne he₁_ne_x2.symm]
        · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
          · have hne1 : u ≠ upSlot r k₁ := fun h ↦ not_lt_upSlot hk₁r (h ▸ hw)
            rw [update_of_ne hu0, update_of_ne hne1, update_of_ne hu0,
              upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (hnot1_U u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
            have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
              hu0 (heq.trans (by rw [h0, hUp0]))
            rw [heq, update_of_ne (by rwa [← heq]), upperProf_upSlot _ _ hne]
            by_cases hmk : missCoord (Fin.insertNth r true u.1) = k₁
            · rw [hmk, update_self]
            · have hune : upSlot r (missCoord (Fin.insertNth r true u.1)) ≠ upSlot r k₁ :=
                fun hu ↦ hmk (upSlot_injective r hne hk₁r hu)
              rw [update_of_ne hune, update_of_ne (by rwa [← heq]), upperProf_upSlot _ _ hne,
                lowerZ_id_eq hMA, lowerZ_id_eq hMA]
              have hL : update a e₁ t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) =
                  a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) := by
                funext v; dsimp only [Function.comp_apply]
                exact update_of_ne (hnot1_L _ hm0 hne hmk v) t a
              change -eval (update a e₁ t ∘ φ ∘ lowerInitSub _) (topBSub Q) /
                eval (update a e₁ t ∘ φ ∘ lowerInitSub _) (topASub Q) = _
              rw [hL]; rfl)
      (fun a ha _ ↦ hbase a ha)
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_slot (α := K) (u_slot := upSlot r k₂) hMA huniq2
      (hW_ne k₂ hk₂ s₂ hW2) hG₁
      (fun z₁ a ↦ update (update (upperProf Q (a ∘ φ) r) (w3Sub 0)
        (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))))) (upSlot r k₁) z₁)
      (fun z₁ a t _ ↦ by
        funext u
        by_cases hu1 : u = upSlot r k₁
        · subst hu1; simp [hne12]
        · by_cases hu0 : u = w3Sub 0
          · subst hu0; simp [hne02.symm, hne01.symm, update_of_ne he₂_ne_x2.symm]
          · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
            · have hne2 : u ≠ upSlot r k₂ := fun h ↦ not_lt_upSlot hk₂r (h ▸ hw)
              rw [update_of_ne hu1, update_of_ne hu0, update_of_ne hne2, update_of_ne hu1,
                update_of_ne hu0, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
              exact update_of_ne (hnot2_U u hw) t a
            · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
              have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
                hu0 (heq.trans (by rw [h0, hUp0]))
              have hmk1 : missCoord (Fin.insertNth r true u.1) ≠ k₁ := fun h1 ↦
                hu1 (heq.trans (by rw [h1]))
              rw [heq, update_of_ne (by rwa [← heq]), update_of_ne (by rwa [← heq]),
                upperProf_upSlot _ _ hne]
              by_cases hmk : missCoord (Fin.insertNth r true u.1) = k₂
              · rw [hmk, update_self]
              · have hune : upSlot r (missCoord (Fin.insertNth r true u.1)) ≠ upSlot r k₂ :=
                  fun hu ↦ hmk (upSlot_injective r hne hk₂r hu)
                rw [update_of_ne hune, update_of_ne (by rwa [← heq]), update_of_ne (by rwa [← heq]),
                  upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
                have hL : update a e₂ t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) =
                    a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) := by
                  funext v; dsimp only [Function.comp_apply]
                  exact update_of_ne (hnot2_L _ hm0 hne hmk1 hmk v) t a
                change -eval (update a e₂ t ∘ φ ∘ lowerInitSub _) (topBSub Q) /
                  eval (update a e₂ t ∘ φ ∘ lowerInitSub _) (topASub Q) = _
                rw [hL]; rfl)
      (fun a ha z₁ ↦ hv1 a ha () z₁)
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_slot (α := K × K) (u_slot := upSlot r k₃) hMA huniq3
      (hW_ne k₃ hk₃ s₃ hW3) hG₂
      (fun pz a ↦ update (update (update (upperProf Q (a ∘ φ) r) (w3Sub 0)
        (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide)))))
        (upSlot r k₁) pz.1) (upSlot r k₂) pz.2)
      (fun pz a t _ ↦ by
        funext u
        by_cases hu2 : u = upSlot r k₂
        · subst hu2; simp [hne23]
        · by_cases hu1 : u = upSlot r k₁
          · subst hu1; simp [hne13, hne12]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0; simp [hne03.symm, hne02.symm, hne01.symm, update_of_ne he₃_ne_x2.symm]
            · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
              · have hne3 : u ≠ upSlot r k₃ := fun h ↦ not_lt_upSlot hk₃r (h ▸ hw)
                rw [update_of_ne hu2, update_of_ne hu1, update_of_ne hu0, update_of_ne hne3,
                  update_of_ne hu2, update_of_ne hu1, update_of_ne hu0,
                  upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
                exact update_of_ne (hnot3_U u hw) t a
              · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
                have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
                  hu0 (heq.trans (by rw [h0, hUp0]))
                have hmk1 : missCoord (Fin.insertNth r true u.1) ≠ k₁ := fun h1 ↦
                  hu1 (heq.trans (by rw [h1]))
                have hmk2 : missCoord (Fin.insertNth r true u.1) ≠ k₂ := fun h2 ↦
                  hu2 (heq.trans (by rw [h2]))
                have hmk3 : missCoord (Fin.insertNth r true u.1) = k₃ :=
                  fin5_cover_three_M r k₁ k₂ k₃ _ hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ hm0 hne hmk1 hmk2
                rw [heq, hmk3, update_of_ne hne23.symm, update_of_ne hne13.symm,
                  update_of_ne hne03, upperProf_upSlot _ _ hk₃r, update_self])
      (fun a ha pz ↦ hv2 a ha pz.1 pz.2)
    -- Specialize `G₃` to the 7 free weight-`≤ 2` coordinates of `U_r'` (`s1Collapse4`-image)!
    classical
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG₃
    let S7 : Finset NonTop4 := Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u)
    let imgS7 : NonTop4 → InitialVertex 4 := fun u ↦ φ (upperInitMap r u)
    let liftA : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦
      if hex : ∃ u ∈ S7, imgS7 u = w then X hex.choose else C (a₀ w)
    let G_sub : MvPolynomial NonTop4 K := MvPolynomial.aeval liftA G₃
    have hG_sub_ev (g : NonTop4 → K) : eval g G_sub =
        eval (fun w : InitialVertex 4 ↦ if hex : ∃ u ∈ S7, imgS7 u = w then g hex.choose else a₀ w) G₃ := by
      rw [eval_aeval_eq_M]
      refine congrArg (fun f ↦ eval f G₃) (funext fun w ↦ by dsimp only [liftA]; split_ifs <;> simp)
    have hG_sub_ne : G_sub ≠ 0 := by
      intro h0
      have he := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ a₀ (imgS7 u))) h0
      rw [map_zero, hG_sub_ev] at he
      have harg : (fun w : InitialVertex 4 ↦
          if hex : ∃ u ∈ S7, imgS7 u = w then a₀ (imgS7 hex.choose) else a₀ w) = a₀ := by
        funext w; split_ifs with hex
        · rw [hex.choose_spec.2]
        · rfl
      rw [harg] at he; exact ha₀ he
    -- Conclude vanishing on the open locus `G_sub * liftVar (w1Sub 1) q ≠ 0`, hence on `{q(g (w1Sub 1)) ≠ 0}`!
    have hpoly0 : liftVar (w1Sub 1) q * evalZeroVar (w3Sub 0) (rename s1Collapse4 R) +
        liftVar (w1Sub 1) p * pderiv (w3Sub 0) (rename s1Collapse4 R) = 0 := by
      have huniq_y0 : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 ↔ u = w3Sub 0 := by decide
      have hdeg_R_s1 : (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
        have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0)
          (fun u hu ↦ (huniq_y0 u).mp (by rwa [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at hu))
        rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
        exact h1.trans (hR_deg (w3Sub 0))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero hG_sub_ne (liftVar_ne_zero (w1Sub 1) h.hq_ne)) fun g hg ↦ ?_
      rw [map_mul, eval_liftVar] at hg
      have hgG : eval g G_sub ≠ 0 := left_ne_zero_of_mul hg
      have hgq : q.eval (g (w1Sub 1)) ≠ 0 := right_ne_zero_of_mul hg
      rw [hG_sub_ev] at hgG
      let a : InitialData 4 K := fun w ↦ if hex : ∃ u ∈ S7, imgS7 u = w then g hex.choose else a₀ w
      have ha_img : ∀ u ∈ S7, a (imgS7 u) = g u := fun u hu ↦ by
        dsimp only [a]; have hex : ∃ v ∈ S7, imgS7 v = imgS7 u := ⟨u, hu, rfl⟩
        rw [dif_pos hex]
        have hc := hex.choose_spec
        have hmem1 := Finset.mem_filter.mp hc.1
        have hmem2 := Finset.mem_filter.mp hu
        exact congrArg g (hφ_injU hex.choose u hmem1.2.1 hmem2.2.1 hmem1.2.2 hmem2.2.2 hc.2)
      have hax2 : a (w2Init 1 2 (by decide)) = g (w1Sub 1) := by
        have hw1_mem : w1Sub 1 ∈ S7 := by decide
        have := ha_img (w1Sub 1) hw1_mem
        dsimp only [imgS7] at this; rwa [hφ_w1] at this
      have hvan := hv3 a hgG (g (upSlot r k₁), g (upSlot r k₂)) (g (upSlot r k₃))
      have harg : update (update (update (update (upperProf Q (a ∘ φ) r) (w3Sub 0)
            (p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide)))))
            (upSlot r k₁) (g (upSlot r k₁))) (upSlot r k₂) (g (upSlot r k₂)))
            (upSlot r k₃) (g (upSlot r k₃)) =
          update g (w3Sub 0) (p.eval (g (w1Sub 1)) / q.eval (g (w1Sub 1))) ∘ s1Collapse4 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hu3 : u = upSlot r k₃
        · subst hu3
          have hs : s1Collapse4 (upSlot r k₃) = upSlot r k₃ := by
            rcases hslot3 with h' | h' | h' <;> rw [h'] <;> decide
          rw [update_self, hs, update_of_ne hne03]
        · by_cases hu2 : u = upSlot r k₂
          · subst hu2
            have hs : s1Collapse4 (upSlot r k₂) = upSlot r k₂ := by
              rcases hslot2 with h' | h' | h' <;> rw [h'] <;> decide
            rw [update_of_ne hne23, update_self, hs, update_of_ne hne02]
          · by_cases hu1 : u = upSlot r k₁
            · subst hu1
              have hs : s1Collapse4 (upSlot r k₁) = upSlot r k₁ := by
                rcases hslot1 with h' | h' | h' <;> rw [h'] <;> decide
              rw [update_of_ne hne13, update_of_ne hne12, update_self, hs, update_of_ne hne01]
            · by_cases hu0 : u = w3Sub 0
              · subst hu0
                rw [update_of_ne hne03.symm, update_of_ne hne02.symm, update_of_ne hne01.symm,
                  update_self, hax2, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide, update_self]
              · rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu1, update_of_ne hu0]
                have hne_y0 : s1Collapse4 u ≠ w3Sub 0 := fun h0 ↦ hu0 ((huniq_y0 u).mp h0)
                rw [update_of_ne hne_y0]
                have hw : Cube.weight (Fin.insertNth r true u.1) < 4 := by
                  by_contra hge
                  obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hge
                  have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦ hu0 (heq.trans (by rw [h0, hUp0]))
                  have hm1 : missCoord (Fin.insertNth r true u.1) ≠ k₁ := fun h1 ↦ hu1 (heq.trans (by rw [h1]))
                  have hm2 : missCoord (Fin.insertNth r true u.1) ≠ k₂ := fun h2 ↦ hu2 (heq.trans (by rw [h2]))
                  exact hu3 (heq.trans (by rw [fin5_cover_three_M r k₁ k₂ k₃ _ hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ hm0 hne hm1 hm2]))
                rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
                rw [hφ_le2 u hw]
                have hmem : s1Collapse4 u ∈ S7 := by
                  have hwt_le2 : Cube.weight u.1 ≤ 2 := by
                    have h1 : ∀ (m : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by decide
                    have := h1 r u.1; omega
                  have hcheck : ∀ v : NonTop4, Cube.weight v.1 ≤ 2 →
                      Cube.weight (s1Collapse4 v).1 ≤ 2 ∧ s1Collapse4 (s1Collapse4 v) = s1Collapse4 v := by decide
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcheck u hwt_le2⟩
                exact ha_img (s1Collapse4 u) hmem
      rw [harg, ← eval_rename, eval_update_linear hdeg_R_s1] at hvan
      rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar]
      field_simp [hgq] at hvan; linear_combination hvan
    intro g hgq
    have huniq_y0 : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 ↔ u = w3Sub 0 := by decide
    have hdeg_R_s1 : (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0)
        (fun u hu ↦ (huniq_y0 u).mp (by rwa [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at hu))
      rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
      exact h1.trans (hR_deg (w3Sub 0))
    have hev := congrArg (MvPolynomial.eval g) hpoly0
    rw [map_zero, map_add, map_mul, map_mul, eval_liftVar, eval_liftVar] at hev
    rw [eval_update_linear hdeg_R_s1]
    field_simp [hgq]; linear_combination hev
  obtain ⟨hUA, hUB⟩ := collapse_bL0 h hWy0 r hr
  exact hWy0 (wronskianSub_y0_s1_eq_zero_of_rat_graph_vanish hMA h.hq_ne
    (hkillR (topASub Q) (degreeOf_topASub_le_one hMA) hUA)
    (hkillR (topBSub Q) (degreeOf_topBSub_le_one hMA) hUB))

private theorem lowerA4_zero_ne_of_wLow_fac_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q) (φ : InitialVertex 4 → InitialVertex 4)
    (hfac : ∃ g : InitialVertex 4 → Fin 4, ∀ u : NonTop4, g (φ (lowerInitSub 0 u)) = wLowCollapse u) :
    rename φ (lowerA4 (polyFn Q) 0) ≠ 0 := by
  obtain ⟨g, hg⟩ := hfac
  intro h0; apply h.wLowA_ne
  rw [rename_lowerA4_eq h.cand.multiAffine] at h0
  have hc : wLowCollapse = g ∘ (φ ∘ lowerInitSub 0) := funext fun u ↦ (hg u).symm
  rw [hc, ← rename_rename, h0, map_zero]

private def m1SubU0_M (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 0 then m1Collapse (lowerInitSub 2 (w1Sub 1)) else w

private def m1SubBoth_M (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 2 (by decide) then m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))) else m1SubU0_M w

private def m2SubU0_M (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 0 then m2Collapse (lowerInitSub 1 (w1Sub 1)) else w

private def m2SubBoth_M (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 1 (by decide) then m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))) else m2SubU0_M w

private def s1D1Finset_M : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 1 2 (by decide), w3Sub 0}

private def s1D2Finset_M : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 3 (by decide), w2Sub 1 2 (by decide), w3Sub 0}

private theorem m1_subBoth_wLow_M : ∀ u ∈ s1D1Finset_M, u ≠ w2Sub 0 1 (by decide) →
    m1SubBoth_M (m1Collapse (lowerInitSub 2 u)) =
      ![m1Collapse (lowerInitSub 2 bSub), m1Collapse (lowerInitSub 2 (w1Sub 1)),
        m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))),
        m1Collapse (lowerInitSub 2 (w3Sub 0))] (wLowCollapse u) := by decide

private theorem m2_subBoth_wLow_M : ∀ u ∈ s1D2Finset_M, u ≠ w2Sub 0 3 (by decide) →
    m2SubBoth_M (m2Collapse (lowerInitSub 1 u)) =
      ![m2Collapse (lowerInitSub 1 bSub), m2Collapse (lowerInitSub 1 (w1Sub 1)),
        m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))),
        m2Collapse (lowerInitSub 1 (w3Sub 0))] (wLowCollapse u) := by decide

private theorem wt_ins_lt4_of_ne_w3_M :
    ∀ (m : Fin 5) (v : NonTop4),
      v ≠ w3Sub 0 → ¬ (v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) →
      Cube.weight (Fin.insertNth m true v.1) < 4 := by
  intro m v h0 h123
  have hw_le2 : Cube.weight v.1 ≤ 2 := by
    have hlt4 : Cube.weight v.1 < 4 :=
      (show ∀ w : Vertex 4, w ≠ top4V → Cube.weight w < 4 by decide) v.1 v.2
    have hne3 : Cube.weight v.1 ≠ 3 := fun h3 ↦ by
      have h4 := (show ∀ w : Vertex 4, Cube.weight w = 3 →
        w = (w3Sub 0).1 ∨ w = (w3Sub 1).1 ∨ w = (w3Sub 2).1 ∨ w = (w3Sub 3).1 by decide) v.1 h3
      rcases h4 with e | e | e | e
      · exact h0 (Subtype.ext e)
      · exact h123 (Or.inl (Subtype.ext e))
      · exact h123 (Or.inr (Or.inl (Subtype.ext e)))
      · exact h123 (Or.inr (Or.inr (Subtype.ext e)))
    omega
  exact upperInitMap_weight_lt4 m v hw_le2

private def invM1_M (w : InitialVertex 4) : NonTop4 :=
  if w = m1Collapse (lowerInitSub 2 bSub) then bSub
  else if w = m1Collapse (lowerInitSub 2 (w1Sub 0)) then w1Sub 0
  else if w = m1Collapse (lowerInitSub 2 (w1Sub 1)) then w1Sub 1
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 0 1 (by decide))) then w2Sub 0 1 (by decide)
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 0 2 (by decide))) then w2Sub 0 2 (by decide)
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))) then w2Sub 1 2 (by decide)
  else w3Sub 0

private def invM2_M (w : InitialVertex 4) : NonTop4 :=
  if w = m2Collapse (lowerInitSub 1 bSub) then bSub
  else if w = m2Collapse (lowerInitSub 1 (w1Sub 0)) then w1Sub 0
  else if w = m2Collapse (lowerInitSub 1 (w1Sub 1)) then w1Sub 1
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 0 1 (by decide))) then w2Sub 0 1 (by decide)
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 0 3 (by decide))) then w2Sub 0 3 (by decide)
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))) then w2Sub 1 2 (by decide)
  else w3Sub 0

private theorem invM1_left_M : ∀ a : NonTop4,
    (a ≠ w3Sub 1 ∧ a ≠ w3Sub 2 ∧ a ≠ w3Sub 3) → s1Collapse4 a = a → dmap1 a = a →
    invM1_M (m1Collapse (lowerInitSub 2 a)) = a := fun a ha hsa hda ↦ by
  have hmem : a ∈ s1D1Finset_M :=
    (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → dmap1 v = v → v ∈ s1D1Finset_M by decide) a ha hsa hda
  exact (show ∀ v ∈ s1D1Finset_M, invM1_M (m1Collapse (lowerInitSub 2 v)) = v by decide) a hmem

private theorem invM2_left_M : ∀ a : NonTop4,
    (a ≠ w3Sub 1 ∧ a ≠ w3Sub 2 ∧ a ≠ w3Sub 3) → s1Collapse4 a = a → dmap2 a = a →
    invM2_M (m2Collapse (lowerInitSub 1 a)) = a := fun a ha hsa hda ↦ by
  have hmem : a ∈ s1D2Finset_M :=
    (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → dmap2 v = v → v ∈ s1D2Finset_M by decide) a ha hsa hda
  exact (show ∀ v ∈ s1D2Finset_M, invM2_M (m2Collapse (lowerInitSub 1 v)) = v by decide) a hmem

private theorem m1_L_inj_M : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap1 u = u → dmap1 v = v →
    m1Collapse (lowerInitSub 2 u) = m1Collapse (lowerInitSub 2 v) → u = v := fun u v hu hv hsu hsv hdu hdv heq ↦ by
  rw [← invM1_left_M u (by simpa using hu) hsu hdu, ← invM1_left_M v (by simpa using hv) hsv hdv, heq]

private theorem m2_L_inj_M : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap2 u = u → dmap2 v = v →
    m2Collapse (lowerInitSub 1 u) = m2Collapse (lowerInitSub 1 v) → u = v := fun u v hu hv hsu hsv hdu hdv heq ↦ by
  rw [← invM2_left_M u (by simpa using hu) hsu hdu, ← invM2_left_M v (by simpa using hv) hsv hdv, heq]

private def invTopProf_M (u : NonTop4) : NonTop4 :=
  if u = w1Sub 0 then w1Sub 1
  else if u = w2Sub 0 1 (by decide) then w2Sub 1 2 (by decide)
  else u

private theorem invTopProf_s1_left_M : ∀ x : NonTop4,
    (x ≠ w1Sub 0 ∧ x ≠ w2Sub 0 1 (by decide) ∧ x ≠ w2Sub 0 2 (by decide) ∧ x ≠ w2Sub 0 3 (by decide)) →
    s1Collapse4 x = x → invTopProf_M (topProfCollapse x) = x := by decide

private theorem dmap1_eq_update_M : dmap1 = update id (w2Sub 0 3 (by decide)) (w2Sub 0 2 (by decide)) := by
  funext u; unfold dmap1; by_cases h : u = w2Sub 0 3 (by decide) <;> simp [h]

private theorem dmap2_eq_update_M : dmap2 = update id (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide)) := by
  funext u; unfold dmap2; by_cases h : u = w2Sub 0 2 (by decide) <;> simp [h]

set_option maxHeartbeats 1600000 in
/-- Alive slice factorization, including support and nonzero layered restrictions. -/
theorem exists_alive_factorization [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0) :
    ∃ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      rename s1Collapse4 (topASub Q) = hS * α ∧
      rename s1Collapse4 (topBSub Q) = hS * β ∧
      (∀ r, r ∣ α → r ∣ β → IsUnit r) ∧
      (∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧
        s1Collapse4 u = u) ∧
      (∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧
        s1Collapse4 u = u) ∧
      w3Sub 0 ∉ hS.vars ∧
      (∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1) ∧
      rename wLowCollapse hS ≠ 0 ∧ rename wLowCollapse α ≠ 0 := by
  have hMA := h.cand.multiAffine
  -- Step 1.2a: `W_{y₁}|_{S₁^{(0)}} = 0` (via `U₁'` and `bL0U1`).
  have hWy1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) = 0 := by
    by_contra hne
    exact step12_13_kill_of_three_slots_M h hWy0 1 (by decide) bL0U1 (by decide) (by decide) (by decide)
      (lowerA4_zero_ne_of_wLow_fac_M h bL0U1 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
      2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (edgeY5 1 2 (by decide)) (edgeY5 1 3 (by decide)) (edgeY5 1 4 (by decide))
      (w3Sub 1) (w3Sub 1) (w3Sub 1)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) hne hne hne
  -- Step 1.2b: `W_{y₃}|_{S₁^{(0)}} = 0` (via `U₄'` and `bL0U4`).
  have hWy3 : rename s1Collapse4 (wronskianSub Q (w3Sub 3)) = 0 := by
    by_contra hne
    exact step12_13_kill_of_three_slots_M h hWy0 4 (by decide) bL0U4 (by decide) (by decide) (by decide)
      (lowerA4_zero_ne_of_wLow_fac_M h bL0U4 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
      1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (edgeY5 1 4 (by decide)) (edgeY5 2 4 (by decide)) (edgeY5 3 4 (by decide))
      (w3Sub 3) (w3Sub 3) (w3Sub 3)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) hne hne hne
  -- Factor `A|_{S₁^{(0)}} = hS * α`, `B|_{S₁^{(0)}} = hS * β` with `gcd(α, β) = 1`!
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop⟩ :=
    exists_coprime_factor (rename s1Collapse4 (topASub Q))
      (rename s1Collapse4 (topBSub Q)) h.s1A_ne
  have hpd_s1 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) (R : MvPolynomial NonTop4 K) :
      pderiv v (rename s1Collapse4 R) = rename s1Collapse4 (pderiv v R) := by
    have hfv : s1Collapse4 v = v := (hcv v).mpr rfl
    have h1 := pderiv_rename_of_unique_preimage' s1Collapse4 v (fun y ↦ by rw [hfv]; exact hcv y) R
    rwa [hfv] at h1
  have hdeg_s1 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub Q)).degreeOf v ≤ 1 ∧ (rename s1Collapse4 (topBSub Q)).degreeOf v ≤ 1 := by
    have hfv : s1Collapse4 v = v := (hcv v).mpr rfl
    have himp : ∀ y, s1Collapse4 y = s1Collapse4 v → y = v := fun y hy ↦ (hcv y).mp (by rwa [hfv] at hy)
    refine ⟨?_, ?_⟩
    · have := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub Q) v himp
      rw [hfv] at this; exact this.trans (degreeOf_topASub_le_one hMA v)
    · have := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub Q) v himp
      rw [hfv] at this; exact this.trans (degreeOf_topBSub_le_one hMA v)
  have hW_ab {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      rename s1Collapse4 (wronskianSub Q v) = hS * hS * (pderiv v α * β - α * pderiv v β) := by
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul, ← hpd_s1 hcv, ← hpd_s1 hcv, hAeq, hBeq,
      Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hBs1_ne : rename s1Collapse4 (topBSub Q) ≠ 0 := fun h0 ↦ hWy0 (by
    unfold wronskianSub; rw [map_sub, map_mul, map_mul, ← hpd_s1 (by decide), ← hpd_s1 (by decide),
      h0, map_zero, mul_zero, mul_zero, sub_self])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hBs1_ne (by rw [hBeq, h0, mul_zero])
  have hnot_vars_of_wron0 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v)
      (hWv : rename s1Collapse4 (wronskianSub Q v) = 0) :
      v ∉ α.vars ∧ v ∉ β.vars := by
    rw [hW_ab hcv] at hWv
    have hw := (mul_eq_zero.mp hWv).resolve_left (mul_ne_zero hhS hhS)
    have hdegα : α.degreeOf v ≤ 1 :=
      (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).1
    have hdegβ : β.degreeOf v ≤ 1 :=
      (degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).2
    have hpdα : pderiv v α = 0 := by
      have hrel : IsRelPrime α β := fun r hrα hrβ ↦ hcop r hrα hrβ
      have hdvd : α ∣ pderiv v α := hrel.dvd_of_dvd_mul_right ⟨pderiv v β, by linear_combination hw⟩
      by_contra hne
      have hle := degreeOf_dvd_le hne hdvd v
      have hlt : (pderiv v α).degreeOf v = 0 :=
        notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_pderiv_of_degreeOf_le_one hdegα)
      rw [hlt] at hle
      exact hne (MvPolynomial.pderiv_eq_zero_of_notMem_vars
        (notMem_vars_iff_degreeOf_eq_zero.mpr (Nat.eq_zero_of_le_zero hle)))
    have hpdβ : pderiv v β = 0 := by
      rw [hpdα, zero_mul, zero_sub, neg_eq_zero] at hw
      exact (mul_eq_zero.mp hw).resolve_left hα
    exact ⟨fun hm ↦ hpdα |> fun h0 ↦ by
      have hdeg1 : α.degreeOf v = 1 := le_antisymm hdegα (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hm))
      have heq := eq_X_mul_pderiv_add_evalZeroVar hdegα
      rw [h0, mul_zero, zero_add] at heq
      have h0' : α.degreeOf v = 0 := by rw [heq]; exact notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_evalZeroVar _ _)
      omega,
      fun hm ↦ hpdβ |> fun h0 ↦ by
      have hdeg1 : β.degreeOf v = 1 := le_antisymm hdegβ (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hm))
      have heq := eq_X_mul_pderiv_add_evalZeroVar hdegβ
      rw [h0, mul_zero, zero_add] at heq
      have h0' : β.degreeOf v = 0 := by rw [heq]; exact notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_evalZeroVar _ _)
      omega⟩
  -- Define `γ := liftVar (w2Sub 1 2) q * β + liftVar (w2Sub 1 2) p * α`!
  let x2S1 : NonTop4 := w2Sub 1 2 (by decide)
  let γ : MvPolynomial NonTop4 K := liftVar x2S1 q * β + liftVar x2S1 p * α
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    have hpd := congrArg (pderiv (w3Sub 0)) hγ0
    rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_liftVar_of_ne (by decide : w3Sub 0 ≠ x2S1) q),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_liftVar_of_ne (by decide : w3Sub 0 ≠ x2S1) p)] at hpd
    simp only [smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add] at hpd
    have hmul : liftVar x2S1 q * (pderiv (w3Sub 0) α * β - α * pderiv (w3Sub 0) β) = 0 := by
      linear_combination pderiv (w3Sub 0) α * hγ0 - α * hpd
    have hw0 := (mul_eq_zero.mp hmul).resolve_left (liftVar_ne_zero x2S1 h.hq_ne)
    exact hWy0 (by rw [hW_ab (by decide), hw0, mul_zero])
  -- Step 1.3a: At least one of `{W_{w₀}, W_{w₀₁}, W_{w₀₂}, W_{w₀₃}}` is nonzero on `S₁^{(0)}`!
  have hW_alive4 :
      rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0 ∨
      rename s1Collapse4 (wronskianSub Q (w2Sub 0 2 (by decide))) ≠ 0 ∨
      rename s1Collapse4 (wronskianSub Q (w2Sub 0 3 (by decide))) ≠ 0 ∨
      rename s1Collapse4 (wronskianSub Q (w2Sub 0 1 (by decide))) ≠ 0 := by
    by_contra hall; push Not at hall
    have hw0 := hnot_vars_of_wron0 (by decide) hall.1
    have hw02 := hnot_vars_of_wron0 (by decide) hall.2.1
    have hw03 := hnot_vars_of_wron0 (by decide) hall.2.2.1
    have hw01 := hnot_vars_of_wron0 (by decide) hall.2.2.2
    have hγ_topProf : rename topProfCollapse γ = 0 := by
      have hhS_tp : rename topProfCollapse hS ≠ 0 := fun h0 ↦ h.wLowA_ne (by
        have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse := funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
        have hc2 : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
        have h1 : rename topProfCollapse (hS * α) = 0 := by rw [map_mul, h0, zero_mul]
        have htp_s1 : topProfCollapse ∘ s1Collapse4 = topProfCollapse := funext topProfCollapse_s1Collapse4
        rw [← hAeq, rename_rename, htp_s1] at h1
        rw [hc, ← rename_rename, h1, map_zero])
      have hmul : rename topProfCollapse hS * rename topProfCollapse γ = 0 := by
        rw [← map_mul]
        have h1 : hS * γ = liftVar x2S1 q * rename s1Collapse4 (topBSub Q) +
            liftVar x2S1 p * rename s1Collapse4 (topASub Q) := by
          dsimp only [γ]; rw [hAeq, hBeq]; ring
        have htp_s1 : topProfCollapse ∘ s1Collapse4 = topProfCollapse := funext topProfCollapse_s1Collapse4
        rw [h1, map_add, map_mul, map_mul, rename_liftVar, rename_liftVar,
          show topProfCollapse x2S1 = w2Sub 0 1 (by decide) by decide,
          rename_rename, rename_rename, htp_s1]
        exact h.topProf_phi_zero
      exact (mul_eq_zero.mp hmul).resolve_left hhS_tp
    have hγ_sub : ∀ u ∈ γ.vars,
        u ∉ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 0 3 (by decide)} : Finset NonTop4) ∧
        s1Collapse4 u = u := by
      classical
      intro u hu
      have hmem_s1 : s1Collapse4 u = u := by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | hβ'
          · rw [Finset.mem_singleton.mp (vars_liftVar_subset x2S1 q hq')]; decide
          · have h3 : u ∈ (rename s1Collapse4 (topBSub Q)).vars := by
              by_contra hnot; exact notMem_vars_of_dvd hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ hnot hβ'
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topBSub Q) h3)
            exact (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hα'
          · rw [Finset.mem_singleton.mp (vars_liftVar_subset x2S1 p hp')]; decide
          · have h3 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
              by_contra hnot; exact notMem_vars_of_dvd h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ hnot hα'
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h3)
            exact (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x
      have hnot4 (v : NonTop4) (hv_ne : v ≠ x2S1) (hvα : v ∉ α.vars) (hvβ : v ∉ β.vars) : v ∉ γ.vars := fun hm ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | hβ'
          · exact notMem_vars_liftVar_of_ne hv_ne q hq'
          · exact hvβ hβ'
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hα'
          · exact notMem_vars_liftVar_of_ne hv_ne p hp'
          · exact hvα hα'
      refine ⟨?_, hmem_s1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e ↦ hnot4 _ (by decide) hw0.1 hw0.2 (e ▸ hu),
        fun e ↦ hnot4 _ (by decide) hw01.1 hw01.2 (e ▸ hu),
        fun e ↦ hnot4 _ (by decide) hw02.1 hw02.2 (e ▸ hu),
        fun e ↦ hnot4 _ (by decide) hw03.1 hw03.2 (e ▸ hu)⟩
    let S := {u : NonTop4 // u ∈ γ.vars}
    obtain ⟨γ', hγ'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := γ)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinj : Injective (fun u : S ↦ topProfCollapse u.1) := fun a b hab ↦ by
      dsimp only at hab
      apply Subtype.ext
      rw [← invTopProf_s1_left_M a.1 (by simpa using (hγ_sub a.1 a.2).1) (hγ_sub a.1 a.2).2,
        ← invTopProf_s1_left_M b.1 (by simpa using (hγ_sub b.1 b.2).1) (hγ_sub b.1 b.2).2, hab]
    rw [← hγ', rename_rename] at hγ_topProf
    exact hγ_ne (by rw [← hγ', rename_injective _ hinj (hγ_topProf.trans (map_zero _).symm), map_zero])
  -- Step 1.3b: `W_{y₂}|_{S₁^{(0)}} = 0` (via `U₂'`/`bL0U2` or `U₃'`/`bL0U3`).
  have hWy2 : rename s1Collapse4 (wronskianSub Q (w3Sub 2)) = 0 := by
    by_contra hne
    rcases hW_alive4 with hWw0 | hWw02 | hWw03 | hWw01
    · exact step12_13_kill_of_three_slots_M h hWy0 2 (by decide) bL0U2 (by decide) (by decide) (by decide)
        (lowerA4_zero_ne_of_wLow_fac_M h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w1Init 0)
        (w3Sub 2) (w3Sub 2) (w1Sub 0)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) hne hne hWw0
    · exact step12_13_kill_of_three_slots_M h hWy0 2 (by decide) bL0U2 (by decide) (by decide) (by decide)
        (lowerA4_zero_ne_of_wLow_fac_M h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w2Init 0 3 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 2 (by decide))
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) hne hne hWw02
    · exact step12_13_kill_of_three_slots_M h hWy0 2 (by decide) bL0U2 (by decide) (by decide) (by decide)
        (lowerA4_zero_ne_of_wLow_fac_M h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w2Init 0 4 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 3 (by decide))
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) hne hne hWw03
    · exact step12_13_kill_of_three_slots_M h hWy0 3 (by decide) bL0U3 (by decide) (by decide) (by decide)
        (lowerA4_zero_ne_of_wLow_fac_M h bL0U3 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 1 3 (by decide)) (edgeY5 2 3 (by decide)) (w2Init 0 1 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 1 (by decide))
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) hne hne hWw01
  -- Step 1.4: `W_{y₁} = W_{y₂} = W_{y₃} = 0` on `S₁^{(0)}`!
  have hy1_ab := hnot_vars_of_wron0 (by decide) hWy1
  have hy2_ab := hnot_vars_of_wron0 (by decide) hWy2
  have hy3_ab := hnot_vars_of_wron0 (by decide) hWy3
  have hwLow_hS : rename wLowCollapse hS ≠ 0 := fun h0 ↦ h.wLowA_ne (by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hAeq, map_mul, h0, zero_mul])
  have hwLow_α : rename wLowCollapse α ≠ 0 := fun h0 ↦ h.wLowA_ne (by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hAeq, map_mul, h0, mul_zero])
  have hwLow_γ : rename wLowCollapse γ = 0 := by
    have h1 : rename wLowCollapse (hS * γ) = 0 := by
      have hmul : hS * γ = liftVar x2S1 q * rename s1Collapse4 (topBSub Q) +
          liftVar x2S1 p * rename s1Collapse4 (topASub Q) := by
        dsimp only [γ]; rw [hAeq, hBeq]; ring
      have hw_s1 : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rw [hmul, map_add, map_mul, map_mul, rename_liftVar, rename_liftVar,
        show wLowCollapse x2S1 = 2 by decide, rename_rename, rename_rename, hw_s1]
      exact h.wLow_phi_zero
    rw [map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwLow_hS
  have hwLow_pd_γ_of {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) (hv_ne : v ≠ x2S1)
      (hpd_v : ∀ x₀ x₁ x₂ x₃ : K,
        q.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv v (topBSub Q)) +
          p.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv v (topASub Q)) = 0) :
      rename wLowCollapse (pderiv v γ) = 0 := by
    have h1 : rename wLowCollapse (pderiv v (hS * γ)) = 0 := by
      have hmul : hS * γ = liftVar x2S1 q * rename s1Collapse4 (topBSub Q) +
          liftVar x2S1 p * rename s1Collapse4 (topASub Q) := by
        dsimp only [γ]; rw [hAeq, hBeq]; ring
      have hw_s1 : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rw [hmul, map_add, Derivation.leibniz, Derivation.leibniz,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_liftVar_of_ne hv_ne q),
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_liftVar_of_ne hv_ne p)]
      simp only [smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
      rw [hpd_s1 hcv, hpd_s1 hcv, map_add, map_mul, map_mul, rename_liftVar, rename_liftVar,
        show wLowCollapse x2S1 = 2 by decide, rename_rename, rename_rename, hw_s1]
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
      have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, hx,
        eval_rename_wLowCollapse, eval_rename_wLowCollapse]
      exact hpd_v (x 0) (x 1) (x 2) (x 3)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hwLow_γ,
      zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwLow_hS
  have hdeg_γ_of {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) (hv_ne : v ≠ x2S1) :
      γ.degreeOf v ≤ 1 := by
    have hdegα : α.degreeOf v ≤ 1 :=
      (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).1
    have hdegβ : β.degreeOf v ≤ 1 :=
      (degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).2
    refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
        rw [notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_liftVar_of_ne hv_ne q), zero_add]; exact hdegβ)
    · exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
        rw [notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_liftVar_of_ne hv_ne p), zero_add]; exact hdegα)
  have hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u := by
    intro u hu
    have h1 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
      by_contra hnot; exact notMem_vars_of_dvd h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ hnot hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h1)
    refine ⟨?_, (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e ↦ hy1_ab.1 (e ▸ hu), fun e ↦ hy2_ab.1 (e ▸ hu), fun e ↦ hy3_ab.1 (e ▸ hu)⟩
  have hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u := by
    intro u hu
    have h1 : u ∈ (rename s1Collapse4 (topBSub Q)).vars := by
      by_contra hnot; exact notMem_vars_of_dvd hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ hnot hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topBSub Q) h1)
    refine ⟨?_, (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e ↦ hy1_ab.2 (e ▸ hu), fun e ↦ hy2_ab.2 (e ▸ hu), fun e ↦ hy3_ab.2 (e ▸ hu)⟩
  have hγ_sub : ∀ u ∈ γ.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u := by
    classical
    intro u hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | hβ'
      · rw [Finset.mem_singleton.mp (vars_liftVar_subset x2S1 q hq')]; decide
      · exact hβ_sub u hβ'
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hα'
      · rw [Finset.mem_singleton.mp (vars_liftVar_subset x2S1 p hp')]; decide
      · exact hα_sub u hα'
  -- Since `W_{y₀}|_{S₁^{(0)}} ≠ 0`, `hS` is `y₀`-free AND one of `q(x₁) α₀ + p(x₁) α₁` or `q(x₁) β₀ + p(x₁) β₁` is nonzero!
  have hhS_not_y0 : w3Sub 0 ∉ hS.vars := by
    have hα_y0_or_β_y0 : w3Sub 0 ∈ α.vars ∨ w3Sub 0 ∈ β.vars := by
      by_contra hboth; push Not at hboth
      exact hWy0 (by
        rw [hW_ab (by decide), MvPolynomial.pderiv_eq_zero_of_notMem_vars hboth.1,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hboth.2]; ring)
    intro hm
    have hhS_pos : 0 < hS.degreeOf (w3Sub 0) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hm)
    rcases hα_y0_or_β_y0 with hαm | hβm
    · have h1 := (hdeg_s1 (by decide : ∀ y, s1Collapse4 y = w3Sub 0 ↔ y = w3Sub 0)).1
      rw [hAeq, MvPolynomial.degreeOf_mul_eq hhS hα] at h1
      have hα_pos : 0 < α.degreeOf (w3Sub 0) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hαm)
      omega
    · have h1 := (hdeg_s1 (by decide : ∀ y, s1Collapse4 y = w3Sub 0 ↔ y = w3Sub 0)).2
      rw [hBeq, MvPolynomial.degreeOf_mul_eq hhS hβ_ne] at h1
      have hβ_pos : 0 < β.degreeOf (w3Sub 0) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hβm)
      omega
  have hhS_deg (j : Fin 4) : hS.degreeOf (w3Sub j) ≤ 1 :=
    (degreeOf_dvd_le h.s1A_ne ⟨α, hAeq⟩ _).trans
      (hdeg_s1 (by revert j; decide)).1
  exact ⟨hS, α, β, hhS, hα, hβ_ne, hAeq, hBeq, hcop,
    hα_sub, hβ_sub, hhS_not_y0, hhS_deg, hwLow_hS, hwLow_α⟩

private theorem eval_extTop4_eq_M [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hupd : extTop4 g t = update (extTop4 g 0) top4V t := by
    funext v; unfold extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [hupd, eval_update_linear (hMA top4V), eval_evalZeroVar, eval_topBSub_eq_eval_killVarBT,
    eval_killVarBT, eval_topASub_eq_eval_pderiv]

private theorem eval_pderiv_extTop4_M [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : NonTop4) (g : NonTop4 → K) (t : K) :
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
  rw [hupd 1, eval_extTop4_eq_M hMA] at hQ1
  rw [hupd 0, eval_extTop4_eq_M hMA] at hQ0
  have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
  have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
  have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
  have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

/-- A dead distinguished lag kills all four uncollapsed slice derivatives. -/
theorem dead_slice_wronskians [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    (hdead : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub Q (w1Sub 0)) = 0 ∧
    rename s1Collapse4 (wronskianSub Q (w2Sub 0 1 (by decide))) = 0 ∧
    rename s1Collapse4 (wronskianSub Q (w2Sub 0 2 (by decide))) = 0 ∧
    rename s1Collapse4 (wronskianSub Q (w2Sub 0 3 (by decide))) = 0 := by
  obtain ⟨-, hu, h01, h02, h03, -⟩ := s1AllDead_of_dead_y0 h.cand hdead
  exact ⟨hu, h01, h02, h03⟩

/-- A dead uncollapsed slice Wronskian kills the corresponding global cleared derivative. -/
theorem clearedGradX_eq_zero_of_dead_slice [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K} (h : MasterMCore Q p q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (v : NonTop4)
    (hdead : rename s1Collapse4 (wronskianSub Q v) = 0) :
    clearedGradX Q v.1 = 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (mul_ne_zero hα4 h.wLowA_ne) fun x hx ↦ ?_
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by
    funext i; fin_cases i <;> rfl
  rw [map_mul, eval_rename, hmid] at hx
  obtain ⟨hαx, hAx⟩ := mul_ne_zero_iff.mp hx
  have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hxvec, eval_rename_wLowCollapse] at hAx
  let g := wLowNonTop (x 0) (x 1) (x 2) (x 3)
  have hprof : splitProfX Q x = extTop4 g (x4Val Q x) := by
    funext w
    rw [splitProfX_eq_weightFin5]
    unfold extTop4 g wLowNonTop wLowCollapse
    fin_cases w <;> rfl
  have hw : eval g (wronskianSub Q v) = 0 := by
    have he := congrArg (eval ![x 0, x 1, x 2, x 3])
      (congrArg (rename wLowCollapse) hdead)
    have hcomp : wLowCollapse ∘ s1Collapse4 = wLowCollapse :=
      funext wLowCollapse_comp_s1Collapse4
    rw [map_zero, map_zero, rename_rename, hcomp, eval_rename_wLowCollapse] at he
    exact he
  rw [wronskianSub, map_sub, map_mul, map_mul] at hw
  have hroot := eval_splitProfX_eq_zero h.cand.multiAffine hΔ hαx
  rw [hprof, eval_extTop4_eq_M h.cand.multiAffine] at hroot
  have hpd : eval g (topASub Q) *
      (eval g (pderiv v (topBSub Q)) +
        x4Val Q x * eval g (pderiv v (topASub Q))) = 0 := by
    linear_combination eval g (pderiv v (topASub Q)) * hroot - hw
  have hp0 := (mul_eq_zero.mp hpd).resolve_left hAx
  rw [eval_clearedGradX Q v.1 x hαx, hprof,
    eval_pderiv_extTop4_M h.cand.multiAffine, hp0, mul_zero]

/-- In the dead case, the entry used as the global normalizing parameter is zero. -/
theorem dead_a01_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hdead : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0) :
    clearedGradX Q (w2V 5) = 0 := by
  have hv : (w2Sub 0 1 (by decide)).1 = w2V 5 := by decide
  rw [← hv]
  exact clearedGradX_eq_zero_of_dead_slice h hα hΔ (w2Sub 0 1 (by decide))
    (dead_slice_wronskians h hdead).2.1

/-- The global zero-P branch checks both separate clauses of Master M. -/
theorem false_of_global_P_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (htopB : ∀ x₀ x₁ x₂ x₃ : K, ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        x4Val Q ![x₀, x₁, x₂, x₃] *
          eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0)
    (h01 : clearedGradX Q (w2V 5) = 0)
    (h03 : clearedGradX Q (w2V 3) = 0) : False :=
  false_of_singData_masterM_of_wronskian2 h
    (wronskian2_eq_zero_of_all_clearedGradX_lagW3_eq_zero h hw3)
    htopB (Or.inl h01) (fun _ ↦ Or.inr h03)

private theorem wLowA_ne_of_allDegAlpha_ne_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) :
    rename wLowCollapse (topASub Q) ≠ 0 := by
  intro h0
  apply hα
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
  have h1 (a : K) : eval (wLowNonTop a (m 0) (m 1) (m 2)) (topASub Q) = 0 := by
    have := congrArg (MvPolynomial.eval ![a, m 0, m 1, m 2]) h0
    rwa [map_zero, eval_rename_wLowCollapse] at this
  have hlay (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly Q) =
        eval (wLowNonTop a (m 0) (m 1) (m 2)) (topBSub Q) +
          b * eval (wLowNonTop a (m 0) (m 1) (m 2)) (topASub Q) := by
    rw [eval_layerPoly]
    have harg : (fun v : Vertex 4 ↦ (![a, m 0, m 1, m 2, b] : Fin 5 → K) (weightFin5 v)) =
        extTop4 (wLowNonTop a (m 0) (m 1) (m 2)) b := by
      funext v; unfold extTop4 wLowNonTop wLowCollapse; fin_cases v <;> rfl
    rw [harg, eval_extTop4_eq_M hMA]
  have hdec (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly Q) =
        eval m (allDegAlpha Q) * a * b + eval m (allDegBeta Q) * a +
        eval m (allDegGamma Q) * b + eval m (allDegDelta Q) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    have hm : ((![a, m 0, m 1, m 2, b] : Fin 5 → K) ∘ midToFin5) = m := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]
    rfl
  have e00 := (hlay 0 0).symm.trans (hdec 0 0)
  have e01 := (hlay 0 1).symm.trans (hdec 0 1)
  have e10 := (hlay 1 0).symm.trans (hdec 1 0)
  have e11 := (hlay 1 1).symm.trans (hdec 1 1)
  rw [h1 0] at e00 e01
  rw [h1 1] at e10 e11
  linear_combination -(e11 - e10 - e01 + e00)

private theorem topB_phi_zero_of_x4Val_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) {p q : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      q.eval (m 1) * eval m (allDegBeta Q) + p.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (htopB_phi : ∀ x₀ x₁ x₂ x₃ : K, ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        x4Val Q ![x₀, x₁, x₂, x₃] * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      q.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        p.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0 := by
  let emb : Fin 3 → NonTop4 := ![w1Sub 0, w2Sub 0 1 (by decide), w1Sub 1]
  have hemb_inj : Injective emb := by decide
  have hα_ext : rename emb (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective emb hemb_inj (h0.trans (map_zero _).symm))
  have htopProf_eq (g : NonTop4 → K) :
      extTop4 (g ∘ topProfCollapse) 0 =
        topProfile (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
          ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] 0 := by
    funext v; unfold extTop4 topProfCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv, Function.comp_apply]
      have hcases : ∀ u : NonTop4,
          (if Cube.weight u.1 = 1 then w1Sub 0 else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide) else u) =
          (if Cube.weight u.1 = 0 then bSub else if Cube.weight u.1 = 1 then w1Sub 0
           else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
           else ![w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3] (GlobalO1LevelIdeal.lagW3Idx u.1)) := by decide
      have hu := hcases ⟨v, hv⟩
      dsimp only at hu; rw [hu]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      by_cases h0 : Cube.weight v = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v = 1
        · simp [h1]
        · by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · have h3 : Cube.weight v = 3 := by omega
            simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
            generalize GlobalO1LevelIdeal.lagW3Idx v = idx; fin_cases idx <;> rfl
  have hpoly0 : liftVar (w2Sub 0 1 (by decide)) q * rename topProfCollapse (topBSub Q) +
      liftVar (w2Sub 0 1 (by decide)) p * rename topProfCollapse (topASub Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_ext fun g hg ↦ ?_
    rw [eval_rename] at hg
    have hg_eq : g ∘ emb = ![g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)] := by
      funext i; fin_cases i <;> rfl
    rw [hg_eq] at hg
    have htp := htopB_phi (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide))) (g (w1Sub 1))
      ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] hg
    have hqx4 : q.eval (g (w2Sub 0 1 (by decide))) *
        x4Val Q ![g bSub, g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)] =
        p.eval (g (w2Sub 0 1 (by decide))) := by
      have hr := hrel ![g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)]
      have hmid : midTriple ![g bSub, g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)] =
          ![g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)] := by
        funext i; fin_cases i <;> rfl
      have h1 : (![g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w1Sub 1)] : Fin 3 → K) 1 =
          g (w2Sub 0 1 (by decide)) := rfl
      rw [h1] at hr
      unfold x4Val; rw [hmid]; field_simp [hg]; linear_combination -hr
    rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, eval_rename, eval_rename,
      eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, htopProf_eq g]
    linear_combination q.eval (g (w2Sub 0 1 (by decide))) * htp -
      eval (topProfile (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] 0) (pderiv top4V Q) * hqx4
  intro x₀ x₁ x₂ y
  let g : NonTop4 → K := fun u ↦
    if u = bSub then x₀
    else if u = w1Sub 0 then x₁
    else if u = w2Sub 0 1 (by decide) then x₂
    else if u = w3Sub 0 then y 0
    else if u = w3Sub 1 then y 1
    else if u = w3Sub 2 then y 2
    else if u = w3Sub 3 then y 3
    else 0
  have he := congrArg (MvPolynomial.eval g) hpoly0
  rw [map_zero, map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, eval_rename, eval_rename,
    eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, htopProf_eq g] at he
  have hgb : g bSub = x₀ := by simp [g]
  have hg1 : g (w1Sub 0) = x₁ := by simp [g, show w1Sub 0 ≠ bSub by decide]
  have hg2 : g (w2Sub 0 1 (by decide)) = x₂ := by
    simp [g, show w2Sub 0 1 (by decide) ≠ bSub by decide, show w2Sub 0 1 (by decide) ≠ w1Sub 0 by decide]
  have hgy : ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] = y := by
    funext i; fin_cases i <;>
      simp [g, show w3Sub 0 ≠ bSub by decide, show w3Sub 0 ≠ w1Sub 0 by decide,
        show w3Sub 0 ≠ w2Sub 0 1 (by decide) by decide,
        show w3Sub 1 ≠ bSub by decide, show w3Sub 1 ≠ w1Sub 0 by decide,
        show w3Sub 1 ≠ w2Sub 0 1 (by decide) by decide, show w3Sub 1 ≠ w3Sub 0 by decide,
        show w3Sub 2 ≠ bSub by decide, show w3Sub 2 ≠ w1Sub 0 by decide,
        show w3Sub 2 ≠ w2Sub 0 1 (by decide) by decide, show w3Sub 2 ≠ w3Sub 0 by decide,
        show w3Sub 2 ≠ w3Sub 1 by decide,
        show w3Sub 3 ≠ bSub by decide, show w3Sub 3 ≠ w1Sub 0 by decide,
        show w3Sub 3 ≠ w2Sub 0 1 (by decide) by decide, show w3Sub 3 ≠ w3Sub 0 by decide,
        show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
  rwa [hgb, hg1, hg2, hgy] at he

private theorem topB_phi_zero_revDirPoly_M {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K}
    (htp : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      q.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        p.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      q.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V (revDirPoly Q)) +
        p.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V (revDirPoly Q)) = 0 := by
  intro x₀ x₁ x₂ y
  have htop_rev : revVertex top4V = top4V := by decide
  have hprof_rev : topProfile x₀ x₁ x₂ y 0 ∘ revVertex = topProfile x₀ x₁ x₂ (fun i ↦ y i.rev) 0 := by
    funext v; dsimp only [Function.comp_apply, topProfile]
    have hwt : Cube.weight (revVertex v) = Cube.weight v :=
      (show ∀ w : Vertex 4, Cube.weight (revVertex w) = Cube.weight w by decide) v
    rw [hwt]
    by_cases h0 : Cube.weight v = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v = 1
      · simp [h1]
      · by_cases h2 : Cube.weight v = 2
        · simp [h2]
        · by_cases h3 : Cube.weight v = 3
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have hidx : GlobalO1LevelIdeal.lagW3Idx (revVertex v) = (GlobalO1LevelIdeal.lagW3Idx v).rev :=
              (show ∀ w : Vertex 4, Cube.weight w = 3 →
                GlobalO1LevelIdeal.lagW3Idx (revVertex w) = (GlobalO1LevelIdeal.lagW3Idx w).rev by decide) v h3
            rw [hidx]
          · simp [h0, h1, h2, h3]
  have hpd_rev : eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V (revDirPoly Q)) =
      eval (topProfile x₀ x₁ x₂ (fun i ↦ y i.rev) 0) (pderiv top4V Q) := by
    rw [pderiv_revDirPoly, htop_rev, revDirPoly, eval_rename, hprof_rev]
  have hkb_rev : eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V (revDirPoly Q)) =
      eval (topProfile x₀ x₁ x₂ (fun i ↦ y i.rev) 0) (killVarBT top4V Q) := by
    rw [eval_killVarBT, eval_killVarBT, revDirPoly, eval_rename]
    refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hv : v = top4V
    · subst hv; rw [htop_rev, update_self, update_self]
    · have hvr : revVertex v ≠ top4V := fun h0 ↦ hv (by
        have := congrArg revVertex h0; rwa [revVertex_involutive, htop_rev] at this)
      rw [update_of_ne hvr, update_of_ne hv]
      exact congrFun hprof_rev v
  rw [hkb_rev, hpd_rev]
  exact htp x₀ x₁ x₂ (fun i ↦ y i.rev)

/-- Vanishing of the top-profile pencil, with its lower regularity guard explicit. -/
def KleinZero (Q : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ x₀ x₁ x₂ x₃ : K, ∀ y : Fin 4 → K,
    eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
    eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
      x4Val Q ![x₀, x₁, x₂, x₃] *
        eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0

/-- The zero top pencil and zero lag gradients supply the core without a weight-two hypothesis. -/
theorem exists_masterMCore [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) (hK : KleinZero Q) :
    ∃ p q : Polynomial K, MasterMCore Q p q ∧
      ∀ m : Fin 3 → K,
        q.eval (m 1) * eval m (allDegBeta Q) +
          p.eval (m 1) * eval m (allDegAlpha Q) = 0 := by
  obtain ⟨p, q, hq, hcop, hrel⟩ := exists_coprime_rat_phi_of_wronskian0_wronskian2
    h.hα h.hW0 (wronskian2_eq_zero_of_all_clearedGradX_lagW3_eq_zero h hw3)
  have hc := (allDegCandidate_of_isBHCCPoly h.hQ).1
  exact ⟨p, q, ⟨hc, hq, hcop, wLowA_ne_of_allDegAlpha_ne_M hc.multiAffine h.hα,
    topB_phi_zero_of_x4Val_M h.hα hrel hK⟩, hrel⟩

/-- Direction reversal transports all five core fields. -/
theorem MasterMCore.revDirPoly [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMCore Q p q) (hs : SingData Q) : MasterMCore (revDirPoly Q) p q := by
  have hr := singData_revDirPoly hs
  have hc := (allDegCandidate_of_isBHCCPoly hr.hQ).1
  exact ⟨hc, h.hq_ne, h.hcop_pq, wLowA_ne_of_allDegAlpha_ne_M hc.multiAffine hr.hα,
    topB_phi_zero_revDirPoly_M h.topB_phi_zero⟩

/-- The mirror collapse, expressed through the licensed direction-reversal transport. -/
theorem collapse_reversed [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMCore Q p q) (hs : SingData Q)
    (hWy0 : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename bL0Collapse (clearedUpperEval (revDirPoly Q) k (topASub (revDirPoly Q))) = 0 ∧
      rename bL0Collapse (clearedUpperEval (revDirPoly Q) k (topBSub (revDirPoly Q))) = 0 :=
  collapse_bL0 (h.revDirPoly hs) hWy0 k hk

#print axioms exists_masterMCore
#print axioms MasterMCore.revDirPoly
#print axioms collapse_reversed

#print axioms MasterMCore.s1A_ne
#print axioms MasterMCore.wLow_phi_zero
#print axioms MasterMCore.topProf_phi_zero
#print axioms collapse_bL0
#print axioms exists_alive_factorization
#print axioms dead_slice_wronskians
#print axioms clearedGradX_eq_zero_of_dead_slice
#print axioms dead_a01_zero
#print axioms false_of_global_P_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
