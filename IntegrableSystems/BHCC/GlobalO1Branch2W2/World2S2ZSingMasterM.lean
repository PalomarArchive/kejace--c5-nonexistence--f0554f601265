/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part4b
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2SubcaseIIKill
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepRank2AllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# World II, Subcase S2, `Sing`: Master Theorem M — Universal `topB_φ = 0` Kill (`World2S2ZSingMasterM`)

Pure-kernel Lean 4 formalization of **Master Theorem M** (Section 3 of
`docs/conjectures/o1-s2z-sing-complete-proof.md`, Round 4), proving **unconditionally**
(`#print axioms false_of_singData_masterM` = `[propext, Classical.choice, Quot.sound]`,
ZERO external `(Ext-1)`/`(Ext-2)` axioms, ZERO `sorry`/`admit`/`native_decide`):

If `Q` satisfies `SingData Q` over an algebraically closed field `K` of characteristic `0` with:
1. `∑ q : Fin 4, eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0` (equivalently `wronskian2 Q = 0`,
   so `φ_Q = φ_Q(x₂)` depends solely on `x₂`; does **NOT** require `g^Q = 0`!),
2. `topB_φ(Q) = 0` (`B(topProfile x₀ x₁ x₂ y) + φ_Q(x₂) A(topProfile x₀ x₁ x₂ y) = 0`), and
3. Single-`W₂`-Zero: `clearedGradX Q (w2V 5) = 0 ∨ clearedGradX Q (w2V 3) = 0` (`w₀₁ = 0 ∨ w₀₃ = 0`),
   plus `wronskian1 Q = 0 → clearedGradX Q (w2V 0) = 0 ∨ clearedGradX Q (w2V 3) = 0`
   (`w₂₃ = 0 ∨ w₀₃ = 0` when `φ_Q` is constant),
then **`False`**!

## Proof Architecture
- **Section 1 (`MasterMHyp`):** Rational `φ(x₂) = p(x₂)/q(x₂)` hypothesis bundle (arbitrary char `[Infinite K]`).
- **Section 2 (Step 1 — `W_{y₀}|_{S₁^{(0)}} = 0`):**
  - Step 1.1 (`bL0Collapse`): kills `A(U_k')` and `B(U_k')` for `k ∈ {1, 2, 3, 4}` via `z₀ = p(x₂)/q(x₂)`.
  - Steps 1.2–1.3 (`bL0U1`, `bL0U4`, `bL0U2`, `bL0U3`): eliminates `W_{y₁}, W_{y₃}, W_{y₂} ≠ 0` on `S₁^{(0)}`
    using `φ (upperInitMap r (w1Sub 1)) = w2Init 1 2` (`r ∈ {1,2,3,4}`).
  - Step 1.4 (`m1Collapse`, `m2Collapse`): eliminates `W_{y₁} = W_{y₂} = W_{y₃} = 0` on `S₁^{(0)}`
    using Single-`W₂`-Zero on `γ := q(x₂) β + p(x₂) α` + `eq_zero_of_diag_23_and_12`.
- **Section 3 (Step 2 — Both `φ_Q` Branches):**
  - Branch 2A (non-constant `φ_Q(x₂)`): discharged directly by `LeafBetaH2SubcaseIIKill.classAnc_false_of_allDegCandidate`.
  - Branch 2B (constant `φ_Q = φ₀`): translates `Q' := commonTranslate φ₀ Q` into `TopB0Hyp Q'` and
    discharges directly by `World2S2JcTopB0Part4b.false_of_topB0Hyp`.
- **Section 4 (`SingData Q` Bridges & Top-Level Master Theorem M):**
  - `wronskian2_eq_zero_of_sum_clearedGradX_lagW3_eq_zero`
  - `exists_coprime_rat_phi_of_wronskian0_wronskian2`
  - `wLow_pd_zero_of_singData_clearedGradX_eq_zero`
  - `false_of_singData_masterM_of_wronskian2` & `false_of_singData_masterM`.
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

section MasterM

variable {K : Type*} [Field K]

/-! ## Section 1. `MasterMHyp` and `bL0` Rational-`φ` Identities -/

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

/-- **Core Hypothesis Bundle for Master Theorem M Step 1 (arbitrary characteristic `[Infinite K]`):**
bundles `AllDegCandidate Q`, coprime univariate `p, q : Polynomial K` (`q ≠ 0`), `A(W_low) ≠ 0`,
`q(x₂) B(topProfile) + p(x₂) A(topProfile) = 0`, and first-order vanishing along `W_low` in at least
one of `w₀₁ = w2Sub 0 1` or `w₀₃ = w2Sub 0 3`. -/
structure MasterMHyp (Q : MvPolynomial (Vertex 4) K) (p q : Polynomial K) : Prop where
  cand : AllDegCandidate Q
  hq_ne : q ≠ 0
  hcop_pq : ∀ r : Polynomial K, r ∣ p → r ∣ q → IsUnit r
  wLowA_ne : rename wLowCollapse (topASub Q) ≠ 0
  topB_phi_zero : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
    q.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
      p.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0
  wLow_pd_zero :
    (∀ x₀ x₁ x₂ x₃ : K,
      q.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w2Sub 0 1 (by decide)) (topBSub Q)) +
        p.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w2Sub 0 1 (by decide)) (topASub Q)) = 0) ∨
    (∀ x₀ x₁ x₂ x₃ : K,
      q.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w2Sub 0 3 (by decide)) (topBSub Q)) +
        p.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w2Sub 0 3 (by decide)) (topASub Q)) = 0)

theorem MasterMHyp.s1A_ne {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMHyp Q p q) : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ h.wLowA_ne <| by
  have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
    funext fun v ↦ (wLowCollapse_comp_s1Collapse4 v).symm
  rw [hc, ← rename_rename, h0, map_zero]

theorem MasterMHyp.wLow_phi_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMHyp Q p q) :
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

theorem MasterMHyp.topProf_phi_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (h : MasterMHyp Q p q) :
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
    {p q : Polynomial K} (h : MasterMHyp Q p q) :
    rename bL0Collapse (lowerA4 (polyFn Q) 0) ≠ 0 := by
  rw [rename_lowerA4_eq h.cand.multiAffine]
  refine lower_rename_ne_zero_of_fac bL0_lower0_eq_M (lowerInitSub_injective 0) ?_
  intro h0; apply h.wLowA_ne
  have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse :=
    funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
  rw [hc, ← rename_rename, h0, map_zero]

private theorem bL0_lower0_phi_zero_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMHyp Q p q) :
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
    {p q : Polynomial K} (h : MasterMHyp Q p q)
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

/-! ## Section 2. Step 1 — Unconditional Proof of `W_{y₀}|_{S₁^{(0)}} = 0` under `MasterMHyp` -/

set_option maxHeartbeats 800000 in
/-- **Step 1.1 (Rational-`φ`):** If `W_{y₀}|_{S₁^{(0)}} ≠ 0`, then on `bL0Collapse` both
`A(U_k')` and `B(U_k')` vanish identically for every `k ∈ {1, 2, 3, 4}`. -/
private theorem step11_bL0_clearedUpper_eq_zero_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMHyp Q p q)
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
    {p q : Polynomial K} (h : MasterMHyp Q p q)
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
  obtain ⟨hUA, hUB⟩ := step11_bL0_clearedUpper_eq_zero_M h hWy0 r hr
  exact hWy0 (wronskianSub_y0_s1_eq_zero_of_rat_graph_vanish hMA h.hq_ne
    (hkillR (topASub Q) (degreeOf_topASub_le_one hMA) hUA)
    (hkillR (topBSub Q) (degreeOf_topBSub_le_one hMA) hUB))

private theorem lowerA4_zero_ne_of_wLow_fac_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMHyp Q p q) (φ : InitialVertex 4 → InitialVertex 4)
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
/-- **Step 1 of Master Theorem M (`W_{y₀}|_{S₁^{(0)}} = 0`, arbitrary characteristic `[Infinite K]`):**
Under `MasterMHyp Q p q`, the `y₀`-Wronskian vanishes identically on `S₁^{(0)}`. -/
theorem wronskianSub_y0_s1_eq_zero_of_masterMHyp [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMHyp Q p q) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := by
  by_contra hWy0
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
  have hdegα0 : α.degreeOf (w3Sub 0) ≤ 1 :=
    (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).1
  have hdegβ0 : β.degreeOf (w3Sub 0) ≤ 1 :=
    (degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).2
  let Qα : MvPolynomial NonTop4 K := liftVar (w1Sub 1) q * evalZeroVar (w3Sub 0) α + liftVar (w1Sub 1) p * pderiv (w3Sub 0) α
  let Qβ : MvPolynomial NonTop4 K := liftVar (w1Sub 1) q * evalZeroVar (w3Sub 0) β + liftVar (w1Sub 1) p * pderiv (w3Sub 0) β
  have hQα_or_Qβ : Qα ≠ 0 ∨ Qβ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hmul : liftVar (w1Sub 1) q * (pderiv (w3Sub 0) α * evalZeroVar (w3Sub 0) β -
        evalZeroVar (w3Sub 0) α * pderiv (w3Sub 0) β) = 0 := by
      dsimp only [Qα, Qβ] at hboth
      linear_combination pderiv (w3Sub 0) α * hboth.2 - pderiv (w3Sub 0) β * hboth.1
    have hw0 := (mul_eq_zero.mp hmul).resolve_left (liftVar_ne_zero (w1Sub 1) h.hq_ne)
    have halg : pderiv (w3Sub 0) α * β - α * pderiv (w3Sub 0) β =
        pderiv (w3Sub 0) α * evalZeroVar (w3Sub 0) β - evalZeroVar (w3Sub 0) α * pderiv (w3Sub 0) β := by
      linear_combination pderiv (w3Sub 0) α * eq_X_mul_pderiv_add_evalZeroVar hdegβ0 -
        pderiv (w3Sub 0) β * eq_X_mul_pderiv_add_evalZeroVar hdegα0
    exact hWy0 (by rw [hW_ab (by decide), halg, hw0, mul_zero])
  -- Helper: given a move `(r, m0, φ, dmap)` and a specialization `sub`, sweeping a single free variable `e`
  -- propagates `rename (update id e w_tgt ∘ sub) γ₁_L = 0` to `rename sub γ₁_L = 0`!
  have hmove_core (r m0 : Fin 5) (hr : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
      (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
      (hφ_x2 : φ (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide))
      (hφ_w1 : φ (upperInitMap r (w1Sub 1)) = w2Init 1 2 (by decide))
      (hφ_A0_ne : rename φ (lowerA4 (polyFn Q) 0) ≠ 0)
      (hφ_U_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
        φ ⟨Fin.insertNth r true u.1, hw⟩ = φ (upperInitMap r (s1Collapse4 u)))
      (hφ_U_inj : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
        s1Collapse4 u = u → s1Collapse4 v = v →
        φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
      (dmap : NonTop4 → NonTop4)
      (hdmap_idem : ∀ u : NonTop4, dmap (dmap u) = dmap u)
      (hdmap_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u →
        dmap u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap u) = dmap u)
      (hdmap_x2 : dmap x2S1 = x2S1)
      (hφ_agree : ∀ m : Fin 5, m ≠ 0 → m ≠ r → ∀ u : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        φ (lowerInitSub m u) = φ (lowerInitSub m0 (dmap (s1Collapse4 u))))
      (hφ_facS_m : ∀ m : Fin 5, m ≠ 0 → rename φ (lowerA4 (polyFn Q) m) ≠ 0) :
      let α₁_L := rename (φ ∘ lowerInitSub m0) (rename dmap α)
      let β₁_L := rename (φ ∘ lowerInitSub m0) (rename dmap β)
      let γ₁_L := rename (φ ∘ lowerInitSub m0) (rename dmap γ)
      ∃ H_tot : MvPolynomial (InitialVertex 4) K,
        (∀ sub : InitialVertex 4 → InitialVertex 4,
          (∀ m : Fin 5, ∀ u : NonTop4, Cube.weight (sub (φ (lowerInitSub m u))).1 = Cube.weight u.1) →
          (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → s1Collapse4 u = u → sub (φ (upperInitMap r u)) = φ (upperInitMap r u)) →
          sub (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide) →
          rename sub H_tot ≠ 0) ∧
        (∀ sub : InitialVertex 4 → InitialVertex 4, ∀ e w_tgt : InitialVertex 4,
          rename sub H_tot ≠ 0 →
          sub e = e → sub (φ (lowerInitSub m0 x2S1)) = φ (lowerInitSub m0 x2S1) →
          e ≠ φ (lowerInitSub m0 x2S1) →
          (∀ w, sub w ≠ e ∨ w = e) →
          (∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
            φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e) →
          rename (update id e w_tgt ∘ sub) γ₁_L = 0 →
          rename (update id e w_tgt ∘ sub) α₁_L ≠ 0 →
          rename sub γ₁_L = 0) := by
    classical
    intro α₁_L β₁_L γ₁_L
    let w3Diag : NonTop4 → NonTop4 := fun u ↦
      if u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 then w3Sub 0 else u
    have hzm_common (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0)
        (m : Fin 5) (hm0 : m ≠ 0) (hmr : m ≠ r) :
        lowerZ Q id (a ∘ φ) m = -eval a β₁_L / eval a α₁_L := by
      rw [lowerZ_id_eq hMA]
      have hcomp_s1 : a ∘ φ ∘ lowerInitSub m = (a ∘ φ ∘ lowerInitSub m) ∘ s1Collapse4 := by
        funext u; dsimp only [Function.comp_apply]
        have hs1w3 : ∀ i : Fin 4, s1Collapse4 (w3Sub i) = w3Sub i := by decide
        have h2 : s1Collapse4 (s1Collapse4 u) = s1Collapse4 u :=
          (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) u
        by_cases hw3 : u ∈ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
          rcases hw3 with rfl | rfl | rfl
          · rw [hs1w3 1]
          · rw [hs1w3 2]
          · rw [hs1w3 3]
        · rw [hφ_agree m hm0 hmr u hw3, hφ_agree m hm0 hmr (s1Collapse4 u) (by
            have : ∀ z : NonTop4, z ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
              s1Collapse4 z ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) := by decide
            exact this u hw3), h2]
      have hAs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) = eval (a ∘ φ ∘ lowerInitSub m) (hS * α) := by
        rw [← hAeq, eval_rename]; exact congrArg (fun f ↦ eval f (topASub Q)) hcomp_s1
      have hBs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) = eval (a ∘ φ ∘ lowerInitSub m) (hS * β) := by
        rw [← hBeq, eval_rename]; exact congrArg (fun f ↦ eval f (topBSub Q)) hcomp_s1
      have hAm_ne : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
        have := haA m; rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
      rw [hAs1_m, map_mul] at hAm_ne
      have hhS_m : eval (a ∘ φ ∘ lowerInitSub m) hS ≠ 0 := left_ne_zero_of_mul hAm_ne
      have hα_eq : eval (a ∘ φ ∘ lowerInitSub m) α = eval a α₁_L := by
        dsimp only [α₁_L]; rw [eval_rename, eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        obtain ⟨hn3, hs1⟩ := hα_sub u hu
        dsimp only [Function.comp_apply]; rw [hφ_agree m hm0 hmr u hn3, hs1]
      have hβ_eq : eval (a ∘ φ ∘ lowerInitSub m) β = eval a β₁_L := by
        dsimp only [β₁_L]; rw [eval_rename, eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        obtain ⟨hn3, hs1⟩ := hβ_sub u hu
        dsimp only [Function.comp_apply]; rw [hφ_agree m hm0 hmr u hn3, hs1]
      change -eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) / eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) = _
      rw [hAs1_m, hBs1_m, map_mul, map_mul, hα_eq, hβ_eq]
      field_simp [hhS_m]
    -- Choose `Q_nz ∈ {Qα, Qβ}` nonzero on `U_r'^{≤ 2}` and `G_hS` from `exists_slice_guard_ne_zero`!
    let Q_nz : MvPolynomial NonTop4 K := if Qα ≠ 0 then Qα else Qβ
    have hQ_nz_ne : Q_nz ≠ 0 := by dsimp only [Q_nz]; split_ifs with h1; exact h1; exact hQα_or_Qβ.resolve_left h1
    have hQ_nz_vars : ∀ u ∈ Q_nz.vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := by
      have hle2 : ∀ v : NonTop4, v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → v ≠ w3Sub 0 → Cube.weight v.1 ≤ 2 := by decide
      have hsub_one (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
          (hRdeg : R.degreeOf (w3Sub 0) ≤ 1) :
          ∀ u ∈ (liftVar (w1Sub 1) q * evalZeroVar (w3Sub 0) R + liftVar (w1Sub 1) p * pderiv (w3Sub 0) R).vars,
            Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := fun u hu ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | he0
          · rw [Finset.mem_singleton.mp (vars_liftVar_subset (w1Sub 1) q hq')]; decide
          · have hr' := hR u (vars_evalZeroVar_subset _ _ he0)
            exact ⟨hle2 u hr'.1 (fun e ↦ notMem_vars_evalZeroVar (w3Sub 0) R (e ▸ he0)), hr'.2⟩
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hp0
          · rw [Finset.mem_singleton.mp (vars_liftVar_subset (w1Sub 1) p hp')]; decide
          · have hr' := hR u (vars_pderiv_sub _ _ hp0)
            exact ⟨hle2 u hr'.1 (fun e ↦ notMem_vars_pderiv_of_degreeOf_le_one hRdeg (e ▸ hp0)), hr'.2⟩
      dsimp only [Q_nz]; split_ifs
      · exact hsub_one α hα_sub hdegα0
      · exact hsub_one β hβ_sub hdegβ0
    have hwLow_hS_diag : rename wLowCollapse (rename w3Diag hS) ≠ 0 := by
      rw [rename_rename]
      have hc : wLowCollapse ∘ w3Diag = wLowCollapse := by funext u; revert u; decide
      rw [hc]; exact hwLow_hS
    have hhS_diag_ne : rename w3Diag hS ≠ 0 := fun h0 ↦ hwLow_hS_diag (by rw [h0, map_zero])
    obtain ⟨G_hS, hGhS_ne, hGhS_not0, hGhS_sub, hGhS_slice⟩ :=
      exists_slice_guard_ne_zero (w3Sub 0) hhS_diag_ne
    have hGhS_vars : ∀ u ∈ G_hS.vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := by
      intro u hu
      have hu1 := hGhS_sub hu
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (vars_rename w3Diag hS hu1)
      have hne0 : u ≠ w3Sub 0 := fun e ↦ hGhS_not0 (e ▸ hu)
      have hx_not123 : ¬ (x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3) := fun h123 ↦
        hne0 (by rw [← hxu]; simp [w3Diag, h123])
      have hxu_eq : x = u := by rw [← hxu]; simp [w3Diag, hx_not123]
      subst hxu_eq
      have hx_s1 : x ∈ (rename s1Collapse4 (topASub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd h.s1A_ne ⟨α, hAeq⟩ hnot hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) hx_s1)
      refine ⟨?_, (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) y⟩
      have hcl : ∀ v : NonTop4, v ≠ w3Sub 0 → ¬ (v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) →
          Cube.weight v.1 ≤ 2 := by decide
      exact hcl (s1Collapse4 y) hne0 hx_not123
    have hGQ_ne : G_hS * Q_nz ≠ 0 := mul_ne_zero hGhS_ne hQ_nz_ne
    have hGQ_vars : ∀ u ∈ (G_hS * Q_nz).vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := fun u hu ↦
      (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu)).elim (hGhS_vars u) (hQ_nz_vars u)
    let G_U : MvPolynomial (InitialVertex 4) K := rename (φ ∘ upperInitMap r) (G_hS * Q_nz)
    have hGU_ne : G_U ≠ 0 := by
      intro h0; apply hGQ_ne
      let S := {u : NonTop4 // u ∈ (G_hS * Q_nz).vars}
      obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := G_hS * Q_nz)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinj : Injective (fun u : S ↦ φ (upperInitMap r u.1)) := fun a b hab ↦
        Subtype.ext (hφ_U_inj a.1 b.1 (hGQ_vars a.1 a.2).1 (hGQ_vars b.1 b.2).1
          (hGQ_vars a.1 a.2).2 (hGQ_vars b.1 b.2).2 hab)
      dsimp only [G_U] at h0; rw [← hP', rename_rename] at h0
      rw [← hP', rename_injective _ hinj (h0.trans (map_zero _).symm), map_zero]
    let H_tot : MvPolynomial (InitialVertex 4) K :=
      G_U * liftVar (w2Init 1 2 (by decide)) q * ∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)
    obtain ⟨hUA, hUB⟩ := step11_bL0_clearedUpper_eq_zero_M h hWy0 r hr
    have hroot_on_H (a : InitialData 4 K) (ha : eval a H_tot ≠ 0) :
        let z := -eval a β₁_L / eval a α₁_L
        (polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS)).eval z = 0 ∧
        polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
      dsimp only [H_tot] at ha
      rw [map_mul, map_mul, eval_liftVar, map_prod] at ha
      have haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have h2 := left_ne_zero_of_mul ha
      have hqx2 : q.eval (a (w2Init 1 2 (by decide))) ≠ 0 := right_ne_zero_of_mul h2
      have haGU : eval a G_U ≠ 0 := left_ne_zero_of_mul h2
      have hGQ_up : eval (upperProf Q (a ∘ φ) r) (G_hS * Q_nz) = eval a G_U := by
        dsimp only [G_U]; rw [eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        have hw := upperInitMap_weight_lt4 r u (hGQ_vars u hu).1
        dsimp only [Function.comp_apply, upperInitMap]
        rw [dite_eq_left hw, upperProf_of_lt Q (a ∘ φ) r u hw]; rfl
      rw [← hGQ_up, map_mul] at haGU
      have hp_ne : polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 :=
        hGhS_slice _ (left_ne_zero_of_mul haGU)
      refine ⟨?_, hp_ne⟩
      have hQ_up_ev : eval (upperProf Q (a ∘ φ) r) Q_nz ≠ 0 := right_ne_zero_of_mul haGU
      have hA_up0 : eval (upperProf Q (a ∘ φ) r) (topASub Q) = 0 := by
        have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
        have h0 := congrArg (MvPolynomial.eval a) (show rename φ (clearedUpperEval Q r (topASub Q)) = 0 by
          rw [hc, ← rename_rename, hUA, map_zero])
        rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topASub_le_one hMA) (a ∘ φ) (fun m _ ↦ haA m)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
      have hB_up0 : eval (upperProf Q (a ∘ φ) r) (topBSub Q) = 0 := by
        have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
        have h0 := congrArg (MvPolynomial.eval a) (show rename φ (clearedUpperEval Q r (topBSub Q)) = 0 by
          rw [hc, ← rename_rename, hUB, map_zero])
        rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topBSub_le_one hMA) (a ∘ φ) (fun m _ ↦ haA m)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
      have hup_s1 : upperProf Q (a ∘ φ) r ∘ s1Collapse4 = upperProf Q (a ∘ φ) r := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hle : Cube.weight u.1 ≤ 2
        · have hw1 := upperInitMap_weight_lt4 r u hle
          have hw2 := upperInitMap_weight_lt4 r (s1Collapse4 u)
            ((show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (s1Collapse4 v).1 ≤ 2 by decide) u hle)
          rw [upperProf_of_lt _ _ _ _ hw1, upperProf_of_lt _ _ _ _ hw2]
          dsimp only [Function.comp_apply]
          rw [hφ_U_le2 u hw1]; unfold upperInitMap; rw [dite_eq_left hw2]
        · have h3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by revert u hle; decide
          have hs1w3 : ∀ i : Fin 4, s1Collapse4 (w3Sub i) = w3Sub i := by decide
          rcases h3 with rfl | rfl | rfl | rfl <;> rw [hs1w3]
      have hA_fac : eval (upperProf Q (a ∘ φ) r) hS * eval (upperProf Q (a ∘ φ) r) α = 0 := by
        rw [← map_mul, ← hAeq, eval_rename, hup_s1]; exact hA_up0
      have hB_fac : eval (upperProf Q (a ∘ φ) r) hS * eval (upperProf Q (a ∘ φ) r) β = 0 := by
        rw [← map_mul, ← hBeq, eval_rename, hup_s1]; exact hB_up0
      have hz0_up : upperProf Q (a ∘ φ) r (w3Sub 0) =
          p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))) := by
        rw [← upSlot_zero_eq_w3Sub_0 r hr, upperProf_upSlot Q (a ∘ φ) hr.symm]
        exact phi_lowerZ0_eq h hφ_comp hφ_x2 a (haA 0) hqx2
      have hw1_up : upperProf Q (a ∘ φ) r (w1Sub 1) = a (w2Init 1 2 (by decide)) := by
        have hw := upperInitMap_weight_lt4 r (w1Sub 1) (by decide)
        rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
        have h1 : (⟨Fin.insertNth r true (w1Sub 1).1, hw⟩ : InitialVertex 4) = upperInitMap r (w1Sub 1) := by
          unfold upperInitMap; rw [dite_eq_left hw]
        rw [h1, hφ_w1]
      have hhS_up0 : eval (upperProf Q (a ∘ φ) r) hS = 0 := by
        have hev_lin (R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf (w3Sub 0) ≤ 1) :
            q.eval (a (w2Init 1 2 (by decide))) * eval (upperProf Q (a ∘ φ) r) R =
              eval (upperProf Q (a ∘ φ) r) (liftVar (w1Sub 1) q * evalZeroVar (w3Sub 0) R +
                liftVar (w1Sub 1) p * pderiv (w3Sub 0) R) := by
          have hlin := eval_update_linear hRdeg (upperProf Q (a ∘ φ) r) (upperProf Q (a ∘ φ) r (w3Sub 0))
          rw [update_eq_self, hz0_up] at hlin
          rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, hw1_up, hlin]
          field_simp [hqx2]
        dsimp only [Q_nz] at hQ_up_ev; split_ifs at hQ_up_ev
        · have hα_ne_up : eval (upperProf Q (a ∘ φ) r) α ≠ 0 := fun h0 ↦ hQ_up_ev (by
            have := hev_lin α hdegα0; rw [h0, mul_zero] at this; exact this.symm)
          exact (mul_eq_zero.mp hA_fac).resolve_right hα_ne_up
        · have hβ_ne_up : eval (upperProf Q (a ∘ φ) r) β ≠ 0 := fun h0 ↦ hQ_up_ev (by
            have := hev_lin β hdegβ0; rw [h0, mul_zero] at this; exact this.symm)
          exact (mul_eq_zero.mp hB_fac).resolve_right hβ_ne_up
      -- Rewrite `eval (upperProf Q (a ∘ φ) r) hS` via `rename w3Diag hS` at `z = -β₁_L / α₁_L`!
      rw [eval_polyInVar, eval_rename]
      have harg_hS : update (upperProf Q (a ∘ φ) r) (w3Sub 0) (-eval a β₁_L / eval a α₁_L) ∘ w3Diag =
          update (upperProf Q (a ∘ φ) r) (w3Sub 0) (-eval a β₁_L / eval a α₁_L) := by
        funext u; dsimp only [Function.comp_apply, w3Diag]
        by_cases h123 : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3
        · rw [if_pos h123, update_self]
          have hne0 : u ≠ w3Sub 0 := by rcases h123 with rfl | rfl | rfl <;> decide
          rw [update_of_ne hne0]
          have hnotlt : ¬ Cube.weight (Fin.insertNth r true u.1) < 4 := by
            have hwt : ∀ (m : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by decide
            rw [hwt]; rcases h123 with rfl | rfl | rfl <;> decide
          obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hnotlt
          have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
            hne0 (heq.trans (by rw [h0, upSlot_zero_eq_w3Sub_0 r hr]))
          rw [heq, upperProf_upSlot _ _ hne]
          exact (hzm_common a haA _ hm0 hne).symm
        · rw [if_neg h123]
      rw [harg_hS, eval_update_of_notMem hhS_not_y0, hhS_up0]
    have hp_indep (e : InitialVertex 4)
        (hnot : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e)
        (a : InitialData 4 K) (t : K) :
        polyInVar (w3Sub 0) (upperProf Q (update a e t ∘ φ) r) (rename w3Diag hS) =
          polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) := by
      refine Polynomial.funext fun z ↦ ?_
      rw [eval_polyInVar, eval_polyInVar, eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      dsimp only [Function.comp_apply, w3Diag]
      by_cases h123 : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3
      · rw [if_pos h123, update_self, update_self]
      · rw [if_neg h123]
        by_cases hu0 : u = w3Sub 0
        · subst hu0; simp
        · rw [update_of_ne hu0, update_of_ne hu0]
          have hwt : Cube.weight (Fin.insertNth r true u.1) < 4 :=
            wt_ins_lt4_of_ne_w3_M r u hu0 h123
          rw [upperProf_of_lt _ _ _ _ hwt, upperProf_of_lt _ _ _ _ hwt]; dsimp only [Function.comp_apply]
          exact update_of_ne (hnot u hwt) t a
    refine ⟨H_tot, ?_, ?_⟩
    · -- Nonvanishing of `rename sub H_tot`!
      intro sub hwt_L hfix_U hsub_x2
      dsimp only [H_tot]; rw [map_mul, map_mul, map_prod]
      have hG_ne : rename sub G_U ≠ 0 := by
        have hfix_GU : rename sub G_U = G_U := by
          dsimp only [G_U]; rw [rename_rename]
          refine rename_eq_of_eq_on_vars fun u hu ↦ ?_
          dsimp only [Function.comp_apply]; exact hfix_U u (hGQ_vars u hu).1 (hGQ_vars u hu).2
        rw [hfix_GU]; exact hGU_ne
      have hq_ne : rename sub (liftVar (w2Init 1 2 (by decide)) q) ≠ 0 := by
        rw [rename_liftVar, hsub_x2]; exact liftVar_ne_zero _ h.hq_ne
      have hA_sub_ne : ∀ m : Fin 5, rename sub (rename φ (lowerA4 (polyFn Q) m)) ≠ 0 := fun m h0 ↦ by
        apply h.wLowA_ne
        rw [rename_lowerA4_eq hMA, rename_rename] at h0
        have hfac : ∀ u : NonTop4, (⟨Cube.weight (sub (φ (lowerInitSub m u))).1, by
            have := (sub (φ (lowerInitSub m u))).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦
          Fin.ext (hwt_L m u)
        have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
            (sub ∘ φ ∘ lowerInitSub m) := funext fun u ↦ (hfac u).symm
        rw [hc, ← rename_rename, h0, map_zero]
      exact mul_ne_zero (mul_ne_zero hG_ne hq_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_sub_ne m)
    · -- Single-variable sweep via `const_ratio_or_eval_zero_of_rat_sweep`!
      intro sub e w_tgt hH_sub_ne hsub_e hsub_x2m he_ne_x2m hsub_only hnot_e hγ_tgt hα_tgt
      let x2_m0 : InitialVertex 4 := φ (lowerInitSub m0 x2S1)
      have hγ_rel : γ₁_L = liftVar x2_m0 q * β₁_L + liftVar x2_m0 p * α₁_L := by
        dsimp only [γ₁_L, α₁_L, β₁_L, γ, x2_m0]
        rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul,
          rename_liftVar, rename_liftVar, rename_liftVar, rename_liftVar, hdmap_x2]; rfl
      have hupd_sub (a : InitialData 4 K) (t : K) : update a e t ∘ sub = update (a ∘ sub) e t := by
        funext w; dsimp only [Function.comp_apply]
        by_cases hwe : w = e
        · subst hwe; rw [hsub_e, update_self, update_self]
        · have hne : sub w ≠ e := (hsub_only w).resolve_right hwe
          rw [update_of_ne hne, update_of_ne hwe]; rfl
      have hupd_tgt (a : InitialData 4 K) : update a e (a w_tgt) ∘ sub = a ∘ (update id e w_tgt ∘ sub) := by
        funext w; dsimp only [Function.comp_apply]
        by_cases hsw : sub w = e
        · rw [hsw, update_self, update_self]
        · rw [update_of_ne hsw, update_of_ne hsw]; rfl
      obtain ⟨G_e, hGe_ne, _, _, hGe_slice⟩ := exists_slice_guard_ne_zero e hH_sub_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero hGe_ne hα_tgt) (liftVar_ne_zero x2_m0 h.hq_ne)) fun a ha ↦ ?_
      rw [map_mul, map_mul, eval_liftVar] at ha
      have hqx2_a : q.eval (a x2_m0) ≠ 0 := right_ne_zero_of_mul ha
      have h2 := left_ne_zero_of_mul ha
      have hα_t_ne : eval a (rename (update id e w_tgt ∘ sub) α₁_L) ≠ 0 := right_ne_zero_of_mul h2
      have hq_ne : polyInVar e a (rename sub H_tot) ≠ 0 := hGe_slice a (left_ne_zero_of_mul h2)
      have hden_ne : polyInVar e a (rename sub α₁_L) ≠ 0 := fun h0 ↦ hα_t_ne (by
        have he := congrArg (fun r : Polynomial K ↦ r.eval (a w_tgt)) h0
        rw [Polynomial.eval_zero, eval_polyInVar, eval_rename, hupd_tgt, ← eval_rename] at he
        exact he)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, (polyInVar e a (rename sub H_tot)).eval t₀ ≠ 0 := by
        obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (polyInVar e a (rename sub H_tot)).roots.toFinset
        exact ⟨t₀, fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))⟩
      have hp_ne : polyInVar (w3Sub 0) (upperProf Q ((a ∘ sub) ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
        rw [eval_polyInVar, eval_rename, hupd_sub] at ht₀
        have hp0 := (hroot_on_H (update (a ∘ sub) e t₀) ht₀).2
        rwa [hp_indep e hnot_e (a ∘ sub) t₀] at hp0
      have hrat := const_ratio_or_eval_zero_of_rat_sweep
        (polyInVar (w3Sub 0) (upperProf Q ((a ∘ sub) ∘ φ) r) (rename w3Diag hS))
        (-polyInVar e a (rename sub β₁_L)) (polyInVar e a (rename sub α₁_L))
        (polyInVar e a (rename sub H_tot)) hden_ne hq_ne fun t _ hqt ↦ by
          rw [eval_polyInVar, eval_rename, hupd_sub] at hqt
          have hrt := (hroot_on_H (update (a ∘ sub) e t) hqt).1
          rw [hp_indep e hnot_e (a ∘ sub) t] at hrt
          have hnum : (-polyInVar e a (rename sub β₁_L)).eval t = -eval (update (a ∘ sub) e t) β₁_L := by
            rw [Polynomial.eval_neg, eval_polyInVar, eval_rename, hupd_sub]
          have hden' : (polyInVar e a (rename sub α₁_L)).eval t = eval (update (a ∘ sub) e t) α₁_L := by
            rw [eval_polyInVar, eval_rename, hupd_sub]
          rw [hnum, hden']; exact hrt
      obtain ⟨c, hc⟩ := hrat.resolve_left hp_ne
      -- Evaluate `hc` at `a w_tgt` to pin `q(a x2_m0) * c = p(a x2_m0)`!
      have hc_eq : q.eval (a x2_m0) * c = p.eval (a x2_m0) := by
        have he := congrArg (fun r : Polynomial K ↦ r.eval (a w_tgt)) hc
        simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar,
          eval_rename, hupd_tgt] at he
        have hγ0 : eval (a ∘ (update id e w_tgt ∘ sub)) γ₁_L = 0 := by
          rw [← eval_rename, hγ_tgt, map_zero]
        rw [hγ_rel, map_add, map_mul, map_mul, eval_liftVar, eval_liftVar] at hγ0
        have hx2_fix : (a ∘ (update id e w_tgt ∘ sub)) x2_m0 = a x2_m0 := by
          dsimp only [Function.comp_apply]; rw [hsub_x2m, update_of_ne he_ne_x2m.symm]; rfl
        rw [hx2_fix] at hγ0
        have hmul : (q.eval (a x2_m0) * c - p.eval (a x2_m0)) *
            eval (a ∘ (update id e w_tgt ∘ sub)) α₁_L = 0 := by
          linear_combination -q.eval (a x2_m0) * he - hγ0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by rwa [← eval_rename]))
      -- Evaluate `hc` at `a e` to conclude `eval a (rename sub γ₁_L) = 0`!
      have he_self := congrArg (fun r : Polynomial K ↦ r.eval (a e)) hc
      simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar,
        update_eq_self] at he_self
      rw [hγ_rel, map_add, map_mul, map_mul, rename_liftVar, rename_liftVar, hsub_x2m,
        map_add, map_mul, map_mul, eval_liftVar, eval_liftVar]
      linear_combination -q.eval (a x2_m0) * he_self - eval a (rename sub α₁_L) * hc_eq
  -- Helper: pull `rename (φ ∘ lowerInitSub m0) (rename dmap γ) = 0` back to `rename dmap γ = 0`!
  have hpull_dmap (m0 : Fin 5) (φ : InitialVertex 4 → InitialVertex 4) (dmap : NonTop4 → NonTop4)
      (hdmap_idem : ∀ u, dmap (dmap u) = dmap u)
      (hdmap_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u →
        dmap u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap u) = dmap u)
      (hφ_L_inj : ∀ u v : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u → s1Collapse4 v = v → dmap u = u → dmap v = v →
        φ (lowerInitSub m0 u) = φ (lowerInitSub m0 v) → u = v)
      (h0 : rename (φ ∘ lowerInitSub m0) (rename dmap γ) = 0) :
      rename dmap γ = 0 := by
    by_contra hne
    let γ₁ := rename dmap γ
    have hγ₁_vars : ∀ u ∈ γ₁.vars,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u ∧ dmap u = u := fun u hu ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (vars_rename dmap γ hu)
      have hpr := hdmap_pres x (hγ_sub x hx).1 (hγ_sub x hx).2
      exact ⟨hpr.1, hpr.2, hdmap_idem x⟩
    let S := {u : NonTop4 // u ∈ γ₁.vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := γ₁)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ φ (lowerInitSub m0 u.1)) := fun a b hab ↦
      Subtype.ext (hφ_L_inj a.1 b.1 (hγ₁_vars a.1 a.2).1 (hγ₁_vars b.1 b.2).1
        (hγ₁_vars a.1 a.2).2.1 (hγ₁_vars b.1 b.2).2.1 (hγ₁_vars a.1 a.2).2.2 (hγ₁_vars b.1 b.2).2.2 hab)
    change rename (φ ∘ lowerInitSub m0) γ₁ = 0 at h0
    rw [← hP', rename_rename] at h0
    exact hne (by change γ₁ = 0; rw [← hP', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero])
  -- Helper: weight-preserving `rename sub (rename (φ ∘ L_{m0}) (rename dmap α)) ≠ 0`!
  have hα_sub_ne (m0 : Fin 5) (φ : InitialVertex 4 → InitialVertex 4) (dmap : NonTop4 → NonTop4)
      (hdmap_wLow : ∀ u, wLowCollapse (dmap u) = wLowCollapse u)
      (sub : InitialVertex 4 → InitialVertex 4)
      (hwt : ∀ u : NonTop4, Cube.weight (sub (φ (lowerInitSub m0 u))).1 = Cube.weight u.1) :
      rename sub (rename (φ ∘ lowerInitSub m0) (rename dmap α)) ≠ 0 := by
    intro h0
    have hα₁_ne : rename wLowCollapse (rename dmap α) ≠ 0 := by
      rw [rename_rename, (funext hdmap_wLow : wLowCollapse ∘ dmap = wLowCollapse)]; exact hwLow_α
    apply hα₁_ne
    rw [rename_rename] at h0
    have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
        (sub ∘ φ ∘ lowerInitSub m0) := funext fun u ↦ Fin.ext (hwt u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  -- Helper: `rename subBoth γ₁_L = 0` from `hwLow_γ` and `hwLow_pd_γ`!
  have hγ_subBoth_zero (m0 : Fin 5) (φ : InitialVertex 4 → InitialVertex 4) (dmap : NonTop4 → NonTop4)
      (v_free : NonTop4) (hv_free_uncoll : ∀ y, s1Collapse4 y = v_free ↔ y = v_free) (hv_ne : v_free ≠ x2S1)
      (hdmap_idem : ∀ u, dmap (dmap u) = dmap u)
      (hdmap_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u →
        dmap u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap u) = dmap u)
      (hdmap_wLow : ∀ u, wLowCollapse (dmap u) = wLowCollapse u)
      (hdmap_vfree : ∀ y, dmap y = v_free ↔ y = v_free)
      (subBoth : InitialVertex 4 → InitialVertex 4)
      (hsub_both_wLow : ∀ u : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 u = u → dmap u = u →
        u ≠ v_free →
        subBoth (φ (lowerInitSub m0 u)) =
        ![φ (lowerInitSub m0 bSub), φ (lowerInitSub m0 (w1Sub 1)),
          φ (lowerInitSub m0 (w2Sub 1 2 (by decide))),
          φ (lowerInitSub m0 (w3Sub 0))] (wLowCollapse u))
      (hpd_v : rename wLowCollapse (pderiv v_free γ) = 0) :
      rename subBoth (rename (φ ∘ lowerInitSub m0) (rename dmap γ)) = 0 := by
    let γ₁ := rename dmap γ
    have hγ₁_vars : ∀ u ∈ γ₁.vars,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u ∧ dmap u = u := fun u hu ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (vars_rename dmap γ hu)
      have hpr := hdmap_pres x (hγ_sub x hx).1 (hγ_sub x hx).2
      exact ⟨hpr.1, hpr.2, hdmap_idem x⟩
    have hdeg_γ₁ : γ₁.degreeOf v_free ≤ 1 := by
      have hfv : dmap v_free = v_free := (hdmap_vfree v_free).mpr rfl
      have h1 := degreeOf_rename_le_of_unique_preimage dmap γ v_free
        (fun y hy ↦ (hdmap_vfree y).mp (by rwa [hfv] at hy))
      rw [hfv] at h1
      exact h1.trans (hdeg_γ_of hv_free_uncoll hv_ne)
    have hwLow_γ₁ : rename wLowCollapse γ₁ = 0 := by
      dsimp only [γ₁]; rw [rename_rename, (funext hdmap_wLow : wLowCollapse ∘ dmap = wLowCollapse)]; exact hwLow_γ
    have hwLow_pd_γ₁ : rename wLowCollapse (pderiv v_free γ₁) = 0 := by
      have hfv : dmap v_free = v_free := (hdmap_vfree v_free).mpr rfl
      have h1 := pderiv_rename_of_unique_preimage' dmap v_free (fun y ↦ by rw [hfv]; exact hdmap_vfree y) γ
      rw [hfv] at h1
      dsimp only [γ₁]
      rw [h1, rename_rename, (funext hdmap_wLow : wLowCollapse ∘ dmap = wLowCollapse)]; exact hpd_v
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_
    rw [eval_rename, eval_rename]
    let g0 : NonTop4 → K := wLowNonTop (a (φ (lowerInitSub m0 bSub)))
      (a (φ (lowerInitSub m0 (w1Sub 1)))) (a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))))
      (a (φ (lowerInitSub m0 (w3Sub 0))))
    have harg : eval ((a ∘ subBoth) ∘ φ ∘ lowerInitSub m0) γ₁ =
        eval (update g0 v_free (a (subBoth (φ (lowerInitSub m0 v_free))))) γ₁ := by
      refine eval_congr_vars fun u hu ↦ ?_
      obtain ⟨hn3, hs1, hd⟩ := hγ₁_vars u hu
      by_cases huv : u = v_free
      · subst huv; simp
      · rw [update_of_ne huv]; dsimp only [Function.comp_apply]
        rw [hsub_both_wLow u hn3 hs1 hd huv]
        dsimp only [g0, wLowNonTop]; generalize wLowCollapse u = i; fin_cases i <;> rfl
    rw [harg, eval_update_linear hdeg_γ₁]
    have h0 := congrArg (MvPolynomial.eval ![a (φ (lowerInitSub m0 bSub)),
      a (φ (lowerInitSub m0 (w1Sub 1))), a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))),
      a (φ (lowerInitSub m0 (w3Sub 0)))]) hwLow_γ₁
    have h1 := congrArg (MvPolynomial.eval ![a (φ (lowerInitSub m0 bSub)),
      a (φ (lowerInitSub m0 (w1Sub 1))), a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))),
      a (φ (lowerInitSub m0 (w3Sub 0)))]) hwLow_pd_γ₁
    rw [eval_rename_wLowCollapse, map_zero] at h0 h1
    have h0' := eval_update_linear hdeg_γ₁ g0 (g0 v_free)
    rw [update_eq_self] at h0'
    change eval g0 γ₁ = 0 at h0; change eval g0 (pderiv v_free γ₁) = 0 at h1
    have hev0 : eval g0 (evalZeroVar v_free γ₁) = 0 := by linear_combination h0 - h0' - g0 v_free * h1
    rw [hev0, h1, mul_zero, add_zero]
  -- Instantiate `hmove_core` on BOTH Move 1 (`m1Collapse`, `dmap1`) and Move 2 (`m2Collapse`, `dmap2`)!
  have hd1_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u →
      dmap1 u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap1 u) = dmap1 u := fun u hu hs ↦ by
    have h1 := (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → (dmap1 v ≠ w3Sub 1 ∧ dmap1 v ≠ w3Sub 2 ∧ dmap1 v ≠ w3Sub 3) ∧ s1Collapse4 (dmap1 v) = dmap1 v by decide)
      u (by simpa using hu) hs
    exact ⟨by simpa using h1.1, h1.2⟩
  have hd2_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u →
      dmap2 u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap2 u) = dmap2 u := fun u hu hs ↦ by
    have h1 := (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → (dmap2 v ≠ w3Sub 1 ∧ dmap2 v ≠ w3Sub 2 ∧ dmap2 v ≠ w3Sub 3) ∧ s1Collapse4 (dmap2 v) = dmap2 v by decide)
      u (by simpa using hu) hs
    exact ⟨by simpa using h1.1, h1.2⟩
  obtain ⟨H1, hH1_ne, hM1_sweep⟩ := hmove_core 1 2 (by decide) m1Collapse (by decide) (by decide) (by decide)
    (lowerA4_zero_ne_of_wLow_fac_M h m1Collapse ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
    (by decide) (by decide) dmap1 (by decide) hd1_pres (by decide) (by decide)
    (fun m hm ↦ by
      rw [rename_lowerA4_eq hMA]; intro h0; apply h.wLowA_ne
      have hfac : ∀ u : NonTop4, (⟨Cube.weight (m1Collapse (lowerInitSub m u)).1, by
          have := (m1Collapse (lowerInitSub m u)).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦
        Fin.ext ((show ∀ (m' : Fin 5) (v : NonTop4), m' ≠ 0 →
          Cube.weight (m1Collapse (lowerInitSub m' v)).1 = Cube.weight v.1 by decide) m u hm)
      have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
          (m1Collapse ∘ lowerInitSub m) := funext fun u ↦ (hfac u).symm
      rw [hc, ← rename_rename, h0, map_zero])
  obtain ⟨H2, hH2_ne, hM2_sweep⟩ := hmove_core 4 1 (by decide) m2Collapse (by decide) (by decide) (by decide)
    (lowerA4_zero_ne_of_wLow_fac_M h m2Collapse ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
    (by decide) (by decide) dmap2 (by decide) hd2_pres (by decide) (by decide)
    (fun m hm ↦ by
      rw [rename_lowerA4_eq hMA]; intro h0; apply h.wLowA_ne
      have hfac : ∀ u : NonTop4, (⟨Cube.weight (m2Collapse (lowerInitSub m u)).1, by
          have := (m2Collapse (lowerInitSub m u)).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦
        Fin.ext ((show ∀ (m' : Fin 5) (v : NonTop4), m' ≠ 0 →
          Cube.weight (m2Collapse (lowerInitSub m' v)).1 = Cube.weight v.1 by decide) m u hm)
      have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
          (m2Collapse ∘ lowerInitSub m) := funext fun u ↦ (hfac u).symm
      rw [hc, ← rename_rename, h0, map_zero])
  have hH1_id : rename id H1 ≠ 0 := hH1_ne id (by decide) (fun _ _ _ ↦ rfl) rfl
  have hH1_subU0 : rename m1SubU0_M H1 ≠ 0 := hH1_ne m1SubU0_M (by decide) (by decide) (by decide)
  have hH2_id : rename id H2 ≠ 0 := hH2_ne id (by decide) (fun _ _ _ ↦ rfl) rfl
  have hH2_subU0 : rename m2SubU0_M H2 ≠ 0 := hH2_ne m2SubU0_M (by decide) (by decide) (by decide)
  -- Helper: given `rename dmap1 γ = 0`, one sweep on Move 2 yields `rename dmap2 γ = 0` (and vice versa)!
  have hd2_of_d1 (hd1 : rename dmap1 γ = 0) : rename dmap2 γ = 0 := by
    let sub12 : InitialVertex 4 → InitialVertex 4 := update id (w2Init 0 1 (by decide)) (w2Init 0 4 (by decide))
    have hγ2_sub12 : rename (sub12 ∘ id) (rename (m2Collapse ∘ lowerInitSub 1) (rename dmap2 γ)) = 0 := by
      have hfac : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 u = u →
          sub12 (m2Collapse (lowerInitSub 1 (dmap2 u))) = sub12 (m2Collapse (lowerInitSub 1 (dmap1 u))) := by decide
      rw [rename_rename, rename_rename]
      have hcomp : rename (((sub12 ∘ id) ∘ (m2Collapse ∘ lowerInitSub 1)) ∘ dmap2) γ =
          rename (((sub12 ∘ id) ∘ (m2Collapse ∘ lowerInitSub 1)) ∘ dmap1) γ :=
        rename_eq_of_eq_on_vars fun u hu ↦ by
          dsimp only [Function.comp_apply, id_eq]; exact hfac u (hγ_sub u hu).1 (hγ_sub u hu).2
      rw [hcomp, ← rename_rename, hd1, map_zero]
    have hα2_sub12 : rename (sub12 ∘ id) (rename (m2Collapse ∘ lowerInitSub 1) (rename dmap2 α)) ≠ 0 :=
      hα_sub_ne 1 m2Collapse dmap2 (by decide) (sub12 ∘ id) (by decide)
    have h0 := hM2_sweep id (w2Init 0 1 (by decide)) (w2Init 0 4 (by decide)) hH2_id rfl rfl (by decide)
      (fun w ↦ by by_cases h' : w = w2Init 0 1 (by decide) <;> simp [h']) (by decide) hγ2_sub12 hα2_sub12
    rw [rename_id] at h0
    exact hpull_dmap 1 m2Collapse dmap2 (by decide) hd2_pres m2_L_inj_M h0
  have hd1_of_d2 (hd2 : rename dmap2 γ = 0) : rename dmap1 γ = 0 := by
    let sub21 : InitialVertex 4 → InitialVertex 4 := update id (w2Init 0 2 (by decide)) (w2Init 0 1 (by decide))
    have hγ1_sub21 : rename (sub21 ∘ id) (rename (m1Collapse ∘ lowerInitSub 2) (rename dmap1 γ)) = 0 := by
      have hfac : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 u = u →
          sub21 (m1Collapse (lowerInitSub 2 (dmap1 u))) = sub21 (m1Collapse (lowerInitSub 2 (dmap2 u))) := by decide
      rw [rename_rename, rename_rename]
      have hcomp : rename (((sub21 ∘ id) ∘ (m1Collapse ∘ lowerInitSub 2)) ∘ dmap1) γ =
          rename (((sub21 ∘ id) ∘ (m1Collapse ∘ lowerInitSub 2)) ∘ dmap2) γ :=
        rename_eq_of_eq_on_vars fun u hu ↦ by
          dsimp only [Function.comp_apply, id_eq]; exact hfac u (hγ_sub u hu).1 (hγ_sub u hu).2
      rw [hcomp, ← rename_rename, hd2, map_zero]
    have hα1_sub21 : rename (sub21 ∘ id) (rename (m1Collapse ∘ lowerInitSub 2) (rename dmap1 α)) ≠ 0 :=
      hα_sub_ne 2 m1Collapse dmap1 (by decide) (sub21 ∘ id) (by decide)
    have h0 := hM1_sweep id (w2Init 0 2 (by decide)) (w2Init 0 1 (by decide)) hH1_id rfl rfl (by decide)
      (fun w ↦ by by_cases h' : w = w2Init 0 2 (by decide) <;> simp [h']) (by decide) hγ1_sub21 hα1_sub21
    rw [rename_id] at h0
    exact hpull_dmap 2 m1Collapse dmap1 (by decide) hd1_pres m1_L_inj_M h0
  -- Dispatch the Single-`W₂`-Zero disjunction (`w₀₁` or `w₀₃`) to get BOTH `rename dmap1 γ = 0` and `rename dmap2 γ = 0`!
  have hboth : rename dmap1 γ = 0 ∧ rename dmap2 γ = 0 := by
    rcases h.wLow_pd_zero with hpd01 | hpd03
    · have hγ1_both : rename m1SubBoth_M (rename (m1Collapse ∘ lowerInitSub 2) (rename dmap1 γ)) = 0 :=
        hγ_subBoth_zero 2 m1Collapse dmap1 (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
          hd1_pres (by decide) (by decide) m1SubBoth_M
          (fun u hu hsu hdu hne ↦ m1_subBoth_wLow_M u ((show ∀ v : NonTop4,
            v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 v = v → dmap1 v = v →
            v ∈ s1D1Finset_M by decide) u hu hsu hdu) hne)
          (hwLow_pd_γ_of (by decide) (by decide) hpd01)
      have hcomp_b1 : update id (w2Init 0 2 (by decide)) (m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide)))) ∘ m1SubU0_M = m1SubBoth_M := by
        funext w; dsimp only [Function.comp_apply, id_eq, m1SubBoth_M, m1SubU0_M]
        by_cases h1 : w = w2Init 0 2 (by decide)
        · subst h1; simp [show w2Init 0 2 (by decide) ≠ w1Init 0 by decide]
        · by_cases h2 : w = w1Init 0
          · subst h2; simp [h1, show m1Collapse (lowerInitSub 2 (w1Sub 1)) ≠ w2Init 0 2 (by decide) by decide]
          · simp [h1, h2]
      have hcomp_u1 : update id (w1Init 0) (m1Collapse (lowerInitSub 2 (w1Sub 1))) ∘ id = m1SubU0_M := by
        funext w; dsimp only [Function.comp_apply, id_eq, m1SubU0_M]
        by_cases h1 : w = w1Init 0 <;> simp [h1]
      have hγ1_subU0 : rename m1SubU0_M (rename (m1Collapse ∘ lowerInitSub 2) (rename dmap1 γ)) = 0 :=
        hM1_sweep m1SubU0_M (w2Init 0 2 (by decide)) (m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide)))) hH1_subU0
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rwa [hcomp_b1]) (by rw [hcomp_b1]; exact hα_sub_ne 2 m1Collapse dmap1 (by decide) m1SubBoth_M (by decide))
      have hγ1_id : rename id (rename (m1Collapse ∘ lowerInitSub 2) (rename dmap1 γ)) = 0 :=
        hM1_sweep id (w1Init 0) (m1Collapse (lowerInitSub 2 (w1Sub 1))) hH1_id
          rfl rfl (by decide) (fun w ↦ by by_cases h' : w = w1Init 0 <;> simp [h']) (by decide)
          (by rwa [hcomp_u1]) (by rw [hcomp_u1]; exact hα_sub_ne 2 m1Collapse dmap1 (by decide) m1SubU0_M (by decide))
      rw [rename_id] at hγ1_id
      have hd1 : rename dmap1 γ = 0 := hpull_dmap 2 m1Collapse dmap1 (by decide) hd1_pres m1_L_inj_M hγ1_id
      exact ⟨hd1, hd2_of_d1 hd1⟩
    · have hγ2_both : rename m2SubBoth_M (rename (m2Collapse ∘ lowerInitSub 1) (rename dmap2 γ)) = 0 :=
        hγ_subBoth_zero 1 m2Collapse dmap2 (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)
          hd2_pres (by decide) (by decide) m2SubBoth_M
          (fun u hu hsu hdu hne ↦ m2_subBoth_wLow_M u ((show ∀ v : NonTop4,
            v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 v = v → dmap2 v = v →
            v ∈ s1D2Finset_M by decide) u hu hsu hdu) hne)
          (hwLow_pd_γ_of (by decide) (by decide) hpd03)
      have hcomp_b2 : update id (w2Init 0 1 (by decide)) (m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide)))) ∘ m2SubU0_M = m2SubBoth_M := by
        funext w; dsimp only [Function.comp_apply, id_eq, m2SubBoth_M, m2SubU0_M]
        by_cases h1 : w = w2Init 0 1 (by decide)
        · subst h1; simp [show w2Init 0 1 (by decide) ≠ w1Init 0 by decide]
        · by_cases h2 : w = w1Init 0
          · subst h2; simp [h1, show m2Collapse (lowerInitSub 1 (w1Sub 1)) ≠ w2Init 0 1 (by decide) by decide]
          · simp [h1, h2]
      have hcomp_u2 : update id (w1Init 0) (m2Collapse (lowerInitSub 1 (w1Sub 1))) ∘ id = m2SubU0_M := by
        funext w; dsimp only [Function.comp_apply, id_eq, m2SubU0_M]
        by_cases h1 : w = w1Init 0 <;> simp [h1]
      have hγ2_subU0 : rename m2SubU0_M (rename (m2Collapse ∘ lowerInitSub 1) (rename dmap2 γ)) = 0 :=
        hM2_sweep m2SubU0_M (w2Init 0 1 (by decide)) (m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide)))) hH2_subU0
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rwa [hcomp_b2]) (by rw [hcomp_b2]; exact hα_sub_ne 1 m2Collapse dmap2 (by decide) m2SubBoth_M (by decide))
      have hγ2_id : rename id (rename (m2Collapse ∘ lowerInitSub 1) (rename dmap2 γ)) = 0 :=
        hM2_sweep id (w1Init 0) (m2Collapse (lowerInitSub 1 (w1Sub 1))) hH2_id
          rfl rfl (by decide) (fun w ↦ by by_cases h' : w = w1Init 0 <;> simp [h']) (by decide)
          (by rwa [hcomp_u2]) (by rw [hcomp_u2]; exact hα_sub_ne 1 m2Collapse dmap2 (by decide) m2SubU0_M (by decide))
      rw [rename_id] at hγ2_id
      have hd2 : rename dmap2 γ = 0 := hpull_dmap 1 m2Collapse dmap2 (by decide) hd2_pres m2_L_inj_M hγ2_id
      exact ⟨hd1_of_d2 hd2, hd2⟩
  -- 8-coefficient lemma on `γ` in `(w₀₁, w₀₂, w₀₃)` forces `γ = 0`, contradicting `hγ_ne`!
  exact hγ_ne (eq_zero_of_diag_23_and_12
    (v₁ := w2Sub 0 1 (by decide)) (v₂ := w2Sub 0 2 (by decide)) (v₃ := w2Sub 0 3 (by decide))
    (by decide) (by decide) (by decide)
    (hdeg_γ_of (by decide) (by decide)) (hdeg_γ_of (by decide) (by decide)) (hdeg_γ_of (by decide) (by decide))
    (by rw [← dmap1_eq_update_M]; exact hboth.1)
    (by rw [← dmap2_eq_update_M]; exact hboth.2))

/-! ## Section 3. Step 2 — Unconditional Closure of Both `φ_Q` Branches -/

private theorem eq_C_of_vars_empty_M {σ : Type*} {f : MvPolynomial σ K} (hv : f.vars = ∅) :
    f = C (f.coeff 0) := by
  classical
  ext d; rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    obtain ⟨v, hv_supp⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hmem : v ∈ f.vars := (mem_vars_iff_mem_support v).mpr ⟨d, mem_support_iff.mpr hne, hv_supp⟩
    rw [hv] at hmem; exact Finset.notMem_empty v hmem

/-- Translation helpers connecting `commonTranslate φ₀ Q` to `TopB0Hyp (commonTranslate φ₀ Q)`. -/
private theorem isMultiAffine_commonTranslate_M (φ₀ : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) : IsMultiAffine (commonTranslate φ₀ Q) := fun v ↦ by
  rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ φ₀) (fun _ ↦ one_ne_zero)]
  exact hMA v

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

private theorem eval_extTop4_commonTranslate_M [Infinite K] (φ₀ : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) (commonTranslate φ₀ Q) =
      eval (fun u ↦ g u + φ₀) (topBSub Q) + (t + φ₀) * eval (fun u ↦ g u + φ₀) (topASub Q) := by
  rw [commonTranslate, AffineCubeConjugacy.eval_substitute]
  have harg : (fun v : Vertex 4 ↦ 1 * extTop4 g t v + φ₀) = extTop4 (fun u ↦ g u + φ₀) (t + φ₀) := by
    funext v; unfold extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [harg, eval_extTop4_eq_M hMA]

private theorem eval_topASub_commonTranslate_M [Infinite K] (φ₀ : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) :
    eval g (topASub (commonTranslate φ₀ Q)) = eval (fun u ↦ g u + φ₀) (topASub Q) := by
  have hMAt := isMultiAffine_commonTranslate_M φ₀ hMA
  have h0 := eval_extTop4_eq_M hMAt g 0
  have h1 := eval_extTop4_eq_M hMAt g 1
  rw [eval_extTop4_commonTranslate_M φ₀ hMA] at h0 h1
  linear_combination h0 - h1

private theorem eval_topBSub_commonTranslate_M [Infinite K] (φ₀ : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) :
    eval g (topBSub (commonTranslate φ₀ Q)) =
      eval (fun u ↦ g u + φ₀) (topBSub Q) + φ₀ * eval (fun u ↦ g u + φ₀) (topASub Q) := by
  have hMAt := isMultiAffine_commonTranslate_M φ₀ hMA
  have h0 := eval_extTop4_eq_M hMAt g 0
  rw [eval_extTop4_commonTranslate_M φ₀ hMA] at h0
  linear_combination -h0

private theorem revDirPoly_commonTranslate_M [Infinite K] (φ₀ : K) (Q : MvPolynomial (Vertex 4) K) :
    revDirPoly (commonTranslate φ₀ Q) = commonTranslate φ₀ (revDirPoly Q) := by
  refine sub_eq_zero.mp ?_
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_
  simp only [map_sub, revDirPoly, commonTranslate, eval_rename, AffineCubeConjugacy.eval_substitute]
  have harg : (fun v : Vertex 4 ↦ 1 * (f ∘ revVertex) v + φ₀) =
      (fun v : Vertex 4 ↦ 1 * f v + φ₀) ∘ revVertex := rfl
  rw [harg, sub_self]

private theorem s1_wy0_commonTranslate_M [Infinite K] (φ₀ : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub (commonTranslate φ₀ Q) (w3Sub 0)) = 0 := by
  have hMAt := isMultiAffine_commonTranslate_M φ₀ hMA
  have hAdeg := degreeOf_topASub_le_one hMA (w3Sub 0)
  have hBdeg := degreeOf_topBSub_le_one hMA (w3Sub 0)
  have hAtdeg := degreeOf_topASub_le_one hMAt (w3Sub 0)
  have hBtdeg := degreeOf_topBSub_le_one hMAt (w3Sub 0)
  have hW_diff (P : MvPolynomial (Vertex 4) K) (hAd : (topASub P).degreeOf (w3Sub 0) ≤ 1)
      (hBd : (topBSub P).degreeOf (w3Sub 0) ≤ 1) (f : NonTop4 → K) :
      eval (update f (w3Sub 0) 1) (topASub P) * eval (update f (w3Sub 0) 0) (topBSub P) -
        eval (update f (w3Sub 0) 0) (topASub P) * eval (update f (w3Sub 0) 1) (topBSub P) =
      eval f (wronskianSub P (w3Sub 0)) := by
    have hA1 := eval_update_linear hAd f 1
    have hA0 := eval_update_linear hAd f 0
    have hB1 := eval_update_linear hBd f 1
    have hB0 := eval_update_linear hBd f 0
    have hAf := eval_update_linear hAd f (f (w3Sub 0))
    have hBf := eval_update_linear hBd f (f (w3Sub 0))
    rw [update_eq_self] at hAf hBf
    rw [wronskianSub, map_sub, map_mul, map_mul, hA1, hA0, hB1, hB0, hAf, hBf]; ring
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  rw [eval_rename, ← hW_diff (commonTranslate φ₀ Q) hAtdeg hBtdeg (g ∘ s1Collapse4)]
  rw [eval_topASub_commonTranslate_M φ₀ hMA, eval_topASub_commonTranslate_M φ₀ hMA,
    eval_topBSub_commonTranslate_M φ₀ hMA, eval_topBSub_commonTranslate_M φ₀ hMA]
  have hshift (t : K) :
      (fun u : NonTop4 ↦ update (g ∘ s1Collapse4) (w3Sub 0) t u + φ₀) =
        update (fun u ↦ (g ∘ s1Collapse4) u + φ₀) (w3Sub 0) (t + φ₀) := by
    funext u; by_cases hu : u = w3Sub 0
    · subst hu; simp
    · simp [hu]
  rw [hshift 1, hshift 0]
  set f : NonTop4 → K := fun u ↦ (g ∘ s1Collapse4) u + φ₀
  have hf_eq : f = (fun u ↦ g u + φ₀) ∘ s1Collapse4 := rfl
  have hhy0 := congrArg (MvPolynomial.eval (fun u ↦ g u + φ₀)) hy0
  rw [map_zero, eval_rename, ← hf_eq, wronskianSub, map_sub, map_mul, map_mul] at hhy0
  have hA1 := eval_update_linear hAdeg f (1 + φ₀)
  have hA0 := eval_update_linear hAdeg f (0 + φ₀)
  have hB1 := eval_update_linear hBdeg f (1 + φ₀)
  have hB0 := eval_update_linear hBdeg f (0 + φ₀)
  have hAf := eval_update_linear hAdeg f (f (w3Sub 0))
  have hBf := eval_update_linear hBdeg f (f (w3Sub 0))
  rw [update_eq_self] at hAf hBf
  rw [hA1, hA0, hB1, hB0]
  rw [hAf, hBf] at hhy0
  linear_combination hhy0

/-- **Unconditional Closure of Master Theorem M under `MasterMHyp` (arbitrary characteristic `[Infinite K]`):**
Given `MasterMHyp Q p q` (and its `revDirPoly` counterpart whenever `p, q` are both constant),
both Branch 2A (non-constant `φ(x₂)`) via `classAnc_false_of_allDegCandidate` and Branch 2B
(constant `φ = φ₀`) via `commonTranslate φ₀ Q` + `false_of_topB0Hyp` yield `False`! -/
theorem false_of_masterMHyp [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMHyp Q p q)
    (hrev_const : p.natDegree = 0 ∧ q.natDegree = 0 → MasterMHyp (revDirPoly Q) p q) :
    False := by
  have hy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 :=
    wronskianSub_y0_s1_eq_zero_of_masterMHyp h
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop, hα_sub, hβ_sub⟩ :=
    exists_s1_classA_factor h.cand hy0 h.s1A_ne
  by_cases hnc : α.vars.Nonempty ∨ β.vars.Nonempty
  · -- **Branch 2A (`φ_Q(x₂)` non-constant):** discharged directly by tag-free `classAnc_false_of_allDegCandidate`!
    exact classAnc_false_of_allDegCandidate h.cand hhS hα hcop hα_sub hβ_sub hnc hAeq hBeq
  · -- **Branch 2B (`φ_Q = φ₀` constant):** translate `Q' := commonTranslate φ₀ Q` into `TopB0Hyp Q'`!
    push Not at hnc
    obtain ⟨hα_emp, hβ_emp⟩ := hnc
    have hα_C : α = C (α.coeff 0) := eq_C_of_vars_empty_M hα_emp
    have hβ_C : β = C (β.coeff 0) := eq_C_of_vars_empty_M hβ_emp
    set a0 : K := α.coeff 0
    set b0 : K := β.coeff 0
    have ha0 : a0 ≠ 0 := fun h0 ↦ hα (by rw [hα_C, h0, map_zero])
    set φ₀ : K := -(b0 / a0)
    -- Show `rename s1Collapse4 (topBSub Q) + C φ₀ * rename s1Collapse4 (topASub Q) = 0`.
    have hBA_s1 : rename s1Collapse4 (topBSub Q) + C φ₀ * rename s1Collapse4 (topASub Q) = 0 := by
      rw [hBeq, hAeq, hα_C, hβ_C]
      have hsc : b0 + φ₀ * a0 = 0 := by dsimp only [φ₀]; field_simp [ha0]; ring
      calc hS * C b0 + C φ₀ * (hS * C a0)
          = hS * C (b0 + φ₀ * a0) := by rw [map_add, map_mul]; ring
        _ = 0 := by rw [hsc, map_zero, mul_zero]
    -- Restrict to `W_low` to show `p = C φ₀ * q`, hence `q` is a nonzero constant and `p` is constant!
    have hBA_wLow : rename wLowCollapse (topBSub Q) + C φ₀ * rename wLowCollapse (topASub Q) = 0 := by
      have h1 := congrArg (rename wLowCollapse) hBA_s1
      rw [map_zero, map_add, map_mul, rename_C, rename_rename, rename_rename] at h1
      have hc : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rwa [hc] at h1
    have hp_eq : p = Polynomial.C φ₀ * q := by
      have hmul : (liftVar (2 : Fin 4) p - C φ₀ * liftVar (2 : Fin 4) q) *
          rename wLowCollapse (topASub Q) = 0 := by
        linear_combination h.wLow_phi_zero - liftVar (2 : Fin 4) q * hBA_wLow
      have hdiff0 : liftVar (2 : Fin 4) p - C φ₀ * liftVar (2 : Fin 4) q = 0 :=
        (mul_eq_zero.mp hmul).resolve_right h.wLowA_ne
      apply Polynomial.funext; intro t
      have he := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ t)) hdiff0
      rw [map_zero, map_sub, map_mul, eval_C, eval_liftVar, eval_liftVar] at he
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact sub_eq_zero.mp he
    have hq_unit : IsUnit q := h.hcop_pq q ⟨Polynomial.C φ₀, by rw [hp_eq, mul_comm]⟩ dvd_rfl
    have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hp_deg0 : p.natDegree = 0 := by
      rw [hp_eq]
      exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_C_mul_le φ₀ q).trans hq_deg0.le)
    have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hq0_ne : q.coeff 0 ≠ 0 := fun h0 ↦ h.hq_ne (by rw [hq_C, h0, map_zero])
    -- Obtain `W_{y₀}|_{S₁^{(0)}} = 0` for `revDirPoly Q` from `hrev_const`!
    have hy3 : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) = 0 :=
      wronskianSub_y0_s1_eq_zero_of_masterMHyp (hrev_const ⟨hp_deg0, hq_deg0⟩)
    -- Construct `TopB0Hyp (commonTranslate φ₀ Q)` and close via `false_of_topB0Hyp`!
    have hMA := h.cand.multiAffine
    have hMArev : IsMultiAffine (revDirPoly Q) := (hrev_const ⟨hp_deg0, hq_deg0⟩).cand.multiAffine
    have hTopB0 : TopB0Hyp (commonTranslate φ₀ Q) := {
      cand := allDegCandidate_commonTranslate φ₀ h.cand
      wLowA_ne := fun h0 ↦ h.wLowA_ne <| by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
        have h1 := congrArg (MvPolynomial.eval (fun i : Fin 4 ↦ x i - φ₀)) h0
        rw [map_zero, eval_rename] at h1
        have harg : (fun u : NonTop4 ↦ ((fun i : Fin 4 ↦ x i - φ₀) ∘ wLowCollapse) u + φ₀) =
            x ∘ wLowCollapse := funext fun u ↦ by simp
        rw [eval_topASub_commonTranslate_M φ₀ hMA, harg, ← eval_rename] at h1
        exact h1
      s1_wy0_zero := s1_wy0_commonTranslate_M φ₀ hMA hy0
      s1_wy3_zero := by
        rw [revDirPoly_commonTranslate_M]
        exact s1_wy0_commonTranslate_M φ₀ hMArev hy3
      topB_zero := fun x₀ x₁ x₂ y ↦ by
        let g : NonTop4 → K := fun u ↦ topProfile x₀ x₁ x₂ y 0 u.1
        have hprof : topProfile x₀ x₁ x₂ y 0 = extTop4 g 0 := by
          funext v; unfold extTop4
          by_cases hv : v = top4V
          · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
          · simp [hv, g]
        have hprof_shift : extTop4 (fun u ↦ g u + φ₀) 0 =
            topProfile (x₀ + φ₀) (x₁ + φ₀) (x₂ + φ₀) (fun i ↦ y i + φ₀) 0 := by
          funext v; unfold extTop4 g topProfile
          by_cases hv : v = top4V
          · subst hv; simp [show Cube.weight top4V = 4 by decide]
          · simp only [dite_eq_right hv]
            have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
            by_cases h0 : Cube.weight v = 0
            · simp [h0]
            · by_cases h1 : Cube.weight v = 1
              · simp [h1]
              · by_cases h2 : Cube.weight v = 2
                · simp [h2]
                · have h3 : Cube.weight v = 3 := by omega
                  simp [h3]
        rw [hprof, ← eval_topBSub_eq_eval_killVarBT, eval_topBSub_commonTranslate_M φ₀ hMA,
          eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, hprof_shift]
        have htp := h.topB_phi_zero (x₀ + φ₀) (x₁ + φ₀) (x₂ + φ₀) (fun i ↦ y i + φ₀)
        rw [hp_eq, hq_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at htp
        have hfac : q.coeff 0 *
            (eval (topProfile (x₀ + φ₀) (x₁ + φ₀) (x₂ + φ₀) (fun i ↦ y i + φ₀) 0) (killVarBT top4V Q) +
              φ₀ * eval (topProfile (x₀ + φ₀) (x₁ + φ₀) (x₂ + φ₀) (fun i ↦ y i + φ₀) 0) (pderiv top4V Q)) = 0 := by
          linear_combination htp
        exact (mul_eq_zero.mp hfac).resolve_left hq0_ne
    }
    exact false_of_topB0Hyp hTopB0

/-! ## Section 4. `SingData Q` Bridges and Top-Level Master Theorem M -/

private theorem allDegA_ne_zero_of_allDegAlpha_ne_M [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegA Q ≠ 0 := by
  intro h0
  have hpd := congrArg (pderiv (0 : Fin 4)) h0
  rw [map_zero, allDegA, map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul] at hpd
  have h0_not_succ (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.succ G hm)
    exact Fin.succ_ne_zero j hj
  simp only [smul_eq_mul, h0_not_succ, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at hpd
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (hpd.trans (map_zero _).symm))

/-- **Layer-Sum → `wronskian2 Q = 0` Bridge:**
Whenever `SingData Q` holds and the sum of the four weight-3 lower gradients vanishes identically
on `{α(x₁, x₂, x₃) ≠ 0}`, necessarily `wronskian2 Q = 0` (`φ_Q` is independent of `x₃`). -/
theorem wronskian2_eq_zero_of_sum_pderiv_lagW3_eq_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hsum : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      (∑ q : Fin 4, eval (splitProfX Q x) (pderiv (lagW3 q) Q)) = 0) :
    wronskian2 Q = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm))
  have hA4 : allDegA Q ≠ 0 := allDegA_ne_zero_of_allDegAlpha_ne_M h.hα
  have hW4 : rename (Fin.succ : Fin 3 → Fin 4) (wronskian2 Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hA4) fun x hx ↦ ?_
    rw [map_mul, eval_rename] at hx
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [hmid] at hx
    have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul hx
    have hAx : eval x (allDegA Q) ≠ 0 := right_ne_zero_of_mul hx
    have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hMA h.hΔ hαx
    rw [hsum x hαx, mul_zero] at hw
    rw [eval_rename, hmid]
    exact (mul_eq_zero.mp hw.symm).resolve_left hAx
  exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (hW4.trans (map_zero _).symm)

/-- Corollary: if all four `clearedGradX Q (lagW3 q) = 0`, then `wronskian2 Q = 0`. -/
theorem wronskian2_eq_zero_of_all_clearedGradX_lagW3_eq_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) :
    wronskian2 Q = 0 :=
  wronskian2_eq_zero_of_sum_pderiv_lagW3_eq_zero h fun x hαx ↦ Finset.sum_eq_zero fun q _ ↦ by
    have h1 := congrArg (MvPolynomial.eval x) (hw3 q)
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hαx] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hαx)

private theorem polyInVar_pderiv_eq_derivative_M {σ : Type*} [DecidableEq σ] (k : σ) (g : σ → K)
    (f : MvPolynomial σ K) :
    polyInVar k g (pderiv k f) = (polyInVar k g f).derivative := by
  unfold polyInVar
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X,
      Polynomial.derivative_mul, ih, Pi.single_apply]
    by_cases hvk : v = k
    · subst hvk; simp; ring
    · simp [hvk, Polynomial.derivative_C]; ring

private theorem pderiv_eq_zero_of_dvd_pderiv_charZero_M [CharZero K] {σ : Type*} [DecidableEq σ]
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
    rw [← polyInVar_pderiv_eq_derivative_M, hc, polyInVar, map_mul]; rfl
  have hder_ne : (polyInVar k g f).derivative ≠ 0 := by
    rw [hmul_poly]; exact mul_ne_zero hP_ne hC_ne
  have hlt : (polyInVar k g f).derivative.natDegree < (polyInVar k g f).natDegree :=
    Polynomial.natDegree_derivative_lt (fun h0 ↦ hder_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
  rw [hmul_poly, Polynomial.natDegree_mul hP_ne hC_ne] at hlt
  omega

private theorem notMem_vars_of_pderiv_eq_zero_charZero_M [CharZero K] {σ : Type*} [DecidableEq σ]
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
  simp only [MvPolynomial.coeff_zero, Finsupp.zero_apply, coeff_pderiv, hm_eq] at hc
  have hnat : ((m' k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmk_eq : m k = m' k + 1 := by
    have := congrArg (fun (s : σ →₀ ℕ) ↦ s k) hm_eq
    simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
  rw [← hmk_eq] at hnat
  rcases mul_eq_zero.mp hc with h1 | h2
  · exact hm_ne h1
  · exact hnat (by simpa [hmk_eq] using h2)

/-- **Rational Function Extraction in `x₂` (`W₀ = W₂ = 0` → `φ(x₂) = p(x₂)/q(x₂)`):**
Over any field of characteristic `0`, if `allDegAlpha Q ≠ 0`, `wronskian0 Q = 0`, and
`wronskian2 Q = 0`, then there exist coprime univariate polynomials `p, q : Polynomial K`
with `q ≠ 0` and `q(x₂) β(x₁, x₂, x₃) + p(x₂) α(x₁, x₂, x₃) = 0` identically. -/
theorem exists_coprime_rat_phi_of_wronskian0_wronskian2 [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0)
    (hW0 : wronskian0 Q = 0) (hW2 : wronskian2 Q = 0) :
    ∃ p q : Polynomial K, q ≠ 0 ∧
      (∀ r : Polynomial K, r ∣ p → r ∣ q → IsUnit r) ∧
      (∀ m : Fin 3 → K,
        q.eval (m 1) * eval m (allDegBeta Q) + p.eval (m 1) * eval m (allDegAlpha Q) = 0) := by
  obtain ⟨d, q3, p3, hd, hq3, hα_eq, hβ_eq, hcop3⟩ :=
    exists_coprime_factor (allDegAlpha Q) (-allDegBeta Q) hα
  have hβ_neg : allDegBeta Q = -(d * p3) := by linear_combination -hβ_eq
  -- For `k ∈ {0, 2}`, `W_k = 0` implies `q3 ∣ pderiv k q3` and `p3 ∣ pderiv k p3`, hence `k ∉ vars`.
  have hnot_var (k : Fin 3)
      (hWk : allDegAlpha Q * pderiv k (allDegBeta Q) - allDegBeta Q * pderiv k (allDegAlpha Q) = 0) :
      k ∉ q3.vars ∧ k ∉ p3.vars := by
    have hmul : d * d * (p3 * pderiv k q3 - q3 * pderiv k p3) = 0 := by
      rw [hα_eq, hβ_neg, map_neg, Derivation.leibniz, Derivation.leibniz] at hWk
      simp only [smul_eq_mul] at hWk
      linear_combination hWk
    have hcross : p3 * pderiv k q3 = q3 * pderiv k p3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd))
    have hrel : IsRelPrime q3 p3 := fun r hrq hrp ↦ hcop3 r hrq hrp
    have hq_dvd : q3 ∣ pderiv k q3 :=
      hrel.dvd_of_dvd_mul_left ⟨pderiv k p3, by rw [hcross]⟩
    have hpd_q : pderiv k q3 = 0 := pderiv_eq_zero_of_dvd_pderiv_charZero_M k hq3 hq_dvd
    have hpd_p : pderiv k p3 = 0 := by
      rw [hpd_q, mul_zero] at hcross
      exact (mul_eq_zero.mp hcross.symm).resolve_left hq3
    exact ⟨notMem_vars_of_pderiv_eq_zero_charZero_M k hpd_q,
      notMem_vars_of_pderiv_eq_zero_charZero_M k hpd_p⟩
  obtain ⟨hq0, hp0⟩ := hnot_var 0 hW0
  obtain ⟨hq2, hp2⟩ := hnot_var 2 hW2
  -- Project `q3, p3` (which depend ONLY on variable `1 : Fin 3`) into `Polynomial K`!
  let toPoly : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ if i = 1 then Polynomial.X else 0)
  let q : Polynomial K := toPoly q3
  let p : Polynomial K := toPoly p3
  have hlift_eq (F : MvPolynomial (Fin 3) K) (h0 : (0 : Fin 3) ∉ F.vars)
      (h2 : (2 : Fin 3) ∉ F.vars) : liftVar (1 : Fin 3) (toPoly F) = F := by
    refine sub_eq_zero.mp ?_
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
    rw [map_sub, eval_liftVar]
    have hto : ∀ G : MvPolynomial (Fin 3) K, (toPoly G).eval (m 1) =
        eval (fun i : Fin 3 ↦ if i = 1 then m 1 else 0) G := fun G ↦ by
      induction G using MvPolynomial.induction_on with
      | C a => simp [toPoly]
      | add a b ha hb => simp [toPoly, ha, hb]
      | mul_X a j ih =>
        simp only [toPoly, map_mul, aeval_X, Polynomial.eval_mul, eval_X] at ih ⊢
        rw [ih]; split_ifs <;> simp
    rw [hto F]
    have heq : eval (fun i : Fin 3 ↦ if i = 1 then m 1 else 0) F = eval m F := by
      refine eval_congr_vars fun i hi ↦ ?_
      fin_cases i
      · exact absurd hi h0
      · simp
      · exact absurd hi h2
    rw [heq, sub_self]
  have hq_lift : liftVar (1 : Fin 3) q = q3 := hlift_eq q3 hq0 hq2
  have hp_lift : liftVar (1 : Fin 3) p = p3 := hlift_eq p3 hp0 hp2
  have hq_ne : q ≠ 0 := fun h0 ↦ hq3 (by rw [← hq_lift, h0, liftVar, map_zero])
  have hcop_pq : ∀ r : Polynomial K, r ∣ p → r ∣ q → IsUnit r := by
    intro r ⟨ap, hap⟩ ⟨aq, haq⟩
    have hrl_q : liftVar (1 : Fin 3) r ∣ q3 :=
      ⟨liftVar (1 : Fin 3) aq, by rw [← hq_lift, haq, liftVar, map_mul]; rfl⟩
    have hrl_p : liftVar (1 : Fin 3) r ∣ p3 :=
      ⟨liftVar (1 : Fin 3) ap, by rw [← hp_lift, hap, liftVar, map_mul]; rfl⟩
    have hu : IsUnit (liftVar (1 : Fin 3) r) := hcop3 _ hrl_q hrl_p
    obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hu
    have h1 := congrArg toPoly hinv
    rw [map_mul, map_one] at h1
    have htolift_all : ∀ s : Polynomial K, toPoly (liftVar (1 : Fin 3) s) = s := fun s ↦ by
      unfold liftVar
      induction s using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, if_pos rfl, Polynomial.algebraMap_eq,
          Polynomial.C_mul_X_pow_eq_monomial]
    rw [htolift_all r] at h1
    exact isUnit_iff_exists_inv.mpr ⟨toPoly inv, h1⟩
  refine ⟨p, q, hq_ne, hcop_pq, fun m ↦ ?_⟩
  have hrel3 : q3 * allDegBeta Q + p3 * allDegAlpha Q = 0 := by
    rw [hα_eq, hβ_neg]; ring
  have he := congrArg (MvPolynomial.eval m) hrel3
  rw [map_zero, map_add, map_mul, map_mul, ← hq_lift, ← hp_lift, eval_liftVar, eval_liftVar] at he
  exact he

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

private theorem wLow_pd_zero_of_clearedGradX_eq_zero_M [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    {p q : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      q.eval (m 1) * eval m (allDegBeta Q) + p.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (v : NonTop4) (hv0 : clearedGradX Q v.1 = 0) :
    ∀ x₀ x₁ x₂ x₃ : K,
      q.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv v (topBSub Q)) +
        p.eval x₂ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv v (topASub Q)) = 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm))
  have hpoly0 : liftVar (2 : Fin 4) q * rename wLowCollapse (pderiv v (topBSub Q)) +
      liftVar (2 : Fin 4) p * rename wLowCollapse (pderiv v (topASub Q)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hcg := congrArg (MvPolynomial.eval x) hv0
    rw [map_zero, eval_clearedGradX Q v.1 x hx] at hcg
    have hpd0 : eval (splitProfX Q x) (pderiv v.1 Q) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hx)
    have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
      funext w; rw [splitProfX_eq_weightFin5]
      unfold extTop4 wLowNonTop wLowCollapse
      fin_cases w <;> rfl
    rw [hprof, eval_pderiv_extTop4_M hMA] at hpd0
    have hqx4 : q.eval (x 2) * x4Val Q x = p.eval (x 2) := by
      have hr := hrel (midTriple x)
      change q.eval (x 2) * eval (midTriple x) (allDegBeta Q) +
        p.eval (x 2) * eval (midTriple x) (allDegAlpha Q) = 0 at hr
      unfold x4Val; field_simp [hx]; linear_combination -hr
    have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [map_add, map_mul, map_mul, eval_liftVar, eval_liftVar, hx_eq,
      eval_rename_wLowCollapse, eval_rename_wLowCollapse]
    have h2 : (![x 0, x 1, x 2, x 3] : Fin 4 → K) 2 = x 2 := rfl
    rw [h2]
    linear_combination q.eval (x 2) * hpd0 -
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv v (topASub Q)) * hqx4
  intro x₀ x₁ x₂ x₃
  have he := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hpoly0
  rw [map_zero, map_add, map_mul, map_mul, eval_liftVar, eval_liftVar,
    eval_rename_wLowCollapse, eval_rename_wLowCollapse] at he
  exact he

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

/-- **Master Theorem M (Universal `topB_φ = 0` Kill — `wronskian2 Q = 0` form, 100% UNCONDITIONAL):**
Pure-kernel Lean 4 theorem (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero external
axioms `(Ext-1)`/`(Ext-2)`).

If `Q` satisfies `SingData Q` over an algebraically closed field `K` of characteristic `0` with:
1. `wronskian2 Q = 0` (so `φ_Q = φ_Q(x₂)` depends only on `x₂`; does **NOT** require `g^Q = 0`),
2. `topB_φ(Q) = 0`, and
3. Single-`W₂`-Zero: `clearedGradX Q (w2V 5) = 0 ∨ clearedGradX Q (w2V 3) = 0` (`w₀₁ = 0 ∨ w₀₃ = 0`),
   plus `wronskian1 Q = 0 → clearedGradX Q (w2V 0) = 0 ∨ clearedGradX Q (w2V 3) = 0`
   (`w₂₃ = 0 ∨ w₀₃ = 0` when `φ_Q` is constant),
then **`False`**! -/
theorem false_of_singData_masterM_of_wronskian2 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hW2 : wronskian2 Q = 0)
    (htopB_phi : ∀ x₀ x₁ x₂ x₃ : K, ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        x4Val Q ![x₀, x₁, x₂, x₃] * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0)
    (hsingleW2 : clearedGradX Q (w2V 5) = 0 ∨ clearedGradX Q (w2V 3) = 0)
    (hconstW2 : wronskian1 Q = 0 → clearedGradX Q (w2V 0) = 0 ∨ clearedGradX Q (w2V 3) = 0) :
    False := by
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  obtain ⟨p, q, hq_ne, hcop_pq, hrel⟩ :=
    exists_coprime_rat_phi_of_wronskian0_wronskian2 h.hα h.hW0 hW2
  have htp_Q := topB_phi_zero_of_x4Val_M h.hα hrel htopB_phi
  have hw01_eq : (w2Sub 0 1 (by decide)).1 = w2V 5 := by decide
  have hw03_eq : (w2Sub 0 3 (by decide)).1 = w2V 3 := by decide
  have hMH : MasterMHyp Q p q := {
    cand := hC
    hq_ne := hq_ne
    hcop_pq := hcop_pq
    wLowA_ne := wLowA_ne_of_allDegAlpha_ne_M hC.multiAffine h.hα
    topB_phi_zero := htp_Q
    wLow_pd_zero := hsingleW2.imp
      (fun h0 ↦ wLow_pd_zero_of_clearedGradX_eq_zero_M hC.multiAffine h.hα hrel
        (w2Sub 0 1 (by decide)) (hw01_eq.symm ▸ h0))
      (fun h0 ↦ wLow_pd_zero_of_clearedGradX_eq_zero_M hC.multiAffine h.hα hrel
        (w2Sub 0 3 (by decide)) (hw03_eq.symm ▸ h0))
  }
  refine false_of_masterMHyp hMH fun ⟨hp0, hq0⟩ ↦ ?_
  -- When `p, q` are both constant, `wronskian1 Q = 0`, giving Single-`W₂`-Zero for `revDirPoly Q`!
  have hp_C : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
  have hq0_ne : q.coeff 0 ≠ 0 := fun h0 ↦ hq_ne (by rw [hq_C, h0, map_zero])
  have hlin3 : C (q.coeff 0) * allDegBeta Q + C (p.coeff 0) * allDegAlpha Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
    have hr := hrel m
    rw [hp_C, hq_C, Polynomial.eval_C, Polynomial.eval_C] at hr
    simpa [map_add, map_mul, eval_C] using hr
  have hW1 : wronskian1 Q = 0 := by
    have hpd := congrArg (pderiv (1 : Fin 3)) hlin3
    simp only [map_zero, map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
      zero_mul, zero_add] at hpd
    have hmul : C (q.coeff 0) * wronskian1 Q = 0 := by
      unfold wronskian1
      linear_combination allDegAlpha Q * hpd - pderiv 1 (allDegAlpha Q) * hlin3
    exact (mul_eq_zero.mp hmul).resolve_left (by simp [hq0_ne])
  have hrev := singData_revDirPoly h
  have hCrev : AllDegCandidate (revDirPoly Q) := (allDegCandidate_of_isBHCCPoly hrev.hQ).1
  have hrel_rev : ∀ m : Fin 3 → K,
      q.eval (m 1) * eval m (allDegBeta (revDirPoly Q)) +
        p.eval (m 1) * eval m (allDegAlpha (revDirPoly Q)) = 0 := fun m ↦ by
    rw [allDegBeta_revDirPoly, allDegAlpha_revDirPoly]; exact hrel m
  have hrev_w2 : clearedGradX (revDirPoly Q) (w2V 5) = 0 ∨ clearedGradX (revDirPoly Q) (w2V 3) = 0 := by
    rw [clearedGradX_revDirPoly, clearedGradX_revDirPoly,
      show revVertex (w2V 5) = w2V 0 by decide, show revVertex (w2V 3) = w2V 3 by decide]
    exact hconstW2 hW1
  exact {
    cand := hCrev
    hq_ne := hq_ne
    hcop_pq := hcop_pq
    wLowA_ne := wLowA_ne_of_allDegAlpha_ne_M hCrev.multiAffine hrev.hα
    topB_phi_zero := topB_phi_zero_revDirPoly_M htp_Q
    wLow_pd_zero := hrev_w2.imp
      (fun h0 ↦ wLow_pd_zero_of_clearedGradX_eq_zero_M hCrev.multiAffine hrev.hα hrel_rev
        (w2Sub 0 1 (by decide)) (hw01_eq.symm ▸ h0))
      (fun h0 ↦ wLow_pd_zero_of_clearedGradX_eq_zero_M hCrev.multiAffine hrev.hα hrel_rev
        (w2Sub 0 3 (by decide)) (hw03_eq.symm ▸ h0))
  }

/-- **Master Theorem M (Universal `topB_φ = 0` Kill — `∑_q g_q^Q = 0` form, 100% UNCONDITIONAL):**
Top-level wrapper taking `∑_{q : Fin 4} ∂_{lagW3 q} Q(splitProfX Q x) = 0` directly. -/
theorem false_of_singData_masterM [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hsumW3 : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      (∑ q : Fin 4, eval (splitProfX Q x) (pderiv (lagW3 q) Q)) = 0)
    (htopB_phi : ∀ x₀ x₁ x₂ x₃ : K, ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        x4Val Q ![x₀, x₁, x₂, x₃] * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0)
    (hsingleW2 : clearedGradX Q (w2V 5) = 0 ∨ clearedGradX Q (w2V 3) = 0)
    (hconstW2 : wronskian1 Q = 0 → clearedGradX Q (w2V 0) = 0 ∨ clearedGradX Q (w2V 3) = 0) :
    False :=
  false_of_singData_masterM_of_wronskian2 h
    (wronskian2_eq_zero_of_sum_pderiv_lagW3_eq_zero h hsumW3) htopB_phi hsingleW2 hconstW2

end MasterM

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z


