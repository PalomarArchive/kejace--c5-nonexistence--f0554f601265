/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMasterCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroClassify
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR3

/-!
# Global Theorem C: Move 1 & Move 2 constancy and global R1/R2/R3 trichotomy

Extracts the derivative-free constancy conclusion of Move 1 (`m1Collapse`, `dmap1`) and
Move 2 (`m2Collapse`, `dmap2`) directly from `MasterMCore` (`collapse_bL0`,
`exists_alive_factorization`, `dead_slice_wronskians`), transports them under `revDirPoly`,
closes global `P = 0` via `false_of_global_P_zero`, and combines with `singData_zero_cert`
and `pencil03_reduction` to establish the global trichotomy `IsGlobalR1 Q ∨ IsGlobalR2 Q ∨ IsGlobalR3 Q`.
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

/-! ## Section 1: Small polynomial & `polyInVar` helpers -/

private def liftVarM {σ : Type*} (v : σ) (f : Polynomial K) : MvPolynomial σ K :=
  Polynomial.aeval (X v : MvPolynomial σ K) f

private theorem eval_liftVarM {σ : Type*} (v : σ) (f : Polynomial K) (g : σ → K) :
    eval g (liftVarM v f) = f.eval (g v) := by
  unfold liftVarM
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem rename_liftVarM {σ τ : Type*} (e : σ → τ) (v : σ) (f : Polynomial K) :
    rename e (liftVarM v f) = liftVarM (e v) f := by
  unfold liftVarM
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private theorem liftVarM_ne_zero [Infinite K] {σ : Type*} [DecidableEq σ] (v : σ)
    {f : Polynomial K} (hf : f ≠ 0) : liftVarM v f ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ : ∃ t : K, f.eval t ≠ 0 := by
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    exact ⟨t, fun h ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr h))⟩
  have he := congrArg (MvPolynomial.eval (fun _ : σ ↦ t)) h0
  rw [eval_liftVarM, map_zero] at he
  exact ht he

private theorem vars_liftVarM_subset {σ : Type*} [DecidableEq σ] (v : σ) (f : Polynomial K) :
    (liftVarM v f).vars ⊆ {v} := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    intro u hu
    rw [liftVarM, map_add] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
    · exact hp h1
    · exact hq h2
  | monomial n a =>
    intro u hu
    rw [liftVarM, Polynomial.aeval_monomial] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h1 | h2
    · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at h1
      exact False.elim (Finset.notMem_empty u h1)
    · have h3 := MvPolynomial.vars_pow (X v : MvPolynomial σ K) n h2
      rwa [MvPolynomial.vars_X] at h3

private theorem polyInVar_pderiv_eq_derivative {σ : Type*} [DecidableEq σ]
    (k : σ) (g : σ → K) (F : MvPolynomial σ K) :
    polyInVar k g (pderiv k F) = (polyInVar k g F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [polyInVar, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    unfold polyInVar at hp hq ⊢
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hp, hq]
  | mul_X p j ih =>
    unfold polyInVar at ih ⊢
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul (aeval (update (fun u ↦ Polynomial.C (g u)) k Polynomial.X)),
      Polynomial.derivative_mul, MvPolynomial.pderiv_X, ih]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same, map_one, mul_one, MvPolynomial.aeval_X,
        Function.update_self, Polynomial.derivative_X]
      ring
    · simp only [Pi.single_eq_of_ne hjk, map_zero, mul_zero, zero_add,
        MvPolynomial.aeval_X, Function.update_of_ne hjk, Polynomial.derivative_C]
      ring

/-- Chain rule for `pderiv v (rename f P)` over a finite variable set. -/
private theorem pderiv_rename_sum {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (v : τ) (P : MvPolynomial σ K) :
    pderiv v (rename f P) =
      ∑ u ∈ Finset.univ.filter (fun u : σ ↦ f u = v), rename f (pderiv u P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, ih,
      map_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    by_cases hfi : f i = v
    · rw [hfi, Pi.single_eq_same, mul_one]
      symm
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_one, mul_one]
      · intro b _ hbi
        rw [Pi.single_eq_of_ne (Ne.symm hbi), map_zero, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩))
    · rw [Pi.single_eq_of_ne hfi, mul_zero]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbi : i ≠ b := fun h ↦ hfi (h ▸ (Finset.mem_filter.mp hb).2)
      rw [Pi.single_eq_of_ne hbi, map_zero, mul_zero]

private theorem pderiv_rename_of_inj_on_vars {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq τ] (f : σ → τ) (v : σ) (P : MvPolynomial σ K)
    (huniq : ∀ u ∈ P.vars, f u = f v → u = v) :
    pderiv (f v) (rename f P) = rename f (pderiv v P) := by
  rw [pderiv_rename_sum]
  by_cases hv : v ∈ P.vars
  · rw [Finset.sum_eq_single v]
    · intro u hu huv
      have hfu : f u = f v := (Finset.mem_filter.mp hu).2
      have hnot : u ∉ P.vars := fun hm ↦ huv (huniq u hm hfu)
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩))
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hv, map_zero]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hfu : f u = f v := (Finset.mem_filter.mp hu).2
    have hnot : u ∉ P.vars := fun hm ↦ hv (huniq u hm hfu ▸ hm)
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero]

private theorem eval_extTop4_eq_mv [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hupd : extTop4 g t = update (extTop4 g 0) top4V t := by
    funext v; unfold extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [hupd, eval_update_linear (hMA top4V), eval_evalZeroVar, eval_topBSub_eq_eval_killVarBT,
    eval_killVarBT, eval_topASub_eq_eval_pderiv]

private theorem eval_pderiv_extTop4_mv [Infinite K] {Q : MvPolynomial (Vertex 4) K}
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
  rw [hupd 1, eval_extTop4_eq_mv hMA] at hQ1
  rw [hupd 0, eval_extTop4_eq_mv hMA] at hQ0
  have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
  have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
  have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
  have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

private theorem allDegA_ne_zero_mv {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegA Q ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
    unfold allDegA
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.pderiv_C]
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        rw [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, ih, smul_eq_mul,
          smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        ring
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
    (h1.symm.trans (map_zero _).symm))

/-- Uniform degree-1 cleared gradient polynomial `α(x₁,x₂,x₃) B_v(W_low) - β(x₁,x₂,x₃) A_v(W_low)`. -/
def grad1 (Q : MvPolynomial (Vertex 4) K) (v : NonTop4) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) * rename wLowCollapse (pderiv v (topBSub Q)) -
    rename Fin.succ (allDegBeta Q) * rename wLowCollapse (pderiv v (topASub Q))

theorem eval_grad1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : NonTop4) (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval x (grad1 Q v) =
      eval (midTriple x) (allDegAlpha Q) * eval (splitProfX Q x) (pderiv v.1 Q) := by
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  have hwLow : x ∘ wLowCollapse = wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; unfold wLowNonTop; rw [Function.comp_apply]; generalize wLowCollapse u = i
    fin_cases i <;> rfl
  have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w
    rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse
    fin_cases w <;> rfl
  rw [hprof, eval_pderiv_extTop4_mv hMA]
  unfold grad1 x4Val
  rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, hmid, hwLow]
  field_simp [hαx]
  ring

/-! ## Section 2: Move 1 & Move 2 constancy Wronskians from `MasterMCore` -/

private theorem bL0_lower0_eq_mv : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) = lowerInitSub 0 (topProfCollapse u) := by decide

private theorem bL0_lower0_phi_zero_mv [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q) :
    liftVarM (w2Init 1 2 (by decide)) q * rename bL0Collapse (lowerB4 (polyFn Q) 0) +
      liftVarM (w2Init 1 2 (by decide)) p * rename bL0Collapse (lowerA4 (polyFn Q) 0) = 0 := by
  rw [lowerB4_eq_rename_topBSub h.cand.multiAffine, rename_lowerA4_eq h.cand.multiAffine,
    rename_rename]
  have hcomp : bL0Collapse ∘ lowerInitSub 0 = lowerInitSub 0 ∘ topProfCollapse :=
    funext bL0_lower0_eq_mv
  rw [hcomp, ← rename_rename, ← rename_rename]
  have hL0 : lowerInitSub 0 (w2Sub 0 1 (by decide)) = w2Init 1 2 (by decide) := by decide
  rw [← hL0, ← rename_liftVarM (lowerInitSub 0), ← rename_liftVarM (lowerInitSub 0),
    ← map_mul, ← map_mul, ← map_add]
  have htp : liftVarM (w2Sub 0 1 (by decide)) q * rename topProfCollapse (topBSub Q) +
      liftVarM (w2Sub 0 1 (by decide)) p * rename topProfCollapse (topASub Q) = 0 :=
    h.topProf_phi_zero
  rw [htp, map_zero]

private theorem phi_lowerZ0_eq_mv [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {p q : Polynomial K} (h : MasterMCore Q p q)
    {φ : InitialVertex 4 → InitialVertex 4} (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
    (hφ_x2 : φ (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide))
    (a : InitialData 4 K)
    (hA0 : eval (a ∘ φ) (lowerA4 (polyFn Q) 0) ≠ 0)
    (hqx2 : q.eval (a (w2Init 1 2 (by decide))) ≠ 0) :
    lowerZ Q id (a ∘ φ) 0 =
      p.eval (a (w2Init 1 2 (by decide))) / q.eval (a (w2Init 1 2 (by decide))) := by
  have hrel : liftVarM (w2Init 1 2 (by decide)) q * rename φ (lowerB4 (polyFn Q) 0) +
      liftVarM (w2Init 1 2 (by decide)) p * rename φ (lowerA4 (polyFn Q) 0) = 0 := by
    have h1 := congrArg (rename φ) (bL0_lower0_phi_zero_mv h)
    rw [map_zero, map_add, map_mul, map_mul, rename_liftVarM, rename_liftVarM, hφ_x2,
      rename_rename, rename_rename] at h1
    have hc : φ ∘ bL0Collapse = φ := funext fun w ↦ (hφ_comp w).symm
    rwa [hc] at h1
  have hev := congrArg (MvPolynomial.eval a) hrel
  rw [map_zero, map_add, map_mul, map_mul, eval_liftVarM, eval_liftVarM, eval_rename,
    eval_rename] at hev
  unfold lowerZ; simp only [Function.comp_id]
  rw [div_eq_div_iff hA0 hqx2]
  linear_combination -hev

private theorem wt_ins_lt4_of_ne_w3_mv :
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

private def s1D1Finset_mv : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
    w2Sub 1 2 (by decide), w3Sub 0}

private def s1D2Finset_mv : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 3 (by decide),
    w2Sub 1 2 (by decide), w3Sub 0}

private def invM1_mv (w : InitialVertex 4) : NonTop4 :=
  if w = m1Collapse (lowerInitSub 2 bSub) then bSub
  else if w = m1Collapse (lowerInitSub 2 (w1Sub 0)) then w1Sub 0
  else if w = m1Collapse (lowerInitSub 2 (w1Sub 1)) then w1Sub 1
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 0 1 (by decide))) then w2Sub 0 1 (by decide)
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 0 2 (by decide))) then w2Sub 0 2 (by decide)
  else if w = m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))) then w2Sub 1 2 (by decide)
  else w3Sub 0

private def invM2_mv (w : InitialVertex 4) : NonTop4 :=
  if w = m2Collapse (lowerInitSub 1 bSub) then bSub
  else if w = m2Collapse (lowerInitSub 1 (w1Sub 0)) then w1Sub 0
  else if w = m2Collapse (lowerInitSub 1 (w1Sub 1)) then w1Sub 1
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 0 1 (by decide))) then w2Sub 0 1 (by decide)
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 0 3 (by decide))) then w2Sub 0 3 (by decide)
  else if w = m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))) then w2Sub 1 2 (by decide)
  else w3Sub 0

private theorem invM1_left_mv : ∀ a : NonTop4,
    (a ≠ w3Sub 1 ∧ a ≠ w3Sub 2 ∧ a ≠ w3Sub 3) → s1Collapse4 a = a → dmap1 a = a →
    invM1_mv (m1Collapse (lowerInitSub 2 a)) = a := fun a ha hsa hda ↦ by
  have hmem : a ∈ s1D1Finset_mv :=
    (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → dmap1 v = v → v ∈ s1D1Finset_mv by decide) a ha hsa hda
  exact (show ∀ v ∈ s1D1Finset_mv, invM1_mv (m1Collapse (lowerInitSub 2 v)) = v by decide) a hmem

private theorem invM2_left_mv : ∀ a : NonTop4,
    (a ≠ w3Sub 1 ∧ a ≠ w3Sub 2 ∧ a ≠ w3Sub 3) → s1Collapse4 a = a → dmap2 a = a →
    invM2_mv (m2Collapse (lowerInitSub 1 a)) = a := fun a ha hsa hda ↦ by
  have hmem : a ∈ s1D2Finset_mv :=
    (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
      s1Collapse4 v = v → dmap2 v = v → v ∈ s1D2Finset_mv by decide) a ha hsa hda
  exact (show ∀ v ∈ s1D2Finset_mv, invM2_mv (m2Collapse (lowerInitSub 1 v)) = v by decide) a hmem

private theorem m1_L_inj_mv : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap1 u = u → dmap1 v = v →
    m1Collapse (lowerInitSub 2 u) = m1Collapse (lowerInitSub 2 v) → u = v :=
  fun u v hu hv hsu hsv hdu hdv heq ↦ by
    rw [← invM1_left_mv u (by simpa using hu) hsu hdu,
      ← invM1_left_mv v (by simpa using hv) hsv hdv, heq]

private theorem m2_L_inj_mv : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap2 u = u → dmap2 v = v →
    m2Collapse (lowerInitSub 1 u) = m2Collapse (lowerInitSub 1 v) → u = v :=
  fun u v hu hv hsu hsv hdu hdv heq ↦ by
    rw [← invM2_left_mv u (by simpa using hu) hsu hdu,
      ← invM2_left_mv v (by simpa using hv) hsv hdv, heq]

set_option maxHeartbeats 1200000 in
/-- Single-move constancy helper extracted so each move instantiation stays fast. -/
private theorem move_wron_core [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K} (h : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hα_sub : ∀ u ∈ α.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_not_y0 : w3Sub 0 ∉ hS.vars)
    (hwLow_hS : rename wLowCollapse hS ≠ 0)
    (hwLow_α : rename wLowCollapse α ≠ 0)
    (r m0 : Fin 5) (hr : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
    (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
    (hφ_x2 : φ (w2Init 1 2 (by decide)) = w2Init 1 2 (by decide))
    (hφ_w1 : φ (upperInitMap r (w1Sub 1)) = w2Init 1 2 (by decide))
    (hφ_A_ne : ∀ m : Fin 5, rename φ (lowerA4 (polyFn Q) m) ≠ 0)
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
    (hdmap_wLow : ∀ u, wLowCollapse (dmap u) = wLowCollapse u)
    (hφ_agree : ∀ m : Fin 5, m ≠ 0 → m ≠ r → ∀ u : NonTop4,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      φ (lowerInitSub m u) = φ (lowerInitSub m0 (dmap (s1Collapse4 u))))
    (hφ_L_inj : ∀ u v : NonTop4,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u → s1Collapse4 v = v → dmap u = u → dmap v = v →
      φ (lowerInitSub m0 u) = φ (lowerInitSub m0 v) → u = v)
    (hφ_m0_wt : ∀ u : NonTop4, Cube.weight (φ (lowerInitSub m0 u)).1 = Cube.weight u.1)
    (v : NonTop4)
    (hv_n3 : v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4))
    (hv_s1 : s1Collapse4 v = v) (hv_dm : dmap v = v)
    (hv_not_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ φ (lowerInitSub m0 v)) :
    pderiv v (rename dmap α) * rename dmap β -
      rename dmap α * pderiv v (rename dmap β) = 0 := by
  classical
  have hMA := h.cand.multiAffine
  have hpd_s1_y0 (R : MvPolynomial NonTop4 K) :
      pderiv (w3Sub 0) (rename s1Collapse4 R) = rename s1Collapse4 (pderiv (w3Sub 0) R) := by
    have h1 := pderiv_rename_of_unique_preimage' s1Collapse4 (w3Sub 0) (by decide) R
    rwa [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
  have hBs1_ne : rename s1Collapse4 (topBSub Q) ≠ 0 := fun h0 ↦ hWy0 (by
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul, ← hpd_s1_y0, ← hpd_s1_y0, h0, map_zero, mul_zero, mul_zero,
      sub_self])
  have hW_ab_y0 :
      rename s1Collapse4 (wronskianSub Q (w3Sub 0)) =
        hS * hS * (pderiv (w3Sub 0) α * β - α * pderiv (w3Sub 0) β) := by
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul, ← hpd_s1_y0, ← hpd_s1_y0, hAeq, hBeq,
      Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hdeg_s1_y0 : (rename s1Collapse4 (topASub Q)).degreeOf (w3Sub 0) ≤ 1 ∧
      (rename s1Collapse4 (topBSub Q)).degreeOf (w3Sub 0) ≤ 1 := by
    have himp : ∀ y, s1Collapse4 y = s1Collapse4 (w3Sub 0) → y = w3Sub 0 := by decide
    refine ⟨?_, ?_⟩
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub Q) (w3Sub 0) himp
      rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
      exact h1.trans (degreeOf_topASub_le_one hMA (w3Sub 0))
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub Q) (w3Sub 0) himp
      rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
      exact h1.trans (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hdegα0 : α.degreeOf (w3Sub 0) ≤ 1 :=
    (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans hdeg_s1_y0.1
  have hdegβ0 : β.degreeOf (w3Sub 0) ≤ 1 :=
    (degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans hdeg_s1_y0.2
  let Qα : MvPolynomial NonTop4 K :=
    liftVarM (w1Sub 1) q * evalZeroVar (w3Sub 0) α + liftVarM (w1Sub 1) p * pderiv (w3Sub 0) α
  let Qβ : MvPolynomial NonTop4 K :=
    liftVarM (w1Sub 1) q * evalZeroVar (w3Sub 0) β + liftVarM (w1Sub 1) p * pderiv (w3Sub 0) β
  have hQα_or_Qβ : Qα ≠ 0 ∨ Qβ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hmul : liftVarM (w1Sub 1) q * (pderiv (w3Sub 0) α * evalZeroVar (w3Sub 0) β -
        evalZeroVar (w3Sub 0) α * pderiv (w3Sub 0) β) = 0 := by
      dsimp only [Qα, Qβ] at hboth
      linear_combination pderiv (w3Sub 0) α * hboth.2 - pderiv (w3Sub 0) β * hboth.1
    have hw0 := (mul_eq_zero.mp hmul).resolve_left (liftVarM_ne_zero (w1Sub 1) h.hq_ne)
    have halg : pderiv (w3Sub 0) α * β - α * pderiv (w3Sub 0) β =
        pderiv (w3Sub 0) α * evalZeroVar (w3Sub 0) β -
        evalZeroVar (w3Sub 0) α * pderiv (w3Sub 0) β := by
      linear_combination pderiv (w3Sub 0) α * eq_X_mul_pderiv_add_evalZeroVar hdegβ0 -
        pderiv (w3Sub 0) β * eq_X_mul_pderiv_add_evalZeroVar hdegα0
    exact hWy0 (by rw [hW_ab_y0, halg, hw0, mul_zero])
  let α₁ := rename dmap α
  let β₁ := rename dmap β
  let α₁_L := rename (φ ∘ lowerInitSub m0) α₁
  let β₁_L := rename (φ ∘ lowerInitSub m0) β₁
  let w3Diag : NonTop4 → NonTop4 := fun u ↦
    if u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 then w3Sub 0 else u
  have hα₁_L_ne : α₁_L ≠ 0 := by
    intro h0
    have hα₁_wLow : rename wLowCollapse α₁ ≠ 0 := by
      dsimp only [α₁]; rw [rename_rename, (funext hdmap_wLow : wLowCollapse ∘ dmap = wLowCollapse)]
      exact hwLow_α
    apply hα₁_wLow
    have hc : wLowCollapse = (fun w : InitialVertex 4 ↦
        ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘ (φ ∘ lowerInitSub m0) :=
      funext fun u ↦ Fin.ext (hφ_m0_wt u).symm
    rw [hc, ← rename_rename]
    dsimp only [α₁_L] at h0
    rw [h0, map_zero]
  have hzm_common (a : InitialData 4 K)
      (haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0)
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
    have hAs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) =
        eval (a ∘ φ ∘ lowerInitSub m) (hS * α) := by
      rw [← hAeq, eval_rename]; exact congrArg (fun f ↦ eval f (topASub Q)) hcomp_s1
    have hBs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) =
        eval (a ∘ φ ∘ lowerInitSub m) (hS * β) := by
      rw [← hBeq, eval_rename]; exact congrArg (fun f ↦ eval f (topBSub Q)) hcomp_s1
    have hAm_ne : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      have := haA m; rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
    rw [hAs1_m, map_mul] at hAm_ne
    have hhS_m : eval (a ∘ φ ∘ lowerInitSub m) hS ≠ 0 := left_ne_zero_of_mul hAm_ne
    have hα_eq : eval (a ∘ φ ∘ lowerInitSub m) α = eval a α₁_L := by
      dsimp only [α₁_L, α₁]; rw [eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      obtain ⟨hn3, hs1⟩ := hα_sub u hu
      dsimp only [Function.comp_apply]; rw [hφ_agree m hm0 hmr u hn3, hs1]
    have hβ_eq : eval (a ∘ φ ∘ lowerInitSub m) β = eval a β₁_L := by
      dsimp only [β₁_L, β₁]; rw [eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      obtain ⟨hn3, hs1⟩ := hβ_sub u hu
      dsimp only [Function.comp_apply]; rw [hφ_agree m hm0 hmr u hn3, hs1]
    change -eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) /
      eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) = _
    rw [hAs1_m, hBs1_m, map_mul, map_mul, hα_eq, hβ_eq]
    field_simp [hhS_m]
  let Q_nz : MvPolynomial NonTop4 K := if Qα ≠ 0 then Qα else Qβ
  have hQ_nz_ne : Q_nz ≠ 0 := by
    dsimp only [Q_nz]; split_ifs with h1; exact h1; exact hQα_or_Qβ.resolve_left h1
  have hQ_nz_vars : ∀ u ∈ Q_nz.vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := by
    have hle2 : ∀ w : NonTop4, w ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        w ≠ w3Sub 0 → Cube.weight w.1 ≤ 2 := by decide
    have hsub_one (R : MvPolynomial NonTop4 K)
        (hR : ∀ u ∈ R.vars,
          u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
        (hRdeg : R.degreeOf (w3Sub 0) ≤ 1) :
        ∀ u ∈ (liftVarM (w1Sub 1) q * evalZeroVar (w3Sub 0) R +
            liftVarM (w1Sub 1) p * pderiv (w3Sub 0) R).vars,
          Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := fun u hu ↦ by
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | he0
        · rw [Finset.mem_singleton.mp (vars_liftVarM_subset (w1Sub 1) q hq')]; decide
        · have hr' := hR u (vars_evalZeroVar_subset _ _ he0)
          exact ⟨hle2 u hr'.1 (fun e ↦ notMem_vars_evalZeroVar (w3Sub 0) R (e ▸ he0)), hr'.2⟩
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hp0
        · rw [Finset.mem_singleton.mp (vars_liftVarM_subset (w1Sub 1) p hp')]; decide
        · have hr' := hR u (vars_pderiv_sub _ _ hp0)
          exact ⟨hle2 u hr'.1 (fun e ↦ notMem_vars_pderiv_of_degreeOf_le_one hRdeg (e ▸ hp0)),
            hr'.2⟩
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
    have hcl : ∀ w : NonTop4, w ≠ w3Sub 0 → ¬ (w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3) →
        Cube.weight w.1 ≤ 2 := by decide
    exact hcl (s1Collapse4 y) hne0 hx_not123
  have hGQ_ne : G_hS * Q_nz ≠ 0 := mul_ne_zero hGhS_ne hQ_nz_ne
  have hGQ_vars : ∀ u ∈ (G_hS * Q_nz).vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u :=
    fun u hu ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu)).elim (hGhS_vars u) (hQ_nz_vars u)
  let G_U : MvPolynomial (InitialVertex 4) K := rename (φ ∘ upperInitMap r) (G_hS * Q_nz)
  have hGU_ne : G_U ≠ 0 := by
    intro h0; apply hGQ_ne
    let S := {u : NonTop4 // u ∈ (G_hS * Q_nz).vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
      (p := G_hS * Q_nz) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinj : Injective (fun u : S ↦ φ (upperInitMap r u.1)) := fun a b hab ↦
      Subtype.ext (hφ_U_inj a.1 b.1 (hGQ_vars a.1 a.2).1 (hGQ_vars b.1 b.2).1
        (hGQ_vars a.1 a.2).2 (hGQ_vars b.1 b.2).2 hab)
    dsimp only [G_U] at h0; rw [← hP', rename_rename] at h0
    rw [← hP', rename_injective _ hinj (h0.trans (map_zero _).symm), map_zero]
  let H_tot : MvPolynomial (InitialVertex 4) K :=
    G_U * liftVarM (w2Init 1 2 (by decide)) q * ∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)
  have hH_ne : H_tot ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGU_ne (liftVarM_ne_zero _ h.hq_ne))
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hφ_A_ne m)
  obtain ⟨hUA, hUB⟩ := collapse_bL0 h hWy0 r hr
  have hroot_on_H (a : InitialData 4 K) (ha : eval a H_tot ≠ 0) :
      let z := -eval a β₁_L / eval a α₁_L
      (polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS)).eval z = 0 ∧
      polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
    dsimp only [H_tot] at ha
    rw [map_mul, map_mul, eval_liftVarM, map_prod] at ha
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
      rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topASub_le_one hMA) (a ∘ φ)
        (fun m _ ↦ haA m)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
    have hB_up0 : eval (upperProf Q (a ∘ φ) r) (topBSub Q) = 0 := by
      have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
      have h0 := congrArg (MvPolynomial.eval a) (show rename φ (clearedUpperEval Q r (topBSub Q)) = 0 by
        rw [hc, ← rename_rename, hUB, map_zero])
      rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topBSub_le_one hMA) (a ∘ φ)
        (fun m _ ↦ haA m)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
    have hup_s1 : upperProf Q (a ∘ φ) r ∘ s1Collapse4 = upperProf Q (a ∘ φ) r := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hle : Cube.weight u.1 ≤ 2
      · have hw1 := upperInitMap_weight_lt4 r u hle
        have hw2 := upperInitMap_weight_lt4 r (s1Collapse4 u)
          ((show ∀ w : NonTop4, Cube.weight w.1 ≤ 2 → Cube.weight (s1Collapse4 w).1 ≤ 2 by decide) u hle)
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
      exact phi_lowerZ0_eq_mv h hφ_comp hφ_x2 a (haA 0) hqx2
    have hw1_up : upperProf Q (a ∘ φ) r (w1Sub 1) = a (w2Init 1 2 (by decide)) := by
      have hw := upperInitMap_weight_lt4 r (w1Sub 1) (by decide)
      rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
      have h1 : (⟨Fin.insertNth r true (w1Sub 1).1, hw⟩ : InitialVertex 4) =
          upperInitMap r (w1Sub 1) := by unfold upperInitMap; rw [dite_eq_left hw]
      rw [h1, hφ_w1]
    have hhS_up0 : eval (upperProf Q (a ∘ φ) r) hS = 0 := by
      have hev_lin (R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf (w3Sub 0) ≤ 1) :
          q.eval (a (w2Init 1 2 (by decide))) * eval (upperProf Q (a ∘ φ) r) R =
            eval (upperProf Q (a ∘ φ) r) (liftVarM (w1Sub 1) q * evalZeroVar (w3Sub 0) R +
              liftVarM (w1Sub 1) p * pderiv (w3Sub 0) R) := by
        have hlin := eval_update_linear hRdeg (upperProf Q (a ∘ φ) r)
          (upperProf Q (a ∘ φ) r (w3Sub 0))
        rw [update_eq_self, hz0_up] at hlin
        rw [map_add, map_mul, map_mul, eval_liftVarM, eval_liftVarM, hw1_up, hlin]
        field_simp [hqx2]
      dsimp only [Q_nz] at hQ_up_ev; split_ifs at hQ_up_ev
      · have hα_ne_up : eval (upperProf Q (a ∘ φ) r) α ≠ 0 := fun h0 ↦ hQ_up_ev (by
          have := hev_lin α hdegα0; rw [h0, mul_zero] at this; exact this.symm)
        exact (mul_eq_zero.mp hA_fac).resolve_right hα_ne_up
      · have hβ_ne_up : eval (upperProf Q (a ∘ φ) r) β ≠ 0 := fun h0 ↦ hQ_up_ev (by
          have := hev_lin β hdegβ0; rw [h0, mul_zero] at this; exact this.symm)
        exact (mul_eq_zero.mp hB_fac).resolve_right hβ_ne_up
    rw [eval_polyInVar, eval_rename]
    have harg_hS : update (upperProf Q (a ∘ φ) r) (w3Sub 0) (-eval a β₁_L / eval a α₁_L) ∘
        w3Diag = update (upperProf Q (a ∘ φ) r) (w3Sub 0) (-eval a β₁_L / eval a α₁_L) := by
      funext u; dsimp only [Function.comp_apply, w3Diag]
      by_cases h123 : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3
      · rw [if_pos h123, update_self]
        have hne0 : u ≠ w3Sub 0 := by rcases h123 with rfl | rfl | rfl <;> decide
        rw [update_of_ne hne0]
        have hnotlt : ¬ Cube.weight (Fin.insertNth r true u.1) < 4 := by
          have hwt : ∀ (m : Fin 5) (w : Vertex 4),
              Cube.weight (Fin.insertNth m true w : Vertex 5) = Cube.weight w + 1 := by decide
          rw [hwt]; rcases h123 with rfl | rfl | rfl <;> decide
        obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hnotlt
        have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
          hne0 (heq.trans (by rw [h0, upSlot_zero_eq_w3Sub_0 r hr]))
        rw [heq, upperProf_upSlot _ _ hne]
        exact (hzm_common a haA _ hm0 hne).symm
      · rw [if_neg h123]
    rw [harg_hS, eval_update_of_notMem hhS_not_y0, hhS_up0]
  let e : InitialVertex 4 := φ (lowerInitSub m0 v)
  have hp_indep (a : InitialData 4 K) (t : K) :
      polyInVar (w3Sub 0) (upperProf Q (update a e t ∘ φ) r) (rename w3Diag hS) =
        polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) := by
    refine Polynomial.funext fun z ↦ ?_
    rw [eval_polyInVar, eval_polyInVar, eval_rename, eval_rename]
    refine eval_congr_vars fun u _ ↦ ?_
    dsimp only [Function.comp_apply, w3Diag]
    by_cases h123 : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3
    · rw [if_pos h123, update_self, update_self]
    · rw [if_neg h123]
      by_cases hu0 : u = w3Sub 0
      · subst hu0; simp
      · rw [update_of_ne hu0, update_of_ne hu0]
        have hwt : Cube.weight (Fin.insertNth r true u.1) < 4 :=
          wt_ins_lt4_of_ne_w3_mv r u hu0 h123
        rw [upperProf_of_lt _ _ _ _ hwt, upperProf_of_lt _ _ _ _ hwt]
        dsimp only [Function.comp_apply]
        exact update_of_ne (hv_not_U u hwt) t a
  obtain ⟨G_e, hGe_ne, _, _, hGe_slice⟩ := exists_slice_guard_ne_zero e hH_ne
  obtain ⟨G_α, hGα_ne, _, _, hGα_slice⟩ := exists_slice_guard_ne_zero e hα₁_L_ne
  have hW_L : pderiv e α₁_L * β₁_L - α₁_L * pderiv e β₁_L = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero hGe_ne hGα_ne) fun a ha ↦ ?_
    rw [map_mul] at ha
    have hq_ne : polyInVar e a H_tot ≠ 0 := hGe_slice a (left_ne_zero_of_mul ha)
    have hden_ne : polyInVar e a α₁_L ≠ 0 := hGα_slice a (right_ne_zero_of_mul ha)
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, (polyInVar e a H_tot).eval t₀ ≠ 0 := by
      obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (polyInVar e a H_tot).roots.toFinset
      exact ⟨t₀, fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))⟩
    have hp_ne : polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
      rw [eval_polyInVar] at ht₀
      have hp0 := (hroot_on_H (update a e t₀) ht₀).2
      rwa [hp_indep a t₀] at hp0
    have hrat := const_ratio_or_eval_zero_of_rat_sweep
      (polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS))
      (-polyInVar e a β₁_L) (polyInVar e a α₁_L)
      (polyInVar e a H_tot) hden_ne hq_ne fun t _ hqt ↦ by
        rw [eval_polyInVar] at hqt
        have hrt := (hroot_on_H (update a e t) hqt).1
        rw [hp_indep a t] at hrt
        have hnum : (-polyInVar e a β₁_L).eval t = -eval (update a e t) β₁_L := by
          rw [Polynomial.eval_neg, eval_polyInVar]
        have hden' : (polyInVar e a α₁_L).eval t = eval (update a e t) α₁_L :=
          eval_polyInVar e a α₁_L t
        rw [hnum, hden']; exact hrt
    obtain ⟨c, hc⟩ := hrat.resolve_left hp_ne
    have hcd := congrArg Polynomial.derivative hc
    rw [Polynomial.derivative_neg, Polynomial.derivative_C_mul] at hcd
    have hw_poly : (polyInVar e a α₁_L).derivative * polyInVar e a β₁_L -
        polyInVar e a α₁_L * (polyInVar e a β₁_L).derivative = 0 := by
      linear_combination -(polyInVar e a α₁_L).derivative * hc + polyInVar e a α₁_L * hcd
    have hev := congrArg (fun f : Polynomial K ↦ f.eval (a e)) hw_poly
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      ← polyInVar_pderiv_eq_derivative, eval_polyInVar, update_eq_self] at hev
    simpa only [map_sub, map_mul] using hev
  have hα₁_vars : ∀ u ∈ α₁.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u ∧ dmap u = u :=
    fun u hu ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (vars_rename dmap α hu)
      have hpr := hdmap_pres x (hα_sub x hx).1 (hα_sub x hx).2
      exact ⟨hpr.1, hpr.2, hdmap_idem x⟩
  have hβ₁_vars : ∀ u ∈ β₁.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u ∧ dmap u = u :=
    fun u hu ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (vars_rename dmap β hu)
      have hpr := hdmap_pres x (hβ_sub x hx).1 (hβ_sub x hx).2
      exact ⟨hpr.1, hpr.2, hdmap_idem x⟩
  have hpdα : pderiv e α₁_L = rename (φ ∘ lowerInitSub m0) (pderiv v α₁) :=
    pderiv_rename_of_inj_on_vars (φ ∘ lowerInitSub m0) v α₁ fun u hu heq ↦
      hφ_L_inj u v (hα₁_vars u hu).1 hv_n3 (hα₁_vars u hu).2.1 hv_s1 (hα₁_vars u hu).2.2 hv_dm heq
  have hpdβ : pderiv e β₁_L = rename (φ ∘ lowerInitSub m0) (pderiv v β₁) :=
    pderiv_rename_of_inj_on_vars (φ ∘ lowerInitSub m0) v β₁ fun u hu heq ↦
      hφ_L_inj u v (hβ₁_vars u hu).1 hv_n3 (hβ₁_vars u hu).2.1 hv_s1 (hβ₁_vars u hu).2.2 hv_dm heq
  rw [hpdα, hpdβ, ← map_mul, ← map_mul, ← map_sub] at hW_L
  set W := pderiv v α₁ * β₁ - α₁ * pderiv v β₁
  have hW_vars : ∀ u ∈ W.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u ∧ dmap u = u :=
    fun u hu ↦ by
      rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · exact hα₁_vars u (vars_pderiv_sub _ _ h1a)
        · exact hβ₁_vars u h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · exact hα₁_vars u h2a
        · exact hβ₁_vars u (vars_pderiv_sub _ _ h2b)
  let S := {u : NonTop4 // u ∈ W.vars}
  obtain ⟨W', hW'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := W)
    (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hinjS : Injective (fun u : S ↦ φ (lowerInitSub m0 u.1)) := fun a b hab ↦
    Subtype.ext (hφ_L_inj a.1 b.1 (hW_vars a.1 a.2).1 (hW_vars b.1 b.2).1
      (hW_vars a.1 a.2).2.1 (hW_vars b.1 b.2).2.1 (hW_vars a.1 a.2).2.2 (hW_vars b.1 b.2).2.2 hab)
  rw [← hW', rename_rename] at hW_L
  rw [← hW', rename_injective _ hinjS (hW_L.trans (map_zero _).symm), map_zero]

/-- **Derivative-free Move Constancy Engine:**
Given an alive slice factorization `A|_S = hS * α`, `B|_S = hS * β` under `MasterMCore`,
both Move 1 (`dmap1`) and Move 2 (`dmap2`) make `-β/α` constant along the three swept
directions (`bSub`, `w1Sub 0`, and `w2Sub 0 2` / `w2Sub 0 1`), expressed as exact polynomial
Wronskian-zero identities on `rename dmap1 α, rename dmap1 β` and
`rename dmap2 α, rename dmap2 β`. -/
theorem move_constancy_wronskian [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K} (h : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hα_sub : ∀ u ∈ α.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars,
      u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_not_y0 : w3Sub 0 ∉ hS.vars)
    (hwLow_hS : rename wLowCollapse hS ≠ 0)
    (hwLow_α : rename wLowCollapse α ≠ 0) :
    (∀ v ∈ ({bSub, w1Sub 0, w2Sub 0 2 (by decide)} : Finset NonTop4),
      pderiv v (rename dmap1 α) * rename dmap1 β -
        rename dmap1 α * pderiv v (rename dmap1 β) = 0) ∧
    (∀ v ∈ ({bSub, w1Sub 0, w2Sub 0 1 (by decide)} : Finset NonTop4),
      pderiv v (rename dmap2 α) * rename dmap2 β -
        rename dmap2 α * pderiv v (rename dmap2 β) = 0) := by
  have hMA := h.cand.multiAffine
  have hd1_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u →
      dmap1 u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap1 u) = dmap1 u :=
    fun u hu hs ↦ by
      have h1 := (show ∀ w : NonTop4, (w ≠ w3Sub 1 ∧ w ≠ w3Sub 2 ∧ w ≠ w3Sub 3) →
        s1Collapse4 w = w →
        (dmap1 w ≠ w3Sub 1 ∧ dmap1 w ≠ w3Sub 2 ∧ dmap1 w ≠ w3Sub 3) ∧
          s1Collapse4 (dmap1 w) = dmap1 w by decide) u (by simpa using hu) hs
      exact ⟨by simpa using h1.1, h1.2⟩
  have hd2_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u →
      dmap2 u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap2 u) = dmap2 u :=
    fun u hu hs ↦ by
      have h1 := (show ∀ w : NonTop4, (w ≠ w3Sub 1 ∧ w ≠ w3Sub 2 ∧ w ≠ w3Sub 3) →
        s1Collapse4 w = w →
        (dmap2 w ≠ w3Sub 1 ∧ dmap2 w ≠ w3Sub 2 ∧ dmap2 w ≠ w3Sub 3) ∧
          s1Collapse4 (dmap2 w) = dmap2 w by decide) u (by simpa using hu) hs
      exact ⟨by simpa using h1.1, h1.2⟩
  have hA_wt_ne (φ : InitialVertex 4 → InitialVertex 4)
      (hwt : ∀ m : Fin 5, ∀ u : NonTop4, Cube.weight (φ (lowerInitSub m u)).1 = Cube.weight u.1) :
      ∀ m : Fin 5, rename φ (lowerA4 (polyFn Q) m) ≠ 0 := fun m h0 ↦ by
    rw [rename_lowerA4_eq hMA] at h0
    apply h.wLowA_ne
    have hc : wLowCollapse = (fun w : InitialVertex 4 ↦
        ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘ (φ ∘ lowerInitSub m) :=
      funext fun u ↦ Fin.ext (hwt m u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hA_m1 := hA_wt_ne m1Collapse (by decide)
  have hA_m2 := hA_wt_ne m2Collapse (by decide)
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        1 2 (by decide) m1Collapse (by decide) (by decide) (by decide) hA_m1 (by decide)
        (by decide) dmap1 (by decide) hd1_pres (by decide) (by decide) m1_L_inj_mv (by decide)
        bSub (by decide) (by decide) (by decide) (by decide)
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        1 2 (by decide) m1Collapse (by decide) (by decide) (by decide) hA_m1 (by decide)
        (by decide) dmap1 (by decide) hd1_pres (by decide) (by decide) m1_L_inj_mv (by decide)
        (w1Sub 0) (by decide) (by decide) (by decide) (by decide)
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        1 2 (by decide) m1Collapse (by decide) (by decide) (by decide) hA_m1 (by decide)
        (by decide) dmap1 (by decide) hd1_pres (by decide) (by decide) m1_L_inj_mv (by decide)
        (w2Sub 0 2 (by decide)) (by decide) (by decide) (by decide) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        4 1 (by decide) m2Collapse (by decide) (by decide) (by decide) hA_m2 (by decide)
        (by decide) dmap2 (by decide) hd2_pres (by decide) (by decide) m2_L_inj_mv (by decide)
        bSub (by decide) (by decide) (by decide) (by decide)
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        4 1 (by decide) m2Collapse (by decide) (by decide) (by decide) hA_m2 (by decide)
        (by decide) dmap2 (by decide) hd2_pres (by decide) (by decide) m2_L_inj_mv (by decide)
        (w1Sub 0) (by decide) (by decide) (by decide) (by decide)
    · exact move_wron_core h hWy0 hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
        4 1 (by decide) m2Collapse (by decide) (by decide) (by decide) hA_m2 (by decide)
        (by decide) dmap2 (by decide) hd2_pres (by decide) (by decide) m2_L_inj_mv (by decide)
        (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 3: Uniform cleared-gradient relations from Move 1 & Move 2 -/

/-- Bridge from a Wronskian-zero identity on `rename (dmap ∘ s1Collapse4)` to the sum of
`grad1` over the preimage fiber `{u | dmap (s1Collapse4 u) = v}`. -/
private theorem sum_grad1_eq_zero_of_rename_wronskian [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K} (h : MasterMCore Q p q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (dmap : NonTop4 → NonTop4) (hdmap_wLow : ∀ u, wLowCollapse (dmap u) = wLowCollapse u)
    (v : NonTop4)
    (hw : pderiv v (rename (dmap ∘ s1Collapse4) (topASub Q)) *
          rename (dmap ∘ s1Collapse4) (topBSub Q) -
        rename (dmap ∘ s1Collapse4) (topASub Q) *
          pderiv v (rename (dmap ∘ s1Collapse4) (topBSub Q)) = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : NonTop4 ↦ dmap (s1Collapse4 u) = v),
      grad1 Q u = 0 := by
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
  have hcomp : wLowCollapse ∘ (dmap ∘ s1Collapse4) = wLowCollapse := by
    funext u; dsimp only [Function.comp_apply]
    rw [hdmap_wLow, wLowCollapse_comp_s1Collapse4]
  have hw_eval := congrArg (eval ![x 0, x 1, x 2, x 3]) (congrArg (rename wLowCollapse) hw)
  rw [pderiv_rename_sum, pderiv_rename_sum] at hw_eval
  simp only [map_zero, map_sub, map_mul, map_sum, rename_rename, hcomp,
    eval_rename_wLowCollapse] at hw_eval
  have hroot := eval_splitProfX_eq_zero h.cand.multiAffine hΔ hαx
  rw [hprof, eval_extTop4_eq_mv h.cand.multiAffine] at hroot
  set S := Finset.univ.filter (fun u : NonTop4 ↦ dmap (s1Collapse4 u) = v)
  have hw_eval' : (∑ u ∈ S, eval g (pderiv u (topASub Q))) * eval g (topBSub Q) -
      eval g (topASub Q) * (∑ u ∈ S, eval g (pderiv u (topBSub Q))) = 0 := hw_eval
  have hpd : eval g (topASub Q) *
      (∑ u ∈ S, (eval g (pderiv u (topBSub Q)) +
        x4Val Q x * eval g (pderiv u (topASub Q)))) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (∑ u ∈ S, eval g (pderiv u (topASub Q))) * hroot - hw_eval'
  have hsum0 := (mul_eq_zero.mp hpd).resolve_left hAx
  rw [map_sum]
  calc
    ∑ u ∈ S, eval x (grad1 Q u)
        = ∑ u ∈ S, eval (midTriple x) (allDegAlpha Q) * eval (splitProfX Q x) (pderiv u.1 Q) := by
          refine Finset.sum_congr rfl fun u _ ↦ eval_grad1 h.cand.multiAffine u x hαx
    _ = eval (midTriple x) (allDegAlpha Q) *
          ∑ u ∈ S, (eval g (pderiv u (topBSub Q)) + x4Val Q x * eval g (pderiv u (topASub Q))) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hprof, eval_pderiv_extTop4_mv h.cand.multiAffine]
    _ = 0 := by rw [hsum0, mul_zero]

private theorem grad1_eq_zero_of_clearedGradX_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (v : NonTop4) (h0 : clearedGradX Q v.1 = 0) : grad1 Q v = 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (hz.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hx
  have hc := congrArg (eval x) h0
  rw [map_zero, eval_clearedGradX Q v.1 x hx] at hc
  have hp0 := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hx)
  rw [eval_grad1 hMA v x hx, hp0, mul_zero]

private theorem clearedGradX_eq_zero_of_grad1_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (v : NonTop4) (h0 : grad1 Q v = 0) : clearedGradX Q v.1 = 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (hz.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hx
  have hg := congrArg (eval x) h0
  rw [map_zero, eval_grad1 hMA v x hx] at hg
  have hp0 := (mul_eq_zero.mp hg).resolve_left hx
  rw [eval_clearedGradX Q v.1 x hx, hp0, mul_zero]

private def revNonTop4 (v : NonTop4) : NonTop4 :=
  ⟨revVertex v.1, fun h0 ↦ v.2 (by
    have := congrArg revVertex h0
    rw [revVertex_involutive, show revVertex top4V = top4V by decide] at this
    exact this)⟩

private theorem grad1_revDirPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (v : NonTop4) :
    grad1 (revDirPoly Q) v = grad1 Q (revNonTop4 v) := by
  have hMA_rev : IsMultiAffine (revDirPoly Q) := fun w ↦ by
    have hr := hMA (revVertex w)
    have heq : revDirPoly Q = rename revVertex Q := rfl
    rw [heq]
    have hdeg := degreeOf_rename_of_injective (R := K) (p := Q)
      (Function.Involutive.injective revVertex_involutive) (revVertex w)
    rw [revVertex_involutive] at hdeg
    rw [hdeg]
    exact hr
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (hz.trans (map_zero _).symm))
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_)
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hx
  have hαx_rev : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by
    rwa [allDegAlpha_revDirPoly]
  rw [map_sub, eval_grad1 hMA_rev v x hαx_rev, eval_grad1 hMA (revNonTop4 v) x hx,
    allDegAlpha_revDirPoly, pderiv_revDirPoly]
  have hev_rev : eval (splitProfX (revDirPoly Q) x) (revDirPoly (pderiv (revVertex v.1) Q)) =
      eval (splitProfX (revDirPoly Q) x ∘ revVertex) (pderiv (revVertex v.1) Q) := by
    unfold revDirPoly; exact eval_rename _ _ _
  have hprof : splitProfX (revDirPoly Q) x ∘ revVertex = splitProfX Q x := by
    funext w
    rw [Function.comp_apply, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
    dsimp only
    have hwt : weightFin5 (revVertex w) = weightFin5 w :=
      (show ∀ u : Vertex 4, weightFin5 (revVertex u) = weightFin5 u by decide) w
    have hx4 : x4Val (revDirPoly Q) x = x4Val Q x := by
      unfold x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
    rw [hwt, hx4]
  rw [hev_rev, hprof]; exact sub_self _

/-- Forward move relations (unconditional in both dead and alive cases) in uniform `grad1` form:
`c₀ = 0`, `a₀₂ + a₀₃ = 0`, and `a₀₁ + a₀₂ = 0`. -/
theorem forward_move_grad1 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K} (h : MasterMCore Q p q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) :
    grad1 Q (w1Sub 0) = 0 ∧
    grad1 Q (w2Sub 0 2 (by decide)) + grad1 Q (w2Sub 0 3 (by decide)) = 0 ∧
    grad1 Q (w2Sub 0 1 (by decide)) + grad1 Q (w2Sub 0 2 (by decide)) = 0 := by
  have hMA := h.cand.multiAffine
  by_cases hdead : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0
  · obtain ⟨hu, h01, h02, h03⟩ := dead_slice_wronskians h hdead
    have hc0 := grad1_eq_zero_of_clearedGradX_eq_zero hMA hα (w1Sub 0)
      (clearedGradX_eq_zero_of_dead_slice h hα hΔ _ hu)
    have ha01 := grad1_eq_zero_of_clearedGradX_eq_zero hMA hα (w2Sub 0 1 (by decide))
      (clearedGradX_eq_zero_of_dead_slice h hα hΔ _ h01)
    have ha02 := grad1_eq_zero_of_clearedGradX_eq_zero hMA hα (w2Sub 0 2 (by decide))
      (clearedGradX_eq_zero_of_dead_slice h hα hΔ _ h02)
    have ha03 := grad1_eq_zero_of_clearedGradX_eq_zero hMA hα (w2Sub 0 3 (by decide))
      (clearedGradX_eq_zero_of_dead_slice h hα hΔ _ h03)
    exact ⟨hc0, by rw [ha02, ha03, add_zero], by rw [ha01, ha02, add_zero]⟩
  · obtain ⟨hS, α, β, _, _, _, hAeq, hBeq, _, hα_sub, hβ_sub, hhS_not_y0, _, hwLow_hS, hwLow_α⟩ :=
      exists_alive_factorization h hdead
    obtain ⟨hm1, hm2⟩ :=
      move_constancy_wronskian h hdead hAeq hBeq hα_sub hβ_sub hhS_not_y0 hwLow_hS hwLow_α
    have hlift (dmap : NonTop4 → NonTop4) (v : NonTop4)
        (hw : pderiv v (rename dmap α) * rename dmap β -
          rename dmap α * pderiv v (rename dmap β) = 0) :
        pderiv v (rename (dmap ∘ s1Collapse4) (topASub Q)) *
            rename (dmap ∘ s1Collapse4) (topBSub Q) -
          rename (dmap ∘ s1Collapse4) (topASub Q) *
            pderiv v (rename (dmap ∘ s1Collapse4) (topBSub Q)) = 0 := by
      rw [← rename_rename, ← rename_rename, hAeq, hBeq, map_mul (rename dmap),
        map_mul (rename dmap), Derivation.leibniz, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      linear_combination (rename dmap hS * rename dmap hS) * hw
    have hc0 : grad1 Q (w1Sub 0) = 0 := by
      have hs := sum_grad1_eq_zero_of_rename_wronskian h hα hΔ dmap1 (by decide) (w1Sub 0)
        (hlift dmap1 (w1Sub 0) (hm1 (w1Sub 0) (by decide)))
      have hfilt : Finset.univ.filter (fun u : NonTop4 ↦ dmap1 (s1Collapse4 u) = w1Sub 0) =
          {w1Sub 0} := by decide
      rwa [hfilt, Finset.sum_singleton] at hs
    have ha02_03 : grad1 Q (w2Sub 0 2 (by decide)) + grad1 Q (w2Sub 0 3 (by decide)) = 0 := by
      have hs := sum_grad1_eq_zero_of_rename_wronskian h hα hΔ dmap1 (by decide)
        (w2Sub 0 2 (by decide)) (hlift dmap1 _ (hm1 _ (by decide)))
      have hfilt : Finset.univ.filter
          (fun u : NonTop4 ↦ dmap1 (s1Collapse4 u) = w2Sub 0 2 (by decide)) =
          {w2Sub 0 2 (by decide), w2Sub 0 3 (by decide)} := by decide
      rwa [hfilt, Finset.sum_pair (by decide)] at hs
    have ha01_02 : grad1 Q (w2Sub 0 1 (by decide)) + grad1 Q (w2Sub 0 2 (by decide)) = 0 := by
      have hs := sum_grad1_eq_zero_of_rename_wronskian h hα hΔ dmap2 (by decide)
        (w2Sub 0 1 (by decide)) (hlift dmap2 _ (hm2 _ (by decide)))
      have hfilt : Finset.univ.filter
          (fun u : NonTop4 ↦ dmap2 (s1Collapse4 u) = w2Sub 0 1 (by decide)) =
          {w2Sub 0 1 (by decide), w2Sub 0 2 (by decide)} := by decide
      rwa [hfilt, Finset.sum_pair (by decide)] at hs
    exact ⟨hc0, ha02_03, ha01_02⟩

/-- Both forward and reversed move relations, plus `∑ c_p = 0` and `P ≠ 0`, in `grad1` form. -/
theorem both_moves_grad1 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) (hK : KleinZero Q) :
    grad1 Q (w1Sub 0) = 0 ∧
    grad1 Q (w1Sub 3) = 0 ∧
    grad1 Q (w1Sub 1) + grad1 Q (w1Sub 2) = 0 ∧
    grad1 Q (w2Sub 2 3 (by decide)) = grad1 Q (w2Sub 0 1 (by decide)) ∧
    grad1 Q (w2Sub 1 3 (by decide)) = -grad1 Q (w2Sub 0 1 (by decide)) ∧
    grad1 Q (w2Sub 0 3 (by decide)) = grad1 Q (w2Sub 0 1 (by decide)) ∧
    grad1 Q (w2Sub 0 2 (by decide)) = -grad1 Q (w2Sub 0 1 (by decide)) ∧
    grad1 Q (w2Sub 0 1 (by decide)) ≠ 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨p, q, hcore, _⟩ := exists_masterMCore h hw3 hK
  obtain ⟨hc0, ha02_03, ha01_02⟩ := forward_move_grad1 hcore h.hα h.hΔ
  have hrev_sd := singData_revDirPoly h
  obtain ⟨hc3', ha13_03', ha23_13'⟩ :=
    forward_move_grad1 (hcore.revDirPoly h) hrev_sd.hα hrev_sd.hΔ
  rw [grad1_revDirPoly hMA h.hα, show revNonTop4 (w1Sub 0) = w1Sub 3 by decide] at hc3'
  rw [grad1_revDirPoly hMA h.hα, grad1_revDirPoly hMA h.hα,
    show revNonTop4 (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) by decide,
    show revNonTop4 (w2Sub 0 3 (by decide)) = w2Sub 0 3 (by decide) by decide] at ha13_03'
  rw [grad1_revDirPoly hMA h.hα, grad1_revDirPoly hMA h.hα,
    show revNonTop4 (w2Sub 0 1 (by decide)) = w2Sub 2 3 (by decide) by decide,
    show revNonTop4 (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) by decide] at ha23_13'
  have ha4 : grad1 Q (w2Sub 0 2 (by decide)) = -grad1 Q (w2Sub 0 1 (by decide)) :=
    eq_neg_of_add_eq_zero_right ha01_02
  have ha3 : grad1 Q (w2Sub 0 3 (by decide)) = grad1 Q (w2Sub 0 1 (by decide)) := by
    linear_combination ha02_03 - ha01_02
  have ha1 : grad1 Q (w2Sub 1 3 (by decide)) = -grad1 Q (w2Sub 0 1 (by decide)) := by
    linear_combination ha13_03' - ha3
  have ha0 : grad1 Q (w2Sub 2 3 (by decide)) = grad1 Q (w2Sub 0 1 (by decide)) := by
    linear_combination ha23_13' - ha1
  have hsumC : grad1 Q (w1Sub 1) + grad1 Q (w1Sub 2) = 0 := by
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
        (h0.trans (map_zero _).symm))
    have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_mv h.hα
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero hα4 hA_ne) fun x hx ↦ ?_
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by
      funext i; fin_cases i <;> rfl
    rw [map_mul, eval_rename, hmid] at hx
    obtain ⟨hαx, hAx⟩ := mul_ne_zero_iff.mp hx
    have hs := sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx
    have hc0x : eval (splitProfX Q x) (pderiv (singV 0) Q) = 0 := by
      have := congrArg (eval x) hc0
      rw [map_zero, eval_grad1 hMA _ x hαx, show (w1Sub 0).1 = singV 0 by decide] at this
      exact (mul_eq_zero.mp this).resolve_left hαx
    have hc3x : eval (splitProfX Q x) (pderiv (singV 3) Q) = 0 := by
      have := congrArg (eval x) hc3'
      rw [map_zero, eval_grad1 hMA _ x hαx, show (w1Sub 3).1 = singV 3 by decide] at this
      exact (mul_eq_zero.mp this).resolve_left hαx
    simp only [Fin.sum_univ_four, hc0x, hc3x, neg_zero, zero_div, zero_add, add_zero] at hs
    have hpd12 : eval (splitProfX Q x) (pderiv (singV 1) Q) +
        eval (splitProfX Q x) (pderiv (singV 2) Q) = 0 := by
      field_simp [hAx] at hs
      linear_combination -hs
    rw [map_add, eval_grad1 hMA _ x hαx, eval_grad1 hMA _ x hαx,
      show (w1Sub 1).1 = singV 1 by decide, show (w1Sub 2).1 = singV 2 by decide,
      ← mul_add, hpd12, mul_zero]
  have hP_ne : grad1 Q (w2Sub 0 1 (by decide)) ≠ 0 := by
    intro h0
    have h01 : clearedGradX Q (w2V 5) = 0 := by
      have hv : (w2Sub 0 1 (by decide)).1 = w2V 5 := by decide
      rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ h0
    have h03 : clearedGradX Q (w2V 3) = 0 := by
      have hv : (w2Sub 0 3 (by decide)).1 = w2V 3 := by decide
      rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ (by rw [ha3, h0])
    exact false_of_global_P_zero h hw3 hK h01 h03
  exact ⟨hc0, hc3', hsumC, ha0, ha1, ha3, ha4, hP_ne⟩

/-! ## Section 4: Global R1 / R2 / R3 predicates and trichotomy -/

/-- R1 weight-two signs in `w2V` order. -/
def r1Sign : Fin 6 → K := ![1, -1, 1, 1, -1, 1]

/-- R2 weight-two signs in `w2V` order. -/
def r2Sign : Fin 6 → K := ![1, -1, 0, 1, -1, 1]

/-- Global R1 characterization. -/
def IsGlobalR1 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
  clearedGradX Q (w2V 5) ≠ 0 ∧
  ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
    ∀ r : Fin 6, normA Q x r = r1Sign r * normA Q x 5

/-- Global R2 characterization (with arbitrary `c₁ = -c₂`). -/
def IsGlobalR2 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  clearedGradX Q (singV 0) = 0 ∧
  clearedGradX Q (singV 3) = 0 ∧
  clearedGradX Q (w2V 5) ≠ 0 ∧
  ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
    normC Q x 1 + normC Q x 2 = 0 ∧
    ∀ r : Fin 6, normA Q x r = r2Sign r * normA Q x 5

/-- Global R3 characterization. -/
def IsGlobalR3 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
  clearedGradX Q (w2V 5) ≠ 0 ∧
  ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
    ∀ r : Fin 6, normA Q x r = r3Sign r * normA Q x 5

private theorem surjBlock4_smul_cag (s : K) (c : Fin 4 → K) (a : Fin 6 → K) (f : Fin 5)
    (cols : Fin 4 → Fin 15) :
    surjBlock4 (fun _ ↦ cagVec (s • c) (s • a) 0) f cols =
      s • surjBlock4 (fun _ ↦ cagVec c a 0) f cols := by
  ext q k
  simp only [surjBlock4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  cases hsrc : tauW3Src (f.succAbove q) (tauW3Col f (cols k)) with
  | none => simp
  | some t =>
    simp only [Option.elim_some]
    fin_cases t <;> simp [cagVec, Pi.smul_apply, smul_eq_mul]

private theorem surjBlock4_smul_det_ne_zero {s : K} (hs : s ≠ 0) (c : Fin 4 → K) (a : Fin 6 → K)
    (f : Fin 5) (cols : Fin 4 → Fin 15)
    (hdet : (surjBlock4 (fun _ ↦ cagVec c a 0) f cols).det ≠ 0) :
    (surjBlock4 (fun _ ↦ cagVec (s • c) (s • a) 0) f cols).det ≠ 0 := by
  rw [surjBlock4_smul_cag, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero 4 hs) hdet

private theorem zeroPencil03_unsmul {s : K} (hs : s ≠ 0) {c : Fin 4 → K} {a : Fin 6 → K}
    {lam : K} {X : Fin 4 → K}
    (h : zeroPencil03 (s • c) (s • a) lam X) :
    zeroPencil03 c a lam X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (by linear_combination h1 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h2 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h3 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h4 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h5 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h6 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h7 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h8 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h9 : s * _ = 0)).resolve_left hs
  · exact (mul_eq_zero.mp (by linear_combination h10 : s * _ = 0)).resolve_left hs

private theorem onto_minor_0_r_mv (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 9, 8, 7]).det = r ^ 3 - r ^ 2 := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 9, 8, 7] = !![0, 0, 0, r; 0, r, -1, 0; r, 0, -1, 0; r, -1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]; norm_num <;> ring <;> simp

private theorem onto_minor_0_c_mv (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 2, 8, 7]).det = -c * r := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 2, 8, 7] = !![0, c, 0, r; 0, 0, -1, 0; r, -c, -1, 0; r, -c, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]; norm_num <;> ring <;> simp

private theorem onto_minor_3_r_mv (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![10, 9, 7, 6]).det = r - 1 := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![10, 9, 7, 6] = !![0, 0, 1, 1; 0, 1, 0, 0; 1, 0, 0, -1; 1, -1, r, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]; norm_num <;> ring <;> simp

private theorem onto_minor_3_c_mv (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![3, 9, 7, 6]).det = c * r := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![3, 9, 7, 6] = !![c, 0, 1, 1; c, 1, 0, 0; 0, 0, 0, -1; -c, -1, r, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]; norm_num <;> ring <;> simp

/-- Pointwise trichotomy from `CertZeroLocus` on the scaled move family `(P • moveC c, P • moveA 1 r, 0)`. -/
theorem pointwise_trichotomy_of_certZero {P c r : K} (hP : P ≠ 0)
    (hcert : CertZeroLocus (P • moveC c) (P • moveA 1 r) 0) :
    (r = 1 ∧ c = 0) ∨ r = 0 ∨ (r = -1 ∧ c = 0) := by
  by_cases hr0 : r = 0
  · exact Or.inr (Or.inl hr0)
  by_cases hc : c = 0
  · by_cases hr1 : r = 1
    · exact Or.inl ⟨hr1, hc⟩
    have h0 : (surjBlock4 (fun _ ↦ cagVec (P • moveC c) (P • moveA 1 r) 0) 0
        ![10, 9, 8, 7]).det ≠ 0 := by
      apply surjBlock4_smul_det_ne_zero hP
      rw [onto_minor_0_r_mv]
      have he : r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) := by ring
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ hr0) (sub_ne_zero.mpr hr1)
    have h3 : (surjBlock4 (fun _ ↦ cagVec (P • moveC c) (P • moveA 1 r) 0) 3
        ![10, 9, 7, 6]).det ≠ 0 := by
      apply surjBlock4_smul_det_ne_zero hP
      rw [onto_minor_3_r_mv]
      exact sub_ne_zero.mpr hr1
    obtain ⟨lam, X, hlam, hX, hpen⟩ := hcert.2.1 ⟨_, _, h0, h3⟩
    obtain ⟨hc0, hr⟩ := pencil03_reduction hr0 hlam hX (zeroPencil03_unsmul hP hpen)
    rcases hr with hr | hr
    · exact Or.inl ⟨hr, hc0⟩
    · exact Or.inr (Or.inr ⟨hr, hc0⟩)
  · have h0 : (surjBlock4 (fun _ ↦ cagVec (P • moveC c) (P • moveA 1 r) 0) 0
        ![10, 2, 8, 7]).det ≠ 0 := by
      apply surjBlock4_smul_det_ne_zero hP
      rw [onto_minor_0_c_mv]
      exact mul_ne_zero (neg_ne_zero.mpr hc) hr0
    have h3 : (surjBlock4 (fun _ ↦ cagVec (P • moveC c) (P • moveA 1 r) 0) 3
        ![3, 9, 7, 6]).det ≠ 0 := by
      apply surjBlock4_smul_det_ne_zero hP
      rw [onto_minor_3_c_mv]
      exact mul_ne_zero hc hr0
    obtain ⟨lam, X, hlam, hX, hpen⟩ := hcert.2.1 ⟨_, _, h0, h3⟩
    exact False.elim (hc (pencil03_reduction hr0 hlam hX (zeroPencil03_unsmul hP hpen)).1)

private theorem norm_eq_of_grad1_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {u v : NonTop4} (s : K) (heq : grad1 Q u = C s * grad1 Q v) :
    (-eval (splitProfX Q x) (pderiv u.1 Q) / eval x (allDegA Q)) =
      s * (-eval (splitProfX Q x) (pderiv v.1 Q) / eval x (allDegA Q)) := by
  have hv := congrArg (eval x) heq
  rw [map_mul, eval_C, eval_grad1 hMA u x hαx, eval_grad1 hMA v x hαx] at hv
  have hp : eval (splitProfX Q x) (pderiv u.1 Q) =
      s * eval (splitProfX Q x) (pderiv v.1 Q) :=
    mul_left_cancel₀ hαx (by linear_combination hv)
  rw [hp]; field_simp [hAx]

set_option maxHeartbeats 800000 in
/-- **Global Theorem C:** Under `SingData Q`, `W₃ = 0`, and `KleinZero Q`, `Q` belongs globally
to one of the three families `IsGlobalR1 Q`, `IsGlobalR2 Q`, or `IsGlobalR3 Q`. -/
theorem global_trichotomy_of_w3Zero_kleinZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) (hK : KleinZero Q) :
    IsGlobalR1 Q ∨ IsGlobalR2 Q ∨ IsGlobalR3 Q := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨hc0, hc3, hsumC, ha0, ha1, ha3, ha4, hP_ne⟩ := both_moves_grad1 h hw3 hK
  have hcert := singData_zero_cert h hw3
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_mv h.hα
  let Ppoly := grad1 Q (w2Sub 0 1 (by decide))
  let Rpoly := grad1 Q (w2Sub 1 2 (by decide))
  let Cpoly := grad1 Q (w1Sub 1)
  have hP_cg_ne : clearedGradX Q (w2V 5) ≠ 0 := fun h0 ↦ hP_ne <| by
    have hv : (w2Sub 0 1 (by decide)).1 = w2V 5 := by decide
    exact grad1_eq_zero_of_clearedGradX_eq_zero hMA h.hα _ (hv.symm ▸ h0)
  have hpt : ∀ x : Fin 4 → K,
      eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 →
      eval x Ppoly ≠ 0 →
      ((eval x Rpoly = eval x Ppoly ∧ eval x Cpoly = 0) ∨
        eval x Rpoly = 0 ∨
        (eval x Rpoly = -eval x Ppoly ∧ eval x Cpoly = 0)) := by
    intro x hαx hAx hPx
    have hnd : NondegOnW3 Q ∅ x := ⟨hαx, hAx, fun _ hq ↦ False.elim (Finset.notMem_empty _ hq)⟩
    have hcx := hcert x hnd
    have hnormG0 : normG Q x = 0 := by
      funext q
      have h0 := congrArg (eval x) (hw3 q)
      rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
      have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
      simp [normG, hp0]
    have hval (u : NonTop4) :
        eval x (grad1 Q u) =
          -eval (midTriple x) (allDegAlpha Q) * eval x (allDegA Q) *
            (-eval (splitProfX Q x) (pderiv u.1 Q) / eval x (allDegA Q)) := by
      rw [eval_grad1 hMA u x hαx]; field_simp [hAx]
    have hP_norm_ne : normA Q x 5 ≠ 0 := by
      intro h0; apply hPx
      have hv := hval (w2Sub 0 1 (by decide))
      rw [show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at hv
      change eval x Ppoly = _ * normA Q x 5 at hv
      rw [hv, h0, mul_zero]
    set p0 := normA Q x 5
    set r0 := normA Q x 2 / p0
    set c0 := normC Q x 1 / p0
    have hnormC_eq : normC Q x = p0 • moveC c0 := by
      have hc0x : normC Q x 0 = 0 := by
        have hv := congrArg (eval x) hc0
        rw [map_zero, eval_grad1 hMA _ x hαx, show (w1Sub 0).1 = singV 0 by decide] at hv
        have hp0 := (mul_eq_zero.mp hv).resolve_left hαx
        simp [normC, hp0]
      have hc3x : normC Q x 3 = 0 := by
        have hv := congrArg (eval x) hc3
        rw [map_zero, eval_grad1 hMA _ x hαx, show (w1Sub 3).1 = singV 3 by decide] at hv
        have hp0 := (mul_eq_zero.mp hv).resolve_left hαx
        simp [normC, hp0]
      have hc2x : normC Q x 2 = -normC Q x 1 := by
        have h' : grad1 Q (w1Sub 2) = C (-1 : K) * grad1 Q (w1Sub 1) := by
          rw [map_neg, map_one]; linear_combination hsumC
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) h'
        rw [show (w1Sub 2).1 = singV 2 by decide, show (w1Sub 1).1 = singV 1 by decide] at h''
        simpa [normC] using h''
      funext i; fin_cases i
      · simp [moveC, hc0x]
      · simp [moveC, c0, mul_div_cancel₀ _ hP_norm_ne]
      · simp [moveC, hc2x, c0, mul_div_cancel₀ _ hP_norm_ne]
      · simp [moveC, hc3x]
    have hnormA_eq : normA Q x = p0 • moveA 1 r0 := by
      have ha0x : normA Q x 0 = p0 := by
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx 1 (by simpa using ha0)
        rw [show (w2Sub 2 3 (by decide)).1 = w2V 0 by decide,
          show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
        simpa [normA, p0] using h''
      have ha1x : normA Q x 1 = -p0 := by
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) (by simpa using ha1)
        rw [show (w2Sub 1 3 (by decide)).1 = w2V 1 by decide,
          show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
        simpa [normA, p0] using h''
      have ha3x : normA Q x 3 = p0 := by
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx 1 (by simpa using ha3)
        rw [show (w2Sub 0 3 (by decide)).1 = w2V 3 by decide,
          show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
        simpa [normA, p0] using h''
      have ha4x : normA Q x 4 = -p0 := by
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) (by simpa using ha4)
        rw [show (w2Sub 0 2 (by decide)).1 = w2V 4 by decide,
          show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
        simpa [normA, p0] using h''
      funext i; fin_cases i
      · simp [moveA, ha0x]
      · simp [moveA, ha1x]
      · simp [moveA, r0, mul_div_cancel₀ _ hP_norm_ne]
      · simp [moveA, ha3x]
      · simp [moveA, ha4x]
      · simp [moveA, p0]
    rw [hnormC_eq, hnormA_eq, hnormG0] at hcx
    have htri := pointwise_trichotomy_of_certZero hP_norm_ne hcx
    have hR_val : eval x Rpoly =
        (-eval (midTriple x) (allDegAlpha Q) * eval x (allDegA Q)) * normA Q x 2 := by
      have hv := hval (w2Sub 1 2 (by decide))
      rwa [show (w2Sub 1 2 (by decide)).1 = w2V 2 by decide] at hv
    have hP_val : eval x Ppoly =
        (-eval (midTriple x) (allDegAlpha Q) * eval x (allDegA Q)) * p0 := by
      have hv := hval (w2Sub 0 1 (by decide))
      rwa [show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at hv
    have hC_val : eval x Cpoly =
        (-eval (midTriple x) (allDegAlpha Q) * eval x (allDegA Q)) * normC Q x 1 := by
      have hv := hval (w1Sub 1)
      rwa [show (w1Sub 1).1 = singV 1 by decide] at hv
    rcases htri with ⟨hr1, hc0'⟩ | hr0 | ⟨hrn1, hc0'⟩
    · left
      have hA2 : normA Q x 2 = p0 := by
        have := congrArg (· * p0) hr1; rwa [div_mul_cancel₀ _ hP_norm_ne, one_mul] at this
      have hC1 : normC Q x 1 = 0 := by
        have := congrArg (· * p0) hc0'; rwa [div_mul_cancel₀ _ hP_norm_ne, zero_mul] at this
      exact ⟨by rw [hR_val, hP_val, hA2], by rw [hC_val, hC1, mul_zero]⟩
    · right; left
      have hA2 : normA Q x 2 = 0 := by
        have := congrArg (· * p0) hr0; rwa [div_mul_cancel₀ _ hP_norm_ne, zero_mul] at this
      rw [hR_val, hA2, mul_zero]
    · right; right
      have hA2 : normA Q x 2 = -p0 := by
        have := congrArg (· * p0) hrn1
        rw [div_mul_cancel₀ _ hP_norm_ne] at this; linear_combination this
      have hC1 : normC Q x 1 = 0 := by
        have := congrArg (· * p0) hc0'; rwa [div_mul_cancel₀ _ hP_norm_ne, zero_mul] at this
      exact ⟨by rw [hR_val, hP_val, hA2]; ring, by rw [hC_val, hC1, mul_zero]⟩
  have hprod0 : Rpoly * (Rpoly - Ppoly) * (Rpoly + Ppoly) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne) fun x hx ↦ ?_
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
    rcases hpt x hx.1.1 hx.1.2 hx.2 with ⟨hr, _⟩ | hr | ⟨hr, _⟩
    · simp [hr]
    · simp [hr]
    · simp [hr]
  have hCR0 : Cpoly * Rpoly = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne) fun x hx ↦ ?_
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
    rcases hpt x hx.1.1 hx.1.2 hx.2 with ⟨_, hc'⟩ | hr | ⟨_, hc'⟩
    · simp [hc']
    · simp [hr]
    · simp [hc']
  have hcg_c0 : clearedGradX Q (singV 0) = 0 := by
    have hv : (w1Sub 0).1 = singV 0 := by decide
    rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hc0
  have hcg_c3 : clearedGradX Q (singV 3) = 0 := by
    have hv : (w1Sub 3).1 = singV 3 := by decide
    rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hc3
  have hnorm_base (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
      (hAx : eval x (allDegA Q) ≠ 0) :
      normA Q x 0 = normA Q x 5 ∧ normA Q x 1 = -normA Q x 5 ∧
      normA Q x 3 = normA Q x 5 ∧ normA Q x 4 = -normA Q x 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h'' := norm_eq_of_grad1_eq hMA hαx hAx 1 (by simpa using ha0)
      rw [show (w2Sub 2 3 (by decide)).1 = w2V 0 by decide,
        show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
      simpa [normA] using h''
    · have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) (by simpa using ha1)
      rw [show (w2Sub 1 3 (by decide)).1 = w2V 1 by decide,
        show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
      simpa [normA] using h''
    · have h'' := norm_eq_of_grad1_eq hMA hαx hAx 1 (by simpa using ha3)
      rw [show (w2Sub 0 3 (by decide)).1 = w2V 3 by decide,
        show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
      simpa [normA] using h''
    · have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) (by simpa using ha4)
      rw [show (w2Sub 0 2 (by decide)).1 = w2V 4 by decide,
        show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
      simpa [normA] using h''
  rcases mul_eq_zero.mp hprod0 with h12 | h3
  · rcases mul_eq_zero.mp h12 with hR0 | hR1
    · right; left
      refine ⟨hcg_c0, hcg_c3, hP_cg_ne, fun x hαx hAx ↦ ?_⟩
      obtain ⟨h0, h1, h3', h4⟩ := hnorm_base x hαx hAx
      have hC12 : normC Q x 1 + normC Q x 2 = 0 := by
        have h' : grad1 Q (w1Sub 2) = C (-1 : K) * grad1 Q (w1Sub 1) := by
          rw [map_neg, map_one]; linear_combination hsumC
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) h'
        rw [show (w1Sub 2).1 = singV 2 by decide, show (w1Sub 1).1 = singV 1 by decide] at h''
        change normC Q x 2 = -1 * normC Q x 1 at h''
        linear_combination h''
      have hA2 : normA Q x 2 = 0 := by
        have hv := congrArg (eval x) hR0
        rw [map_zero, eval_grad1 hMA _ x hαx, show (w2Sub 1 2 (by decide)).1 = w2V 2 by decide] at hv
        have hp0 := (mul_eq_zero.mp hv).resolve_left hαx
        simp [normA, hp0]
      refine ⟨hC12, fun r ↦ ?_⟩
      fin_cases r
      · change normA Q x 0 = 1 * normA Q x 5; rw [one_mul]; exact h0
      · change normA Q x 1 = -1 * normA Q x 5; rw [neg_one_mul]; exact h1
      · change normA Q x 2 = 0 * normA Q x 5; rw [zero_mul]; exact hA2
      · change normA Q x 3 = 1 * normA Q x 5; rw [one_mul]; exact h3'
      · change normA Q x 4 = -1 * normA Q x 5; rw [neg_one_mul]; exact h4
      · change normA Q x 5 = 1 * normA Q x 5; rw [one_mul]
    · have hReq : Rpoly = Ppoly := sub_eq_zero.mp hR1
      have hRne : Rpoly ≠ 0 := by rwa [hReq]
      have hC1 : Cpoly = 0 := (mul_eq_zero.mp hCR0).resolve_right hRne
      have hC2 : grad1 Q (w1Sub 2) = 0 := by linear_combination hsumC - hC1
      have hcg_c1 : clearedGradX Q (singV 1) = 0 := by
        have hv : (w1Sub 1).1 = singV 1 := by decide
        rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hC1
      have hcg_c2 : clearedGradX Q (singV 2) = 0 := by
        have hv : (w1Sub 2).1 = singV 2 := by decide
        rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hC2
      left
      refine ⟨fun p ↦ by fin_cases p; exact hcg_c0; exact hcg_c1; exact hcg_c2; exact hcg_c3,
        hP_cg_ne, fun x hαx hAx r ↦ ?_⟩
      obtain ⟨h0, h1, h3', h4⟩ := hnorm_base x hαx hAx
      have hA2 : normA Q x 2 = normA Q x 5 := by
        have h'' := norm_eq_of_grad1_eq hMA hαx hAx 1 (by simpa using hReq)
        rw [show (w2Sub 1 2 (by decide)).1 = w2V 2 by decide,
          show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
        simpa [normA] using h''
      fin_cases r
      · change normA Q x 0 = 1 * normA Q x 5; rw [one_mul]; exact h0
      · change normA Q x 1 = -1 * normA Q x 5; rw [neg_one_mul]; exact h1
      · change normA Q x 2 = 1 * normA Q x 5; rw [one_mul]; exact hA2
      · change normA Q x 3 = 1 * normA Q x 5; rw [one_mul]; exact h3'
      · change normA Q x 4 = -1 * normA Q x 5; rw [neg_one_mul]; exact h4
      · change normA Q x 5 = 1 * normA Q x 5; rw [one_mul]
  · have hReq : Rpoly = -Ppoly := eq_neg_of_add_eq_zero_left h3
    have hRne : Rpoly ≠ 0 := by rw [hReq]; exact neg_ne_zero.mpr hP_ne
    have hC1 : Cpoly = 0 := (mul_eq_zero.mp hCR0).resolve_right hRne
    have hC2 : grad1 Q (w1Sub 2) = 0 := by linear_combination hsumC - hC1
    have hcg_c1 : clearedGradX Q (singV 1) = 0 := by
      have hv : (w1Sub 1).1 = singV 1 := by decide
      rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hC1
    have hcg_c2 : clearedGradX Q (singV 2) = 0 := by
      have hv : (w1Sub 2).1 = singV 2 := by decide
      rw [← hv]; exact clearedGradX_eq_zero_of_grad1_eq_zero hMA h.hα _ hC2
    right; right
    refine ⟨fun p ↦ by fin_cases p; exact hcg_c0; exact hcg_c1; exact hcg_c2; exact hcg_c3,
      hP_cg_ne, fun x hαx hAx r ↦ ?_⟩
    obtain ⟨h0, h1, h3', h4⟩ := hnorm_base x hαx hAx
    have hA2 : normA Q x 2 = -normA Q x 5 := by
      have h'' := norm_eq_of_grad1_eq hMA hαx hAx (-1) (by simpa using hReq)
      rw [show (w2Sub 1 2 (by decide)).1 = w2V 2 by decide,
        show (w2Sub 0 1 (by decide)).1 = w2V 5 by decide] at h''
      simpa [normA] using h''
    fin_cases r
    · change normA Q x 0 = 1 * normA Q x 5; rw [one_mul]; exact h0
    · change normA Q x 1 = -1 * normA Q x 5; rw [neg_one_mul]; exact h1
    · change normA Q x 2 = -1 * normA Q x 5; rw [neg_one_mul]; exact hA2
    · change normA Q x 3 = 1 * normA Q x 5; rw [one_mul]; exact h3'
    · change normA Q x 4 = -1 * normA Q x 5; rw [neg_one_mul]; exact h4
    · change normA Q x 5 = 1 * normA Q x 5; rw [one_mul]

/-- **Unconditional Global R3 Exclusion:** wires `IsGlobalR3 Q` directly to `false_of_w3Zero_R3`. -/
theorem false_of_isGlobalR3 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR3 : IsGlobalR3 Q) : False := by
  obtain ⟨hc, hP_ne, ha⟩ := hR3
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_mv h.hα
  have hprod_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * allDegA Q *
      clearedGradX Q (w2V 5) ≠ 0 := mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hPx⟩ := hx
  have hP0_ne : normA Q x 5 ≠ 0 := by
    intro h0; apply hPx
    rw [eval_clearedGradX Q (w2V 5) x hαx]
    have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
      unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
    rw [hp0, mul_zero]
  have hc0 : normC Q x = 0 := by
    funext p
    have h0 := congrArg (eval x) (hc p)
    rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    simp [normC, hp0]
  have hg0 : normG Q x = 0 := by
    funext q
    have h0 := congrArg (eval x) (hw3 q)
    rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hp0]
  exact false_of_w3Zero_R3 h hαx hAx hP0_ne hc0 (ha x hαx hAx) hg0

#print axioms eval_grad1
#print axioms move_constancy_wronskian
#print axioms forward_move_grad1
#print axioms both_moves_grad1
#print axioms pointwise_trichotomy_of_certZero
#print axioms global_trichotomy_of_w3Zero_kleinZero
#print axioms false_of_isGlobalR3

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
