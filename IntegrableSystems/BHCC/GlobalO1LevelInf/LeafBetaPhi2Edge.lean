module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi2Solve

/-!
# The placement `φ₂`: uppers `3, 4` are degenerate (O1 lane BETA)

`docs/conjectures/o1-level-inf-beta.md`, §7.4 (the locus `Λ₁₃`) and §7.8.

* `phi2_lower0_indep_of_dead`: from the solve identity of `stratum5c_phi2_lower0_solve`, the solve of
  lower `0` of `φ₂` does not depend on a vertex `e` that is fixed by the swap `1 ↔ 2` and is a dead
  slot of lower `0` of `φ₁` on `S₁` (cross-multiplied, for all data).
* `stratum5c_phi2_upper34_degenerate`: Stratum 5c with `y₀` alive on `S₁`, `A ≢ 0` at lower `0` of
  `φ₂`, `y₁` alive on `H₁₃`. Then the cleared pair of uppers `3` and `4` of `φ₂` vanishes
  identically (EDGE rule at the vertices `{1,2,4}`, `{1,2,3}`: dead slots `y₂`, `y₃` of lower `0`,
  slots `y₀` of lowers `3, 4` on `H₁₃`).

On `φ₂` the profile of upper `3` is `u₁ = u₃`, `y₀ = Z₀`, `y₂ = Z₂`, and `Z₀ = Z₂ = g(b, u₁, w₁₃)`:
this is "`A = B = 0` on `Λ₁₃ = H₁₃ ∩ {y₀ = y₂ = g(b, u₁, w₁₃)}`" in cleared form.

`GapLeafBeta K` is not proved.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaPhi2Edge

variable {K : Type*} [Field K]

/-! ## 1. Substitution of a constant for a vertex -/

/-- Substitution of the constant `c` for the vertex `e`. -/
def subInit (e : InitialVertex 4) (c : K) : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun w ↦ if w = e then C c else X w

theorem eval_subInit (e : InitialVertex 4) (c : K) (a : InitialData 4 K)
    (R : MvPolynomial (InitialVertex 4) K) :
    eval a (aeval (subInit e c) R) = eval (update a e c) R := by
  rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
  dsimp only [subInit]; by_cases hw : w = e
  · subst hw; simp
  · simp [hw]

theorem update_comp_swap12 (a : InitialData 4 K) {e : InitialVertex 4} (he : swap12 e = e) (t : K) :
    update a e t ∘ swap12 = update (a ∘ swap12) e t := by
  funext w
  by_cases hw : w = e
  · subst hw; rw [comp_apply, he, update_self, update_self]
  · have hw' : swap12 w ≠ e := fun h' ↦ hw (by rw [← swap12_swap12 w, h', he])
    rw [comp_apply, update_of_ne hw', update_of_ne hw, comp_apply]

/-! ## 2. Dead vertices of lower `0` of `φ₂` -/

/-- **Lower `0` of `φ₂` does not depend on a swap-fixed dead vertex of lower `0` of `φ₁`.** -/
theorem phi2_lower0_indep_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hAS1 : rename phi1Collapse5 (lowerA4 (polyFn P) 0) ≠ 0)
    (hXi : rename phi2Collapse5 (lowerB4 (polyFn P) 0) *
        rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) =
      rename swap12 (rename phi1Collapse5 (lowerB4 (polyFn P) 0)) *
        rename phi2Collapse5 (lowerA4 (polyFn P) 0))
    (e : InitialVertex 4) (he : swap12 e = e) (v₀ : NonTop4)
    (hcv : ∀ y, s1Collapse4 y = v₀ ↔ y = v₀)
    (hι : ∀ u, collEmb phi1Collapse5 s1Collapse4 0 u = e ↔ u = v₀)
    (hdead : rename s1Collapse4 (wronskianSub P v₀) = 0) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) *
        eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) =
      eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) *
        eval (update a e t ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) := by
  classical
  set A2p := rename phi2Collapse5 (lowerA4 (polyFn P) 0) with hA2p
  set B2p := rename phi2Collapse5 (lowerB4 (polyFn P) 0) with hB2p
  set A1p := rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) with hA1p
  set B1p := rename swap12 (rename phi1Collapse5 (lowerB4 (polyFn P) 0)) with hB1p
  have hA1p_ne : A1p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr hAS1
  -- the identity at a point where both slopes of the swapped lower are nonzero
  have key (b : InitialData 4 K) (s : K) (h1 : eval b A1p ≠ 0)
      (h1s : eval (update b e s) A1p ≠ 0) :
      eval (update b e s) B2p * eval b A2p = eval b B2p * eval (update b e s) A2p := by
    have hi := congrArg (MvPolynomial.eval b) hXi
    have hit := congrArg (MvPolynomial.eval (update b e s)) hXi
    rw [map_mul, map_mul] at hi hit
    have hiii := lowerIndep_of_dead hMA phi1Collapse5 0 e (phi1_lower_facS 0 (by decide)) v₀ hcv hι
      hdead (b ∘ swap12) s
    rw [← update_comp_swap12 b he s] at hiii
    have e1 (c : InitialData 4 K) (R : MvPolynomial (InitialVertex 4) K) :
        eval ((c ∘ swap12) ∘ phi1Collapse5) R = eval c (rename swap12 (rename phi1Collapse5 R)) := by
      rw [eval_rename, eval_rename]
    rw [e1, e1, e1, e1] at hiii
    have hprod : (eval (update b e s) B2p * eval b A2p - eval b B2p * eval (update b e s) A2p) *
        (eval b A1p * eval (update b e s) A1p) = 0 := by
      linear_combination (eval b A2p * eval b A1p) * hit -
        (eval (update b e s) A2p * eval (update b e s) A1p) * hi +
        (eval b A2p * eval (update b e s) A2p) * hiii
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero h1 h1s))
  -- for a fixed point with nonzero slope, the identity holds for every value of the vertex
  have stepA (b : InitialData 4 K) (h1 : eval b A1p ≠ 0) (s : K) :
      eval (update b e s) B2p * eval b A2p = eval b B2p * eval (update b e s) A2p := by
    set q : Polynomial K := uniSlice e b A1p with hq
    set τ : Polynomial K := uniSlice e b B2p * Polynomial.C (eval b A2p) -
      Polynomial.C (eval b B2p) * uniSlice e b A2p with hτ
    have hq_ne : q ≠ 0 := fun h0 ↦ h1 (by
      have h2 := congrArg (Polynomial.eval (b e)) h0
      rwa [hq, uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h2)
    have hτq : τ * q = 0 := by
      refine Polynomial.funext fun s' ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_zero, hτ, hq, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        uniSlice_eval, uniSlice_eval, uniSlice_eval]
      by_cases h1s : eval (update b e s') A1p = 0
      · rw [h1s, mul_zero]
      · rw [key b s' h1 h1s, sub_self, zero_mul]
    have hτ0 : τ = 0 := (mul_eq_zero.mp hτq).resolve_right hq_ne
    have h3 := congrArg (Polynomial.eval s) hτ0
    rw [hτ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, uniSlice_eval, uniSlice_eval, Polynomial.eval_zero] at h3
    exact sub_eq_zero.mp h3
  -- for a fixed value of the vertex, the identity is polynomial in the data
  have hT : aeval (subInit e t) B2p * A2p - B2p * aeval (subInit e t) A2p = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA1p_ne fun b hb ↦ ?_
    rw [map_sub, map_mul, map_mul, eval_subInit, eval_subInit]
    exact sub_eq_zero.mpr (stepA b hb t)
  have h4 := congrArg (MvPolynomial.eval a) hT
  rw [map_sub, map_mul, map_mul, eval_subInit, eval_subInit, map_zero, hA2p, hB2p, eval_rename,
    eval_rename, eval_rename, eval_rename] at h4
  exact sub_eq_zero.mp h4

/-! ## 3. Uppers `3, 4` of `φ₂` -/

theorem swap12_e03 : swap12 (edgeY5 0 3 (by decide)) = edgeY5 0 3 (by decide) := by decide

theorem swap12_e04 : swap12 (edgeY5 0 4 (by decide)) = edgeY5 0 4 (by decide) := by decide

theorem s1Collapse4_y2_iff : ∀ y : NonTop4, s1Collapse4 y = w3Sub 2 ↔ y = w3Sub 2 := by decide

theorem s1Collapse4_y3_iff : ∀ y : NonTop4, s1Collapse4 y = w3Sub 3 ↔ y = w3Sub 3 := by decide

theorem collEmb_phi1_e03_iff : ∀ u : NonTop4,
    collEmb phi1Collapse5 s1Collapse4 0 u = edgeY5 0 3 (by decide) ↔ u = w3Sub 2 := by decide

theorem collEmb_phi1_e04_iff : ∀ u : NonTop4,
    collEmb phi1Collapse5 s1Collapse4 0 u = edgeY5 0 4 (by decide) ↔ u = w3Sub 3 := by decide

theorem phi2_e03_iff : ∀ w : InitialVertex 4,
    phi2Collapse5 w = edgeY5 0 3 (by decide) ↔ w = edgeY5 0 3 (by decide) := by decide

theorem phi2_e04_iff : ∀ w : InitialVertex 4,
    phi2Collapse5 w = edgeY5 0 4 (by decide) ↔ w = edgeY5 0 4 (by decide) := by decide

theorem fin5_cases_of_three_le : ∀ r : Fin 5, 3 ≤ r.val → r = 3 ∨ r = 4 := by decide

/-- The slopes of the lowers of `φ₂`. -/
theorem phi2_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0) (m : Fin 5) :
    rename phi2Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  rcases fin5_all m with rfl | rfl | rfl | rfl | rfl
  · exact hA0
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective hAP
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hAS
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) hA13

set_option maxHeartbeats 800000 in
/-- Upper `0` of `φ₂` has a dense profile. -/
theorem phi2_clearedUpperW0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0) (u : NonTop4) :
    clearedUpperW P phi2Collapse5 0 u ≠ 0 := by
  have hy13 := h13Alive_y0 h
  refine clearedUpperW_ne_zero_of_slots h phi2Collapse5 0 u (fun j : Fin 4 ↦ j.succ)
    (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
    (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) phi2_upper0_inj
    phi2_upper0_ne_edge phi2_lower_ne_edge0 (fun _ ↦ w3Sub 0) phi2_lower_edge0_iff
    (fun _ ↦ phi2_lowerA_ne_zero h hy0S hA0 _) ?_
  intro j; fin_cases j
  · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
  · exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hy0S
  · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) hy13
  · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) hy13

set_option maxHeartbeats 800000 in
/-- **Uppers `3, 4` of `φ₂` are degenerate.** -/
theorem stratum5c_phi2_upper34_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0)
    (hF : rename h13Collapse (wronskianSub P (w3Sub 1)) ≠ 0) (r : Fin 5) (hr : 3 ≤ r.val) :
    clearedCollapseUpper P phi2Collapse5 r (topASub P) = 0 ∧
      clearedCollapseUpper P phi2Collapse5 r (topBSub P) = 0 := by
  classical
  by_contra hcon
  have hAB2 : clearedCollapseUpper P phi2Collapse5 r (topASub P) ≠ 0 ∨
      clearedCollapseUpper P phi2Collapse5 r (topBSub P) ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hcon h'
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hAS1 := phi1_lowerA_ne_zero_S hMA hAS 0 (by decide)
  have hXi := stratum5c_phi2_lower0_solve h h5c hy0S hA0 hF
  obtain ⟨-, hy2, hy3⟩ := stratum5c_y_dead_of_nvS1_zero h h5c
    ((nvS1_iff_rename_s1Collapse4 P 0).mpr hy0S)
  rw [nvS1_iff_rename_s1Collapse4, not_not] at hy2 hy3
  have hy13 := h13Alive_y0 h
  have hA := phi2_lowerA_ne_zero h hy0S hA0
  rcases fin5_cases_of_three_le r hr with rfl | rfl
  · refine false_of_edge h phi2Collapse5 (r₁ := 0) (r₂ := 3) (by decide) phi2_e03_iff ?_ hA
      (lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
        (collEmb_phi2_13_injective 3 (by decide)) hy13)
      (phi2_clearedUpperW0_ne_zero h hy0S hA0 _) hAB2
    intro a t
    exact phi2_lower0_indep_of_dead hMA hAS1 hXi (edgeY5 0 3 (by decide)) swap12_e03 (w3Sub 2)
      s1Collapse4_y2_iff collEmb_phi1_e03_iff hy2 a t
  · refine false_of_edge h phi2Collapse5 (r₁ := 0) (r₂ := 4) (by decide) phi2_e04_iff ?_ hA
      (lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) hy13)
      (phi2_clearedUpperW0_ne_zero h hy0S hA0 _) hAB2
    intro a t
    exact phi2_lower0_indep_of_dead hMA hAS1 hXi (edgeY5 0 4 (by decide)) swap12_e04 (w3Sub 3)
      s1Collapse4_y3_iff collEmb_phi1_e04_iff hy3 a t

end LeafBetaPhi2Edge

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
