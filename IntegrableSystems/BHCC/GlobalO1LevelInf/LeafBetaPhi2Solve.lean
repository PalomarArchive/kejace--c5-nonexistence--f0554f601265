module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi2Upper

/-!
# The solve on `S₁^{(1)}` in Stratum 5c with `y₀` alive on `S₁` (O1 lane BETA)

`docs/conjectures/o1-level-inf-beta.md`, §7.3 (Proposition 7.1) and §7.8.

* `stratum5c_phi2_two_zeros`: at generic data `a` of `φ₂`, the solve of lower `0` of `φ₂` equals the
  solve of lower `0` of `φ₁` at `a ∘ swap12`, or `A = B = 0` on the whole line through the profile of
  upper `1` in the direction `y₀`. (The profile is a zero by `stratum5c_phi2_upper1_degenerate`, and
  the point of the line with `y₀` equal to the solve of lower `0` of `φ₁` is a zero by
  `stratum5c_phi1_upper2_zero_at`.)
* `stratum5c_phi2_lower0_solve`: **Proposition 7.1, cross-multiplied.** Stratum 5c with `y₀` alive
  on `S₁`; assume `A ≢ 0` at lower `0` of `φ₂` and that `y₁` is alive on `H₁₃ = {u₁ = u₃}`. Then

  `B₀^{φ₂} · (A₀^{φ₁} ∘ swap12) = (B₀^{φ₁} ∘ swap12) · A₀^{φ₂}`

  as polynomials in the data: the solve of lower `0` of `φ₂` (a generic point of
  `S₁^{(1)} = {u₀ = u₂ = u₃, w₀₂ = w₀₃ = w₂₃}`) is the solve on `S₁` at the swapped point, i.e.
  `g(b; U', W', y₁)`. Proof of the second alternative being impossible: the solves of lowers `3, 4`
  are swept by `{0,2,4}`, `{0,2,3}` (slots `y₁` on `H₁₃`), so `A = B = 0` on a dense subset of
  `H₂₃ ∩ {y₁ = g(b, u₂, w₂₃)}`; then `W_{y₁}(P)`, which does not depend on `y₁`, vanishes on `H₂₃`,
  against `pairAlive_y1`.

The hypothesis "`y₁` alive on `H₁₃`" is derivable in the closure model
(`scripts/research/o1-nv-closure-s1/results/beta_core_H13_y1.txt`) and is not kernel-checked.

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

section LeafBetaPhi2Solve

variable {K : Type*} [Field K]

/-! ## 1. Two zeros on the line through the profile of upper `1` -/

set_option maxHeartbeats 800000 in
/-- **Two zeros.** At generic data of `φ₂` the solves agree, or the whole `y₀`-line is degenerate. -/
theorem stratum5c_phi2_two_zeros [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      (∀ m : Fin 5, eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) m) ≠ 0) ∧
      (lowerZ P phi2Collapse5 a 0 = lowerZ P phi1Collapse5 (a ∘ swap12) 0 ∨
        ∀ c : K,
          eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
          eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0) := by
  classical
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  have hA : ∀ m : Fin 5, rename phi2Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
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
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨hdA, hdB⟩ := stratum5c_phi2_upper1_degenerate h h5c hy0S hA0
  obtain ⟨G₁, hG₁, H⟩ := stratum5c_phi1_upper2_zero_at h h5c hy0S
  refine ⟨(∏ m : Fin 5, rename phi2Collapse5 (lowerA4 (polyFn P) m)) * rename swap12 G₁,
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m)
      ((map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr hG₁), fun a ha ↦ ?_⟩
  rw [map_mul, map_prod, eval_rename] at ha
  have hlow : ∀ m : Fin 5, eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1 m (Finset.mem_univ m)
    rwa [eval_rename] at h1
  have hG1a := (mul_ne_zero_iff.mp ha).2
  refine ⟨hlow, ?_⟩
  set p := collapseUpperProf P phi2Collapse5 a 1 with hp
  have hprodne : (∏ k ∈ Finset.univ.erase (1 : Fin 5),
      eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m
  have hpA : eval p (topASub P) = 0 := by
    have h2 := eval_clearedCollapseUpper phi2Collapse5 1 (topASub P) hAdeg a hlow
    rw [hdA, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hprodne
  have hpB : eval p (topBSub P) = 0 := by
    have h2 := eval_clearedCollapseUpper phi2Collapse5 1 (topBSub P) hBdeg a hlow
    rw [hdB, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hprodne
  have hp0 : p (w3Sub 0) = lowerZ P phi2Collapse5 a 0 := by
    rw [hp, collapseUpperProf_eq_sweepProf, ← upSlot_one_zero]
    exact sweepProf_upSlot phi2Collapse5 a (by decide : (0 : Fin 5) ≠ 1) _
  set z : Fin 5 → K := fun m ↦ lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 m) with hz
  have hz1 : z 1 = lowerZ P phi1Collapse5 (a ∘ swap12) 1 := by
    rw [hz]
    show lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 1) = _
    rw [Equiv.swap_apply_left]
    exact lowerZ_phi2_two hMA a
  obtain ⟨hA2, hB2⟩ := H (a ∘ swap12) hG1a
    (update z 0 (lowerZ P phi1Collapse5 (a ∘ swap12) 0)) (by rw [update_self])
    (by rw [update_of_ne (by decide)]; exact hz1)
  rw [sweepProf_update phi1Collapse5 (a ∘ swap12) 2 z (by decide : (0 : Fin 5) ≠ 2),
    upSlot_two_zero, ← phi2_prof1_eq, ← hp] at hA2 hB2
  by_cases hc : lowerZ P phi2Collapse5 a 0 = lowerZ P phi1Collapse5 (a ∘ swap12) 0
  · exact Or.inl hc
  · refine Or.inr fun c ↦ ?_
    have hself : update p (w3Sub 0) (lowerZ P phi2Collapse5 a 0) = p := by
      rw [← hp0, update_eq_self]
    exact topAB_eq_zero_of_two_zeros hMA (w3Sub 0) p hc
      ⟨by rw [hself]; exact hpA, by rw [hself]; exact hpB⟩ ⟨hA2, hB2⟩ c

/-! ## 2. The second alternative is impossible -/

/-- Substitution of the constant `c` for the slot `σ`. -/
def subSlot (σ : NonTop4) (c : K) : NonTop4 → MvPolynomial NonTop4 K :=
  fun v ↦ if v = σ then C c else X v

theorem eval_subSlot (σ : NonTop4) (c : K) (g : NonTop4 → K) (R : MvPolynomial NonTop4 K) :
    eval g (aeval (subSlot σ c) R) = eval (update g σ c) R := by
  rw [eval_aeval_eq]; refine congrArg (fun g' ↦ MvPolynomial.eval g' R) (funext fun w ↦ ?_)
  dsimp only [subSlot]; by_cases hw : w = σ
  · subst hw; simp
  · simp [hw]

theorem phi2_upper1_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠
      (![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi2_sweep_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub ((![3, 4] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi2_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi2Collapse5 (lowerInitSub ((![3, 4] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = w3Sub 1 := by decide

theorem phi2_upper1_pair_fac : ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ =
      phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u'.1, hw'⟩ →
      pairCollapse23 u = pairCollapse23 u' := by decide

theorem pairCollapse23_fix_upper1 : ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 → pairCollapse23 u = u := by decide

theorem fin5_unswept_34_of_one : ∀ m : Fin 5, m ≠ 1 → (∀ j, (![3, 4] : Fin 2 → Fin 5) j ≠ m) →
    m = 0 ∨ m = 2 := by decide

theorem upSlot_one_two : upSlot 1 2 = w3Sub 1 := by decide

set_option maxHeartbeats 1600000 in
/-- **Proposition 7.1, cross-multiplied.** The solve of lower `0` of `φ₂` is the solve of lower `0`
of `φ₁` at the swapped data. -/
theorem stratum5c_phi2_lower0_solve [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0)
    (hF : rename h13Collapse (wronskianSub P (w3Sub 1)) ≠ 0) :
    rename phi2Collapse5 (lowerB4 (polyFn P) 0) *
        rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) =
      rename swap12 (rename phi1Collapse5 (lowerB4 (polyFn P) 0)) *
        rename phi2Collapse5 (lowerA4 (polyFn P) 0) := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨G, hG, HG⟩ := stratum5c_phi2_two_zeros h h5c hy0S hA0
  by_contra hne
  set Xi : MvPolynomial (InitialVertex 4) K :=
    rename phi2Collapse5 (lowerB4 (polyFn P) 0) *
        rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) -
      rename swap12 (rename phi1Collapse5 (lowerB4 (polyFn P) 0)) *
        rename phi2Collapse5 (lowerA4 (polyFn P) 0) with hXi
  have hXi_ne : Xi ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
  have hA1 : rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr
      (phi1_lowerA_ne_zero_S hMA hAS 0 (by decide))
  set k : Fin 2 → Fin 5 := ![3, 4] with hk
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] with hv
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    Xi * rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) * G with hGopen
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hXi_ne hA1) hG
  have hNC (j : Fin 2) : lowerNC P phi2Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi2Collapse5 (k j) (v j) (w3Sub 1) (phi2_sweep_slot j) 0 1]
    refine mul_ne_zero ?_ ?_
    · rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero
    · fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
          (collEmb_phi2_13_injective 3 (by decide)) hF
      · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
          (collEmb_phi2_13_injective 4 (by decide)) hF
  have hAk (j : Fin 2) : rename phi2Collapse5 (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
      h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
    fin_cases j
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
        (collEmb_phi2_13_injective 3 (by decide)) hA13
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) hA13
  have hM : Gopen * (∏ j, rename phi2Collapse5 (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P phi2Collapse5 (k j) (v j) ((fun _ ↦ 0 : Fin 2 → K) j)
        ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAk j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  -- at a point of the open set the whole `y₀`-line is degenerate
  have hline : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 → ∀ c : K,
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0 := by
    intro a ha
    rw [hGopen, map_mul, map_mul] at ha
    have hXa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hA1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    obtain ⟨hlow, hor⟩ := HG a (mul_ne_zero_iff.mp ha).2
    rcases hor with heq | hall
    · exfalso
      apply hXa
      rw [eval_rename, eval_rename] at hA1a
      have hA2a := hlow 0
      unfold lowerZ at heq
      rw [hXi, map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
        eval_rename, eval_rename]
      have h3 := (div_eq_div_iff hA2a hA1a).mp heq
      linear_combination -h3
    · exact hall
  have hFc (c : K) : rename pairCollapse23
      (aeval (subSlot (w3Sub 0) c) (wronskianSub P (w3Sub 1))) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA phi2Collapse5 1 k (by decide) (by decide) v
      phi2_upper1_ne_sweep phi2_sweep_tri pairCollapse23 phi2_upper1_pair_fac
      pairCollapse23_fix_upper1 Gopen (fun _ ↦ 0) (fun _ ↦ 1) hM _ ?_ ?_
    · intro m hm hmk g c'
      rw [eval_subSlot, eval_subSlot]
      rcases fin5_unswept_34_of_one m hm hmk with rfl | rfl
      · rw [upSlot_one_zero, update_idem]
      · rw [upSlot_one_two, update_comm (by decide : w3Sub 1 ≠ w3Sub 0),
          eval_update_wronskianSub_self hMA]
    · intro a ha _
      rw [eval_subSlot]
      obtain ⟨hAc, hBc⟩ := hline a ha c
      refine eval_wronskianSub_eq_zero_of_common_root hMA (w3Sub 1) _
        (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c (w3Sub 1)) ?_ ?_
      · rw [update_eq_self]; exact hAc
      · rw [update_eq_self]; exact hBc
  apply pairAlive_y1 h
  show rename pairCollapse23 (wronskianSub P (w3Sub 1)) = 0
  refine MvPolynomial.funext fun g ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hFc ((g ∘ pairCollapse23) (w3Sub 0)))
  rw [eval_rename, eval_subSlot, update_eq_self, map_zero] at h1
  rw [eval_rename, map_zero]
  exact h1

end LeafBetaPhi2Solve

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
