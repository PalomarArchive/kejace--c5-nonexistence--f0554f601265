module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi2

/-!
# The placement `φ₂`: upper `1` is degenerate (O1 lane BETA)

`docs/conjectures/o1-level-inf-beta.md`, §7.3 and §7.8.

* `clearedCollapseUpper_eq_zero_of_dead_direction_generic`: the dead-direction rule
  (`clearedCollapseUpper_eq_zero_of_dead_direction`) with its hypothesis `hdir` required only on a
  nonempty open set of data (`eval a Gdir ≠ 0`). The proof is the same; `Gdir` is one more factor
  of the genericity polynomial.
* `cross_update_of_wronskian_eq_zero`: where `W_v(P)` vanishes, the direction `[A : B]` does not
  depend on the slot `v`.
* `stratum5c_phi2_upper1_degenerate`: Stratum 5c with `y₀` alive on `S₁`, and `A ≢ 0` at lower `0`
  of `φ₂` (a generic point of `S₁^{(1)} = {u₀ = u₂ = u₃, w₀₂ = w₀₃ = w₂₃}`). Then the cleared pair of
  upper `1` of `φ₂` vanishes identically. Proof: the vertex `{2,3,4}` lies in lowers `0, 1` only and
  in neither upper `0` nor upper `1`; it moves upper `0` through `Z₁` (slot `y₀` of lower `1` on
  `H₂₃`), whose profile is dense, and it moves upper `1` only at its slot `y₀`, which is dead there
  (`stratum5c_phi2_upper1_dead_y0`).

So at generic data of `φ₂` the profile of upper `1` is a zero of `(A, B)`. By
`stratum5c_phi1_upper2_zero_at` the same line in the direction `y₀` has the zero `y₀ = g`. With
`topAB_eq_zero_of_two_zeros`: the solve of lower `0` of `φ₂` equals `g`, or `A = B = 0` on the whole
line (§7.3). This last step is not in this module.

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

section LeafBetaPhi2Upper

variable {K : Type*} [Field K]

/-! ## 1. The dead-direction rule with a generic hypothesis -/

/-- **Dead-direction rule, generic form.** -/
theorem clearedCollapseUpper_eq_zero_of_dead_direction_generic [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {m₀ r₁ : Fin 5} (hr : r₁ ≠ m₀) (e : InitialVertex 4)
    (he1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ e)
    (he2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth m₀ true u.1) < 4),
      φ ⟨Fin.insertNth m₀ true u.1, hw⟩ ≠ e)
    (hZe : ∀ k : Fin 5, k ≠ m₀ → k ≠ r₁ → ∀ u : NonTop4, φ (lowerInitSub k u) ≠ e)
    (sW : NonTop4) (hWiff : ∀ u : NonTop4, φ (lowerInitSub m₀ u) = e ↔ u = sW)
    (Gdir : MvPolynomial (InitialVertex 4) K) (hGdir : Gdir ≠ 0)
    (hdir : ∀ a : InitialData 4 K, eval a Gdir ≠ 0 → ∀ x : K,
      eval (update (collapseUpperProf P φ a m₀) (upSlot m₀ r₁) x) (topBSub P) *
          eval (collapseUpperProf P φ a m₀) (topASub P) =
        eval (collapseUpperProf P φ a m₀) (topBSub P) *
          eval (update (collapseUpperProf P φ a m₀) (upSlot m₀ r₁) x) (topASub P))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hWm : rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0)
    (hWr₁ : clearedUpperW P φ r₁ (upSlot r₁ m₀) ≠ 0) :
    clearedCollapseUpper P φ m₀ (topASub P) = 0 ∧
      clearedCollapseUpper P φ m₀ (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  set σ1 := upSlot r₁ m₀ with hσ1
  set τ := upSlot m₀ r₁ with hτ
  have key (R : MvPolynomial NonTop4 K) (hRdeg : ∀ v, R.degreeOf v ≤ 1)
      (hR : clearedCollapseUpper P φ m₀ R ≠ 0)
      (hRab : ∀ g : NonTop4 → K, eval g R ≠ 0 → eval g (topASub P) ≠ 0 ∨ eval g (topBSub P) ≠ 0) :
      False := by
    let Gp : MvPolynomial (InitialVertex 4) K :=
      (∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k)) *
        rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) * clearedCollapseUpper P φ m₀ R *
        clearedUpperW P φ r₁ σ1 * Gdir
    have hGp : Gp ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k) hWm) hR) hWr₁) hGdir
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGp
    have hsplit (b : InitialData 4 K) (hb : eval b Gp ≠ 0) :
        (∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) ∧
        eval (b ∘ φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0 ∧
        eval (collapseUpperProf P φ b m₀) R ≠ 0 ∧
        eval (collapseUpperProf P φ b r₁) (wronskianSub P σ1) ≠ 0 ∧ eval b Gdir ≠ 0 := by
      dsimp only [Gp] at hb
      rw [map_mul, map_mul, map_mul, map_mul, map_prod] at hb
      have hdirb := (mul_ne_zero_iff.mp hb).2
      have hb := (mul_ne_zero_iff.mp hb).1
      have h123 := (mul_ne_zero_iff.mp hb).1
      have h12 := (mul_ne_zero_iff.mp h123).1
      have hlow (k : Fin 5) : eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
        have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h12).1) k (Finset.mem_univ k)
        rwa [eval_rename] at h1
      refine ⟨hlow, ?_, ?_, ?_, hdirb⟩
      · have h1 := (mul_ne_zero_iff.mp h12).2
        rwa [eval_rename] at h1
      · have h1 := (mul_ne_zero_iff.mp h123).2
        rw [eval_clearedCollapseUpper_erase φ m₀ R hRdeg b (fun k _ ↦ hlow k)] at h1
        exact right_ne_zero_of_mul h1
      · have h1 := (mul_ne_zero_iff.mp hb).2
        rw [eval_clearedUpperW hMA φ r₁ σ1 b (fun k _ ↦ hlow k)] at h1
        exact right_ne_zero_of_mul h1
    obtain ⟨hlow, hWa, hRa, hW1a, hGa⟩ := hsplit a ha
    set T : Set K := {t : K | eval (update a e t) Gp = 0}ᶜ with hT
    have hTinf : T.Infinite := (finite_bad_line Gp a e ha).infinite_compl
    set p1 := collapseUpperProf P φ a r₁ with hp1
    set p2 := collapseUpperProf P φ a m₀ with hp2
    set α := eval p2 (topASub P)
    set β := eval p2 (topBSub P)
    have hZfun (t : K) : lowerZ P φ (update a e t) =
        update (update (lowerZ P φ a) r₁ (lowerZ P φ (update a e t) r₁)) m₀
          (lowerZ P φ (update a e t) m₀) := by
      funext k
      by_cases hk : k = m₀
      · subst hk; rw [update_self]
      · rw [update_of_ne hk]
        by_cases hk1 : k = r₁
        · subst hk1; rw [update_self]
        · rw [update_of_ne hk1]
          exact lowerZ_update_of_not_mem hMA φ a k e t (hZe k hk hk1)
    have hprof1 (t : K) : collapseUpperProf P φ (update a e t) r₁ =
        update p1 σ1 (lowerZ P φ (update a e t) m₀) := by
      rw [collapseUpperProf_eq_sweepProf, hZfun, sweepProf_update_data_of_not_up φ a r₁ _ e t he1,
        sweepProf_update φ a r₁ _ hr.symm, sweepProf_update_self, hp1,
        collapseUpperProf_eq_sweepProf, update_self]
    have hprof2 (t : K) : collapseUpperProf P φ (update a e t) m₀ =
        update p2 τ (lowerZ P φ (update a e t) r₁) := by
      rw [collapseUpperProf_eq_sweepProf, hZfun, sweepProf_update_data_of_not_up φ a m₀ _ e t he2,
        sweepProf_update_self, sweepProf_update φ a m₀ _ hr, hp2, collapseUpperProf_eq_sweepProf,
        update_of_ne hr, update_self]
    -- the relation at a good `t`
    have hstep (t : K) (ht : t ∈ T) :
        eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topASub P) * β -
          eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topBSub P) * α = 0 := by
      have htG : eval (update a e t) Gp ≠ 0 := ht
      obtain ⟨hlowt, -, hRt, -, -⟩ := hsplit _ htG
      have hc := cross_at h φ r₁ m₀ (update a e t) hlowt
      rw [hprof1, hprof2] at hc
      rw [hprof2] at hRt
      have hd := hdir a hGa (lowerZ P φ (update a e t) r₁)
      rw [← hp2] at hd
      rcases hRab _ hRt with hA2 | hB2
      · refine mul_left_cancel₀ hA2 ?_
        linear_combination
          (-eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topASub P)) * hd + α * hc
      · refine mul_left_cancel₀ hB2 ?_
        linear_combination β * hc -
          eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topBSub P) * hd
    have fA := eval_update_of_degreeOf_le_one (hAdeg σ1) p1
    have fB := eval_update_of_degreeOf_le_one (hBdeg σ1) p1
    let Rp : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval (update p1 σ1 0) (topASub P)) +
          Polynomial.C (MvPolynomial.eval p1 (pderiv σ1 (topASub P))) * Polynomial.X) *
        Polynomial.C β -
      (Polynomial.C (MvPolynomial.eval (update p1 σ1 0) (topBSub P)) +
          Polynomial.C (MvPolynomial.eval p1 (pderiv σ1 (topBSub P))) * Polynomial.X) *
        Polynomial.C α
    have hRp (Y : K) : Rp.eval Y =
        eval (update p1 σ1 Y) (topASub P) * β - eval (update p1 σ1 Y) (topBSub P) * α := by
      simp only [Rp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [fA Y, fB Y]; ring
    have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a e t) m₀) T := by
      intro t ht t' ht' heq
      exact lowerZ_update_inj hMA φ a m₀ e sW hWiff hWa ((hsplit _ ht).1 m₀) ((hsplit _ ht').1 m₀)
        heq
    have hR0 : Rp = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Rp ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show Rp.eval _ = 0
      rw [hRp]; exact hstep t ht
    have hR1 := hRp 1
    have hRz := hRp 0
    rw [hR0, Polynomial.eval_zero] at hR1 hRz
    have gA := fA (p1 σ1)
    have gB := fB (p1 σ1)
    have gA1 := fA 1
    have gB1 := fB 1
    rw [update_eq_self] at gA gB
    set A0 := eval (update p1 σ1 0) (topASub P)
    set B0 := eval (update p1 σ1 0) (topBSub P)
    set A' := eval p1 (pderiv σ1 (topASub P))
    set B' := eval p1 (pderiv σ1 (topBSub P))
    have h0' : A0 * β - B0 * α = 0 := by linear_combination -hRz
    have h1' : A' * β - B' * α = 0 := by
      linear_combination -hR1 + hRz - β * gA1 + α * gB1
    apply hW1a
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rcases hRab _ hRa with hA2 | hB2
    · refine mul_left_cancel₀ hA2 ?_
      linear_combination (α * A') * gB - (α * B') * gA - A' * h0' + A0 * h1'
    · refine mul_left_cancel₀ hB2 ?_
      linear_combination (β * A') * gB - (β * B') * gA + B0 * h1' - B' * h0'
  by_contra hnd
  have hnd' : clearedCollapseUpper P φ m₀ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ m₀ (topBSub P) ≠ 0 := by
    by_contra hc; push Not at hc; exact hnd hc
  rcases hnd' with hX | hX
  · exact key _ hAdeg hX fun _ hg ↦ Or.inl hg
  · exact key _ hBdeg hX fun _ hg ↦ Or.inr hg

/-- Where `W_v(P)` vanishes, the direction `[A : B]` does not depend on the slot `v`. -/
theorem cross_update_of_wronskian_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : NonTop4) (g : NonTop4 → K) (hW : eval g (wronskianSub P v) = 0) (x : K) :
    eval (update g v x) (topBSub P) * eval g (topASub P) =
      eval g (topBSub P) * eval (update g v x) (topASub P) := by
  classical
  have hA : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hB : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have eA := eval_update_of_degreeOf_le_one hA g
  have eB := eval_update_of_degreeOf_le_one hB g
  have hAg := eA (g v)
  have hBg := eB (g v)
  rw [update_eq_self] at hAg hBg
  rw [wronskianSub, map_sub, map_mul, map_mul] at hW
  rw [eA x, eB x]
  linear_combination (g v - x) * hW + eval g (topBSub P) * hAg - eval g (topASub P) * hBg

/-! ## 2. Placement facts for `φ₂` -/

theorem phi2_lower_facP1 : ∀ u : NonTop4, phi2Collapse5 (lowerInitSub 1 u) =
    collEmb phi2Collapse5 pairCollapse23 1 (pairCollapse23 u) := by decide

theorem collEmb_phi2P1_injective : Injective (collEmb phi2Collapse5 pairCollapse23 1) := by decide

theorem phi2_lower_facS2 : ∀ u : NonTop4, phi2Collapse5 (lowerInitSub 2 u) =
    collEmb phi2Collapse5 s1Collapse4 2 (s1Collapse4 u) := by decide

theorem collEmb_phi2S2_injective : Injective (collEmb phi2Collapse5 s1Collapse4 2) := by decide

theorem phi2_lower_fac13 : ∀ k : Fin 5, 3 ≤ k.val → ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub k u) = collEmb phi2Collapse5 h13Collapse k (h13Collapse u) := by
  decide

theorem collEmb_phi2_13_injective : ∀ k : Fin 5, 3 ≤ k.val →
    Injective (collEmb phi2Collapse5 h13Collapse k) := by decide

theorem phi2_upper0_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

theorem phi2_upper1_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

theorem phi2_lower_ne_e01 : ∀ k : Fin 5, k ≠ 1 → k ≠ 0 → ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub k u) ≠ edgeY5 0 1 (by decide) := by decide

theorem phi2_lower1_e01_iff : ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub 1 u) = edgeY5 0 1 (by decide) ↔ u = w3Sub 0 := by decide

theorem upSlot_one_zero : upSlot 1 0 = w3Sub 0 := by decide

theorem fin5_all : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide

theorem h13Collapse_y0_iff : ∀ w : NonTop4, h13Collapse w = w3Sub 0 ↔ w = w3Sub 0 := by decide

theorem phi2_upper0_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      phi2Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem phi2_upper0_ne_edge : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi2_lower_ne_edge0 : ∀ i j : Fin 4, i < j → ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub i.succ u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

theorem phi2_lower_edge0_iff : ∀ (j : Fin 4) (u : NonTop4),
    phi2Collapse5 (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

/-- The slope of lower `2` of `φ₂` is that of lower `1` of `φ₁` at the swapped data. -/
theorem eval_phi2_lowerA_two [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) :
    eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) =
      eval ((a ∘ swap12) ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) := by
  rw [lowerA4_eq_rename_topASub hMA, eval_rename, phi2_lower2_comp,
    lowerA4_eq_rename_topASub hMA, eval_rename]

/-! ## 3. Upper `1` of `φ₂` is degenerate -/

set_option maxHeartbeats 800000 in
/-- **Upper `1` of `φ₂` is degenerate.** Stratum 5c with `y₀` alive on `S₁`, and `A ≢ 0` at lower
`0` of `φ₂`. -/
theorem stratum5c_phi2_upper1_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0) :
    clearedCollapseUpper P phi2Collapse5 1 (topASub P) = 0 ∧
      clearedCollapseUpper P phi2Collapse5 1 (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hy13 := h13Alive_y0 h
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    hy13 (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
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
  have hW1 : rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective hy0
  have hWup0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 := by
    refine clearedUpperW_ne_zero_of_slots h phi2Collapse5 0 _ (fun j : Fin 4 ↦ j.succ)
      (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
      (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) phi2_upper0_inj
      phi2_upper0_ne_edge phi2_lower_ne_edge0 (fun _ ↦ w3Sub 0) phi2_lower_edge0_iff
      (fun _ ↦ hA _) ?_
    intro j; fin_cases j
    · exact hW1
    · exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hy0S
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
        (collEmb_phi2_13_injective 3 (by decide)) hy13
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) hy13
  obtain ⟨Gdir, hGdir, hdead⟩ := stratum5c_phi2_upper1_dead_y0 h h5c hy0S
  refine clearedCollapseUpper_eq_zero_of_dead_direction_generic h phi2Collapse5 (m₀ := 1) (r₁ := 0)
    (by decide) (edgeY5 0 1 (by decide)) phi2_upper0_ne_e01 phi2_upper1_ne_e01 phi2_lower_ne_e01
    (w3Sub 0) phi2_lower1_e01_iff Gdir hGdir ?_ hA hW1 hWup0
  intro a ha x
  rw [upSlot_one_zero]
  exact cross_update_of_wronskian_eq_zero hMA (w3Sub 0) _ (hdead a ha) x

end LeafBetaPhi2Upper

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
