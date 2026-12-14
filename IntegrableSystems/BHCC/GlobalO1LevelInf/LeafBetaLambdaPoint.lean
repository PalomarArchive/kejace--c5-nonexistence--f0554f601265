module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaTwoZeros

/-!
# The locus `Λ` in pointwise form (O1 lane BETA)

`docs/conjectures/o1-level-inf-beta.md`, §7.2 and §7.8 (item 2).

* `eval_sweepProf_eq_zero_of_sweepN_fixed`: the `n`-lower triangular sweep of an upper face in which
  the lowers that are not swept keep their solves (the sweeping vertices do not lie in them). `F` need
  not be independent of their slots.
* `stratum5c_phi1_upper2_zero_at`: Stratum 5c with `y₀` alive on `S₁`. On a nonempty open set of data
  `a` of the placement `φ₁`, `A = B = 0` at the direct coordinates of upper `2` with the solves of
  lowers `0, 1` at their slots `y₀, y₁` and **arbitrary** values at the slots `y₂, y₃` (the solves of
  lowers `3, 4` are swept by `{0,1,4}`, `{0,1,3}`, their slots `y₂` on `H₂₃`).

On `φ₁` the solves of lowers `0, 1` are both the solve `g` on `S₁` at `(a_∅; U, W, a₂₃₄)` (they differ
in dead slots only), and the direct coordinates of upper `2` are `b = U`, `u₂ = u₃ = W`,
`w₂₃ = a₂₃₄` and seven free ones. So this is "`A = B = 0` on
`Λ = H₂₃ ∩ {y₀ = y₁ = g(b, u₂, w₂₃)}`".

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

section LeafBetaLambdaPoint

variable {K : Type*} [Field K]

/-- **The `n`-lower triangular sweep with the other lowers fixed.** As
`eval_sweepProf_eq_zero_of_sweepN`, for an arbitrary `F`: the sweeping vertices do not lie in the
lowers that are not swept, and the conclusion holds for every `z` that agrees with the solves of
those lowers. -/
theorem eval_sweepProf_eq_zero_of_sweepN_fixed [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) {n : ℕ}
    (k : Fin n → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (v : Fin n → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin n) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin n, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hv_fixed : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → ∀ (j : Fin n) (u : NonTop4),
      φ (lowerInitSub m u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K) (t₁ t₂ : Fin n → K)
    (F : MvPolynomial NonTop4 K)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0)
    (a : InitialData 4 K)
    (ha : eval a (Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j))) ≠ 0)
    (z : Fin 5 → K)
    (hzf : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → z m = lowerZ P φ a m) :
    eval (sweepProf φ a r z) F = 0 := by
  classical
  let M : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)
  have hM_eval (a : InitialData 4 K) : eval a M ≠ 0 ↔ eval a Gopen ≠ 0 ∧
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) ∧
      ∀ j, eval a (lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)) ≠ 0 := by
    simp only [M, map_mul, map_prod, eval_rename, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, not_or, not_exists]
    tauto
  let T : ℕ → Prop := fun m ↦ ∀ a : InitialData 4 K, eval a M ≠ 0 →
    ∀ z : Fin 5 → K, (∀ j : Fin n, j.val < m → z (k j) = lowerZ P φ a (k j)) →
      (∀ m' : Fin 5, m' ≠ r → (∀ j, k j ≠ m') → z m' = lowerZ P φ a m') →
      eval (sweepProf φ a r z) F = 0
  have hTn : T n := by
    intro a ha z hz hzf
    obtain ⟨hG, hlow, -⟩ := (hM_eval a).mp ha
    have hprof : sweepProf φ a r z = collapseUpperProf P φ a r := by
      funext u
      rw [collapseUpperProf_eq_sweepProf]; unfold sweepProf
      split_ifs with hw
      · rfl
      · obtain ⟨-, hmr⟩ := eq_upSlot_of_not_lt r u hw
        by_cases hmk : ∃ j, k j = missCoord (Fin.insertNth r true u.1)
        · obtain ⟨j, hj⟩ := hmk; rw [← hj]; exact hz j j.2
        · push Not at hmk
          exact hzf _ hmr hmk
    rw [hprof]
    exact hvan a hG hlow
  have hstep : ∀ m, (hm : m < n) → T (m + 1) → T m := by
    intro m hm hT a ha z hz hzf
    let jm : Fin n := ⟨m, hm⟩
    obtain ⟨-, hlow, hP⟩ := (hM_eval a).mp ha
    let Aq := uniSlice (v jm) a (rename φ (lowerA4 (polyFn P) (k jm)))
    let Bq := uniSlice (v jm) a (rename φ (lowerB4 (polyFn P) (k jm)))
    let Mq := uniSlice (v jm) a M
    have hAq : Aq ≠ 0 := fun h0 ↦ hlow jm (by
      have h1 := congrArg (Polynomial.eval (a (v jm))) h0
      rwa [uniSlice_eval, update_eq_self, eval_rename, Polynomial.eval_zero] at h1)
    have hMq : Mq ≠ 0 := fun h0 ↦ ha (by
      have h1 := congrArg (Polynomial.eval (a (v jm))) h0
      rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1)
    have hncq : ∃ x₁ x₂ : K, Bq.eval x₁ * Aq.eval x₂ ≠ Bq.eval x₂ * Aq.eval x₁ := by
      refine ⟨t₁ jm, t₂ jm, ?_⟩
      simp only [Aq, Bq, uniSlice_eval, eval_rename]
      have h1 := hP jm; rw [eval_lowerNC] at h1; exact sub_ne_zero.mp h1
    have hinf := rat_image_infinite hAq hMq hncq
    let s := upSlot r (k jm)
    let g := sweepProf φ a r z
    have hpq : uniSlice s g F = 0 := by
      refine poly_eq_zero_of_eval_zero_on_infinite hinf ?_
      rintro y ⟨t, -, hMt, rfl⟩
      rw [uniSlice_eval]
      have hMa' : eval (update a (v jm) t) M ≠ 0 := by
        have h1 := hMt; dsimp only [Mq] at h1; rwa [uniSlice_eval] at h1
      have hT' := hT (update a (v jm) t) hMa'
        (update z (k jm) (-Bq.eval t / Aq.eval t)) ?_ ?_
      · rwa [sweepProf_update φ _ r z (hk_ne jm),
          sweepProf_update_data_of_not_up φ a r z _ t (hv_not_up jm)] at hT'
      · intro j hj
        by_cases hjm : j = jm
        · subst hjm
          rw [update_self]
          simp only [Aq, Bq, uniSlice_eval, eval_rename, lowerZ]
        · have hkj : k j ≠ k jm := fun h ↦ hjm (hk_inj h)
          have hjlt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
            omega
          rw [update_of_ne hkj, hz j hjlt,
            lowerZ_update_of_not_mem hMA φ a (k j) (v jm) t (hv_tri j jm hjlt)]
      · intro m' hmr hmk
        rw [update_of_ne (fun h ↦ hmk jm h.symm), hzf m' hmr hmk,
          lowerZ_update_of_not_mem hMA φ a m' (v jm) t (hv_fixed m' hmr hmk jm)]
    have h1 := congrArg (Polynomial.eval (g s)) hpq
    rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1
  have hT0 : T 0 := by
    have key : ∀ d, T (n - d) := by
      intro d
      induction d with
      | zero => simpa using hTn
      | succ d ih =>
        by_cases hd : d < n
        · have he : n - d = (n - (d + 1)) + 1 := by omega
          rw [he] at ih; exact hstep _ (by omega) ih
        · have he : n - (d + 1) = n - d := by omega
          rw [he]; exact ih
    simpa using key n
  exact hT0 a ha z (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) hzf

/-! ## The profile of upper `2` of `φ₁` -/

theorem phi1_upper2_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
    phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩ ≠
      (![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi1_sweep_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4,
    phi1Collapse5 (lowerInitSub ((![3, 4] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi1_sweep_fixed : ∀ m : Fin 5, m ≠ 2 → (∀ j, (![3, 4] : Fin 2 → Fin 5) j ≠ m) →
    ∀ (j : Fin 2) (u : NonTop4), phi1Collapse5 (lowerInitSub m u) ≠
      (![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi1_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi1Collapse5 (lowerInitSub ((![3, 4] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = w3Sub 2 := by decide

theorem fin5_unswept_34 : ∀ m : Fin 5, m ≠ 2 → (∀ j, (![3, 4] : Fin 2 → Fin 5) j ≠ m) →
    m = 0 ∨ m = 1 := by decide

set_option maxHeartbeats 800000 in
/-- **`A = B = 0` on `Λ`, pointwise.** Stratum 5c with `y₀` alive on `S₁`: at generic data `a` of
`φ₁`, `A` and `B` vanish at the profile of upper `2` with the solves of lowers `0, 1` at their slots
and arbitrary values at the slots of lowers `3, 4`. -/
theorem stratum5c_phi1_upper2_zero_at [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      ∀ z : Fin 5 → K, z 0 = lowerZ P phi1Collapse5 a 0 → z 1 = lowerZ P phi1Collapse5 a 1 →
        eval (sweepProf phi1Collapse5 a 2 z) (topASub P) = 0 ∧
          eval (sweepProf phi1Collapse5 a 2 z) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hy2 := pairAlive_y2 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨hdA, hdB⟩ := stratum5c_phi1_upper_degenerate h h5c hy0S 2 (by decide)
  set k : Fin 2 → Fin 5 := ![3, 4] with hk
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] with hv
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) with hGopen
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m
  have hNC (j : Fin 2) : lowerNC P phi1Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi1Collapse5 (k j) (v j) (w3Sub 2) (phi1_sweep_slot j) 0 1]
    refine mul_ne_zero ?_ ?_
    · rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero
    · fin_cases j
      · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy2
      · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy2
  have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hcl : clearedCollapseUpper P phi1Collapse5 2 R = 0) :
      ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
        (∀ j, eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) (k j)) ≠ 0) →
        eval (collapseUpperProf P phi1Collapse5 a 2) R = 0 := by
    intro a hG _
    have hlow : ∀ m : Fin 5, eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hG) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have h2 := eval_clearedCollapseUpper phi1Collapse5 2 R hR a hlow
    rw [hcl, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  refine ⟨Gopen * (∏ j, rename phi1Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j, lowerNC P phi1Collapse5 (k j) (v j) 0 1),
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j), fun a ha z hz0 hz1 ↦ ?_⟩
  have hzf : ∀ m : Fin 5, m ≠ 2 → (∀ j, k j ≠ m) → z m = lowerZ P phi1Collapse5 a m := by
    intro m hm hmk
    rcases fin5_unswept_34 m hm hmk with rfl | rfl
    · exact hz0
    · exact hz1
  exact ⟨eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi1Collapse5 2 k (by decide) (by decide) v
      phi1_upper2_ne_sweep phi1_sweep_tri phi1_sweep_fixed Gopen (fun _ ↦ 0) (fun _ ↦ 1)
      (topASub P) (hvan _ hAdeg hdA) a ha z hzf,
    eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi1Collapse5 2 k (by decide) (by decide) v
      phi1_upper2_ne_sweep phi1_sweep_tri phi1_sweep_fixed Gopen (fun _ ↦ 0) (fun _ ↦ 1)
      (topBSub P) (hvan _ hBdeg hdB) a ha z hzf⟩

end LeafBetaLambdaPoint

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
