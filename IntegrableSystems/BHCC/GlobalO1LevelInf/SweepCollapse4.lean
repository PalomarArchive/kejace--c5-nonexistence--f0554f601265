module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.CompensationEngine
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallZeroSweep

/-!
# Four-lower sweep of an upper face on a collapse (`SweepCollapse4`, lane L8y)

`rename_eq_zero_of_triangular_sweep_skip1_collapse` (module `Block3WallZeroSweep`) sweeps three
lowers of an upper face `r` that factors through a collapse `c` of its local coordinates, for test
polynomials independent of the fourth (skipped) top. `rename_eq_zero_of_sweep4_collapse` removes the
independence hypothesis when the fourth lower is swept as well, by a vertex `v₄` that lies in no
other swept lower and not in upper `r`: along the `v₄`-line the profile moves only in the slot
`σ` of lower `k₄`, through infinitely many values, so both `∂_σ F` and `F|_{σ = 0}` vanish at the
profile, and the skip sweep applies to each.

`clearedAB_ne_zero_of_sweep4_collapse`: the nondegeneracy statement. If the cleared `A` and `B` of
upper `r` both vanish, then `A` and `B` vanish on the locus `c`.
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

section SweepCollapse4

variable {K : Type*} [Field K]

/-- **Four-lower sweep on a collapse.** -/
theorem rename_eq_zero_of_sweep4_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k₄ : Fin 5) (hk₄r : k₄ ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne₄ : ∀ i : Fin 3, k i ≠ k₄)
    (hcover : ∀ m : Fin 5, m ≠ r → m ≠ k₄ → ∃ i, k i = m)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v) (v₄ : InitialVertex 4)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv₄_not_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v₄)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hv₄_low : ∀ (i : Fin 3) (u : NonTop4), φ (lowerInitSub (k i) u) ≠ v₄)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (s₄ : NonTop4) (hv₄_slot : ∀ u : NonTop4, φ (lowerInitSub k₄ u) = v₄ ↔ u = s₄)
    (hA : ∀ m : Fin 5, rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (hW₄ : rename (φ ∘ lowerInitSub k₄) (wronskianSub P s₄) ≠ 0)
    (F : MvPolynomial NonTop4 K) (hF : ∀ v, F.degreeOf v ≤ 1)
    (hvan : ∀ a : InitialData 4 K, (∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    rename c F = 0 := by
  classical
  have hMA := h.multiAffine
  set σ : NonTop4 := upSlot r k₄ with hσ
  -- the two parts of `F`
  set F1 := pderiv σ F with hF1
  set F0 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = σ then (0 : MvPolynomial NonTop4 K)
    else X u) F with hF0
  have hF0_ev (g : NonTop4 → K) : eval g F0 = eval (update g σ 0) F := by
    rw [hF0, eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ ?_)
    by_cases hu : u = σ
    · subst hu; simp
    · simp [hu]
  have hF1_ind (g : NonTop4 → K) (x : K) : eval (update g σ x) F1 = eval g F1 :=
    eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hF σ)) g x
  have hF0_ind (g : NonTop4 → K) (x : K) : eval (update g σ x) F0 = eval g F0 := by
    rw [hF0_ev, hF0_ev, update_idem]
  have hFsplit (g : NonTop4 → K) (x : K) :
      eval (update g σ x) F = x * eval g F1 + eval g F0 := by
    rw [eval_update_of_degreeOf_le_one (hF σ) g x, hF0_ev]
  -- the open set for the skip sweep
  let Gs : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub k₄) (wronskianSub P s₄)
  have hGs : Gs ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m) hW₄
  -- vanishing of both parts at the profile
  have hparts (a : InitialData 4 K) (ha : eval a Gs ≠ 0) :
      eval (collapseUpperProf P φ a r) F1 = 0 ∧ eval (collapseUpperProf P φ a r) F0 = 0 := by
    have ha' := ha
    dsimp only [Gs] at ha'
    rw [map_mul, map_prod] at ha'
    have hlow (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha').1) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hWa : eval (a ∘ φ ∘ lowerInitSub k₄) (wronskianSub P s₄) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha').2
      rwa [eval_rename] at h1
    set p := collapseUpperProf P φ a r with hp
    set T : Set K := {t : K | ∃ m : Fin 5,
      eval (update a v₄ t ∘ φ) (lowerA4 (polyFn P) m) = 0}ᶜ with hT
    have hTinf : T.Infinite := (finite_bad_update (P := P) φ a v₄ hlow).infinite_compl
    have hgood (t : K) (ht : t ∈ T) (m : Fin 5) :
        eval (update a v₄ t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := fun h0 ↦ ht ⟨m, h0⟩
    have hprof (t : K) : collapseUpperProf P φ (update a v₄ t) r =
        update p σ (lowerZ P φ (update a v₄ t) k₄) := by
      have hZ : lowerZ P φ (update a v₄ t) =
          update (update (lowerZ P φ a) r (lowerZ P φ (update a v₄ t) r)) k₄
            (lowerZ P φ (update a v₄ t) k₄) := by
        funext m
        by_cases hm : m = k₄
        · subst hm; rw [update_self]
        · rw [update_of_ne hm]
          by_cases hmr : m = r
          · subst hmr; rw [update_self]
          · rw [update_of_ne hmr]
            obtain ⟨i, rfl⟩ := hcover m hmr hm
            exact lowerZ_update_of_not_mem hMA φ a (k i) v₄ t (hv₄_low i)
      rw [collapseUpperProf_eq_sweepProf, hZ, sweepProf_update_data_of_not_up φ a r _ v₄ t
        hv₄_not_up, sweepProf_update φ a r _ hk₄r, sweepProf_update_self, hp,
        collapseUpperProf_eq_sweepProf, update_self]
    let Q : Polynomial K := Polynomial.C (eval p F0) + Polynomial.C (eval p F1) * Polynomial.X
    have hQ (Y : K) : Q.eval Y = Y * eval p F1 + eval p F0 := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a v₄ t) k₄) T := by
      intro t ht t' ht' heq
      exact lowerZ_update_inj hMA φ a k₄ v₄ s₄ hv₄_slot hWa (hgood t ht k₄) (hgood t' ht' k₄) heq
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show Q.eval _ = 0
      rw [hQ, ← hFsplit, ← hprof]
      exact hvan _ (hgood t ht)
    have e0 := hQ 0
    have e1 := hQ 1
    rw [hQ0, Polynomial.eval_zero] at e0 e1
    constructor
    · linear_combination e0 - e1
    · linear_combination -e0
  -- a base point for the skip sweep
  have hP3 : Gs * ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 :=
    mul_ne_zero hGs (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
  rw [map_mul, map_prod] at ha₀
  have ha₀G : eval a₀ Gs ≠ 0 := (mul_ne_zero_iff.mp ha₀).1
  have ha₀G' := ha₀G
  dsimp only [Gs] at ha₀G'
  rw [map_mul, map_prod] at ha₀G'
  have ha₀low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀G').1) m (Finset.mem_univ m)
    rwa [eval_rename] at h1
  have hnc (j : Fin 3) := exists_nc_of_wronskian_at_slot hMA φ (k j) (v j) (s j) (hv_slot j) a₀
    (by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1)
  have hskip (F' : MvPolynomial NonTop4 K) (hind : ∀ (g : NonTop4 → K) (x : K),
      eval (update g σ x) F' = eval g F')
      (hv' : ∀ a : InitialData 4 K, eval a Gs ≠ 0 → eval (collapseUpperProf P φ a r) F' = 0) :
      rename c F' = 0 :=
    rename_eq_zero_of_triangular_sweep_skip1_collapse hMA φ r k₄ hk₄r k hk_inj hk_ne_r hk_ne₄ v
      hv_inj c hc_fac hc_fix hv_not_up hv_tri Gs a₀ ha₀G (fun m _ _ ↦ ha₀low m) hnc F' hind
      (fun a ha _ ↦ hv' a ha)
  have h1 := hskip F1 hF1_ind fun a ha ↦ (hparts a ha).1
  have h0 := hskip F0 hF0_ind fun a ha ↦ (hparts a ha).2
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  have hs := hFsplit (g ∘ c) ((g ∘ c) σ)
  rw [update_eq_self] at hs
  rw [hs, ← eval_rename, ← eval_rename, h1, h0, map_zero]; ring

/-- **Nondegeneracy from a four-lower sweep on a collapse.** If the cleared `A` and `B` of upper `r`
both vanish, then `A` and `B` vanish on the locus `c`. -/
theorem rename_topAB_eq_zero_of_sweep4_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k₄ : Fin 5) (hk₄r : k₄ ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne₄ : ∀ i : Fin 3, k i ≠ k₄)
    (hcover : ∀ m : Fin 5, m ≠ r → m ≠ k₄ → ∃ i, k i = m)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v) (v₄ : InitialVertex 4)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv₄_not_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v₄)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hv₄_low : ∀ (i : Fin 3) (u : NonTop4), φ (lowerInitSub (k i) u) ≠ v₄)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (s₄ : NonTop4) (hv₄_slot : ∀ u : NonTop4, φ (lowerInitSub k₄ u) = v₄ ↔ u = s₄)
    (hA : ∀ m : Fin 5, rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (hW₄ : rename (φ ∘ lowerInitSub k₄) (wronskianSub P s₄) ≠ 0)
    (hdeg : clearedCollapseUpper P φ r (topASub P) = 0 ∧
      clearedCollapseUpper P φ r (topBSub P) = 0) :
    rename c (topASub P) = 0 ∧ rename c (topBSub P) = 0 := by
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  have hv (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (h0 : clearedCollapseUpper P φ r R = 0) (a : InitialData 4 K)
      (hlow : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
      eval (collapseUpperProf P φ a r) R = 0 := by
    have he := eval_clearedCollapseUpper_erase φ r R hR a (fun m _ ↦ hlow m)
    rw [h0, map_zero] at he
    have hprod : (∏ m ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m
    exact (mul_eq_zero.mp he.symm).resolve_left hprod
  exact ⟨rename_eq_zero_of_sweep4_collapse h φ r k₄ hk₄r k hk_inj hk_ne_r hk_ne₄ hcover v hv_inj v₄
      c hc_fac hc_fix hv_not_up hv₄_not_up hv_tri hv₄_low s hv_slot s₄ hv₄_slot hA hW hW₄ _ hAdeg
      (hv _ hAdeg hdeg.1),
    rename_eq_zero_of_sweep4_collapse h φ r k₄ hk₄r k hk_inj hk_ne_r hk_ne₄ hcover v hv_inj v₄
      c hc_fac hc_fix hv_not_up hv₄_not_up hv_tri hv₄_low s hv_slot s₄ hv₄_slot hA hW hW₄ _ hBdeg
      (hv _ hBdeg hdeg.2)⟩

end SweepCollapse4

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
