module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaCaseB
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDiag

/-!
# Stratum 5c: `y₀` alive on `S₁` makes `y₂` dead on `S₁` (`LeafBetaY2`, O1 lane BETA)

`wronskian_S1_dir1_dir3_of_dir0_ne_zero` (module `LeafGammaAndI1`) shows that in Stratum 5c an alive
slot `y₀` on `S₁` makes `y₁` and `y₃` dead on `S₁`. This module adds `y₂`:

`stratum5c_y2_dead_of_y0_alive`, `stratum5c_w01_dead_of_y0_alive`,
`stratum5c_w02_dead_of_y0_alive`: for every `AllDegCandidate` in Stratum 5c, if `y₀` is alive on
`S₁`, then `y₂`, `w₀₁` and `w₀₂` are dead on `S₁`.

So in Stratum 5c either `y₀` is dead on `S₁`, or `y₀` is the only alive slot among `y₀, …, y₃` on
`S₁` and the solve on `S₁` depends on `b, u₀, U, w₀₃, W, y₀` only. The proof (found in the informal round `o1-leaf-beta-residuals-20261201`, Lemma 4 of the third
draft) uses no engine statement:

* `phiS0_upper_degenerate`: in the placement `φS0` (lower `0` on `Σ`) every upper `i ≥ 1` is
  degenerate for every value `c₀` of the slot of `Z₀`. The vertex `privY0 i` moves upper `0`
  (through `Z_i`, slot `y₀` of `S₁`, alive) and does not enter upper `i`; the two-point `c₀`
  identity `topAB_eq_zero_of_c0_two_point` gives `A = B = 0` at the profile.
* For `i = 3` the profile is on `T₀`, the slots of `Z₁, Z₂` are swept by `{0,2,4}`, `{0,1,4}` (the
  slots `y₂` of lowers `1, 2` on `S₁`), the slot of `Z₀` is free, and `W_{y₃}(P)` does not depend on
  the slot of `Z₄`. So `y₃` is dead on `T₀`, hence on `D`.
* `diagAlive_y3`: `y₃` is alive on `D` (`diagAlive_y0` for `revDirPoly P`).

`rename_eq_zero_of_sweepN_collapse` is the sweep of any number of lowers of an upper face whose
direct coordinates factor through a collapse.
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

section LeafBetaY2

variable {K : Type*} [Field K]

/-! ## 1. Sweep of `n` lowers on a collapse -/

/-- **The `n`-lower triangular sweep, pointwise form.** As `eval_zero_of_sweepN`, without the
injectivity of the direct coordinates: at every data point where `Gopen`, the swept slopes and the
swept two-point minors are nonzero, `F` vanishes at the profile with arbitrary values at the solved
slots. -/
theorem eval_sweepProf_eq_zero_of_sweepN [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) {n : ℕ}
    (k : Fin n → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (v : Fin n → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin n) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin n, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K) (t₁ t₂ : Fin n → K)
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot r m) c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0)
    (a : InitialData 4 K)
    (ha : eval a (Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j))) ≠ 0)
    (z : Fin 5 → K) : eval (sweepProf φ a r z) F = 0 := by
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
      eval (sweepProf φ a r z) F = 0
  have hTn : T n := by
    intro a ha z hz
    obtain ⟨hG, hlow, -⟩ := (hM_eval a).mp ha
    rw [eval_eq_of_indep_finset F
      ((Finset.univ.filter fun m : Fin 5 ↦ m ≠ r ∧ ∀ j, k j ≠ m).image (upSlot r)) ?_ _
      (collapseUpperProf P φ a r) ?_]
    · exact hvan a hG hlow
    · intro u hu g c
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hmr, hmk⟩ := (Finset.mem_filter.mp hm).2
      exact hF_indep m hmr hmk g c
    · intro u hu
      rw [collapseUpperProf_eq_sweepProf]; unfold sweepProf
      split_ifs with hw
      · rfl
      · obtain ⟨hu_eq, hmr⟩ := eq_upSlot_of_not_lt r u hw
        by_cases hmk : ∃ j, k j = missCoord (Fin.insertNth r true u.1)
        · obtain ⟨j, hj⟩ := hmk; rw [← hj]; exact hz j j.2
        · push Not at hmk
          exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hmr, hmk⟩, hu_eq.symm⟩) hu
  have hstep : ∀ m, (hm : m < n) → T (m + 1) → T m := by
    intro m hm hT a ha z hz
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
        (update z (k jm) (-Bq.eval t / Aq.eval t)) ?_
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
  exact hT0 a ha z (fun j hj ↦ absurd hj (Nat.not_lt_zero _))

/-- **The `n`-lower triangular sweep on a collapse.** If the direct coordinates of upper `r` factor
through the collapse `c` of `NonTop4`, `F` is independent of the slots of the lowers that are not
swept and vanishes at the profile of upper `r` wherever `Gopen` and the swept slopes are nonzero,
and the genericity polynomial is nonzero, then `F` vanishes on `c`. -/
theorem rename_eq_zero_of_sweepN_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) {n : ℕ}
    (k : Fin n → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (v : Fin n → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin n) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin n, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (Gopen : MvPolynomial (InitialVertex 4) K) (t₁ t₂ : Fin n → K)
    (hM : Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)) ≠ 0)
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot r m) c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    rename c F = 0 := by
  refine rename_eq_zero_of_sweepSpec_eq_zero φ r F c hc_fac hc_fix fun z ↦ ?_
  have hprod : (Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j))) * sweepSpec φ r z F = 0 := by
    refine MvPolynomial.funext fun a ↦ ?_
    rw [map_mul, map_zero]
    by_cases hMa : eval a (Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j))) = 0
    · rw [hMa, zero_mul]
    · rw [eval_sweepSpec, eval_sweepProf_eq_zero_of_sweepN hMA φ r k hk_inj hk_ne v hv_not_up
        hv_tri Gopen t₁ t₂ F hF_indep hvan a hMa z, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hM

/-! ## 2. The placement `φS0` -/

/-- Representatives of the coordinates of `Σ` at lower `0` of `φS0`. -/
def s0RepInit : Fin 3 ⊕ Fin 4 → InitialVertex 4 :=
  Sum.elim ![emptyInit, w1Init 4, w2Init 3 4 (by decide)] (fun m ↦ lowerInitSub 0 (w3Sub m))

theorem phiS0_lower0_rep : ∀ v : NonTop4,
    φS0 (lowerInitSub 0 v) = s0RepInit (collapseS0 v) := by decide

theorem phiS0_lower_s1 : ∀ m : Fin 5, m ≠ 0 → ∀ u u' : NonTop4,
    φS0 (lowerInitSub m u) = φS0 (lowerInitSub m u') → s1Collapse4 u = s1Collapse4 u' := by
  decide

theorem phiS0_upper_ne_privY0 : ∀ i : Fin 5, i ≠ 0 → ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
    φS0 ⟨Fin.insertNth i true u.1, hw⟩ ≠ privY0 i := by decide

theorem phiS0_upper0_ne_privY0 : ∀ i : Fin 5, i ≠ 0 → ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    φS0 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ privY0 i := by decide

theorem phiS0_lower_ne_privY0 : ∀ i : Fin 5, i ≠ 0 → ∀ j : Fin 5, j ≠ 0 → j ≠ i →
    ∀ u : NonTop4, φS0 (lowerInitSub j u) ≠ privY0 i := by decide

theorem phiS0_lower_privY0_iff : ∀ i : Fin 5, i ≠ 0 → ∀ u : NonTop4,
    φS0 (lowerInitSub i u) = privY0 i ↔ u = w3Sub 0 := by decide

/-- In Stratum 5c lower `0` is degenerate on `φS0`. -/
theorem eval_phiS0_lower0_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h5c : LevelInfStratum5c P) (a : InitialData 4 K) :
    eval (a ∘ φS0) (lowerA4 (polyFn P) 0) = 0 ∧ eval (a ∘ φS0) (lowerB4 (polyFn P) 0) = 0 := by
  obtain ⟨-, hA, hB⟩ := h5c
  have hfun : (a ∘ φS0) ∘ lowerInitSub 0 = fun v : NonTop4 ↦ (a ∘ s0RepInit) (collapseS0 v) := by
    funext v
    simp only [Function.comp_apply, phiS0_lower0_rep]
  constructor
  · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hfun]
    exact eval_topASub_collapseS0_eq_zero hA _
  · rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hfun]
    exact eval_topBSub_collapseS0_eq_zero hB _

/-- A polynomial that does not vanish on `S₁` does not vanish at a lower `m ≥ 1` of `φS0`. -/
theorem phiS0_lower_rename_ne_zero [Infinite K] {F : MvPolynomial NonTop4 K}
    (hF : rename s1Collapse4 F ≠ 0) (m : Fin 5) (hm : m ≠ 0) :
    rename (φS0 ∘ lowerInitSub m) F ≠ 0 := fun h0 ↦
  hF (rename_eq_zero_of_rename_eq_zero_of_fac (e := φS0 ∘ lowerInitSub m)
    (phiS0_lower_s1 m hm) h0)

theorem phiS0_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hAS : rename s1Collapse4 (topASub P) ≠ 0) (m : Fin 5) (hm : m ≠ 0) :
    rename φS0 (lowerA4 (polyFn P) m) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  exact phiS0_lower_rename_ne_zero hAS m hm

/-! ## 3. The uppers `i ≥ 1` of `φS0` are degenerate -/

set_option maxHeartbeats 800000 in
/-- **In Stratum 5c with `y₀` alive on `S₁`, every upper `i ≥ 1` of `φS0` is degenerate for every
value of the slot of `Z₀`.** -/
theorem phiS0_upper_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) (i : Fin 5) (hi : i ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      ∀ c₀ : K,
        eval (update (collapseUpperProf P φS0 a i) (upSlot i 0) c₀) (topASub P) = 0 ∧
        eval (update (collapseUpperProf P φS0 a i) (upSlot i 0) c₀) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hi0 : (0 : Fin 5) ≠ i := fun hEq ↦ hi hEq.symm
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  set σ : NonTop4 := upSlot 0 i with hσ
  set Y : InitialVertex 4 := privY0 i with hY
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hlowA (m : Fin 5) (hm : m ≠ 0) : rename φS0 (lowerA4 (polyFn P) m) ≠ 0 :=
    phiS0_lowerA_ne_zero hMA hAS m hm
  have hlowW (m : Fin 5) (hm : m ≠ 0) :
      rename (φS0 ∘ lowerInitSub m) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    phiS0_lower_rename_ne_zero hy0S m hm
  -- upper `0` is swept by the four vertices `privY0`
  have hGup : clearedUpperW P φS0 0 σ ≠ 0 := by
    refine clearedUpperW_ne_zero_of_slots h φS0 0 σ ![1, 2, 3, 4] (by decide) (by decide)
      (by decide) ![privY0 1, privY0 2, privY0 3, privY0 4] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (fun j ↦ ?_) (fun j ↦ ?_)
    · fin_cases j
      · exact hlowA 1 (by decide)
      · exact hlowA 2 (by decide)
      · exact hlowA 3 (by decide)
      · exact hlowA 4 (by decide)
    · fin_cases j
      · exact hlowW 1 (by decide)
      · exact hlowW 2 (by decide)
      · exact hlowW 3 (by decide)
      · exact hlowW 4 (by decide)
  let G : MvPolynomial (InitialVertex 4) K :=
    clearedUpperW P φS0 0 σ * (∏ m : Fin 4, rename φS0 (lowerA4 (polyFn P) m.succ)) *
      rename (φS0 ∘ lowerInitSub i) (wronskianSub P (w3Sub 0))
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGup (Finset.prod_ne_zero_iff.mpr fun m _ ↦
      hlowA _ (Fin.succ_ne_zero m))) (hlowW i hi)
  refine ⟨G, hG_ne, fun a ha c₀ ↦ ?_⟩
  dsimp only [G] at ha
  rw [map_mul, map_mul, map_prod] at ha
  have haW : eval a (clearedUpperW P φS0 0 σ) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
  have haLow (m : Fin 5) (hm : m ≠ 0) : eval (a ∘ φS0) (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) j
      (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have haWi : eval (a ∘ φS0 ∘ lowerInitSub i) (wronskianSub P (w3Sub 0)) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp ha).2
    rwa [eval_rename] at h1
  -- the slope of lower `i` along `Y`
  have hY_slot : ∀ u : NonTop4, φS0 (lowerInitSub i u) = Y ↔ u = w3Sub 0 :=
    phiS0_lower_privY0_iff i hi
  set α1 : K := eval (a ∘ φS0 ∘ lowerInitSub i) (pderiv (w3Sub 0) (topASub P)) with hα1
  set α0 : K := eval (update (a ∘ φS0 ∘ lowerInitSub i) (w3Sub 0) 0) (topASub P) with hα0
  have hA_lin (t : K) : eval (update a Y t ∘ φS0) (lowerA4 (polyFn P) i) = t * α1 + α0 := by
    have hcomp : (update a Y t ∘ φS0) ∘ lowerInitSub i =
        update (a ∘ φS0 ∘ lowerInitSub i) (w3Sub 0) t :=
      update_comp_of_iff (c := φS0 ∘ lowerInitSub i) hY_slot a t
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp,
      eval_update_of_degreeOf_le_one (hAdeg (w3Sub 0))]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({a Y, -α0 / α1} : Finset K)
  have htY : t ≠ a Y := fun hEq ↦ ht (by rw [hEq]; exact Finset.mem_insert_self _ _)
  have htr : t ≠ -α0 / α1 := fun hEq ↦ ht (by
    rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  set a' : InitialData 4 K := update a Y t with ha'
  have hAi' : eval (a' ∘ φS0) (lowerA4 (polyFn P) i) ≠ 0 := by
    rw [ha', hA_lin]
    have hAi := haLow i hi
    have h2 := hA_lin (a Y)
    rw [update_eq_self] at h2
    rw [h2] at hAi
    by_cases hα : α1 = 0
    · rw [hα, mul_zero, zero_add] at hAi ⊢; exact hAi
    · intro h0
      apply htr
      field_simp
      linear_combination h0
  have hlow_ne (m : Fin 5) (hm0 : m ≠ 0) (hmi : m ≠ i) :
      eval (a' ∘ φS0) (lowerA4 (polyFn P) m) = eval (a ∘ φS0) (lowerA4 (polyFn P) m) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
    refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun u ↦ ?_)
    exact update_of_ne (phiS0_lower_ne_privY0 i hi m hm0 hmi u) _ _
  have haLow' (m : Fin 5) (hm : m ≠ 0) : eval (a' ∘ φS0) (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hmi : m = i
    · subst hmi; exact hAi'
    · rw [hlow_ne m hm hmi]; exact haLow m hm
  obtain ⟨hA0, hB0⟩ := eval_phiS0_lower0_eq_zero hMA h5c a
  obtain ⟨hA0', hB0'⟩ := eval_phiS0_lower0_eq_zero hMA h5c a'
  -- the lower tops at `a'`
  have hZ_other (m : Fin 5) (hm0 : m ≠ 0) (hmi : m ≠ i) :
      lowerZ P φS0 a' m = lowerZ P φS0 a m :=
    lowerZ_update_of_not_mem hMA φS0 a m Y t (phiS0_lower_ne_privY0 i hi m hm0 hmi)
  have hZ0 : lowerZ P φS0 a' 0 = lowerZ P φS0 a 0 := by
    unfold lowerZ; rw [hA0, hB0, hA0', hB0']
  -- the profile of upper `i` does not move
  have hprof : collapseUpperProf P φS0 a' i = collapseUpperProf P φS0 a i := by
    have hZ : lowerZ P φS0 a' = update (lowerZ P φS0 a) i (lowerZ P φS0 a' i) := by
      funext m
      by_cases hm : m = i
      · subst hm; rw [update_self]
      · rw [update_of_ne hm]
        by_cases hm0 : m = 0
        · subst hm0; exact hZ0
        · exact hZ_other m hm0 hm
    rw [collapseUpperProf_eq_sweepProf, hZ, ha',
      sweepProf_update_data_of_not_up φS0 a i _ Y t (phiS0_upper_ne_privY0 i hi),
      sweepProf_update_self, collapseUpperProf_eq_sweepProf]
  -- the profile of upper `0` moves in the slot `σ` only
  set p : NonTop4 → K := collapseUpperProf P φS0 a 0 with hp
  set zi : K := lowerZ P φS0 a i with hzi
  set zi' : K := lowerZ P φS0 a' i with hzi'
  have hprof0 : collapseUpperProf P φS0 a' 0 = update p σ zi' := by
    have hZ : lowerZ P φS0 a' =
        update (update (lowerZ P φS0 a) 0 (lowerZ P φS0 a' 0)) i (lowerZ P φS0 a' i) := by
      funext m
      by_cases hm : m = i
      · subst hm; rw [update_self]
      · rw [update_of_ne hm]
        by_cases hm0 : m = 0
        · subst hm0; rw [update_self]
        · rw [update_of_ne hm0]; exact hZ_other m hm0 hm
    rw [collapseUpperProf_eq_sweepProf, hZ, ha',
      sweepProf_update_data_of_not_up φS0 a 0 _ Y t (phiS0_upper0_ne_privY0 i hi),
      sweepProf_update φS0 a 0 _ hi, sweepProf_update_self, hp, collapseUpperProf_eq_sweepProf]
  have hpσ : p σ = zi := by
    rw [hp, collapseUpperProf_eq_sweepProf, hσ]
    simp only [sweepProf, not_lt_upSlot hi, missCoord_upSlot hi, dite_false]
    exact hzi.symm
  -- `zi ≠ zi'`
  have hNC : eval (a' ∘ φS0) (lowerB4 (polyFn P) i) * eval (a ∘ φS0) (lowerA4 (polyFn P) i) ≠
      eval (a ∘ φS0) (lowerB4 (polyFn P) i) * eval (a' ∘ φS0) (lowerA4 (polyFn P) i) := by
    have h1 := eval_lowerNC P φS0 i Y t (a Y) a
    rw [lowerNC_eq hMA φS0 i Y (w3Sub 0) hY_slot t (a Y), map_mul, eval_C, eval_rename,
      update_eq_self] at h1
    intro hEq
    have h2 : (a Y - t) * eval (a ∘ φS0 ∘ lowerInitSub i) (wronskianSub P (w3Sub 0)) = 0 := by
      rw [h1]; exact sub_eq_zero.mpr hEq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact htY (sub_eq_zero.mp h3).symm
    · exact haWi h3
  have hzne : zi ≠ zi' := by
    intro hEq
    apply hNC
    have hAi := haLow i hi
    rw [hzi, hzi'] at hEq
    unfold lowerZ at hEq
    rw [div_eq_div_iff hAi hAi'] at hEq
    linear_combination hEq
  -- evaluate the cleared pair of upper `0` at `a` and `a'`
  have hprodne : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
      eval (a ∘ φS0) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ haLow m (Finset.mem_erase.mp hm).1
  have hprodne' : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
      eval (a' ∘ φS0) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ haLow' m (Finset.mem_erase.mp hm).1
  have hAev : eval (a ∘ φS0) (upperA4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ φS0) (lowerA4 (polyFn P) m)) *
        eval p (topASub P) := eval_upperA4_of_lowerA4_ne_zero hMA (a ∘ φS0) 0 haLow
  have hBev : eval (a ∘ φS0) (upperB4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ φS0) (lowerA4 (polyFn P) m)) *
        eval p (topBSub P) := eval_upperB4_of_lowerA4_ne_zero hMA (a ∘ φS0) 0 haLow
  have hAev' : eval (a' ∘ φS0) (upperA4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ φS0) (lowerA4 (polyFn P) m)) *
        eval (update p σ zi') (topASub P) := by
    rw [← hprof0]; exact eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ φS0) 0 haLow'
  have hBev' : eval (a' ∘ φS0) (upperB4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ φS0) (lowerA4 (polyFn P) m)) *
        eval (update p σ zi') (topBSub P) := by
    rw [← hprof0]; exact eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ φS0) 0 haLow'
  have hWp : eval p (wronskianSub P σ) ≠ 0 := by
    have h1 := eval_clearedUpperW hMA φS0 0 σ a haLow
    rw [h1] at haW
    exact (mul_ne_zero_iff.mp haW).2
  have eA' := eval_update_of_degreeOf_le_one (hAdeg σ) p zi'
  have eB' := eval_update_of_degreeOf_le_one (hBdeg σ) p zi'
  have eA := eval_update_of_degreeOf_le_one (hAdeg σ) p (p σ)
  have eB := eval_update_of_degreeOf_le_one (hBdeg σ) p (p σ)
  rw [update_eq_self, hpσ] at eA eB
  have hWexp : eval p (wronskianSub P σ) =
      eval p (pderiv σ (topASub P)) * eval (update p σ 0) (topBSub P) -
        eval (update p σ 0) (topASub P) * eval p (pderiv σ (topBSub P)) := by
    rw [wronskianSub, map_sub, map_mul, map_mul, eA, eB]; ring
  have hdet : eval (a ∘ φS0) (upperA4 (polyFn P) 0) * eval (a' ∘ φS0) (upperB4 (polyFn P) 0) -
      eval (a' ∘ φS0) (upperA4 (polyFn P) 0) * eval (a ∘ φS0) (upperB4 (polyFn P) 0) ≠ 0 := by
    have hfac : eval (a ∘ φS0) (upperA4 (polyFn P) 0) * eval (a' ∘ φS0) (upperB4 (polyFn P) 0) -
        eval (a' ∘ φS0) (upperA4 (polyFn P) 0) * eval (a ∘ φS0) (upperB4 (polyFn P) 0) =
        (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ φS0) (lowerA4 (polyFn P) m)) *
        (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ φS0) (lowerA4 (polyFn P) m)) *
        ((zi - zi') * eval p (wronskianSub P σ)) := by
      rw [hAev, hBev, hAev', hBev', eA', eB', eA, eB, hWexp]; ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hprodne hprodne')
      (mul_ne_zero (sub_ne_zero.mpr hzne) hWp)
  exact topAB_eq_zero_of_c0_two_point h φS0 hi0 a a' hA0 hB0 hA0' hB0'
    (fun j hj0 _ ↦ haLow j hj0) (fun j hj0 _ ↦ haLow' j hj0) hprof hdet c₀

/-! ## 4. `y₃` alive on `D` -/

theorem diagCollapse_rev_comp : (diagCollapse ∘ revNonTop4) ∘ diagCollapse =
    diagCollapse ∘ revNonTop4 := by
  funext v; revert v; decide

theorem revNonTop4_w3Sub0 : revNonTop4 (w3Sub 0) = w3Sub 3 := by decide

/-- **`y₃` is alive on `D`** for every `AllDegCandidate` (`diagAlive_y0` for `revDirPoly P`). -/
theorem diagAlive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename diagCollapse (wronskianSub P (w3Sub 3)) ≠ 0 := by
  intro h0
  have hQ := diagAlive_y0 (GlobalO1Branch2.allDegCandidate_revDirPoly h)
  rw [wronskianSub_revDirPoly, rename_rename, revNonTop4_w3Sub0] at hQ
  exact hQ (rename_eq_zero_of_comp_eq diagCollapse_rev_comp h0)

theorem diagCollapse_tripleCollapse : diagCollapse ∘ tripleCollapse = diagCollapse := by
  funext v; revert v; decide

/-! ## 5. The `y₃`-trick -/

theorem phiS0_upper_tripleCollapse_fac : ∀ i : Fin 5, i ≠ 0 → ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth i true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth i true u'.1) < 4),
    φS0 ⟨Fin.insertNth i true u.1, hw⟩ = φS0 ⟨Fin.insertNth i true u'.1, hw'⟩ →
      tripleCollapse u = tripleCollapse u' := by decide

theorem tripleCollapse_fix_of_not_lt : ∀ i : Fin 5, i ≠ 0 → ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth i true u.1) < 4 → tripleCollapse u = u := by decide

theorem upSlot_four_eq : ∀ i : Fin 5, i ≠ 4 → upSlot i 4 = w3Sub 3 := by decide

theorem upSlot_zero_ne_four : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 → upSlot i 0 ≠ upSlot i 4 := by decide

set_option maxHeartbeats 800000 in
/-- **The `y₃`-trick.** Let `P` be an `AllDegCandidate` in Stratum 5c with `y₀` alive on `S₁`, and
let `i ∈ {1, 2, 3}`. Upper `i` of `φS0` is degenerate for every value of the slot of `Z₀`, and its
slot `y₃` carries `Z₄`. If the two other lowers `k 0, k 1` of upper `i` are swept triangularly by
vertices `v 0, v 1`, hidden from upper `i`, at one slot `s` that is alive on `S₁`, then `y₃` is
dead on `T₀`, against `diagAlive_y3`. -/
theorem false_of_stratum5c_y3_trick [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (i : Fin 5) (hi : i ≠ 0) (hi4 : i ≠ 4)
    (k : Fin 2 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ i) (hk0 : ∀ j, k j ≠ 0)
    (hcov : ∀ m : Fin 5, m ≠ i → (∀ j, k j ≠ m) → m = 0 ∨ m = 4)
    (v : Fin 2 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      φS0 ⟨Fin.insertNth i true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ j j' : Fin 2, j < j' → ∀ u : NonTop4, φS0 (lowerInitSub (k j) u) ≠ v j')
    (s : NonTop4)
    (hv_slot : ∀ (j : Fin 2) (u : NonTop4), φS0 (lowerInitSub (k j) u) = v j ↔ u = s)
    (hsS : rename s1Collapse4 (wronskianSub P s) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨G, hG_ne, hdeg⟩ := phiS0_upper_degenerate h h5c hy0S i hi
  set σ0 : NonTop4 := upSlot i 0 with hσ0
  set σ4 : NonTop4 := upSlot i 4 with hσ4
  have hσ04 : σ0 ≠ σ4 := upSlot_zero_ne_four i hi hi4
  have hσ4eq : σ4 = w3Sub 3 := upSlot_four_eq i hi4
  -- `W_{y₃}(P)` with the slot of `Z₀` fixed at `c`
  let Fc (c : K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦ if u = σ0 then (C c : MvPolynomial NonTop4 K) else X u)
      (wronskianSub P σ4)
  have hFc_ev (c : K) (g : NonTop4 → K) :
      eval g (Fc c) = eval (update g σ0 c) (wronskianSub P σ4) := by
    dsimp only [Fc]; rw [eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f (wronskianSub P σ4)) (funext fun u ↦ ?_)
    by_cases hu : u = σ0
    · subst hu; simp
    · simp [hu]
  have hzeroT (c : K) : rename tripleCollapse (Fc c) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA φS0 i k hk_inj hk_ne v hv_not_up hv_tri
      tripleCollapse (phiS0_upper_tripleCollapse_fac i hi) (tripleCollapse_fix_of_not_lt i hi)
      G (fun _ ↦ 0) (fun _ ↦ 1) ?_ (Fc c) ?_ ?_
    · -- genericity polynomial
      have hNC (j : Fin 2) : lowerNC P φS0 (k j) (v j) 0 1 =
          rename (φS0 ∘ lowerInitSub (k j)) (wronskianSub P s) := by
        rw [lowerNC_eq hMA φS0 _ _ s (hv_slot j) 0 1, sub_zero, map_one, one_mul]
      refine mul_ne_zero (mul_ne_zero hG_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      · exact phiS0_lowerA_ne_zero hMA hAS _ (hk0 j)
      · rw [hNC j]
        exact phiS0_lower_rename_ne_zero hsS _ (hk0 j)
    · -- independence of the slots of lowers `0` and `4`
      intro m hmi hmk g c'
      rw [hFc_ev, hFc_ev]
      rcases hcov m hmi hmk with rfl | rfl
      · change eval (update (update g σ0 c') σ0 c) (wronskianSub P σ4) = _
        rw [update_idem]
      · change eval (update (update g σ4 c') σ0 c) (wronskianSub P σ4) = _
        rw [update_comm hσ04.symm, eval_update_wronskianSub_self hMA σ4]
    · -- vanishing at the profile
      intro a haG _
      obtain ⟨hA, hB⟩ := hdeg a haG c
      rw [hFc_ev, wronskianSub, map_sub, map_mul, map_mul, hA, hB, mul_zero, zero_mul, sub_zero]
  have hW3T : rename tripleCollapse (wronskianSub P σ4) = 0 := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_rename, map_zero]
    have h1 := congrArg (MvPolynomial.eval g) (hzeroT ((g ∘ tripleCollapse) σ0))
    rw [eval_rename, hFc_ev, update_eq_self, map_zero] at h1
    exact h1
  rw [hσ4eq] at hW3T
  exact diagAlive_y3 h (rename_eq_zero_of_comp_eq diagCollapse_tripleCollapse hW3T)

/-! ## 6. Dead slots on `S₁` in Stratum 5c -/

/-- **Stratum 5c: `y₀` alive on `S₁` makes `y₂` dead on `S₁`.** Upper `3`; lowers `1, 2` are swept
by `{0,2,4}`, `{0,1,4}`, their slots `y₂`. -/
theorem stratum5c_y2_dead_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename s1Collapse4 (wronskianSub P (w3Sub 2)) = 0 := by
  by_contra hs
  exact false_of_stratum5c_y3_trick h h5c hy0S 3 (by decide) (by decide) ![1, 2] (by decide)
    (by decide) (by decide) (by decide) ![edgeY5 1 3 (by decide), edgeY5 2 3 (by decide)]
    (by decide) (by decide) (w3Sub 2) (by decide) hs

/-- **Stratum 5c: `y₀` alive on `S₁` makes `w₀₁` dead on `S₁`.** Upper `3`; lowers `1, 2` are swept
by `{0,2}`, `{0,1}`, their slots `w₀₁`. -/
theorem stratum5c_w01_dead_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 1 (by decide))) = 0 := by
  by_contra hs
  exact false_of_stratum5c_y3_trick h h5c hy0S 3 (by decide) (by decide) ![1, 2] (by decide)
    (by decide) (by decide) (by decide) ![w2Init 0 2 (by decide), w2Init 0 1 (by decide)]
    (by decide) (by decide) (w2Sub 0 1 (by decide)) (by decide) hs

/-- **Stratum 5c: `y₀` alive on `S₁` makes `w₀₂` dead on `S₁`.** Upper `1`; lowers `2, 3` are swept
by `{0,3}`, `{0,2}`, their slots `w₀₂`. -/
theorem stratum5c_w02_dead_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename s1Collapse4 (wronskianSub P (w2Sub 0 2 (by decide))) = 0 := by
  by_contra hs
  exact false_of_stratum5c_y3_trick h h5c hy0S 1 (by decide) (by decide) ![2, 3] (by decide)
    (by decide) (by decide) (by decide) ![w2Init 0 3 (by decide), w2Init 0 2 (by decide)]
    (by decide) (by decide) (w2Sub 0 2 (by decide)) (by decide) hs

end LeafBetaY2

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
