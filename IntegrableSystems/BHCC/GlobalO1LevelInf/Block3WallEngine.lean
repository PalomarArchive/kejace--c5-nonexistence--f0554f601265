module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallTransport

/-!
# The lower-placement dichotomy on `Q₅` (`Block3WallEngine`)

Lemma 2 of draft 0 of round `o1-pair-index-slot-nv-20261128`, kernel-checked.

Place the pair `{x_{p q₁} = x_{p q₂}}` on `Q₅` (collapse `φ = pairCollapse5 e₁ e₂`). Lowers `r₁` and `r₂`
lie on the pair, lowers `p, q₁, q₂` are unconstrained. Assume that

* in lower `r₁`, `W` at the slot `edgeY5 r₁ q₁` (local `lagW3 (dIdx r₁ q₁)`) vanishes on the pair, and
* in lower `r₂`, the complementary slot `edgeY5 r₂ r₁` does not vanish on the pair.

`wronskianZeroOnPair_of_lower_placement` then gives: in lower `r₂`, `W_w` vanishes on the pair for every
local vertex `w` whose `Q₅` vertex does not contain `q₁` (and `w` not the pair vertex `e₂`). That is,
`Z` on the pair of lower `r₂` depends only on the vertices containing `q₁` ("DepOnly").

Proof. *Step 1:* upper `q₁` is degenerate (`clearedCollapseUpper` of `A` and `B` both zero). Otherwise
`wronskian_zero_at_collapseUpper_of_edgeY5` with `(r₁, q₁)` and the diagonal sweep of upper `r₁`
(`eval_zero_of_triangular_sweep`) give `W ≡ 0`. *Step 2:* if `W_w ≢ 0` on the pair of lower `r₂`, the
sweep of upper `q₁` along `w` (moves `Z_{r₂}`), `edgeY5 q₁ p` and `edgeY5 q₁ q₂`, skipping `Z_{r₁}`
(`exists_upper_AB_ne_zero_of_sweep3`), shows upper `q₁` is nondegenerate, a contradiction.

The six instances used by `Block3WallTransport` (rows `D3, D1, D0, E3, E2, E0` of the draft's table):

* from `W_{023} ≡ 0` on `N₃` (`H_S`): `depOnly_D3_w03`, `depOnly_D1_w01`, `depOnly_D0_w013`;
* from `W_{013} ≡ 0` on `N₃` (`H_L`): `depOnly_E3_w03`, `depOnly_E3_w13`, `depOnly_E2_w012`,
  `depOnly_E2_w12`, `depOnly_E0_w012`.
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

section Block3WallEngine

variable {K : Type*} [Field K]

private theorem vec3_inj_l8p {α : Type*} {a b c : α} (h01 : a ≠ b) (h02 : a ≠ c) (h12 : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private theorem lowerInitSub_self_bit (j : Fin 5) (u : NonTop4) : (lowerInitSub j u).1 j = false := by
  simp [lowerInitSub, lowerInit]

private theorem pairCollapse5_bit_true {e₁ e₂ x : InitialVertex 4} {q : Fin 5}
    (h1 : e₁.1 q = true) (hx : x.1 q = true) : (pairCollapse5 e₁ e₂ x).1 q = true := by
  unfold pairCollapse5; split_ifs <;> assumption

private theorem w2Init_bit_left (p q : Fin 5) (hpq : p ≠ q) : (w2Init p q hpq).1 q = true := by
  simp [w2Init]

private theorem slot_ne_of_w2 {r : Fin 5} {u : NonTop4} {p q : Fin 5} {hpq : p ≠ q} (s : Fin 4)
    (hu : lowerInitSub r u = w2Init p q hpq) :
    (⟨lagW3 s, lagW3_ne_top4V s⟩ : NonTop4) ≠ u := by
  intro heq
  have h1 : Cube.weight (lowerInitSub r ⟨lagW3 s, lagW3_ne_top4V s⟩).1 = 3 := by
    rw [lowerInitSub_weight]; exact weight_lagW3 _
  rw [heq, hu, w2Init_weight_eq] at h1
  omega

/-- **Lower-placement dichotomy (draft 0, Lemma 2).** See the module docstring. -/
theorem wronskianZeroOnPair_of_lower_placement [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {p q₁ q₂ r₁ r₂ : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hq : q₁ ≠ q₂) (hr : r₁ ≠ r₂)
    (hdisj : ({p, q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
    {u₁ u₂ v₁ v₂ : NonTop4}
    (hu1 : lowerInitSub r₁ u₁ = w2Init p q₁ hpq1) (hu2 : lowerInitSub r₁ u₂ = w2Init p q₂ hpq2)
    (hv1 : lowerInitSub r₂ v₁ = w2Init p q₁ hpq1) (hv2 : lowerInitSub r₂ v₂ = w2Init p q₂ hpq2)
    (hA_u : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0)
    (hNV : ¬ WronskianZeroOnPair P v₁ v₂ ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩)
    (hW_u : WronskianZeroOnPair P u₁ u₂ ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩)
    (w : NonTop4) (hwq : (lowerInitSub r₂ w).1 q₁ = false) (hw2 : w ≠ v₂) :
    WronskianZeroOnPair P v₁ v₂ w := by
  classical
  letI := Classical.decEq (MvPolynomial (InitialVertex 4) K)
  have ⟨_, _, hpr1, hpr2, _, hq1r1, hq1r2, hq2r1, hq2r2, _⟩ := fin5_card5_pairs hdisj
  have hw1 : w ≠ v₁ := by
    intro heq; rw [heq, hv1, w2Init_bit_left] at hwq; exact absurd hwq (by decide)
  have hA_v : rename (pairCollapse4 v₁ v₂) (topASub P) ≠ 0 :=
    rename_topASub_ne_of_not_wronskianZeroOnPair h.multiAffine (slot_ne_of_w2 _ hv1)
      (slot_ne_of_w2 _ hv2) hNV
  set e₁ := w2Init p q₁ hpq1
  set e₂ := w2Init p q₂ hpq2
  set φ : InitialVertex 4 → InitialVertex 4 := pairCollapse5 e₁ e₂
  have hφ_low_r1 (u : NonTop4) : φ (lowerInitSub r₁ u) = lowerInitSub r₁ (pairCollapse4 u₁ u₂ u) := by
    dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : u = u₂
    · subst h2; rw [hu2, ite_eq_left rfl, ite_eq_left rfl, hu1]
    · have hne : lowerInitSub r₁ u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₁ (heq.trans hu2.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hφ_low_r2 (v : NonTop4) : φ (lowerInitSub r₂ v) = lowerInitSub r₂ (pairCollapse4 v₁ v₂ v) := by
    dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : v = v₂
    · subst h2; rw [hv2, ite_eq_left rfl, ite_eq_left rfl, hv1]
    · have hne : lowerInitSub r₂ v ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₂ (heq.trans hv2.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hcomp_r2 : (φ ∘ lowerInitSub r₂) = (lowerInitSub r₂ ∘ pairCollapse4 v₁ v₂) := funext hφ_low_r2
  have hlow_A_ne (m : Fin 5) : rename φ (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
    by_cases hm1 : m = r₁
    · rcases hm1.symm with rfl; intro h0
      rw [show (φ ∘ lowerInitSub r₁) = (lowerInitSub r₁ ∘ pairCollapse4 u₁ u₂) from funext hφ_low_r1,
        ← rename_rename] at h0
      exact hA_u (rename_injective _ (lowerInitSub_injective r₁) (by rw [h0, map_zero]))
    · by_cases hm2 : m = r₂
      · rcases hm2.symm with rfl; intro h0
        rw [hcomp_r2, ← rename_rename] at h0
        exact hA_v (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
      · have hmem : m = p ∨ m = q₁ ∨ m = q₂ := fin5_mem_of_card5_ne2 hdisj hm1 hm2
        intro h0
        exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
  have hW_inj (m : Fin 5) (hm : m = p ∨ m = q₁ ∨ m = q₂) (s : NonTop4) :
      rename (φ ∘ lowerInitSub m) (wronskianSub P s) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
      (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hm) (by rw [h0, map_zero]))
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hr1q1 : r₁ ≠ q₁ := hq1r1.symm
  -- Step 1: upper `q₁` is degenerate.
  have hdeg : clearedCollapseUpper P φ q₁ (topASub P) = 0 ∧
      clearedCollapseUpper P φ q₁ (topBSub P) = 0 := by
    by_contra hnot
    have hAB_ne : clearedCollapseUpper P φ q₁ (topASub P) ≠ 0 ∨
        clearedCollapseUpper P φ q₁ (topBSub P) ≠ 0 := by
      by_cases h1 : clearedCollapseUpper P φ q₁ (topASub P) = 0
      · exact Or.inr fun h2 ↦ hnot ⟨h1, h2⟩
      · exact Or.inl h1
    let G1 : MvPolynomial (InitialVertex 4) K :=
      if clearedCollapseUpper P φ q₁ (topASub P) ≠ 0 then clearedCollapseUpper P φ q₁ (topASub P)
      else clearedCollapseUpper P φ q₁ (topBSub P)
    have hG1_ne : G1 ≠ 0 := by
      dsimp only [G1]; split_ifs with h1
      · exact h1
      · exact hAB_ne.resolve_left h1
    let Gopen : MvPolynomial (InitialVertex 4) K :=
      G1 * rename (φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩)
    have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hG1_ne (hW_inj q₁ (Or.inr (Or.inl rfl)) _)
    let v4 : Fin 4 → InitialVertex 4 := fun i ↦ edgeY5 r₁ (r₁.succAbove i) (Fin.succAbove_ne r₁ i).symm
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      (∏ i : Fin 4, rename (φ ∘ lowerInitSub (r₁.succAbove i))
        (wronskianSub P ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩))
    have hProdW_ne : ProdW ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      set m := r₁.succAbove i
      have hm1 : m ≠ r₁ := Fin.succAbove_ne r₁ i
      by_cases hm2 : m = r₂
      · intro h0; rw [hm2, hcomp_r2, ← rename_rename] at h0
        exact hNV (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
      · exact hW_inj m (fin5_mem_of_card5_ne2 hdisj hm1 hm2) _
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_prod, map_prod] at ha₀
    have ha₀_G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2) m
        (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_W (i : Fin 4) : eval (a₀ ∘ φ ∘ lowerInitSub (r₁.succAbove i))
        (wronskianSub P ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
      have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rwa [eval_rename] at hi
    have hZ1_indep (a0 : InitialData 4 K) (val : K) :
        eval (update a0 (edgeY5 r₁ q₁ hr1q1) val ∘ φ) (lowerB4 (polyFn P) r₁) *
          eval (a0 ∘ φ) (lowerA4 (polyFn P) r₁) =
        eval (a0 ∘ φ) (lowerB4 (polyFn P) r₁) *
          eval (update a0 (edgeY5 r₁ q₁ hr1q1) val ∘ φ) (lowerA4 (polyFn P) r₁) := by
      have hslot : lowerInitSub r₁ ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩ = edgeY5 r₁ q₁ hr1q1 :=
        lowerInitSub_lagW3_dIdx r₁ q₁ hr1q1
      have hupd : ((update a0 (edgeY5 r₁ q₁ hr1q1) val ∘ φ) ∘ lowerInitSub r₁) =
          update (a0 ∘ lowerInitSub r₁) ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩ val ∘
            pairCollapse4 u₁ u₂ := by
        funext u; dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
        by_cases hu : pairCollapse4 u₁ u₂ u = ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩
        · rw [hu, hslot, update_self, update_self]
        · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective r₁
            (heq.trans hslot.symm)))]; rfl
      have hbase : ((a0 ∘ φ) ∘ lowerInitSub r₁) = (a0 ∘ lowerInitSub r₁) ∘ pairCollapse4 u₁ u₂ :=
        funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
      rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
        eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
      exact pair_indep_of_wronskianZeroOnPair h.multiAffine (slot_ne_of_w2 _ hu1) (slot_ne_of_w2 _ hu2)
        hW_u (a0 ∘ lowerInitSub r₁) val
    have hW_r10 : wronskianSub P ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩ = 0 := by
      refine eval_zero_of_triangular_sweep h.multiAffine φ r₁ (Equiv.refl (Fin 4)) v4
        (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hpr1.symm)
        (by intro i j heq
            dsimp only [v4] at heq
            have hbit : (edgeY5 r₁ (r₁.succAbove i) (Fin.succAbove_ne r₁ i).symm).1
                (r₁.succAbove j) = false := by
              rw [heq]; simp [edgeY5_val]
            simp [edgeY5_val] at hbit; exact hbit.symm)
        (by intro i u hw; exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 _ u hw)
        (by intro i j hij u
            exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (Fin.succAbove_ne r₁ i)
              (fun h ↦ (ne_of_lt hij) (Fin.succAbove_right_injective h)) u)
        Gopen a₀ ha₀_G ha₀_low (fun i ↦ ?_) (wronskianSub P ⟨lagW3 (dIdx r₁ q₁), lagW3_ne_top4V _⟩) ?_
      · refine exists_nc_of_wronskian_at_slot h.multiAffine φ (r₁.succAbove i) (v4 i)
          ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩ ?_ a₀ (ha₀_W i)
        intro u; exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 _ u
      · intro a0 ha0_G ha0_low
        dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
        have hG1_a : eval a0 G1 ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
        have hWq1_a : eval (a0 ∘ φ ∘ lowerInitSub q₁)
            (wronskianSub P ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩) ≠ 0 :=
          (mul_ne_zero_iff.mp ha0_G).2
        have hABq1_a : eval (collapseUpperProf P φ a0 q₁) (topASub P) ≠ 0 ∨
            eval (collapseUpperProf P φ a0 q₁) (topBSub P) ≠ 0 := by
          dsimp only [G1] at hG1_a; split_ifs at hG1_a with h1
          · rw [eval_clearedCollapseUpper φ q₁ _ hAdeg a0 ha0_low] at hG1_a
            exact Or.inl (right_ne_zero_of_mul hG1_a)
          · rw [eval_clearedCollapseUpper φ q₁ _ hBdeg a0 ha0_low] at hG1_a
            exact Or.inr (right_ne_zero_of_mul hG1_a)
        exact wronskian_zero_at_collapseUpper_of_edgeY5 h φ hr1q1
          (pairCollapse5_w2_eq_edgeY5_iff hpq1 hpq2 hr1q1) hZ1_indep a0 ha0_low hWq1_a hABq1_a
    exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_r10
  -- Step 2: a nonzero `W_w` in lower `r₂` makes upper `q₁` nondegenerate.
  by_contra hWw
  have hq1p : q₁ ≠ p := hpq1.symm
  have hq1q2 : q₁ ≠ q₂ := hq
  set e₀ := lowerInitSub r₂ w
  have hWw_ne : rename (φ ∘ lowerInitSub r₂) (wronskianSub P w) ≠ 0 := by
    intro h0; rw [hcomp_r2, ← rename_rename] at h0
    exact hWw (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
  let ProdW : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub r₂) (wronskianSub P w) *
      rename (φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p q₁), lagW3_ne_top4V _⟩) *
      rename (φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ q₁), lagW3_ne_top4V _⟩)
  have hProdW_ne : ProdW ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m) hWw_ne)
      (hW_inj p (Or.inl rfl) _)) (hW_inj q₂ (Or.inr (Or.inr rfl)) _)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
  dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_mul, map_prod] at ha₀
  have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp ha₀).1).1).1) m (Finset.mem_univ m)
    rwa [eval_rename] at hm
  have ha₀_Ww : eval (a₀ ∘ φ ∘ lowerInitSub r₂) (wronskianSub P w) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).2
    rwa [eval_rename] at h1
  have ha₀_Wp : eval (a₀ ∘ φ ∘ lowerInitSub p)
      (wronskianSub P ⟨lagW3 (dIdx p q₁), lagW3_ne_top4V _⟩) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2
    rwa [eval_rename] at h1
  have ha₀_Wq2 : eval (a₀ ∘ φ ∘ lowerInitSub q₂)
      (wronskianSub P ⟨lagW3 (dIdx q₂ q₁), lagW3_ne_top4V _⟩) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp ha₀).2
    rwa [eval_rename] at h1
  have he₀_r2 : e₀.1 r₂ = false := lowerInitSub_self_bit r₂ w
  have hp_ne_e0 : edgeY5 q₁ p hq1p ≠ e₀ := by
    intro heq; have := congrArg (fun x : InitialVertex 4 ↦ x.1 r₂) heq
    simp only [he₀_r2, edgeY5_val] at this; simp [hq1r2.symm, hpr2.symm] at this
  have hq2_ne_e0 : edgeY5 q₁ q₂ hq1q2 ≠ e₀ := by
    intro heq; have := congrArg (fun x : InitialVertex 4 ↦ x.1 r₂) heq
    simp only [he₀_r2, edgeY5_val] at this; simp [hq1r2.symm, hq2r2.symm] at this
  have hp_ne_q2 : edgeY5 q₁ p hq1p ≠ edgeY5 q₁ q₂ hq1q2 := by
    intro heq; have := congrArg (fun x : InitialVertex 4 ↦ x.1 p) heq
    simp only [edgeY5_val] at this; simp [hpq1, hpq2] at this
  have hsweep := exists_upper_AB_ne_zero_of_sweep3 h φ q₁ r₁ hr1q1 ![r₂, p, q₂]
    (vec3_inj_l8p hpr2.symm hq2r2.symm hpq2)
    (fun i ↦ by fin_cases i <;> simp [hq1r2.symm, hpq1, hq.symm])
    (fun i ↦ by fin_cases i <;> simp [hr.symm, hpr1, hq2r1])
    ![e₀, edgeY5 q₁ p hq1p, edgeY5 q₁ q₂ hq1q2]
    (vec3_inj_l8p hp_ne_e0.symm hq2_ne_e0.symm hp_ne_q2)
    (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hpq1.symm)
    (fun i u hw ↦ by
      fin_cases i
      · intro heq
        change φ ⟨Fin.insertNth q₁ true u.1, hw⟩ = e₀ at heq
        have hb := pairCollapse5_bit_true (e₂ := e₂) (x := ⟨Fin.insertNth q₁ true u.1, hw⟩)
          (w2Init_bit_left p q₁ hpq1) (by simp)
        have hbit : (φ ⟨Fin.insertNth q₁ true u.1, hw⟩).1 q₁ = e₀.1 q₁ := by rw [heq]
        rw [hb, hwq] at hbit; exact absurd hbit (by decide)
      · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq1p u hw
      · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq1q2 u hw)
    (fun i j hij u ↦ by
      refine fin3_lt_cases (P := fun a b ↦ φ (lowerInitSub (![r₂, p, q₂] a) u) ≠
        ![e₀, edgeY5 q₁ p hq1p, edgeY5 q₁ q₂ hq1q2] b) ?_ ?_ ?_ i j hij
      · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq1p) hq1r2.symm hpr2.symm u
      · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq1q2) hq1r2.symm hq2r2.symm u
      · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq1q2) hpq1 hpq2 u)
    a₀ ha₀_low (fun i ↦ by
      fin_cases i
      · refine exists_nc_of_wronskian_at_slot h.multiAffine φ r₂ e₀ w (fun u ↦ ?_) a₀ ha₀_Ww
        rw [hφ_low_r2]
        constructor
        · intro heq
          have hpc := lowerInitSub_injective r₂ heq
          unfold pairCollapse4 at hpc
          split_ifs at hpc with hu
          · exact absurd hpc.symm hw1
          · exact hpc
        · intro heq; subst heq; unfold pairCollapse4; rw [if_neg hw2]
      · exact exists_nc_of_wronskian_at_slot h.multiAffine φ p (edgeY5 q₁ p hq1p)
          ⟨lagW3 (dIdx p q₁), lagW3_ne_top4V _⟩
          (fun u ↦ pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq1p u) a₀ ha₀_Wp
      · exact exists_nc_of_wronskian_at_slot h.multiAffine φ q₂ (edgeY5 q₁ q₂ hq1q2)
          ⟨lagW3 (dIdx q₂ q₁), lagW3_ne_top4V _⟩
          (fun u ↦ pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq1q2 u) a₀ ha₀_Wq2)
  rcases hsweep with h1 | h1
  · exact h1 hdeg.1
  · exact h1 hdeg.2

/-! ## The six placements used on `Block3(0)` -/

local notation "w01" => w2Sub 0 1 (by decide)
local notation "w02" => w2Sub 0 2 (by decide)
local notation "w03" => w2Sub 0 3 (by decide)
local notation "w12" => w2Sub 1 2 (by decide)
local notation "w13" => w2Sub 1 3 (by decide)

private theorem slot_eq (a b : Fin 5) (s : Fin 4) (hs : dIdx a b = s) :
    (⟨lagW3 (dIdx a b), lagW3_ne_top4V _⟩ : NonTop4) = lag3 s := Subtype.ext (by rw [hs])

private theorem nv_N3_rev [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P w02 w01 (lag3 3) := fun h0 ↦
  not_wronskianZeroOnPair_N3 h ((wronskianZeroOnPair_comm P (by decide) _).mp h0)

/-- Row `D3`: `H_S` gives `W_{03} ≡ 0` on `N₃`. -/
theorem depOnly_D3_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hS : WronskianZeroOnPair P w01 w02 (lag3 1)) : WronskianZeroOnPair P w01 w02 w03 :=
  wronskianZeroOnPair_of_lower_placement (p := 0) (q₁ := 1) (q₂ := 2) (r₁ := 4) (r₂ := 3) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w01) (u₂ := w02)
    (by decide) (by decide) (v₁ := w01) (v₂ := w02) (by decide) (by decide)
    (rename_topASub_N3_ne h)
    (by rw [slot_eq 3 4 3 (by decide)]; exact not_wronskianZeroOnPair_N3 h)
    (by rw [slot_eq 4 1 1 (by decide)]; exact hS) _ (by decide) (by decide)

/-- Row `D1`: `H_S` gives `W_{01} ≡ 0` on `N₁ = {x₀₂ = x₀₃}`. -/
theorem depOnly_D1_w01 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hS : WronskianZeroOnPair P w01 w02 (lag3 1)) : WronskianZeroOnPair P w02 w03 w01 :=
  wronskianZeroOnPair_of_lower_placement (p := 0) (q₁ := 2) (q₂ := 3) (r₁ := 1) (r₂ := 4) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w01) (u₂ := w02)
    (by decide) (by decide) (v₁ := w02) (v₂ := w03) (by decide) (by decide)
    (rename_topASub_N3_ne h)
    (by rw [slot_eq 4 1 1 (by decide)]; exact not_wronskianZeroOnPair_w02_w03 h)
    (by rw [slot_eq 1 2 1 (by decide)]; exact hS) _ (by decide) (by decide)

/-- Row `D0`: `H_S` gives `W_{013} ≡ 0` on `N₀ = {x₁₂ = x₁₃}`. -/
theorem depOnly_D0_w013 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hS : WronskianZeroOnPair P w01 w02 (lag3 1)) : WronskianZeroOnPair P w12 w13 (lag3 2) :=
  wronskianZeroOnPair_of_lower_placement (p := 1) (q₁ := 2) (q₂ := 3) (r₁ := 0) (r₂ := 4) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w01) (u₂ := w02)
    (by decide) (by decide) (v₁ := w12) (v₂ := w13) (by decide) (by decide)
    (rename_topASub_N3_ne h)
    (by rw [slot_eq 4 0 0 (by decide)]; exact not_wronskianZeroOnPair_w12_w13 h)
    (by rw [slot_eq 0 2 1 (by decide)]; exact hS) _ (by decide) (by decide)

private theorem rename_topASub_N3_rev_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename (pairCollapse4 w02 w01) (topASub P) ≠ 0 :=
  rename_topASub_ne_of_not_wronskianZeroOnPair h.multiAffine (by decide) (by decide) (nv_N3_rev h)

private theorem depOnly_E3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) (w : NonTop4)
    (hwq : (lowerInitSub 3 w).1 2 = false) (hw2 : w ≠ w01) : WronskianZeroOnPair P w01 w02 w :=
  (wronskianZeroOnPair_comm P (by decide) _).mp
    (wronskianZeroOnPair_of_lower_placement (p := 0) (q₁ := 2) (q₂ := 1) (r₁ := 4) (r₂ := 3) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w02) (u₂ := w01)
      (by decide) (by decide) (v₁ := w02) (v₂ := w01) (by decide) (by decide)
      (rename_topASub_N3_rev_ne h)
      (by rw [slot_eq 3 4 3 (by decide)]; exact nv_N3_rev h)
      (by rw [slot_eq 4 2 2 (by decide)]; exact (wronskianZeroOnPair_comm P (by decide) _).mp hL)
      w hwq hw2)

/-- Row `E3`: `H_L` gives `W_{03} ≡ 0` on `N₃`. -/
theorem depOnly_E3_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : WronskianZeroOnPair P w01 w02 w03 :=
  depOnly_E3 h hL _ (by decide) (by decide)

/-- Row `E3`: `H_L` gives `W_{13} ≡ 0` on `N₃`. -/
theorem depOnly_E3_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : WronskianZeroOnPair P w01 w02 w13 :=
  depOnly_E3 h hL _ (by decide) (by decide)

private theorem depOnly_E2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) (w : NonTop4)
    (hwq : (lowerInitSub 4 w).1 3 = false) (hw2 : w ≠ w01) : WronskianZeroOnPair P w01 w03 w :=
  (wronskianZeroOnPair_comm P (by decide) _).mp
    (wronskianZeroOnPair_of_lower_placement (p := 0) (q₁ := 3) (q₂ := 1) (r₁ := 2) (r₂ := 4) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w02) (u₂ := w01)
      (by decide) (by decide) (v₁ := w03) (v₂ := w01) (by decide) (by decide)
      (rename_topASub_N3_rev_ne h)
      (by rw [slot_eq 4 2 2 (by decide)]
          exact fun h0 ↦ not_wronskianZeroOnPair_w01_w03 h ((wronskianZeroOnPair_comm P (by decide) _).mp h0))
      (by rw [slot_eq 2 3 2 (by decide)]; exact (wronskianZeroOnPair_comm P (by decide) _).mp hL)
      w hwq hw2)

/-- Row `E2`: `H_L` gives `W_{012} ≡ 0` on `N₂ = {x₀₁ = x₀₃}`. -/
theorem depOnly_E2_w012 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : WronskianZeroOnPair P w01 w03 (lag3 3) :=
  depOnly_E2 h hL _ (by decide) (by decide)

/-- Row `E2`: `H_L` gives `W_{12} ≡ 0` on `N₂`. -/
theorem depOnly_E2_w12 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : WronskianZeroOnPair P w01 w03 w12 :=
  depOnly_E2 h hL _ (by decide) (by decide)

/-- Row `E0`: `H_L` gives `W_{012} ≡ 0` on `N₀ = {x₁₂ = x₁₃}`. -/
theorem depOnly_E0_w012 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : WronskianZeroOnPair P w12 w13 (lag3 3) :=
  (wronskianZeroOnPair_comm P (by decide) _).mp
    (wronskianZeroOnPair_of_lower_placement (p := 1) (q₁ := 3) (q₂ := 2) (r₁ := 0) (r₂ := 4) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (u₁ := w02) (u₂ := w01)
      (by decide) (by decide) (v₁ := w13) (v₂ := w12) (by decide) (by decide)
      (rename_topASub_N3_rev_ne h)
      (by rw [slot_eq 4 0 0 (by decide)]
          exact fun h0 ↦ not_wronskianZeroOnPair_w12_w13 h ((wronskianZeroOnPair_comm P (by decide) _).mp h0))
      (by rw [slot_eq 0 3 2 (by decide)]; exact (wronskianZeroOnPair_comm P (by decide) _).mp hL)
      _ (by decide) (by decide))

/-- **`NV(N₃, lagW3 2)` when `P ≢ 0` on `Block3(0)`.** -/
theorem not_slot013_N3_of_block3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hP : rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0) :
    ¬ WronskianZeroOnPair P w01 w02 (lag3 2) := fun hL ↦
  false_of_slot013_N3 h (depOnly_E3_w03 h hL) (depOnly_E2_w012 h hL) hP

/-- **`NV(N₃, lagW3 1)` when `P ≢ 0` on `Block3(0)`.** -/
theorem not_slot023_N3_of_block3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hP : rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0) :
    ¬ WronskianZeroOnPair P w01 w02 (lag3 1) := fun hS ↦
  false_of_slot023_N3 h hS (depOnly_D3_w03 h hS) (depOnly_D1_w01 h hS) hP

/-- `H_S` and `H_L` together are impossible (draft 0, Lemma 7). -/
theorem not_slot023_and_slot013_N3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hS : WronskianZeroOnPair P w01 w02 (lag3 1))
    (hL : WronskianZeroOnPair P w01 w02 (lag3 2)) : False :=
  false_of_N0_pairs h (depOnly_E3_w13 h hL) (depOnly_E0_w012 h hL) (depOnly_E2_w12 h hL)
    (depOnly_D0_w013 h hS)

end Block3WallEngine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
