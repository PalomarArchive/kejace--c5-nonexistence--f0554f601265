module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallEngine

/-!
# `P ≡ 0` on `Block3(0)` forces both pair-index slots to vanish on `N₃` (`Block3WallC0`)

Lemma 6 of draft 0 of round `o1-pair-index-slot-nv-20261128`, kernel-checked.

Put `Block3(0)` on lower face `4` of `Q₅`: `φB` identifies `e₀₂, e₀₃` with `e₀₁`. Lower `0` is generic,
lowers `1, 2, 3` lie on `N₃ = {x₀₁ = x₀₂}` in their own coordinates. If `P ≡ 0` on `Block3(0)`:

* upper `4` is nondegenerate (`exists_upper_AB_ne_zero_of_sweep3_erase`, privates `edgeY5 k 4`, which are
  the complementary slot `lagW3 3` of `N₃` in lowers `1, 2, 3`);
* the `c₀` lemma `wronskian_upperSubst_eq_zero_of_collapse` (`j₀ = 4`) gives `W(upper i, slot of 4) = 0`
  on the configuration, for `i = 3` and `i = 1`;
* if `W_{lagW3 2}` (for `i = 3`), resp. `W_{lagW3 1}` (for `i = 1`), did not vanish on `N₃`, the sweep of
  upper `i` (`eval_zero_of_triangular_sweep_skip1`, skipping lower `4`) would give `W ≡ 0`.

Main results: `wronskianZeroOnPair_slot013_of_block3_zero`, `wronskianZeroOnPair_slot023_of_block3_zero`,
and with `Block3WallEngine`: `not_wronskianZeroOnPair_N3_slot1`, `not_wronskianZeroOnPair_N3_slot2`
(`NV(N₃, lagW3 1)` and `NV(N₃, lagW3 2)` for every `AllDegCandidate P` over an infinite field), and
`block3_topAB_ne` (`A` and `B` do not both vanish on `Block3(0)`).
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

section Block3WallC0

variable {K : Type*} [Field K]

local notation "w01" => w2Sub 0 1 (by decide)
local notation "w02" => w2Sub 0 2 (by decide)

/-- `Block3(0)` on lower face `4` of `Q₅`: `e₀₂, e₀₃ ↦ e₀₁`. -/
def φB : InitialVertex 4 → InitialVertex 4 :=
  pairCollapse5 (w2Init 0 1 (by decide)) (w2Init 0 2 (by decide)) ∘
    pairCollapse5 (w2Init 0 1 (by decide)) (w2Init 0 3 (by decide))

/-- Injective factor of `φB ∘ lowerInitSub m` through `N₃` (for `m = 1, 2, 3`). -/
def ιB (m : Fin 5) (u : NonTop4) : InitialVertex 4 :=
  if u = w02 then lowerInitSub m u else φB (lowerInitSub m u)

theorem φB_low4 : ∀ u : NonTop4, φB (lowerInitSub 4 u) = lowerInitSub 4 (blk0 u) := by decide

theorem φB_low0 : ∀ u : NonTop4, φB (lowerInitSub 0 u) = lowerInitSub 0 u := by decide

theorem φB_low_pair : ∀ m : Fin 5, m ≠ 0 → m ≠ 4 → ∀ u : NonTop4,
    φB (lowerInitSub m u) = ιB m (pairCollapse4 w01 w02 u) := by decide

set_option synthInstance.maxSize 2048 in
theorem ιB_inj : ∀ m : Fin 5, m ≠ 0 → m ≠ 4 → ∀ u v : NonTop4, ιB m u = ιB m v → u = v := by decide

theorem rename_φB_low_pair_ne {m : Fin 5} (hm0 : m ≠ 0) (hm4 : m ≠ 4) {F : MvPolynomial NonTop4 K}
    (hF : rename (pairCollapse4 w01 w02) F ≠ 0) : rename (φB ∘ lowerInitSub m) F ≠ 0 := by
  intro h0
  rw [show φB ∘ lowerInitSub m = ιB m ∘ pairCollapse4 w01 w02 from funext (φB_low_pair m hm0 hm4),
    ← rename_rename] at h0
  exact hF (rename_injective _ (fun u v ↦ ιB_inj m hm0 hm4 u v) (by rw [h0, map_zero]))

theorem rename_φB_low0_ne {F : MvPolynomial NonTop4 K} (hF : F ≠ 0) :
    rename (φB ∘ lowerInitSub 0) F ≠ 0 := by
  rw [show φB ∘ lowerInitSub 0 = lowerInitSub 0 from funext φB_low0]
  exact fun h0 ↦ hF (rename_injective _ (lowerInitSub_injective 0) (by rw [h0, map_zero]))

theorem rename_φB_W_pair_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} {m : Fin 5}
    (hm0 : m ≠ 0) (hm4 : m ≠ 4) {s : NonTop4} (hNV : ¬ WronskianZeroOnPair P w01 w02 s) :
    rename (φB ∘ lowerInitSub m) (wronskianSub P s) ≠ 0 :=
  rename_φB_low_pair_ne hm0 hm4 hNV

theorem rename_φB_lowerA4_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    {m : Fin 5} (hm4 : m ≠ 4) : rename φB (lowerA4 (polyFn P) m) ≠ 0 := by
  rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
  by_cases hm0 : m = 0
  · subst hm0; exact rename_φB_low0_ne (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
  · exact rename_φB_low_pair_ne hm0 hm4 (rename_topASub_N3_ne h)

/-- Upper `4` is nondegenerate on the `Block3(0)` configuration. -/
theorem clearedCollapseUpper_φB_four_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    clearedCollapseUpper P φB 4 (topASub P) ≠ 0 ∨ clearedCollapseUpper P φB 4 (topBSub P) ≠ 0 := by
  let k3 : Fin 3 → Fin 5 := ![1, 2, 3]
  have hk0 : ∀ j, k3 j ≠ 0 := by decide
  have hk4 : ∀ j, k3 j ≠ 4 := by decide
  have hslot : ∀ j, (⟨lagW3 (dIdx (k3 j) 4), lagW3_ne_top4V _⟩ : NonTop4) = lag3 3 := by
    intro j; fin_cases j <;> exact Subtype.ext (by decide)
  let P3 : MvPolynomial (InitialVertex 4) K :=
    (∏ m ∈ Finset.univ.erase (4 : Fin 5), rename φB (lowerA4 (polyFn P) m)) *
    ∏ j : Fin 3, rename (φB ∘ lowerInitSub (k3 j)) (wronskianSub P ⟨lagW3 (dIdx (k3 j) 4), lagW3_ne_top4V _⟩)
  have hP3 : P3 ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm ↦
      rename_φB_lowerA4_ne h (Finset.mem_erase.mp hm).1) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    rw [hslot j]; exact rename_φB_W_pair_ne (hk0 j) (hk4 j) (not_wronskianZeroOnPair_N3 h)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
  dsimp only [P3] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
  have ha₀_low (m : Fin 5) (hm : m ≠ 4) : eval (a₀ ∘ φB) (lowerA4 (polyFn P) m) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) m
      (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)
    rwa [eval_rename] at h1
  have ha₀_W (j : Fin 3) : eval (a₀ ∘ φB ∘ lowerInitSub (k3 j))
      (wronskianSub P ⟨lagW3 (dIdx (k3 j) 4), lagW3_ne_top4V _⟩) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  refine exists_upper_AB_ne_zero_of_sweep3_erase h φB 4 0 (by decide) k3 (by decide) (by decide)
    (by decide) ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] (by decide)
    (by intro u v huv; revert u v huv; decide) (by intro i u hw; revert i u hw; decide)
    (by intro i j _ u; revert i j u; decide) a₀ ha₀_low (fun j ↦ ?_)
  fin_cases j
  · exact exists_nc_of_wronskian_at_slot h.multiAffine φB 1 _ _ (by intro u; revert u; decide) a₀ (ha₀_W 0)
  · exact exists_nc_of_wronskian_at_slot h.multiAffine φB 2 _ _ (by intro u; revert u; decide) a₀ (ha₀_W 1)
  · exact exists_nc_of_wronskian_at_slot h.multiAffine φB 3 _ _ (by intro u; revert u; decide) a₀ (ha₀_W 2)

/-- The upper-`i` argument (`i = 1` or `3`). -/
private theorem false_of_block3_zero_upper [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA0 : rename blk0 (topASub P) = 0) (hB0 : rename blk0 (topBSub P) = 0)
    (i : Fin 5) (hi4 : i ≠ 4) (hi0 : i ≠ 0) (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_i : ∀ j, k j ≠ i) (hk_ne4 : ∀ j, k j ≠ 4) (hk0 : k 0 = 0) (hk12 : ∀ j, j ≠ 0 → k j ≠ 0)
    (s : Fin 4) (hs : ∀ j, j ≠ 0 → dIdx (k j) i = s)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth i true u.1) < 4} ↦
      φB ⟨Fin.insertNth i true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      φB ⟨Fin.insertNth i true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ (j l : Fin 3), j < l → ∀ u : NonTop4, φB (lowerInitSub (k j) u) ≠ v l)
    (hiff : ∀ (j : Fin 3) (u : NonTop4), φB (lowerInitSub (k j) u) = v j ↔
      u = ⟨lagW3 (dIdx (k j) i), lagW3_ne_top4V _⟩)
    (hNV : ¬ WronskianZeroOnPair P w01 w02 (lag3 s)) : False := by
  classical
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hW_ne (j : Fin 3) : rename (φB ∘ lowerInitSub (k j))
      (wronskianSub P ⟨lagW3 (dIdx (k j) i), lagW3_ne_top4V _⟩) ≠ 0 := by
    by_cases hj : j = 0
    · subst hj; rw [hk0]
      exact rename_φB_low0_ne (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
    · have e : (⟨lagW3 (dIdx (k j) i), lagW3_ne_top4V _⟩ : NonTop4) = lag3 s :=
        Subtype.ext (by rw [hs j hj])
      rw [e]; exact rename_φB_W_pair_ne (hk12 j hj) (hk_ne4 j) hNV
  have hup := clearedCollapseUpper_φB_four_ne h
  let G4 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φB 4 (topASub P) ≠ 0 then clearedCollapseUpper P φB 4 (topASub P)
    else clearedCollapseUpper P φB 4 (topBSub P)
  have hG4_ne : G4 ≠ 0 := by
    dsimp only [G4]; split_ifs with h1
    · exact h1
    · exact hup.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K := G4 * rename φB (lowerA4 (polyFn P) i)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hG4_ne (rename_φB_lowerA4_ne h hi4)
  let PT : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m ∈ (Finset.univ.erase i).erase (4 : Fin 5), rename φB (lowerA4 (polyFn P) m)) *
    ∏ j : Fin 3, rename (φB ∘ lowerInitSub (k j)) (wronskianSub P ⟨lagW3 (dIdx (k j) i), lagW3_ne_top4V _⟩)
  have hPT_ne : PT ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun m hm ↦
      rename_φB_lowerA4_ne h (Finset.mem_erase.mp hm).1)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW_ne j)
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPT_ne
  dsimp only [PT] at ha₁; rw [map_mul, map_mul, map_prod, map_prod] at ha₁
  have ha₁_G : eval a₁ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1
  have ha₁_low (m : Fin 5) (hmi : m ≠ i) (hm4 : m ≠ 4) : eval (a₁ ∘ φB) (lowerA4 (polyFn P) m) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).2) m
      (Finset.mem_erase.mpr ⟨hm4, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ _⟩⟩)
    rwa [eval_rename] at h1
  have ha₁_W (j : Fin 3) : eval (a₁ ∘ φB ∘ lowerInitSub (k j))
      (wronskianSub P ⟨lagW3 (dIdx (k j) i), lagW3_ne_top4V _⟩) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hA0' (g : NonTop4 → K) : eval (fun u ↦ g (blk0 u)) (topASub P) = 0 := by
    have := congrArg (MvPolynomial.eval g) hA0; rwa [map_zero, eval_rename] at this
  have hB0' (g : NonTop4 → K) : eval (fun u ↦ g (blk0 u)) (topBSub P) = 0 := by
    have := congrArg (MvPolynomial.eval g) hB0; rwa [map_zero, eval_rename] at this
  have hi4' : (4 : Fin 5) ≠ i := hi4.symm
  have hW_all : wronskianSub P ⟨lagW3 (dIdx i 4), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep_skip1 h.multiAffine φB i 4 hi4' k hk_inj hk_ne_i hk_ne4 v hv_inj
      hφ_inj hv_not_up hv_tri Gopen a₁ ha₁_G ha₁_low
      (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φB (k j) (v j) _ (hiff j) a₁ (ha₁_W j))
      (wronskianSub P ⟨lagW3 (dIdx i 4), lagW3_ne_top4V _⟩)
      (eval_update_wronskianSub_self h.multiAffine _) fun a haG hlow_a ↦ ?_
    dsimp only [Gopen] at haG; rw [map_mul, eval_rename] at haG
    have hG4_a : eval a G4 ≠ 0 := (mul_ne_zero_iff.mp haG).1
    have hlow_i : eval (a ∘ φB) (lowerA4 (polyFn P) i) ≠ 0 := (mul_ne_zero_iff.mp haG).2
    have hlow_ne4 (m : Fin 5) (hm4 : m ≠ 4) : eval (a ∘ φB) (lowerA4 (polyFn P) m) ≠ 0 := by
      by_cases hmi : m = i
      · subst hmi; exact hlow_i
      · exact hlow_a m hmi hm4
    have hup4_a : eval (a ∘ φB) (upperA4 (polyFn P) 4) ≠ 0 ∨ eval (a ∘ φB) (upperB4 (polyFn P) 4) ≠ 0 := by
      have hprod_ne : (∏ m ∈ Finset.univ.erase (4 : Fin 5), eval (a ∘ φB) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_ne4 m (Finset.mem_erase.mp hm).1
      dsimp only [G4] at hG4_a; split_ifs at hG4_a with h1
      · rw [eval_clearedCollapseUpper_erase φB 4 _ hAdeg a hlow_ne4] at hG4_a
        left; rw [eval_upperA4_of_lowerA4_ne_zero h.multiAffine (a ∘ φB) 4 (fun m hm ↦ hlow_ne4 m hm)]
        exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG4_a)
      · rw [eval_clearedCollapseUpper_erase φB 4 _ hBdeg a hlow_ne4] at hG4_a
        right; rw [eval_upperB4_of_lowerA4_ne_zero h.multiAffine (a ∘ φB) 4 (fun m hm ↦ hlow_ne4 m hm)]
        exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG4_a)
    have hW_ind := wronskian_upperSubst_eq_zero_of_collapse h blk0 hA0' hB0' hi4' (a ∘ φB)
      ⟨a ∘ lowerInitSub 4, fun u ↦ by
        have hlt := lower4_of_ne_top (4 : Fin 5) u.2
        simp only [lower4, ext0, hlt, ↓reduceDIte, Function.comp_apply]
        exact congrArg a (φB_low4 u)⟩
      (fun j hj4 hji ↦ hlow_a j hji hj4) hup4_a
    rw [← eval_update_wronskianSub_self h.multiAffine ⟨lagW3 (dIdx i 4), lagW3_ne_top4V _⟩
      (collapseUpperProf P φB a i) 0]
    refine (congrArg (fun g ↦ MvPolynomial.eval g _) ?_).trans hW_ind
    funext u
    by_cases hu : u = ⟨lagW3 (dIdx i 4), lagW3_ne_top4V _⟩
    · subst hu; rw [update_self]
      have hnotlt : ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i 4))) < 4 := by
        have := weight_insertNth_true' i (lagW3 (dIdx i 4))
        have := weight_lagW3 (dIdx i 4); omega
      have hmiss : missCoord (Fin.insertNth i true (lagW3 (dIdx i 4))) = 4 := by
        rw [missCoord_insertNth_true_wt3' i _ (weight_lagW3 _), lagW3Idx_lagW3]
        exact succAbove_dIdx_b3 i 4 hi4'
      rw [dite_eq_right hnotlt, ite_eq_left hmiss]
    · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
      split_ifs with hw hmiss
      · rfl
      · exfalso
        have hw3 : Cube.weight u.1 = 3 := by
          have := weight_insertNth_true' i u.1; have := Cube.CountingCompletion.weight_le u.1
          have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hm := missCoord_insertNth_true_wt3' i u.1 hw3
        have hsr : i.succAbove (dIdx i 4) = 4 := succAbove_dIdx_b3 i 4 hi4'
        have hidx := Fin.succAbove_right_injective ((hm.symm.trans hmiss).trans hsr.symm)
        exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
      · rfl
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_all

/-- **Draft 0, Lemma 6 (slot `lagW3 2`).** If `P ≡ 0` on `Block3(0)`, then `W_{013} ≡ 0` on `N₃`. -/
theorem wronskianZeroOnPair_slot013_of_block3_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA0 : rename blk0 (topASub P) = 0) (hB0 : rename blk0 (topBSub P) = 0) :
    WronskianZeroOnPair P w01 w02 (lag3 2) := by
  by_contra hNV
  exact false_of_block3_zero_upper h hA0 hB0 3 (by decide) (by decide) ![0, 1, 2] (by decide)
    (by decide) (by decide) rfl (by decide) 2 (by decide)
    ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide)] (by decide)
    (by intro u v huv; revert u v huv; decide) (by intro j u hw; revert j u hw; decide)
    (by intro j l _ u; revert j l u; decide) (by intro j u; revert j u; decide) hNV

/-- **Draft 0, Lemma 6 (slot `lagW3 1`).** If `P ≡ 0` on `Block3(0)`, then `W_{023} ≡ 0` on `N₃`. -/
theorem wronskianZeroOnPair_slot023_of_block3_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA0 : rename blk0 (topASub P) = 0) (hB0 : rename blk0 (topBSub P) = 0) :
    WronskianZeroOnPair P w01 w02 (lag3 1) := by
  by_contra hNV
  exact false_of_block3_zero_upper h hA0 hB0 1 (by decide) (by decide) ![0, 2, 3] (by decide)
    (by decide) (by decide) rfl (by decide) 1 (by decide)
    ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] (by decide)
    (by intro u v huv; revert u v huv; decide) (by intro j u hw; revert j u hw; decide)
    (by intro j l _ u; revert j l u; decide) (by intro j u; revert j u; decide) hNV

/-- `A` and `B` do not both vanish on `Block3(0)`. -/
theorem block3_topAB_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename blk0 (topASub P) ≠ 0 ∨ rename blk0 (topBSub P) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  exact not_slot023_and_slot013_N3 h (wronskianZeroOnPair_slot023_of_block3_zero h hboth.1 hboth.2)
    (wronskianZeroOnPair_slot013_of_block3_zero h hboth.1 hboth.2)

/-- **`NV(N₃, lagW3 1)`.** `W_{023}(P)` does not vanish identically on `N₃ = {x₀₁ = x₀₂}`. -/
theorem not_wronskianZeroOnPair_N3_slot1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : ¬ WronskianZeroOnPair P w01 w02 (lag3 1) :=
  not_slot023_N3_of_block3 h (block3_topAB_ne h)

/-- **`NV(N₃, lagW3 2)`.** `W_{013}(P)` does not vanish identically on `N₃ = {x₀₁ = x₀₂}`. -/
theorem not_wronskianZeroOnPair_N3_slot2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : ¬ WronskianZeroOnPair P w01 w02 (lag3 2) :=
  not_slot013_N3_of_block3 h (block3_topAB_ne h)

end Block3WallC0

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
