module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallC0
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Close

/-!
# The `Block3(0)` wall for `s = 1, 2, 3` (`Block3Wall`)

Reduces `HypBlock3Wall K` (module `RegimeI1Close`) to its `s = 0` instance.

For `s ∈ {1, 2, 3}`, `W_{lagW3 s}(P) ≢ 0` on `Block3(0) = {x₀₁ = x₀₂ = x₀₃}`
(`rename_blk0_wronskian_ne`), for every `AllDegCandidate P` over an infinite field. Proof (lane L8 audit,
item (1)): put `Block3(0)` on lower face `4` of `Q₅` (`φB`), so that the slot `lagW3 s` of lower `4` is
`edgeY5 4 s`. If `W_{lagW3 s} ≡ 0` on `Block3(0)`, then `wronskian_zero_at_collapseUpper_of_edgeY5`
(`r₁ = 4`, `r₂ = s`) gives `W(upper 4, slot of s) = 0` wherever upper `s` is nondegenerate, and the
diagonal sweep of upper `4` (`eval_zero_of_triangular_sweep`; privates `edgeY5 k 4`, the complementary
slot of `N₃` in lowers `1, 2, 3`) turns this into `W ≡ 0`. Upper `s` is nondegenerate by
`exists_upper_AB_ne_zero_of_sweep3` (skip lower `4`); in lowers `k ∈ {1, 2, 3} \ {s}` its privates are
the pair-index slots `lagW3 1`, `lagW3 2` of `N₃`, known by `not_wronskianZeroOnPair_N3_slot1/2`.
All lower slopes are nonzero once `A ≢ 0` on `Block3(0)`; otherwise `B ≢ 0` there (`block3_topAB_ne`) and
the argument runs for `invertPoly P` (transfer lemmas for a general collapse below).

The case `s = 0` stays open: upper `0` contains all three identified vertices, so the collapse is not
injective on it. It is the named statement `HypBlock3WallZero K`, and
`hypBlock3Wall_of_zero : HypBlock3WallZero K → HypBlock3Wall K`.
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

section Block3Wall

variable {K : Type*} [Field K]

local notation "w01" => w2Sub 0 1 (by decide)
local notation "w02" => w2Sub 0 2 (by decide)

/-! ## Collapse loci with a fixed coordinate `v` -/

private theorem update_comp_of_fixed {c : NonTop4 → NonTop4} {v : NonTop4} (hcv : ∀ y, c y = v ↔ y = v)
    (f : NonTop4 → K) (t : K) : update f v t ∘ c = update (f ∘ c) v t := by
  classical
  funext y
  simp only [Function.comp_apply]
  by_cases hy : y = v
  · subst hy; rw [(hcv y).mpr rfl, update_self, update_self]
  · rw [update_of_ne hy, update_of_ne (fun h ↦ hy ((hcv y).mp h))]; rfl

/-- `W_v ≡ 0` on a collapse fixing `v` makes `Z` independent of `v` there. -/
theorem collapse_indep_of_wronskian_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {c : NonTop4 → NonTop4} {v : NonTop4} (hcv : ∀ y, c y = v ↔ y = v)
    (hW : rename c (wronskianSub P v) = 0) (f : NonTop4 → K) (t : K) :
    eval (update f v t ∘ c) (topBSub P) * eval (f ∘ c) (topASub P) =
      eval (f ∘ c) (topBSub P) * eval (update f v t ∘ c) (topASub P) := by
  rw [update_comp_of_fixed hcv]
  set g := f ∘ c
  have hA : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hB : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have eA := eval_update_of_degreeOf_le_one hA g
  have eB := eval_update_of_degreeOf_le_one hB g
  have hAg : eval g (topASub P) = g v * eval g (pderiv v (topASub P)) + eval (update g v 0) (topASub P) := by
    rw [← eA, update_eq_self]
  have hBg : eval g (topBSub P) = g v * eval g (pderiv v (topBSub P)) + eval (update g v 0) (topBSub P) := by
    rw [← eB, update_eq_self]
  have hW0 : eval g (wronskianSub P v) = 0 := by
    have := congrArg (MvPolynomial.eval f) hW; rwa [map_zero, eval_rename] at this
  rw [wronskianSub, map_sub, map_mul, map_mul] at hW0
  rw [eA, eB, hAg, hBg]
  rw [hAg, hBg] at hW0
  linear_combination (g v - t) * hW0

/-- `invertPoly` preserves `W_v ≡ 0` on a collapse fixing `v`. -/
theorem rename_wronskian_invertPoly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hR : IsMultiAffine P) {c : NonTop4 → NonTop4} {v : NonTop4} (hcv : ∀ y, c y = v ↔ y = v)
    (hW : rename c (wronskianSub P v) = 0) : rename c (wronskianSub (invertPoly P) v) = 0 := by
  have hprod_ne : (∏ w : NonTop4, (X w : MvPolynomial NonTop4 K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have hfnz : ∀ w : NonTop4, f w ≠ 0 := fun w ↦ by simpa using hf w (Finset.mem_univ w)
  have hgnz : ∀ w : NonTop4, (f ∘ c) w ≠ 0 := fun w ↦ hfnz _
  obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
    ({0, (f ∘ c) v} : Set K).toFinite).nonempty
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
  have ht_ne : t ≠ (f ∘ c) v := fun heq ↦ ht (by simp [heq])
  have hupd_nz : ∀ w : NonTop4, update (f ∘ c) v t w ≠ 0 := fun w ↦ by
    by_cases hw : w = v
    · subst hw; simpa using ht0
    · rw [update_of_ne hw]; exact hgnz w
  have hQMA := isMultiAffine_invertPoly P
  have hQAdeg : (topASub (invertPoly P)).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w _).trans (hQMA w)) v
  have hQBdeg : (topBSub (invertPoly P)).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hQMA v
  have hinv0 := eval_topABSub_invertPoly hR (f ∘ c) hgnz
  have hinv1 := eval_topABSub_invertPoly hR (update (f ∘ c) v t) hupd_nz
  have hupd_inv : (fun w ↦ (update (f ∘ c) v t w)⁻¹) = update (fun w ↦ (f w)⁻¹) v t⁻¹ ∘ c := by
    rw [update_comp_of_fixed hcv]
    funext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [update_of_ne hw]
  have hinv_comp : (fun w ↦ ((f ∘ c) w)⁻¹) = (fun w ↦ (f w)⁻¹) ∘ c := rfl
  have hprop := collapse_indep_of_wronskian_zero hR hcv hW (fun w ↦ (f w)⁻¹) t⁻¹
  have hAB_eq : eval (update (f ∘ c) v t) (topBSub (invertPoly P)) * eval (f ∘ c) (topASub (invertPoly P)) =
      eval (f ∘ c) (topBSub (invertPoly P)) * eval (update (f ∘ c) v t) (topASub (invertPoly P)) := by
    rw [hinv1.2, hinv0.1, hinv0.2, hinv1.1, hupd_inv, hinv_comp]
    linear_combination -((∏ w : NonTop4, update (f ∘ c) v t w) * (∏ w : NonTop4, (f ∘ c) w)) * hprop
  have hA1 := eval_update_of_degreeOf_le_one hQAdeg (f ∘ c) t
  have hA0 := eval_update_of_degreeOf_le_one hQAdeg (f ∘ c) ((f ∘ c) v)
  rw [update_eq_self] at hA0
  have hB1 := eval_update_of_degreeOf_le_one hQBdeg (f ∘ c) t
  have hB0 := eval_update_of_degreeOf_le_one hQBdeg (f ∘ c) ((f ∘ c) v)
  rw [update_eq_self] at hB0
  have hmul : (t - (f ∘ c) v) * eval (f ∘ c) (wronskianSub (invertPoly P) v) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    linear_combination -hAB_eq +
      eval (f ∘ c) (topASub (invertPoly P)) * (hB1 - hB0) -
      eval (f ∘ c) (topBSub (invertPoly P)) * (hA1 - hA0)
  rw [eval_rename]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht_ne)

/-- `B ≢ 0` on a collapse gives `A(invertPoly P) ≢ 0` there. -/
theorem rename_topASub_invertPoly_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c : NonTop4 → NonTop4} (hB : rename c (topBSub P) ≠ 0) :
    rename c (topASub (invertPoly P)) ≠ 0 := by
  intro h0
  have hprod_ne : (∏ w : NonTop4, (X w : MvPolynomial NonTop4 K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w
  refine hB (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_)
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have hfnz : ∀ w : NonTop4, f w ≠ 0 := fun w ↦ by simpa using hf w (Finset.mem_univ w)
  let g : NonTop4 → K := fun w ↦ (f w)⁻¹
  have hgnz : ∀ w : NonTop4, (g ∘ c) w ≠ 0 := fun w ↦ inv_ne_zero (hfnz _)
  have hev := congrArg (MvPolynomial.eval g) h0
  rw [map_zero, eval_rename, (eval_topABSub_invertPoly hMA (g ∘ c) hgnz).1] at hev
  have hpnz : (∏ w : NonTop4, (g ∘ c) w) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ hgnz w
  have hB0 := (mul_eq_zero.mp hev).resolve_left hpnz
  rw [eval_rename]
  have hfn : (f ∘ c) = fun w ↦ ((g ∘ c) w)⁻¹ := by funext w; simp [g]
  rwa [hfn]

/-! ## The `Q₅` argument for `s ∈ {1, 2, 3}` -/

private theorem false_of_block3_wall [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA : rename blk0 (topASub P) ≠ 0)
    (r₂ : Fin 5) (hr0 : r₂ ≠ 0) (hr4 : r₂ ≠ 4)
    (hW : rename blk0 (wronskianSub P ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩) = 0)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k) (hk_ne_r : ∀ j, k j ≠ r₂)
    (hk_ne4 : ∀ j, k j ≠ 4) (hk0 : k 0 = 0) (hk12 : ∀ j, j ≠ 0 → k j ≠ 0)
    (hslotNV : ∀ j, j ≠ 0 → ¬ WronskianZeroOnPair P w01 w02 ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r₂ true u.1) < 4} ↦
      φB ⟨Fin.insertNth r₂ true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₂ true u.1) < 4),
      φB ⟨Fin.insertNth r₂ true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ (j l : Fin 3), j < l → ∀ u : NonTop4, φB (lowerInitSub (k j) u) ≠ v l)
    (hiff : ∀ (j : Fin 3) (u : NonTop4), φB (lowerInitSub (k j) u) = v j ↔
      u = ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩)
    (hr42 : (4 : Fin 5) ≠ r₂)
    (hφ_e : ∀ w : InitialVertex 4, φB w = edgeY5 4 r₂ hr42 ↔ w = edgeY5 4 r₂ hr42)
    (hslot4 : ∀ y : NonTop4, blk0 y = ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ ↔
      y = ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩)
    (hdr : dIdx r₂ 4 = 3) : False := by
  classical
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hlow_ne (m : Fin 5) : rename φB (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hm : m = 4
    · subst hm
      rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename,
        show φB ∘ lowerInitSub 4 = lowerInitSub 4 ∘ blk0 from funext φB_low4, ← rename_rename]
      exact fun h0 ↦ hA (rename_injective _ (lowerInitSub_injective 4) (by rw [h0, map_zero]))
    · exact rename_φB_lowerA4_ne h hm
  have hW_k (j : Fin 3) : rename (φB ∘ lowerInitSub (k j))
      (wronskianSub P ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩) ≠ 0 := by
    by_cases hj : j = 0
    · subst hj; rw [hk0]
      exact rename_φB_low0_ne (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
    · exact rename_φB_W_pair_ne (hk12 j hj) (hk_ne4 j) (hslotNV j hj)
  -- upper `r₂` is nondegenerate
  have hupR : clearedCollapseUpper P φB r₂ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φB r₂ (topBSub P) ≠ 0 := by
    let P3 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φB (lowerA4 (polyFn P) m)) *
      ∏ j : Fin 3, rename (φB ∘ lowerInitSub (k j)) (wronskianSub P ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩)
    have hP3 : P3 ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_ne m)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW_k j)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
    dsimp only [P3] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φB) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have ha₀_W (j : Fin 3) : eval (a₀ ∘ φB ∘ lowerInitSub (k j))
        (wronskianSub P ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    exact exists_upper_AB_ne_zero_of_sweep3 h φB r₂ 4 hr42 k hk_inj hk_ne_r hk_ne4 v hv_inj hφ_inj
      hv_not_up hv_tri a₀ ha₀_low
      (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φB (k j) (v j) _ (hiff j) a₀ (ha₀_W j))
  let GR : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φB r₂ (topASub P) ≠ 0 then clearedCollapseUpper P φB r₂ (topASub P)
    else clearedCollapseUpper P φB r₂ (topBSub P)
  have hGR_ne : GR ≠ 0 := by
    dsimp only [GR]; split_ifs with h1
    · exact h1
    · exact hupR.resolve_left h1
  have hW3_ne : rename (φB ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩) ≠ 0 := by
    have e : (⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩ : NonTop4) = lag3 3 := Subtype.ext (by rw [hdr])
    rw [e]; exact rename_φB_W_pair_ne hr0 hr4 (not_wronskianZeroOnPair_N3 h)
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    GR * rename (φB ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hGR_ne hW3_ne
  -- diagonal sweep of upper `4`
  have hW_up4 (i : Fin 4) : rename (φB ∘ lowerInitSub ((4 : Fin 5).succAbove i))
      (wronskianSub P ⟨lagW3 (dIdx ((4 : Fin 5).succAbove i) 4), lagW3_ne_top4V _⟩) ≠ 0 := by
    by_cases hi : i = 0
    · subst hi
      exact rename_φB_low0_ne (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
    · have e : (⟨lagW3 (dIdx ((4 : Fin 5).succAbove i) 4), lagW3_ne_top4V _⟩ : NonTop4) = lag3 3 :=
        Subtype.ext (by revert i; decide)
      rw [e]
      exact rename_φB_W_pair_ne (by revert hi; revert i; decide) (by revert i; decide)
        (not_wronskianZeroOnPair_N3 h)
  let v4 : Fin 4 → InitialVertex 4 := fun i ↦ edgeY5 4 ((4 : Fin 5).succAbove i) (Fin.succAbove_ne 4 i).symm
  let ProdW : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m : Fin 5, rename φB (lowerA4 (polyFn P) m)) *
    ∏ i : Fin 4, rename (φB ∘ lowerInitSub ((4 : Fin 5).succAbove i))
      (wronskianSub P ⟨lagW3 (dIdx ((4 : Fin 5).succAbove i) 4), lagW3_ne_top4V _⟩)
  have hProdW_ne : ProdW ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_ne m))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hW_up4 i)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
  dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_prod, map_prod] at ha₀
  have ha₀_G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1
  have ha₀_low (m : Fin 5) : eval (a₀ ∘ φB) (lowerA4 (polyFn P) m) ≠ 0 := by
    have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2) m
      (Finset.mem_univ m)
    rwa [eval_rename] at hm
  have ha₀_W (i : Fin 4) : eval (a₀ ∘ φB ∘ lowerInitSub ((4 : Fin 5).succAbove i))
      (wronskianSub P ⟨lagW3 (dIdx ((4 : Fin 5).succAbove i) 4), lagW3_ne_top4V _⟩) ≠ 0 := by
    have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
    rwa [eval_rename] at hi
  have hZ1_indep (a0 : InitialData 4 K) (val : K) :
      eval (update a0 (edgeY5 4 r₂ hr42) val ∘ φB) (lowerB4 (polyFn P) 4) *
        eval (a0 ∘ φB) (lowerA4 (polyFn P) 4) =
      eval (a0 ∘ φB) (lowerB4 (polyFn P) 4) *
        eval (update a0 (edgeY5 4 r₂ hr42) val ∘ φB) (lowerA4 (polyFn P) 4) := by
    have hslot : lowerInitSub 4 ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ = edgeY5 4 r₂ hr42 :=
      lowerInitSub_lagW3_dIdx 4 r₂ hr42
    have hupd : ((update a0 (edgeY5 4 r₂ hr42) val ∘ φB) ∘ lowerInitSub 4) =
        update (a0 ∘ lowerInitSub 4) ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ val ∘ blk0 := by
      funext u; dsimp only [Function.comp_apply]; rw [φB_low4 u]
      by_cases hu : blk0 u = ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩
      · rw [hu, hslot, update_self, update_self]
      · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective 4
          (heq.trans hslot.symm)))]; rfl
    have hbase : ((a0 ∘ φB) ∘ lowerInitSub 4) = (a0 ∘ lowerInitSub 4) ∘ blk0 :=
      funext fun u ↦ by dsimp only [Function.comp_apply]; rw [φB_low4 u]
    rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
      eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
    exact collapse_indep_of_wronskian_zero h.multiAffine hslot4 hW (a0 ∘ lowerInitSub 4) val
  have hW40 : wronskianSub P ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep h.multiAffine φB 4 (Equiv.refl (Fin 4)) v4
      (by intro u v huv; revert u v huv; decide) (by decide) (by intro i u hw; revert i u hw; decide)
      (by intro i j hij u; revert i j u; decide)
      Gopen a₀ ha₀_G ha₀_low (fun i ↦ ?_) (wronskianSub P ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩) ?_
    · refine exists_nc_of_wronskian_at_slot h.multiAffine φB ((4 : Fin 5).succAbove i) (v4 i)
        ⟨lagW3 (dIdx ((4 : Fin 5).succAbove i) 4), lagW3_ne_top4V _⟩ ?_ a₀ (ha₀_W i)
      revert i; decide
    · intro a0 ha0_G ha0_low
      dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
      have hGR_a : eval a0 GR ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
      have hW2_a : eval (a0 ∘ φB ∘ lowerInitSub r₂)
          (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩) ≠ 0 := (mul_ne_zero_iff.mp ha0_G).2
      have hAB2 : eval (collapseUpperProf P φB a0 r₂) (topASub P) ≠ 0 ∨
          eval (collapseUpperProf P φB a0 r₂) (topBSub P) ≠ 0 := by
        dsimp only [GR] at hGR_a; split_ifs at hGR_a with h1
        · rw [eval_clearedCollapseUpper φB r₂ _ hAdeg a0 ha0_low] at hGR_a
          exact Or.inl (right_ne_zero_of_mul hGR_a)
        · rw [eval_clearedCollapseUpper φB r₂ _ hBdeg a0 ha0_low] at hGR_a
          exact Or.inr (right_ne_zero_of_mul hGR_a)
      exact wronskian_zero_at_collapseUpper_of_edgeY5 h φB hr42 hφ_e hZ1_indep a0 ha0_low hW2_a hAB2
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW40

private theorem slotNV_of {P : MvPolynomial (Vertex 4) K} [Infinite K] (h : AllDegCandidate P)
    (a b : Fin 5) (t : Fin 4) (ht : dIdx a b = t) (ht12 : t = 1 ∨ t = 2) :
    ¬ WronskianZeroOnPair P w01 w02 ⟨lagW3 (dIdx a b), lagW3_ne_top4V _⟩ := by
  have e : (⟨lagW3 (dIdx a b), lagW3_ne_top4V _⟩ : NonTop4) = lag3 t := Subtype.ext (by rw [ht])
  rw [e]
  rcases ht12 with rfl | rfl
  · exact not_wronskianZeroOnPair_N3_slot1 h
  · exact not_wronskianZeroOnPair_N3_slot2 h

private theorem block3_wall_of_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA : rename blk0 (topASub P) ≠ 0) (s : Fin 4) (hs : s ≠ 0) :
    rename blk0 (wronskianSub P (lag3 s)) ≠ 0 := by
  intro hW
  have hW' : ∀ r₂ : Fin 5, dIdx 4 r₂ = s →
      rename blk0 (wronskianSub P ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩) = 0 := by
    intro r₂ hr
    have e : (⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ : NonTop4) = lag3 s := Subtype.ext (by rw [hr])
    rw [e]; exact hW
  have hs3 : s = 1 ∨ s = 2 ∨ s = 3 := by clear hW' hW; revert s hs; decide
  rcases hs3 with rfl | rfl | rfl
  · exact false_of_block3_wall h hA 1 (by decide) (by decide) (hW' 1 (by decide)) ![0, 2, 3]
      (by decide) (by decide) (by decide) rfl (by decide)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact slotNV_of h 2 1 1 (by decide) (Or.inl rfl)
        · exact slotNV_of h 3 1 1 (by decide) (Or.inl rfl))
      ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] (by decide)
      (by intro u v huv; revert u v huv; decide) (by intro j u hw; revert j u hw; decide)
      (by intro j l _ u; revert j l u; decide) (by intro j u; revert j u; decide) (by decide)
      (by intro w; revert w; decide) (by intro y; revert y; decide) (by decide)
  · exact false_of_block3_wall h hA 2 (by decide) (by decide) (hW' 2 (by decide)) ![0, 1, 3]
      (by decide) (by decide) (by decide) rfl (by decide)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact slotNV_of h 1 2 1 (by decide) (Or.inl rfl)
        · exact slotNV_of h 3 2 2 (by decide) (Or.inr rfl))
      ![edgeY5 2 0 (by decide), edgeY5 2 1 (by decide), edgeY5 2 3 (by decide)] (by decide)
      (by intro u v huv; revert u v huv; decide) (by intro j u hw; revert j u hw; decide)
      (by intro j l _ u; revert j l u; decide) (by intro j u; revert j u; decide) (by decide)
      (by intro w; revert w; decide) (by intro y; revert y; decide) (by decide)
  · exact false_of_block3_wall h hA 3 (by decide) (by decide) (hW' 3 (by decide)) ![0, 1, 2]
      (by decide) (by decide) (by decide) rfl (by decide)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact slotNV_of h 1 3 2 (by decide) (Or.inr rfl)
        · exact slotNV_of h 2 3 2 (by decide) (Or.inr rfl))
      ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide)] (by decide)
      (by intro u v huv; revert u v huv; decide) (by intro j u hw; revert j u hw; decide)
      (by intro j l _ u; revert j l u; decide) (by intro j u; revert j u; decide) (by decide)
      (by intro w; revert w; decide) (by intro y; revert y; decide) (by decide)

/-- **The wall for `s ∈ {1, 2, 3}`.** `W_{lagW3 s}(P) ≢ 0` on `Block3(0)`. -/
theorem rename_blk0_wronskian_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (s : Fin 4) (hs : s ≠ 0) :
    rename blk0 (wronskianSub P (lag3 s)) ≠ 0 := by
  rcases block3_topAB_ne h with hA | hB
  · exact block3_wall_of_topA h hA s hs
  · intro hW
    have hcv : ∀ y, blk0 y = lag3 s ↔ y = lag3 s := by clear hW hB; revert s hs; decide
    exact block3_wall_of_topA (allDegCandidate_invertPoly h)
      (rename_topASub_invertPoly_ne h.multiAffine hB) s hs
      (rename_wronskian_invertPoly_eq_zero h.multiAffine hcv hW)

theorem block3Profile_eq_comp_blk0 (g : NonTop4 → K) :
    block3Profile 0 (g w01) g = g ∘ blk0 := by
  have key : ∀ v : NonTop4, (Cube.weight v.1 = 2 ∧ v.1 0 = true → blk0 v = w01) ∧
      (¬ (Cube.weight v.1 = 2 ∧ v.1 0 = true) → blk0 v = v) := by decide
  funext v
  unfold block3Profile
  split_ifs with hv
  · rw [Function.comp_apply, (key v).1 hv]
  · rw [Function.comp_apply, (key v).2 hv]

/-- The wall in the form used by `HypBlock3Wall`. -/
theorem exists_block3Profile_wronskian_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (s : Fin 4) (hs : s ≠ 0) :
    ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0 := by
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (rename_blk0_wronskian_ne h s hs)
  refine ⟨g w01, g, ?_⟩
  rw [block3Profile_eq_comp_blk0]
  rwa [eval_rename] at hg

/-- **Open statement (`s = 0` instance of the `Block3(0)` wall).** -/
def HypBlock3WallZero (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P →
    ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0

/-- `HypBlock3Wall K` reduces to its `s = 0` instance. -/
theorem hypBlock3Wall_of_zero [Infinite K] (h0 : HypBlock3WallZero K) : HypBlock3Wall K := by
  intro P h hI1 s
  by_cases hs : s = 0
  · subst hs; exact h0 P h hI1
  · exact exists_block3Profile_wronskian_ne h s hs

end Block3Wall

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
