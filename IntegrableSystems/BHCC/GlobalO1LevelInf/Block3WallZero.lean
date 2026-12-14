module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallZeroSweep

/-!
# The `Block3(0)` wall for `s = 0`, reduced to two narrower statements (`Block3WallZero`)

`HypBlock3WallZero K` (module `Block3Wall`) asks that `W_{lagW3 0}(P) ≢ 0` on
`Block3(0) = {x₁₁₀₀ = x₁₀₁₀ = x₁₀₀₁}`. This module proves it from two open statements:

* `HypN3SharedNV K`: `W_{lagW3 0}(P) ≢ 0` on `N₃ = {x₁₁₀₀ = x₁₀₁₀}` (the shared-index slot of `N₃`);
* `HypTripleNVLow K`: `W_{lagW3 3}(P) ≢ 0` on the weight-1 triple locus `{x₁₀₀₀ = x₀₁₀₀ = x₀₀₁₀}`.
  This is the `Fin.rev` image of the first half of `HypTripleNV` (lane L9, `LeafAlphaTripleNV`).

Main theorem: `hypBlock3WallZero_of_hyps : HypN3SharedNV K → HypTripleNVLow K → HypBlock3WallZero K`,
and with `hypBlock3Wall_of_zero`, `hypBlock3Wall_of_hyps`. Neither hypothesis uses `InRegimeI1`.

Proof (lower placement, as for `s = 1, 2, 3`). Put `Block3(0)` on lower `4` of `Q₅` (`φB`). If
`W_{lagW3 0} ≡ 0` on `Block3(0)`, then `Z₄` does not depend on `y₁₂₃ = edgeY5 4 0`.
`wronskian_zero_at_collapseUpper_of_edgeY5` (`r₁ = 4`, `r₂ = 0`) and the diagonal sweep of upper `4`
then give `W ≡ 0`, a contradiction, once upper `0` is nondegenerate. Upper `0` contains `e₀₁, e₀₂, e₀₃`
as its weight-1 vertices, so its initial part is the triple locus `tripleCollapseLow`, not injective.
`exists_upper_AB_ne_zero_of_sweep3_collapse` (module `Block3WallZeroSweep`) sweeps `Z₁, Z₂, Z₃` by their
privates `edgeY5 k 0` (slot `lagW3 0` of `N₃` in lowers `1, 2, 3`: `HypN3SharedNV`), skips lower `4`, and
needs `W_{lagW3 3} ≢ 0` on the triple locus (`HypTripleNVLow`). The case `A ≡ 0` on `Block3(0)` goes
through `invertPoly` as in `Block3Wall`.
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

section Block3WallZero

variable {K : Type*} [Field K]

local notation "w01" => w2Sub 0 1 (by decide)
local notation "w02" => w2Sub 0 2 (by decide)

/-- The weight-1 triple collapse `{x₁₀₀₀ = x₀₁₀₀ = x₀₀₁₀}` (`x₀₁₀₀, x₀₀₁₀ ↦ x₁₀₀₀`). -/
def tripleCollapseLow (v : NonTop4) : NonTop4 :=
  if Cube.weight v.1 = 1 ∧ v.1 3 = false then w1Sub 0 else v

/-- **Open statement.** `W_{lagW3 0}` does not vanish on `N₃ = {x₁₁₀₀ = x₁₀₁₀}`. -/
def HypN3SharedNV (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → ¬ WronskianZeroOnPair P w01 w02 (lag3 0)

/-- **Open statement.** `W_{lagW3 3}` does not vanish on `{x₁₀₀₀ = x₀₁₀₀ = x₀₀₁₀}`. -/
def HypTripleNVLow (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    rename tripleCollapseLow (wronskianSub P (lag3 3)) ≠ 0

private theorem false_of_block3_wall_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hA : rename blk0 (topASub P) ≠ 0)
    (hN3 : ¬ WronskianZeroOnPair P w01 w02 (lag3 0))
    (hT : rename tripleCollapseLow (wronskianSub P (lag3 3)) ≠ 0)
    (hW : rename blk0 (wronskianSub P (lag3 0)) = 0) : False := by
  classical
  let r₂ : Fin 5 := 0
  have hr42 : (4 : Fin 5) ≠ r₂ := by decide
  have hdr : dIdx r₂ 4 = 3 := by decide
  have hW' : rename blk0 (wronskianSub P ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩) = 0 := hW
  have hφ_e : ∀ w : InitialVertex 4, φB w = edgeY5 4 r₂ hr42 ↔ w = edgeY5 4 r₂ hr42 := by
    have key : ∀ w : InitialVertex 4, φB w = edgeY5 4 0 (by decide) ↔ w = edgeY5 4 0 (by decide) := by
      decide
    exact key
  have hslot4 : ∀ y : NonTop4, blk0 y = ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ ↔
      y = ⟨lagW3 (dIdx 4 r₂), lagW3_ne_top4V _⟩ := by intro y; revert y; decide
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
  let k : Fin 3 → Fin 5 := ![1, 2, 3]
  let v : Fin 3 → InitialVertex 4 := ![edgeY5 1 0 (by decide), edgeY5 2 0 (by decide), edgeY5 3 0 (by decide)]
  have hW_k (j : Fin 3) : rename (φB ∘ lowerInitSub (k j))
      (wronskianSub P ⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩) ≠ 0 := by
    have e : (⟨lagW3 (dIdx (k j) r₂), lagW3_ne_top4V _⟩ : NonTop4) = lag3 0 :=
      Subtype.ext (by revert j; decide)
    rw [e]
    exact rename_φB_W_pair_ne (by revert j; decide) (by revert j; decide) hN3
  -- upper `0` is nondegenerate (non-injective initial part: the triple locus)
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
    have hT' : rename tripleCollapseLow
        (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩) ≠ 0 := hT
    exact exists_upper_AB_ne_zero_of_sweep3_collapse h φB r₂ 4 (by decide) k (by decide)
      (by decide) (by decide) v (by decide) tripleCollapseLow
      (by intro u u' hw hw'; revert u u' hw hw'; decide) (by intro u; revert u; decide)
      (by intro j u hw; revert j u hw; decide) (by intro j l _ u; revert j l u; decide)
      a₀ ha₀_low
      (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φB (k j) (v j) _
        (by revert j; decide) a₀ (ha₀_W j)) hT'
  have hW3 : rename (φB ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩) ≠ 0 :=
    rename_φB_low0_ne (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
  have hW := hW'
  let GR : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φB r₂ (topASub P) ≠ 0 then clearedCollapseUpper P φB r₂ (topASub P)
    else clearedCollapseUpper P φB r₂ (topBSub P)
  have hGR_ne : GR ≠ 0 := by
    dsimp only [GR]; split_ifs with h1
    · exact h1
    · exact hupR.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    GR * rename (φB ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ 4), lagW3_ne_top4V _⟩)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hGR_ne hW3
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

/-- `W_{lagW3 0}(P) ≢ 0` on `Block3(0)`, given the two narrower statements for `P` and `invertPoly P`. -/
theorem rename_blk0_wronskian_zero_ne [Infinite K] (hN3 : HypN3SharedNV K) (hT : HypTripleNVLow K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename blk0 (wronskianSub P (lag3 0)) ≠ 0 := by
  rcases block3_topAB_ne h with hA | hB
  · exact false_of_block3_wall_zero h hA (hN3 P h) (hT P h)
  · intro hW
    have hcv : ∀ y, blk0 y = lag3 0 ↔ y = lag3 0 := by decide
    have h' := allDegCandidate_invertPoly h
    exact false_of_block3_wall_zero h' (rename_topASub_invertPoly_ne h.multiAffine hB)
      (hN3 _ h') (hT _ h') (rename_wronskian_invertPoly_eq_zero h.multiAffine hcv hW)

/-- **`HypBlock3WallZero` from the two narrower statements.** -/
theorem hypBlock3WallZero_of_hyps [Infinite K] (hN3 : HypN3SharedNV K) (hT : HypTripleNVLow K) :
    HypBlock3WallZero K := by
  intro P h _
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (rename_blk0_wronskian_zero_ne hN3 hT h)
  refine ⟨g w01, g, ?_⟩
  rw [block3Profile_eq_comp_blk0]
  rwa [eval_rename] at hg

/-- **`HypBlock3Wall` from the two narrower statements.** -/
theorem hypBlock3Wall_of_hyps [Infinite K] (hN3 : HypN3SharedNV K) (hT : HypTripleNVLow K) :
    HypBlock3Wall K :=
  hypBlock3Wall_of_zero (hypBlock3WallZero_of_hyps hN3 hT)

/-- Conversely, the wall implies `HypN3SharedNV` for the candidates it covers (`Block3(0) ⊂ N₃`). -/
theorem not_wronskianZeroOnPair_N3_slot0_of_blk0 {P : MvPolynomial (Vertex 4) K}
    (hB : rename blk0 (wronskianSub P (lag3 0)) ≠ 0) :
    ¬ WronskianZeroOnPair P w01 w02 (lag3 0) := fun h0 ↦
  hB (rename_eq_zero_of_comp_eq (by funext y; revert y; decide) h0)

end Block3WallZero

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
