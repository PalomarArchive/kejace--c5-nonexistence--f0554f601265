module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Deficient-gradient classification and orientation refinement for one-step quadrics

This module establishes the sparse-gradient classification for constant-gradient one-step quadrics
whose first-order quadratic evaluations factor through the first upper slopes (`Q_i = L_i * F`),
together with the vertex-complementation orientation refinement:

* `IsSparseGrad a c d g`: the explicit classification into items 2, 3, 4 of
  `docs/conjectures/o1-one-step-deficient-gradient-classification.md` (two nonzero singletons,
  one endpoint singleton, or one interior singleton, with all layer sums pinned to `a, c, d`);
* `gE_complementPoly_eq_hK`: under constant gradient `g`, the complemented polynomial
  `complementPoly P` has constant gradient `g'_v = hK P (vertexComplement v)`;
* `isSparseGrad_of_factor`: if `P` is an irreducible one-step quadric with constant gradient `g`,
  some nonzero first upper slope `L_i`, and `Q_i = L_i * F` for a common linear form `F`, then
  `IsSparseGrad a c d g`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function

section SparseGradDefs

variable {K : Type*} [Field K]

/-- Item 2 of the deficient-gradient classification: two nonzero singletons `r < s`,
only the matching pair `pairV r s` may be nonzero (hence equals `c`), and all weight-3
entries vanish (hence `d = 0`). -/
def IsTwoSingletonGrad (a c d : K) (g : Vertex 4 → K) : Prop :=
  ∃ r s : Fin 4, r < s ∧
    g (singV r) ≠ 0 ∧ g (singV s) ≠ 0 ∧ g (singV r) + g (singV s) = a ∧
    (∀ k : Fin 4, k ≠ r → k ≠ s → g (singV k) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV r s then c else 0) ∧
    (∀ k : Fin 4, g (lagW3 k) = 0) ∧ d = 0

/-- Item 3 of the deficient-gradient classification: one endpoint singleton (`p₀ = a` or `p₃ = a`). -/
def IsEndpointSingletonGrad (a c d : K) (g : Vertex 4 → K) : Prop :=
  (g (singV 0) = a ∧ g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0 ∧
    g (lagW3 0) = 0 ∧ g (lagW3 1) = d ∧ g (lagW3 2) = 0 ∧ g (lagW3 3) = 0 ∧
    ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 1 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 2 then c else 0) ∨
     ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 3 then c else 0) ∧ d = 0))) ∨
  (g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = a ∧
    g (lagW3 0) = 0 ∧ g (lagW3 1) = 0 ∧ g (lagW3 2) = d ∧ g (lagW3 3) = 0 ∧
    ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 2 3 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 1 3 then c else 0) ∨
     ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 3 then c else 0) ∧ d = 0)))

/-- Item 4 of the deficient-gradient classification: one interior singleton (`p₁ = a` or `p₂ = a`). -/
def IsInteriorSingletonGrad (a c d : K) (g : Vertex 4 → K) : Prop :=
  (g (singV 0) = 0 ∧ g (singV 1) = a ∧ g (singV 2) = 0 ∧ g (singV 3) = 0 ∧
    (∀ k : Fin 4, g (lagW3 k) = 0) ∧ d = 0 ∧
    ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 1 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 1 2 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 1 3 then c else 0) ∨
     (g (pairV 0 1) = c ∧ g (pairV 0 2) = -c ∧ g (pairV 1 2) = c ∧
      g (pairV 0 3) = 0 ∧ g (pairV 1 3) = 0 ∧ g (pairV 2 3) = 0))) ∨
  (g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = a ∧ g (singV 3) = 0 ∧
    (∀ k : Fin 4, g (lagW3 k) = 0) ∧ d = 0 ∧
    ((∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 2 3 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 1 2 then c else 0) ∨
     (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 2 then c else 0) ∨
     (g (pairV 1 2) = c ∧ g (pairV 1 3) = -c ∧ g (pairV 2 3) = c ∧
      g (pairV 0 1) = 0 ∧ g (pairV 0 2) = 0 ∧ g (pairV 0 3) = 0)))

/-- The sparse deficient-gradient classification (items 2, 3, 4 of
`docs/conjectures/o1-one-step-deficient-gradient-classification.md`). -/
def IsSparseGrad (a c d : K) (g : Vertex 4 → K) : Prop :=
  g bot4V = 0 ∧ g top4V = 1 ∧
  (IsTwoSingletonGrad a c d g ∨
   IsEndpointSingletonGrad a c d g ∨
   IsInteriorSingletonGrad a c d g)

end SparseGradDefs

section CombinatorialHelpers

private def pairInit (a b : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (update (fun _ ↦ false) a true) b true, by revert a b; decide⟩

private def tripleInit (a b c : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (update (update (fun _ ↦ false) a true) b true) c true, by revert a b c; decide⟩

private theorem weightFin5_vertexComplement (w : Vertex 4) :
    weightFin5 (vertexComplement w) = (weightFin5 w).rev := by
  revert w; decide

private theorem weight_two_cases (v : Vertex 4) (hv : weight v = 2) :
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 ∨
    v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  revert v; decide

private theorem revVertex_pairV (a b : Fin 4) :
    revVertex (pairV a b) = pairV b.rev a.rev := by
  revert a b; decide

private theorem pairV_comm (a b : Fin 4) : pairV a b = pairV b a := by
  revert a b; decide

private theorem removeNth_revInitVertex (j : Fin 5) (M : Cube.InitialVertex 4) :
    (Fin.removeNth j.rev (revInitVertex M).val : Vertex 4) =
      revVertex (Fin.removeNth j M.val) := by
  rcases M with ⟨M, hM⟩
  revert j M; decide

private theorem revInitVertex_apply (M : Cube.InitialVertex 4) (j : Fin 5) :
    (revInitVertex M).val j.rev = M.val j := by
  simp [revInitVertex, revVertex]

private theorem sum_wt1 {R : Type*} [AddCommMonoid R] (f : Vertex 4 → R) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1), f v =
      f (singV 0) + f (singV 1) + f (singV 2) + f (singV 3) := by
  have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
      {singV 0, singV 1, singV 2, singV 3} := by
    ext v; revert v; decide
  rw [hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private theorem sum_wt2 {R : Type*} [AddCommMonoid R] (f : Vertex 4 → R) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2), f v =
      f (pairV 0 1) + f (pairV 0 2) + f (pairV 0 3) +
      f (pairV 1 2) + f (pairV 1 3) + f (pairV 2 3) := by
  have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
      {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by
    ext v; revert v; decide
  rw [hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private theorem sum_wt3 {R : Type*} [AddCommMonoid R] (f : Vertex 4 → R) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3), f v =
      f (lagW3 0) + f (lagW3 1) + f (lagW3 2) + f (lagW3 3) := by
  have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
      {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by
    ext v; revert v; decide
  rw [hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private theorem isTwoSingletonGrad_of_rev {K : Type*} [Field K] {a c d : K}
    {g : Vertex 4 → K} (h : IsTwoSingletonGrad a c d (g ∘ revVertex)) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨r, s, hrs, hr, hs, hsum, hother, hpair, htri, hd⟩ := h
  refine ⟨s.rev, r.rev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd⟩
  · exact (by decide : ∀ r s : Fin 4, r < s → s.rev < r.rev) r s hrs
  · simpa [Function.comp_def, revVertex_singV] using hs
  · simpa [Function.comp_def, revVertex_singV] using hr
  · simpa [Function.comp_def, revVertex_singV, add_comm] using hsum
  · intro k hks hkr
    have hk1 : k.rev ≠ r := fun he ↦ hkr (by rw [← he, Fin.rev_rev])
    have hk2 : k.rev ≠ s := fun he ↦ hks (by rw [← he, Fin.rev_rev])
    have h0 := hother k.rev hk1 hk2
    simpa [Function.comp_def, revVertex_singV] using h0
  · intro v hv
    have hv' : weight (revVertex v) = 2 := by rw [weight_revVertex]; exact hv
    have h0 := hpair (revVertex v) hv'
    simp only [Function.comp_def, revVertex_involutive] at h0
    have hiff : revVertex v = pairV r s ↔ v = pairV s.rev r.rev := by
      constructor
      · intro he; have := congrArg revVertex he
        rwa [revVertex_involutive, revVertex_pairV] at this
      · intro he; rw [he, revVertex_pairV, Fin.rev_rev, Fin.rev_rev, pairV_comm]
    simpa [hiff] using h0
  · intro k
    have h0 := htri k.rev
    simpa [Function.comp_def, revVertex_lagW3] using h0

private theorem isEndpointSingletonGrad_of_rev {K : Type*} [Field K] {a c d : K}
    {g : Vertex 4 → K} (h : IsEndpointSingletonGrad a c d (g ∘ revVertex)) :
    IsEndpointSingletonGrad a c d g := by
  have hr0 : (0 : Fin 4).rev = 3 := rfl
  have hr1 : (1 : Fin 4).rev = 2 := rfl
  have hr2 : (2 : Fin 4).rev = 1 := rfl
  have hr3 : (3 : Fin 4).rev = 0 := rfl
  have hp : ∀ (x y : Fin 4) (v : Vertex 4),
      (revVertex v = pairV x y) ↔ (v = pairV y.rev x.rev) := by
    intro x y v; constructor
    · intro he; have := congrArg revVertex he
      rwa [revVertex_involutive, revVertex_pairV] at this
    · intro he; rw [he, revVertex_pairV, Fin.rev_rev, Fin.rev_rev, pairV_comm]
  rcases h with ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hq⟩ |
                ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hq⟩
  · right
    simp only [Function.comp_def, revVertex_singV, revVertex_lagW3, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3 ht0 ht1 ht2 ht3
    refine ⟨hp3, hp2, hp1, hp0, ht3, ht2, ht1, ht0, ?_⟩
    rcases hq with hq | hq | ⟨hq, hd⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr1] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr2] using h0
    · right; right; refine ⟨fun v hv ↦ ?_, hd⟩
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr3] using h0
  · left
    simp only [Function.comp_def, revVertex_singV, revVertex_lagW3, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3 ht0 ht1 ht2 ht3
    refine ⟨hp3, hp2, hp1, hp0, ht3, ht2, ht1, ht0, ?_⟩
    rcases hq with hq | hq | ⟨hq, hd⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr2, hr3] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr3] using h0
    · right; right; refine ⟨fun v hv ↦ ?_, hd⟩
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr3] using h0

private theorem isInteriorSingletonGrad_of_rev {K : Type*} [Field K] {a c d : K}
    {g : Vertex 4 → K} (h : IsInteriorSingletonGrad a c d (g ∘ revVertex)) :
    IsInteriorSingletonGrad a c d g := by
  have hr0 : (0 : Fin 4).rev = 3 := rfl
  have hr1 : (1 : Fin 4).rev = 2 := rfl
  have hr2 : (2 : Fin 4).rev = 1 := rfl
  have hr3 : (3 : Fin 4).rev = 0 := rfl
  have hp : ∀ (x y : Fin 4) (v : Vertex 4),
      (revVertex v = pairV x y) ↔ (v = pairV y.rev x.rev) := by
    intro x y v; constructor
    · intro he; have := congrArg revVertex he
      rwa [revVertex_involutive, revVertex_pairV] at this
    · intro he; rw [he, revVertex_pairV, Fin.rev_rev, Fin.rev_rev, pairV_comm]
  rcases h with ⟨hp0, hp1, hp2, hp3, ht, hd, hq⟩ | ⟨hp0, hp1, hp2, hp3, ht, hd, hq⟩
  · right
    simp only [Function.comp_def, revVertex_singV, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3
    refine ⟨hp3, hp2, hp1, hp0, fun k ↦ by simpa [Function.comp_def, revVertex_lagW3] using ht k.rev, hd, ?_⟩
    rcases hq with hq | hq | hq | ⟨h1, h2, h3, h4, h5, h6⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr1] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr2] using h0
    · right; right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr3] using h0
    · right; right; right
      simp only [Function.comp_def, revVertex_pairV, hr0, hr1, hr2, hr3] at h1 h2 h3 h4 h5 h6
      exact ⟨h3, h2, h1, h6, h5, h4⟩
  · left
    simp only [Function.comp_def, revVertex_singV, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3
    refine ⟨hp3, hp2, hp1, hp0, fun k ↦ by simpa [Function.comp_def, revVertex_lagW3] using ht k.rev, hd, ?_⟩
    rcases hq with hq | hq | hq | ⟨h1, h2, h3, h4, h5, h6⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr2, hr3] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr2] using h0
    · right; right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr2] using h0
    · right; right; right
      simp only [Function.comp_def, revVertex_pairV, hr0, hr1, hr2, hr3] at h1 h2 h3 h4 h5 h6
      exact ⟨h3, h2, h1, h6, h5, h4⟩

end CombinatorialHelpers

section OrientationRefinement

/-- **Orientation refinement**: under constant lower gradient `g`, the vertex-complemented
quadric `complementPoly P` has constant lower gradient `g'_v = hK P (vertexComplement v)`. -/
theorem gE_complementPoly_eq_hK {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v)) :
    ∀ v : Vertex 4,
      gE (complementPoly P) a⁻¹ (b / a) (d / a) (c / a) v =
        toE (hK P (vertexComplement v)) := by
  intro v
  rw [gE, div_eq_iff (UE_ne_zero a⁻¹ (b / a) (d / a) (c / a))]
  rw [pderiv_complementPoly, complementPoly, eval₂_rename]
  set u : Vertex 4 := vertexComplement v
  set x' : Fin 5 → LayerField K := xE a⁻¹ (b / a) (d / a) (c / a)
  obtain ⟨hX0, hlin, hX1, hX2, hX3⟩ := constGrad_coeffs hQ h1 hg
  rw [eval₂_pderiv_of_isQuadric toE hQ]
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      Finset.biUnion (Finset.univ : Finset (Fin 5))
        (fun k ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k)) := by
    ext w; simp
  have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 5)),
      k₁ ≠ k₂ → Disjoint (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k₁))
        (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k₂)) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ hne (h1'.symm.trans h2')
  rw [hpart, Finset.sum_biUnion hdisj]
  simp only [Fin.sum_univ_five]
  have hk (k : Fin 5) :
      ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k),
        toE (quadCoeff P u w) * (lowerLayerE a⁻¹ (b / a) (d / a) (c / a) ∘ vertexComplement) w =
      toE (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k), quadCoeff P u w) *
        x' k.rev := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwk := (Finset.mem_filter.mp hw).2
    simp only [Function.comp_def, lowerLayerE, weightFin5_vertexComplement, hwk, x']
  rw [hk 0, hk 1, hk 2, hk 3, hk 4]
  have hf0 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 0) = {bot4V} := by
    ext w; simp [weightFin5_eq_zero_iff]
  have hf4 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 4) = {top4V} := by
    ext w; simp [weightFin5_eq_four_iff]
  rw [hf0, hf4, Finset.sum_singleton, Finset.sum_singleton,
    quadCoeff_symm P u bot4V, hX0 u, hlin u, hX1 u, hX2 u, hX3 u,
    quadCoeff_symm P u top4V]
  have hr0 : (0 : Fin 5).rev = 4 := rfl
  have hr1 : (1 : Fin 5).rev = 3 := rfl
  have hr2 : (2 : Fin 5).rev = 2 := rfl
  have hr3 : (3 : Fin 5).rev = 1 := rfl
  have hr4 : (4 : Fin 5).rev = 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4]
  have ha : a ≠ 0 := h1.1
  have hH1 : toE a⁻¹ * x' 1 + toE (d / a) * x' 2 + toE (c / a) * x' 3 + x' 4 + toE (b / a) = 0 :=
    oneStep_H1_lower a⁻¹ (b / a) (d / a) (c / a)
  have hU' : UE a⁻¹ (b / a) (d / a) (c / a) =
      x' 0 + toE d * x' 1 + toE c * x' 2 + toE a * x' 3 + toE b := by
    unfold UE
    have h1' : (d / a) / a⁻¹ = d := by field_simp [ha]
    have h2' : (c / a) / a⁻¹ = c := by field_simp [ha]
    have h3' : (a⁻¹)⁻¹ = a := inv_inv a
    have h4' : (b / a) / a⁻¹ = b := by field_simp [ha]
    rw [h1', h2', h3', h4']
  rw [hU']
  change toE (b / a * g u + b * hK P u) +
    (toE (g u) * x' 4 + toE (c / a * g u + a * hK P u) * x' 3 +
     toE (d / a * g u + c * hK P u) * x' 2 + toE (a⁻¹ * g u + d * hK P u) * x' 1 +
     toE (hK P u) * x' 0) =
    toE (hK P u) * (x' 0 + toE d * x' 1 + toE c * x' 2 + toE a * x' 3 + toE b)
  simp only [map_add, map_mul]
  linear_combination toE (g u) * hH1

end OrientationRefinement

section RankDeficiencyFromFactor

variable {K : Type*} [Field K]

/-- Existence of a nonzero left kernel vector for the `4 × 14` private block `W_i` (indexed over
`Fin 5` with `c i = 0`). -/
private def HasLeftKernel (g : Vertex 4 → K) (i : Fin 5) : Prop :=
  ∃ c : Fin 5 → K, c i = 0 ∧ c ≠ 0 ∧
    ∀ M : Cube.InitialVertex 4, M.val i = false →
      ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0

/-- Exact `K`-valued coefficient matrix of `UForm (toE ∘ g) i` on `{v ≠ top4V} × InitialVertex 4`. -/
private def uCoeff (g : Vertex 4 → K) (i : Fin 5)
    (v : {v : Vertex 4 // v ≠ top4V}) (M : Cube.InitialVertex 4) : K :=
  if h : weight (Fin.insertNth i true v.val : Vertex 5) < 4 then
    if M = ⟨Fin.insertNth i true v.val, h⟩ then 1 else 0
  else
    if M.val (missCoord (Fin.insertNth i true v.val)) = false then
      -g (Fin.removeNth (missCoord (Fin.insertNth i true v.val)) M.val)
    else 0

private theorem ZForm_eq_sum_init (g : Vertex 4 → K) (j : Fin 5) :
    ZForm (fun w ↦ toE (g w)) j =
      ∑ M : Cube.InitialVertex 4,
        C (toE (if M.val j = false then -g (Fin.removeNth j M.val) else 0)) * X M := by
  classical
  rw [ZForm, ← Finset.sum_neg_distrib]
  have hrhs : ∑ M : Cube.InitialVertex 4,
      C (toE (if M.val j = false then -g (Fin.removeNth j M.val) else 0)) * X M =
      ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
        -(C (toE (g (Fin.removeNth j M.val))) * X M) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs
    · rw [map_neg, map_neg]; ring
    · simp
  rw [hrhs]
  refine Finset.sum_bij
    (fun v _ ↦ ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun v₁ _ v₂ _ heq ↦ Subtype.ext (by
      have h' := congrArg Subtype.val heq
      have h'' := congrArg (Fin.removeNth j) h'
      simpa using h''))
    (fun M hM ↦ by
      have hMj := (Finset.mem_filter.mp hM).2
      refine ⟨⟨Fin.removeNth j M.val, removeNth_ne_top M j hMj⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
      rw [← hMj, Fin.insertNth_self_removeNth])
    (fun v _ ↦ by simp)

private theorem UForm_eq_sum_uCoeff (g : Vertex 4 → K) (i : Fin 5)
    (v : {v : Vertex 4 // v ≠ top4V}) :
    UForm (fun w ↦ toE (g w)) i v.val =
      ∑ M : Cube.InitialVertex 4, C (toE (uCoeff g i v M)) * X M := by
  unfold UForm uCoeff
  by_cases hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4
  · simp only [hw, dite_true]
    rw [Finset.sum_eq_single ⟨Fin.insertNth i true v.val, hw⟩]
    · simp
    · intro M _ hM; simp [hM]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hw, dite_false, v.property, ite_false]
    exact ZForm_eq_sum_init g (missCoord (Fin.insertNth i true v.val))

private theorem exists_rightInv_of_not_hasLeftKernel {g : Vertex 4 → K} {i : Fin 5}
    (hno : ¬ HasLeftKernel g i) :
    ∀ u : {v : Vertex 4 // v ≠ top4V},
      ∃ y : Cube.InitialVertex 4 → K,
        ∀ v : {v : Vertex 4 // v ≠ top4V},
          ∑ M : Cube.InitialVertex 4, uCoeff g i v M * y M = if v = u then 1 else 0 := by
  classical
  have hrow_indep : ∀ α : {v : Vertex 4 // v ≠ top4V} → K,
      (∀ M : Cube.InitialVertex 4, ∑ v : {v : Vertex 4 // v ≠ top4V}, α v * uCoeff g i v M = 0) →
      α = 0 := by
    intro α hα
    set c : Fin 5 → K := fun j ↦
      if j = i then 0 else -α ⟨lagW3 (ell i j), lagW3_ne_top4V _⟩
    have hc_zero : c = 0 := by
      by_contra hcnz
      apply hno
      refine ⟨c, by simp [c], hcnz, fun M hMi ↦ ?_⟩
      have hM := hα M
      have hsplit : (Finset.univ : Finset {v : Vertex 4 // v ≠ top4V}) =
          Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2) ∪
          Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have hle := Cube.CountingCompletion.weight_le v.val
        have hne : weight v.val ≠ 4 := fun h4 ↦
          v.property ((Cube.CountingCompletion.weight_eq_dimension v.val).mp h4)
        omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2))
          (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3)) := by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj] at hM
      have h1zero : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2),
          α v * uCoeff g i v M = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have hw := weight_insertNth_true_le_three (Finset.mem_filter.mp hv).2 i
        have hne : M ≠ ⟨Fin.insertNth i true v.val, hw⟩ := fun he ↦ by
          have := congrArg (fun x : Cube.InitialVertex 4 ↦ x.val i) he
          simp [hMi] at this
        simp [uCoeff, hw, hne]
      rw [h1zero, zero_add] at hM
      have hbij : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3),
          α v * uCoeff g i v M =
          ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [c, ite_true, zero_mul, zero_add]
        refine Finset.sum_bij (fun v _ ↦ i.succAbove (lagW3Idx v.val))
          (fun v _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i _, Finset.mem_univ _⟩)
          (fun v₁ hv₁ v₂ hv₂ heq ↦ Subtype.ext (by
            have hinj := Fin.succAbove_right_injective heq
            rw [← lagW3_lagW3Idx v₁.val (Finset.mem_filter.mp hv₁).2,
                ← lagW3_lagW3Idx v₂.val (Finset.mem_filter.mp hv₂).2, hinj]))
          (fun j hj ↦ by
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            refine ⟨⟨lagW3 (ell i j), lagW3_ne_top4V _⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_lagW3 _⟩, ?_⟩
            rw [lagW3Idx_lagW3, succAbove_ell i j hji])
          (fun v hv ↦ ?_)
        have hw3 := (Finset.mem_filter.mp hv).2
        have hnotlt : ¬ weight (Fin.insertNth i true v.val : Vertex 5) < 4 := by
          rw [weight_insertNth_true_lt4_iff]; omega
        have heq_v : lagW3 (lagW3Idx v.val) = v.val := lagW3_lagW3Idx v.val hw3
        have hmiss : missCoord (Fin.insertNth i true v.val : Vertex 5) = i.succAbove (lagW3Idx v.val) := by
          conv_lhs => rw [← heq_v]
          exact missCoord_insertNth_true_lagW3 i (lagW3Idx v.val)
        have hne_i : i.succAbove (lagW3Idx v.val) ≠ i := Fin.succAbove_ne i _
        have hv_sub : (⟨lagW3 (ell i (i.succAbove (lagW3Idx v.val))), lagW3_ne_top4V _⟩ :
            {v : Vertex 4 // v ≠ top4V}) = v := by
          apply Subtype.ext; dsimp only; rw [ell_succAbove, heq_v]
        simp only [uCoeff, hnotlt, dite_false, hmiss, hne_i, ite_false, hv_sub]
        split_ifs <;> ring
      rw [← hbij]
      exact hM
    have hα_w3 : ∀ k : Fin 4, α ⟨lagW3 k, lagW3_ne_top4V k⟩ = 0 := by
      intro k
      have hk := congrFun hc_zero (i.succAbove k)
      have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
      simp only [c, hne, ite_false, ell_succAbove, Pi.zero_apply, neg_eq_zero] at hk
      exact hk
    funext v
    have hle := Cube.CountingCompletion.weight_le v.val
    have hne4 : weight v.val ≠ 4 := fun h4 ↦
      v.property ((Cube.CountingCompletion.weight_eq_dimension v.val).mp h4)
    by_cases hw3 : weight v.val = 3
    · have hv_eq : v = ⟨lagW3 (lagW3Idx v.val), lagW3_ne_top4V _⟩ :=
        Subtype.ext (lagW3_lagW3Idx v.val hw3).symm
      rw [hv_eq]
      exact hα_w3 (lagW3Idx v.val)
    · have hw2 : weight v.val ≤ 2 := by omega
      have hlt : weight (Fin.insertNth i true v.val : Vertex 5) < 4 :=
        weight_insertNth_true_le_three hw2 i
      set M₀ : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v.val, hlt⟩
      have hM0 := hα M₀
      rw [Finset.sum_eq_single v] at hM0
      · simp [uCoeff, hlt, M₀] at hM0; exact hM0
      · intro w _ hwv
        by_cases hw3' : weight w.val = 3
        · have hw_eq : w = ⟨lagW3 (lagW3Idx w.val), lagW3_ne_top4V _⟩ :=
            Subtype.ext (lagW3_lagW3Idx w.val hw3').symm
          rw [hw_eq, hα_w3]; simp
        · have hle' := Cube.CountingCompletion.weight_le w.val
          have hne4' : weight w.val ≠ 4 := fun h4 ↦
            w.property ((Cube.CountingCompletion.weight_eq_dimension w.val).mp h4)
          have hlt' : weight (Fin.insertNth i true w.val : Vertex 5) < 4 :=
            weight_insertNth_true_le_three (by omega) i
          have hneM : M₀ ≠ ⟨Fin.insertNth i true w.val, hlt'⟩ := fun he ↦ by
            apply hwv; apply Subtype.ext
            have h1 := congrArg Subtype.val he
            have h2 := congrArg (Fin.removeNth i) h1
            simpa [M₀] using h2.symm
          simp [uCoeff, hlt', hneM]
      · intro hv; exact absurd (Finset.mem_univ v) hv
  set f : (Cube.InitialVertex 4 → K) →ₗ[K] ({v : Vertex 4 // v ≠ top4V} → K) :=
    Matrix.mulVecLin (uCoeff g i)
  have hsurj : LinearMap.range f = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hker⟩ := (LinearMap.range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    set α : {v : Vertex 4 // v ≠ top4V} → K := fun v ↦ φ (Pi.single v 1)
    have hα0 : α = 0 := by
      apply hrow_indep
      intro M
      have hmem : f (Pi.single M 1) ∈ LinearMap.range f := ⟨Pi.single M 1, rfl⟩
      have h0 : φ (f (Pi.single M 1)) = 0 := LinearMap.mem_ker.mp (hker hmem)
      have hvec : f (Pi.single M 1) = ∑ v : {v : Vertex 4 // v ≠ top4V},
          uCoeff g i v M • Pi.single v (1 : K) := by
        ext v
        change Matrix.mulVec (uCoeff g i) (Pi.single M 1) v =
          (∑ w : {v : Vertex 4 // v ≠ top4V}, uCoeff g i w M • Pi.single w (1 : K)) v
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [α, mul_comm] using h0
    apply hφ0
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ v : {v : Vertex 4 // v ≠ top4V}, x v • Pi.single v (1 : K) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    apply Finset.sum_eq_zero; intro v _
    have hαv := congrFun hα0 v
    simp [α] at hαv
    simp [hαv]
  intro u
  have hmem : Pi.single u (1 : K) ∈ LinearMap.range f := by rw [hsurj]; trivial
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y, fun v ↦ ?_⟩
  have hv : f y v = (Pi.single u (1 : K) : {v : Vertex 4 // v ≠ top4V} → K) v := congrFun hy v
  change Matrix.mulVec (uCoeff g i) y v = _ at hv
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hv
  simpa [eq_comm] using hv

private theorem eval₂_C_comp_X {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial σ R) :
    eval₂ (C.comp f) X p = MvPolynomial.map f p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p w ih => simp only [eval₂_mul, map_mul, eval₂_X, map_X, ih]

private theorem eval₂Hom_map_eq {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : σ → MvPolynomial σ S) (p : MvPolynomial σ R) :
    eval₂Hom C g (MvPolynomial.map f p) = eval₂ (C.comp f) g p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p w ih => simp only [map_mul, eval₂_mul, map_X, eval₂Hom_X', eval₂_X, ih]

private theorem map_eval₂Hom_eq {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : σ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    MvPolynomial.map f (eval₂Hom C g p) =
      eval₂Hom C (fun v ↦ MvPolynomial.map f (g v)) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih => simp only [map_mul, map_X, eval₂Hom_X', ih]

/-- If `MvPolynomial.map toE P` is divisible by `MvPolynomial.map toE (pderiv top4V P)` over
`LayerField K`, then `P` factors nontrivially over `K` as `pderiv bot4V P * pderiv top4V P`,
contradicting `Irreducible P`. -/
private theorem not_irreducible_of_map_pderiv_top_dvd {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hIrr : Irreducible P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d)
    {Q' : MvPolynomial (Vertex 4) (LayerField K)}
    (hP_facE : MvPolynomial.map toE P = MvPolynomial.map toE (pderiv top4V P) * Q') : False := by
  classical
  set A₀ : MvPolynomial (Vertex 4) K :=
    C (b / a) + ∑ v ∈ Finset.univ.erase bot4V, C (hK P v) * X v
  have hA_split : pderiv top4V P = X bot4V + A₀ := by
    rw [pderiv_top_eq_A_poly hQ h1, A_poly, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V),
      hK_bot hQ h1]
    simp only [map_one, one_mul, A₀]; ring
  set θ : MvPolynomial (Vertex 4) K →+* MvPolynomial (Vertex 4) K :=
    eval₂Hom C (update X bot4V (-A₀))
  have hθA₀ : θ A₀ = A₀ := by
    have hdef : A₀ = C (b / a) + ∑ v ∈ Finset.univ.erase bot4V, C (hK P v) * X v := rfl
    conv_lhs => rw [hdef]
    conv_rhs => rw [hdef]
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) (by simp [θ]) (Finset.sum_congr rfl fun v hv ↦ ?_)
    rw [map_mul, show θ (C (hK P v)) = C (hK P v) by simp [θ],
      show θ (X v) = update X bot4V (-A₀) v by simp [θ],
      update_of_ne (Finset.ne_of_mem_erase hv)]
  have hθA : θ (pderiv top4V P) = 0 := by
    rw [hA_split, map_add, hθA₀]
    simp [θ]
  set θE : MvPolynomial (Vertex 4) (LayerField K) →+* MvPolynomial (Vertex 4) (LayerField K) :=
    eval₂Hom C (update X bot4V (-MvPolynomial.map toE A₀))
  have hmap_θ : ∀ R : MvPolynomial (Vertex 4) K,
      MvPolynomial.map toE (θ R) = θE (MvPolynomial.map toE R) := by
    intro R
    rw [map_eval₂Hom_eq toE (update X bot4V (-A₀)) R]
    have hfun : (fun v ↦ MvPolynomial.map toE (update X bot4V (-A₀) v)) =
        update X bot4V (-MvPolynomial.map toE A₀) := by
      funext v; by_cases hv : v = bot4V
      · subst hv; simp
      · simp [hv]
    rw [hfun]
  have hθP_E : MvPolynomial.map toE (θ P) = 0 := by
    rw [hmap_θ P, hP_facE, map_mul, ← hmap_θ (pderiv top4V P), hθA, map_zero, zero_mul]
  have hθP : θ P = 0 :=
    MvPolynomial.map_injective toE toE_injective (by simpa using hθP_E)
  -- Multiaffine expansion in `X bot4V`: `P = P₀ + pderiv bot4V P * X bot4V`
  set P₀ : MvPolynomial (Vertex 4) K := eval₂ C (update X bot4V 0) P
  have hP_exp : P = P₀ + pderiv bot4V P * X bot4V := by
    have hm := eval₂_add_of_isQuadric (C : K →+* MvPolynomial (Vertex 4) K) hQ
      (update X bot4V 0) (update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V))
    have hsum_arg : update (X : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V 0 +
        update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) = X := by
      funext v; by_cases hv : v = bot4V <;> simp [hv]
    rw [hsum_arg, eval₂_eta] at hm
    have hs1 : ∑ v : Vertex 4,
        eval₂ C (update X bot4V 0) (pderiv v P) * update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) v =
        pderiv bot4V P * X bot4V := by
      rw [Finset.sum_eq_single bot4V]
      · rw [update_self]
        refine congrArg (· * X bot4V) ?_
        rw [pderiv_eq_of_isQuadric hQ bot4V, eval₂_add, eval₂_C, eval₂_sum]
        refine congrArg (C (linCoeff P bot4V) + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
        rw [eval₂_mul, eval₂_C, eval₂_X]
        by_cases hw : w = bot4V
        · subst hw; simp [quadCoeff_self]
        · simp [hw]
      · intro v _ hv; simp [hv]
      · intro hb; exact absurd (Finset.mem_univ bot4V) hb
    have hs2 : ∑ u : Vertex 4,
        ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff P u v) * update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) u *
            update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) v = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v hv
      have huv : u ≠ v := fun h ↦ by subst h; simp at hv
      by_cases hu : u = bot4V
      · subst hu; simp [Ne.symm huv]
      · simp [hu]
    rw [hs1, hs2, add_zero] at hm
    exact hm
  have hθP₀ : θ P₀ = P₀ := by
    have hfix : ∀ R : MvPolynomial (Vertex 4) K,
        θ (eval₂ C (update X bot4V 0) R) = eval₂ C (update X bot4V 0) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C k => simp [θ]
      | add p q hp hq => simp [hp, hq]
      | mul_X p w ih =>
        simp only [eval₂_mul, map_mul, eval₂_X, ih]
        refine congrArg (eval₂ C (update X bot4V 0) p * ·) ?_
        by_cases hw : w = bot4V <;> simp [θ, hw]
    exact hfix P
  have hθP₁ : θ (pderiv bot4V P) = pderiv bot4V P := by
    rw [pderiv_eq_of_isQuadric hQ bot4V, map_add, map_sum]
    refine congrArg₂ (· + ·) (by simp [θ]) (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [map_mul, show θ (C (quadCoeff P bot4V w)) = C (quadCoeff P bot4V w) by simp [θ],
      show θ (X w) = update X bot4V (-A₀) w by simp [θ]]
    by_cases hw : w = bot4V
    · subst hw; simp [quadCoeff_self]
    · simp [hw]
  have hP₀_eq : P₀ = pderiv bot4V P * A₀ := by
    have h0 := congrArg θ hP_exp
    rw [hθP, map_add, map_mul, hθP₀, hθP₁] at h0
    simp only [θ, eval₂Hom_X', update_self] at h0
    linear_combination -h0
  have hP_facK : P = pderiv bot4V P * pderiv top4V P := by
    calc P = P₀ + pderiv bot4V P * X bot4V := hP_exp
      _ = pderiv bot4V P * A₀ + pderiv bot4V P * X bot4V := by rw [hP₀_eq]
      _ = pderiv bot4V P * (X bot4V + A₀) := by ring
      _ = pderiv bot4V P * pderiv top4V P := by rw [← hA_split]
  have hnot_unit_top : ¬ IsUnit (pderiv top4V P) := by
    intro hu
    have hcoeff : (pderiv top4V P).coeff (Finsupp.single bot4V 1) = 0 :=
      ((MvPolynomial.isUnit_iff.mp hu).2 (Finsupp.single bot4V 1)
        (Finsupp.single_ne_zero.mpr one_ne_zero)).eq_zero
    rw [pderiv_eq_of_isQuadric hQ top4V, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, zero_add, coeff_sum,
      Finset.sum_eq_single bot4V] at hcoeff
    · simp only [coeff_C_mul, coeff_X, ite_true, mul_one] at hcoeff
      exact one_ne_zero (by rw [← hK_bot hQ h1, hK, ← hcoeff])
    · intro w _ hwb
      rw [coeff_C_mul, coeff_X, ite_eq_right]
      · simp
      · intro he
        have h1' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m bot4V) he
        simp [hwb] at h1'
    · intro hb; exact absurd (Finset.mem_univ bot4V) hb
  have hnot_unit_bot : ¬ IsUnit (pderiv bot4V P) := by
    intro hu
    have hcoeff : (pderiv bot4V P).coeff (Finsupp.single top4V 1) = 0 :=
      ((MvPolynomial.isUnit_iff.mp hu).2 (Finsupp.single top4V 1)
        (Finsupp.single_ne_zero.mpr one_ne_zero)).eq_zero
    rw [pderiv_eq_of_isQuadric hQ bot4V, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, zero_add, coeff_sum,
      Finset.sum_eq_single top4V] at hcoeff
    · simp only [coeff_C_mul, coeff_X, ite_true, mul_one] at hcoeff
      exact one_ne_zero (by rw [← hK_bot hQ h1, hK, quadCoeff_symm, ← hcoeff])
    · intro w _ hwt
      rw [coeff_C_mul, coeff_X, ite_eq_right]
      · simp
      · intro he
        have h1' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m top4V) he
        simp [hwt] at h1'
    · intro ht; exact absurd (Finset.mem_univ top4V) ht
  rcases hIrr.isUnit_or_isUnit hP_facK with h1' | h2'
  · exact hnot_unit_bot h1'
  · exact hnot_unit_top h2'

/-- Polynomial-level divisor obstruction: if `QOneStep i = LOneStep i * F` for an irreducible
one-step quadric `P` with constant gradient `g`, then every `4 × 14` private block `W_i` has a
nonzero left kernel vector over `K`. -/
private theorem hasLeftKernel_of_factor {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hIrr : Irreducible P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v))
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i : Fin 5, QOneStep P a b c d i =
      LOneStep P a b c d i * ∑ M : Cube.InitialVertex 4, C (f M) * X M)
    (i : Fin 5) :
    HasLeftKernel g i := by
  classical
  by_contra hno
  choose y hy using exists_rightInv_of_not_hasLeftKernel hno
  set ψ : DevRing K →+* MvPolynomial (Vertex 4) (LayerField K) :=
    eval₂Hom C (fun M ↦ ∑ u : {v : Vertex 4 // v ≠ top4V}, C (toE (y u M)) * X u.val)
  have hψU : ∀ v : {v : Vertex 4 // v ≠ top4V},
      ψ (UForm (gE P a b c d) i v.val) = X v.val := by
    intro v
    have hge : gE P a b c d = fun w ↦ toE (g w) := funext hg
    rw [hge, UForm_eq_sum_uCoeff]
    simp only [ψ, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : {v : Vertex 4 // v ≠ top4V},
        ∑ M : Cube.InitialVertex 4, C (toE (uCoeff g i v M)) * (C (toE (y u M)) * X u.val) =
          C (toE (if v = u then (1 : K) else 0)) * X u.val := by
      intro u
      have hterm : ∀ M : Cube.InitialVertex 4,
          C (toE (uCoeff g i v M)) * (C (toE (y u M)) * X u.val) =
            C (toE (uCoeff g i v M * y u M)) * X u.val := fun M ↦ by
        rw [map_mul, map_mul, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← map_sum, ← map_sum, hy u v]
    simp_rw [hinner]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Ne.symm huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hψL : ψ (LOneStep P a b c d i) = MvPolynomial.map toE (Ahat_poly P) := by
    rw [LOneStep, LForm, Ahat_poly, map_sum, map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    simp only [hK_top, map_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun v _ ↦ v.val)
      (fun v _ ↦ Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ ?_)
    rw [map_mul, hψU v, map_mul, map_C, map_X]
    simp [ψ]
  have hψQ : ψ (QOneStep P a b c d i) = MvPolynomial.map toE (Q_poly P) := by
    rw [QOneStep, Q_poly, map_sum, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [eval₂_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_mul,
      hψU ⟨u, hut⟩, hψU ⟨v, hvt⟩, map_C, map_X]
    simp [ψ]
  set G : MvPolynomial (Vertex 4) (LayerField K) :=
    ψ (∑ M : Cube.InitialVertex 4, C (f M) * X M)
  have hQ_fac : MvPolynomial.map toE (Q_poly P) = MvPolynomial.map toE (Ahat_poly P) * G := by
    have h := congrArg ψ (hQF i)
    rw [map_mul, hψQ, hψL] at h
    exact h
  set y₀ : Vertex 4 → LayerField K := upperLayerE a b c d (τE a b c d)
  set V : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K) := fun v ↦ X v - C (y₀ v)
  set W : MvPolynomial (Vertex 4) (LayerField K) := X top4V - C (τE a b c d)
  have htr := eval₂_translated_of_constGrad (f := (C : LayerField K →+* MvPolynomial (Vertex 4) (LayerField K)))
    hQ h1 hg V W
  have harg : update (fun v ↦ C (y₀ v) + V v) top4V (C (τE a b c d) + W) =
      (X : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K)) := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [W]
    · simp [hv, V]
  rw [harg, eval₂_C_comp_X toE P] at htr
  have hAhat_tr : eval₂ (C.comp toE) (update V top4V 0) (Ahat_poly P) =
      MvPolynomial.map toE (pderiv top4V P) := by
    rw [pderiv_top_eq_A_poly hQ h1, A_poly, Ahat_poly]
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_add, map_sum,
      map_mul, map_C, map_X]
    have htop0 := eval₂_upperLayerE_pderiv_top h1 (τE a b c d)
    rw [pderiv_top_eq_A_poly hQ h1, A_poly] at htop0
    simp only [eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X] at htop0
    have hsum_y0 : ∑ v : Vertex 4, toE (hK P v) * y₀ v = -toE (b / a) := by
      linear_combination htop0
    have hsub : ∑ v : Vertex 4, C (toE (hK P v)) * update V top4V 0 v =
        (∑ v : Vertex 4, C (toE (hK P v)) * X v) - C (∑ v : Vertex 4, toE (hK P v) * y₀ v) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v = top4V
      · subst hv; simp [hK_top]
      · simp [hv, V, mul_sub, map_mul]
    rw [hsub, hsum_y0, map_neg, sub_neg_eq_add, add_comm]
  set σ : MvPolynomial (Vertex 4) (LayerField K) →+* MvPolynomial (Vertex 4) (LayerField K) :=
    eval₂Hom C (update V top4V 0)
  have hσ_map : ∀ R : MvPolynomial (Vertex 4) K,
      σ (MvPolynomial.map toE R) = eval₂ (C.comp toE) (update V top4V 0) R :=
    fun R ↦ eval₂Hom_map_eq toE (update V top4V 0) R
  have hQ_tr : eval₂ (C.comp toE) (update V top4V 0) (Q_poly P) =
      MvPolynomial.map toE (pderiv top4V P) * σ G := by
    rw [← hσ_map, hQ_fac, map_mul, hσ_map, hAhat_tr]
  have hP_facE : MvPolynomial.map toE P = MvPolynomial.map toE (pderiv top4V P) * (W + σ G) := by
    rw [htr, hAhat_tr, hQ_tr]; ring
  exact not_irreducible_of_map_pderiv_top_dvd hQ hIrr h1 hP_facE

end RankDeficiencyFromFactor

section KernelToolkit

variable {K : Type*} [Field K]

/-- Reversal symmetry preserves `HasLeftKernel` across all five faces. -/
private theorem hasLeftKernel_rev {g : Vertex 4 → K} (h : ∀ i : Fin 5, HasLeftKernel g i) :
    ∀ i : Fin 5, HasLeftKernel (g ∘ revVertex) i := by
  intro i
  obtain ⟨c, hci, hcnz, hceq⟩ := h i.rev
  refine ⟨fun j ↦ c j.rev, by simpa using hci, ?_, fun M hMi ↦ ?_⟩
  · intro h0; apply hcnz; funext j
    have := congrFun h0 j.rev
    simpa using this
  · have hM' : (revInitVertex M).val i.rev = false := by
      rw [revInitVertex_apply]; exact hMi
    have hsum := hceq (revInitVertex M) hM'
    refine Eq.trans ?_ hsum
    refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ he ↦ Fin.rev_injective he) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
      (fun j _ ↦ ?_)
    rw [revInitVertex_apply, removeNth_revInitVertex]
    rfl

/-- Any `4 × 4` minor of the private block `W_i` vanishes under `HasLeftKernel g i`. -/
private theorem det_four_eq_zero_of_hasLeftKernel {g : Vertex 4 → K} {i : Fin 5}
    (h : HasLeftKernel g i) (M : Fin 4 → Cube.InitialVertex 4)
    (hM : ∀ b : Fin 4, (M b).val i = false) :
    (Matrix.of fun a b : Fin 4 ↦
      if (M b).val (i.succAbove a) = false then
        g (Fin.removeNth (i.succAbove a) (M b).val)
      else 0).det = 0 := by
  obtain ⟨c, hci, hcnz, hceq⟩ := h
  set A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun a b ↦
    if (M b).val (i.succAbove a) = false then
      g (Fin.removeNth (i.succAbove a) (M b).val)
    else 0
  set v : Fin 4 → K := fun a ↦ c (i.succAbove a)
  have hvnz : v ≠ 0 := by
    intro hv0; apply hcnz; funext j
    by_cases hji : j = i
    · subst hji; exact hci
    · have := congrFun hv0 (ell i j)
      simpa [v, succAbove_ell i j hji] using this
  have hvA : Matrix.vecMul v A = 0 := by
    funext b
    have hb := hceq (M b) (hM b)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_mul, zero_add] at hb
    refine Eq.trans ?_ hb
    simp only [Matrix.vecMul, dotProduct, A, v, Matrix.of_apply]
    refine Finset.sum_bij (fun a _ ↦ i.succAbove a)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i a, Finset.mem_univ _⟩)
      (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
      (fun j hj ↦ ⟨ell i j, Finset.mem_univ _, succAbove_ell i j (Finset.ne_of_mem_erase hj)⟩)
      (fun _ _ ↦ rfl)
  have hmul : A.det • v = 0 := by
    calc A.det • v = Matrix.vecMul v (A.det • (1 : Matrix (Fin 4) (Fin 4) K)) := by
          simp [Matrix.vecMul_smul, Matrix.vecMul_one]
      _ = Matrix.vecMul v (A * A.adjugate) := by rw [Matrix.mul_adjugate]
      _ = Matrix.vecMul (Matrix.vecMul v A) A.adjugate := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvA, Matrix.zero_vecMul]
  exact (smul_eq_zero.mp hmul).resolve_right hvnz

private theorem removeNth_singInit_eq' (j k : Fin 5) (hjk : j ≠ k) :
    (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) := by
  revert j k; decide

private theorem weight_ne_pair (i j : Fin 5) (hji : j ≠ i) :
    weight (fun m : Fin 5 ↦ m != i && m != j) < 4 := by
  revert i j; decide

private theorem removeNth_ne_pair (i j : Fin 5) (hji : j ≠ i) :
    (Fin.removeNth j (fun m : Fin 5 ↦ m != i && m != j) : Vertex 4) = lagW3 (ell j i) := by
  revert i j; decide

private theorem ell_zero_right (j : Fin 5) (hj : j ≠ 0) : ell j 0 = 0 := by
  revert j; decide

private theorem ell_four_right (j : Fin 5) (hj : j ≠ 4) : ell j 4 = 3 := by
  revert j; decide

/-- Kernel equation at a singleton column `singInit k` (`k ≠ i`): `∑ j, c j * C_{j,k} = 0`. -/
private theorem kernel_sing_eq {g : Vertex 4 → K} {i : Fin 5} {c : Fin 5 → K}
    (hci : c i = 0)
    (hceq : ∀ M : Cube.InitialVertex 4, M.val i = false →
      ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0)
    (k : Fin 5) (hki : k ≠ i) :
    ∑ j : Fin 5, c j * zeroDiagMat (fun n ↦ g (singV n)) j k = 0 := by
  have _ := hci
  have hMi : (singInit k).val i = false := by simp [singInit, hki.symm]
  have h := hceq (singInit k) hMi
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [singInit, zeroDiagMat]
  · have hrem : (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) :=
      removeNth_singInit_eq' j k hjk
    have hf : (singInit k).val j = false := by simp [singInit, hjk]
    simp [zeroDiagMat, hjk, hf, hrem]

/-- Private triple constraints: `t₀ = t₃ = 0`, `t₁ ≠ 0 → p₁ = p₂ = p₃ = 0`, `t₂ ≠ 0 → p₀ = p₁ = p₂ = 0`. -/
private theorem triples_of_hasLeftKernel {g : Vertex 4 → K}
    (h : ∀ i : Fin 5, HasLeftKernel g i) :
    g (lagW3 0) = 0 ∧ g (lagW3 3) = 0 ∧
    (g (lagW3 1) ≠ 0 → g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0) ∧
    (g (lagW3 2) ≠ 0 → g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = 0) := by
  have htriple : ∀ (i : Fin 5) (c : Fin 5 → K), c i = 0 →
      (∀ M : Cube.InitialVertex 4, M.val i = false →
        ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0) →
      ∀ j : Fin 5, j ≠ i → c j * g (lagW3 (ell j i)) = 0 := by
    intro i c hci hceq j hji
    set M : Cube.InitialVertex 4 := ⟨fun m ↦ m != i && m != j, weight_ne_pair i j hji⟩
    have hMi : M.val i = false := by simp [M]
    have hsum := hceq M hMi
    rw [Finset.sum_eq_single j] at hsum
    · have hMj : M.val j = false := by simp [M]
      have hrem : (Fin.removeNth j M.val : Vertex 4) = lagW3 (ell j i) :=
        removeNth_ne_pair i j hji
      simpa [hMj, hrem] using hsum
    · intro m _ hmj
      by_cases hmi : m = i
      · subst hmi; simp [hci]
      · have hMt : M.val m = true := by simp [M, hmi, hmj]
        simp [hMt]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have ht0 : g (lagW3 0) = 0 := by
    obtain ⟨c, hc0, hcnz, hceq⟩ := h 0
    have hne : ∃ j : Fin 5, j ≠ 0 ∧ c j ≠ 0 := by
      by_contra hall; push Not at hall; apply hcnz; funext j
      by_cases hj : j = 0
      · subst hj; exact hc0
      · exact hall j hj
    obtain ⟨j, hj0, hcj⟩ := hne
    have hprod := htriple 0 c hc0 hceq j hj0
    rw [ell_zero_right j hj0] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hcj
  have ht3 : g (lagW3 3) = 0 := by
    obtain ⟨c, hc4, hcnz, hceq⟩ := h 4
    have hne : ∃ j : Fin 5, j ≠ 4 ∧ c j ≠ 0 := by
      by_contra hall; push Not at hall; apply hcnz; funext j
      by_cases hj : j = 4
      · subst hj; exact hc4
      · exact hall j hj
    obtain ⟨j, hj4, hcj⟩ := hne
    have hprod := htriple 4 c hc4 hceq j hj4
    rw [ell_four_right j hj4] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hcj
  have ht1 : g (lagW3 1) ≠ 0 → g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0 := by
    intro ht1nz
    obtain ⟨c, hc1, hcnz, hceq⟩ := h 1
    have hc2 : c 2 = 0 := by
      have hp := htriple 1 c hc1 hceq 2 (by decide)
      have hell : ell 2 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc3 : c 3 = 0 := by
      have hp := htriple 1 c hc1 hceq 3 (by decide)
      have hell : ell 3 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc4 : c 4 = 0 := by
      have hp := htriple 1 c hc1 hceq 4 (by decide)
      have hell : ell 4 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc0 : c 0 ≠ 0 := by
      intro h0; apply hcnz; funext j; fin_cases j <;> assumption
    have hs2 := kernel_sing_eq hc1 hceq 2 (by decide)
    have hs3 := kernel_sing_eq hc1 hceq 3 (by decide)
    have hs4 := kernel_sing_eq hc1 hceq 4 (by decide)
    simp only [Fin.sum_univ_five, hc1, hc2, hc3, hc4, zero_mul, add_zero, zeroDiagMat] at hs2 hs3 hs4
    have he2 : ell 0 2 = 1 := by decide
    have he3 : ell 0 3 = 2 := by decide
    have he4 : ell 0 4 = 3 := by decide
    simp only [Fin.reduceEq, ite_false, he2, he3, he4] at hs2 hs3 hs4
    exact ⟨(mul_eq_zero.mp hs2).resolve_left hc0,
           (mul_eq_zero.mp hs3).resolve_left hc0,
           (mul_eq_zero.mp hs4).resolve_left hc0⟩
  have ht2 : g (lagW3 2) ≠ 0 → g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = 0 := by
    intro ht2nz
    obtain ⟨c, hc3, hcnz, hceq⟩ := h 3
    have hc0 : c 0 = 0 := by
      have hp := htriple 3 c hc3 hceq 0 (by decide)
      have hell : ell 0 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc1 : c 1 = 0 := by
      have hp := htriple 3 c hc3 hceq 1 (by decide)
      have hell : ell 1 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc2 : c 2 = 0 := by
      have hp := htriple 3 c hc3 hceq 2 (by decide)
      have hell : ell 2 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc4 : c 4 ≠ 0 := by
      intro h4; apply hcnz; funext j; fin_cases j <;> assumption
    have hs0 := kernel_sing_eq hc3 hceq 0 (by decide)
    have hs1 := kernel_sing_eq hc3 hceq 1 (by decide)
    have hs2 := kernel_sing_eq hc3 hceq 2 (by decide)
    simp only [Fin.sum_univ_five, hc0, hc1, hc2, hc3, zero_mul, add_zero, zero_add, zeroDiagMat] at hs0 hs1 hs2
    have he0 : ell 4 0 = 0 := by decide
    have he1 : ell 4 1 = 1 := by decide
    have he2 : ell 4 2 = 2 := by decide
    simp only [Fin.reduceEq, ite_false, he0, he1, he2] at hs0 hs1 hs2
    exact ⟨(mul_eq_zero.mp hs0).resolve_left hc4,
           (mul_eq_zero.mp hs1).resolve_left hc4,
           (mul_eq_zero.mp hs2).resolve_left hc4⟩
  exact ⟨ht0, ht3, ht1, ht2⟩

end KernelToolkit

section NonzeroSingletonsExclusion

variable {K : Type*} [Field K]

private theorem zeroDiagMat_mul_eq_one (u v : Fin 4 → K)
    (huv : ∀ n : Fin 4, u n * v n = 1)
    (hdiag : ∀ k : Fin 5, (zeroDiagMat u * zeroDiagMat v) k k = 1) :
    zeroDiagMat u * zeroDiagMat v = 1 := by
  have hrow : ∀ (n : Fin 4) (k : Fin 5),
      singletonBlock u v n.castSucc k = singletonBlock u v n.succ k := fun n k ↦ by
    have h := singletonBlock_row_sub u v n k
    rw [huv n, sub_self, zero_mul] at h
    exact sub_eq_zero.mp h
  have hconst : ∀ (i j k : Fin 5), singletonBlock u v i k = singletonBlock u v j k := by
    have h0 : ∀ (i k : Fin 5), singletonBlock u v i k = singletonBlock u v 0 k := by
      intro i k
      fin_cases i
      · rfl
      · exact (hrow 0 k).symm
      · exact (hrow 1 k).symm.trans (hrow 0 k).symm
      · exact (hrow 2 k).symm.trans ((hrow 1 k).symm.trans (hrow 0 k).symm)
      · exact (hrow 3 k).symm.trans ((hrow 2 k).symm.trans ((hrow 1 k).symm.trans (hrow 0 k).symm))
    intro i j k; rw [h0 i k, h0 j k]
  have hzero : singletonBlock u v = 0 := by
    ext i k
    rw [hconst i k k, Matrix.zero_apply]
    simp [singletonBlock, hdiag k]
  exact (sub_eq_zero.mp (hzero : (1 : Matrix (Fin 5) (Fin 5) K) - zeroDiagMat u * zeroDiagMat v = 0)).symm

private theorem zeroDiagMat_zeta_inv {a ζ : K} (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) *
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹) = 1 ∧
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹) *
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) = 1 := by
  set p : Fin 4 → K := fun n ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a
  set r : Fin 4 → K := fun n ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hpr : ∀ n : Fin 4, p n * r n = 1 := fun n ↦ by
    fin_cases n <;> simp only [p, r] <;> field_simp [ha]
    · linear_combination (ζ - 1) * hζ
    · linear_combination (ζ - 1) * hζ
  have hrp : ∀ n : Fin 4, r n * p n = 1 := fun n ↦ by rw [mul_comm]; exact hpr n
  constructor
  · refine zeroDiagMat_mul_eq_one p r hpr (fun k ↦ ?_)
    fin_cases k
    · change (zeroDiagMat p * zeroDiagMat r) 0 0 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, zero_add, show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide,
        show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide, p, r]
      field_simp [ha]; linear_combination hζ
    · change (zeroDiagMat p * zeroDiagMat r) 1 1 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide,
        show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide, p, r]
      field_simp [ha]; linear_combination ζ ^ 2 * hζ
    · change (zeroDiagMat p * zeroDiagMat r) 2 2 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide,
        show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide, p, r]
      field_simp [ha]; linear_combination (2 * ζ - 1) * hζ
    · change (zeroDiagMat p * zeroDiagMat r) 3 3 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide,
        show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide,
        show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide, p, r]
      field_simp [ha]; linear_combination ζ * hζ
    · change (zeroDiagMat p * zeroDiagMat r) 4 4 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show ell 0 4 = 3 by decide, show ell 1 4 = 3 by decide,
        show ell 2 4 = 3 by decide, show ell 3 4 = 3 by decide, p, r]
      field_simp [ha]; linear_combination hζ
  · refine zeroDiagMat_mul_eq_one r p hrp (fun k ↦ ?_)
    fin_cases k
    · change (zeroDiagMat r * zeroDiagMat p) 0 0 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, zero_add, show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide,
        show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide, p, r]
      field_simp [ha]; linear_combination hζ
    · change (zeroDiagMat r * zeroDiagMat p) 1 1 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide,
        show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide, p, r]
      field_simp [ha]; linear_combination ζ * hζ
    · change (zeroDiagMat r * zeroDiagMat p) 2 2 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide,
        show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide, p, r]
      field_simp [ha]; linear_combination (2 * ζ - 1) * hζ
    · change (zeroDiagMat r * zeroDiagMat p) 3 3 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide,
        show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide,
        show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide, p, r]
      field_simp [ha]; linear_combination ζ ^ 2 * hζ
    · change (zeroDiagMat r * zeroDiagMat p) 4 4 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
        mul_zero, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show ell 0 4 = 3 by decide, show ell 1 4 = 3 by decide,
        show ell 2 4 = 3 by decide, show ell 3 4 = 3 by decide, p, r]
      field_simp [ha]; linear_combination hζ

/-- Item 1 classification: if all four singletons are nonzero and all five `W_i` have left kernels,
then `p = a * (1, ζ, ζ², 1)` with `ζ² + ζ + 1 = 0`, and all weight-2 and weight-3 entries vanish. -/
private theorem four_nonzero_singletons_class {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hsum : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) ≠ 0) :
    ∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
      g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a ∧
      (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
      (∀ k : Fin 4, g (lagW3 k) = 0) := by
  set p0 := g (singV 0)
  set p1 := g (singV 1)
  set p2 := g (singV 2)
  set p3 := g (singV 3)
  set Cmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat (fun n ↦ g (singV n))
  -- Explicit solutions `Matrix.mulVec Cmat x_k = Pi.single k 1` for all `k : Fin 5`
  set x0 : Fin 5 → K := fun j ↦ match j with | 0 => a⁻¹ - p0⁻¹ | _ => a⁻¹
  set x1 : Fin 5 → K := fun j ↦ match j with
    | 0 => p0⁻¹ - (p1 + p2 + p3) / (a * p1)
    | 1 => -(p1 + p2 + p3) / (a * p1)
    | _ => p0 / (a * p1)
  set x2 : Fin 5 → K := fun j ↦ match j with
    | 0 => (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a
    | 1 => (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a
    | 2 => -(p0 / p1 + (p2 + p3) / p2) / a
    | _ => (-p0 / p1 + (p0 + p1) / p2) / a
  set x3 : Fin 5 → K := fun j ↦ match j with
    | 3 => -(p0 + p1 + p2) / (a * p2)
    | 4 => p3⁻¹ - (p0 + p1 + p2) / (a * p2)
    | _ => p3 / (a * p2)
  set x4 : Fin 5 → K := fun j ↦ match j with | 4 => a⁻¹ - p3⁻¹ | _ => a⁻¹
  have hrow_diff : ∀ (x : Fin 5 → K) (n : Fin 4),
      Matrix.mulVec Cmat x n.castSucc - Matrix.mulVec Cmat x n.succ =
        g (singV n) * (x n.succ - x n.castSucc) := by
    intro x n
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin 5, Cmat n.castSucc k * x k - Cmat n.succ k * x k =
        (zeroDiagMat (fun m ↦ g (singV m)) n.castSucc k -
         zeroDiagMat (fun m ↦ g (singV m)) n.succ k) * x k := fun k ↦ by
      dsimp only [Cmat]; ring
    simp_rw [hterm, zeroDiagMat_row_sub]
    have hcs : n.castSucc ≠ n.succ := castSucc_ne_succ n
    have hsp : ∀ k : Fin 5,
        g (singV n) * ((if k = n.succ then 1 else 0) - (if k = n.castSucc then 1 else 0)) * x k =
        (if k = n.succ then g (singV n) * x k else 0) -
        (if k = n.castSucc then g (singV n) * x k else 0) := fun k ↦ by
      by_cases h1 : k = n.succ
      · subst h1; simp [hcs.symm]
      · by_cases h2 : k = n.castSucc
        · subst h2; simp [hcs]
        · simp [h1, h2]
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hx0 : Matrix.mulVec Cmat x0 = Pi.single 0 1 := by
    have hr0 : Matrix.mulVec Cmat x0 0 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x0,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha]; linear_combination hsum
    have hd01 := hrow_diff x0 0; have hd12 := hrow_diff x0 1
    have hd23 := hrow_diff x0 2; have hd34 := hrow_diff x0 3
    simp only [x0, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x0 1 = 0 := by
      have h1 : p0 * (a⁻¹ - (a⁻¹ - p0⁻¹)) = 1 := by field_simp [hp0]; ring
      linear_combination -hd01 + hr0 - h1
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x0 0 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x0 1 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x0 2 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 2
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd12 + hr1
    · change Matrix.mulVec Cmat x0 3 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 3
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd23 - hd12 + hr1
    · change Matrix.mulVec Cmat x0 4 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 - hd23 - hd12 + hr1
  have hx1 : Matrix.mulVec Cmat x1 = Pi.single 1 1 := by
    have hr0 : Matrix.mulVec Cmat x1 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x1,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha, hp1]; ring
    have hd01 := hrow_diff x1 0; have hd12 := hrow_diff x1 1
    have hd23 := hrow_diff x1 2; have hd34 := hrow_diff x1 3
    simp only [x1, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x1 1 = 1 := by
      have h1 : p0 * (-(p1 + p2 + p3) / (a * p1) - (p0⁻¹ - (p1 + p2 + p3) / (a * p1))) = -1 := by
        field_simp [hp0, ha, hp1]; ring
      linear_combination -hd01 + hr0 - h1
    have hr2 : Matrix.mulVec Cmat x1 2 = 0 := by
      have h2 : p1 * (p0 / (a * p1) - -(p1 + p2 + p3) / (a * p1)) = 1 := by
        field_simp [ha, hp1]; linear_combination hsum
      linear_combination -hd12 + hr1 - h2
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x1 0 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x1 1 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x1 2 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x1 3 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 3
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd23 + hr2
    · change Matrix.mulVec Cmat x1 4 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 - hd23 + hr2
  have hx2 : Matrix.mulVec Cmat x2 = Pi.single 2 1 := by
    have hr0 : Matrix.mulVec Cmat x2 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x2,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha, hp1, hp2]
      dsimp only [p0]
      ring
    have hd01 := hrow_diff x2 0; have hd12 := hrow_diff x2 1
    have hd23 := hrow_diff x2 2; have hd34 := hrow_diff x2 3
    simp only [x2, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x2 1 = 0 := by linear_combination -hd01 + hr0
    have hr2 : Matrix.mulVec Cmat x2 2 = 1 := by
      have h2 : p1 * (-(p0 / p1 + (p2 + p3) / p2) / a - (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a) = -1 := by
        field_simp [ha, hp1, hp2]; linear_combination -p2 * hsum
      linear_combination -hd12 + hr1 - h2
    have hr3 : Matrix.mulVec Cmat x2 3 = 0 := by
      have h3 : p2 * ((-p0 / p1 + (p0 + p1) / p2) / a - -(p0 / p1 + (p2 + p3) / p2) / a) = 1 := by
        field_simp [ha, hp1, hp2]; linear_combination p1 * hsum
      linear_combination -hd23 + hr2 - h3
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x2 0 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x2 1 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x2 2 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x2 3 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x2 4 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 + hr3
  have hx3 : Matrix.mulVec Cmat x3 = Pi.single 3 1 := by
    have hr4 : Matrix.mulVec Cmat x3 4 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x3,
        Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
      field_simp [ha, hp2]; ring
    have hd01 := hrow_diff x3 0; have hd12 := hrow_diff x3 1
    have hd23 := hrow_diff x3 2; have hd34 := hrow_diff x3 3
    simp only [x3, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr3 : Matrix.mulVec Cmat x3 3 = 1 := by
      have h4 : p3 * (p3⁻¹ - (p0 + p1 + p2) / (a * p2) - -(p0 + p1 + p2) / (a * p2)) = 1 := by
        field_simp [hp3, ha, hp2]; ring
      linear_combination hd34 + hr4 + h4
    have hr2 : Matrix.mulVec Cmat x3 2 = 0 := by
      have h3 : p2 * (-(p0 + p1 + p2) / (a * p2) - p3 / (a * p2)) = -1 := by
        field_simp [ha, hp2]; linear_combination -hsum
      linear_combination hd23 + hr3 + h3
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x3 0 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 0
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd01 + hd12 + hr2
    · change Matrix.mulVec Cmat x3 1 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 1
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd12 + hr2
    · change Matrix.mulVec Cmat x3 2 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x3 3 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x3 4 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 4; simpa using hr4
  have hx4 : Matrix.mulVec Cmat x4 = Pi.single 4 1 := by
    have hr4 : Matrix.mulVec Cmat x4 4 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x4,
        Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
      field_simp [ha]; linear_combination hsum
    have hd01 := hrow_diff x4 0; have hd12 := hrow_diff x4 1
    have hd23 := hrow_diff x4 2; have hd34 := hrow_diff x4 3
    simp only [x4, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr3 : Matrix.mulVec Cmat x4 3 = 0 := by
      have h4 : p3 * (a⁻¹ - p3⁻¹ - a⁻¹) = -1 := by field_simp [hp3]; ring
      linear_combination hd34 + hr4 + h4
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x4 0 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 0
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd01 + hd12 + hd23 + hr3
    · change Matrix.mulVec Cmat x4 1 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 1
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd12 + hd23 + hr3
    · change Matrix.mulVec Cmat x4 2 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 2
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd23 + hr3
    · change Matrix.mulVec Cmat x4 3 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x4 4 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 4; simpa using hr4
  have hC_right_inv : ∀ k : Fin 5, ∃ x : Fin 5 → K, Matrix.mulVec Cmat x = Pi.single k 1 := fun k ↦ by
    fin_cases k
    · exact ⟨x0, hx0⟩
    · exact ⟨x1, hx1⟩
    · exact ⟨x2, hx2⟩
    · exact ⟨x3, hx3⟩
    · exact ⟨x4, hx4⟩
  have hC_left_ker : ∀ c : Fin 5 → K, Matrix.vecMul c Cmat = 0 → c = 0 := by
    intro c hc0; funext k
    obtain ⟨x, hx⟩ := hC_right_inv k
    calc c k = dotProduct c (Pi.single k 1) := by simp [dotProduct, Pi.single_apply]
      _ = dotProduct c (Matrix.mulVec Cmat x) := by rw [hx]
      _ = dotProduct (Matrix.vecMul c Cmat) x := by rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [hc0, zero_dotProduct]
  have hdiag_zero : ∀ (i : Fin 5) (x : Fin 5 → K), Matrix.mulVec Cmat x = Pi.single i 1 → x i = 0 := by
    intro i x hx
    obtain ⟨c, hci, hcnz, hceq⟩ := hker i
    have hv : ∀ k : Fin 5, k ≠ i → Matrix.vecMul c Cmat k = 0 := fun k hki ↦
      kernel_sing_eq hci hceq k hki
    have hvi : Matrix.vecMul c Cmat i ≠ 0 := by
      intro h0; apply hcnz; apply hC_left_ker; funext k
      by_cases hki : k = i
      · subst hki; exact h0
      · exact hv k hki
    have hdot : dotProduct (Matrix.vecMul c Cmat) x = 0 := by
      rw [← Matrix.dotProduct_mulVec, hx]
      simp [dotProduct, Pi.single_apply, hci]
    rw [dotProduct, Finset.sum_eq_single i] at hdot
    · exact (mul_eq_zero.mp hdot).resolve_left hvi
    · intro k _ hki; simp [hv k hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hd0 : a⁻¹ - p0⁻¹ = 0 := hdiag_zero 0 x0 hx0
  have hd4 : a⁻¹ - p3⁻¹ = 0 := hdiag_zero 4 x4 hx4
  have hd2 : -(p0 / p1 + (p2 + p3) / p2) / a = 0 := hdiag_zero 2 x2 hx2
  have hp0_eq : p0 = a := inv_injective (sub_eq_zero.mp hd0).symm
  have hp3_eq : p3 = a := inv_injective (sub_eq_zero.mp hd4).symm
  have hp12_sum : p1 + p2 = -a := by linear_combination hsum - hp0_eq - hp3_eq
  have hp1_sq : p1 ^ 2 = a * p2 := by
    have h1 : p0 / p1 + (p2 + p3) / p2 = 0 := by
      have := (div_eq_zero_iff.mp hd2).resolve_right ha
      exact neg_eq_zero.mp this
    rw [hp0_eq, hp3_eq] at h1
    have h2 : a * p2 + (p2 + a) * p1 = 0 := by
      field_simp [hp1, hp2] at h1
      linear_combination h1
    linear_combination -h2 + p1 * hp12_sum
  set ζ : K := p1 / a
  have hp1_eq : p1 = a * ζ := by simp [ζ, mul_div_cancel₀ _ ha]
  have hp2_eq : p2 = a * ζ ^ 2 := by
    have h : a * p2 = a * (a * ζ ^ 2) := by
      calc a * p2 = p1 ^ 2 := hp1_sq.symm
        _ = (a * ζ) ^ 2 := by rw [hp1_eq]
        _ = a * (a * ζ ^ 2) := by ring
    exact mul_left_cancel₀ ha h
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have h : a * (ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hp12_sum - hp1_eq - hp2_eq
    exact (mul_eq_zero.mp h).resolve_left ha
  -- Define `B = C⁻¹ = zeroDiagMat r` and verify `C * B = 1`
  set r : Fin 4 → K := fun n ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹
  set Bmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat r
  have hCmat_eq : Cmat = zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) := by
    dsimp only [Cmat]; congr 1; funext n; fin_cases n
    · exact hp0_eq
    · exact hp1_eq
    · exact hp2_eq
    · exact hp3_eq
  have hCB : Cmat * Bmat = 1 := by
    rw [hCmat_eq]
    exact (zeroDiagMat_zeta_inv ha hζ).1
  -- Each row `Bmat i` is a left kernel vector of `W_i`
  have hBker : ∀ (i : Fin 5) (M : Cube.InitialVertex 4), M.val i = false →
      ∑ j : Fin 5, Bmat i j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0 := by
    intro i M hMi
    obtain ⟨c, hci, hcnz, hceq⟩ := hker i
    have hv : ∀ k : Fin 5, k ≠ i → Matrix.vecMul c Cmat k = 0 := fun k hki ↦
      kernel_sing_eq hci hceq k hki
    have hvi : Matrix.vecMul c Cmat i ≠ 0 := by
      intro h0; apply hcnz; apply hC_left_ker; funext k
      by_cases hki : k = i
      · subst hki; exact h0
      · exact hv k hki
    have hc_eq : ∀ j : Fin 5, c j = Matrix.vecMul c Cmat i * Bmat i j := by
      intro j
      have h1 : c j = Matrix.vecMul (Matrix.vecMul c Cmat) Bmat j := by
        rw [Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
      rw [h1, Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
      · intro k _ hki; simp [hv k hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum := hceq M hMi
    simp_rw [hc_eq, mul_assoc, ← Finset.mul_sum] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hvi
  -- Eliminate all 6 pairs via the 6 private columns
  have h1z2 : (1 + ζ ^ 2) ≠ 0 := by
    intro h0; have : ζ = 0 := by linear_combination hζ - h0
    rw [this] at hζ; norm_num at hζ
  have h1z : (1 + ζ) ≠ 0 := by
    intro h0; have : ζ ^ 2 = 0 := by linear_combination hζ - h0
    have : ζ = 0 := eq_zero_of_pow_eq_zero this
    rw [this] at hζ; norm_num at hζ
  have hz12 : (ζ ^ 2 + ζ) ≠ 0 := by
    intro h0; have : (1 : K) = 0 := by linear_combination hζ - h0
    exact one_ne_zero this
  have hq23 : g (pairV 2 3) = 0 := by
    have h := hBker 0 (pairInit 3 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      zero_mul, zero_add, show (pairInit 3 4).val 1 = false by decide,
      show (pairInit 3 4).val 2 = false by decide,
      show (pairInit 3 4).val 3 = true by decide,
      show (pairInit 3 4).val 4 = true by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 1 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide] at h
    have hf : ((1 + ζ ^ 2) * a⁻¹) * g (pairV 2 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h1z2 (inv_ne_zero ha))
  have hq01 : g (pairV 0 1) = 0 := by
    have h := hBker 4 (pairInit 0 1) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero,
      show (pairInit 0 1).val 0 = true by decide,
      show (pairInit 0 1).val 1 = true by decide,
      show (pairInit 0 1).val 2 = false by decide,
      show (pairInit 0 1).val 3 = false by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide] at h
    have hf : ((1 + ζ) * a⁻¹) * g (pairV 0 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h1z (inv_ne_zero ha))
  have hq03 : g (pairV 0 3) = 0 := by
    have h := hBker 1 (pairInit 0 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero,
      show (pairInit 0 4).val 0 = true by decide,
      show (pairInit 0 4).val 2 = false by decide,
      show (pairInit 0 4).val 3 = false by decide,
      show (pairInit 0 4).val 4 = true by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide] at h
    have hf : ((ζ ^ 2 + ζ) * a⁻¹) * g (pairV 0 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hz12 (inv_ne_zero ha))
  have hq12 : g (pairV 1 2) = 0 := by
    have h := hBker 4 (pairInit 1 2) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      show (pairInit 1 2).val 0 = false by decide,
      show (pairInit 1 2).val 1 = true by decide,
      show (pairInit 1 2).val 2 = true by decide,
      show (pairInit 1 2).val 3 = false by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 0 (pairInit 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show ell 4 0 = 0 by decide, show ell 4 3 = 3 by decide,
      hq01, zero_mul, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ha)
  have hq02 : g (pairV 0 2) = 0 := by
    have h := hBker 4 (pairInit 0 2) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      show (pairInit 0 2).val 0 = true by decide,
      show (pairInit 0 2).val 1 = false by decide,
      show (pairInit 0 2).val 2 = true by decide,
      show (pairInit 0 2).val 3 = false by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 1 (pairInit 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide,
      hq01, zero_mul, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ha)
  have hq13 : g (pairV 1 3) = 0 := by
    have h := hBker 0 (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      zero_mul, zero_add, show (pairInit 1 4).val 1 = true by decide,
      show (pairInit 1 4).val 2 = false by decide,
      show (pairInit 1 4).val 3 = false by decide,
      show (pairInit 1 4).val 4 = true by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide] at h
    have hf : ((ζ ^ 2 + ζ) * a⁻¹) * g (pairV 1 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hz12 (inv_ne_zero ha))
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  refine ⟨ζ, hζ, hp0_eq, hp1_eq, hp2_eq, hp3_eq, fun v hv ↦ ?_, fun k ↦ ?_⟩
  · rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq01
    · exact hq02
    · exact hq03
    · exact hq12
    · exact hq13
    · exact hq23
  · fin_cases k <;> assumption

/-- Unique coordinate of a weight-1 initial vertex `M`. -/
private def singInitIdx (M : Cube.InitialVertex 4) : Fin 5 :=
  if M.val 0 = true then 0 else if M.val 1 = true then 1 else
  if M.val 2 = true then 2 else if M.val 3 = true then 3 else 4

private theorem singInitIdx_singInit (k : Fin 5) : singInitIdx (singInit k) = k := by
  revert k; decide

private theorem singInit_singInitIdx (M : Cube.InitialVertex 4) (h : weight M.val = 1) :
    singInit (singInitIdx M) = M := by
  rcases M with ⟨M, hM⟩
  apply Subtype.ext
  revert M; decide

private theorem weight_singInit (k : Fin 5) : weight (singInit k).val = 1 := by
  revert k; decide

private theorem eq_bot4V_of_weight_zero (v : Vertex 4) (h : weight v = 0) : v = bot4V := by
  revert v; decide

private theorem lagW3_ne_bot4V (n : Fin 4) : lagW3 n ≠ bot4V := by
  revert n; decide

private theorem lagW3_ne_singV (n m : Fin 4) : lagW3 n ≠ singV m := by
  revert n m; decide

private theorem singV_ne_top4V (m : Fin 4) : singV m ≠ top4V := by
  revert m; decide

private theorem singV_ne_bot4V (m : Fin 4) : singV m ≠ bot4V := by
  revert m; decide

private theorem singV_inj (m₁ m₂ : Fin 4) (h : singV m₁ = singV m₂) : m₁ = m₂ := by
  revert m₁ m₂; decide

private theorem insertNth_true_bot4V_lt (i : Fin 5) :
    weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := by
  revert i; decide

private theorem insertNth_true_bot4V_eq (i : Fin 5) :
    (⟨Fin.insertNth i true bot4V, insertNth_true_bot4V_lt i⟩ : Cube.InitialVertex 4) = singInit i := by
  apply Subtype.ext; revert i; decide

private theorem exists_false_of_initial_vertex (M : Cube.InitialVertex 4) :
    ∃ i : Fin 5, M.val i = false := by
  rcases M with ⟨M, hM⟩
  revert M; decide

private abbrev MidVertex4 := {v : Vertex 4 // 1 ≤ weight v ∧ weight v ≤ 2}

/-- Helper for `exclude_four_nonzero_singletons`: from the vanishing of `Q_poly P` after
substituting `X bot4V ↦ -∑ n, r n * X (lagW3 n)`, deduce `hK P (lagW3 n) = r n` and
`hK P v = 0` for weights 1 and 2. -/
private theorem hK_eq_of_Q_subK_eq_zero
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v))
    {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hp0 : g (singV 0) = a) (hp1 : g (singV 1) = a * ζ)
    (hp2 : g (singV 2) = a * ζ ^ 2) (hp3 : g (singV 3) = a)
    (hq : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (ht : ∀ k : Fin 4, g (lagW3 k) = 0)
    (hc0 : c = 0) (hgbot : g bot4V = 0)
    (r : Fin 4 → K)
    (hQ_subK : eval₂ C (update X bot4V (-(∑ n : Fin 4, C (r n) * X (lagW3 n)))) (Q_poly P) = 0) :
    (∀ n : Fin 4, hK P (lagW3 n) = r n) ∧
    (∀ v : Vertex 4, 1 ≤ weight v → weight v ≤ 2 → hK P v = 0) := by
  classical
  have ha : a ≠ 0 := h1.1
  set H₀ : MvPolynomial (Vertex 4) K := ∑ n : Fin 4, C (r n) * X (lagW3 n)
  obtain ⟨hX0, _, hX1, _, _⟩ := constGrad_coeffs hQ h1 hg
  set Q₀ : MvPolynomial (Vertex 4) K := eval₂ C (update X bot4V 0) (Q_poly P)
  have hG_eq : G_poly g = ∑ m : Fin 4, C (g (singV m)) * X (singV m) := by
    rw [G_poly]
    have hzero : ∀ v ∈ Finset.univ.filter (· ≠ top4V), weightFin5 v ≠ 1 → g v = 0 := by
      intro v hv hw1
      have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      have hne1 : weight v ≠ 1 := fun h1' ↦ hw1 (Fin.ext h1')
      have hcases : weight v = 0 ∨ weight v = 2 ∨ weight v = 3 := by omega
      rcases hcases with h0 | h2 | h3
      · rw [eq_bot4V_of_weight_zero v h0]; exact hgbot
      · exact hq v h2
      · rw [← lagW3_lagW3Idx v h3]; exact ht _
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun v : Vertex 4 ↦ weightFin5 v = 1)]
    have hp2' : ∑ v ∈ (Finset.univ.filter (· ≠ top4V)).filter (fun v ↦ ¬ weightFin5 v = 1),
        C (g v) * X v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [hzero v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2, map_zero, zero_mul]
    rw [hp2', add_zero]
    have hfilt : (Finset.univ.filter (· ≠ top4V)).filter (fun v ↦ weightFin5 v = 1) =
        Finset.univ.filter (fun v ↦ weightFin5 v = 1) := by
      ext v; revert v; decide
    rw [hfilt, sum_wt1, Fin.sum_univ_four]
  have hQ_exp : Q_poly P = Q₀ + G_poly g * X bot4V := by
    have hbot_term : Q_poly P - Q₀ =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ w ≠ top4V ∧ w ≠ bot4V),
          C (quadCoeff P bot4V w) * X w * X bot4V := by
      have hQ0_eq : Q₀ = ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ top4V ∧ u ≠ bot4V),
          ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ v ≠ bot4V ∧
            Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (quadCoeff P u v) * X u * X v := by
        simp only [Q₀, Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun u : Vertex 4 ↦ u ≠ bot4V)]
        have hbot0 : ∑ u ∈ (Finset.univ.filter (· ≠ top4V)).filter (fun u ↦ ¬ u ≠ bot4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
              C (quadCoeff P u v) * update X bot4V 0 u * update X bot4V 0 v = 0 := by
          apply Finset.sum_eq_zero; intro u hu
          have hub : u = bot4V := not_not.mp (Finset.mem_filter.mp hu).2
          subst hub; simp
        rw [hbot0, add_zero]
        refine Finset.sum_congr (by ext u; simp) fun u hu ↦ ?_
        have hub : u ≠ bot4V := (Finset.mem_filter.mp hu).2.2
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun v : Vertex 4 ↦ v ≠ bot4V)]
        have hbot1 : ∑ v ∈ (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v)).filter (fun v ↦ ¬ v ≠ bot4V),
            C (quadCoeff P u v) * update X bot4V 0 u * update X bot4V 0 v = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hvb : v = bot4V := not_not.mp (Finset.mem_filter.mp hv).2
          subst hvb; simp
        rw [hbot1, add_zero]
        refine Finset.sum_congr (by ext v; simp; tauto) fun v hv ↦ ?_
        have hvb : v ≠ bot4V := (Finset.mem_filter.mp hv).2.2.1
        simp [hub, hvb]
      have hQ_split : Q_poly P = Q₀ +
          (∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) bot4V < Fintype.equivFin (Vertex 4) v),
            C (quadCoeff P bot4V v) * X v * X bot4V) +
          (∑ u ∈ Finset.univ.filter (fun u ↦ u ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V),
            C (quadCoeff P bot4V u) * X u * X bot4V) := by
        rw [Q_poly, hQ0_eq]
        have hmem_b : bot4V ∈ Finset.univ.filter (· ≠ top4V) := by simp; decide
        rw [← Finset.add_sum_erase _ _ hmem_b]
        have hpart1 : ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) bot4V < Fintype.equivFin (Vertex 4) v),
            C (quadCoeff P bot4V v) * X bot4V * X v =
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) bot4V < Fintype.equivFin (Vertex 4) v),
              C (quadCoeff P bot4V v) * X v * X bot4V :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hpart1]
        have herase : (Finset.univ.filter (· ≠ top4V)).erase bot4V =
            Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ top4V ∧ u ≠ bot4V) := by
          ext u; simp [and_comm]
        rw [herase]
        have hpart2 : ∀ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ top4V ∧ u ≠ bot4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
              C (quadCoeff P u v) * X u * X v =
            (if Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V then
              C (quadCoeff P bot4V u) * X u * X bot4V else 0) +
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ v ≠ bot4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
              C (quadCoeff P u v) * X u * X v := by
          intro u hu
          by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V
          · simp only [hlt, ite_true]
            have hmb : bot4V ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hlt⟩
            rw [← Finset.add_sum_erase _ _ hmb, quadCoeff_symm P u bot4V]
            congr 1
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v; simp; tauto
          · simp only [hlt, ite_false, zero_add]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1', h2'⟩; exact ⟨h1', fun he ↦ hlt (he ▸ h2'), h2'⟩
            · rintro ⟨h1', _, h2'⟩; exact ⟨h1', h2'⟩
        rw [Finset.sum_congr rfl hpart2, Finset.sum_add_distrib, ← Finset.sum_filter]
        have hf2 : (Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ top4V ∧ u ≠ bot4V)).filter
            (fun u ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V) =
            Finset.univ.filter (fun u ↦ u ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun he ↦ lt_irrefl _ (he ▸ h.2)⟩, h.2⟩⟩
        rw [hf2]; ring
      rw [hQ_split]
      have hunion : Finset.univ.filter (fun w : Vertex 4 ↦ w ≠ top4V ∧ w ≠ bot4V) =
          Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) bot4V < Fintype.equivFin (Vertex 4) v) ∪
          Finset.univ.filter (fun u ↦ u ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨ht', hb'⟩
          rcases lt_or_gt_of_ne (fun he ↦ hb' ((Fintype.equivFin (Vertex 4)).injective he)) with hlt | hgt
          · right; exact ⟨ht', hlt⟩
          · left; exact ⟨ht', hgt⟩
        · rintro (⟨ht', hlt⟩ | ⟨ht', hlt⟩) <;>
            exact ⟨ht', fun he ↦ lt_irrefl _ (he ▸ hlt)⟩
      have hdisj : Disjoint
          (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) bot4V < Fintype.equivFin (Vertex 4) v))
          (Finset.univ.filter (fun u ↦ u ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) bot4V)) := by
        rw [Finset.disjoint_filter]; intro w _ h1' h2'; exact lt_asymm h1'.2 h2'.2
      rw [hunion, Finset.sum_union hdisj]; ring
    have hGbot : ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ w ≠ top4V ∧ w ≠ bot4V),
        C (quadCoeff P bot4V w) * X w * X bot4V = G_poly g * X bot4V := by
      rw [G_poly, Finset.sum_mul]
      have hmb : bot4V ∈ Finset.univ.filter (· ≠ top4V) := by simp; decide
      rw [← Finset.add_sum_erase _ _ hmb, hgbot, map_zero, zero_mul, zero_mul, zero_add]
      refine Finset.sum_congr (by ext w; simp [and_comm]) fun w _ ↦ by rw [hX0 w]
    linear_combination hbot_term + hGbot
  have hQ0_fixed : eval₂ C (update X bot4V (-H₀)) Q₀ = Q₀ := by
    have hfix : ∀ R : MvPolynomial (Vertex 4) K,
        eval₂ C (update X bot4V (-H₀)) (eval₂ C (update X bot4V 0) R) =
          eval₂ C (update X bot4V 0) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C k => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p w ih =>
        simp only [eval₂_mul, eval₂_X, ih]
        congr 1
        by_cases hw : w = bot4V <;> simp [hw]
    exact hfix (Q_poly P)
  have hG_fixed : eval₂ C (update X bot4V (-H₀)) (G_poly g) = G_poly g := by
    rw [hG_eq]
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : singV m ≠ bot4V := singV_ne_bot4V m
    simp [hne]
  have hQ_eq_HG : Q_poly P = (X bot4V + H₀) * G_poly g := by
    have h0 := congrArg (eval₂ C (update X bot4V (-H₀))) hQ_exp
    rw [hQ_subK, eval₂_add, eval₂_mul, hQ0_fixed, hG_fixed, eval₂_X, update_self] at h0
    have hQ0 : Q₀ = G_poly g * H₀ := by linear_combination -h0
    rw [hQ_exp, hQ0]; ring
  have hquad_eq : ∀ (v : Vertex 4) (m : Fin 4), v ≠ top4V → v ≠ bot4V → v ≠ singV m →
      quadCoeff P v (singV m) =
        (if weight v = 3 then r (lagW3Idx v) * g (singV m) else 0) := by
    intro v m hvt hvb hvsm
    have hcoeff := congrArg (fun q : MvPolynomial (Vertex 4) K ↦
      q.coeff (Finsupp.single v 1 + Finsupp.single (singV m) 1)) hQ_eq_HG
    have hLHS : (Q_poly P).coeff (Finsupp.single v 1 + Finsupp.single (singV m) 1) =
        quadCoeff P v (singV m) := by
      have hmon : ∀ (u w : Vertex 4), u ≠ w →
          (C (quadCoeff P u w) * X u * X w : MvPolynomial (Vertex 4) K).coeff
            (Finsupp.single v 1 + Finsupp.single (singV m) 1) =
          if (u = v ∧ w = singV m) ∨ (u = singV m ∧ w = v) then quadCoeff P u w else 0 := by
        intro u w huw
        rw [mul_assoc, coeff_C_mul, show (X u * X w : MvPolynomial (Vertex 4) K) =
            monomial (Finsupp.single u 1 + Finsupp.single w 1) 1 by
          rw [X, X, monomial_mul_monomial, mul_one], coeff_monomial]
        have hiff : Finsupp.single u 1 + Finsupp.single w 1 =
            Finsupp.single v 1 + Finsupp.single (singV m) 1 ↔
            (u = v ∧ w = singV m) ∨ (u = singV m ∧ w = v) := by
          constructor
          · intro he
            have hu := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d u) he
            have hw := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d w) he
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, huw, Ne.symm huw,
              ite_false, add_zero, zero_add] at hu hw
            by_cases h1' : v = u
            · subst h1'
              have h2' : singV m = w := by by_contra hne; simp [huw, hne] at hw
              left; exact ⟨rfl, h2'.symm⟩
            · have h2' : singV m = u := by by_contra hne; simp [h1', hne] at hu
              subst h2'
              have h3' : v = w := by by_contra hne; simp [hne, huw] at hw
              right; exact ⟨rfl, h3'.symm⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rfl
            · exact add_comm _ _
        simp [hiff]
      rw [Q_poly, coeff_sum]
      simp_rw [coeff_sum]
      rcases lt_or_gt_of_ne (fun he ↦ hvsm ((Fintype.equivFin (Vertex 4)).injective he)) with hlt | hgt
      · rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single (singV m)]
          · rw [hmon v (singV m) hvsm]; simp
          · intro w hw hwne
            have hvw : v ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2.2
            rw [hmon v w hvw, ite_eq_right]
            rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
            · exact hwne rfl
            · exact hvsm rfl
          · intro hm'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, singV_ne_top4V m, hlt⟩) hm'
        · intro u _ huv
          apply Finset.sum_eq_zero; intro w hw
          have huw : u ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2.2
          rw [hmon u w huw, ite_eq_right]
          rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩)
          · exact huv rfl
          · exact lt_asymm hlt (Finset.mem_filter.mp hw).2.2
        · intro hv'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt⟩) hv'
      · rw [Finset.sum_eq_single (singV m)]
        · rw [Finset.sum_eq_single v]
          · rw [hmon (singV m) v hvsm.symm, quadCoeff_symm]; simp
          · intro w hw hwne
            have hmw : singV m ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2.2
            rw [hmon (singV m) w hmw, ite_eq_right]
            rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
            · exact hvsm rfl
            · exact hwne rfl
          · intro hv'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt, hgt⟩) hv'
        · intro u _ hum
          apply Finset.sum_eq_zero; intro w hw
          have huw : u ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2.2
          rw [hmon u w huw, ite_eq_right]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, _⟩)
          · exact lt_asymm hgt (Finset.mem_filter.mp hw).2.2
          · exact hum rfl
        · intro hm'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (singV m), singV_ne_top4V m⟩) hm'
    have hRHS : ((X bot4V + H₀) * G_poly g).coeff (Finsupp.single v 1 + Finsupp.single (singV m) 1) =
        if weight v = 3 then r (lagW3Idx v) * g (singV m) else 0 := by
      rw [hG_eq, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1_zero : (X bot4V * ∑ m' : Fin 4, C (g (singV m')) * X (singV m')).coeff
          (Finsupp.single v 1 + Finsupp.single (singV m) 1) = 0 := by
        rw [Finset.mul_sum, coeff_sum]
        apply Finset.sum_eq_zero; intro m' _
        have hterm : X bot4V * (C (g (singV m')) * X (singV m')) =
            C (g (singV m')) * monomial (Finsupp.single bot4V 1 + Finsupp.single (singV m') 1) 1 := by
          calc X bot4V * (C (g (singV m')) * X (singV m'))
              = C (g (singV m')) * (X bot4V * X (singV m')) := by ring
            _ = C (g (singV m')) * monomial (Finsupp.single bot4V 1 + Finsupp.single (singV m') 1) 1 := by
                rw [X, X, monomial_mul_monomial, mul_one]
        rw [hterm, coeff_C_mul, coeff_monomial, ite_eq_right]
        · simp
        · intro he
          have hb := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d bot4V) he
          have hmb : singV m ≠ bot4V := singV_ne_bot4V m
          simp [hvb.symm, hmb.symm] at hb
      rw [h1_zero, zero_add]
      have hterm : ∀ (n m' : Fin 4),
          (C (r n) * X (lagW3 n) * (C (g (singV m')) * X (singV m')) : MvPolynomial (Vertex 4) K).coeff
            (Finsupp.single v 1 + Finsupp.single (singV m) 1) =
          if lagW3 n = v ∧ m' = m then r n * g (singV m') else 0 := by
        intro n m'
        have hmon : C (r n) * X (lagW3 n) * (C (g (singV m')) * X (singV m')) =
            C (r n * g (singV m')) * monomial (Finsupp.single (lagW3 n) 1 + Finsupp.single (singV m') 1) 1 := by
          calc C (r n) * X (lagW3 n) * (C (g (singV m')) * X (singV m'))
              = C (r n * g (singV m')) * (X (lagW3 n) * X (singV m')) := by rw [map_mul]; ring
            _ = C (r n * g (singV m')) * monomial (Finsupp.single (lagW3 n) 1 + Finsupp.single (singV m') 1) 1 := by
                rw [X, X, monomial_mul_monomial, mul_one]
        rw [hmon, coeff_C_mul, coeff_monomial]
        have hiff : Finsupp.single (lagW3 n) 1 + Finsupp.single (singV m') 1 =
            Finsupp.single v 1 + Finsupp.single (singV m) 1 ↔ lagW3 n = v ∧ m' = m := by
          constructor
          · intro he
            have h3 := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (lagW3 n)) he
            have hne31 : singV m ≠ lagW3 n := (lagW3_ne_singV n m).symm
            have hne31' : singV m' ≠ lagW3 n := (lagW3_ne_singV n m').symm
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hne31, hne31',
              ite_false, add_zero] at h3
            have hlv : lagW3 n = v := by
              by_contra hne; simp [Ne.symm hne] at h3
            subst hlv
            have h1' := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (singV m)) he
            have hne13 : lagW3 n ≠ singV m := hne31.symm
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hne13,
              ite_false, zero_add] at h1'
            have hm' : singV m' = singV m := by
              by_contra hne; simp [hne] at h1'
            have hm'' : m' = m := singV_inj m' m hm'
            exact ⟨rfl, hm''⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp [hiff]
      rw [show H₀ * ∑ m' : Fin 4, C (g (singV m')) * X (singV m') =
          ∑ n : Fin 4, ∑ m' : Fin 4, C (r n) * X (lagW3 n) * (C (g (singV m')) * X (singV m')) by
        dsimp only [H₀]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _]
      simp only [coeff_sum, hterm]
      by_cases hw3 : weight v = 3
      · simp only [hw3, ite_true]
        rw [Finset.sum_eq_single (lagW3Idx v)]
        · rw [Finset.sum_eq_single m]
          · simp [lagW3_lagW3Idx v hw3]
          · intro m' _ hm'; simp [hm']
          · intro hm'; exact absurd (Finset.mem_univ m) hm'
        · intro n _ hn
          apply Finset.sum_eq_zero; intro m' _
          rw [ite_eq_right]; rintro ⟨he, _⟩
          exact hn (by rw [← he, lagW3Idx_lagW3])
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · simp only [hw3, ite_false]
        apply Finset.sum_eq_zero; intro n _
        apply Finset.sum_eq_zero; intro m' _
        rw [ite_eq_right]; rintro ⟨he, _⟩
        exact hw3 (by rw [← he]; exact weight_lagW3 n)
    rw [hLHS, hRHS] at hcoeff
    exact hcoeff
  refine ⟨?_, ?_⟩
  · intro n
    have hsum1 := hX1 (lagW3 n)
    rw [hc0, zero_div, zero_mul, zero_add, sum_wt1] at hsum1
    have h0 : quadCoeff P (lagW3 n) (singV 0) = r n * g (singV 0) := by
      rw [hquad_eq (lagW3 n) 0 (lagW3_ne_top4V n) (lagW3_ne_bot4V n) (lagW3_ne_singV n 0)]
      simp [weight_lagW3, lagW3Idx_lagW3]
    have h1' : quadCoeff P (lagW3 n) (singV 1) = r n * g (singV 1) := by
      rw [hquad_eq (lagW3 n) 1 (lagW3_ne_top4V n) (lagW3_ne_bot4V n) (lagW3_ne_singV n 1)]
      simp [weight_lagW3, lagW3Idx_lagW3]
    have h2' : quadCoeff P (lagW3 n) (singV 2) = r n * g (singV 2) := by
      rw [hquad_eq (lagW3 n) 2 (lagW3_ne_top4V n) (lagW3_ne_bot4V n) (lagW3_ne_singV n 2)]
      simp [weight_lagW3, lagW3Idx_lagW3]
    have h3' : quadCoeff P (lagW3 n) (singV 3) = r n * g (singV 3) := by
      rw [hquad_eq (lagW3 n) 3 (lagW3_ne_top4V n) (lagW3_ne_bot4V n) (lagW3_ne_singV n 3)]
      simp [weight_lagW3, lagW3Idx_lagW3]
    rw [h0, h1', h2', h3', hp0, hp1, hp2, hp3] at hsum1
    have hsum_a : a + a * ζ + a * ζ ^ 2 + a = a := by linear_combination a * hζ
    have heq : a * hK P (lagW3 n) = a * r n := by linear_combination -hsum1 + r n * hsum_a
    exact mul_left_cancel₀ ha heq
  · intro v hv1 hv2
    have hvt : v ≠ top4V := fun h ↦ by subst h; simp [weight_top4V] at hv2
    have hvb : v ≠ bot4V := fun h ↦ by subst h; simp [show weight bot4V = 0 by decide] at hv1
    have hsum1 := hX1 v
    rw [hc0, zero_div, zero_mul, zero_add, sum_wt1] at hsum1
    have hq0 : ∀ m : Fin 4, quadCoeff P v (singV m) = 0 := fun m ↦ by
      by_cases hvm : v = singV m
      · subst hvm; exact quadCoeff_self P _
      · rw [hquad_eq v m hvt hvb hvm, ite_eq_right (by omega)]
    rw [hq0 0, hq0 1, hq0 2, hq0 3] at hsum1
    simp only [add_zero] at hsum1
    exact (mul_eq_zero.mp hsum1.symm).resolve_left ha

/-- Helper for `exclude_four_nonzero_singletons`: pull back `Φ (QOneStep 0) = 0` via the
coordinate specialization `ρ` to `eval₂ C (update X bot4V (-H₀)) (Q_poly P) = 0`. -/
private theorem Q_subK_eq_zero_of_ΦQ0
    {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {r : Fin 4 → K} {Φ : DevRing K →+* DevRing K}
    (hΦC : ∀ e : LayerField K, Φ (C e) = C e)
    (hΦU_bot : Φ (UForm (gE P a b c d) 0 bot4V) =
      -∑ n : Fin 4, C (toE (r n)) * X (singInit ((0 : Fin 5).succAbove n)))
    (hΦU_w3 : ∀ n : Fin 4,
      Φ (UForm (gE P a b c d) 0 (lagW3 n)) = X (singInit ((0 : Fin 5).succAbove n)))
    (hΦU_mid : ∀ (v : Vertex 4) (h12 : 1 ≤ weight v ∧ weight v ≤ 2),
      Φ (UForm (gE P a b c d) 0 v) = X ⟨Fin.insertNth 0 true v, weight_insertNth_true_le_three h12.2 0⟩)
    (hΦQ0 : Φ (QOneStep P a b c d 0) = 0) :
    eval₂ C (update X bot4V (-(∑ n : Fin 4, C (r n) * X (lagW3 n)))) (Q_poly P) = 0 := by
  classical
  set ρ : DevRing K →+* MvPolynomial (Vertex 4) (LayerField K) :=
    eval₂Hom C (fun M ↦
      if weight M.val = 1 ∧ M ≠ singInit 0 then X (lagW3 (ell 0 (singInitIdx M)))
      else if 2 ≤ weight M.val ∧ M.val 0 = true then X (Fin.removeNth 0 M.val)
      else 0)
  have hρC : ∀ e : LayerField K, ρ (C e) = C e := fun e ↦ eval₂Hom_C _ _ e
  have hρ_sing : ∀ n : Fin 4, ρ (X (singInit ((0 : Fin 5).succAbove n))) = X (lagW3 n) := by
    intro n
    have hne : singInit n.succ ≠ singInit 0 := fun he ↦
      Fin.succ_ne_zero n (by have := congrArg singInitIdx he; simp [singInitIdx_singInit] at this)
    have hell : ell 0 n.succ = n := by simpa [Fin.succAbove_zero] using ell_succAbove 0 n
    simp [ρ, weight_singInit, hne, singInitIdx_singInit, hell]
  have hρ_mid : ∀ (v : Vertex 4) (h12 : 1 ≤ weight v ∧ weight v ≤ 2),
      ρ (X ⟨Fin.insertNth 0 true v, weight_insertNth_true_le_three h12.2 0⟩) = X v := by
    intro v h12
    have hw : weight (Fin.insertNth (0 : Fin 5) true v : Vertex 5) = 1 + weight v := by
      have := Cube.CountingCompletion.weight_insertNth (0 : Fin 5) true v
      simpa using this
    simp only [ρ, eval₂Hom_X']
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by simp⟩]
    simp
  set H₀ : MvPolynomial (Vertex 4) K := ∑ n : Fin 4, C (r n) * X (lagW3 n)
  have hρ_u : ∀ v : Vertex 4, v ≠ top4V →
      ρ (Φ (UForm (gE P a b c d) 0 v)) =
        update (X : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K)) bot4V (-MvPolynomial.map toE H₀) v := by
    intro v hvt
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
    by_cases hw0 : weight v = 0
    · rw [eq_bot4V_of_weight_zero v hw0, hΦU_bot, map_neg, map_sum, update_self]
      refine congrArg Neg.neg ?_
      simp only [H₀, map_sum, map_mul, map_C, map_X]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [hρC, hρ_sing n]
    · have hvnb : v ≠ bot4V := fun h ↦ hw0 (by subst h; decide)
      rw [update_of_ne hvnb]
      by_cases hw3 : weight v = 3
      · rw [← lagW3_lagW3Idx v hw3, hΦU_w3, hρ_sing]
      · exact (hΦU_mid v ⟨by omega, by omega⟩) ▸ hρ_mid v ⟨by omega, by omega⟩
  have hQ_subE : eval₂ (C.comp toE) (update X bot4V (-MvPolynomial.map toE H₀)) (Q_poly P) = 0 := by
    have h := congrArg ρ hΦQ0
    rw [map_zero] at h
    refine Eq.trans ?_ h
    simp only [QOneStep, Q_poly, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_mul]
    rw [hΦC, hρC, hρ_u u hut, hρ_u v hvt]
  apply MvPolynomial.map_injective toE toE_injective
  rw [map_zero, ← hQ_subE]
  have hcomm : ∀ R : MvPolynomial (Vertex 4) K,
      MvPolynomial.map toE (eval₂ C (update X bot4V (-H₀)) R) =
        eval₂ (C.comp toE) (update X bot4V (-MvPolynomial.map toE H₀)) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C k => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p w ih =>
      simp only [eval₂_mul, map_mul, eval₂_X, ih]
      refine congrArg (_ * ·) ?_
      by_cases hw : w = bot4V
      · subst hw; simp
      · simp [hw]
  exact hcomm (Q_poly P)

/-- Exclusion of Item 1 (four nonzero singletons) from `QOneStep i = LOneStep i * F` and
`∃ i, LOneStep i ≠ 0`. -/
private theorem exclude_four_nonzero_singletons
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v))
    (hLne : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i : Fin 5, QOneStep P a b c d i =
      LOneStep P a b c d i * ∑ M : Cube.InitialVertex 4, C (f M) * X M)
    {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hp0 : g (singV 0) = a) (hp1 : g (singV 1) = a * ζ)
    (hp2 : g (singV 2) = a * ζ ^ 2) (hp3 : g (singV 3) = a)
    (hq : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (ht : ∀ k : Fin 4, g (lagW3 k) = 0) : False := by
  classical
  have ha : a ≠ 0 := h1.1
  have hgbot : g bot4V = 0 := toE_injective (by rw [← hg, gE_bot h1, map_zero])
  have hc0 : c = 0 := by
    apply toE_injective
    have h2 := sum_gE_weight h1 2
    simp only [Fin.reduceEq, ite_false, ite_true] at h2
    rw [← h2, map_zero]
    apply Finset.sum_eq_zero; intro v hv
    rw [hg v, hq v (congrArg Fin.val (Finset.mem_filter.mp hv).2), map_zero]
  set r : Fin 4 → K := fun n ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹
  obtain ⟨Cfn, hCfn⟩ : ∃ Cfn : Fin 5 → Fin 5 → K, ∀ i j, Cfn i j = zeroDiagMat (fun n ↦ g (singV n)) i j :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Bfn, hBfn⟩ : ∃ Bfn : Fin 5 → Fin 5 → K, ∀ i j, Bfn i j = zeroDiagMat r i j :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hCmat_eq : zeroDiagMat (fun n ↦ g (singV n)) =
      zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) := by
    congr 1; funext n; fin_cases n
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  have hCB_sum : ∀ i j : Fin 5, ∑ k : Fin 5, Cfn i k * Bfn k j = if i = j then 1 else 0 := by
    intro i j
    have hCB : zeroDiagMat (fun n ↦ g (singV n)) * zeroDiagMat r = 1 := by
      rw [hCmat_eq]; exact (zeroDiagMat_zeta_inv ha hζ).1
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) K ↦ M i j) hCB
    simpa [Matrix.mul_apply, Matrix.one_apply, hCfn, hBfn] using h
  have hBC_sum : ∀ i j : Fin 5, ∑ k : Fin 5, Bfn i k * Cfn k j = if i = j then 1 else 0 := by
    intro i j
    have hBC : zeroDiagMat r * zeroDiagMat (fun n ↦ g (singV n)) = 1 := by
      rw [hCmat_eq]; exact (zeroDiagMat_zeta_inv ha hζ).2
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) K ↦ M i j) hBC
    simpa [Matrix.mul_apply, Matrix.one_apply, hCfn, hBfn] using h
  -- `ZForm` simplifies to `-∑ k, Cfn j k * X (singInit k)`
  have hZ_eq : ∀ j : Fin 5,
      ZForm (gE P a b c d) j =
        -∑ k : Fin 5, C (toE (Cfn j k)) * X (singInit k) := by
    intro j
    have hge : gE P a b c d = fun w ↦ toE (g w) := funext hg
    rw [hge, ZForm_eq_sum_init]
    have hzero : ∀ M : Cube.InitialVertex 4, weight M.val ≠ 1 →
        (if M.val j = false then -g (Fin.removeNth j M.val) else 0) = 0 := by
      intro M hM
      split_ifs with hMj
      · rw [neg_eq_zero]
        have hrem_w : weight (Fin.removeNth j M.val : Vertex 4) = weight M.val := by
          have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
            rw [← hMj, Fin.insertNth_self_removeNth]
          have := Cube.CountingCompletion.weight_insertNth j false (Fin.removeNth j M.val)
          rw [hins] at this; simpa using this.symm
        have hlt := M.property
        have hcases : weight (Fin.removeNth j M.val : Vertex 4) = 0 ∨
            weight (Fin.removeNth j M.val : Vertex 4) = 2 ∨
            weight (Fin.removeNth j M.val : Vertex 4) = 3 := by omega
        rcases hcases with h0 | h2 | h3
        · rw [eq_bot4V_of_weight_zero _ h0]; exact hgbot
        · exact hq _ h2
        · rw [← lagW3_lagW3Idx _ h3]; exact ht _
      · rfl
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1)]
    have hpart2 : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ ¬ weight M.val = 1),
        C (toE (if M.val j = false then -g (Fin.removeNth j M.val) else 0)) * X M = 0 := by
      apply Finset.sum_eq_zero; intro M hM
      rw [hzero M (Finset.mem_filter.mp hM).2, map_zero, map_zero, zero_mul]
    rw [hpart2, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun M _ ↦ singInitIdx M) (fun _ _ ↦ Finset.mem_univ _)
      (fun M₁ hM₁ M₂ hM₂ he ↦ by
        rw [← singInit_singInitIdx M₁ (Finset.mem_filter.mp hM₁).2,
            ← singInit_singInitIdx M₂ (Finset.mem_filter.mp hM₂).2, he])
      (fun k _ ↦ ⟨singInit k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit k⟩,
        singInitIdx_singInit k⟩)
      (fun M hM ↦ ?_)
    have hMw := (Finset.mem_filter.mp hM).2
    have hMeq : M = singInit (singInitIdx M) := (singInit_singInitIdx M hMw).symm
    conv_lhs => rw [hMeq]
    set k := singInitIdx M
    by_cases hjk : j = k
    · subst hjk; simp [singInit, hCfn, zeroDiagMat]
    · have hf : (singInit k).val j = false := by simp [singInit, hjk]
      have hrem : (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) :=
        removeNth_singInit_eq' j k hjk
      simp only [hf, ite_true, hrem, hCfn, zeroDiagMat, hjk, ite_false, map_neg]
      ring
  -- Invertible linear change of variables `Φ, Ψ` on `DevRing K`
  set Φ : DevRing K →+* DevRing K :=
    eval₂Hom C (fun M ↦ if weight M.val = 1 then
      -∑ k : Fin 5, C (toE (Bfn (singInitIdx M) k)) * X (singInit k) else X M)
  set Ψ : DevRing K →+* DevRing K :=
    eval₂Hom C (fun M ↦ if weight M.val = 1 then
      -∑ k : Fin 5, C (toE (Cfn (singInitIdx M) k)) * X (singInit k) else X M)
  have hΨΦ : ∀ p : DevRing K, Ψ (Φ p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C e => simp [Φ, Ψ]
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ M ih =>
      rw [map_mul, map_mul, ih]
      refine congrArg (p₁ * ·) ?_
      by_cases hM : weight M.val = 1
      · simp only [Φ, eval₂Hom_X', hM, ite_true, map_neg, map_sum, map_mul,
          Ψ, eval₂Hom_C, weight_singInit, singInitIdx_singInit]
        have hstep1 : -∑ k : Fin 5, C (toE (Bfn (singInitIdx M) k)) *
              (-∑ m : Fin 5, C (toE (Cfn k m)) * X (singInit m)) =
            ∑ k : Fin 5, ∑ m : Fin 5, C (toE (Bfn (singInitIdx M) k)) *
              (C (toE (Cfn k m)) * X (singInit m)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]; ring
        rw [hstep1, Finset.sum_comm]
        have hinner : ∀ m : Fin 5,
            ∑ k : Fin 5, C (toE (Bfn (singInitIdx M) k)) *
              (C (toE (Cfn k m)) * X (singInit m)) =
            C (toE (if singInitIdx M = m then 1 else 0)) * X (singInit m) := fun m ↦ by
          calc ∑ k : Fin 5, C (toE (Bfn (singInitIdx M) k)) *
                (C (toE (Cfn k m)) * X (singInit m))
              = (∑ k : Fin 5, C (toE (Bfn (singInitIdx M) k * Cfn k m))) * X (singInit m) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_mul, mul_assoc]
            _ = C (toE (∑ k : Fin 5, Bfn (singInitIdx M) k * Cfn k m)) * X (singInit m) := by
                rw [← map_sum, ← map_sum]
            _ = C (toE (if singInitIdx M = m then 1 else 0)) * X (singInit m) := by
                rw [hBC_sum]
        simp_rw [hinner]
        rw [Finset.sum_eq_single (singInitIdx M)]
        · simp [singInit_singInitIdx M hM]
        · intro m _ hm; simp [Ne.symm hm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [Φ, Ψ, eval₂Hom_X', hM, ite_false]
  -- Action of `Φ` on `ZForm`, `UForm`, `LOneStep`
  have hΦZ : ∀ j : Fin 5, Φ (ZForm (gE P a b c d) j) = X (singInit j) := by
    intro j
    rw [hZ_eq j]
    simp only [map_neg, map_sum, map_mul, Φ, eval₂Hom_C, eval₂Hom_X', weight_singInit, ite_true,
      singInitIdx_singInit]
    have hstep1 : -∑ k : Fin 5, C (toE (Cfn j k)) *
          (-∑ m : Fin 5, C (toE (Bfn k m)) * X (singInit m)) =
        ∑ k : Fin 5, ∑ m : Fin 5, C (toE (Cfn j k)) * (C (toE (Bfn k m)) * X (singInit m)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    rw [hstep1, Finset.sum_comm]
    have hinner : ∀ m : Fin 5,
        ∑ k : Fin 5, C (toE (Cfn j k)) * (C (toE (Bfn k m)) * X (singInit m)) =
        C (toE (if j = m then 1 else 0)) * X (singInit m) := fun m ↦ by
      calc ∑ k : Fin 5, C (toE (Cfn j k)) * (C (toE (Bfn k m)) * X (singInit m))
          = (∑ k : Fin 5, C (toE (Cfn j k * Bfn k m))) * X (singInit m) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_mul, mul_assoc]
        _ = C (toE (∑ k : Fin 5, Cfn j k * Bfn k m)) * X (singInit m) := by
            rw [← map_sum, ← map_sum]
        _ = C (toE (if j = m then 1 else 0)) * X (singInit m) := by
            rw [hCB_sum]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hΦU_bot : ∀ i : Fin 5, Φ (UForm (gE P a b c d) i bot4V) =
      -∑ n : Fin 4, C (toE (r n)) * X (singInit (i.succAbove n)) := by
    intro i
    have hw := insertNth_true_bot4V_lt i
    have heq := insertNth_true_bot4V_eq i
    simp only [UForm, hw, dite_true, heq, Φ, eval₂Hom_X', weight_singInit, ite_true,
      singInitIdx_singInit]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hBfn, zeroDiagMat, ite_true, map_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun k hk ↦ ell i k) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ he ↦ by
        rw [← succAbove_ell i k₁ (Finset.ne_of_mem_erase hk₁),
            ← succAbove_ell i k₂ (Finset.ne_of_mem_erase hk₂), he])
      (fun n _ ↦ ⟨i.succAbove n, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i n, Finset.mem_univ _⟩,
        ell_succAbove i n⟩)
      (fun k hk ↦ ?_)
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp [hki.symm, succAbove_ell i k hki]
  have hΦU_w3 : ∀ (i : Fin 5) (n : Fin 4),
      Φ (UForm (gE P a b c d) i (lagW3 n)) = X (singInit (i.succAbove n)) := by
    intro i n
    have hnotlt : ¬ weight (Fin.insertNth i true (lagW3 n) : Vertex 5) < 4 := by
      rw [weight_insertNth_true_lt4_iff, weight_lagW3]; decide
    simp only [UForm, hnotlt, dite_false, lagW3_ne_top4V, ite_false,
      missCoord_insertNth_true_lagW3, hΦZ]
  have hΦU_mid : ∀ (i : Fin 5) (v : Vertex 4) (h12 : 1 ≤ weight v ∧ weight v ≤ 2),
      Φ (UForm (gE P a b c d) i v) = X ⟨Fin.insertNth i true v, weight_insertNth_true_le_three h12.2 i⟩ := by
    intro i v h12
    have hlt := weight_insertNth_true_le_three h12.2 i
    have hw_ne1 : weight (Fin.insertNth i true v : Vertex 5) ≠ 1 := by
      have := Cube.CountingCompletion.weight_insertNth i true v
      simp at this; omega
    simp only [UForm, hlt, dite_true, Φ, eval₂Hom_X', hw_ne1, ite_false]
  -- Support set `V_i` of `Φ (UForm i)`
  set Vset : Fin 5 → Cube.InitialVertex 4 → Prop := fun i M ↦
    (weight M.val = 1 ∧ M ≠ singInit i) ∨ (2 ≤ weight M.val ∧ M.val i = true)
  have hnot_all_V : ∀ M : Cube.InitialVertex 4, ∃ i : Fin 5, ¬ Vset i M := by
    intro M
    by_cases h0 : weight M.val = 0
    · exact ⟨0, by simp [Vset, h0]⟩
    · by_cases h1w : weight M.val = 1
      · refine ⟨singInitIdx M, fun h ↦ ?_⟩
        rcases h with ⟨_, hne⟩ | ⟨hge, _⟩
        · exact hne (singInit_singInitIdx M h1w).symm
        · omega
      · obtain ⟨i, hi⟩ := exists_false_of_initial_vertex M
        exact ⟨i, by simp [Vset, h1w, hi]⟩
  have hpderiv_ΦU : ∀ (i : Fin 5) (M : Cube.InitialVertex 4), ¬ Vset i M →
      ∀ v : Vertex 4, v ≠ top4V → pderiv M (Φ (UForm (gE P a b c d) i v)) = 0 := by
    intro i M hMV v hvt
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
    by_cases hw0 : weight v = 0
    · rw [eq_bot4V_of_weight_zero v hw0, hΦU_bot i, map_neg, map_sum, neg_eq_zero]
      apply Finset.sum_eq_zero; intro n _
      rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right]
      · simp
      · intro he; subst he; apply hMV; left
        exact ⟨weight_singInit _, fun he2 ↦ Fin.succAbove_ne i n (by
          have := congrArg singInitIdx he2; simp [singInitIdx_singInit] at this)⟩
    · by_cases hw3 : weight v = 3
      · rw [← lagW3_lagW3Idx v hw3, hΦU_w3 i, pderiv_X, Pi.single_apply, ite_eq_right]
        intro he; subst he; apply hMV; left
        exact ⟨weight_singInit _, fun he2 ↦ Fin.succAbove_ne i (lagW3Idx v) (by
          have := congrArg singInitIdx he2; simp [singInitIdx_singInit] at this)⟩
      · have h12 : 1 ≤ weight v ∧ weight v ≤ 2 := ⟨by omega, by omega⟩
        rw [hΦU_mid i v h12, pderiv_X, Pi.single_apply, ite_eq_right]
        intro he; apply hMV; right
        have hMval : M.val = Fin.insertNth i true v := congrArg Subtype.val he.symm
        refine ⟨?_, by rw [hMval]; simp⟩
        rw [hMval]
        have := Cube.CountingCompletion.weight_insertNth i true v
        simp at this; omega
  -- Exact expansion of `Φ (LOneStep i)` in the 14 distinct variables of `V_i`
  have hΦL_eq : ∀ i : Fin 5,
      Φ (LOneStep P a b c d i) =
        (∑ n : Fin 4, C (toE (hK P (lagW3 n) - r n)) * X (singInit (i.succAbove n))) +
        ∑ v : MidVertex4,
          C (toE (hK P v.val)) * X ⟨Fin.insertNth i true v.val, weight_insertNth_true_le_three v.property.2 i⟩ := by
    intro i
    rw [LOneStep, LForm, map_sum]
    have hpart : (Finset.univ : Finset {v : Vertex 4 // v ≠ top4V}) =
        {⟨bot4V, by decide⟩} ∪
        (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ 1 ≤ weight v.val ∧ weight v.val ≤ 2) ∪
         Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      have hle := Cube.CountingCompletion.weight_le v.val
      have hne4 : weight v.val ≠ 4 := fun h4 ↦
        v.property ((Cube.CountingCompletion.weight_eq_dimension v.val).mp h4)
      by_cases hw0 : weight v.val = 0
      · left; exact Subtype.ext (eq_bot4V_of_weight_zero v.val hw0)
      · by_cases hw3 : weight v.val = 3
        · right; right; exact hw3
        · right; left; omega
    have hd1 : Disjoint ({⟨bot4V, by decide⟩} : Finset {v : Vertex 4 // v ≠ top4V})
        (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ 1 ≤ weight v.val ∧ weight v.val ≤ 2) ∪
         Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3)) := by
      rw [Finset.disjoint_singleton_left]
      simp [show weight bot4V = 0 by decide]
    have hd2 : Disjoint
        (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ 1 ≤ weight v.val ∧ weight v.val ≤ 2))
        (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3)) := by
      rw [Finset.disjoint_filter]; intro v _ h1' h2'; omega
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have hbot_term : Φ (C (toE (hK P bot4V)) * UForm (gE P a b c d) i bot4V) =
        -∑ n : Fin 4, C (toE (r n)) * X (singInit (i.succAbove n)) := by
      rw [map_mul, eval₂Hom_C, hK_bot hQ h1, map_one, map_one, one_mul, hΦU_bot i]
    have hw3_term : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3),
        Φ (C (toE (hK P v.val)) * UForm (gE P a b c d) i v.val) =
        ∑ n : Fin 4, C (toE (hK P (lagW3 n))) * X (singInit (i.succAbove n)) := by
      refine Finset.sum_bij (fun v _ ↦ lagW3Idx v.val) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ he ↦ Subtype.ext (by
          rw [← lagW3_lagW3Idx v₁.val (Finset.mem_filter.mp hv₁).2,
              ← lagW3_lagW3Idx v₂.val (Finset.mem_filter.mp hv₂).2, he]))
        (fun n _ ↦ ⟨⟨lagW3 n, lagW3_ne_top4V n⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_lagW3 n⟩, lagW3Idx_lagW3 n⟩)
        (fun v hv ↦ ?_)
      have heq := lagW3_lagW3Idx v.val (Finset.mem_filter.mp hv).2
      rw [map_mul, eval₂Hom_C, ← heq, hΦU_w3 i, lagW3Idx_lagW3]
    have hmid_term : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ 1 ≤ weight v.val ∧ weight v.val ≤ 2),
        Φ (C (toE (hK P v.val)) * UForm (gE P a b c d) i v.val) =
        ∑ v : MidVertex4,
          C (toE (hK P v.val)) * X ⟨Fin.insertNth i true v.val, weight_insertNth_true_le_three v.property.2 i⟩ := by
      refine Finset.sum_bij (fun v hv ↦ (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : MidVertex4))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ he ↦ Subtype.ext (congrArg (Subtype.val : MidVertex4 → Vertex 4) he))
        (fun v _ ↦ ⟨⟨v.val, fun ht ↦ by have := v.property.2; rw [ht, weight_top4V] at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩, Subtype.ext rfl⟩)
        (fun v hv ↦ ?_)
      rw [map_mul, eval₂Hom_C, hΦU_mid i v.val (Finset.mem_filter.mp hv).2]
    rw [hbot_term, hw3_term, hmid_term]
    have hsub : -∑ n : Fin 4, C (toE (r n)) * X (singInit (i.succAbove n)) +
        ∑ n : Fin 4, C (toE (hK P (lagW3 n))) * X (singInit (i.succAbove n)) =
        ∑ n : Fin 4, C (toE (hK P (lagW3 n) - r n)) * X (singInit (i.succAbove n)) := by
      rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sub, map_sub, sub_mul]
    linear_combination hsub
  -- `Φ (LOneStep i) = 0` is independent of `i`; hence `Φ (LOneStep i) ≠ 0` for all `i`
  have hΦL_ne : ∀ i : Fin 5, Φ (LOneStep P a b c d i) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hLne
    have hΦi₀ : Φ (LOneStep P a b c d i₀) ≠ 0 := fun h0 ↦ hi₀ (by rw [← hΨΦ (LOneStep P a b c d i₀), h0, map_zero])
    have hcoeff_ne : (∃ n : Fin 4, hK P (lagW3 n) ≠ r n) ∨
        (∃ v : MidVertex4, hK P v.val ≠ 0) := by
      by_contra hall; push Not at hall
      apply hΦi₀
      rw [hΦL_eq i₀]
      have hs1 : ∑ n : Fin 4, C (toE (hK P (lagW3 n) - r n)) * X (singInit (i₀.succAbove n)) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by rw [hall.1 n, sub_self, map_zero, map_zero, zero_mul]
      have hs2 : ∑ v : MidVertex4,
          C (toE (hK P v.val)) *
            (X (⟨Fin.insertNth i₀ true v.val, weight_insertNth_true_le_three v.property.2 i₀⟩ :
              Cube.InitialVertex 4) : DevRing K) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [hall.2 v, map_zero, map_zero, zero_mul]
      rw [hs1, hs2, add_zero]
    intro i hLi0
    rcases hcoeff_ne with ⟨n, hn⟩ | ⟨v, hvnz⟩
    · have h0 := congrArg (pderiv (singInit (i.succAbove n))) hLi0
      rw [hΦL_eq i, map_zero, map_add, map_sum, map_sum] at h0
      have hs1 : ∑ m : Fin 4, pderiv (singInit (i.succAbove n))
          (C (toE (hK P (lagW3 m) - r m)) * X (singInit (i.succAbove m))) =
          C (toE (hK P (lagW3 n) - r n)) := by
        rw [Finset.sum_eq_single n]
        · simp []
        · intro m _ hmn
          rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right]
          · simp
          · intro he; apply hmn
            have h1' := congrArg singInitIdx he
            simp only [singInitIdx_singInit] at h1'
            exact Fin.succAbove_right_injective h1'
        · intro hn'; exact absurd (Finset.mem_univ n) hn'
      have hs2 : ∑ w : MidVertex4, pderiv (singInit (i.succAbove n))
          (C (toE (hK P w.val)) * X ⟨Fin.insertNth i true w.val, weight_insertNth_true_le_three w.property.2 i⟩) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right]
        · simp
        · intro he
          have hw1 : weight (singInit (i.succAbove n)).val = 1 := weight_singInit _
          have hw2 := congrArg (fun x : Cube.InitialVertex 4 ↦ weight x.val) he
          dsimp only at hw2
          have := Cube.CountingCompletion.weight_insertNth i true w.val
          have hw' := w.property
          simp at this; omega
      rw [hs1, hs2, add_zero] at h0
      exact hn (sub_eq_zero.mp (toE_injective (MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using h0))))
    · set Mv : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v.val, weight_insertNth_true_le_three v.property.2 i⟩
      have h0 := congrArg (pderiv Mv) hLi0
      rw [hΦL_eq i, map_zero, map_add, map_sum, map_sum] at h0
      have hs1 : ∑ m : Fin 4, pderiv Mv
          (C (toE (hK P (lagW3 m) - r m)) * X (singInit (i.succAbove m))) = 0 := by
        apply Finset.sum_eq_zero; intro m _
        rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right]
        · simp
        · intro he
          have hw1 : weight (singInit (i.succAbove m)).val = 1 := weight_singInit _
          have hw2 := congrArg (fun x : Cube.InitialVertex 4 ↦ weight x.val) he
          dsimp only [Mv] at hw2
          have := Cube.CountingCompletion.weight_insertNth i true v.val
          have hv' := v.property
          simp at this; omega
      have hs2 : ∑ w : MidVertex4, pderiv Mv
          (C (toE (hK P w.val)) * X ⟨Fin.insertNth i true w.val, weight_insertNth_true_le_three w.property.2 i⟩) =
          C (toE (hK P v.val)) := by
        rw [Finset.sum_eq_single v]
        · simp [Mv]
        · intro w _ hwv
          rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right]
          · simp
          · intro he; apply hwv; apply Subtype.ext
            have h1' := congrArg (fun x : Cube.InitialVertex 4 ↦ (Fin.removeNth i x.val : Vertex 4)) he
            simpa [Mv] using h1'
        · intro hv'; exact absurd (Finset.mem_univ v) hv'
      rw [hs1, hs2, zero_add] at h0
      exact hvnz (toE_injective (MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using h0)))
  -- `Φ F` is a homogeneous linear form annihilated by `pderiv M` for every `M`, hence `Φ F = 0`
  have hΦF_lin : ∃ f' : Cube.InitialVertex 4 → LayerField K,
      Φ (∑ M : Cube.InitialVertex 4, C (f M) * X M) = ∑ M : Cube.InitialVertex 4, C (f' M) * X M := by
    set f' : Cube.InitialVertex 4 → LayerField K := fun N ↦
      if weight N.val = 1 then
        -∑ k : Fin 5, f (singInit k) * toE (Bfn k (singInitIdx N))
      else f N
    refine ⟨f', ?_⟩
    rw [map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1)]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1)]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hL : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1),
          C (f' M) * X M =
          ∑ m : Fin 5, C (-∑ k : Fin 5, f (singInit k) * toE (Bfn k m)) * X (singInit m) := by
        refine Finset.sum_bij (fun M _ ↦ singInitIdx M) (fun _ _ ↦ Finset.mem_univ _)
          (fun M₁ hM₁ M₂ hM₂ he ↦ by
            rw [← singInit_singInitIdx M₁ (Finset.mem_filter.mp hM₁).2,
                ← singInit_singInitIdx M₂ (Finset.mem_filter.mp hM₂).2, he])
          (fun m _ ↦ ⟨singInit m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit m⟩,
            singInitIdx_singInit m⟩)
          (fun M hM ↦ ?_)
        have hMw := (Finset.mem_filter.mp hM).2
        simp only [f', hMw, ite_true, singInit_singInitIdx M hMw]
      have hR : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1),
          Φ (C (f M) * X M) =
          ∑ k : Fin 5, C (f (singInit k)) * (-∑ m : Fin 5, C (toE (Bfn k m)) * X (singInit m)) := by
        refine Finset.sum_bij (fun M _ ↦ singInitIdx M) (fun _ _ ↦ Finset.mem_univ _)
          (fun M₁ hM₁ M₂ hM₂ he ↦ by
            rw [← singInit_singInitIdx M₁ (Finset.mem_filter.mp hM₁).2,
                ← singInit_singInitIdx M₂ (Finset.mem_filter.mp hM₂).2, he])
          (fun k _ ↦ ⟨singInit k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit k⟩,
            singInitIdx_singInit k⟩)
          (fun M hM ↦ ?_)
        have hMw := (Finset.mem_filter.mp hM).2
        simp only [map_mul, eval₂Hom_C, eval₂Hom_X', hMw, ite_true, Φ, singInit_singInitIdx M hMw]
      rw [hL, hR]
      calc ∑ m : Fin 5, C (-∑ k : Fin 5, f (singInit k) * toE (Bfn k m)) * X (singInit m)
          = -∑ m : Fin 5, ∑ k : Fin 5, C (f (singInit k)) * (C (toE (Bfn k m)) * X (singInit m)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [map_neg, map_sum]
            calc (-∑ k : Fin 5, C (f (singInit k) * toE (Bfn k m))) * X (singInit m)
                = -((∑ k : Fin 5, C (f (singInit k) * toE (Bfn k m))) * X (singInit m)) := by ring
              _ = -∑ k : Fin 5, C (f (singInit k)) * (C (toE (Bfn k m)) * X (singInit m)) := by
                  rw [Finset.sum_mul]
                  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring)
        _ = -∑ k : Fin 5, ∑ m : Fin 5, C (f (singInit k)) * (C (toE (Bfn k m)) * X (singInit m)) := by
            rw [Finset.sum_comm]
        _ = ∑ k : Fin 5, C (f (singInit k)) * (-∑ m : Fin 5, C (toE (Bfn k m)) * X (singInit m)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum]; ring
    · refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hne : ¬ weight M.val = 1 := (Finset.mem_filter.mp hM).2
      simp [f', Φ, hne]
  obtain ⟨f', hf'⟩ := hΦF_lin
  have hΦC : ∀ e : LayerField K, Φ (C e) = C e := fun e ↦ eval₂Hom_C _ _ e
  have hf'_zero : ∀ M : Cube.InitialVertex 4, f' M = 0 := by
    intro M
    obtain ⟨i, hMV⟩ := hnot_all_V M
    have hEq := congrArg (fun p ↦ pderiv M (Φ p)) (hQF i)
    rw [map_mul, Derivation.leibniz, hf'] at hEq
    have hQ0 : pderiv M (Φ (QOneStep P a b c d i)) = 0 := by
      rw [QOneStep, Q_poly, eval₂_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro u hu
      rw [eval₂_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro v hv
      have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
      have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
      simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_mul]
      rw [hΦC, mul_assoc, pderiv_C_mul, Derivation.leibniz,
        hpderiv_ΦU i M hMV u hut, hpderiv_ΦU i M hMV v hvt]
      simp
    have hL0 : pderiv M (Φ (LOneStep P a b c d i)) = 0 := by
      rw [LOneStep, LForm, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro v _
      rw [map_mul, hΦC, pderiv_C_mul, hpderiv_ΦU i M hMV v.val v.property]
      simp
    have hF' : pderiv M (∑ N : Cube.InitialVertex 4, C (f' N) * X N) = C (f' M) := by
      rw [map_sum, Finset.sum_eq_single M]
      · simp
      · intro N _ hNM; rw [pderiv_C_mul, pderiv_X, Pi.single_apply, ite_eq_right hNM]; simp
      · intro hm; exact absurd (Finset.mem_univ M) hm
    rw [hQ0, hL0, hF', smul_zero, add_zero, smul_eq_mul] at hEq
    have hC0 : C (f' M) = (0 : DevRing K) := (mul_eq_zero.mp hEq.symm).resolve_left (hΦL_ne i)
    exact MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using hC0)
  have hΦQ0 : Φ (QOneStep P a b c d 0) = 0 := by
    have h := congrArg Φ (hQF 0)
    rw [map_mul, hf'] at h
    have hsum0 : (∑ M : Cube.InitialVertex 4, C (f' M) * X M : DevRing K) = 0 :=
      Finset.sum_eq_zero fun M _ ↦ by rw [hf'_zero M, map_zero, zero_mul]
    rw [hsum0, mul_zero] at h
    exact h
  have hQ_subK : eval₂ C (update X bot4V (-(∑ n : Fin 4, C (r n) * X (lagW3 n)))) (Q_poly P) = 0 :=
    Q_subK_eq_zero_of_ΦQ0 hΦC (hΦU_bot 0) (hΦU_w3 0) (hΦU_mid 0) hΦQ0
  obtain ⟨hh_w3, hh_mid⟩ := hK_eq_of_Q_subK_eq_zero hQ h1 hg hζ hp0 hp1 hp2 hp3 hq ht hc0 hgbot r hQ_subK
  -- Contradicts `Φ (LOneStep 0) ≠ 0`
  apply hΦL_ne 0
  rw [hΦL_eq 0]
  have hs1 : ∑ n : Fin 4, C (toE (hK P (lagW3 n) - r n)) * X (singInit ((0 : Fin 5).succAbove n)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hh_w3 n, sub_self, map_zero, map_zero, zero_mul]
  have hs2 : ∑ v : MidVertex4,
      C (toE (hK P v.val)) *
        (X (⟨Fin.insertNth 0 true v.val, weight_insertNth_true_le_three v.property.2 0⟩ :
          Cube.InitialVertex 4) : DevRing K) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hh_mid v.val v.property.1 v.property.2, map_zero, map_zero, zero_mul]
  rw [hs1, hs2, add_zero]

end NonzeroSingletonsExclusion

section SparseClassifications

variable {K : Type*} [Field K]

/-- Helper to expand a `4 × 4` determinant explicitly. -/
private theorem det_fin4 (A : Matrix (Fin 4) (Fin 4) K) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
    pow_zero, pow_succ, neg_one_mul, one_mul,
    Fin.succAbove_zero]
  simp only [show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide]
  ring

/-- Exactly three nonzero singletons are impossible under `∀ i, HasLeftKernel g i`. -/
private theorem not_three_nonzero_singletons {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hsum : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hker : ∀ i : Fin 5, HasLeftKernel g i) :
    ¬ ((g (singV 0) = 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) = 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) = 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) = 0)) := by
  have hp0_case : ∀ {g' : Vertex 4 → K},
      g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3) = a →
      (∀ i : Fin 5, HasLeftKernel g' i) →
      g' (singV 0) = 0 → g' (singV 1) ≠ 0 → g' (singV 2) ≠ 0 → g' (singV 3) ≠ 0 → False := by
    intro g' hsum' hker' h0 h1 h2 h3
    have hd := det_four_eq_zero_of_hasLeftKernel (hker' 0)
      ![singInit 1, singInit 2, singInit 3, singInit 4] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 1 = true by decide, show (singInit 1).val 2 = false by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (singInit 3).val 1 = false by decide, show (singInit 3).val 2 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (singInit 4).val 1 = false by decide, show (singInit 4).val 2 = false by decide,
      show (singInit 4).val 3 = false by decide, show (singInit 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 2 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 2 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 3 (singInit 4).val : Vertex 4) = singV 3 by decide] at hd
    have hfac : g' (singV 1) * g' (singV 2) * g' (singV 3) * a = 0 := by
      linear_combination -hd - g' (singV 1) * g' (singV 2) * g' (singV 3) * (hsum' - h0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) ha hfac
  have hp1_case : ∀ {g' : Vertex 4 → K},
      (∀ i : Fin 5, HasLeftKernel g' i) →
      g' (singV 0) ≠ 0 → g' (singV 1) = 0 → g' (singV 2) ≠ 0 → g' (singV 3) ≠ 0 → False := by
    intro g' hker' h0 h1 h2 h3
    have hd := det_four_eq_zero_of_hasLeftKernel (hker' 2)
      ![singInit 0, singInit 1, singInit 3, singInit 4] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 1 = false by decide,
      show (singInit 0).val 3 = false by decide, show (singInit 0).val 4 = false by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 3).val 0 = false by decide, show (singInit 3).val 1 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (singInit 4).val 0 = false by decide, show (singInit 4).val 1 = false by decide,
      show (singInit 4).val 3 = false by decide, show (singInit 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 0 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 3 (singInit 4).val : Vertex 4) = singV 3 by decide, h1] at hd
    have hfac : g' (singV 0) ^ 2 * g' (singV 2) * g' (singV 3) = 0 := by linear_combination -hd
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) h2) h3 hfac
  have hsum_rev : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) +
      (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) = a := by
    simp only [Function.comp_def, revVertex_singV,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum
  rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
  · exact hp0_case hsum hker h0 h1 h2 h3
  · exact hp1_case hker h0 h1 h2 h3
  · exact hp1_case (hasLeftKernel_rev hker)
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0)
  · exact hp0_case hsum_rev (hasLeftKernel_rev hker)
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0)

/-- Support `{0, 1}` two-singleton classification. -/
private theorem two_sing_01 {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 1) = a := by linear_combination hsum1 - hp2 - hp3
  -- From `W_4`: `q02 = q12 = 0`
  have hq02_12 : g (pairV 0 2) = 0 ∧ g (pairV 1 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs0 := kernel_sing_eq hk4 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp2, mul_zero] at hs0 hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp1
    have h123 : k 1 + k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : k 0 * a = 0 := by
        linear_combination hs1 - g (singV 1) * (h123 - h01) - k 0 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk1 : k 1 = 0 := by linear_combination h01 - hk0
    have hk23 : k 2 + k 3 = 0 := by linear_combination h123 - hk1
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h2 : k 2 = 0 := by linear_combination hk23 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInit 0 2) (by decide)
    have hp12 := hkeq (pairInit 1 2) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 2).val 2 = true by decide, show (pairInit 0 2).val 3 = false by decide,
      show (pairInit 1 2).val 2 = true by decide, show (pairInit 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide] at hp02 hp12
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk3nz, (mul_eq_zero.mp hp12).resolve_left hk3nz⟩
  -- From `W_3`: `q03 = q13 = 0`
  have hq03_13 : g (pairV 0 3) = 0 ∧ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk3 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk3 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
      hp2, mul_zero] at hs0 hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp1
    have h124 : k 1 + k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : k 0 * a = 0 := by
        linear_combination hs1 - g (singV 1) * (h124 - h01) - k 0 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk1 : k 1 = 0 := by linear_combination h01 - hk0
    have hk24 : k 2 + k 4 = 0 := by linear_combination h124 - hk1
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h4 : k 4 = 0 := by linear_combination hk24 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp04 := hkeq (pairInit 0 4) (by decide)
    have hp14 := hkeq (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk3, zero_mul, zero_add, add_zero,
      show (pairInit 0 4).val 2 = false by decide, show (pairInit 0 4).val 4 = true by decide,
      show (pairInit 1 4).val 2 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 2 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp04 hp14
    exact ⟨(mul_eq_zero.mp hp04).resolve_left hk2nz, (mul_eq_zero.mp hp14).resolve_left hk2nz⟩
  -- From `W_0` minor on `{2}, {3,4}, {2,4}, {2,3}`: `q23 = 0`
  have hq23 : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 0)
      ![singInit 2, pairInit 3 4, pairInit 2 4, pairInit 2 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (pairInit 3 4).val 1 = false by decide, show (pairInit 3 4).val 2 = false by decide,
      show (pairInit 3 4).val 3 = true by decide, show (pairInit 3 4).val 4 = true by decide,
      show (pairInit 2 4).val 1 = false by decide, show (pairInit 2 4).val 2 = true by decide,
      show (pairInit 2 4).val 3 = false by decide, show (pairInit 2 4).val 4 = true by decide,
      show (pairInit 2 3).val 1 = false by decide, show (pairInit 2 3).val 2 = true by decide,
      show (pairInit 2 3).val 3 = true by decide, show (pairInit 2 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInit 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 2 3).val : Vertex 4) = pairV 2 3 by decide,
      hp2, hq02_12.2, hq03_13.2] at hd
    have hfac : g (singV 1) * g (pairV 2 3) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hp1)
  have hq01 : g (pairV 0 1) = c := by
    linear_combination hsum2 - hq02_12.1 - hq03_13.1 - hq02_12.2 - hq03_13.2 - hq23
  refine ⟨0, 1, by decide, hp0, hp1, huv, fun k hk0 hk1 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · exact hp2
    · exact hp3
  · rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01, hq02_12.1, hq03_13.1, hq02_12.2, hq03_13.2, hq23,
        show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
        show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
        show pairV 2 3 ≠ pairV 0 1 by decide]
  · fin_cases k <;> assumption

/-- Support `{0, 2}` two-singleton classification. -/
private theorem two_sing_02 {g : Vertex 4 → K} {a c d : K}
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) = 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp2 (ht1 hne).2.1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 2) = a := by linear_combination hsum1 - hp1 - hp3
  -- From `W_1`: `q03 = q23 = 0`
  have hq03_23 : g (pairV 0 3) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk1, hknz, hkeq⟩ := hker 1
    have hs0 := kernel_sing_eq hk1 hkeq 0 (by decide)
    have hs2 := kernel_sing_eq hk1 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq hk1 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk1, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide,
      show ell 0 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp3, mul_zero] at hs0 hs2 hs3
    have h34 : k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp2
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2 : k 2 = 0 := by linear_combination h234 - h34
    have hk0 : k 0 = 0 := by
      rw [hk2, zero_mul, add_zero] at hs3
      exact (mul_eq_zero.mp hs3).resolve_right hp2
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp04 := hkeq (pairInit 0 4) (by decide)
    have hp24 := hkeq (pairInit 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInit 0 4).val 3 = false by decide, show (pairInit 0 4).val 4 = true by decide,
      show (pairInit 2 4).val 3 = false by decide, show (pairInit 2 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp04 hp24
    exact ⟨(mul_eq_zero.mp hp04).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  -- From `W_2`: `q13 = 0`
  have hq13 : g (pairV 1 3) = 0 := by
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk2 hkeq 1 (by decide)
    have hs3 := kernel_sing_eq hk2 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp3, mul_zero] at hs0 hs1 hs3
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk1 : k 1 = 0 := by
      rw [hk0, zero_mul, zero_add] at hs3
      exact (mul_eq_zero.mp hs3).resolve_right hp2
    have h34 : k 3 + k 4 = 0 := by
      rw [hk1, zero_mul, zero_add] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp14 := hkeq (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInit 1 4).val 3 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp14
    exact (mul_eq_zero.mp hp14).resolve_left hk3nz
  -- From `W_3`: `q01 = 0`
  have hq01 : g (pairV 0 1) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk3 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk3 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
      hp1, mul_zero] at hs0 hs1 hs2
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs2).resolve_right hp2
    have h12 : k 1 + k 2 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h1 : k 1 = 0 := by linear_combination h12 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp01 := hkeq (pairInit 0 1) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 1).val 1 = true by decide, show (pairInit 0 1).val 2 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide] at hp01
    exact (mul_eq_zero.mp hp01).resolve_left hk2nz
  -- From `W_4`: `q12 = 0`
  have hq12 : g (pairV 1 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs0 := kernel_sing_eq hk4 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp1, mul_zero] at hs0 hs1 hs2
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk3 : k 3 = 0 := (mul_eq_zero.mp hs2).resolve_right hp2
    have h12 : k 1 + k 2 = 0 := by
      rw [hk3, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h1 : k 1 = 0 := by linear_combination h12 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp13 := hkeq (pairInit 1 3) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 1 3).val 1 = true by decide, show (pairInit 1 3).val 2 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInit 1 3).val : Vertex 4) = pairV 1 2 by decide] at hp13
    exact (mul_eq_zero.mp hp13).resolve_left hk2nz
  have hq02 : g (pairV 0 2) = c := by
    linear_combination hsum2 - hq01 - hq03_23.1 - hq12 - hq13 - hq03_23.2
  refine ⟨0, 2, by decide, hp0, hp2, huv, fun k hk0 hk2 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact hp1
    · exact absurd rfl hk2
    · exact hp3
  · rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01, hq02, hq03_23.1, hq12, hq13, hq03_23.2,
        show pairV 0 1 ≠ pairV 0 2 by decide, show pairV 0 3 ≠ pairV 0 2 by decide,
        show pairV 1 2 ≠ pairV 0 2 by decide, show pairV 1 3 ≠ pairV 0 2 by decide,
        show pairV 2 3 ≠ pairV 0 2 by decide]
  · fin_cases k <;> assumption

/-- Support `{0, 3}` two-singleton classification. -/
private theorem two_sing_03 {g : Vertex 4 → K} {a c d : K}
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) = 0)
    (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) ≠ 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp3 (ht1 hne).2.2
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 3) = a := by linear_combination hsum1 - hp1 - hp2
  -- From `W_1`: `q02 = q23 = 0`
  have hq02_23 : g (pairV 0 2) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk1, hknz, hkeq⟩ := hker 1
    have hs0 := kernel_sing_eq hk1 hkeq 0 (by decide)
    have hs3 := kernel_sing_eq hk1 hkeq 3 (by decide)
    have hs4 := kernel_sing_eq hk1 hkeq 4 (by decide)
    simp only [Fin.sum_univ_five, hk1, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide,
      show ell 0 4 = 3 by decide, show ell 2 4 = 3 by decide, show ell 3 4 = 3 by decide,
      hp2, mul_zero] at hs0 hs3 hs4
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs3).resolve_right hp3
    have h23 : k 2 + k 3 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : (k 0 + (k 2 + k 3)) * g (singV 3) = 0 := by linear_combination hs4
      rw [h23, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hp3
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h2 : k 2 = 0 := by linear_combination h23 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInit 0 2) (by decide)
    have hp24 := hkeq (pairInit 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 2).val 2 = true by decide, show (pairInit 0 2).val 3 = false by decide,
      show (pairInit 2 4).val 2 = true by decide, show (pairInit 2 4).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp02 hp24
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  -- From `W_2`: `q01 = q13 = 0`
  have hq01_13 : g (pairV 0 1) = 0 ∧ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk2 hkeq 1 (by decide)
    have hs3 := kernel_sing_eq hk2 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp2, mul_zero] at hs0 hs1 hs3
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs3).resolve_right hp3
    have h13 : k 1 + k 3 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h1 : k 1 = 0 := by linear_combination h13 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp01 := hkeq (pairInit 0 1) (by decide)
    have hp14 := hkeq (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk2, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 1).val 1 = true by decide, show (pairInit 0 1).val 3 = false by decide,
      show (pairInit 1 4).val 1 = true by decide, show (pairInit 1 4).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp01 hp14
    exact ⟨(mul_eq_zero.mp hp01).resolve_left hk3nz, (mul_eq_zero.mp hp14).resolve_left hk3nz⟩
  -- From `W_0` minor on `{3}, {2,3}, {1,3}, {1,2}`: `q12 = 0`
  have hq12 : g (pairV 1 2) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 0)
      ![singInit 3, pairInit 2 3, pairInit 1 3, pairInit 1 2] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 3).val 1 = false by decide, show (singInit 3).val 2 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (pairInit 2 3).val 1 = false by decide, show (pairInit 2 3).val 2 = true by decide,
      show (pairInit 2 3).val 3 = true by decide, show (pairInit 2 3).val 4 = false by decide,
      show (pairInit 1 3).val 1 = true by decide, show (pairInit 1 3).val 2 = false by decide,
      show (pairInit 1 3).val 3 = true by decide, show (pairInit 1 3).val 4 = false by decide,
      show (pairInit 1 2).val 1 = true by decide, show (pairInit 1 2).val 2 = true by decide,
      show (pairInit 1 2).val 3 = false by decide, show (pairInit 1 2).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 2 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 2 3).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInit 1 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 1 3).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hp2, hq02_23.2, hq01_13.2] at hd
    have hfac : g (singV 3) * g (pairV 1 2) ^ 3 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hp3)
  have hq03 : g (pairV 0 3) = c := by
    linear_combination hsum2 - hq01_13.1 - hq02_23.1 - hq12 - hq01_13.2 - hq02_23.2
  refine ⟨0, 3, by decide, hp0, hp3, huv, fun k hk0 hk3 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact hp1
    · exact hp2
    · exact absurd rfl hk3
  · rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01_13.1, hq02_23.1, hq03, hq12, hq01_13.2, hq02_23.2,
        show pairV 0 1 ≠ pairV 0 3 by decide, show pairV 0 2 ≠ pairV 0 3 by decide,
        show pairV 1 2 ≠ pairV 0 3 by decide, show pairV 1 3 ≠ pairV 0 3 by decide,
        show pairV 2 3 ≠ pairV 0 3 by decide]
  · fin_cases k <;> assumption

/-- Support `{1, 2}` two-singleton classification. -/
private theorem two_sing_12 {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) = 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp1 (ht2 hne).2.1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 1) + g (singV 2) = a := by linear_combination hsum1 - hp0 - hp3
  -- From `W_0`: `q13 = q23 = 0`
  have hq13_23 : g (pairV 1 3) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk0, hknz, hkeq⟩ := hker 0
    have hs1 := kernel_sing_eq hk0 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk0 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq hk0 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk0, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide,
      show ell 1 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp3, mul_zero] at hs1 hs2 hs3
    have h12 : k 1 + k 2 = 0 := (mul_eq_zero.mp (by linear_combination hs3)).resolve_right hp2
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right hp1
    have hk1 : k 1 = 0 := by
      have h : k 1 * a = 0 := by
        linear_combination hs2 - g (singV 2) * (h234 - h12) - k 1 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk2 : k 2 = 0 := by linear_combination h12 - hk1
    have h34 : k 3 + k 4 = 0 := by linear_combination h234 - hk2
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp14 := hkeq (pairInit 1 4) (by decide)
    have hp24 := hkeq (pairInit 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInit 1 4).val 3 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      show (pairInit 2 4).val 3 = false by decide, show (pairInit 2 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp14 hp24
    exact ⟨(mul_eq_zero.mp hp14).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  -- From `W_4`: `q01 = q02 = 0`
  have hq01_02 : g (pairV 0 1) = 0 ∧ g (pairV 0 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs1 := kernel_sing_eq hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk4 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq hk4 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide, show ell 2 3 = 2 by decide,
      hp0, mul_zero] at hs1 hs2 hs3
    have h23 : k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right hp1
    have h012 : k 0 + k 1 + k 2 = 0 := (mul_eq_zero.mp (by linear_combination hs3)).resolve_right hp2
    have hk3 : k 3 = 0 := by
      have h : k 3 * a = 0 := by
        linear_combination hs2 - g (singV 1) * (h012 - h23) - k 3 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk2 : k 2 = 0 := by linear_combination h23 - hk3
    have h01 : k 0 + k 1 = 0 := by linear_combination h012 - hk2
    have hk1nz : k 1 ≠ 0 := by
      intro h1; have h0 : k 0 = 0 := by linear_combination h01 - h1
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInit 0 2) (by decide)
    have hp03 := hkeq (pairInit 0 3) (by decide)
    simp only [Fin.sum_univ_five, hk2, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 2).val 0 = true by decide, show (pairInit 0 2).val 1 = false by decide,
      show (pairInit 0 3).val 0 = true by decide, show (pairInit 0 3).val 1 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInit 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide] at hp02 hp03
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk1nz, (mul_eq_zero.mp hp03).resolve_left hk1nz⟩
  -- From `W_2` minor on `{1}, {3}, {1,4}, {0,3}`: `q03 = 0`
  have hq03 : g (pairV 0 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 2)
      ![singInit 1, singInit 3, pairInit 1 4, pairInit 0 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 3).val 0 = false by decide, show (singInit 3).val 1 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (pairInit 1 4).val 0 = false by decide, show (pairInit 1 4).val 1 = true by decide,
      show (pairInit 1 4).val 3 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      show (pairInit 0 3).val 0 = true by decide, show (pairInit 0 3).val 1 = false by decide,
      show (pairInit 0 3).val 3 = true by decide, show (pairInit 0 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 0 (pairInit 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInit 0 3).val : Vertex 4) = pairV 0 3 by decide,
      hp0, hp3, hq13_23.1, hq01_02.2] at hd
    have hfac : g (singV 1) * g (singV 2) * g (pairV 0 3) ^ 2 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp2))
  have hq12 : g (pairV 1 2) = c := by
    linear_combination hsum2 - hq01_02.1 - hq01_02.2 - hq03 - hq13_23.1 - hq13_23.2
  refine ⟨1, 2, by decide, hp1, hp2, huv, fun k hk1 hk2 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact hp0
    · exact absurd rfl hk1
    · exact absurd rfl hk2
    · exact hp3
  · rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01_02.1, hq01_02.2, hq03, hq12, hq13_23.1, hq13_23.2,
        show pairV 0 1 ≠ pairV 1 2 by decide, show pairV 0 2 ≠ pairV 1 2 by decide,
        show pairV 0 3 ≠ pairV 1 2 by decide, show pairV 1 3 ≠ pairV 1 2 by decide,
        show pairV 2 3 ≠ pairV 1 2 by decide]
  · fin_cases k <;> assumption

/-- Endpoint singleton `p₀ = a` classification. -/
private theorem one_endpoint_p0 {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp1 : g (singV 1) = 0) (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsEndpointSingletonGrad a c d g := by
  have hp0 : g (singV 0) = a := by linear_combination hsum1 - hp1 - hp2 - hp3
  obtain ⟨ht0, ht3, _, ht2⟩ := triples_of_hasLeftKernel hker
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact ha (by rw [← hp0]; exact (ht2 hne).1)
  have ht1 : g (lagW3 1) = d := by linear_combination hsum3 - ht0 - ht2' - ht3
  -- Step 1: `q12 = 0` from `W_4` on `{1}, {2,3}, {1,3}, {1,2}`
  have hD : g (pairV 1 2) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 4)
      ![singInit 1, pairInit 2 3, pairInit 1 3, pairInit 1 2] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 2 = false by decide, show (singInit 1).val 3 = false by decide,
      show (pairInit 2 3).val 0 = false by decide, show (pairInit 2 3).val 1 = false by decide,
      show (pairInit 2 3).val 2 = true by decide, show (pairInit 2 3).val 3 = true by decide,
      show (pairInit 1 3).val 0 = false by decide, show (pairInit 1 3).val 1 = true by decide,
      show (pairInit 1 3).val 2 = false by decide, show (pairInit 1 3).val 3 = true by decide,
      show (pairInit 1 2).val 0 = false by decide, show (pairInit 1 2).val 1 = true by decide,
      show (pairInit 1 2).val 2 = true by decide, show (pairInit 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 1 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 0 (pairInit 1 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 2 (pairInit 1 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 0 (pairInit 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hp0, hp1] at hd
    have hfac : a * g (pairV 1 2) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left ha)
  -- Step 2: `q13 = 0` from `W_3` on `{1}, {2,4}, {1,4}, {0}`
  have hE : g (pairV 1 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 3)
      ![singInit 1, pairInit 2 4, pairInit 1 4, singInit 0] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 2 = false by decide, show (singInit 1).val 4 = false by decide,
      show (pairInit 2 4).val 0 = false by decide, show (pairInit 2 4).val 1 = false by decide,
      show (pairInit 2 4).val 2 = true by decide, show (pairInit 2 4).val 4 = true by decide,
      show (pairInit 1 4).val 0 = false by decide, show (pairInit 1 4).val 1 = true by decide,
      show (pairInit 1 4).val 2 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 1 = false by decide,
      show (singInit 0).val 2 = false by decide, show (singInit 0).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (pairInit 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (pairInit 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 0 (pairInit 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 2 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      hp0, hp1] at hd
    have hfac : a ^ 2 * g (pairV 1 3) ^ 2 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha))
  -- Step 3: `q23 = 0` from `W_1` on `{3,4}, {2,4}, {2,3}, {0}`
  have hF : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 1)
      ![pairInit 3 4, pairInit 2 4, pairInit 2 3, singInit 0] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (pairInit 3 4).val 0 = false by decide, show (pairInit 3 4).val 2 = false by decide,
      show (pairInit 3 4).val 3 = true by decide, show (pairInit 3 4).val 4 = true by decide,
      show (pairInit 2 4).val 0 = false by decide, show (pairInit 2 4).val 2 = true by decide,
      show (pairInit 2 4).val 3 = false by decide, show (pairInit 2 4).val 4 = true by decide,
      show (pairInit 2 3).val 0 = false by decide, show (pairInit 2 3).val 2 = true by decide,
      show (pairInit 2 3).val 3 = true by decide, show (pairInit 2 3).val 4 = false by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 2 = false by decide,
      show (singInit 0).val 3 = false by decide, show (singInit 0).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInit 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 0 (pairInit 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 0 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 2 3).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      hp0, hD, hE] at hd
    have hfac : a * g (pairV 2 3) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left ha)
  -- Step 4: `W_2` gives `q03 ≠ 0 → q01 = 0 ∧ q02 = 0 ∧ d = 0`
  have hW2 : g (pairV 0 3) ≠ 0 → g (pairV 0 1) = 0 ∧ g (pairV 0 2) = 0 ∧ d = 0 := by
    intro hCnz
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk2 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs0 hs1
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right ha
    have h134 : k 1 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right ha
    have hp01 := hkeq (pairInit 0 1) (by decide)
    have hp03 := hkeq (pairInit 0 3) (by decide)
    have hp04 := hkeq (pairInit 0 4) (by decide)
    have ht034 := hkeq (tripleInit 0 3 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk2, zero_mul, zero_add, add_zero,
      show (pairInit 0 1).val 1 = true by decide, show (pairInit 0 1).val 3 = false by decide,
      show (pairInit 0 1).val 4 = false by decide,
      show (pairInit 0 3).val 1 = false by decide, show (pairInit 0 3).val 3 = true by decide,
      show (pairInit 0 3).val 4 = false by decide,
      show (pairInit 0 4).val 1 = false by decide, show (pairInit 0 4).val 3 = false by decide,
      show (pairInit 0 4).val 4 = true by decide,
      show (tripleInit 0 3 4).val 1 = false by decide, show (tripleInit 0 3 4).val 3 = true by decide,
      show (tripleInit 0 3 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInit 0 3).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (tripleInit 0 3 4).val : Vertex 4) = lagW3 1 by decide, ht1] at hp01 hp03 hp04 ht034
    have hk4 : k 4 = 0 := by
      have h : k 4 * g (pairV 0 3) = 0 := by linear_combination -hp04 + g (pairV 0 3) * h134
      exact (mul_eq_zero.mp h).resolve_right hCnz
    have h13 : k 1 + k 3 = 0 := by linear_combination h134 - hk4
    have hk1nz : k 1 ≠ 0 := by
      intro h1; have h3 : k 3 = 0 := by linear_combination h13 - h1
      apply hknz; funext j; fin_cases j <;> assumption
    have hA : g (pairV 0 1) = 0 := by
      have h : k 1 * g (pairV 0 1) = 0 := by linear_combination -hp01 + g (pairV 0 1) * h134
      exact (mul_eq_zero.mp h).resolve_left hk1nz
    have hB : g (pairV 0 2) = 0 := by
      rw [hk4, zero_mul, add_zero] at hp03
      exact (mul_eq_zero.mp hp03).resolve_left hk1nz
    have hd0 : d = 0 := (mul_eq_zero.mp ht034).resolve_left hk1nz
    exact ⟨hA, hB, hd0⟩
  -- Step 5: `W_3` gives `q01 = 0 ∨ q02 = 0` when `q03 = 0`
  have hW3 : g (pairV 0 1) = 0 ∨ g (pairV 0 2) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq hk3 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs0 hs1
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right ha
    have h124 : k 1 + k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right ha
    have hp01 := hkeq (pairInit 0 1) (by decide)
    have hp02 := hkeq (pairInit 0 2) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, zero_mul, zero_add, add_zero,
      show (pairInit 0 1).val 1 = true by decide, show (pairInit 0 1).val 2 = false by decide,
      show (pairInit 0 1).val 4 = false by decide,
      show (pairInit 0 2).val 1 = false by decide, show (pairInit 0 2).val 2 = true by decide,
      show (pairInit 0 2).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInit 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInit 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide] at hp01 hp02
    have h1A : k 1 * g (pairV 0 1) = 0 := by linear_combination -hp01 + g (pairV 0 1) * h124
    have h4B : k 4 * g (pairV 0 2) = 0 := by linear_combination hp02 - h1A
    by_cases hk1 : k 1 = 0
    · have hk4nz : k 4 ≠ 0 := by
        intro h4; have h2 : k 2 = 0 := by linear_combination h124 - hk1 - h4
        apply hknz; funext j; fin_cases j <;> assumption
      right; exact (mul_eq_zero.mp h4B).resolve_left hk4nz
    · left; exact (mul_eq_zero.mp h1A).resolve_left hk1
  left
  refine ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2', ht3, ?_⟩
  by_cases hC : g (pairV 0 3) = 0
  · rcases hW3 with hA | hB
    · right; left; intro v hv
      have hB' : g (pairV 0 2) = c := by linear_combination hsum2 - hA - hC - hD - hE - hF
      rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA, hB', hC, hD, hE, hF,
          show pairV 0 1 ≠ pairV 0 2 by decide, show pairV 0 3 ≠ pairV 0 2 by decide,
          show pairV 1 2 ≠ pairV 0 2 by decide, show pairV 1 3 ≠ pairV 0 2 by decide,
          show pairV 2 3 ≠ pairV 0 2 by decide]
    · left; intro v hv
      have hA' : g (pairV 0 1) = c := by linear_combination hsum2 - hB - hC - hD - hE - hF
      rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA', hB, hC, hD, hE, hF,
          show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
          show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
          show pairV 2 3 ≠ pairV 0 1 by decide]
  · obtain ⟨hA, hB, hd0⟩ := hW2 hC
    right; right
    refine ⟨fun v hv ↦ ?_, hd0⟩
    have hC' : g (pairV 0 3) = c := by linear_combination hsum2 - hA - hB - hD - hE - hF
    rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hA, hB, hC', hD, hE, hF,
        show pairV 0 1 ≠ pairV 0 3 by decide, show pairV 0 2 ≠ pairV 0 3 by decide,
        show pairV 1 2 ≠ pairV 0 3 by decide, show pairV 1 3 ≠ pairV 0 3 by decide,
        show pairV 2 3 ≠ pairV 0 3 by decide]

/-- Interior singleton `p₁ = a` classification. -/
private theorem one_interior_p1 {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernel g i)
    (hp0 : g (singV 0) = 0) (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsInteriorSingletonGrad a c d g := by
  have hp1 : g (singV 1) = a := by linear_combination hsum1 - hp0 - hp2 - hp3
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernel hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact ha (by rw [← hp1]; exact (ht1 hne).1)
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact ha (by rw [← hp1]; exact (ht2 hne).2.1)
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  -- Step 1: `q23 = 0` from `W_0` minor on `{1}, {2}, {2,4}, {2,3}`
  have hF : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernel (hker 0)
      ![singInit 1, singInit 2, pairInit 2 4, pairInit 2 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 1 = true by decide, show (singInit 1).val 2 = false by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (pairInit 2 4).val 1 = false by decide, show (pairInit 2 4).val 2 = true by decide,
      show (pairInit 2 4).val 3 = false by decide, show (pairInit 2 4).val 4 = true by decide,
      show (pairInit 2 3).val 1 = false by decide, show (pairInit 2 3).val 2 = true by decide,
      show (pairInit 2 3).val 3 = true by decide, show (pairInit 2 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (pairInit 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInit 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 2 3).val : Vertex 4) = pairV 2 3 by decide,
      hp1, hp2] at hd
    have hfac : a ^ 2 * g (pairV 2 3) ^ 2 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha))
  -- Step 2: `W_0` gives `q12 = 0 ∨ q13 = 0`
  have hDE : g (pairV 1 2) = 0 ∨ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk0, hknz, hkeq⟩ := hker 0
    have hs1 := kernel_sing_eq hk0 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk0 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk0, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide,
      hp1, hp2, mul_zero] at hs1 hs2
    have hk1 : k 1 = 0 := (mul_eq_zero.mp hs2).resolve_right ha
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hp12 := hkeq (pairInit 1 2) (by decide)
    have hp14 := hkeq (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, zero_mul, zero_add, add_zero,
      show (pairInit 1 2).val 2 = true by decide, show (pairInit 1 2).val 3 = false by decide,
      show (pairInit 1 2).val 4 = false by decide,
      show (pairInit 1 4).val 2 = false by decide, show (pairInit 1 4).val 3 = false by decide,
      show (pairInit 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 2 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp12 hp14
    have h2D : k 2 * g (pairV 1 2) = 0 := by linear_combination -hp12 + g (pairV 1 2) * h234
    have h4E : k 4 * g (pairV 1 3) = 0 := by linear_combination -hp14 + g (pairV 1 3) * h234
    by_cases hk2 : k 2 = 0
    · have hk4nz : k 4 ≠ 0 := by
        intro h4; have h3 : k 3 = 0 := by linear_combination h234 - hk2 - h4
        apply hknz; funext j; fin_cases j <;> assumption
      right; exact (mul_eq_zero.mp h4E).resolve_left hk4nz
    · left; exact (mul_eq_zero.mp h2D).resolve_left hk2
  -- Step 3: `W_4` gives `(B ≠ 0 → A = -B ∧ D = -B) ∧ (B = 0 → A = 0 ∨ D = 0)`
  have hW4 : (g (pairV 0 2) ≠ 0 → g (pairV 0 1) = -g (pairV 0 2) ∧ g (pairV 1 2) = -g (pairV 0 2)) ∧
      (g (pairV 0 2) = 0 → g (pairV 0 1) = 0 ∨ g (pairV 1 2) = 0) := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs1 := kernel_sing_eq hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp0, hp1, hp2, mul_zero] at hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right ha
    have h23 : k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hk1 : k 1 = -k 0 := by linear_combination h01
    have hk3 : k 3 = -k 2 := by linear_combination h23
    have h02nz : k 0 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hknz; funext j; fin_cases j
      · exact hboth.1
      · change k 1 = 0; rw [hk1, hboth.1, neg_zero]
      · exact hboth.2
      · change k 3 = 0; rw [hk3, hboth.2, neg_zero]
      · exact hk4
    have hp02 := hkeq (pairInit 0 2) (by decide)
    have hp03 := hkeq (pairInit 0 3) (by decide)
    have hp12 := hkeq (pairInit 1 2) (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, zero_add, add_zero,
      show (pairInit 0 2).val 0 = true by decide, show (pairInit 0 2).val 1 = false by decide,
      show (pairInit 0 2).val 2 = true by decide, show (pairInit 0 2).val 3 = false by decide,
      show (pairInit 0 3).val 0 = true by decide, show (pairInit 0 3).val 1 = false by decide,
      show (pairInit 0 3).val 2 = false by decide, show (pairInit 0 3).val 3 = true by decide,
      show (pairInit 1 2).val 0 = false by decide, show (pairInit 1 2).val 1 = true by decide,
      show (pairInit 1 2).val 2 = true by decide, show (pairInit 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInit 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 1 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 2 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 0 (pairInit 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hk1, hk3] at hp02 hp03 hp12
    constructor
    · intro hBnz
      have hvu : k 2 = k 0 := by
        have h : (k 2 - k 0) * g (pairV 0 2) = 0 := by linear_combination hp03
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hBnz)
      have hk0nz : k 0 ≠ 0 := by
        rcases h02nz with h | h
        · exact h
        · rwa [hvu] at h
      have hA : g (pairV 0 1) = -g (pairV 0 2) := by
        have h : k 0 * (g (pairV 0 1) + g (pairV 0 2)) = 0 := by
          rw [hvu] at hp02; linear_combination -hp02
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hk0nz)
      have hD : g (pairV 1 2) = -g (pairV 0 2) := by
        have h : k 0 * (g (pairV 0 1) - g (pairV 1 2)) = 0 := by
          rw [hvu] at hp12; linear_combination hp12
        have hAD : g (pairV 0 1) = g (pairV 1 2) := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk0nz)
        rw [← hAD, hA]
      exact ⟨hA, hD⟩
    · intro hB0
      rw [hB0, mul_zero, add_zero] at hp02
      have hAu : k 0 * g (pairV 0 1) = 0 := by linear_combination -hp02
      have hDv : k 2 * g (pairV 1 2) = 0 := by linear_combination -hp12 + hAu
      rcases h02nz with hk0nz | hk2nz
      · left; exact (mul_eq_zero.mp hAu).resolve_left hk0nz
      · right; exact (mul_eq_zero.mp hDv).resolve_left hk2nz
  -- Step 4: `W_2` gives `C ≠ 0 → B = -C`
  have hW2 : g (pairV 0 3) ≠ 0 → g (pairV 0 2) = -g (pairV 0 3) := by
    intro hCnz
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs1 := kernel_sing_eq hk2 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs1
    have h34 : k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hk4 : k 4 = -k 3 := by linear_combination h34
    have hp03 := hkeq (pairInit 0 3) (by decide)
    have hp04 := hkeq (pairInit 0 4) (by decide)
    have hp14 := hkeq (pairInit 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, zero_add, add_zero,
      show (pairInit 0 3).val 0 = true by decide, show (pairInit 0 3).val 1 = false by decide,
      show (pairInit 0 3).val 3 = true by decide, show (pairInit 0 3).val 4 = false by decide,
      show (pairInit 0 4).val 0 = true by decide, show (pairInit 0 4).val 1 = false by decide,
      show (pairInit 0 4).val 3 = false by decide, show (pairInit 0 4).val 4 = true by decide,
      show (pairInit 1 4).val 0 = false by decide, show (pairInit 1 4).val 1 = true by decide,
      show (pairInit 1 4).val 3 = false by decide, show (pairInit 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInit 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInit 0 3).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 0 (pairInit 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
      hk4] at hp03 hp04 hp14
    have hk1 : k 1 = -k 3 := by
      have h : (k 1 + k 3) * g (pairV 0 3) = 0 := by linear_combination hp04
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right hCnz)
    have hk3nz : k 3 ≠ 0 := by
      intro h3
      have h1 : k 1 = 0 := by rw [hk1, h3, neg_zero]
      have h4 : k 4 = 0 := by rw [hk4, h3, neg_zero]
      have h0 : k 0 = 0 := by
        rw [h3, zero_mul, add_zero] at hp14
        exact (mul_eq_zero.mp hp14).resolve_right hCnz
      apply hknz; funext j; fin_cases j <;> assumption
    have hBC : k 3 * (g (pairV 0 2) + g (pairV 0 3)) = 0 := by
      rw [hk1] at hp03; linear_combination -hp03
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hBC).resolve_left hk3nz)
  -- Step 5: `W_3` equations
  obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
  have hs1 := kernel_sing_eq hk3 hkeq 1 (by decide)
  have hs2 := kernel_sing_eq hk3 hkeq 2 (by decide)
  simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
    ite_true, ite_false, zero_add,
    show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
    show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
    hp0, hp1, hp2, mul_zero] at hs1 hs2
  have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right ha
  have h24 : k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
  have hk1 : k 1 = -k 0 := by linear_combination h01
  have hk4 : k 4 = -k 2 := by linear_combination h24
  have h02nz : k 0 ≠ 0 ∨ k 2 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hknz; funext j; fin_cases j
    · exact hboth.1
    · change k 1 = 0; rw [hk1, hboth.1, neg_zero]
    · exact hboth.2
    · exact hk3
    · change k 4 = 0; rw [hk4, hboth.2, neg_zero]
  have hp02 := hkeq (pairInit 0 2) (by decide)
  have hp12 := hkeq (pairInit 1 2) (by decide)
  have hp04 := hkeq (pairInit 0 4) (by decide)
  have hp14 := hkeq (pairInit 1 4) (by decide)
  simp only [Fin.sum_univ_five, hk3, zero_mul, zero_add, add_zero,
    show (pairInit 0 2).val 0 = true by decide, show (pairInit 0 2).val 1 = false by decide,
    show (pairInit 0 2).val 2 = true by decide, show (pairInit 0 2).val 4 = false by decide,
    show (pairInit 1 2).val 0 = false by decide, show (pairInit 1 2).val 1 = true by decide,
    show (pairInit 1 2).val 2 = true by decide, show (pairInit 1 2).val 4 = false by decide,
    show (pairInit 0 4).val 0 = true by decide, show (pairInit 0 4).val 1 = false by decide,
    show (pairInit 0 4).val 2 = false by decide, show (pairInit 0 4).val 4 = true by decide,
    show (pairInit 1 4).val 0 = false by decide, show (pairInit 1 4).val 1 = true by decide,
    show (pairInit 1 4).val 2 = false by decide, show (pairInit 1 4).val 4 = true by decide,
    Bool.true_eq_false, ite_true, ite_false, mul_zero,
    show (Fin.removeNth 1 (pairInit 0 2).val : Vertex 4) = pairV 0 1 by decide,
    show (Fin.removeNth 4 (pairInit 0 2).val : Vertex 4) = pairV 0 2 by decide,
    show (Fin.removeNth 0 (pairInit 1 2).val : Vertex 4) = pairV 0 1 by decide,
    show (Fin.removeNth 4 (pairInit 1 2).val : Vertex 4) = pairV 1 2 by decide,
    show (Fin.removeNth 1 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 2 (pairInit 0 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 0 (pairInit 1 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 2 (pairInit 1 4).val : Vertex 4) = pairV 1 3 by decide,
    hk1, hk4] at hp02 hp12 hp04 hp14
  -- Eliminate `C = q03`
  have hC : g (pairV 0 3) = 0 := by
    by_contra hCnz
    have hBC : g (pairV 0 2) = -g (pairV 0 3) := hW2 hCnz
    have hvu : k 2 = k 0 := by
      have h : (k 2 - k 0) * g (pairV 0 3) = 0 := by linear_combination hp04
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hCnz)
    have hk0nz : k 0 ≠ 0 := by
      rcases h02nz with h | h
      · exact h
      · rwa [hvu] at h
    have hEC : g (pairV 1 3) = -g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 3) + g (pairV 1 3)) = 0 := by
        rw [hvu] at hp14; linear_combination hp14
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left hk0nz)
    have hA : g (pairV 0 1) = g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 1) + g (pairV 0 2)) = 0 := by
        rw [hvu] at hp02; linear_combination -hp02
      have := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hk0nz)
      rw [hBC, neg_neg] at this; exact this
    have hD : g (pairV 1 2) = g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 1) - g (pairV 1 2)) = 0 := by
        rw [hvu] at hp12; linear_combination hp12
      rw [← hA]; exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk0nz)).symm
    rcases hDE with hD0 | hE0
    · exact hCnz (by rw [← hD, hD0])
    · exact hCnz (neg_eq_zero.mp (by rw [← hEC, hE0]))
  -- Now `C = 0`, finish case split on `(B, D, A)`
  rw [hC, mul_zero, zero_add] at hp14
  left
  refine ⟨hp0, hp1, hp2, hp3, fun n ↦ by fin_cases n <;> assumption, hd0, ?_⟩
  by_cases hB : g (pairV 0 2) = 0
  · rcases hW4.2 hB with hA | hD
    · by_cases hD : g (pairV 1 2) = 0
      · right; right; left; intro v hv
        have hE' : g (pairV 1 3) = c := by linear_combination hsum2 - hA - hB - hC - hD - hF
        rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD, hE', hF,
            show pairV 0 1 ≠ pairV 1 3 by decide, show pairV 0 2 ≠ pairV 1 3 by decide,
            show pairV 0 3 ≠ pairV 1 3 by decide, show pairV 1 2 ≠ pairV 1 3 by decide,
            show pairV 2 3 ≠ pairV 1 3 by decide]
      · have hE : g (pairV 1 3) = 0 := hDE.resolve_left hD
        right; left; intro v hv
        have hD' : g (pairV 1 2) = c := by linear_combination hsum2 - hA - hB - hC - hE - hF
        rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD', hE, hF,
            show pairV 0 1 ≠ pairV 1 2 by decide, show pairV 0 2 ≠ pairV 1 2 by decide,
            show pairV 0 3 ≠ pairV 1 2 by decide, show pairV 1 3 ≠ pairV 1 2 by decide,
            show pairV 2 3 ≠ pairV 1 2 by decide]
    · by_cases hA : g (pairV 0 1) = 0
      · right; right; left; intro v hv
        have hE' : g (pairV 1 3) = c := by linear_combination hsum2 - hA - hB - hC - hD - hF
        rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD, hE', hF,
            show pairV 0 1 ≠ pairV 1 3 by decide, show pairV 0 2 ≠ pairV 1 3 by decide,
            show pairV 0 3 ≠ pairV 1 3 by decide, show pairV 1 2 ≠ pairV 1 3 by decide,
            show pairV 2 3 ≠ pairV 1 3 by decide]
      · have hk0 : k 0 = 0 := by
          rw [hB, mul_zero, add_zero] at hp02
          exact (mul_eq_zero.mp (by linear_combination -hp02)).resolve_right hA
        have hk2nz : k 2 ≠ 0 := h02nz.resolve_left (not_not.mpr hk0)
        have hE : g (pairV 1 3) = 0 := (mul_eq_zero.mp hp14).resolve_left hk2nz
        left; intro v hv
        have hA' : g (pairV 0 1) = c := by linear_combination hsum2 - hB - hC - hD - hE - hF
        rcases weight_two_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA', hB, hC, hD, hE, hF,
            show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
            show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
            show pairV 2 3 ≠ pairV 0 1 by decide]
  · obtain ⟨hA, hD⟩ := hW4.1 hB
    have hDnz : g (pairV 1 2) ≠ 0 := by rw [hD]; exact neg_ne_zero.mpr hB
    have hE : g (pairV 1 3) = 0 := hDE.resolve_left hDnz
    have hBc : g (pairV 0 2) = -c := by linear_combination -hsum2 + hA + hD + hC + hE + hF
    right; right; right
    refine ⟨by rw [hA, hBc, neg_neg], hBc, by rw [hD, hBc, neg_neg], hC, hE, hF⟩

end SparseClassifications

section MainTheorem

/-- **Main deficient-gradient theorem**: for an irreducible one-step quadric `P` with constant
gradient `g`, at least one nonzero first upper slope `L_i`, and common linear factorization
`Q_i = L_i * F`, the gradient `g` belongs to one of the three sparse families (items 2, 3, 4). -/
theorem isSparseGrad_of_factor {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hLne : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i : Fin 5, QOneStep P a b c d i =
      LOneStep P a b c d i * ∑ M : Cube.InitialVertex 4, C (f M) * X M) :
    IsSparseGrad a c d g := by
  have ha : a ≠ 0 := h1.1
  have hker : ∀ i : Fin 5, HasLeftKernel g i :=
    fun i ↦ hasLeftKernel_of_factor hQ hIrr h1 hg hQF i
  have hgbot : g bot4V = 0 := toE_injective (by rw [← hg, gE_bot h1, map_zero])
  have hgtop : g top4V = 1 := toE_injective (by rw [← hg, gE_top h1, map_one])
  have hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a := by
    apply toE_injective
    have h := sum_gE_weight h1 1
    simp only [Fin.reduceEq, ite_false, ite_true] at h
    rw [sum_wt1] at h
    simp only [hg, map_add] at h ⊢
    exact h
  have hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c := by
    apply toE_injective
    have h := sum_gE_weight h1 2
    simp only [Fin.reduceEq, ite_false, ite_true] at h
    rw [sum_wt2] at h
    simp only [hg, map_add] at h ⊢
    exact h
  have hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d := by
    apply toE_injective
    have h := sum_gE_weight h1 3
    simp only [Fin.reduceEq, ite_false, ite_true] at h
    rw [sum_wt3] at h
    simp only [hg, map_add] at h ⊢
    exact h
  have hsum1_rev : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) +
      (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) = a := by
    simp only [Function.comp_def, revVertex_singV,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum1
  have hsum2_rev : (g ∘ revVertex) (pairV 0 1) + (g ∘ revVertex) (pairV 0 2) +
      (g ∘ revVertex) (pairV 0 3) + (g ∘ revVertex) (pairV 1 2) +
      (g ∘ revVertex) (pairV 1 3) + (g ∘ revVertex) (pairV 2 3) = c := by
    simp only [Function.comp_def, revVertex_pairV,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum2
  have hsum3_rev : (g ∘ revVertex) (lagW3 0) + (g ∘ revVertex) (lagW3 1) +
      (g ∘ revVertex) (lagW3 2) + (g ∘ revVertex) (lagW3 3) = d := by
    simp only [Function.comp_def, revVertex_lagW3,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum3
  have hker_rev : ∀ i : Fin 5, HasLeftKernel (g ∘ revVertex) i := hasLeftKernel_rev hker
  refine ⟨hgbot, hgtop, ?_⟩
  by_cases h0 : g (singV 0) = 0 <;>
  by_cases h1' : g (singV 1) = 0 <;>
  by_cases h2 : g (singV 2) = 0 <;>
  by_cases h3 : g (singV 3) = 0
  · -- 0000: impossible since sum = a ≠ 0
    exact absurd (by linear_combination -hsum1 + h0 + h1' + h2 + h3 : a = 0) ha
  · -- 0001: endpoint p3 = a (reversed p0 = a)
    right; left
    exact isEndpointSingletonGrad_of_rev (one_endpoint_p0 ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1')
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · -- 0010: interior p2 = a (reversed p1 = a)
    right; right
    exact isInteriorSingletonGrad_of_rev (one_interior_p1 ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h1')
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · -- 0011: support {2, 3} (reversed {0, 1})
    left
    exact isTwoSingletonGrad_of_rev (two_sing_01 ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1')
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · -- 0100: interior p1 = a
    right; right
    exact one_interior_p1 ha hsum1 hsum2 hsum3 hker h0 h2 h3
  · -- 0101: support {1, 3} (reversed {0, 2})
    left
    exact isTwoSingletonGrad_of_rev (two_sing_02 hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1')
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · -- 0110: support {1, 2}
    left
    exact two_sing_12 ha hsum1 hsum2 hsum3 hker h0 h1' h2 h3
  · -- 0111: three nonzero singletons (impossible)
    exact absurd (Or.inl ⟨h0, h1', h2, h3⟩) (not_three_nonzero_singletons ha hsum1 hker)
  · -- 1000: endpoint p0 = a
    right; left
    exact one_endpoint_p0 ha hsum1 hsum2 hsum3 hker h1' h2 h3
  · -- 1001: support {0, 3}
    left
    exact two_sing_03 hsum1 hsum2 hsum3 hker h0 h1' h2 h3
  · -- 1010: support {0, 2}
    left
    exact two_sing_02 hsum1 hsum2 hsum3 hker h0 h1' h2 h3
  · -- 1011: three nonzero singletons (impossible)
    exact absurd (Or.inr (Or.inl ⟨h0, h1', h2, h3⟩)) (not_three_nonzero_singletons ha hsum1 hker)
  · -- 1100: support {0, 1}
    left
    exact two_sing_01 ha hsum1 hsum2 hsum3 hker h0 h1' h2 h3
  · -- 1101: three nonzero singletons (impossible)
    exact absurd (Or.inr (Or.inr (Or.inl ⟨h0, h1', h2, h3⟩))) (not_three_nonzero_singletons ha hsum1 hker)
  · -- 1110: three nonzero singletons (impossible)
    exact absurd (Or.inr (Or.inr (Or.inr ⟨h0, h1', h2, h3⟩))) (not_three_nonzero_singletons ha hsum1 hker)
  · -- 1111: four nonzero singletons (excluded by `hLne` + `hQF`)
    obtain ⟨ζ, hζ, hp0, hp1, hp2, hp3, hq, ht⟩ :=
      four_nonzero_singletons_class ha hsum1 hker h0 h1' h2 h3
    exact absurd (exclude_four_nonzero_singletons hQ h1 hg hLne hQF hζ hp0 hp1 hp2 hp3 hq ht) id

end MainTheorem

end IntegrableSystems.BHCC.Quadric.OneStep
