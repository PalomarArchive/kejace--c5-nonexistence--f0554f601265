module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.Consistent5Cross
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Shared setup for the one-step shifted-product exclusion (`ONE`)

This module establishes the common infrastructure for excluding `IsOneStepLayerForm P a b c d`:
* Symmetry of `IsOneStepLayerForm` under vertex complementation (`complementPoly`) and
  direction-order reversal (`revDirPoly`), including preservation of `Consistent5`;
* The generic lower-layer function field `LayerField K = FractionRing (MvPolynomial (Fin 4) K)`,
  the layer profiles `lowerLayerE`, `upperLayerE`, lower normalized gradient `gE`, top Hessian `hK`,
  and the general layer chain rule;
* First upper linear forms `ZForm`, `UForm`, `LForm`, `MForm`, their exact coefficient and
  adjacent-row formulas, and the `5 × 5` zero-diagonal matrices `zeroDiagMat` and singleton block
  `M₁ = I - B(r) C(p)`;
* The `PowerSeries (MvPolynomial (InitialVertex 4) (LayerField K))` lower-slope localization bridge
  derived directly from `crossPoly4_eq_zero_of_consistent5`, yielding:
  - `L_i * M_j = L_j * M_i` (order 2),
  - `L_i * Q(U_j) = L_j * Q(U_i)` under vanishing upper gradient at `τ` (order 3),
  - `coeff 2 A_i * Q(U_j) = coeff 2 A_j * Q(U_i)` when all `L_i = 0` (order 4);
* The constant-gradient normal form `P = A * D + N` and shifted expansion
  `P(y + V, τ + W) = Ahat(V) W + Q(V)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function

section Combinatorics

/-- Bitwise direction-order reversal on `Vertex n`: `(revVertex v) i = v i.rev`. -/
def revVertex {n : ℕ} (v : Vertex n) : Vertex n := fun i ↦ v i.rev

@[simp] theorem revVertex_involutive {n : ℕ} (v : Vertex n) :
    revVertex (revVertex v) = v := by
  funext i; simp [revVertex]

def revVertexEquiv (n : ℕ) : Vertex n ≃ Vertex n where
  toFun := revVertex
  invFun := revVertex
  left_inv := revVertex_involutive
  right_inv := revVertex_involutive

@[simp] theorem revVertex_bot4V : revVertex bot4V = bot4V := by
  funext i; rfl

@[simp] theorem revVertex_top4V : revVertex top4V = top4V := by
  funext i; rfl

@[simp] theorem revVertex_vertexComplement {n : ℕ} (v : Vertex n) :
    revVertex (vertexComplement v) = vertexComplement (revVertex v) := by
  funext i; rfl

theorem weight_revVertex {n : ℕ} (v : Vertex n) : weight (revVertex v) = weight v := by
  simp only [weight, revVertex]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩

theorem weightFin5_revVertex (v : Vertex 4) : weightFin5 (revVertex v) = weightFin5 v := by
  ext; exact weight_revVertex v

theorem revVertex_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    revVertex (Fin.insertNth i b v : Vertex 5) = (Fin.insertNth i.rev b (revVertex v) : Vertex 5) := by
  revert i b v; decide

/-- The singleton vertex `{k}` of the four-cube. -/
def singV (k : Fin 4) : Vertex 4 := update bot4V k true

/-- The pair vertex `{k₁, k₂}` of the four-cube. -/
def pairV (k₁ k₂ : Fin 4) : Vertex 4 := update (singV k₁) k₂ true

/-- Order-preserving index of `j` after deleting `i` (defined for `j ≠ i`; arbitrary for `j = i`). -/
def ell (i j : Fin 5) : Fin 4 :=
  if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem upperPos_eq_lagW3 (i j : Fin 5) (hji : j ≠ i) :
    upperPos i j = lagW3 (ell i j) := by
  revert i j; decide

theorem weight_singV (k : Fin 4) : weight (singV k) = 1 := by
  revert k; decide

theorem weight_lagW3 (k : Fin 4) : weight (lagW3 k) = 3 := by
  revert k; decide

theorem lagW3_ne_top4V (k : Fin 4) : lagW3 k ≠ top4V := by
  revert k; decide

theorem weight_top4V : weight top4V = 4 := by decide

theorem vertexComplement_singV (k : Fin 4) : vertexComplement (singV k) = lagW3 k := by
  revert k; decide

theorem vertexComplement_lagW3 (k : Fin 4) : vertexComplement (lagW3 k) = singV k := by
  revert k; decide

theorem revVertex_singV (k : Fin 4) : revVertex (singV k) = singV k.rev := by
  revert k; decide

theorem revVertex_lagW3 (k : Fin 4) : revVertex (lagW3 k) = lagW3 k.rev := by
  revert k; decide

theorem ell_rev (i j : Fin 5) (hji : j ≠ i) : ell i.rev j.rev = (ell i j).rev := by
  revert i j; decide

theorem ell_adjacent_eq (n : Fin 4) (j : Fin 5) (h1 : j ≠ n.castSucc) (h2 : j ≠ n.succ) :
    ell n.castSucc j = ell n.succ j := by
  revert n j; decide

theorem ell_castSucc_succ (n : Fin 4) : ell n.castSucc n.succ = n := by
  revert n; decide

theorem ell_succ_castSucc (n : Fin 4) : ell n.succ n.castSucc = n := by
  revert n; decide

theorem weight_insertNth_true_lt4_iff (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) < 4 ↔ weight v ≤ 2 := by
  revert i v; decide

theorem weight_insertNth_true_eq4_iff (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = 4 ↔ weight v = 3 := by
  revert i v; decide

theorem missCoord_insertNth_true_lagW3 (i : Fin 5) (k : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 k) : Vertex 5) = i.succAbove k := by
  revert i k; decide

theorem ell_succAbove (i : Fin 5) (k : Fin 4) : ell i (i.succAbove k) = k := by
  revert i k; decide

theorem succAbove_ell (i j : Fin 5) (hji : j ≠ i) : i.succAbove (ell i j) = j := by
  revert i j; decide

theorem insertNth_true_lagW3_eq_insertNth_false_top (i : Fin 5) (k : Fin 4) :
    (Fin.insertNth i true (lagW3 k) : Vertex 5) = (Fin.insertNth (i.succAbove k) false top4V : Vertex 5) := by
  revert i k; decide

theorem insertNth_false_eq_iff (j : Fin 5) (v : Vertex 4) (M : Vertex 5) :
    (Fin.insertNth j false v : Vertex 5) = M ↔ M j = false ∧ (Fin.removeNth j M : Vertex 4) = v := by
  revert j v M; decide

theorem insertNth_true_eq_iff (i : Fin 5) (v : Vertex 4) (M : Vertex 5) :
    (Fin.insertNth i true v : Vertex 5) = M ↔ M i = true ∧ (Fin.removeNth i M : Vertex 4) = v := by
  revert i v M; decide

theorem removeNth_insertNth_castSucc_succ (n : Fin 4) (v : Vertex 4) (hv : v n = false) :
    (Fin.removeNth n.succ (Fin.insertNth n.castSucc true v : Vertex 5) : Vertex 4) = update v n true := by
  revert n v; decide

theorem insertNth_castSucc_true_at_succ (n : Fin 4) (v : Vertex 4) (hv : v n = false) :
    (Fin.insertNth n.castSucc true v : Vertex 5) n.succ = false := by
  revert n v; decide

theorem weight_insertNth_true_le_three {v : Vertex 4} (hv : weight v ≤ 2) (i : Fin 5) :
    weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  rw [weight_insertNth_true_lt4_iff]; exact hv

/-- The unique missing coordinate of a weight-3 vertex `v : Vertex 4`. -/
def lagW3Idx (v : Vertex 4) : Fin 4 :=
  if v 0 = false then 0 else if v 1 = false then 1 else if v 2 = false then 2 else 3

theorem lagW3Idx_lagW3 (k : Fin 4) : lagW3Idx (lagW3 k) = k := by
  revert k; decide

theorem lagW3_lagW3Idx (v : Vertex 4) (hv : weight v = 3) : lagW3 (lagW3Idx v) = v := by
  revert v; decide

theorem castSucc_ne_succ (n : Fin 4) : n.castSucc ≠ n.succ := by
  intro h; have := congrArg Fin.val h; simp at this

end Combinatorics

section Symmetries

variable {K : Type*} [Field K]

/-- Direction-order reversal on four-cube polynomials: `P^{rev}(X) = P(X_{revVertex v})`. -/
noncomputable def revDirPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  rename revVertex P

@[simp] theorem revDirPoly_involutive (P : MvPolynomial (Vertex 4) K) :
    revDirPoly (revDirPoly P) = P := by
  rw [revDirPoly, revDirPoly, rename_rename]
  have hid : (revVertex (n := 4)) ∘ revVertex = id := funext revVertex_involutive
  rw [hid, rename_id]; rfl

theorem eval_revDirPoly (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    MvPolynomial.eval f (revDirPoly P) = MvPolynomial.eval (fun v ↦ f (revVertex v)) P := by
  rw [revDirPoly, eval_rename]; rfl

theorem polyFn_revDirPoly (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    polyFn (revDirPoly P) f = polyFn P (fun v ↦ f (revVertex v)) :=
  eval_revDirPoly P f

theorem revDirPoly_complementPoly (P : MvPolynomial (Vertex 4) K) :
    revDirPoly (complementPoly P) = complementPoly (revDirPoly P) := by
  simp only [revDirPoly, complementPoly, rename_rename]
  have hcomp : revVertex ∘ vertexComplement = (vertexComplement ∘ revVertex : Vertex 4 → Vertex 4) :=
    funext revVertex_vertexComplement
  rw [hcomp]

theorem pderiv_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (revDirPoly P) = revDirPoly (pderiv (revVertex v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [revDirPoly]
  | add p q hp hq => simp only [revDirPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [revDirPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X] at ih ⊢
    rw [ih]
    have hiff : v = revVertex w ↔ revVertex v = w :=
      ⟨fun h ↦ by rw [h, revVertex_involutive], fun h ↦ by rw [← h, revVertex_involutive]⟩
    by_cases hw : v = revVertex w
    · simp [hw]
    · simp [hw, mt hiff.mpr hw]

theorem degreeOf_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (revDirPoly P).degreeOf v = P.degreeOf (revVertex v) := by
  have h := degreeOf_rename_of_injective (p := P) (revVertexEquiv 4).injective (revVertex v)
  change (revDirPoly P).degreeOf (revVertex (revVertex v)) = P.degreeOf (revVertex v) at h
  rwa [revVertex_involutive] at h

theorem isMultiAffine_revDirPoly {P : MvPolynomial (Vertex 4) K} (h : IsMultiAffine P) :
    IsMultiAffine (revDirPoly P) := fun v ↦ by
  rw [degreeOf_revDirPoly]; exact h _

theorem totalDegree_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    (revDirPoly P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_rename_le revVertex P)
  have h := totalDegree_rename_le revVertex (revDirPoly P)
  change (revDirPoly (revDirPoly P)).totalDegree ≤ (revDirPoly P).totalDegree at h
  rwa [revDirPoly_involutive] at h

theorem isQuadric_revDirPoly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    IsQuadric (revDirPoly P) :=
  ⟨isMultiAffine_revDirPoly h.1, by rw [totalDegree_revDirPoly]; exact h.2⟩

theorem irreducible_revDirPoly {P : MvPolynomial (Vertex 4) K} (h : Irreducible P) :
    Irreducible (revDirPoly P) :=
  h.map (renameEquiv K (revVertexEquiv 4)).toMulEquiv

theorem fullSupport_revDirPoly {P : MvPolynomial (Vertex 4) K} (h : FullSupport P) :
    FullSupport (revDirPoly P) := fun v ↦ by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_revDirPoly]
  exact mem_vars_iff_degreeOf_ne_zero.mp (h (revVertex v))

theorem layerPoly_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    layerPoly (revDirPoly P) = layerPoly P := by
  simp only [layerPoly, revDirPoly, rename_rename]
  have hcomp : weightFin5 ∘ revVertex = weightFin5 := funext weightFin5_revVertex
  rw [hcomp]

theorem isOneStepLayerForm_revDirPoly {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h : IsOneStepLayerForm P a b c d) : IsOneStepLayerForm (revDirPoly P) a b c d :=
  ⟨h.1, by rw [layerPoly_revDirPoly]; exact h.2⟩

/-- Reversal of initial vertices on the 5-cube. -/
def revInitVertex (v : Cube.InitialVertex 4) : Cube.InitialVertex 4 :=
  ⟨revVertex v.val, by rw [weight_revVertex]; exact v.property⟩

@[simp] theorem revInitVertex_involutive (v : Cube.InitialVertex 4) :
    revInitVertex (revInitVertex v) = v := Subtype.ext (revVertex_involutive v.val)

theorem consistent5_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (hc : Consistent5 (polyFn P)) : Consistent5 (polyFn (revDirPoly P)) := by
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  refine ⟨rename revInitVertex h, ⟨fun v ↦ a₀ (revInitVertex v), ?_⟩, ?_⟩
  · rw [eval_rename]
    have heq : (fun v ↦ a₀ (revInitVertex (revInitVertex v))) = a₀ := by
      funext v; simp
    simpa [Function.comp_def, heq] using ha₀
  · intro p a ha
    rw [eval_rename] at ha
    obtain ⟨F, ⟨hFext, hFfaces⟩, hFuniq⟩ := hcons p (a ∘ revInitVertex) ha
    refine ⟨fun x ↦ F (revVertex x), ⟨fun v ↦ ?_, fun i b ↦ ?_⟩, fun G ⟨hGext, hGfaces⟩ ↦ ?_⟩
    · simpa [revInitVertex, Function.comp_def] using hFext (revInitVertex v)
    · show polyFn (revDirPoly P) (fun v ↦ F (revVertex (Fin.insertNth i b v))) = 0
      rw [polyFn_revDirPoly]
      have harg : (fun v ↦ F (revVertex (Fin.insertNth i b (revVertex v)))) =
          (fun v ↦ F (Fin.insertNth i.rev b v)) := by
        funext v; rw [revVertex_insertNth, revVertex_involutive]
      rw [harg]
      exact hFfaces i.rev b
    · have hG' : (fun x ↦ G (revVertex x)) = F := by
        apply hFuniq
        refine ⟨fun v ↦ ?_, fun i b ↦ ?_⟩
        · simpa [revInitVertex, Function.comp_def] using hGext (revInitVertex v)
        · have h1 : polyFn (revDirPoly P) (fun v ↦ G (Fin.insertNth i.rev b v)) = 0 :=
            hGfaces i.rev b
          rw [polyFn_revDirPoly] at h1
          have harg : (fun v ↦ G (Fin.insertNth i.rev b (revVertex v))) =
              (fun v ↦ G (revVertex (Fin.insertNth i b v))) := by
            funext v; rw [revVertex_insertNth]
          rw [harg] at h1
          exact h1
      funext x
      have hx := congrFun hG' (revVertex x)
      simpa using hx

theorem quadricCandidate_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) : QuadricCandidate (revDirPoly P) where
  irreducible := irreducible_revDirPoly h.irreducible
  fullSupport := fullSupport_revDirPoly h.fullSupport
  multiAffine := isMultiAffine_revDirPoly h.multiAffine
  degLeTwo := by rw [totalDegree_revDirPoly]; exact h.degLeTwo
  consistent := consistent5_revDirPoly h.consistent

theorem quadCoeff_revDirPoly (P : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff (revDirPoly P) u v = quadCoeff P (revVertex u) (revVertex v) := by
  by_cases huv : u = v
  · subst huv; simp [quadCoeff]
  · have hrev : revVertex u ≠ revVertex v := fun h ↦ huv ((revVertexEquiv 4).injective h)
    simp only [quadCoeff, huv, hrev, ite_false, revDirPoly]
    have hmap : Finsupp.mapDomain revVertex
        (Finsupp.single (revVertex u) 1 + Finsupp.single (revVertex v) 1) =
        Finsupp.single u 1 + Finsupp.single v 1 := by
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [← hmap, coeff_rename_mapDomain revVertex (revVertexEquiv 4).injective]

theorem isOneStepLayerForm_complementPoly {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h : IsOneStepLayerForm P a b c d) :
    IsOneStepLayerForm (complementPoly P) a⁻¹ (b / a) (d / a) (c / a) := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  rw [layerPoly_complementPoly, h.2]
  simp only [map_mul, map_add, rename_C, rename_X]
  have hr0 : (0 : Fin 5).rev = 4 := rfl
  have hr1 : (1 : Fin 5).rev = 3 := rfl
  have hr2 : (2 : Fin 5).rev = 2 := rfl
  have hr3 : (3 : Fin 5).rev = 1 := rfl
  have hr4 : (4 : Fin 5).rev = 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4, inv_inv]
  have ha : a ≠ 0 := h.1
  have h1 : (C a * X 4 + C c * X 3 + C d * X 2 + X 1 + C b : MvPolynomial (Fin 5) K) =
      C a * (C a⁻¹ * X 1 + C (d / a) * X 2 + C (c / a) * X 3 + X 4 + C (b / a)) := by
    simp only [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha,
      mul_div_cancel₀ _ ha, map_one, one_mul]
    ring
  have h2 : (C a * X 3 + C c * X 2 + C d * X 1 + X 0 + C b : MvPolynomial (Fin 5) K) =
      C a * (C a⁻¹ * X 0 + C (d / a) * X 1 + C (c / a) * X 2 + X 3 + C (b / a)) := by
    simp only [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha,
      mul_div_cancel₀ _ ha, map_one, one_mul]
    ring
  rw [h1, h2]
  have ha' : (C a⁻¹ * (C a * C a) : MvPolynomial (Fin 5) K) = C a := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  calc (C a⁻¹ : MvPolynomial (Fin 5) K) *
        (C a * (C a⁻¹ * X 1 + C (d / a) * X 2 + C (c / a) * X 3 + X 4 + C (b / a))) *
        (C a * (C a⁻¹ * X 0 + C (d / a) * X 1 + C (c / a) * X 2 + X 3 + C (b / a)))
      = (C a⁻¹ * (C a * C a)) *
          (C a⁻¹ * X 0 + C (d / a) * X 1 + C (c / a) * X 2 + X 3 + C (b / a)) *
          (C a⁻¹ * X 1 + C (d / a) * X 2 + C (c / a) * X 3 + X 4 + C (b / a)) := by ring
    _ = C a * (C a⁻¹ * X 0 + C (d / a) * X 1 + C (c / a) * X 2 + X 3 + C (b / a)) *
          (C a⁻¹ * X 1 + C (d / a) * X 2 + C (c / a) * X 3 + X 4 + C (b / a)) := by rw [ha']

theorem quadricCandidate_complementPoly {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hcRev : Consistent5 (polyFn (complementPoly P))) :
    QuadricCandidate (complementPoly P) where
  irreducible := irreducible_complementPoly h.irreducible
  fullSupport := fullSupport_complementPoly h.fullSupport
  multiAffine := isMultiAffine_complementPoly h.multiAffine
  degLeTwo := by rw [totalDegree_complementPoly]; exact h.degLeTwo
  consistent := hcRev

end Symmetries

section LayerChainRule

variable {K : Type*} [Field K]

/-- General Hamming-layer chain rule over any commutative ring `R`: summing partial derivatives
of `P` over vertices of Hamming weight `k` at a layered profile equals the `k`-th partial
derivative of `layerPoly P`. -/
theorem sum_eval₂_pderiv_layer {R : Type*} [CommRing R] (f : K →+* R)
    (P : MvPolynomial (Vertex 4) K) (t : Fin 5 → R) (k : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
      eval₂ f (fun w ↦ t (weightFin5 w)) (pderiv v P) =
    eval₂ f t (pderiv k (layerPoly P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [layerPoly]
  | add p q hp hq =>
    simp only [layerPoly, map_add, eval₂_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p w ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply, eval₂_add, eval₂_mul, eval₂_X] at ih ⊢
    have hev : eval₂ f (fun u ↦ t (weightFin5 u)) p = eval₂ f t (layerPoly p) := by
      rw [layerPoly, eval₂_rename]; rfl
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
        eval₂ f (fun u ↦ t (weightFin5 u)) p *
          eval₂ f (fun u ↦ t (weightFin5 u)) (if w = v then (1 : MvPolynomial (Vertex 4) K) else 0) =
        eval₂ f t (layerPoly p) * eval₂ f t (if weightFin5 w = k then (1 : MvPolynomial (Fin 5) K) else 0) := by
      rw [← Finset.mul_sum, hev]
      congr 1
      by_cases hwk : weightFin5 w = k
      · simp only [hwk, ite_true, eval₂_one]
        rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hvw; simp [Ne.symm hvw]
        · intro hw; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwk⟩) hw
      · simp only [hwk, ite_false, eval₂_zero]
        apply Finset.sum_eq_zero
        intro v hv
        have hvw : w ≠ v := fun h ↦ hwk (h ▸ (Finset.mem_filter.mp hv).2)
        simp [hvw]
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
        t (weightFin5 w) * eval₂ f (fun u ↦ t (weightFin5 u)) (pderiv v p) =
        t (weightFin5 w) * eval₂ f t (pderiv k (rename weightFin5 p)) := by
      rw [← Finset.mul_sum, ih]
    exact congrArg₂ (· + ·) h1 h2

theorem eval₂_layerPoly {R : Type*} [CommRing R] (f : K →+* R)
    (P : MvPolynomial (Vertex 4) K) (t : Fin 5 → R) :
    eval₂ f t (layerPoly P) = eval₂ f (fun v ↦ t (weightFin5 v)) P := by
  rw [layerPoly, eval₂_rename]; rfl

theorem eval₂_pderiv_of_isQuadric {R : Type*} [CommRing R] (f : K →+* R)
    {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (v : Vertex 4) (u : Vertex 4 → R) :
    eval₂ f u (pderiv v P) = f (linCoeff P v) + ∑ w : Vertex 4, f (quadCoeff P v w) * u w := by
  rw [pderiv_eq_of_isQuadric h v]
  simp only [eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X]

end LayerChainRule

section GenericLayer

variable {K : Type*} [Field K]

/-- Polynomial ring in the four independent initial layer parameters `x₀, x₁, x₂, x₃`. -/
abbrev LayerRing (K : Type*) [Field K] := MvPolynomial (Fin 4) K

/-- Function field `E = K(x₀, x₁, x₂, x₃)` of the generic lower layer. -/
abbrev LayerField (K : Type*) [Field K] := FractionRing (LayerRing K)

/-- Canonical embedding `K →+* E`. -/
noncomputable def toE : K →+* LayerField K :=
  (algebraMap (LayerRing K) (LayerField K)).comp C

theorem toE_injective : Injective (toE (K := K)) :=
  (IsFractionRing.injective (LayerRing K) (LayerField K)).comp (MvPolynomial.C_injective (Fin 4) K)

/-- The five generic layer coordinates `x₀, x₁, x₂, x₃, x₄` in `E`. -/
noncomputable def xE (a b c d : K) : Fin 5 → LayerField K
  | ⟨0, _⟩ => algebraMap (LayerRing K) (LayerField K) (X 0)
  | ⟨1, _⟩ => algebraMap (LayerRing K) (LayerField K) (X 1)
  | ⟨2, _⟩ => algebraMap (LayerRing K) (LayerField K) (X 2)
  | ⟨3, _⟩ => algebraMap (LayerRing K) (LayerField K) (X 3)
  | ⟨4, _⟩ =>
      -toE a * algebraMap (LayerRing K) (LayerField K) (X 1) -
      toE c * algebraMap (LayerRing K) (LayerField K) (X 2) -
      toE d * algebraMap (LayerRing K) (LayerField K) (X 3) -
      toE b

/-- The generic lower top slope `U = x₀ + (c/a) x₁ + (d/a) x₂ + (1/a) x₃ + b/a` in `E`. -/
noncomputable def UE (a b c d : K) : LayerField K :=
  xE a b c d 0 + toE (c / a) * xE a b c d 1 + toE (d / a) * xE a b c d 2 +
    toE a⁻¹ * xE a b c d 3 + toE (b / a)

/-- The polynomial version of `U` in `K[x₀, x₁, x₂, x₃]`. -/
noncomputable def UPoly (a b c d : K) : LayerRing K :=
  X 0 + C (c / a) * X 1 + C (d / a) * X 2 + C a⁻¹ * X 3 + C (b / a)

theorem UE_eq_algebraMap (a b c d : K) :
    UE a b c d = algebraMap (LayerRing K) (LayerField K) (UPoly a b c d) := by
  simp only [UE, UPoly, xE, toE, map_add, map_mul, RingHom.comp_apply]

theorem UPoly_ne_zero (a b c d : K) : UPoly a b c d ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h
  have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) h
  simp only [UPoly, map_add, map_mul, eval_X, eval_C, map_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero] at h1 h0
  exact one_ne_zero (by linear_combination h1 - h0 : (1 : K) = 0)

theorem UE_ne_zero (a b c d : K) : UE a b c d ≠ 0 := by
  rw [UE_eq_algebraMap]
  intro h
  exact UPoly_ne_zero a b c d
    (IsFractionRing.injective (LayerRing K) (LayerField K) (by simpa using h))

/-- The shifted upper layer top value `τ = -a x₂ - c x₃ - d x₄ - b` in `E`. -/
noncomputable def τE (a b c d : K) : LayerField K :=
  -toE a * xE a b c d 2 - toE c * xE a b c d 3 - toE d * xE a b c d 4 - toE b

/-- Generic lower layered profile `X_v = x_{|v|}` in `E`. -/
noncomputable def lowerLayerE (a b c d : K) (v : Vertex 4) : LayerField K :=
  xE a b c d (weightFin5 v)

/-- Generic upper layered profile `Y(Z)` with `Y(Z)_v = x_{|v|+1}` for `v ≠ T` and `Y(Z)_T = Z`. -/
noncomputable def upperLayerE (a b c d : K) (Z : LayerField K) (v : Vertex 4) : LayerField K :=
  if h : weight v < 4 then xE a b c d ⟨weight v + 1, by omega⟩ else Z

theorem upperLayerE_eq_layer (a b c d : K) (Z : LayerField K) (v : Vertex 4) :
    upperLayerE a b c d Z v =
      (![xE a b c d 1, xE a b c d 2, xE a b c d 3, xE a b c d 4, Z] : Fin 5 → LayerField K)
        (weightFin5 v) := by
  unfold upperLayerE
  generalize hwk : weightFin5 v = k
  have hkval : weight v = k.val := congrArg Fin.val hwk
  fin_cases k <;> simp [hkval]

/-- The lower normalized gradient `g_v = P_v(X) / U` in `E`. -/
noncomputable def gE (P : MvPolynomial (Vertex 4) K) (a b c d : K) (v : Vertex 4) : LayerField K :=
  eval₂ toE (lowerLayerE a b c d) (pderiv v P) / UE a b c d

/-- The top Hessian vector `h_v = q_{T, v}` in `K` (with `h_T = 0`). -/
noncomputable def hK (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : K :=
  quadCoeff P top4V v

@[simp] theorem hK_top (P : MvPolynomial (Vertex 4) K) : hK P top4V = 0 :=
  quadCoeff_self P top4V

theorem oneStep_H1_lower (a b c d : K) :
    toE a * xE a b c d 1 + toE c * xE a b c d 2 + toE d * xE a b c d 3 +
      xE a b c d 4 + toE b = 0 := by
  simp [xE]; ring

theorem oneStep_H0_lower (a b c d : K) (ha : a ≠ 0) :
    toE a * xE a b c d 0 + toE c * xE a b c d 1 + toE d * xE a b c d 2 +
      xE a b c d 3 + toE b = toE a * UE a b c d := by
  simp only [UE, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha,
    mul_inv_cancel₀ ha, map_one, one_mul]

theorem oneStep_H0_upper (a b c d : K) :
    toE a * xE a b c d 1 + toE c * xE a b c d 2 + toE d * xE a b c d 3 +
      xE a b c d 4 + toE b = 0 :=
  oneStep_H1_lower a b c d

theorem oneStep_H1_upper (a b c d : K) (Z : LayerField K) :
    toE a * xE a b c d 2 + toE c * xE a b c d 3 + toE d * xE a b c d 4 +
      Z + toE b = Z - τE a b c d := by
  simp [τE]; ring

theorem eval₂_lowerLayerE_P {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) :
    eval₂ toE (lowerLayerE a b c d) P = 0 := by
  change eval₂ toE (fun v ↦ xE a b c d (weightFin5 v)) P = 0
  rw [← eval₂_layerPoly, h1.2]
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X]
  rw [oneStep_H1_lower, mul_zero]

theorem eval₂_upperLayerE_P {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (Z : LayerField K) :
    eval₂ toE (upperLayerE a b c d Z) P = 0 := by
  have hfun : upperLayerE a b c d Z = fun v ↦
      (![xE a b c d 1, xE a b c d 2, xE a b c d 3, xE a b c d 4, Z] : Fin 5 → LayerField K)
        (weightFin5 v) := funext (upperLayerE_eq_layer a b c d Z)
  rw [hfun, ← eval₂_layerPoly, h1.2]
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [oneStep_H0_upper, mul_zero, zero_mul]

/-- Layer derivatives of the one-step layer polynomial. -/
theorem oneStep_pderiv_layerPoly {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (k : Fin 5) :
    pderiv k (layerPoly P) =
      C a⁻¹ *
        ((if k = 0 then C a else if k = 1 then C c else if k = 2 then C d
          else if k = 3 then 1 else 0) *
          (C a * X 1 + C c * X 2 + C d * X 3 + X 4 + C b) +
        (C a * X 0 + C c * X 1 + C d * X 2 + X 3 + C b) *
          (if k = 0 then 0 else if k = 1 then C a else if k = 2 then C c
           else if k = 3 then C d else 1)) := by
  rw [h1.2]
  fin_cases k <;>
    (simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Pi.single_apply,
      map_add, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two];
     norm_num)
  all_goals ring

theorem eval₂_lowerLayerE_pderiv_sum {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (k : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
      eval₂ toE (lowerLayerE a b c d) (pderiv v P) =
    (if k = 0 then 0 else if k = 1 then toE a else if k = 2 then toE c
      else if k = 3 then toE d else 1) * UE a b c d := by
  rw [show lowerLayerE a b c d = fun w ↦ xE a b c d (weightFin5 w) from rfl,
    sum_eval₂_pderiv_layer, oneStep_pderiv_layerPoly h1 k]
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, oneStep_H1_lower, mul_zero, zero_add,
    oneStep_H0_lower a b c d h1.1]
  have ha : toE a ≠ 0 := fun h ↦ h1.1 (toE_injective (by simpa using h))
  fin_cases k <;>
    (simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, map_inv₀]; norm_num)
  all_goals field_simp [ha]

theorem sum_gE_weight {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (k : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), gE P a b c d v =
    if k = 0 then 0 else if k = 1 then toE a else if k = 2 then toE c
      else if k = 3 then toE d else 1 := by
  simp only [gE, ← Finset.sum_div, eval₂_lowerLayerE_pderiv_sum h1 k]
  rw [mul_div_cancel_right₀ _ (UE_ne_zero a b c d)]

theorem gE_bot {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) : gE P a b c d bot4V = 0 := by
  have h := sum_gE_weight h1 0
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
    ext v; simp [weightFin5_eq_zero_iff]
  simpa [hf] using h

theorem gE_top {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) : gE P a b c d top4V = 1 := by
  have h := sum_gE_weight h1 4
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
    ext v; simp [weightFin5_eq_four_iff]
  simpa [hf] using h

theorem eval₂_lowerLayerE_pderiv_top {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) :
    eval₂ toE (lowerLayerE a b c d) (pderiv top4V P) = UE a b c d := by
  have h := eval₂_lowerLayerE_pderiv_sum h1 4
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
    ext v; simp [weightFin5_eq_four_iff]
  simpa [hf] using h

theorem eval₂_upperLayerE_pderiv_sum {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (Z : LayerField K) (k : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
      eval₂ toE (upperLayerE a b c d Z) (pderiv v P) =
    (if k = 0 then 1 else if k = 1 then toE (c / a) else if k = 2 then toE (d / a)
      else if k = 3 then toE a⁻¹ else 0) * (Z - τE a b c d) := by
  have hfun : upperLayerE a b c d Z = fun w ↦
      (![xE a b c d 1, xE a b c d 2, xE a b c d 3, xE a b c d 4, Z] : Fin 5 → LayerField K)
        (weightFin5 w) := funext (upperLayerE_eq_layer a b c d Z)
  rw [hfun, sum_eval₂_pderiv_layer, oneStep_pderiv_layerPoly h1 k]
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, oneStep_H0_upper, zero_mul, add_zero,
    oneStep_H1_upper]
  have ha : toE a ≠ 0 := fun h ↦ h1.1 (toE_injective (by simpa using h))
  fin_cases k <;>
    (simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, map_div₀, map_inv₀]; norm_num)
  all_goals field_simp [ha]

theorem eval₂_upperLayerE_pderiv_top {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (Z : LayerField K) :
    eval₂ toE (upperLayerE a b c d Z) (pderiv top4V P) = 0 := by
  have h := eval₂_upperLayerE_pderiv_sum h1 Z 4
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
    ext v; simp [weightFin5_eq_four_iff]
  simpa [hf] using h

theorem eval₂_upperLayerE_pderiv_bot {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (Z : LayerField K) :
    eval₂ toE (upperLayerE a b c d Z) (pderiv bot4V P) = Z - τE a b c d := by
  have h := eval₂_upperLayerE_pderiv_sum h1 Z 0
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
    ext v; simp [weightFin5_eq_zero_iff]
  simpa [hf] using h

theorem eval₂_upperLayerE_pderiv_linear_Z {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (a b c d : K) (Z₁ Z₂ : LayerField K) (v : Vertex 4) :
    eval₂ toE (upperLayerE a b c d Z₁) (pderiv v P) -
      eval₂ toE (upperLayerE a b c d Z₂) (pderiv v P) =
    toE (hK P v) * (Z₁ - Z₂) := by
  rw [eval₂_pderiv_of_isQuadric toE hQ, eval₂_pderiv_of_isQuadric toE hQ]
  have hsub : (toE (linCoeff P v) + ∑ w : Vertex 4, toE (quadCoeff P v w) * upperLayerE a b c d Z₁ w) -
      (toE (linCoeff P v) + ∑ w : Vertex 4, toE (quadCoeff P v w) * upperLayerE a b c d Z₂ w) =
      ∑ w : Vertex 4, toE (quadCoeff P v w) * (upperLayerE a b c d Z₁ w - upperLayerE a b c d Z₂ w) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsub, Finset.sum_eq_single top4V]
  · simp [upperLayerE, hK, quadCoeff_symm, weight_top4V]
  · intro w _ hwt
    have hlt : weight w < 4 := by
      have hle := Cube.CountingCompletion.weight_le w
      have hne : weight w ≠ 4 := fun h4 ↦ hwt ((Cube.CountingCompletion.weight_eq_dimension w).mp h4)
      omega
    simp [upperLayerE, hlt]
  · intro ht; exact absurd (Finset.mem_univ top4V) ht

theorem sum_hK_weight {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (k : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), hK P v =
    if k = 0 then 1 else if k = 1 then c / a else if k = 2 then d / a
      else if k = 3 then a⁻¹ else 0 := by
  apply toE_injective
  rw [map_sum]
  have hdiff : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), toE (hK P v) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
        (eval₂ toE (upperLayerE a b c d 1) (pderiv v P) -
         eval₂ toE (upperLayerE a b c d 0) (pderiv v P)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [eval₂_upperLayerE_pderiv_linear_Z hQ a b c d 1 0 v, sub_zero, mul_one]
  rw [hdiff, Finset.sum_sub_distrib, eval₂_upperLayerE_pderiv_sum h1 1 k,
    eval₂_upperLayerE_pderiv_sum h1 0 k]
  fin_cases k <;>
    (simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two];
     norm_num)
  all_goals ring

theorem hK_bot {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) : hK P bot4V = 1 := by
  have h := sum_hK_weight hQ h1 0
  have hf : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
    ext v; simp [weightFin5_eq_zero_iff]
  simpa [hf] using h

private theorem disjoint_weightFin5_filter (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    Disjoint (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k₁))
      (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k₂)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

theorem linCoeff_top_eq {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) : linCoeff P top4V = b / a := by
  have h := eval₂_lowerLayerE_pderiv_top h1
  rw [eval₂_pderiv_of_isQuadric toE hQ] at h
  have hsum : ∑ w : Vertex 4, toE (quadCoeff P top4V w) * lowerLayerE a b c d w =
      xE a b c d 0 + toE (c / a) * xE a b c d 1 + toE (d / a) * xE a b c d 2 +
        toE a⁻¹ * xE a b c d 3 := by
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        Finset.biUnion (Finset.univ : Finset (Fin 5))
          (fun k ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k)) := by
      ext w; simp
    rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ disjoint_weightFin5_filter k₁ k₂ hne)]
    simp only [Fin.sum_univ_five]
    have hk (k : Fin 5) :
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k),
          toE (quadCoeff P top4V w) * lowerLayerE a b c d w =
        toE (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k), hK P w) *
          xE a b c d k := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwk := (Finset.mem_filter.mp hw).2
      simp [lowerLayerE, hwk, hK]
    rw [hk 0, hk 1, hk 2, hk 3, hk 4,
      sum_hK_weight hQ h1 0, sum_hK_weight hQ h1 1, sum_hK_weight hQ h1 2,
      sum_hK_weight hQ h1 3, sum_hK_weight hQ h1 4]
    simp
  rw [hsum, UE] at h
  have heq : toE (linCoeff P top4V) = toE (b / a) := by linear_combination h
  exact toE_injective heq

end GenericLayer

section FirstForms

variable {K : Type*} [Field K]

/-- Polynomial ring in the 26 initial deviations `e_M` over `E = LayerField K`. -/
abbrev DevRing (K : Type*) [Field K] := MvPolynomial (Cube.InitialVertex 4) (LayerField K)

/-- The first lower output variation `Z_j = - ∑_{v ≠ T} g_v e_{insertNth j false v}`. -/
noncomputable def ZForm (g : Vertex 4 → LayerField K) (j : Fin 5) : DevRing K :=
  -∑ v : {v : Vertex 4 // v ≠ top4V},
    C (g v.val) * X ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩

/-- The first upper input variation `U_i` (15 proper slots; `0` at `top4V`). -/
noncomputable def UForm (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4) : DevRing K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then X ⟨Fin.insertNth i true v, h⟩
  else if v = top4V then 0
  else ZForm g (missCoord (Fin.insertNth i true v))

/-- The linear form `∑_{v ≠ T} h_v (U_i)_v`. -/
noncomputable def LForm (g h : Vertex 4 → LayerField K) (i : Fin 5) : DevRing K :=
  ∑ v : {v : Vertex 4 // v ≠ top4V}, C (h v.val) * UForm g i v.val

/-- The actual first upper slopes `L_i` for one-step `P`. -/
noncomputable def LOneStep (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) : DevRing K :=
  LForm (gE P a b c d) (fun v ↦ toE (hK P v)) i

/-- The actual first upper constants `M_i` for one-step `P`. -/
noncomputable def MOneStep (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) : DevRing K :=
  LForm (gE P a b c d) (fun v ↦ eval₂ toE (upperLayerE a b c d 0) (pderiv v P)) i

/-- The `5 × 5` zero-diagonal matrix with off-diagonal entry `v (ell i j)`. -/
def zeroDiagMat {R : Type*} [Zero R] (v : Fin 4 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j ↦ if i = j then 0 else v (ell i j)

/-- The singleton-block matrix `M₁ = I - B(r) C(p)`. -/
def singletonBlock {R : Type*} [CommRing R] (r p : Fin 4 → R) : Matrix (Fin 5) (Fin 5) R :=
  1 - zeroDiagMat r * zeroDiagMat p

theorem zeroDiagMat_row_sub {R : Type*} [CommRing R] (v : Fin 4 → R) (n : Fin 4) (k : Fin 5) :
    zeroDiagMat v n.castSucc k - zeroDiagMat v n.succ k =
      v n * ((if k = n.succ then 1 else 0) - (if k = n.castSucc then 1 else 0)) := by
  have hcs : n.castSucc ≠ n.succ := castSucc_ne_succ n
  by_cases h1 : k = n.castSucc
  · subst h1
    simp [zeroDiagMat, hcs, hcs.symm, ell_succ_castSucc]
  · by_cases h2 : k = n.succ
    · subst h2
      simp [zeroDiagMat, hcs, hcs.symm, ell_castSucc_succ]
    · have h1' : n.castSucc ≠ k := Ne.symm h1
      have h2' : n.succ ≠ k := Ne.symm h2
      simp [zeroDiagMat, h1, h2, h1', h2', ell_adjacent_eq n k h1 h2]

theorem zeroDiagMat_mul_ones {R : Type*} [CommRing R] (v : Fin 4 → R) (i : Fin 5) :
    ∑ j : Fin 5, zeroDiagMat v i j = ∑ k : Fin 4, v k := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [zeroDiagMat, ite_true, add_zero]
  refine Finset.sum_bij (fun j _ ↦ ell i j) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k _ ↦ ⟨i.succAbove k, ?_, ell_succAbove i k⟩)
    (fun j hj ↦ ?_)
  · have h1 : j₁ ≠ i := Finset.ne_of_mem_erase hj₁
    have h2 : j₂ ≠ i := Finset.ne_of_mem_erase hj₂
    rw [← succAbove_ell i j₁ h1, ← succAbove_ell i j₂ h2, h]
  · exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
  · have hj' : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hj']

theorem singletonBlock_row_sub {R : Type*} [CommRing R] (r p : Fin 4 → R) (n : Fin 4) (k : Fin 5) :
    singletonBlock r p n.castSucc k - singletonBlock r p n.succ k =
      (1 - r n * p n) * ((if k = n.castSucc then 1 else 0) - (if k = n.succ then 1 else 0)) := by
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  have hsum : (∑ j : Fin 5, zeroDiagMat r n.castSucc j * zeroDiagMat p j k) -
      (∑ j : Fin 5, zeroDiagMat r n.succ j * zeroDiagMat p j k) =
      r n * (zeroDiagMat p n.succ k - zeroDiagMat p n.castSucc k) := by
    rw [← Finset.sum_sub_distrib]
    have hterm (j : Fin 5) :
        zeroDiagMat r n.castSucc j * zeroDiagMat p j k -
          zeroDiagMat r n.succ j * zeroDiagMat p j k =
        (zeroDiagMat r n.castSucc j - zeroDiagMat r n.succ j) * zeroDiagMat p j k := by ring
    simp_rw [hterm, zeroDiagMat_row_sub]
    have hne : n.castSucc ≠ n.succ := castSucc_ne_succ n
    have hsplit : ∀ j : Fin 5,
        r n * ((if j = n.succ then 1 else 0) - (if j = n.castSucc then 1 else 0)) *
          zeroDiagMat p j k =
        (if j = n.succ then r n * zeroDiagMat p j k else 0) -
          (if j = n.castSucc then r n * zeroDiagMat p j k else 0) := by
      intro j
      by_cases h1 : j = n.succ
      · subst h1; simp [hne.symm]
      · by_cases h2 : j = n.castSucc
        · subst h2; simp [hne]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hp := zeroDiagMat_row_sub p n k
  have h1 : (if n.castSucc = k then (1 : R) else 0) = if k = n.castSucc then 1 else 0 := by
    by_cases h : k = n.castSucc <;> simp [h, eq_comm]
  have h2 : (if n.succ = k then (1 : R) else 0) = if k = n.succ then 1 else 0 := by
    by_cases h : k = n.succ <;> simp [h, eq_comm]
  rw [h1, h2]
  linear_combination -hsum + r n * hp

/-- Coefficient of `X M` in `ZForm g j`. -/
theorem coeff_ZForm (g : Vertex 4 → LayerField K) (j : Fin 5) (M : Cube.InitialVertex 4) :
    (ZForm g j).coeff (Finsupp.single M 1) =
      if M.val j = false then -g (Fin.removeNth j M.val) else 0 := by
  classical
  rw [ZForm, coeff_neg]
  have hsum : (∑ v : {v : Vertex 4 // v ≠ top4V},
      C (g v.val) * X (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ :
        Cube.InitialVertex 4)).coeff (Finsupp.single M 1) =
      ∑ v : {v : Vertex 4 // v ≠ top4V},
        g v.val * if (Fin.insertNth j false v.val : Vertex 5) = M.val then 1 else 0 := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
    congr 1
    by_cases h : (Fin.insertNth j false v.val : Vertex 5) = M.val
    · have hsub : (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ :
          Cube.InitialVertex 4) = M := Subtype.ext h
      simp [h]
    · have hsub : (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ :
          Cube.InitialVertex 4) ≠ M := fun he ↦ h (congrArg Subtype.val he)
      have hne : Finsupp.single (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ :
          Cube.InitialVertex 4) (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
        rw [Finsupp.single_eq_of_ne hsub.symm, Finsupp.single_eq_same] at h1
        exact zero_ne_one h1
      simp [h, hne]
  rw [hsum]
  by_cases hMj : M.val j = false
  · simp only [hMj, ite_true]
    have hne : (Fin.removeNth j M.val : Vertex 4) ≠ top4V := removeNth_ne_top M j hMj
    rw [Finset.sum_eq_single ⟨Fin.removeNth j M.val, hne⟩]
    · have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
        rw [← hMj, Fin.insertNth_self_removeNth]
      simp [hins]
    · intro v _ hv
      have hne' : (Fin.insertNth j false v.val : Vertex 5) ≠ M.val := fun he ↦ by
        apply hv; apply Subtype.ext
        have := congrArg (Fin.removeNth j) he
        simpa using this
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hMj, Bool.true_eq_false, ite_false]
    have hzero : ∑ v : {v : Vertex 4 // v ≠ top4V},
        g v.val * (if (Fin.insertNth j false v.val : Vertex 5) = M.val then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      have hne' : (Fin.insertNth j false v.val : Vertex 5) ≠ M.val := fun he ↦ hMj (by
        rw [← he]; simp)
      simp [hne']
    rw [neg_eq_zero]
    exact hzero

/-- Coefficient of `X M` in `LForm g h i`. -/
theorem coeff_LForm (g h : Vertex 4 → LayerField K) (i : Fin 5) (M : Cube.InitialVertex 4) :
    (LForm g h i).coeff (Finsupp.single M 1) =
      (if M.val i = true then h (Fin.removeNth i M.val) else 0) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ M.val j = false),
        h (lagW3 (ell i j)) * g (Fin.removeNth j M.val) := by
  classical
  rw [LForm, coeff_sum]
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
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2),
      (C (h v.val) * UForm g i v.val).coeff (Finsupp.single M 1) =
      if M.val i = true then h (Fin.removeNth i M.val) else 0 := by
    have hterm : ∀ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2),
        (C (h v.val) * UForm g i v.val).coeff (Finsupp.single M 1) =
        h v.val * if (Fin.insertNth i true v.val : Vertex 5) = M.val then 1 else 0 := by
      intro v hv
      have hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4 :=
        weight_insertNth_true_le_three (Finset.mem_filter.mp hv).2 i
      simp only [UForm, hw, dite_true, coeff_C_mul, coeff_X]
      congr 1
      by_cases he : (Fin.insertNth i true v.val : Vertex 5) = M.val
      · have hsub : (⟨Fin.insertNth i true v.val, hw⟩ : Cube.InitialVertex 4) = M := Subtype.ext he
        simp [he]
      · have hsub : (⟨Fin.insertNth i true v.val, hw⟩ : Cube.InitialVertex 4) ≠ M :=
          fun h' ↦ he (congrArg Subtype.val h')
        have hne : Finsupp.single (⟨Fin.insertNth i true v.val, hw⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
            Finsupp.single M 1 := fun h' ↦ by
          have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) h'
          rw [Finsupp.single_eq_of_ne hsub.symm, Finsupp.single_eq_same] at h1
          exact zero_ne_one h1
        simp [he, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hMi : M.val i = true
    · simp only [hMi, ite_true]
      have hrem_w : weight (Fin.removeNth i M.val : Vertex 4) ≤ 2 := by
        have hMw := M.property
        have hins : (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val := by
          rw [← hMi, Fin.insertNth_self_removeNth]
        rw [← weight_insertNth_true_lt4_iff i, hins]; exact hMw
      have hrem_ne : (Fin.removeNth i M.val : Vertex 4) ≠ top4V := by
        intro htop
        have := (Cube.CountingCompletion.weight_eq_dimension _).mpr htop
        omega
      rw [Finset.sum_eq_single ⟨Fin.removeNth i M.val, hrem_ne⟩]
      · have hins : (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val := by
          rw [← hMi, Fin.insertNth_self_removeNth]
        simp [hins]
      · intro v _ hv
        have hne' : (Fin.insertNth i true v.val : Vertex 5) ≠ M.val := fun he ↦ by
          apply hv; apply Subtype.ext
          have := congrArg (Fin.removeNth i) he
          simpa using this
        simp [hne']
      · intro hm
        have hmem : (⟨Fin.removeNth i M.val, hrem_ne⟩ : {v : Vertex 4 // v ≠ top4V}) ∈
            Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_w⟩
        exact absurd hmem hm
    · simp only [hMi]
      apply Finset.sum_eq_zero
      intro v _
      have hne' : (Fin.insertNth i true v.val : Vertex 5) ≠ M.val := fun he ↦ hMi (by rw [← he]; simp)
      simp [hne']
  have hpart2 : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3),
      (C (h v.val) * UForm g i v.val).coeff (Finsupp.single M 1) =
      -∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ M.val j = false),
        h (lagW3 (ell i j)) * g (Fin.removeNth j M.val) := by
    have hbij : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3),
        (C (h v.val) * UForm g i v.val).coeff (Finsupp.single M 1) =
        ∑ k : Fin 4, (C (h (lagW3 k)) * ZForm g (i.succAbove k)).coeff (Finsupp.single M 1) := by
      refine Finset.sum_bij (fun v _ ↦ lagW3Idx v.val) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ Subtype.ext (by
          rw [← lagW3_lagW3Idx v₁.val (Finset.mem_filter.mp hv₁).2,
              ← lagW3_lagW3Idx v₂.val (Finset.mem_filter.mp hv₂).2, heq]))
        (fun k _ ↦ ⟨⟨lagW3 k, lagW3_ne_top4V k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_lagW3 k⟩, lagW3Idx_lagW3 k⟩)
        (fun v hv ↦ ?_)
      have hw := (Finset.mem_filter.mp hv).2
      have heq : lagW3 (lagW3Idx v.val) = v.val := lagW3_lagW3Idx v.val hw
      have hnotlt : ¬ weight (Fin.insertNth i true v.val : Vertex 5) < 4 := by
        rw [weight_insertNth_true_lt4_iff]; omega
      have hU : UForm g i v.val = ZForm g (i.succAbove (lagW3Idx v.val)) := by
        unfold UForm
        rw [dite_eq_right hnotlt, ite_eq_right v.property, ← heq, missCoord_insertNth_true_lagW3, lagW3Idx_lagW3]
      rw [hU, heq]
    rw [hbij]
    simp_rw [coeff_C_mul, coeff_ZForm]
    rw [← Finset.sum_neg_distrib]
    have hsum4 : ∑ k : Fin 4, h (lagW3 k) *
        (if M.val (i.succAbove k) = false then -g (Fin.removeNth (i.succAbove k) M.val) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ M.val (i.succAbove k) = false),
          -(h (lagW3 k) * g (Fin.removeNth (i.succAbove k) M.val)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum4]
    refine Finset.sum_bij (fun k _ ↦ i.succAbove k) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ heq ↦ Fin.succAbove_right_injective heq)
      (fun j hj ↦ ?_) (fun k _ ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succAbove_ne i k, (Finset.mem_filter.mp hk).2⟩
    · have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨ell i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, succAbove_ell i j hj'.1⟩
      rw [succAbove_ell i j hj'.1]; exact hj'.2
    · rw [ell_succAbove]
  rw [hpart1, hpart2, sub_eq_add_neg]

/-- `LForm g h i` is homogeneous linear (no constant term, degree at most 1): it is uniquely
determined by its coefficients at `Finsupp.single M 1`. -/
theorem LForm_eq_sum_single (g h : Vertex 4 → LayerField K) (i : Fin 5) :
    LForm g h i = ∑ M : Cube.InitialVertex 4,
      C ((LForm g h i).coeff (Finsupp.single M 1)) * X M := by
  classical
  have hlin : ∀ p : DevRing K, (∃ c : Cube.InitialVertex 4 → LayerField K, p = ∑ M, C (c M) * X M) →
      p = ∑ M, C (p.coeff (Finsupp.single M 1)) * X M := by
    rintro p ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    congr 1
    rw [coeff_sum, Finset.sum_eq_single M]
    · simp
    · intro N _ hNM
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
        rw [Finsupp.single_eq_of_ne hNM.symm, Finsupp.single_eq_same] at h1
        exact zero_ne_one h1
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ M) hm
  apply hlin
  have hZ : ∀ j, ∃ c : Cube.InitialVertex 4 → LayerField K, ZForm g j = ∑ M, C (c M) * X M := by
    intro j
    refine ⟨fun M ↦ if M.val j = false then -g (Fin.removeNth j M.val) else 0, ?_⟩
    rw [ZForm, ← Finset.sum_neg_distrib]
    have hrhs : ∑ M : Cube.InitialVertex 4,
        C (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * X M =
        ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
          -(C (g (Fin.removeNth j M.val)) * X M) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs
      · rw [map_neg]; ring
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
  have hU : ∀ v, ∃ c : Cube.InitialVertex 4 → LayerField K, UForm g i v = ∑ M, C (c M) * X M := by
    intro v
    unfold UForm
    split_ifs with hw hv
    · refine ⟨fun M ↦ if M = ⟨Fin.insertNth i true v, hw⟩ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨Fin.insertNth i true v, hw⟩]
      · simp
      · intro M _ hM; simp [hM]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact ⟨0, by simp⟩
    · exact hZ _
  choose cU hcU using fun v : {v : Vertex 4 // v ≠ top4V} ↦ hU v.val
  refine ⟨fun M ↦ ∑ v : {v : Vertex 4 // v ≠ top4V}, h v.val * cU v M, ?_⟩
  rw [LForm]
  simp_rw [hcU, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- Adjacent comparison of `LForm g h n.castSucc` and `LForm g h n.succ` at `M = insertNth n.castSucc true v`
for `v n = false` and `weight v ≤ 2`. -/
theorem coeff_LForm_adjacent_sub (g h : Vertex 4 → LayerField K) (n : Fin 4)
    {v : Vertex 4} (hv : v n = false) (hw : weight v ≤ 2) :
    (LForm g h n.castSucc - LForm g h n.succ).coeff
        (Finsupp.single ⟨Fin.insertNth n.castSucc true v, weight_insertNth_true_le_three hw n.castSucc⟩ 1) =
      h v - h (lagW3 n) * g (update v n true) := by
  set M : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth n.castSucc true v, weight_insertNth_true_le_three hw n.castSucc⟩
  have hM1 : M.val n.castSucc = true := by simp [M]
  have hM2 : M.val n.succ = false := insertNth_castSucc_true_at_succ n v hv
  have hrem1 : (Fin.removeNth n.castSucc M.val : Vertex 4) = v := by simp [M]
  have hrem2 : (Fin.removeNth n.succ M.val : Vertex 4) = update v n true :=
    removeNth_insertNth_castSucc_succ n v hv
  rw [coeff_sub, coeff_LForm, coeff_LForm, hM1, hM2, hrem1]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hS1 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.castSucc ∧ M.val j = false) =
      insert n.succ (Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.castSucc ∧ j ≠ n.succ ∧ M.val j = false)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, hM⟩
      by_cases h2 : j = n.succ
      · left; exact h2
      · right; exact ⟨h1, h2, hM⟩
    · rintro (rfl | ⟨h1, _, hM⟩)
      · exact ⟨(castSucc_ne_succ n).symm, hM2⟩
      · exact ⟨h1, hM⟩
  have hS2 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.succ ∧ M.val j = false) =
      Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.castSucc ∧ j ≠ n.succ ∧ M.val j = false) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h2, hM⟩
      refine ⟨fun h1 ↦ ?_, h2, hM⟩
      rw [h1, hM1] at hM; exact Bool.noConfusion hM
    · rintro ⟨_, h2, hM⟩; exact ⟨h2, hM⟩
  rw [hS1, Finset.sum_insert (by simp), hS2, ell_castSucc_succ, hrem2]
  have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.castSucc ∧ j ≠ n.succ ∧ M.val j = false),
        h (lagW3 (ell n.castSucc j)) * g (Fin.removeNth j M.val) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ n.castSucc ∧ j ≠ n.succ ∧ M.val j = false),
        h (lagW3 (ell n.succ j)) * g (Fin.removeNth j M.val) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [ell_adjacent_eq n j hj'.1 hj'.2.1]
  rw [heq]; ring

/-- Singleton initial vertex `{k}` of the 5-cube. -/
def singInit (k : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (fun _ ↦ false) k true, by revert k; decide⟩

private theorem removeNth_singInit_eq (j k : Fin 5) (hjk : j ≠ k) :
    (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) := by
  revert j k; decide

/-- The singleton-deviation coefficients of `LForm g h i` (with `h bot4V = 1`) form the matrix
`M₁ = I - B(r) C(p)`. -/
theorem coeff_LForm_singInit (g h : Vertex 4 → LayerField K) (hbot : h bot4V = 1)
    (i k : Fin 5) :
    (LForm g h i).coeff (Finsupp.single (singInit k) 1) =
      singletonBlock (fun n ↦ h (lagW3 n)) (fun n ↦ g (singV n)) i k := by
  rw [coeff_LForm]
  have h1 : (if (singInit k).val i = true then h (Fin.removeNth i (singInit k).val) else 0) =
      if i = k then 1 else 0 := by
    by_cases hik : i = k
    · subst hik
      have ht : (singInit i).val i = true := by simp [singInit]
      have hrem : (Fin.removeNth i (singInit i).val : Vertex 4) = bot4V := by revert i; decide
      simp [ht, hrem, hbot]
    · have hf : (singInit k).val i = false := by simp [singInit, hik]
      simp [hf, hik]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ (singInit k).val j = false),
        h (lagW3 (ell i j)) * g (Fin.removeNth j (singInit k).val) =
      ∑ j : Fin 5, zeroDiagMat (fun n ↦ h (lagW3 n)) i j *
        zeroDiagMat (fun n ↦ g (singV n)) j k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfalse : (singInit k).val j = false ↔ j ≠ k := by
      by_cases h : j = k <;> simp [singInit, h]
    by_cases hji : j = i
    · subst hji; simp [zeroDiagMat]
    · by_cases hjk : j = k
      · subst hjk; simp [zeroDiagMat, hfalse]
      · simp [zeroDiagMat, hji, hjk, Ne.symm hji, hfalse, removeNth_singInit_eq j k hjk]
  rw [h1, h2]
  simp [singletonBlock, Matrix.one_apply, Matrix.mul_apply]

end FirstForms

section ConstantGradientNormalForm

variable {K : Type*} [Field K]

/-- The affine top-derivative factor `A = b/a + ∑_{v ≠ T} h_v X_v` (with `h_T = 0`). -/
noncomputable def A_poly (P : MvPolynomial (Vertex 4) K) (a b : K) : MvPolynomial (Vertex 4) K :=
  C (b / a) + ∑ v : Vertex 4, C (hK P v) * X v

/-- The affine bottom-derivative factor `D = b + ∑_v g_v X_v` (with `g_∅ = 0, g_T = 1`). -/
noncomputable def D_poly (b : K) (g : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  C b + ∑ v : Vertex 4, C (g v) * X v

/-- The linear part `Ahat(V) = ∑_{v ≠ T} h_v X_v` of `A`. -/
noncomputable def Ahat_poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (hK P v) * X v

/-- The linear part `G(V) = ∑_{v ≠ T} g_v X_v` of `D` (with top omitted). -/
noncomputable def G_poly (g : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ v ∈ Finset.univ.filter (· ≠ top4V), C (g v) * X v

/-- The homogeneous quadratic part `Q(V)` of `P` with the top variable set to zero:
`Q(V) = ∑_{u < v, u,v ≠ T} q_{u,v} X_u X_v`. -/
noncomputable def Q_poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ u ∈ Finset.univ.filter (· ≠ top4V),
    ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
      C (quadCoeff P u v) * X u * X v

theorem pderiv_top_eq_A_poly {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) :
    pderiv top4V P = A_poly P a b := by
  rw [pderiv_eq_of_isQuadric hQ top4V, linCoeff_top_eq hQ h1, A_poly]
  rfl

/-- Constant lower gradient `g_v ∈ K` determines `quadCoeff P bot4V v`, `linCoeff P v`,
and all three middle layer sums of `quadCoeff P v w`. -/
theorem constGrad_coeffs {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v)) :
    (∀ v, quadCoeff P bot4V v = g v) ∧
    (∀ v, linCoeff P v = (b / a) * g v + b * hK P v) ∧
    (∀ v, ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1), quadCoeff P v w =
      (c / a) * g v + a * hK P v) ∧
    (∀ v, ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), quadCoeff P v w =
      (d / a) * g v + c * hK P v) ∧
    (∀ v, ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3), quadCoeff P v w =
      a⁻¹ * g v + d * hK P v) := by
  have _ := h1
  have hpoly (v : Vertex 4) :
      C (linCoeff P v) +
        C (quadCoeff P v bot4V) * X 0 +
        C (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1), quadCoeff P v w) * X 1 +
        C (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), quadCoeff P v w) * X 2 +
        C (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3), quadCoeff P v w) * X 3 +
        C (quadCoeff P v top4V) * (-C a * X 1 - C c * X 2 - C d * X 3 - C b) =
      C (g v) * UPoly a b c d := by
    apply IsFractionRing.injective (LayerRing K) (LayerField K)
    have hv := hg v
    rw [gE, div_eq_iff (UE_ne_zero a b c d), UE_eq_algebraMap, eval₂_pderiv_of_isQuadric toE hQ] at hv
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        Finset.biUnion (Finset.univ : Finset (Fin 5))
          (fun k ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k)) := by
      ext w; simp
    rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ disjoint_weightFin5_filter k₁ k₂ hne)] at hv
    simp only [Fin.sum_univ_five] at hv
    have hk (k : Fin 5) :
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k),
          toE (quadCoeff P v w) * lowerLayerE a b c d w =
        toE (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k), quadCoeff P v w) *
          xE a b c d k := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwk := (Finset.mem_filter.mp hw).2
      simp [lowerLayerE, hwk]
    rw [hk 0, hk 1, hk 2, hk 3, hk 4] at hv
    have hf0 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 0) = {bot4V} := by
      ext w; simp [weightFin5_eq_zero_iff]
    have hf4 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 4) = {top4V} := by
      ext w; simp [weightFin5_eq_four_iff]
    rw [hf0, hf4, Finset.sum_singleton, Finset.sum_singleton] at hv
    simp only [map_add, map_sub, map_mul, map_neg, xE, toE, RingHom.comp_apply] at hv ⊢
    linear_combination hv
  have hX0 (v : Vertex 4) : quadCoeff P bot4V v = g v := by
    have he := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) (hpoly v)
    have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) (hpoly v)
    simp [UPoly] at he h0
    rw [quadCoeff_symm]
    linear_combination he - h0
  have hlin (v : Vertex 4) : linCoeff P v = (b / a) * g v + b * hK P v := by
    have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) (hpoly v)
    simp [UPoly] at h0
    rw [hK, quadCoeff_symm]
    linear_combination h0
  have hX1 (v : Vertex 4) :
      ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1), quadCoeff P v w =
        (c / a) * g v + a * hK P v := by
    have he := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) (hpoly v)
    have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) (hpoly v)
    simp [UPoly] at he h0
    rw [hK, quadCoeff_symm]
    linear_combination he - h0
  have hX2 (v : Vertex 4) :
      ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), quadCoeff P v w =
        (d / a) * g v + c * hK P v := by
    have he := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) (hpoly v)
    have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) (hpoly v)
    simp [UPoly] at he h0
    rw [hK, quadCoeff_symm]
    linear_combination he - h0
  have hX3 (v : Vertex 4) :
      ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3), quadCoeff P v w =
        a⁻¹ * g v + d * hK P v := by
    have he := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) (hpoly v)
    have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) (hpoly v)
    simp [UPoly] at he h0
    rw [hK, quadCoeff_symm]
    linear_combination he - h0
  exact ⟨hX0, hlin, hX1, hX2, hX3⟩

/-- Under constant lower gradient `g_v ∈ K`, the entire gradient of `P` vanishes at `Y(τ)`. -/
theorem eval₂_upperLayerE_pderiv_eq_zero_of_constGrad {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v)) (v : Vertex 4) :
    eval₂ toE (upperLayerE a b c d (τE a b c d)) (pderiv v P) = 0 := by
  obtain ⟨hX0, hlin, hX1, hX2, hX3⟩ := constGrad_coeffs hQ h1 hg
  rw [eval₂_pderiv_of_isQuadric toE hQ]
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      Finset.biUnion (Finset.univ : Finset (Fin 5))
        (fun k ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k)) := by
    ext w; simp
  rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ disjoint_weightFin5_filter k₁ k₂ hne)]
  simp only [Fin.sum_univ_five]
  have hk (k : Fin 5) :
      ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k),
        toE (quadCoeff P v w) * upperLayerE a b c d (τE a b c d) w =
      toE (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k), quadCoeff P v w) *
        (![xE a b c d 1, xE a b c d 2, xE a b c d 3, xE a b c d 4, τE a b c d] : Fin 5 → LayerField K) k := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwk := (Finset.mem_filter.mp hw).2
    rw [upperLayerE_eq_layer, hwk]
  rw [hk 0, hk 1, hk 2, hk 3, hk 4]
  have hf0 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 0) = {bot4V} := by
    ext w; simp [weightFin5_eq_zero_iff]
  have hf4 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 4) = {top4V} := by
    ext w; simp [weightFin5_eq_four_iff]
  rw [hf0, hf4, Finset.sum_singleton, Finset.sum_singleton,
    quadCoeff_symm P v bot4V, hX0 v, hlin v, hX1 v, hX2 v, hX3 v,
    quadCoeff_symm P v top4V]
  change toE (b / a * g v + b * hK P v) +
    (toE (g v) * xE a b c d 1 +
     toE (c / a * g v + a * hK P v) * xE a b c d 2 +
     toE (d / a * g v + c * hK P v) * xE a b c d 3 +
     toE (a⁻¹ * g v + d * hK P v) * xE a b c d 4 +
     toE (hK P v) * τE a b c d) = 0
  have ha : toE a ≠ 0 := fun h ↦ h1.1 (toE_injective (by simpa using h))
  have hH0 := oneStep_H0_upper a b c d
  have hH1 := oneStep_H1_upper a b c d (τE a b c d)
  simp only [sub_self] at hH1
  simp only [map_add, map_mul, map_div₀, map_inv₀]
  field_simp [ha]
  linear_combination toE (g v) * hH0 + toE a * toE (hK P v) * hH1

/-- Exact multiaffine Taylor expansion at any point `y` for any multiaffine quadric `P` over any
commutative `K`-algebra `R`. -/
theorem eval₂_add_of_isQuadric {R : Type*} [CommRing R] (f : K →+* R)
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (y V : Vertex 4 → R) :
    eval₂ f (y + V) P =
      eval₂ f y P +
      ∑ v : Vertex 4, eval₂ f y (pderiv v P) * V v +
      ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        f (quadCoeff P u v) * V u * V v := by
  classical
  refine quadric_linear_ind hQ (fun Q ↦
      eval₂ f (y + V) Q =
        eval₂ f y Q +
        ∑ v : Vertex 4, eval₂ f y (pderiv v Q) * V v +
        ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          f (quadCoeff Q u v) * V u * V v) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [quadCoeff]
  · intro p q hp hq
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib] at hp hq ⊢
    have hqadd (u v : Vertex 4) : quadCoeff (p + q) u v = quadCoeff p u v + quadCoeff q u v := by
      unfold quadCoeff; split_ifs <;> simp
    simp_rw [hqadd, map_add, add_mul, Finset.sum_add_distrib]
    linear_combination hp + hq
  · intro s p hp
    simp only [eval₂_mul, eval₂_C, pderiv_C_mul, mul_assoc, ← Finset.mul_sum] at hp ⊢
    have hqmul (u v : Vertex 4) : quadCoeff (C s * p) u v = s * quadCoeff p u v := by
      unfold quadCoeff; split_ifs <;> simp
    simp_rw [hqmul, map_mul, mul_assoc, ← Finset.mul_sum]
    linear_combination f s * hp
  · simp only [eval₂_one, pderiv_one, eval₂_zero, zero_mul, Finset.sum_const_zero, add_zero]
    symm
    rw [add_eq_left]
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v hv
    have huv : u ≠ v := fun h ↦ by subst h; simp at hv
    have h0 : (1 : MvPolynomial (Vertex 4) K).coeff (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
      rw [coeff_one, ite_eq_right]
      intro heq
      have := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m u) heq
      simp [huv] at this
    simp [quadCoeff, huv, h0]
  · intro w
    simp only [eval₂_X, Pi.add_apply, pderiv_X, Pi.single_apply]
    have hsum1 : ∑ v : Vertex 4, eval₂ f y (if w = v then (1 : MvPolynomial (Vertex 4) K) else 0) * V v = V w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    have hsum2 : ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        f (quadCoeff (X w) u v) * V u * V v = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v hv
      have huv : u ≠ v := fun h ↦ by subst h; simp at hv
      have hc : (X w : MvPolynomial (Vertex 4) K).coeff (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
        rw [coeff_X, ite_eq_right]
        intro heq
        have hsum := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum fun _ e ↦ e) heq
        rw [Finsupp.sum_single_index rfl,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
        omega
      simp [quadCoeff, huv, hc]
    rw [hsum1, hsum2, add_zero]
  · intro u₀ v₀ huv₀
    simp only [eval₂_mul, eval₂_X, Pi.add_apply, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply]
    have hsum1 : ∑ v : Vertex 4,
        eval₂ f y (X u₀ * (if v₀ = v then (1 : MvPolynomial (Vertex 4) K) else 0) +
          X v₀ * (if u₀ = v then 1 else 0)) * V v =
        y u₀ * V v₀ + y v₀ * V u₀ := by
      have hpt (v : Vertex 4) :
          eval₂ f y (X u₀ * (if v₀ = v then (1 : MvPolynomial (Vertex 4) K) else 0) +
            X v₀ * (if u₀ = v then 1 else 0)) * V v =
          (if v = v₀ then y u₀ * V v else 0) + (if v = u₀ then y v₀ * V v else 0) := by
        by_cases h1 : v = v₀
        · subst h1; simp [huv₀, huv₀.symm]
        · by_cases h2 : v = u₀
          · subst h2; simp [huv₀, huv₀.symm]
          · simp [Ne.symm h1, Ne.symm h2, h1, h2]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hquad (u v : Vertex 4) (huv : u ≠ v) :
        quadCoeff (X u₀ * X v₀ : MvPolynomial (Vertex 4) K) u v =
          if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then 1 else 0 := by
      have hmon : (X u₀ * X v₀ : MvPolynomial (Vertex 4) K) =
          monomial (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      simp only [quadCoeff, huv, ite_false, hmon, coeff_monomial]
      congr 1; apply propext; constructor
      · intro heq
        have hu := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m u) heq
        have hv := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m v) heq
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, huv, Ne.symm huv,
          ite_false, add_zero, zero_add] at hu hv
        by_cases h1 : u₀ = u
        · subst h1
          have h2 : v₀ = v := by
            by_contra h2
            simp [huv, h2] at hv
          left; exact ⟨rfl, h2.symm⟩
        · have h2 : v₀ = u := by
            by_contra h2
            simp [h1, h2] at hu
          subst h2
          have h3 : u₀ = v := by
            by_contra h3
            simp [h3, huv] at hv
          right; exact ⟨rfl, h3.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    have hsum2 : ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        f (quadCoeff (X u₀ * X v₀) u v) * V u * V v = V u₀ * V v₀ := by
      rcases lt_or_gt_of_ne (fun he ↦ huv₀ ((Fintype.equivFin (Vertex 4)).injective he)) with hlt | hgt
      · rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single v₀]
          · simp [hquad u₀ v₀ huv₀]
          · intro v hv hvv₀
            have huv : u₀ ≠ v := fun h ↦ by subst h; simp at hv
            simp [hquad u₀ v huv, hvv₀, huv₀]
          · intro hv₀; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hlt⟩) hv₀
        · intro u _ huu₀
          apply Finset.sum_eq_zero; intro v hv
          have huv : u ≠ v := fun h ↦ by subst h; simp at hv
          have hlt' := (Finset.mem_filter.mp hv).2
          have hne1 : ¬(u = u₀ ∧ v = v₀) := fun h ↦ huu₀ h.1
          have hne2 : ¬(u = v₀ ∧ v = u₀) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hlt hlt'
          simp [hquad u v huv, hne1, hne2]
        · intro hu₀; exact absurd (Finset.mem_univ u₀) hu₀
      · rw [Finset.sum_eq_single v₀]
        · rw [Finset.sum_eq_single u₀]
          · simp [hquad v₀ u₀ huv₀.symm, mul_comm]
          · intro v hv hvu₀
            have huv : v₀ ≠ v := fun h ↦ by subst h; simp at hv
            simp [hquad v₀ v huv, hvu₀, huv₀.symm]
          · intro hu₀; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hgt⟩) hu₀
        · intro u _ huv₀'
          apply Finset.sum_eq_zero; intro v hv
          have huv : u ≠ v := fun h ↦ by subst h; simp at hv
          have hlt' := (Finset.mem_filter.mp hv).2
          have hne1 : ¬(u = u₀ ∧ v = v₀) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hgt hlt'
          have hne2 : ¬(u = v₀ ∧ v = u₀) := fun h ↦ huv₀' h.1
          simp [hquad u v huv, hne1, hne2]
        · intro hv₀; exact absurd (Finset.mem_univ v₀) hv₀
    rw [hsum1, hsum2]; ring

/-- Splitting a symmetric pair sum over `u < v` into pairs involving `top4V` and pairs avoiding `top4V`. -/
private theorem sum_lt_split_top4V {R : Type*} [CommRing R] (c : Vertex 4 → Vertex 4 → R)
    (hsym : ∀ u v, c u v = c v u) (V : Vertex 4 → R) (W : R) :
    ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
      c u v * update V top4V W u * update V top4V W v =
    (∑ u ∈ Finset.univ.filter (· ≠ top4V), c top4V u * V u) * W +
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        c u v * V u * V v := by
  classical
  set V' := update V top4V W
  -- Step 1: separate `u = top4V` from `u ≠ top4V`
  have h1 : ∑ u : Vertex 4,
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        c u v * V' u * V' v =
      (∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) top4V < Fintype.equivFin (Vertex 4) v),
        c top4V v * V v * W) +
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          c u v * V' u * V' v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ top4V := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv).2)
      simp only [V', update_self, update_of_ne hvt]; ring
    · refine Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
  -- Step 2: for each `u ≠ top4V`, separate `v = top4V` from `v ≠ top4V`
  have h2 (u : Vertex 4) (hu : u ≠ top4V) :
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        c u v * V' u * V' v =
      (if Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) top4V then
        c top4V u * V u * W else 0) +
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        c u v * V u * V v := by
    by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) top4V
    · simp only [hlt, ite_true]
      have hmem : top4V ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [V', update_of_ne hu, update_self, hsym u top4V]
      · refine Finset.sum_congr (by ext v; simp) fun v hv ↦ ?_
        have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
        simp [V', hu, hvt]
    · simp only [hlt, ite_false, zero_add]
      refine Finset.sum_congr ?_ fun v hv ↦ ?_
      · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv' ↦ ⟨fun h ↦ hlt (h ▸ hv'), hv'⟩, fun hv' ↦ hv'.2⟩
      · have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
        simp [V', hu, hvt]
  rw [h1]
  have h2sum : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        c u v * V' u * V' v =
      (∑ u ∈ Finset.univ.filter (fun u ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) top4V),
        c top4V u * V u * W) +
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          c u v * V u * V v := by
    rw [Finset.sum_congr rfl fun u hu ↦ h2 u (Finset.mem_filter.mp hu).2, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun he ↦ lt_irrefl _ (he ▸ h), h⟩⟩
  rw [h2sum, ← add_assoc]
  congr 1
  rw [Finset.sum_mul]
  have hdisj_lt_gt : (Finset.univ.filter (· ≠ top4V) : Finset (Vertex 4)) =
      Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) top4V < Fintype.equivFin (Vertex 4) v) ∪
      Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) top4V) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hne
      exact (lt_or_gt_of_ne (fun he ↦ hne ((Fintype.equivFin (Vertex 4)).injective he))).symm
    · rintro (h | h) <;> intro he <;> subst he <;> exact lt_irrefl _ h
  have hdisj : Disjoint
      (Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) top4V < Fintype.equivFin (Vertex 4) v))
      (Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) top4V)) := by
    rw [Finset.disjoint_filter]; intro v _ h1' h2'; exact lt_asymm h1' h2'
  rw [hdisj_lt_gt, Finset.sum_union hdisj]

/-- Under constant gradient, the exact translated polynomial at `(Y(τ) + V, τ + W)` is
`Ahat(V) * W + Q(V)`. -/
theorem eval₂_translated_of_constGrad {R : Type*} [CommRing R] (f : LayerField K →+* R)
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v))
    (V : Vertex 4 → R) (W : R) :
    eval₂ (f.comp toE) (update (fun v ↦ f (upperLayerE a b c d (τE a b c d) v) + V v) top4V (f (τE a b c d) + W)) P =
      eval₂ (f.comp toE) (update V top4V 0) (Ahat_poly P) * W +
      eval₂ (f.comp toE) (update V top4V 0) (Q_poly P) := by
  classical
  have harg : update (fun v ↦ f (upperLayerE a b c d (τE a b c d) v) + V v) top4V (f (τE a b c d) + W) =
      (fun v ↦ f (upperLayerE a b c d (τE a b c d) v)) + update V top4V W := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [upperLayerE, weight_top4V]
    · simp [hv]
  rw [harg, eval₂_add_of_isQuadric (f.comp toE) hQ]
  have hP0 : eval₂ (f.comp toE) (fun v ↦ f (upperLayerE a b c d (τE a b c d) v)) P = 0 := by
    have h := (hom_eval₂ P toE f (upperLayerE a b c d (τE a b c d))).symm
    rw [eval₂_upperLayerE_P h1, map_zero] at h
    exact h
  have hG0 (v : Vertex 4) : eval₂ (f.comp toE) (fun w ↦ f (upperLayerE a b c d (τE a b c d) w)) (pderiv v P) = 0 := by
    have h := (hom_eval₂ (pderiv v P) toE f (upperLayerE a b c d (τE a b c d))).symm
    rw [eval₂_upperLayerE_pderiv_eq_zero_of_constGrad hQ h1 hg v, map_zero] at h
    exact h
  rw [hP0, zero_add]
  simp only [hG0, zero_mul, Finset.sum_const_zero, zero_add]
  rw [sum_lt_split_top4V (fun u v ↦ (f.comp toE) (quadCoeff P u v))
    (fun u v ↦ by simp [quadCoeff_symm]) V W]
  have hAhat : ∑ u ∈ Finset.univ.filter (· ≠ top4V), (f.comp toE) (quadCoeff P top4V u) * V u =
      eval₂ (f.comp toE) (update V top4V 0) (Ahat_poly P) := by
    simp only [Ahat_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, hK]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    simp only [quadCoeff_self, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr (by ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]) fun u hu ↦ ?_
    have hut : u ≠ top4V := Finset.ne_of_mem_erase hu
    simp [hut]
  have hQeq : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        (f.comp toE) (quadCoeff P u v) * V u * V v =
      eval₂ (f.comp toE) (update V top4V 0) (Q_poly P) := by
    simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    simp [hut, hvt]
  rw [hAhat, hQeq]

end ConstantGradientNormalForm

section LocalizationBridge

variable {K : Type*} [Field K]

/-- For any multiaffine `P`, `homog4 (polyFn P) X 1 = P` in `MvPolynomial (Vertex 4) K`. -/
theorem homog4_X_one_eq_self [Infinite K] {P : MvPolynomial (Vertex 4) K} (hP : IsMultiAffine P) :
    homog4 (polyFn P) (X : Vertex 4 → MvPolynomial (Vertex 4) K) 1 = P := by
  apply MvPolynomial.funext
  intro f
  rw [eval_homog4]
  simp only [eval_X, Pi.one_apply, map_one]
  exact homog4_one (multiAffine4_polyFn hP) f

/-- Over ANY commutative `K`-algebra `A`, `homog4 (polyFn P) f 1 = eval₂ (algebraMap K A) f P`
for multiaffine `P`. -/
theorem homog4_eq_eval₂ [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Vertex 4) K} (hP : IsMultiAffine P) (f : Vertex 4 → A) :
    homog4 (polyFn P) f 1 = eval₂ (algebraMap K A) f P := by
  have h := congrArg (eval₂ (algebraMap K A) f) (homog4_X_one_eq_self hP)
  rw [← h]
  simp only [homog4, eval₂_sum, eval₂_mul, eval₂_prod, eval₂_sub, eval₂_C, eval₂_X,
    eval₂_one, Pi.one_apply, MvPolynomial.algebraMap_eq]

/-- Over any commutative `K`-algebra `A`,
`homog4 (polyFn P) (update f top4V 1) 1 - homog4 (polyFn P) (update f top4V 0) 1 = eval₂ ... (pderiv top4V P)`. -/
theorem homog4_slope_eq_eval₂ [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Vertex 4) K} (hP : IsMultiAffine P) (f : Vertex 4 → A) :
    homog4 (polyFn P) (update f top4V 1) 1 - homog4 (polyFn P) (update f top4V 0) 1 =
      eval₂ (algebraMap K A) f (pderiv top4V P) := by
  rw [homog4_eq_eval₂ hP, homog4_eq_eval₂ hP]
  have hdiff : eval₂ C (update X top4V (1 : MvPolynomial (Vertex 4) K)) P -
      eval₂ C (update X top4V 0) P = pderiv top4V P := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sub, eval_eval₂]
    have hcomp (y : K) :
        eval₂ ((MvPolynomial.eval x).comp C) (fun v ↦ MvPolynomial.eval x (update X top4V (C y) v)) P =
        MvPolynomial.eval (update x top4V y) P := by
      have he1 : (MvPolynomial.eval x).comp C = RingHom.id K := by ext c; simp
      rw [he1, eval₂_id]
      refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv]
    have h1 := eval_update_of_degreeOf_le_one (hP top4V) x 1
    have hC1 : (1 : MvPolynomial (Vertex 4) K) = C 1 := (map_one C).symm
    have hC0 : (0 : MvPolynomial (Vertex 4) K) = C 0 := (map_zero C).symm
    rw [hC1, hC0, hcomp 1, hcomp 0]
    linear_combination h1
  have h := congrArg (eval₂ (algebraMap K A) f) hdiff
  rw [← h, eval₂_sub]
  congr 1
  · rw [← eval₂_assoc]
    congr 1; funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  · rw [← eval₂_assoc]
    congr 1; funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]

/-- The formal power series ring `S = (DevRing K)[[ε]]`. -/
abbrev SeriesRing (K : Type*) [Field K] := PowerSeries (DevRing K)

noncomputable instance : Algebra K (DevRing K) :=
  RingHom.toAlgebra (MvPolynomial.C.comp toE)

noncomputable instance : Algebra K (SeriesRing K) :=
  RingHom.toAlgebra (PowerSeries.C.comp (MvPolynomial.C.comp toE))

theorem algebraMap_seriesRing (c : K) :
    algebraMap K (SeriesRing K) c = PowerSeries.C (MvPolynomial.C (toE c)) := rfl

theorem eval₂_const_series (Q : MvPolynomial (Vertex 4) K) (u : Vertex 4 → LayerField K) :
    eval₂ (algebraMap K (SeriesRing K)) (fun v ↦ PowerSeries.C (MvPolynomial.C (u v))) Q =
      PowerSeries.C (MvPolynomial.C (eval₂ toE u Q)) := by
  have h1 := hom_eval₂ Q toE (MvPolynomial.C : LayerField K →+* DevRing K) u
  have h2 := hom_eval₂ Q (MvPolynomial.C.comp toE)
    (PowerSeries.C : DevRing K →+* SeriesRing K) (fun v ↦ MvPolynomial.C (u v))
  rw [← h1] at h2
  exact h2.symm

theorem constantCoeff_eval₂_series (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → SeriesRing K) :
    PowerSeries.constantCoeff (eval₂ (algebraMap K (SeriesRing K)) f Q) =
      eval₂ (MvPolynomial.C.comp toE) (fun v ↦ PowerSeries.constantCoeff (f v)) Q := by
  have h := hom_eval₂ Q (algebraMap K (SeriesRing K))
    (PowerSeries.constantCoeff : SeriesRing K →+* DevRing K) f
  have hcomp : PowerSeries.constantCoeff.comp (algebraMap K (SeriesRing K)) =
      (MvPolynomial.C : LayerField K →+* DevRing K).comp toE := by
    ext c; rfl
  rwa [hcomp] at h

theorem eval₂_const_dev (Q : MvPolynomial (Vertex 4) K) (u : Vertex 4 → LayerField K) :
    eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE)
      (fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (u v)) Q =
      (MvPolynomial.C : LayerField K →+* DevRing K) (eval₂ toE u Q) :=
  (hom_eval₂ Q toE (MvPolynomial.C : LayerField K →+* DevRing K) u).symm

/-- The formal perturbed initial data `u_M(ε) = x_{|M|} + ε e_M` in `SeriesRing K`. -/
noncomputable def initSeries (a b c d : K) (M : Cube.InitialVertex 4) : SeriesRing K :=
  PowerSeries.C (MvPolynomial.C (xE a b c d ⟨weight M.val, Nat.lt_trans M.property (by omega)⟩)) +
    PowerSeries.X * PowerSeries.C (MvPolynomial.X M)

/-- The formal lower face `j` with `0` at top. -/
noncomputable def lowerSeries (a b c d : K) (j : Fin 5) (v : Vertex 4) : SeriesRing K :=
  if h : weight (Fin.insertNth j false v : Vertex 5) < 4 then
    initSeries a b c d ⟨Fin.insertNth j false v, h⟩
  else 0

/-- Lower face slope series `A_j(ε)` and constant term `B_j(ε)`. -/
noncomputable def lowerASeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (j : Fin 5) :
    SeriesRing K :=
  eval₂ (algebraMap K (SeriesRing K)) (lowerSeries a b c d j) (pderiv top4V P)

noncomputable def lowerBSeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (j : Fin 5) :
    SeriesRing K :=
  eval₂ (algebraMap K (SeriesRing K)) (lowerSeries a b c d j) P

theorem constantCoeff_lowerSeries (a b c d : K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    PowerSeries.constantCoeff (lowerSeries a b c d j v) =
      MvPolynomial.C (lowerLayerE a b c d v) := by
  have hlt := lower4_of_ne_top j hv
  simp only [lowerSeries, hlt, dite_true, initSeries, map_add, map_mul,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, add_zero, lowerLayerE]
  congr 2; ext
  simp [weightFin5, Cube.CountingCompletion.weight_insertNth]

theorem constantCoeff_lowerASeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    PowerSeries.constantCoeff (lowerASeries P a b c d j) = MvPolynomial.C (UE a b c d) := by
  rw [lowerASeries, constantCoeff_eval₂_series]
  set gD : K →+* DevRing K := (MvPolynomial.C : LayerField K →+* DevRing K).comp toE
  have htop : eval₂ gD (fun v ↦ PowerSeries.constantCoeff (lowerSeries a b c d j v)) (pderiv top4V P) =
      eval₂ gD (fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (lowerLayerE a b c d v)) (pderiv top4V P) := by
    rw [eval₂_pderiv_of_isQuadric gD hQ, eval₂_pderiv_of_isQuadric gD hQ]
    refine congrArg (gD (linCoeff P top4V) + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [quadCoeff_self]
    · rw [constantCoeff_lowerSeries a b c d j hv]
  exact htop.trans ((eval₂_const_dev (pderiv top4V P) (lowerLayerE a b c d)).trans
    (congrArg MvPolynomial.C (eval₂_lowerLayerE_pderiv_top h1)))

theorem isUnit_lowerASeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    IsUnit (lowerASeries P a b c d j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_lowerASeries hQ h1 j]
  exact (isUnit_iff_ne_zero.mpr (UE_ne_zero a b c d)).map MvPolynomial.C

/-- The exact formal lower solve `z_j(ε) = -B_j(ε) / A_j(ε)` in `SeriesRing K`. -/
noncomputable def zSeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (j : Fin 5) :
    SeriesRing K :=
  -lowerBSeries P a b c d j * Ring.inverse (lowerASeries P a b c d j)

theorem lowerASeries_mul_zSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    lowerASeries P a b c d j * zSeries P a b c d j = -lowerBSeries P a b c d j := by
  rw [zSeries, mul_comm (-lowerBSeries P a b c d j), ← mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_lowerASeries hQ h1 j), one_mul]

/-- The exact lower face filled with `zSeries` satisfies `P = 0`. -/
theorem eval₂_lowerFace_zSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    eval₂ (algebraMap K (SeriesRing K))
      (update (lowerSeries a b c d j) top4V (zSeries P a b c d j)) P = 0 := by
  have hupd : eval₂ (algebraMap K (SeriesRing K))
      (update (lowerSeries a b c d j) top4V (zSeries P a b c d j)) P =
      lowerBSeries P a b c d j + lowerASeries P a b c d j * zSeries P a b c d j := by
    have hm := eval₂_add_of_isQuadric (algebraMap K (SeriesRing K)) hQ
      (lowerSeries a b c d j) (update (0 : Vertex 4 → SeriesRing K) top4V (zSeries P a b c d j))
    have harg : lowerSeries a b c d j + update (0 : Vertex 4 → SeriesRing K) top4V (zSeries P a b c d j) =
        update (lowerSeries a b c d j) top4V (zSeries P a b c d j) := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lowerSeries, weight_insertNth_false_top]
      · simp [hv]
    rw [harg] at hm
    rw [hm]
    have hs1 : ∑ v : Vertex 4,
        eval₂ (algebraMap K (SeriesRing K)) (lowerSeries a b c d j) (pderiv v P) *
          update (0 : Vertex 4 → SeriesRing K) top4V (zSeries P a b c d j) v =
        lowerASeries P a b c d j * zSeries P a b c d j := by
      rw [Finset.sum_eq_single top4V]
      · simp [lowerASeries]
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ top4V) h
    have hs2 : ∑ u : Vertex 4,
        ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          algebraMap K (SeriesRing K) (quadCoeff P u v) *
            update (0 : Vertex 4 → SeriesRing K) top4V (zSeries P a b c d j) u *
            update (0 : Vertex 4 → SeriesRing K) top4V (zSeries P a b c d j) v = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v hv
      have huv : u ≠ v := fun h ↦ by subst h; simp at hv
      by_cases hu : u = top4V
      · subst hu; simp [Ne.symm huv]
      · simp [hu]
    rw [hs1, hs2, add_zero, lowerBSeries]
  rw [hupd, lowerASeries_mul_zSeries hQ h1 j, add_neg_cancel]

theorem constantCoeff_zSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    PowerSeries.constantCoeff (zSeries P a b c d j) = MvPolynomial.C (xE a b c d 4) := by
  have h0 := congrArg PowerSeries.constantCoeff (eval₂_lowerFace_zSeries hQ h1 j)
  rw [map_zero, constantCoeff_eval₂_series] at h0
  have harg : (fun v ↦ PowerSeries.constantCoeff (update (lowerSeries a b c d j) top4V (zSeries P a b c d j) v)) =
      (fun v ↦ MvPolynomial.C (lowerLayerE a b c d v)) +
        update (0 : Vertex 4 → DevRing K) top4V
          (PowerSeries.constantCoeff (zSeries P a b c d j) - MvPolynomial.C (xE a b c d 4)) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [lowerLayerE]
    · simp [hv, constantCoeff_lowerSeries a b c d j hv]
  rw [harg, eval₂_add_of_isQuadric _ hQ] at h0
  have hP0 : eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE)
      (fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (lowerLayerE a b c d v)) P = 0 := by
    rw [eval₂_const_dev, eval₂_lowerLayerE_P h1, map_zero]
  have hs1 : ∑ v : Vertex 4,
      eval₂ (MvPolynomial.C.comp toE) (fun w ↦ MvPolynomial.C (lowerLayerE a b c d w)) (pderiv v P) *
        update (0 : Vertex 4 → DevRing K) top4V
          (PowerSeries.constantCoeff (zSeries P a b c d j) - MvPolynomial.C (xE a b c d 4)) v =
      MvPolynomial.C (UE a b c d) *
        (PowerSeries.constantCoeff (zSeries P a b c d j) - MvPolynomial.C (xE a b c d 4)) := by
    rw [Finset.sum_eq_single top4V]
    · rw [update_self, eval₂_const_dev, eval₂_lowerLayerE_pderiv_top h1]
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ top4V) h
  have hs2 : ∑ u : Vertex 4,
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        (MvPolynomial.C.comp toE) (quadCoeff P u v) *
          update (0 : Vertex 4 → DevRing K) top4V
            (PowerSeries.constantCoeff (zSeries P a b c d j) - MvPolynomial.C (xE a b c d 4)) u *
          update (0 : Vertex 4 → DevRing K) top4V
            (PowerSeries.constantCoeff (zSeries P a b c d j) - MvPolynomial.C (xE a b c d 4)) v = 0 := by
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v hv
    have huv : u ≠ v := fun h ↦ by subst h; simp at hv
    by_cases hu : u = top4V
    · subst hu; simp [Ne.symm huv]
    · simp [hu]
  rw [hP0, hs1, hs2, zero_add, add_zero] at h0
  have hU : MvPolynomial.C (UE a b c d) ≠ (0 : DevRing K) := fun hc ↦
    UE_ne_zero a b c d (MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using hc))
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hU)

theorem coeff_one_zSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (j : Fin 5) :
    PowerSeries.coeff 1 (zSeries P a b c d j) = ZForm (gE P a b c d) j := by
  set f : Vertex 4 → SeriesRing K := update (lowerSeries a b c d j) top4V (zSeries P a b c d j)
  set y : Vertex 4 → SeriesRing K := fun v ↦ PowerSeries.C (MvPolynomial.C (lowerLayerE a b c d v))
  set V : Vertex 4 → SeriesRing K := fun v ↦ f v - y v
  have hf_eq : f = y + V := by funext v; simp [V]
  have h0 := eval₂_lowerFace_zSeries hQ h1 j
  change eval₂ (algebraMap K (SeriesRing K)) f P = 0 at h0
  rw [hf_eq, eval₂_add_of_isQuadric _ hQ] at h0
  have hP0 : eval₂ (algebraMap K (SeriesRing K)) y P = 0 := by
    rw [eval₂_const_series, eval₂_lowerLayerE_P h1, map_zero, map_zero]
  have hV0 (v : Vertex 4) : PowerSeries.constantCoeff (V v) = 0 := by
    simp only [V, f, y, map_sub, PowerSeries.constantCoeff_C]
    by_cases hv : v = top4V
    · subst hv; simp [constantCoeff_zSeries hQ h1 j, lowerLayerE]
    · simp [hv, constantCoeff_lowerSeries a b c d j hv]
  have hV1_ne {v : Vertex 4} (hv : v ≠ top4V) :
      PowerSeries.coeff 1 (V v) = MvPolynomial.X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ := by
    have hlt := lower4_of_ne_top j hv
    simp [V, f, y, hv, lowerSeries, hlt, initSeries]
  have hV1_top : PowerSeries.coeff 1 (V top4V) = PowerSeries.coeff 1 (zSeries P a b c d j) := by
    simp [V, f, y]
  have hc1 := congrArg (PowerSeries.coeff 1) h0
  rw [hP0, zero_add, map_add, map_zero] at hc1
  have hquad0 : PowerSeries.coeff 1 (∑ u : Vertex 4,
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        algebraMap K (SeriesRing K) (quadCoeff P u v) * V u * V v) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero; intro u _
    rw [map_sum]
    apply Finset.sum_eq_zero; intro v _
    rw [mul_assoc, algebraMap_seriesRing, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hprod : ∑ p ∈ Finset.antidiagonal 1,
        PowerSeries.coeff p.1 (V u) * PowerSeries.coeff p.2 (V v) = 0 := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hV0 u, hV0 v]
    rw [hprod, mul_zero]
  rw [hquad0, add_zero, map_sum] at hc1
  have hterm (v : Vertex 4) :
      PowerSeries.coeff 1 (eval₂ (algebraMap K (SeriesRing K)) y (pderiv v P) * V v) =
      MvPolynomial.C (eval₂ toE (lowerLayerE a b c d) (pderiv v P)) * PowerSeries.coeff 1 (V v) := by
    rw [eval₂_const_series, PowerSeries.coeff_C_mul]
  simp_rw [hterm] at hc1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), eval₂_lowerLayerE_pderiv_top h1, hV1_top] at hc1
  have hrest : ∑ v ∈ Finset.univ.erase top4V,
      MvPolynomial.C (eval₂ toE (lowerLayerE a b c d) (pderiv v P)) * PowerSeries.coeff 1 (V v) =
      -MvPolynomial.C (UE a b c d) * ZForm (gE P a b c d) j := by
    rw [ZForm, show -(MvPolynomial.C (UE a b c d) : DevRing K) * -(∑ v : {v : Vertex 4 // v ≠ top4V},
        C (gE P a b c d v.val) * X ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩) =
        MvPolynomial.C (UE a b c d) * ∑ v : {v : Vertex 4 // v ≠ top4V},
        C (gE P a b c d v.val) * X ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ by ring,
      Finset.mul_sum]
    refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun v hv ↦ ?_)
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    rw [hV1_ne hvt, ← mul_assoc, ← map_mul, gE, mul_div_cancel₀ _ (UE_ne_zero a b c d)]
  rw [hrest] at hc1
  have hU : MvPolynomial.C (UE a b c d) ≠ (0 : DevRing K) := fun h ↦
    UE_ne_zero a b c d (MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using h))
  have hfac : MvPolynomial.C (UE a b c d) * (PowerSeries.coeff 1 (zSeries P a b c d j) - ZForm (gE P a b c d) j) = 0 := by
    linear_combination hc1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hU)

/-- Upper face `i` input vector in `SeriesRing K` (with `0` at `top4V`). -/
noncomputable def upperSeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5)
    (v : Vertex 4) : SeriesRing K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
    initSeries a b c d ⟨Fin.insertNth i true v, h⟩
  else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
    zSeries P a b c d (missCoord (Fin.insertNth i true v))
  else 0

/-- Exact upper face slope series `A_i(ε)` and constant term `B_i(ε)`. -/
noncomputable def upperASeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) :
    SeriesRing K :=
  eval₂ (algebraMap K (SeriesRing K)) (upperSeries P a b c d i) (pderiv top4V P)

noncomputable def upperBSeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) :
    SeriesRing K :=
  eval₂ (algebraMap K (SeriesRing K)) (upperSeries P a b c d i) P

/-- Shifted upper constant `C_i(ε) = B_i(ε) + τ A_i(ε)`. -/
noncomputable def upperCSeries (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) :
    SeriesRing K :=
  upperBSeries P a b c d i + PowerSeries.C (MvPolynomial.C (τE a b c d)) * upperASeries P a b c d i

/-- **The lower-slope localization bridge**: from original `Consistent5 (polyFn P)`, the exact
upper series satisfy `B_i * A_j = B_j * A_i` and `C_i * A_j = C_j * A_i` in `SeriesRing K`. -/
theorem upperSeries_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (i j : Fin 5) :
    upperBSeries P a b c d i * upperASeries P a b c d j =
      upperBSeries P a b c d j * upperASeries P a b c d i := by
  have hcross := crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hQ.1) hc i j
  set φ : MvPolynomial (Cube.InitialVertex 4) K →+* SeriesRing K :=
    eval₂Hom (algebraMap K (SeriesRing K)) (initSeries a b c d)
  have hφ_homog (n dd : Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K) :
      φ (homog4 (polyFn P) n dd) = homog4 (polyFn P) (fun v ↦ φ (n v)) (fun v ↦ φ (dd v)) := by
    simp only [homog4, map_sum, map_mul, map_prod, map_sub, MvPolynomial.algebraMap_eq,
      φ, eval₂Hom_C]
  have hφ_lowerB (m : Fin 5) : φ (lowerB4 (polyFn P) m) = lowerBSeries P a b c d m := by
    rw [lowerB4, hφ_homog]
    have h1' : (fun v ↦ φ ((1 : Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K) v)) = 1 := by
      funext v; simp
    have hvec : (fun v ↦ φ (lowerVec4 0 m v)) = lowerSeries a b c d m := by
      funext v; simp only [lowerVec4, lowerSeries]
      split_ifs <;> simp [φ]
    rw [h1', hvec, homog4_eq_eval₂ hQ.1, lowerBSeries]
  have hφ_lowerA (m : Fin 5) : φ (lowerA4 (polyFn P) m) = lowerASeries P a b c d m := by
    rw [lowerA4, map_sub, hφ_homog, hφ_lowerB]
    have h1' : (fun v ↦ φ ((1 : Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K) v)) = 1 := by
      funext v; simp
    have hvec1 : (fun v ↦ φ (lowerVec4 1 m v)) = update (lowerSeries a b c d m) top4V 1 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lowerVec4, weight_insertNth_false_top]
      · simp [lowerVec4, lowerSeries, lower4_of_ne_top m hv, hv, φ]
    have hvec0 : update (lowerSeries a b c d m) top4V 0 = lowerSeries a b c d m := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lowerSeries, weight_insertNth_false_top]
      · simp [hv]
    rw [h1', hvec1, lowerBSeries, ← homog4_eq_eval₂ hQ.1]
    have hsl := homog4_slope_eq_eval₂ hQ.1 (lowerSeries a b c d m)
    rwa [hvec0] at hsl
  set scale : Fin 5 → SeriesRing K := fun k ↦ ∏ v : Vertex 4, φ (upperD4 (polyFn P) 1 k v)
  have hscale_unit (k : Fin 5) : IsUnit (scale k) := by
    change IsUnit (∏ v : Vertex 4, φ (upperD4 (polyFn P) 1 k v))
    rw [IsUnit.prod_iff]
    intro v _
    unfold upperD4
    split_ifs
    · simp [isUnit_one]
    · rw [hφ_lowerA]; exact isUnit_lowerASeries hQ h1 _
    · simp [isUnit_one]
  have hupper_scaled (k : Fin 5) (t : SeriesRing K) (v : Vertex 4) :
      (if v = top4V then t else φ (upperN4 (polyFn P) 0 k v)) =
        φ (upperD4 (polyFn P) 1 k v) * update (upperSeries P a b c d k) top4V t v := by
    by_cases hv : v = top4V
    · subst hv
      have h5 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [upperD4, h5.1, h5.2]
    · simp only [hv, ite_false, update_of_ne hv, upperN4, upperD4, upperSeries]
      rcases AffineSource.upper_weight k ⟨v, hv⟩ with hw | hw
      · dsimp only at hw; simp [hw, φ]
      · dsimp only at hw
        have hnotlt : ¬ Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
          rw [hw]; decide
        rw [dite_eq_right hnotlt, ite_eq_left hw, ite_eq_right hnotlt, ite_eq_left hw, dite_eq_right hnotlt, ite_eq_left hw,
          map_neg, hφ_lowerB, hφ_lowerA]
        exact (lowerASeries_mul_zSeries hQ h1 _).symm
  have hφ_upperB (k : Fin 5) : φ (upperB4 (polyFn P) k) = scale k * upperBSeries P a b c d k := by
    rw [upperB4, hφ_homog]
    have hfun : (fun v ↦ φ (upperN4 (polyFn P) 0 k v)) =
        fun v ↦ φ (upperD4 (polyFn P) 1 k v) * upperSeries P a b c d k v := by
      funext v
      have h := hupper_scaled k 0 v
      by_cases hv : v = top4V
      · subst hv
        have h5 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 ∧
            weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by
          rw [insertNth_true_top4, weight_top5]; omega
        simp [upperN4, upperSeries, h5.1, h5.2]
      · simpa [hv] using h
    have hmul := homog4_mul (polyFn P) (fun v ↦ φ (upperD4 (polyFn P) 1 k v))
      (upperSeries P a b c d k) 1
    simp only [Pi.one_apply, mul_one] at hmul
    rw [hfun, hmul, homog4_eq_eval₂ hQ.1, upperBSeries]
  have hφ_upperA (k : Fin 5) : φ (upperA4 (polyFn P) k) = scale k * upperASeries P a b c d k := by
    rw [upperA4, hφ_homog]
    have hN : (fun v ↦ φ (upperN4 (polyFn P) 1 k v)) =
        update (fun v ↦ φ (upperN4 (polyFn P) 0 k v)) top4V 1 := by
      funext v; by_cases hv : v = top4V
      · subst hv
        have h5 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 ∧
            weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by
          rw [insertNth_true_top4, weight_top5]; omega
        simp [upperN4, h5.1, h5.2]
      · simp only [update_of_ne hv, upperN4]
        rcases AffineSource.upper_weight k ⟨v, hv⟩ with hw | hw <;> (dsimp only at hw; simp [hw])
    have hD : (fun v ↦ φ (upperD4 (polyFn P) 0 k v)) =
        update (fun v ↦ φ (upperD4 (polyFn P) 1 k v)) top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv
        have h5 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 ∧
            weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by
          rw [insertNth_true_top4, weight_top5]; omega
        simp [upperD4, h5.1, h5.2]
      · simp only [update_of_ne hv, upperD4]
        rcases AffineSource.upper_weight k ⟨v, hv⟩ with hw | hw <;> (dsimp only at hw; simp [hw])
    rw [hN, hD, homog4_update_top, one_mul, zero_sub]
    have h1_fun : update (fun v ↦ φ (upperN4 (polyFn P) 0 k v)) top4V 1 =
        fun v ↦ φ (upperD4 (polyFn P) 1 k v) * update (upperSeries P a b c d k) top4V 1 v := by
      funext v; have h := hupper_scaled k 1 v
      by_cases hv : v = top4V <;> simpa [hv] using h
    have h0_fun : update (fun v ↦ φ (upperN4 (polyFn P) 0 k v)) top4V 0 =
        fun v ↦ φ (upperD4 (polyFn P) 1 k v) * update (upperSeries P a b c d k) top4V 0 v := by
      funext v; have h := hupper_scaled k 0 v
      by_cases hv : v = top4V
      · simp [hv]
      · simpa [hv] using h
    have hD1 : update (fun v ↦ φ (upperD4 (polyFn P) 1 k v)) top4V 1 =
        fun v ↦ φ (upperD4 (polyFn P) 1 k v) := by
      funext v; by_cases hv : v = top4V
      · subst hv
        have h5 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 ∧
            weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by
          rw [insertNth_true_top4, weight_top5]; omega
        simp [upperD4, h5.1, h5.2]
      · simp [hv]
    rw [hD1, h1_fun, h0_fun]
    have hm1 := homog4_mul (polyFn P) (fun v ↦ φ (upperD4 (polyFn P) 1 k v))
      (update (upperSeries P a b c d k) top4V 1) 1
    have hm0 := homog4_mul (polyFn P) (fun v ↦ φ (upperD4 (polyFn P) 1 k v))
      (update (upperSeries P a b c d k) top4V 0) 1
    simp only [Pi.one_apply, mul_one] at hm1 hm0
    rw [hm1, hm0]
    have hsl := homog4_slope_eq_eval₂ hQ.1 (upperSeries P a b c d k)
    change scale k * homog4 (polyFn P) (update (upperSeries P a b c d k) top4V 1) 1 +
        -1 * (scale k * homog4 (polyFn P) (update (upperSeries P a b c d k) top4V 0) 1) =
        scale k * upperASeries P a b c d k
    rw [upperASeries, ← hsl]; ring
  have h0 := congrArg φ hcross
  rw [crossPoly4, map_sub, map_mul, map_mul, map_zero,
    hφ_upperB i, hφ_upperA j, hφ_upperB j, hφ_upperA i] at h0
  have hfac : (scale i * scale j) *
      (upperBSeries P a b c d i * upperASeries P a b c d j -
       upperBSeries P a b c d j * upperASeries P a b c d i) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp (((hscale_unit i).mul (hscale_unit j)).mul_right_eq_zero.mp hfac)

theorem upperCSeries_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (i j : Fin 5) :
    upperCSeries P a b c d i * upperASeries P a b c d j =
      upperCSeries P a b c d j * upperASeries P a b c d i := by
  have h := upperSeries_cross_eq hQ hc h1 i j
  simp only [upperCSeries]
  linear_combination h

/-- Constant and linear coefficients of `upperSeries P a b c d i v` for `v ≠ top4V`. -/
theorem constantCoeff_upperSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    PowerSeries.constantCoeff (upperSeries P a b c d i v) =
      MvPolynomial.C (upperLayerE a b c d 0 v) := by
  simp only [upperSeries]
  rcases AffineSource.upper_weight i ⟨v, hv⟩ with hw | hw
  · dsimp only at hw
    simp only [hw, dite_true, initSeries, map_add, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_mul, add_zero, upperLayerE]
    have hvlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp only [hvlt, dite_true]
    congr 2; ext
    have hwi : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
      have := Cube.CountingCompletion.weight_insertNth i true v
      simp at this; omega
    exact hwi
  · dsimp only at hw
    have hnotlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [hw]; decide
    rw [dite_eq_right hnotlt, ite_eq_left hw, constantCoeff_zSeries hQ h1]
    have hv3 : weight v = 3 := (weight_insertNth_true_eq4_iff i v).mp hw
    simp [upperLayerE, hv3]

theorem coeff_one_upperSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    PowerSeries.coeff 1 (upperSeries P a b c d i v) = UForm (gE P a b c d) i v := by
  simp only [upperSeries, UForm]
  rcases AffineSource.upper_weight i ⟨v, hv⟩ with hw | hw
  · dsimp only at hw; simp [hw, initSeries]
  · dsimp only at hw
    have hnotlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [hw]; decide
    rw [dite_eq_right hnotlt, ite_eq_left hw, dite_eq_right hnotlt, ite_eq_right hv, coeff_one_zSeries hQ h1]

theorem constantCoeff_upperASeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) :
    PowerSeries.constantCoeff (upperASeries P a b c d i) = 0 := by
  rw [upperASeries, constantCoeff_eval₂_series]
  set gD : K →+* DevRing K := (MvPolynomial.C : LayerField K →+* DevRing K).comp toE
  have heq : eval₂ gD (fun v ↦ PowerSeries.constantCoeff (upperSeries P a b c d i v)) (pderiv top4V P) =
      eval₂ gD (fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (upperLayerE a b c d 0 v)) (pderiv top4V P) := by
    rw [eval₂_pderiv_of_isQuadric gD hQ, eval₂_pderiv_of_isQuadric gD hQ]
    refine congrArg (gD (linCoeff P top4V) + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [quadCoeff_self]
    · rw [constantCoeff_upperSeries hQ h1 i hv]
  exact heq.trans ((eval₂_const_dev (pderiv top4V P) (upperLayerE a b c d 0)).trans
    (by rw [eval₂_upperLayerE_pderiv_top h1, map_zero]))

theorem constantCoeff_upperBSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) :
    PowerSeries.constantCoeff (upperBSeries P a b c d i) = 0 := by
  rw [upperBSeries, constantCoeff_eval₂_series]
  have harg : (fun v ↦ PowerSeries.constantCoeff (upperSeries P a b c d i v)) =
      fun v ↦ MvPolynomial.C (upperLayerE a b c d 0 v) := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have h5 : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [upperSeries, h5.1, h5.2, upperLayerE, weight_top4V]
    · exact constantCoeff_upperSeries hQ h1 i hv
  rw [harg, eval₂_const_dev, eval₂_upperLayerE_P h1, map_zero]

theorem coeff_one_upperASeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) :
    PowerSeries.coeff 1 (upperASeries P a b c d i) = LOneStep P a b c d i := by
  rw [upperASeries, eval₂_pderiv_of_isQuadric _ hQ]
  simp only [algebraMap_seriesRing, map_add, map_sum, PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul, one_ne_zero, ite_false, zero_add]
  rw [LOneStep, LForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
  simp only [quadCoeff_self, map_zero, zero_mul, zero_add]
  refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun v hv ↦ ?_)
  rw [coeff_one_upperSeries hQ h1 i (Finset.ne_of_mem_erase hv), hK]

theorem coeff_one_upperBSeries {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (i : Fin 5) :
    PowerSeries.coeff 1 (upperBSeries P a b c d i) = MOneStep P a b c d i := by
  set y : Vertex 4 → SeriesRing K := fun v ↦ PowerSeries.C (MvPolynomial.C (upperLayerE a b c d 0 v))
  set V : Vertex 4 → SeriesRing K := fun v ↦ upperSeries P a b c d i v - y v
  have hf : upperSeries P a b c d i = y + V := by funext v; simp [V]
  rw [upperBSeries, hf, eval₂_add_of_isQuadric _ hQ]
  have hP0 : eval₂ (algebraMap K (SeriesRing K)) y P = 0 := by
    rw [eval₂_const_series, eval₂_upperLayerE_P h1, map_zero, map_zero]
  have hV0 (v : Vertex 4) : PowerSeries.constantCoeff (V v) = 0 := by
    simp only [V, y, map_sub, PowerSeries.constantCoeff_C]
    by_cases hv : v = top4V
    · subst hv
      have h5 : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [upperSeries, h5.1, h5.2, upperLayerE, weight_top4V]
    · simp [constantCoeff_upperSeries hQ h1 i hv]
  rw [hP0, zero_add, map_add]
  have hquad0 : PowerSeries.coeff 1 (∑ u : Vertex 4,
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        algebraMap K (SeriesRing K) (quadCoeff P u v) * V u * V v) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero; intro u _
    rw [map_sum]
    apply Finset.sum_eq_zero; intro v _
    rw [mul_assoc, algebraMap_seriesRing, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hprod : ∑ p ∈ Finset.antidiagonal 1,
        PowerSeries.coeff p.1 (V u) * PowerSeries.coeff p.2 (V v) = 0 := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hV0 u, hV0 v]
    rw [hprod, mul_zero]
  rw [hquad0, add_zero, map_sum, MOneStep, LForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
  have htop0 : PowerSeries.coeff 1 (eval₂ (algebraMap K (SeriesRing K)) y (pderiv top4V P) * V top4V) = 0 := by
    have h5 : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
        weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
      rw [insertNth_true_top4, weight_top5]; omega
    have hVt : V top4V = 0 := by
      simp [V, y, upperSeries, h5.1, h5.2, upperLayerE, weight_top4V]
    simp [hVt]
  rw [htop0, zero_add]
  refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun v hv ↦ ?_)
  have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
  rw [eval₂_const_series, PowerSeries.coeff_C_mul]
  congr 1
  simp [V, y, coeff_one_upperSeries hQ h1 i hvt]

/-- **Order-2 first-pencil cross identity**: `L_i * M_j = L_j * M_i` for all `i, j : Fin 5`. -/
theorem first_pencil_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (i j : Fin 5) :
    LOneStep P a b c d i * MOneStep P a b c d j =
      LOneStep P a b c d j * MOneStep P a b c d i := by
  have h := congrArg (PowerSeries.coeff 2) (upperSeries_cross_eq hQ hc h1 i j)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_upperASeries hQ h1, constantCoeff_upperBSeries hQ h1,
    coeff_one_upperASeries hQ h1, coeff_one_upperBSeries hQ h1,
    zero_mul, mul_zero, add_zero, zero_add] at h
  linear_combination -h

/-- Evaluation of `Q_poly P` at the first upper input map `UForm g i`. -/
noncomputable def QOneStep (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) : DevRing K :=
  eval₂ (MvPolynomial.C.comp toE) (UForm (gE P a b c d) i) (Q_poly P)

/-- Under constant gradient `g_v ∈ K`, `upperCSeries` starts at order 2 with leading term `QOneStep`. -/
theorem upperCSeries_low_coeffs {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v)) (i : Fin 5) :
    PowerSeries.constantCoeff (upperCSeries P a b c d i) = 0 ∧
    PowerSeries.coeff 1 (upperCSeries P a b c d i) = 0 ∧
    PowerSeries.coeff 2 (upperCSeries P a b c d i) = QOneStep P a b c d i := by
  have hCeq : upperCSeries P a b c d i =
      eval₂ (algebraMap K (SeriesRing K))
        (update (upperSeries P a b c d i) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d)))) P := by
    have hm := eval₂_add_of_isQuadric (algebraMap K (SeriesRing K)) hQ
      (upperSeries P a b c d i)
      (update (0 : Vertex 4 → SeriesRing K) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))))
    have harg : upperSeries P a b c d i +
        update (0 : Vertex 4 → SeriesRing K) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) =
        update (upperSeries P a b c d i) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) := by
      funext v; by_cases hv : v = top4V
      · subst hv
        have h5 : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
            weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
          rw [insertNth_true_top4, weight_top5]; omega
        simp [upperSeries, h5.1, h5.2]
      · simp [hv]
    rw [harg] at hm; rw [hm]
    have hs1 : ∑ v : Vertex 4,
        eval₂ (algebraMap K (SeriesRing K)) (upperSeries P a b c d i) (pderiv v P) *
          update (0 : Vertex 4 → SeriesRing K) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) v =
        upperASeries P a b c d i * PowerSeries.C (MvPolynomial.C (τE a b c d)) := by
      rw [Finset.sum_eq_single top4V]
      · simp [upperASeries]
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ top4V) h
    have hs2 : ∑ u : Vertex 4,
        ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          algebraMap K (SeriesRing K) (quadCoeff P u v) *
            update (0 : Vertex 4 → SeriesRing K) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) u *
            update (0 : Vertex 4 → SeriesRing K) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) v = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v hv
      have huv : u ≠ v := fun h ↦ by subst h; simp at hv
      by_cases hu : u = top4V
      · subst hu; simp [Ne.symm huv]
      · simp [hu]
    rw [hs1, hs2, add_zero, upperCSeries, upperBSeries, mul_comm]
  set fE : LayerField K →+* SeriesRing K := PowerSeries.C.comp MvPolynomial.C
  set V : Vertex 4 → SeriesRing K := fun v ↦
    upperSeries P a b c d i v - fE (upperLayerE a b c d (τE a b c d) v)
  have htr := eval₂_translated_of_constGrad fE hQ h1 hg V 0
  have harg' : update (fun v ↦ fE (upperLayerE a b c d (τE a b c d) v) + V v) top4V (fE (τE a b c d) + 0) =
      update (upperSeries P a b c d i) top4V (PowerSeries.C (MvPolynomial.C (τE a b c d))) := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [fE]
    · simp [hv, V]
  rw [harg', mul_zero, zero_add] at htr
  have hCeq' : upperCSeries P a b c d i = eval₂ (fE.comp toE) (update V top4V 0) (Q_poly P) := by
    rw [hCeq]
    exact htr
  rw [hCeq']
  have hV0 (v : Vertex 4) (hv : v ≠ top4V) : PowerSeries.constantCoeff (V v) = 0 := by
    simp only [V, fE, map_sub, RingHom.comp_apply, PowerSeries.constantCoeff_C,
      constantCoeff_upperSeries hQ h1 i hv]
    have hvlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp [upperLayerE, hvlt]
  have hV1 (v : Vertex 4) (hv : v ≠ top4V) : PowerSeries.coeff 1 (V v) = UForm (gE P a b c d) i v := by
    simp only [V, fE, map_sub, RingHom.comp_apply, PowerSeries.coeff_C, one_ne_zero,
      ite_false, sub_zero, coeff_one_upperSeries hQ h1 i hv]
  simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, fE]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sum]; apply Finset.sum_eq_zero; intro u hu
    rw [map_sum]; apply Finset.sum_eq_zero; intro v hv
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    simp [hut, hV0 u hut]
  · rw [map_sum]; apply Finset.sum_eq_zero; intro u hu
    rw [map_sum]; apply Finset.sum_eq_zero; intro v hv
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    rw [update_of_ne hut, update_of_ne hvt, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hV0 u hut, hV0 v hvt]
  · rw [QOneStep, Q_poly, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    rw [update_of_ne hut, update_of_ne hvt, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_zero_eq_constantCoeff, hV0 u hut, hV0 v hvt,
      hV1 u hut, hV1 v hvt, zero_mul, mul_zero, zero_add, add_zero,
      eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, mul_assoc]

/-- **Order-3 second-order cross identity**: under constant gradient, `L_i * Q(U_j) = L_j * Q(U_i)`. -/
theorem second_order_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v)) (i j : Fin 5) :
    LOneStep P a b c d i * QOneStep P a b c d j =
      LOneStep P a b c d j * QOneStep P a b c d i := by
  have h := congrArg (PowerSeries.coeff 3) (upperCSeries_cross_eq hQ hc h1 i j)
  obtain ⟨hc0i, hc1i, hc2i⟩ := upperCSeries_low_coeffs hQ h1 hg i
  obtain ⟨hc0j, hc1j, hc2j⟩ := upperCSeries_low_coeffs hQ h1 hg j
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_upperASeries hQ h1,
    coeff_one_upperASeries hQ h1, hc0i, hc1i, hc2i, hc0j, hc1j, hc2j,
    zero_mul, mul_zero, add_zero, zero_add] at h
  linear_combination -h

/-- **Order-4 zero-pivot cross identity**: when `g` is constant AND every `L_i = 0`,
`coeff 2 (upperASeries i) * Q_j = coeff 2 (upperASeries j) * Q_i`. -/
theorem zero_pivot_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hL0 : ∀ k, LOneStep P a b c d k = 0) (i j : Fin 5) :
    PowerSeries.coeff 2 (upperASeries P a b c d i) * QOneStep P a b c d j =
      PowerSeries.coeff 2 (upperASeries P a b c d j) * QOneStep P a b c d i := by
  have h := congrArg (PowerSeries.coeff 4) (upperCSeries_cross_eq hQ hc h1 i j)
  obtain ⟨hc0i, hc1i, hc2i⟩ := upperCSeries_low_coeffs hQ h1 hg i
  obtain ⟨hc0j, hc1j, hc2j⟩ := upperCSeries_low_coeffs hQ h1 hg j
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_upperASeries hQ h1,
    coeff_one_upperASeries hQ h1, hL0, hc0i, hc1i, hc2i, hc0j, hc1j, hc2j,
    zero_mul, mul_zero, add_zero, zero_add] at h
  linear_combination -h

end LocalizationBridge

end IntegrableSystems.BHCC.Quadric.OneStep
