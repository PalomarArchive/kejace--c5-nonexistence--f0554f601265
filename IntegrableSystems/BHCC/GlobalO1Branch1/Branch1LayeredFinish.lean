module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1LayeredDerivatives

import Mathlib.Tactic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Global coordinates for the normalized adjacent pair equation

The variables are indexed by vertices of the four-cube. Each adjacent
equation is transported along the equivalence that inserts its omitted bit.

This module proves global layered differentiation, the elementary cubic
scalar constraints, and vanishing of all lower layered quartic derivatives
under the cubic-span hypothesis. The cubic residual elimination (Steps A–C)
and the transfer from the global pair equation to the middle replacement
tensors are not yet supplied. Thus the final cubic classification and
all-degree zero-kernel theorem are not exported here.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

open Finset MvPolynomial

variable {K : Type*} [Field K]

/-- The sixteen vertices of a normalized face. -/
abbrev CubeVertex := Finset (Fin 4)

/-- Insert the omitted bit to recover a vertex of the full face. -/
def cubeVertex (k : Fin 4) (p : Bool × SliceVertex) : CubeVertex :=
  if p.1 then insert k (sliceVertex k p.2) else sliceVertex k p.2

theorem cubeVertex_bijective (k : Fin 4) : Function.Bijective (cubeVertex k) := by
  fin_cases k <;> decide

/-- Global transport between slice coordinates and four-cube coordinates. -/
noncomputable def cubeVertexEquiv (k : Fin 4) : (Bool × SliceVertex) ≃ CubeVertex :=
  Equiv.ofBijective (cubeVertex k) (cubeVertex_bijective k)

@[simp] theorem cubeVertexEquiv_apply (k : Fin 4) (p : Bool × SliceVertex) :
    cubeVertexEquiv k p = cubeVertex k p := rfl

/-- A full-face vector assembled from its two slices. -/
noncomputable def cubeConcatenate (k : Fin 4) (A B : Slice K) : CubeVertex → K :=
  fun v ↦ concatenate A B ((cubeVertexEquiv k).symm v)

omit [Field K] in
@[simp] theorem cubeConcatenate_vertex (k : Fin 4) (A B : Slice K)
    (p : Bool × SliceVertex) :
    cubeConcatenate k A B (cubeVertex k p) = concatenate A B p := by
  change concatenate A B ((cubeVertexEquiv k).symm (cubeVertexEquiv k p)) = _
  exact congrArg (concatenate A B) ((cubeVertexEquiv k).symm_apply_apply p)

/-- Transport a polynomial into the slice coordinates for direction `k`. -/
noncomputable def slicePolynomial (k : Fin 4) (F : MvPolynomial CubeVertex K) :
    MvPolynomial (Bool × SliceVertex) K :=
  rename (cubeVertexEquiv k).symm F

theorem eval_slicePolynomial (k : Fin 4) (F : MvPolynomial CubeVertex K)
    (A B : Slice K) :
    eval (concatenate A B) (slicePolynomial k F) = eval (cubeConcatenate k A B) F := by
  change eval (concatenate A B) (rename (cubeVertexEquiv k).symm F) = _
  rw [eval_rename]
  rfl

/-- The fixed-point definition of a homogeneous squarefree form on any finite
variable set. For `V = Middle` it is exactly `HomogeneousSquarefree`. -/
def HomogeneousSquarefreeOn {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (F : MvPolynomial V K) : Prop :=
  F = ∑ S ∈ (Finset.univ : Finset V).powersetCard d,
    monomial (squarefreeExponent S) (F.coeff (squarefreeExponent S))

theorem homogeneousSquarefreeOn_middle (d : ℕ) (F : MvPolynomial Middle K) :
    HomogeneousSquarefreeOn d F ↔ HomogeneousSquarefree d F := Iff.rfl

/-- The global normalized linear pair kernel. The scalar in each slice equation
is the degree-dependent factor from equation (2). -/
structure NormalizedPairKernel (r : Fin 4 → K) (d : ℕ)
    (F G : MvPolynomial CubeVertex K) : Prop where
  lower : HomogeneousSquarefreeOn d F
  upper : HomogeneousSquarefreeOn d G
  equation : ∀ k : Fin 4, NormalizedPairEquation r k (r k ^ (d - 1))
    (fun A B ↦ eval (cubeConcatenate k A B) F)
    (fun A B ↦ eval (cubeConcatenate k A B) G)

theorem NormalizedPairKernel.slice_equation {r : Fin 4 → K} {d : ℕ}
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G) (k : Fin 4) :
    NormalizedPairEquation r k (r k ^ (d - 1))
      (fun A B ↦ eval (concatenate A B) (slicePolynomial k F))
      (fun A B ↦ eval (concatenate A B) (slicePolynomial k G)) := by
  simpa only [eval_slicePolynomial] using h.equation k

/-- Compatibility is a linear condition on the four slices. -/
theorem CompatibleSlices.add {r : Fin 4 → K} {k : Fin 4}
    {A B C D A' B' C' D' : Slice K}
    (h : CompatibleSlices r k A B C D) (h' : CompatibleSlices r k A' B' C' D') :
    CompatibleSlices r k (A + A') (B + B') (C + C') (D + D') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigma_add]
    linear_combination h.sumAB + h'.sumAB
  · simp only [sigma_add]
    linear_combination h.sumAC + h'.sumAC
  · simpa only [sigma_add] using congrArg₂ (· + ·) h.sumAD h'.sumAD
  · intro j
    simp only [moment_add, mul_add]
    linear_combination h.moments j + h'.moments j

theorem CompatibleSlices.scale {r : Fin 4 → K} {k : Fin 4}
    {A B C D : Slice K} (h : CompatibleSlices r k A B C D) (s : K) :
    CompatibleSlices r k (fun v ↦ s * A v) (fun v ↦ s * B v)
      (fun v ↦ s * C v) (fun v ↦ s * D v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigma_scale]
    linear_combination s * h.sumAB
  · simp only [sigma_scale]
    linear_combination s * h.sumAC
  · simpa only [sigma_scale] using congrArg (s * ·) h.sumAD
  · intro j
    simp only [moment_scale]
    linear_combination s * h.moments j

theorem cubeConcatenate_line (k : Fin 4) (A B U V : Slice K) (s : K) :
    cubeConcatenate k (A + fun v ↦ s * U v) (B + fun v ↦ s * V v) =
      fun v ↦ cubeConcatenate k A B v + s * cubeConcatenate k U V v := by
  funext v
  obtain ⟨⟨b, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective v
  cases b <;> simp [cubeVertexEquiv_apply, concatenate]

/-- Coefficient extraction differentiates the full pair equation along any
compatible adjacent cube whose two middle slices agree. -/
theorem pair_equation_directional [Infinite K] {r : Fin 4 → K}
    {k : Fin 4} {scalar : K} {F G : MvPolynomial CubeVertex K}
    (h : NormalizedPairEquation r k scalar
      (fun A B ↦ eval (cubeConcatenate k A B) F)
      (fun A B ↦ eval (cubeConcatenate k A B) G))
    (U V W : Slice K) (ht : CompatibleSlices r k U V V W) :
    NormalizedPairEquation r k scalar
      (fun A B ↦ eval (cubeConcatenate k A B) (directional (cubeConcatenate k U V) F))
      (fun A B ↦ eval (cubeConcatenate k A B) (directional (cubeConcatenate k V W) G)) := by
  intro A B C D hc
  have hp : lineShift F (cubeConcatenate k A B) (cubeConcatenate k U V) -
      lineShift F (cubeConcatenate k A C) (cubeConcatenate k U V) =
      Polynomial.C scalar *
        (lineShift G (cubeConcatenate k B D) (cubeConcatenate k V W) -
          lineShift G (cubeConcatenate k C D) (cubeConcatenate k V W)) := by
    apply Polynomial.funext
    intro s
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      eval_lineShift, ← cubeConcatenate_line] using
      h _ _ _ _ (hc.add (ht.scale s))
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_one_lineShift]
    using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp

theorem squarefreeExponent_injective {V : Type*} [DecidableEq V] :
    Function.Injective (squarefreeExponent (V := V)) := by
  intro S T h
  ext v
  have hv := congrArg (fun e : V →₀ ℕ ↦ e v) h
  simp only [squarefreeExponent_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp_all

/-- The squarefree fixed-point condition is equivalent to a condition on each
nonzero coefficient. -/
theorem homogeneousSquarefreeOn_iff {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (F : MvPolynomial V K) :
    HomogeneousSquarefreeOn d F ↔
      ∀ m, F.coeff m ≠ 0 → ∃ S : Finset V, S.card = d ∧ squarefreeExponent S = m := by
  constructor
  · intro h m hm
    have he := congrArg (fun P : MvPolynomial V K ↦ P.coeff m) h
    rw [coeff_sum] at he
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he ▸ hm)
    have hSm : squarefreeExponent S = m := by
      by_contra hSm
      exact hne (by simp [coeff_monomial, hSm])
    exact ⟨S, (Finset.mem_powersetCard.mp hS).2, hSm⟩
  · intro h
    ext m
    rw [coeff_sum]
    by_cases hm : F.coeff m = 0
    · rw [hm]
      symm
      apply Finset.sum_eq_zero
      intro S _
      by_cases hS : squarefreeExponent S = m
      · simp [hS, hm]
      · simp [coeff_monomial, hS]
    · obtain ⟨S, hcard, rfl⟩ := h m hm
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hTS
        simp [coeff_monomial, (squarefreeExponent_injective.ne hTS)]
      · simp [Finset.mem_powersetCard, hcard]

theorem directional_eq_sum_pderiv {V : Type*} [Fintype V] (w : V → K) :
    directional w = ∑ v, w v • pderiv v := by
  classical
  ext v
  simp [Pi.single_apply, Algebra.smul_def]

theorem HomogeneousSquarefreeOn.directional {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (w : V → K) :
    HomogeneousSquarefreeOn (d - 1) (directional w F) := by
  rw [homogeneousSquarefreeOn_iff] at hF ⊢
  intro m hm
  rw [directional_eq_sum_pderiv] at hm
  simp only [_root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, coeff_sum, coeff_smul, smul_eq_mul] at hm
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hcoeff : F.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hc
    exact hi (by simp [coeff_pderiv, hc])
  obtain ⟨S, hcard, he⟩ := hF _ hcoeff
  have hei := congrArg (fun e : V →₀ ℕ ↦ e i) he
  simp only [squarefreeExponent_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hei
  have hiS : i ∈ S := by
    by_contra h
    simp [h] at hei
  have hmi : m i = 0 := by simp only [hiS, ↓reduceIte] at hei; omega
  refine ⟨S.erase i, by rw [Finset.card_erase_of_mem hiS, hcard], ?_⟩
  ext j
  have hej := congrArg (fun e : V →₀ ℕ ↦ e j) he
  by_cases hji : j = i
  · subst j
    simp [hmi]
  · simpa [hji, Ne.symm hji] using hej

/-- Cardinality as a layer index. -/
def layerIndex (v : CubeVertex) : Fin 5 :=
  ⟨v.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ v)⟩

/-- Total Segre weight in each of the five layers. -/
def layerTotals (r : Fin 4 → K) (m : Fin 5) : K :=
  ∑ v : CubeVertex, if layerIndex v = m then segreWeight r v else 0

/-- A normalized layered direction on a face. -/
def layerDirection (r : Fin 4 → K) (h : Fin 5 → K) (v : CubeVertex) : K :=
  segreWeight r v * h (layerIndex v)

theorem sigma_layerDirection (r : Fin 4 → K) (h : Fin 5 → K) :
    sigma (layerDirection r h) = ∑ m, layerTotals r m * h m := by
  simp only [layerTotals, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [sigma, layerDirection, ite_mul]

theorem layerTotals_top (r : Fin 4 → K) : layerTotals r 4 = 1 := by
  classical
  rw [layerTotals, Finset.sum_eq_single Finset.univ]
  · simp [layerIndex]
  · intro v _ hv
    have hc : layerIndex v ≠ 4 := by
      intro he
      apply hv
      apply Finset.eq_univ_of_card
      exact congrArg Fin.val he
    simp [hc]
  · simp

theorem layerTotals_bottom (r : Fin 4 → K) : layerTotals r 0 = segreWeight r ∅ := by
  classical
  rw [layerTotals, Finset.sum_eq_single ∅]
  · simp [layerIndex]
  · intro v _ hv
    have hc : layerIndex v ≠ 0 := by
      intro he
      exact hv (Finset.card_eq_zero.mp (congrArg Fin.val he))
    simp [hc]
  · simp

theorem sliceVertices_explicit : (Finset.univ : Finset SliceVertex) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

theorem sliceVertex_cases (a : SliceVertex) :
    a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = {2} ∨ a = {0, 1} ∨ a = {0, 2} ∨
      a = {1, 2} ∨ a = {0, 1, 2} := by
  have ha : a ∈ (Finset.univ : Finset SliceVertex) := Finset.mem_univ a
  simpa only [sliceVertices_explicit, Finset.mem_insert, Finset.mem_singleton] using ha

theorem cubeVertices_explicit : (Finset.univ : Finset CubeVertex) =
    {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide

/-- Lower and upper projections of a six-level profile. -/
def sixLower (r : Fin 4 → K) (H : Fin 6 → K) : CubeVertex → K :=
  layerDirection r (fun m ↦ H m.castSucc)

def sixUpper (r : Fin 4 → K) (H : Fin 6 → K) : CubeVertex → K :=
  layerDirection r (fun m ↦ H m.succ)

/-- The three distinct normalized slices of a layered adjacent direction. -/
def sixA (r : Fin 4 → K) (H : Fin 6 → K) (k : Fin 4) : Slice K :=
  fun v ↦ r k * sliceWeight r k v * H ⟨v.card, by
    have := Finset.card_le_univ v
    simp only [Fintype.card_fin] at this
    omega⟩

def sixB (r : Fin 4 → K) (H : Fin 6 → K) (k : Fin 4) : Slice K :=
  fun v ↦ sliceWeight r k v * H ⟨v.card + 1, by
    have := Finset.card_le_univ v
    simp only [Fintype.card_fin] at this
    omega⟩

def sixD (r : Fin 4 → K) (H : Fin 6 → K) (k : Fin 4) : Slice K :=
  fun v ↦ sliceWeight r k v / r k * H ⟨v.card + 2, by
    have := Finset.card_le_univ v
    simp only [Fintype.card_fin] at this
    omega⟩

set_option maxHeartbeats 600000 in
theorem cubeConcatenate_six_lower (r : Fin 4 → K) (H : Fin 6 → K) (k : Fin 4) :
    cubeConcatenate k (sixA r H k) (sixB r H k) = sixLower r H := by
  funext v
  obtain ⟨⟨b, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective v
  rw [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  cases b <;> fin_cases k <;>
    rcases sliceVertex_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [concatenate, sixA, sixB, sixLower, layerDirection, layerIndex,
      cubeVertex, sliceVertex, sliceWeight, segreWeight, Fin.succAbove, Fin.succAboveEmb,
      Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton,
      show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] <;>
    ring_nf <;> simp

theorem cubeConcatenate_six_upper {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (H : Fin 6 → K) (k : Fin 4) :
    cubeConcatenate k (sixB r H k) (sixD r H k) =
      fun v ↦ (r k)⁻¹ * sixUpper r H v := by
  funext v
  obtain ⟨⟨b, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective v
  rw [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  cases b <;> fin_cases k <;>
    rcases sliceVertex_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [concatenate, sixB, sixD, sixUpper, layerDirection, layerIndex,
      cubeVertex, sliceVertex, sliceWeight, segreWeight, Fin.succAbove, Fin.succAboveEmb,
      Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton,
      show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] <;>
    field_simp [hr 0, hr 1, hr 2, hr 3]

theorem sigma_cubeConcatenate (k : Fin 4) (A B : Slice K) :
    sigma (cubeConcatenate k A B) = sigma A + sigma B := by
  rw [sigma, ← (cubeVertexEquiv k).sum_comp]
  simp only [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  exact sigma_concatenate A B

set_option maxHeartbeats 1200000 in
theorem six_moment_identity {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (H : Fin 6 → K) (k : Fin 4) (j : Fin 3) :
    neighbor r k j * moment r k j (sixA r H k) +
        momentP r k j * moment r k j (sixB r H k) +
        momentQ r k j * moment r k j (sixB r H k) +
        r k * moment r k j (sixD r H k) =
      momentWeight r k (k.succAbove j) (sliceVertex k Finset.univ) * r k *
        (sigma (sixB r H k) + sigma (sixD r H k)) := by
  simp only [moment, sigma, sliceVertices_explicit]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  fin_cases k <;> fin_cases j <;>
    norm_num [sixA, sixB, sixD, sliceWeight,
      momentP, momentQ, neighbor, momentWeight, stepToward, sliceVertex,
      Fin.succAbove, Fin.succAboveEmb, Finset.sdiff_eq_filter, Finset.filter_insert,
      Finset.filter_singleton,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] <;>
    field_simp [hr 0, hr 1, hr 2, hr 3] <;> ring_nf

/-- A six-level tangent profile gives a compatible direction for every
normalized adjacent equation. -/
theorem sixLayer_compatible {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {H : Fin 6 → K} (hH : SixLayerTangent (layerTotals r) H) (k : Fin 4) :
    CompatibleSlices r k (sixA r H k) (sixB r H k) (sixB r H k) (sixD r H k) := by
  have hlo : sigma (sixLower r H) = 0 := by
    simpa only [sixLower, sigma_layerDirection] using hH.1
  have hup : sigma (sixUpper r H) = 0 := by
    simpa only [sixUpper, sigma_layerDirection] using hH.2
  have hab : sigma (sixA r H k) + sigma (sixB r H k) = 0 := by
    rw [← sigma_cubeConcatenate, cubeConcatenate_six_lower, hlo]
  have hbd : sigma (sixB r H k) + sigma (sixD r H k) = 0 := by
    rw [← sigma_cubeConcatenate, cubeConcatenate_six_upper hr, sigma_scale, hup, mul_zero]
  refine ⟨hab, hab, by linear_combination hab - hbd, ?_⟩
  intro j
  rw [six_moment_identity hr, hbd, mul_zero]

theorem HomogeneousSquarefreeOn.eq_C_of_degree_zero {V : Type*}
    [Fintype V] [DecidableEq V] {F : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn 0 F) : F = C (F.coeff 0) := by
  simpa [HomogeneousSquarefreeOn, squarefreeExponent] using hF

/-- Layered differentiation lowers the degree of the global pair kernel.
Both faces are differentiated, with the shift prescribed by the same
six-level tangent profile. -/
theorem NormalizedPairKernel.layered_directional [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {d : ℕ}
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    {H : Fin 6 → K} (hH : SixLayerTangent (layerTotals r) H) :
    NormalizedPairKernel r (d - 1)
      (directional (sixLower r H) F) (directional (sixUpper r H) G) := by
  have hF := h.lower.directional (sixLower r H)
  have hG := h.upper.directional (sixUpper r H)
  refine ⟨hF, hG, ?_⟩
  intro k A B C D hc
  by_cases hd : 2 ≤ d
  · have he := pair_equation_directional (h.equation k)
      (sixA r H k) (sixB r H k) (sixD r H k) (sixLayer_compatible hr hH k) A B C D hc
    rw [cubeConcatenate_six_lower, cubeConcatenate_six_upper hr,
      directional_scale_direction] at he
    simp only [_root_.smul_apply, Algebra.smul_def, algebraMap_eq, map_mul, eval_C] at he
    have hpow : r k ^ (d - 1) * (r k)⁻¹ = r k ^ (d - 1 - 1) := by
      conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ (hr k), mul_one]
    simpa only [← mul_sub, ← mul_assoc, hpow] using he
  · have hd0 : d - 1 = 0 := by omega
    rw [hd0] at hF hG
    rw [hF.eq_C_of_degree_zero, hG.eq_C_of_degree_zero]
    simp

/-- Every lower layered tangent direction has a coupled upper derivative. -/
theorem NormalizedPairKernel.lower_layer_derivative [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {d : ℕ}
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (a : LayerHyperplane (layerTotals r)) :
    ∃ G', NormalizedPairKernel r (d - 1) (directional (layerDirection r a.val) F) G' := by
  have ht := lowerLayerLift_tangent (layerTotals r) (by rw [layerTotals_top]; exact one_ne_zero) a
  have he : sixLower r (lowerLayerLift (layerTotals r) a) = layerDirection r a.val := by
    funext v
    simp [sixLower, layerDirection]
  exact ⟨_, he ▸ h.layered_directional hr ht⟩

/-- Every upper layered tangent direction also has a coupled lower derivative. -/
theorem NormalizedPairKernel.upper_layer_derivative [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {d : ℕ}
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (a : LayerHyperplane (layerTotals r)) :
    ∃ F', NormalizedPairKernel r (d - 1) F' (directional (layerDirection r a.val) G) := by
  have ht := upperLayerLift_tangent (layerTotals r)
    (by rw [layerTotals_bottom]; exact segreWeight_ne_zero hr ∅) a
  have he : sixUpper r (upperLayerLift (layerTotals r) a) = layerDirection r a.val := by
    funext v
    simp [sixUpper, layerDirection]
  exact ⟨_, he ▸ h.layered_directional hr ht⟩

theorem sum_cubeConcatenate (k : Fin 4) (A B : Slice K) (f : K → K) :
    (∑ v : CubeVertex, f (cubeConcatenate k A B v)) =
      (∑ v, f (A v)) + ∑ v, f (B v) := by
  rw [← (cubeVertexEquiv k).sum_comp]
  simp only [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  simp [concatenate, Fintype.sum_prod_type, add_comm]

theorem sum_cubeConcatenate_pow (k : Fin 4) (A B : Slice K) (n : ℕ) :
    (∑ v : CubeVertex, cubeConcatenate k A B v ^ n) =
      (∑ v, A v ^ n) + ∑ v, B v ^ n :=
  sum_cubeConcatenate k A B (fun x ↦ x ^ n)

/-- The sum-zero slice used to compare the two elementary-cubic coefficients. -/
def cubicTestSlice : Slice K :=
  sliceUnit ∅ + sliceUnit {0} - fun v ↦ 2 * sliceUnit {1} v

theorem sigma_cubicTestSlice : sigma (cubicTestSlice : Slice K) = 0 := by
  simp [cubicTestSlice, sigma_sub, sigma_add, sigma_scale]
  ring

theorem sum_cube_cubicTestSlice : (∑ v, (cubicTestSlice v : K) ^ 3) = -6 := by
  rw [sliceVertices_explicit]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [cubicTestSlice, sliceUnit, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

/-- Astra's direct `(1,1,-2)` test. Once both cubics are elementary,
their coefficients agree and every squared parameter acts trivially on them. -/
theorem elementary_cubic_pair_scalars [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) (cLo cUp : K)
    (h : NormalizedPairKernel r 3
      (C cLo * esymm CubeVertex K 3) (C cUp * esymm CubeVertex K 3)) :
    cLo = cUp ∧ ∀ i : Fin 4, (r i ^ 2 - 1) * cUp = 0 := by
  have hscalar : ∀ k : Fin 4, cLo = r k ^ 2 * cUp := by
    intro k
    let B : Slice K := cubicTestSlice
    let D := completeD r k 0 B 0
    have hb : sigma B = 0 := sigma_cubicTestSlice
    have hc : CompatibleSlices r k 0 B 0 D :=
      completeD_compatible hr k 0 B 0 (by simpa [sigma] using hb) (by simp [sigma])
    have hd : sigma D = 0 := by simpa [sigma] using hc.sumAD.symm
    have he := h.equation k 0 B 0 D hc
    norm_num only [Nat.reduceSub, map_mul, eval_C] at he
    have eAB := three_eval_e3 (cubeConcatenate k 0 B)
      (by rw [sigma_cubeConcatenate, hb]; simp [sigma])
    have eAC := three_eval_e3 (cubeConcatenate k (0 : Slice K) 0)
      (by rw [sigma_cubeConcatenate]; simp [sigma])
    have eBD := three_eval_e3 (cubeConcatenate k B D)
      (by rw [sigma_cubeConcatenate, hb, hd, zero_add])
    have eCD := three_eval_e3 (cubeConcatenate k 0 D)
      (by rw [sigma_cubeConcatenate, hd]; simp [sigma])
    simp only [sum_cubeConcatenate_pow, Pi.zero_apply, zero_pow (by decide : 3 ≠ 0),
      Finset.sum_const_zero, zero_add, add_zero] at eAB eAC eBD eCD
    have hb3 : (∑ v, B v ^ 3) = -6 := sum_cube_cubicTestSlice
    rw [hb3] at eAB eBD
    linear_combination (-1 / 6 : K) *
      (3 * he - cLo * eAB + cLo * eAC + r k ^ 2 * cUp * eBD - r k ^ 2 * cUp * eCD)
  have heq : cLo = cUp := by simpa [hr3] using hscalar 3
  refine ⟨heq, fun i ↦ ?_⟩
  linear_combination -(hscalar i) + heq

/-- A form specified by its squarefree coefficients. -/
noncomputable def squarefreeForm {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (a : Finset V → K) : MvPolynomial V K :=
  ∑ S ∈ (Finset.univ : Finset V).powersetCard d, monomial (squarefreeExponent S) (a S)

theorem coeff_squarefreeForm {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (a : Finset V → K) (S : Finset V) (hS : S.card = d) :
    (squarefreeForm d a).coeff (squarefreeExponent S) = a S := by
  rw [squarefreeForm, coeff_sum, Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [coeff_monomial, squarefreeExponent_injective.ne hTS]
  · simp [Finset.mem_powersetCard, hS]

theorem homogeneousSquarefreeOn_squarefreeForm {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (a : Finset V → K) : HomogeneousSquarefreeOn d (squarefreeForm d a) := by
  unfold HomogeneousSquarefreeOn
  conv_lhs => unfold squarefreeForm
  apply Finset.sum_congr rfl
  intro S hS
  rw [coeff_squarefreeForm d a S (Finset.mem_powersetCard.mp hS).2]

theorem coeff_esymm_squarefree {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (S : Finset V) (hS : S.card = d) :
    (esymm V K d).coeff (squarefreeExponent S) = 1 := by
  rw [esymm_eq_sum_monomial]
  exact coeff_squarefreeForm d (fun _ ↦ (1 : K)) S hS

theorem homogeneousSquarefreeOn_esymm {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) : HomogeneousSquarefreeOn d (esymm V K d) := by
  rw [esymm_eq_sum_monomial]
  exact homogeneousSquarefreeOn_squarefreeForm d (fun _ ↦ (1 : K))

theorem HomogeneousSquarefreeOn.add {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F G : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn d F) (hG : HomogeneousSquarefreeOn d G) :
    HomogeneousSquarefreeOn d (F + G) := by
  rw [homogeneousSquarefreeOn_iff] at hF hG ⊢
  intro m hm
  by_cases hf : F.coeff m = 0
  · exact hG m (by simpa [hf] using hm)
  · exact hF m hf

theorem HomogeneousSquarefreeOn.C_mul {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (a : K) :
    HomogeneousSquarefreeOn d (C a * F) := by
  rw [homogeneousSquarefreeOn_iff] at hF ⊢
  intro m hm
  rw [coeff_C_mul] at hm
  exact hF m (mul_ne_zero_iff.mp hm).2

theorem HomogeneousSquarefreeOn.coeff_zero_of_repeated {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} {F : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn d F) (m : V →₀ ℕ) (i : V) (hi : 2 ≤ m i) :
    F.coeff m = 0 := by
  by_contra hc
  obtain ⟨S, _, he⟩ := (homogeneousSquarefreeOn_iff d F).mp hF m hc
  have hei := congrArg (fun e : V →₀ ℕ ↦ e i) he
  simp only [squarefreeExponent_apply] at hei
  split_ifs at hei <;> omega

theorem HomogeneousSquarefreeOn.coeff_pderiv {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} {F : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn d F) (S : Finset V) (i : V) :
    (pderiv i F).coeff (squarefreeExponent S) =
      if i ∈ S then 0 else F.coeff (squarefreeExponent (insert i S)) := by
  rw [MvPolynomial.coeff_pderiv]
  by_cases hi : i ∈ S
  · rw [hF.coeff_zero_of_repeated _ i (by simp [hi])]
    simp [hi]
  · have he : squarefreeExponent S + Finsupp.single i 1 = squarefreeExponent (insert i S) := by
      simp [squarefreeExponent, hi, add_comm]
    simp [hi, he]

/-- Directions present at least twice in a set of cube vertices. -/
def majority (S : Finset CubeVertex) : Finset (Fin 4) :=
  Finset.univ.filter fun i ↦ 2 ≤ (S.filter fun v ↦ i ∈ v).card

/-- The majority cubic; its lower and upper diagonal instances use 5 and 3. -/
noncomputable def majCubic (c0 : K) : MvPolynomial CubeVertex K :=
  squarefreeForm 3 (fun S ↦ c0 - 2 * (majority S).card)

theorem coeff_majCubic (c0 : K) (S : Finset CubeVertex) (hS : S.card = 3) :
    (majCubic c0).coeff (squarefreeExponent S) = c0 - 2 * (majority S).card :=
  coeff_squarefreeForm 3 _ S hS

theorem homogeneousSquarefreeOn_majCubic (c0 : K) :
    HomogeneousSquarefreeOn 3 (majCubic c0) :=
  homogeneousSquarefreeOn_squarefreeForm 3 _

/-- The endpoint contrast in global normalized coordinates. -/
def endpointDirection : CubeVertex → K := Pi.single ∅ 1 - Pi.single Finset.univ 1

theorem directional_endpoint (F : MvPolynomial CubeVertex K) :
    directional endpointDirection F = pderiv ∅ F - pderiv Finset.univ F := by
  have he : directional (endpointDirection : CubeVertex → K) =
      pderiv ∅ - pderiv Finset.univ := by
    ext v
    by_cases hv0 : v = ∅ <;> by_cases hv1 : v = Finset.univ <;>
      simp [endpointDirection, Pi.single_apply, hv0, hv1, eq_comm]
  exact congrArg (fun D : Derivation K (MvPolynomial CubeVertex K) (MvPolynomial CubeVertex K) ↦ D F) he

theorem HomogeneousSquarefreeOn.coeff_endpoint {d : ℕ} {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn d F) (S : Finset CubeVertex) :
    (LayeredDerivatives.directional endpointDirection F).coeff (squarefreeExponent S) =
      (if ∅ ∈ S then 0 else F.coeff (squarefreeExponent (insert ∅ S))) -
      (if Finset.univ ∈ S then 0 else F.coeff (squarefreeExponent (insert Finset.univ S))) := by
  rw [directional_endpoint, coeff_sub, hF.coeff_pderiv, hF.coeff_pderiv]

theorem coeff_cubic_span (a b : K) (S : Finset CubeVertex) (hS : S.card = 3) :
    (C a * esymm CubeVertex K 3 + C b * majCubic 5).coeff (squarefreeExponent S) =
      a + b * (5 - 2 * (majority S).card) := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
    coeff_esymm_squarefree (K := K) 3 S hS, coeff_majCubic (K := K) 5 S hS, mul_one]

theorem coeff_endpoint_cubic_span (a b : K) (S : Finset CubeVertex) (hS : S.card = 2) :
    (directional endpointDirection
      (C a * esymm CubeVertex K 3 + C b * majCubic 5)).coeff (squarefreeExponent S) =
      (if ∅ ∈ S then 0 else a + b * (5 - 2 * (majority (insert ∅ S)).card)) -
      (if Finset.univ ∈ S then 0 else
        a + b * (5 - 2 * (majority (insert Finset.univ S)).card)) := by
  have hh := ((homogeneousSquarefreeOn_esymm (K := K) (V := CubeVertex) 3).C_mul a).add
    ((homogeneousSquarefreeOn_majCubic (K := K) 5).C_mul b)
  rw [hh.coeff_endpoint]
  congr 1
  · split_ifs with h
    · rfl
    · rw [coeff_cubic_span a b _ (by rw [Finset.card_insert_of_notMem h, hS])]
  · split_ifs with h
    · rfl
    · rw [coeff_cubic_span a b _ (by rw [Finset.card_insert_of_notMem h, hS])]

/-- Endpoint differentiation is injective on the two-dimensional lower cubic span. -/
theorem cubic_span_endpoint_injective [CharZero K] (a b : K)
    (hD : directional endpointDirection
      (C a * esymm CubeVertex K 3 + C b * majCubic 5) = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (fun P : MvPolynomial CubeVertex K ↦
    P.coeff (squarefreeExponent ({{0}, {1}} : Finset CubeVertex))) hD
  rw [coeff_endpoint_cubic_span a b _ (by decide), AddMonoidAlgebra.coeff_zero,
    ite_eq_right (by decide), ite_eq_right (by decide)] at h1
  have hm0 : (majority (insert ∅ ({{0}, {1}} : Finset CubeVertex))).card = 0 := by decide
  have hm2 : (majority (insert Finset.univ ({{0}, {1}} : Finset CubeVertex))).card = 2 := by decide
  norm_num [hm0, hm2] at h1
  have hb : b = 0 := by linear_combination (1 / 4 : K) * h1
  have h2 := congrArg (fun P : MvPolynomial CubeVertex K ↦
    P.coeff (squarefreeExponent ({∅, {0}} : Finset CubeVertex))) hD
  rw [coeff_endpoint_cubic_span a b _ (by decide), AddMonoidAlgebra.coeff_zero,
    ite_eq_left (by decide), ite_eq_right (by decide)] at h2
  have hm1 : (majority (insert Finset.univ ({∅, {0}} : Finset CubeVertex))).card = 1 := by decide
  norm_num [hm1, hb] at h2
  exact ⟨h2, hb⟩

/-- An endpoint derivative of a squarefree quartic has no cubic monomial
containing both endpoints. The two such tests kill both cubic-span parameters. -/
theorem quartic_endpoint_zero_of_span [CharZero K] {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 4 F)
    (hSpan : ∃ a b : K, directional endpointDirection F =
      C a * esymm CubeVertex K 3 + C b * majCubic 5) :
    directional endpointDirection F = 0 := by
  obtain ⟨a, b, he⟩ := hSpan
  have hz (v : CubeVertex) :
      (directional endpointDirection F).coeff
        (squarefreeExponent ({∅, Finset.univ, v} : Finset CubeVertex)) = 0 := by
    rw [hF.coeff_endpoint]
    simp
  have h1 := hz {0}
  have h2 := hz {0, 1}
  rw [he, coeff_cubic_span a b _ (by decide)] at h1 h2
  have hm1 : (majority ({∅, Finset.univ, {0}} : Finset CubeVertex)).card = 1 := by decide
  have hm2 : (majority ({∅, Finset.univ, {0, 1}} : Finset CubeVertex)).card = 2 := by decide
  norm_num [hm1] at h1
  norm_num [hm2] at h2
  have hb : b = 0 := by linear_combination (1 / 2 : K) * h1 - (1 / 2 : K) * h2
  have ha : a = 0 := by simpa [hb] using h2
  rw [he, ha, hb]
  simp

/-- The endpoint contrast is a layered tangent direction. -/
def endpointLayerProfile {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    LayerHyperplane (layerTotals r) :=
  ⟨Pi.single 0 (segreWeight r ∅)⁻¹ - Pi.single 4 1, by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_ite, layerTotals_bottom, layerTotals_top,
      segreWeight_ne_zero hr ∅]⟩

theorem layerDirection_endpoint {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    layerDirection r (endpointLayerProfile hr).val = endpointDirection := by
  funext v
  have hbot : (∅ : CubeVertex) ≠ Finset.univ := by decide
  by_cases h0 : v = ∅
  · subst v
    simp [layerDirection, endpointLayerProfile, layerIndex, endpointDirection,
      segreWeight_ne_zero hr ∅, hbot]
  by_cases h4 : v = Finset.univ
  · subst v
    simp [layerDirection, endpointLayerProfile, layerIndex, endpointDirection,
      Ne.symm hbot]
  have hi0 : layerIndex v ≠ 0 := by
    intro he
    exact h0 (Finset.card_eq_zero.mp (congrArg Fin.val he))
  have hi4 : layerIndex v ≠ 4 := by
    intro he
    exact h4 (Finset.eq_univ_of_card v (congrArg Fin.val he))
  simp [layerDirection, endpointLayerProfile, endpointDirection, hi0, hi4, h0, h4]

theorem NormalizedPairKernel.endpoint_derivative [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {d : ℕ}
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G) :
    ∃ G', NormalizedPairKernel r (d - 1) (directional endpointDirection F) G' := by
  simpa only [layerDirection_endpoint] using h.lower_layer_derivative hr (endpointLayerProfile hr)

/-- The degree-four part of §4.6: the cubic-span hypothesis forces every
lower layered tangent derivative to vanish, including on the diagonal. -/
theorem quartic_layered_derivatives_zero [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hCubSpan : ∀ F G, NormalizedPairKernel r 3 F G →
      ∃ a b : K, F = C a * esymm CubeVertex K 3 + C b * majCubic 5)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 4 F G)
    (a : LayerHyperplane (layerTotals r)) : directional (layerDirection r a.val) F = 0 := by
  obtain ⟨G0, h0⟩ := h.endpoint_derivative hr
  have hend : directional endpointDirection F = 0 :=
    quartic_endpoint_zero_of_span h.lower (hCubSpan _ G0 h0)
  obtain ⟨G1, h1⟩ := h.lower_layer_derivative hr a
  obtain ⟨c, b, he⟩ := hCubSpan _ G1 h1
  have hcomm : directional endpointDirection (directional (layerDirection r a.val) F) = 0 := by
    rw [directional_comm, hend, map_zero]
  rw [he] at hcomm
  obtain ⟨hc, hb⟩ := cubic_span_endpoint_injective c b hcomm
  rw [he, hc, hb]
  simp

/-- The clean quadratic-classification hypothesis (5), stated entirely in
global normalized coordinates. -/
def QuadraticKernelClassification (r : Fin 4 → K) : Prop :=
  ∀ F G, NormalizedPairKernel r 2 F G → ∃ A : Fin 5 → K,
    ∀ v w : CubeVertex, v ≠ w → F.coeff (squarefreeExponent {v, w}) =
      A (layerIndex v) / segreWeight r v + A (layerIndex w) / segreWeight r w

/-- Applying (5) to every lower layered derivative of a cubic. -/
theorem cubic_layer_derivative_coefficients [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hQuad : QuadraticKernelClassification r)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G)
    (a : LayerHyperplane (layerTotals r)) : ∃ A : Fin 5 → K,
      ∀ v w : CubeVertex, v ≠ w →
        (directional (layerDirection r a.val) F).coeff (squarefreeExponent {v, w}) =
          A (layerIndex v) / segreWeight r v + A (layerIndex w) / segreWeight r w := by
  obtain ⟨G', h'⟩ := h.lower_layer_derivative hr a
  exact hQuad _ G' h'

end IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

end

