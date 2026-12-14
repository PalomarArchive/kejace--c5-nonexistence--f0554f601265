module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1CubicDirect

import Mathlib.Tactic

/-!
# Direct symbolic classification of the normalized cubic pair

Replacement identities are transported from the slice coordinates before the
endpoint Hessian is eliminated.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

open Finset MvPolynomial

variable {K : Type*} [Field K]

private def vertexContrast (o v : CubeVertex) : CubeVertex → K :=
  Pi.single v 1 - Pi.single o 1

private theorem sigma_middleContrast (a : Middle) : sigma (middleContrast a : CubeVertex → K) = 0 := by
  simp [middleContrast, sigma, Pi.single_apply]

private theorem middle_ne_bottom (a : Middle) : a.val ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp a.property.1

private theorem middle_ne_top (a : Middle) : a.val ≠ Finset.univ := by
  intro h
  have := a.property.2
  simp [h] at this

private theorem cubeVertex_bottom (k : Fin 4) : cubeVertex k (false, ∅) = ∅ := by
  simp [cubeVertex, sliceVertex]

private theorem cubeVertex_top (k : Fin 4) :
    cubeVertex k (true, Finset.univ) = Finset.univ := by
  fin_cases k <;> decide

private theorem cubeConcatenate_contrast (k : Fin 4) (b : Bool) (v w : SliceVertex) :
    cubeConcatenate k (if b then (0 : Slice K) else sliceUnit w - sliceUnit v)
      (if b then sliceUnit w - sliceUnit v else 0) =
      vertexContrast (cubeVertex k (b, v)) (cubeVertex k (b, w)) := by
  funext x
  obtain ⟨⟨c, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective x
  rw [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  have he (p q : Bool × SliceVertex) : cubeVertex k p = cubeVertex k q ↔ p = q :=
    (cubeVertexEquiv k).injective.eq_iff
  cases b <;> cases c <;>
    simp [concatenate, vertexContrast, sliceUnit, Pi.single_apply, he, eq_comm]

private theorem directional_global_residual (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) :
    directional (cubeConcatenate k (momentResidual r k v) 0) =
      directional (vertexContrast ∅ (sliceVertex k v)) -
        ∑ j ∈ v, momentWeight r k (k.succAbove j) (sliceVertex k v) •
          directional (vertexContrast ∅ {k.succAbove j}) := by
  apply MvPolynomial.derivation_ext
  intro x
  obtain ⟨⟨b, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective x
  rw [cubeVertexEquiv_apply]
  have hc (w : SliceVertex) :
      vertexContrast (∅ : CubeVertex) (sliceVertex k w) (cubeVertex k (b, a)) =
      concatenate (sliceContrast w : Slice K) 0 (b, a) := by
    have hh := congrFun (cubeConcatenate_contrast (K := K) k false ∅ w)
      (cubeVertex k (b, a))
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    rw [cubeConcatenate_vertex, cubeVertex_bottom] at hh
    exact hh.symm
  simp only [directional_X, sub_apply, _root_.sum_apply, _root_.smul_apply,
    cubeConcatenate_vertex, Algebra.smul_def, hc]
  have hcj (j : Fin 3) :
      vertexContrast (∅ : CubeVertex) {k.succAbove j} (cubeVertex k (b, a)) =
      concatenate (sliceContrast {j} : Slice K) 0 (b, a) := by
    simpa [sliceVertex] using hc {j}
  simp only [hcj]
  cases b <;> simp [momentResidual, sliceContrast, sliceUnit, concatenate, map_sub, map_sum]

private theorem sliceVertex_exists (k : Fin 4) (a : CubeVertex) (ha : k ∉ a) :
    ∃ v : SliceVertex, sliceVertex k v = a := by
  obtain ⟨⟨b, v⟩, he⟩ := (cubeVertexEquiv k).surjective a
  cases b
  · exact ⟨v, he⟩
  · have : k ∈ a := by rw [← he]; simp [cubeVertexEquiv_apply, cubeVertex]
    exact (ha this).elim

private theorem upper_sliceVertex_exists (k : Fin 4) (a : CubeVertex) (ha : k ∈ a) :
    ∃ v : SliceVertex, cubeVertex k (true, v) = a := by
  obtain ⟨⟨b, v⟩, he⟩ := (cubeVertexEquiv k).surjective a
  cases b
  · have : k ∉ a := by
      rw [← he]
      simp [cubeVertexEquiv_apply, cubeVertex, sliceVertex, Finset.mem_map, Fin.succAbove_ne]
    exact (this ha).elim
  · exact ⟨v, he⟩

private theorem residual_mixed_global [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {F G : MvPolynomial CubeVertex K}
    (h : NormalizedPairKernel r 3 F G) (kap : K) (k : Fin 4) (v : SliceVertex)
    (q : Slice K) (hq : sigma q = 0) (w : CubeVertex → K) (hw : sigma w = 0) :
    (directional w (directional (cubeConcatenate k 0 q)
      (directional (cubeConcatenate k (momentResidual r k v) 0)
        (F - C kap * esymm CubeVertex K 3)))).coeff 0 = 0 := by
  have hz := residual_mixed_iterated_zero hr (h.slice_equation k) kap q hq v
    [w ∘ cubeVertex k] (by
      intro u hu
      simp only [List.mem_singleton] at hu
      subst u
      exact ((cubeVertexEquiv k).sum_comp w).trans hw) 0 (by simp [sigma])
  have hp (A B : Slice K) :
      concatenate A B = cubeConcatenate k A B ∘ cubeVertex k := by
    funext p
    exact (cubeConcatenate_vertex k A B p).symm
  rw [iteratedDirectional, iteratedDirectional, ← slicePolynomial_sub_e3,
    hp 0 q, hp (momentResidual r k v) 0,
    slicePolynomial_directional, slicePolynomial_directional,
    slicePolynomial_directional] at hz
  rw [slicePolynomial, eval_rename] at hz
  change eval (0 : CubeVertex → K) _ = 0 at hz
  rw [eval_zero, constantCoeff_eq] at hz
  exact hz

/-- The mixed sliced identity gives replacement in every global contrast slot. -/
theorem residual_replace [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G)
    (kap : K) (hD : directional endpointDirection (F - C kap * esymm CubeVertex K 3) = 0)
    (a b c : Middle) (k : Fin 4) (hb : k ∈ b.val) (ha : k ∉ a.val) :
    cubicPolarization (F - C kap * esymm CubeVertex K 3)
        (middleContrast a) (middleContrast b) (middleContrast c) =
      ∑ j ∈ a.val, momentWeight r k j a.val *
        cubicPolarization (F - C kap * esymm CubeVertex K 3)
          (middleContrast (single j)) (middleContrast b) (middleContrast c) := by
  obtain ⟨v, hv⟩ := sliceVertex_exists k a.val ha
  obtain ⟨w, hw⟩ := upper_sliceVertex_exists k b.val hb
  let R := F - C kap * esymm CubeVertex K 3
  have hz := residual_mixed_global hr h kap k v (sliceUnit w - sliceUnit univ)
    (by simp [sigma_sub]) (middleContrast c) (sigma_middleContrast c)
  have hq : cubeConcatenate k 0 (sliceUnit w - sliceUnit univ : Slice K) =
      vertexContrast univ b.val := by
    simpa only [Bool.true_eq, ↓reduceIte, cubeVertex_top, hw] using
      cubeConcatenate_contrast (K := K) k true univ w
  have hqR : directional (vertexContrast univ b.val) R = directional (middleContrast b) R := by
    have he := hD
    rw [directional_endpoint, sub_eq_zero] at he
    simp only [vertexContrast, middleContrast, directional_sub_direction, directional_unit, sub_apply]
    rw [he]
  rw [hq, directional_comm (vertexContrast univ b.val), hqR,
    directional_global_residual] at hz
  simp only [sub_apply, _root_.sum_apply, _root_.smul_apply, Algebra.smul_def,
    algebraMap_eq, map_sub, map_sum, directional_mul, directional_C, zero_mul, zero_add,
    coeff_sub, coeff_sum, coeff_C_mul, sub_eq_zero] at hz
  have hp (u : CubeVertex → K) :
      (directional (middleContrast c) (directional u (directional (middleContrast b) R))).coeff 0 =
        cubicPolarization R u (middleContrast b) (middleContrast c) := by
    rw [directional_comm (middleContrast c) u, directional_comm (middleContrast c) (middleContrast b)]
    rfl
  simp only [hp] at hz
  have hv' : v.map k.succAboveEmb = a.val := hv
  conv_rhs => rw [← hv, sliceVertex, Finset.sum_map]
  simpa only [hv, hv', Fin.coe_succAboveEmb, middleContrast, single_val, vertexContrast, R] using hz

private theorem cubicTensor_pair_coeff (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex) (hvw : v ≠ w) :
    cubicTensor F u v w = (pderiv u F).coeff (squarefreeExponent {v,w}) := by
  rw [cubicTensor_swap12 F u v w, cubicTensor_swap23 F v u w]
  simp [cubicTensor, coeff_pderiv, squarefreeExponent, hvw, Ne.symm hvw]

private theorem directional_cubicTensor (R : MvPolynomial CubeVertex K)
    (z : CubeVertex → K) (v w : CubeVertex) (hvw : v ≠ w) :
    (directional z R).coeff (squarefreeExponent {v,w}) =
      ∑ u, z u * cubicTensor R u v w := by
  rw [directional_eq_sum_pderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, coeff_sum, coeff_smul, smul_eq_mul,
    cubicTensor_pair_coeff R _ _ _ hvw]

/-- A pure middle-layer direction, compensated at the upper endpoint. -/
private def middleLayerProfile (r : Fin 4 → K) (m : Fin 5) :
    LayerHyperplane (layerTotals r) :=
  ⟨Pi.single m 1 - Pi.single 4 (layerTotals r m), by
    simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, layerTotals_top]⟩

private theorem middleLayer_tensor (r : Fin 4 → K) (m : Fin 5)
    (R : MvPolynomial CubeVertex K) (v w : CubeVertex) (hvw : v ≠ w) :
    (directional (layerDirection r (middleLayerProfile r m).val) R).coeff
        (squarefreeExponent {v,w}) =
      (∑ u : CubeVertex, if layerIndex u = m then segreWeight r u * cubicTensor R u v w else 0) -
        layerTotals r m * cubicTensor R univ v w := by
  rw [directional_cubicTensor R _ _ _ hvw]
  simp only [layerDirection, middleLayerProfile, Pi.sub_apply, Pi.single_apply,
    mul_sub, sub_mul, ite_mul, mul_ite, zero_mul, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single univ]
  · simp [layerIndex]
  · intro u _ hu
    have he : layerIndex u ≠ 4 := by
      intro he
      exact hu (Finset.eq_univ_of_card u (congrArg Fin.val he))
    simp [he]
  · simp

private theorem residual_hessian_layer {r : Fin 4 → K} {R : MvPolynomial CubeVertex K}
    (hR : HomogeneousSquarefreeOn 3 R) (hD : directional endpointDirection R = 0)
    (kap : K) (lam : Fin 5 → K)
    (hcoeff : ∀ a : LayerHyperplane (layerTotals r), ∀ v w : CubeVertex, v ≠ w →
      (directional (layerDirection r a.val) R).coeff (squarefreeExponent {v,w}) =
        (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) * a.val (layerIndex v) +
        (lam (layerIndex w) / segreWeight r w + kap * segreWeight r w) * a.val (layerIndex w))
    (m : Fin 5) (hm0 : m ≠ 0) (w : Middle) :
    (∑ u : CubeVertex, if layerIndex u = m then
      segreWeight r u * cubicTensor R ∅ u w.val else 0) =
      if layerIndex w.val = m then lam m / segreWeight r w.val + kap * segreWeight r w.val else 0 := by
  have he := hcoeff (middleLayerProfile r m) ∅ w.val (middle_ne_bottom w).symm
  rw [middleLayer_tensor r m R ∅ w.val (middle_ne_bottom w).symm] at he
  have hz : cubicTensor R univ ∅ w.val = 0 := by
    rw [cubicTensor_swap12, cubicTensor_both_endpoints hR hD]
  rw [hz, mul_zero, sub_zero] at he
  simp only [middleLayerProfile, Pi.sub_apply, Pi.single_apply,
    show layerIndex (∅ : CubeVertex) = 0 from rfl,
    Ne.symm hm0, ↓reduceIte, show (0 : Fin 5) ≠ 4 by decide, sub_self, mul_zero,
    zero_add] at he
  have hw4 : layerIndex w.val ≠ 4 := by
    intro e
    exact middle_ne_top w (Finset.eq_univ_of_card w.val (congrArg Fin.val e))
  simp only [hw4, ↓reduceIte, sub_zero] at he
  simp_rw [cubicTensor_swap12 R _ ∅ w.val] at he
  split_ifs with hw
  · simpa [hw] using he
  · simpa [hw] using he

namespace EndpointCubicTensor

variable {r : Fin 4 → K} (T : EndpointCubicTensor r)

/-- Comparing expansions of two incident pairs isolates their common index. -/
private theorem incident_compat [CharZero K] (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    momentWeight r k i {i,j} * T.hessian (single i) (pair i k) +
      momentWeight r k j {i,j} * momentWeight r j i {i,k} * T.hessian (single i) (single j) =
    momentWeight r j i {i,k} * T.hessian (single i) (pair i j) +
      momentWeight r k i {i,j} * momentWeight r j k {i,k} * T.hessian (single i) (single k) := by
  have he := T.hessian_symm (pair i j) (pair i k)
  rw [T.hessian_expand_pair i j hij (pair i k) k (by simp) hik.symm hjk.symm,
    T.hessian_expand_pair i k hik (pair i j) j (by simp) hij.symm hjk] at he
  have hj := T.hessian_expand_pair i k hik (single j) j (by simp) hij.symm hjk
  have hk := T.hessian_expand_pair i j hij (single k) k (by simp) hik.symm hjk.symm
  rw [T.hessian_symm (pair i k), T.hessian_symm (single k) (single j)] at hj
  rw [T.hessian_symm (pair i j)] at hk
  rw [hj, hk] at he
  linear_combination he

/-- Once the singleton-pair entries vanish, replacement kills the entire Hessian. -/
theorem hessian_zero_of_single_pair_zero [CharZero K] (hr : ∀ i, r i ≠ 0)
    (hss : ∀ i j, T.hessian (single i) (single j) = 0)
    (hsp : ∀ i j k, T.hessian (single i) (pair j k) = 0) (a b : Middle) :
    T.hessian a b = 0 := by
  have hout (a : Middle) (k : Fin 4) (hk : k ∉ a.val) : T.hessian (single k) a = 0 := by
    rw [T.hessian_symm, T.hessian_replace a (single k) k (by simp) hk]
    simp [hss]
  have hs (a : Middle) (j : Fin 4) : T.hessian (single j) a = 0 := by
    by_cases hj : j ∈ a.val
    · by_cases ha : a.val = {j}
      · have he : a = single j := Subtype.ext ha
        rw [he, hss]
      have hk : ∃ k : Fin 4, k ∉ a.val := by
        by_contra! h
        exact middle_ne_top a (Finset.eq_univ_of_forall h)
      obtain ⟨k, hk⟩ := hk
      have hl : ∃ l ∈ a.val, l ≠ j := by
        by_contra! h
        exact ha (Finset.Subset.antisymm (by intro l hl; simp [h l hl]) (by simpa using hj))
      obtain ⟨l, hl, hlj⟩ := hl
      have hjk : j ≠ k := by intro he; exact hk (he ▸ hj)
      have hlk : l ≠ k := by intro he; exact hk (he ▸ hl)
      have hz : T.hessian a (pair j k) = 0 := by
        rw [T.hessian_replace a (pair j k) k (by simp) hk]
        simp [hsp]
      rw [T.hessian_symm, T.hessian_expand_pair j k hjk a l hl hlj hlk,
        hout a k hk, mul_zero, add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_left (momentWeight_ne_zero hr l j {j,k})
    · exact hout a j hj
  by_cases hab : a = b
  · subst b; exact T.hessian_diag a
  by_cases hba : b.val ⊆ a.val
  · obtain ⟨k, hk, hkb⟩ := Finset.not_subset.mp
      (show ¬ a.val ⊆ b.val from fun h ↦ hab (Subtype.ext (Subset.antisymm h hba)))
    rw [T.hessian_symm, T.hessian_replace b a k hk hkb]
    simp [hs]
  · obtain ⟨k, hk, hka⟩ := Finset.not_subset.mp hba
    rw [T.hessian_replace a b k hk hka]
    simp [hs]

end EndpointCubicTensor

private def pairHessianSum (r : Fin 4 → K) (T : EndpointCubicTensor r) (w : Middle) : K :=
  segreWeight r {0,1} * T.hessian (pair 0 1) w +
  segreWeight r {0,2} * T.hessian (pair 0 2) w +
  segreWeight r {0,3} * T.hessian (pair 0 3) w +
  segreWeight r {1,2} * T.hessian (pair 1 2) w +
  segreWeight r {1,3} * T.hessian (pair 1 3) w +
  segreWeight r {2,3} * T.hessian (pair 2 3) w

private structure HessianLayers (r : Fin 4 → K) (T : EndpointCubicTensor r) where
  kap : K
  lam : Fin 5 → K
  one : ∀ w : Middle, (∑ i : Fin 4, segreWeight r {i} * T.hessian (single i) w) =
    if layerIndex w.val = 1 then lam 1 / segreWeight r w.val + kap * segreWeight r w.val else 0
  two : ∀ w : Middle, pairHessianSum r T w =
    if layerIndex w.val = 2 then lam 2 / segreWeight r w.val + kap * segreWeight r w.val else 0

private noncomputable def residualHessianLayers {r : Fin 4 → K} {R : MvPolynomial CubeVertex K}
    (hR : HomogeneousSquarefreeOn 3 R) (hD : directional endpointDirection R = 0)
    (hrep : ∀ a b c : Middle, ∀ k : Fin 4, k ∈ b.val → k ∉ a.val →
      cubicPolarization R (middleContrast a) (middleContrast b) (middleContrast c) =
        ∑ j ∈ a.val, momentWeight r k j a.val *
          cubicPolarization R (middleContrast (single j)) (middleContrast b) (middleContrast c))
    (kap : K) (lam : Fin 5 → K)
    (hcoeff : ∀ a : LayerHyperplane (layerTotals r), ∀ v w : CubeVertex, v ≠ w →
      (directional (layerDirection r a.val) R).coeff (squarefreeExponent {v,w}) =
        (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) * a.val (layerIndex v) +
        (lam (layerIndex w) / segreWeight r w + kap * segreWeight r w) * a.val (layerIndex w)) :
    HessianLayers r (endpointCubicTensor hR hrep) where
  kap := kap
  lam := lam
  one w := by
    have he := residual_hessian_layer hR hD kap lam hcoeff 1 (by decide) w
    rw [cubeVertices_explicit] at he
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at he
    simpa [Fin.sum_univ_succ, layerIndex, endpointCubicTensor, single] using he
  two w := by
    have he := residual_hessian_layer hR hD kap lam hcoeff 2 (by decide) w
    rw [cubeVertices_explicit] at he
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at he
    simpa [pairHessianSum, layerIndex, endpointCubicTensor, pair, add_assoc] using he

namespace EndpointCubicTensor

variable {r : Fin 4 → K} (T : EndpointCubicTensor r)

private theorem pair_comm (i j : Fin 4) : pair i j = pair j i :=
  Subtype.ext (Finset.pair_comm i j)

private theorem single_pair [CharZero K] (i j k : Fin 4) (hjk : j ≠ k) :
    T.hessian (single i) (pair j k) =
      if i = j then T.hessian (single j) (pair j k)
      else if i = k then T.hessian (single k) (pair k j)
      else momentWeight r i j {j,k} * T.hessian (single i) (single j) +
        momentWeight r i k {j,k} * T.hessian (single i) (single k) := by
  split_ifs with hij hik
  · subst i; rfl
  · subst i; rw [pair_comm k j]
  · rw [T.hessian_symm, T.hessian_expand_pair j k hjk (single i) i (by simp) hij hik,
      T.hessian_symm (single j), T.hessian_symm (single k)]

private theorem pair_pair [CharZero K] (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    T.hessian (pair i j) (pair k l) =
      if k ≠ i ∧ k ≠ j then
        momentWeight r k i {i,j} * T.hessian (single i) (pair k l) +
          momentWeight r k j {i,j} * T.hessian (single j) (pair k l)
      else if l ≠ i ∧ l ≠ j then
        momentWeight r l i {i,j} * T.hessian (single i) (pair k l) +
          momentWeight r l j {i,j} * T.hessian (single j) (pair k l)
      else 0 := by
  split_ifs with hk hl
  · exact T.hessian_expand_pair i j hij (pair k l) k (by simp) hk.1 hk.2
  · exact T.hessian_expand_pair i j hij (pair k l) l (by simp) hl.1 hl.2
  · have hk' : k = i ∨ k = j := by tauto
    have hl' : l = i ∨ l = j := by tauto
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact (hkl rfl).elim
    · exact T.hessian_diag _
    · rw [pair_comm, T.hessian_diag]
    · exact (hkl rfl).elim

private def singletonHessian (h t z : K) : Fin 4 → Fin 4 → K :=
  ![![0,h,0,0], ![h,0,t,0], ![0,t,0,z], ![0,0,z,0]]

private theorem singleton_table [CharZero K] (hr : ∀ i, r i ≠ 0) (i j : Fin 4) :
    T.hessian (single i) (single j) = singletonHessian
      (T.hessian (single 0) (single 1)) (T.hessian (single 1) (single 2))
      (T.hessian (single 2) (single 3)) i j := by
  have h02 := T.nonadjacent_singletons_zero hr 0 1 2 (by decide) (by decide)
  have h03 := T.nonadjacent_singletons_zero hr 0 1 3 (by decide) (by decide)
  have h13 := T.nonadjacent_singletons_zero hr 1 2 3 (by decide) (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [singletonHessian, T.hessian_diag, h02, h03, h13, T.hessian_symm] <;>
      exact T.hessian_symm _ _

end EndpointCubicTensor

private def incidentEntry {r : Fin 4 → K} (T : EndpointCubicTensor r) (i j : Fin 4) : K :=
  T.hessian (single i) (pair i j)

private theorem incident_equations [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) (T : EndpointCubicTensor r) :
    let x := incidentEntry T
    let h := T.hessian (single 0) (single 1)
    let t := T.hessian (single 1) (single 2)
    let z := T.hessian (single 2) (single 3)
    r 0 * x 0 1 - r 1 * x 0 2 = r 0 * h ∧
    r 0 * x 0 1 - r 1 * x 0 3 = r 0 * h ∧
    r 1 * x 0 2 - r 2 * x 0 3 = 0 ∧
    r 0 * r 2 * (x 1 0 - x 1 2) = r 1 * r 2 * h - r 0 * r 1 * t ∧
    r 0 * (x 1 0 - x 1 3) = r 1 * h ∧
    r 1 * x 1 2 - r 2 * x 1 3 = r 1 * t ∧
    r 1 * x 2 0 - r 2 * x 2 1 = -r 2 * t ∧
    x 2 3 - x 2 0 = r 2 * z ∧
    r 1 * (x 2 1 - x 2 3) = r 2 * t - r 1 * r 2 * z ∧
    r 1 * x 3 0 - r 2 * x 3 1 = 0 ∧
    x 3 2 - r 2 * x 3 0 = z ∧
    x 3 2 - r 2 * x 3 1 = z := by
  have e012 := T.incident_compat 0 1 2 (by decide) (by decide) (by decide)
  have e013 := T.incident_compat 0 1 3 (by decide) (by decide) (by decide)
  have e023 := T.incident_compat 0 2 3 (by decide) (by decide) (by decide)
  have e102 := T.incident_compat 1 0 2 (by decide) (by decide) (by decide)
  have e103 := T.incident_compat 1 0 3 (by decide) (by decide) (by decide)
  have e123 := T.incident_compat 1 2 3 (by decide) (by decide) (by decide)
  have e201 := T.incident_compat 2 0 1 (by decide) (by decide) (by decide)
  have e203 := T.incident_compat 2 0 3 (by decide) (by decide) (by decide)
  have e213 := T.incident_compat 2 1 3 (by decide) (by decide) (by decide)
  have e301 := T.incident_compat 3 0 1 (by decide) (by decide) (by decide)
  have e302 := T.incident_compat 3 0 2 (by decide) (by decide) (by decide)
  have e312 := T.incident_compat 3 1 2 (by decide) (by decide) (by decide)
  have h02 := T.nonadjacent_singletons_zero hr 0 1 2 (by decide) (by decide)
  have h03 := T.nonadjacent_singletons_zero hr 0 1 3 (by decide) (by decide)
  have h13 := T.nonadjacent_singletons_zero hr 1 2 3 (by decide) (by decide)
  simp only [T.hessian_symm (single 1) (single 0),
    T.hessian_symm (single 2) (single 0), T.hessian_symm (single 3) (single 0),
    T.hessian_symm (single 2) (single 1), T.hessian_symm (single 3) (single 1),
    T.hessian_symm (single 3) (single 2)] at e012 e013 e023 e102 e103 e123 e201 e203 e213 e301 e302 e312
  norm_num [momentWeight, stepToward, hr3, h02, h03, h13] at e012 e013 e023 e102 e103 e123 e201 e203 e213 e301 e302 e312
  dsimp only
  unfold incidentEntry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [EndpointCubicTensor.pair_comm] at *
  · linear_combination (norm := (field_simp [hr 0]; ring)) -r 0 * e012
  · linear_combination (norm := (field_simp [hr 0]; ring)) -r 0 * e013
  · linear_combination (norm := (field_simp [hr 1]; ring)) -r 1 * e023
  · linear_combination (norm := (field_simp [hr 0, hr 2]; ring)) -(r 0 * r 2) * e102
  · linear_combination (norm := (field_simp [hr 0]; ring)) -r 0 * e103
  · linear_combination (norm := (field_simp [hr 1]; ring)) -r 1 * e123
  · linear_combination (norm := (field_simp [hr 2]; ring)) -r 2 * e201
  · linear_combination e203
  · linear_combination (norm := (field_simp [hr 1]; ring)) -r 1 * e213
  · linear_combination (norm := (field_simp [hr 2]; ring)) -r 2 * e301
  · linear_combination e302
  · linear_combination e312

structure CubicResidual (r : Fin 4 → K) where
  poly : MvPolynomial CubeVertex K
  homogeneous : HomogeneousSquarefreeOn 3 poly
  endpoint : directional endpointDirection poly = 0
  kap : K
  lam : Fin 5 → K
  replace : ∀ a b c : Middle, ∀ k : Fin 4, k ∈ b.val → k ∉ a.val →
    cubicPolarization poly (middleContrast a) (middleContrast b) (middleContrast c) =
      ∑ j ∈ a.val, momentWeight r k j a.val *
        cubicPolarization poly (middleContrast (single j)) (middleContrast b) (middleContrast c)
  layer : ∀ a : LayerHyperplane (layerTotals r), ∀ v w : CubeVertex, v ≠ w →
    (directional (layerDirection r a.val) poly).coeff (squarefreeExponent {v,w}) =
      (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) * a.val (layerIndex v) +
      (lam (layerIndex w) / segreWeight r w + kap * segreWeight r w) * a.val (layerIndex w)

namespace CubicResidual

variable {r : Fin 4 → K} (S : CubicResidual r)

private noncomputable def tensor : EndpointCubicTensor r :=
  endpointCubicTensor S.homogeneous S.replace

private noncomputable def layers : HessianLayers r S.tensor :=
  residualHessianLayers S.homogeneous S.endpoint S.replace S.kap S.lam S.layer

private theorem balance [CharZero K] (i j : Fin 4) (hij : i ≠ j) :
    (segreWeight r {i} + segreWeight r {j}) * S.tensor.hessian (single i) (single j) = 0 := by
  let T := S.tensor
  let H := T.hessian (single i) (single j)
  have ht (u : Fin 4) : cubicTensor S.poly {u} {i} {j} =
      H + T.hessian (single u) (single i) + T.hessian (single u) (single j) -
        (if u = i then 2 * H else 0) - (if u = j then 2 * H else 0) := by
    by_cases hui : u = i
    · subst u
      simp [H, T, S.homogeneous.cubicTensor_repeated, T.hessian_diag, hij]
      ring
    by_cases huj : u = j
    · subst u
      simp [H, T, S.homogeneous.cubicTensor_repeated13, T.hessian_diag, hij.symm, T.hessian_symm]
      ring
    have hz := T.singleton_triple_zero u i j hui huj hij
    rw [show T.value (single u) (single i) (single j) =
        cubicPolarization S.poly (middleContrast (single u)) (middleContrast (single i))
          (middleContrast (single j)) from rfl,
      cubicPolarization_contrasts S.homogeneous] at hz
    simp only [hui, huj, ↓reduceIte]
    change cubicTensor S.poly {u} {i} {j} = _
    change cubicTensor S.poly {u} {i} {j} - T.hessian (single i) (single j) -
      T.hessian (single u) (single j) - T.hessian (single u) (single i) = 0 at hz
    linear_combination hz
  have he := S.layer (middleLayerProfile r 1) {i} {j} (by simpa using hij)
  rw [middleLayer_tensor r 1 S.poly {i} {j} (by simpa using hij)] at he
  have hep : cubicTensor S.poly univ {i} {j} = H :=
    (cubicTensor_endpoint S.endpoint {i} {j}).symm
  rw [hep, cubeVertices_explicit] at he
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at he
  have hs := Finset.sum_congr (s₁ := (univ : Finset (Fin 4))) rfl
    (fun u _ ↦ congrArg (segreWeight r {u} * ·) (ht u))
  simp only [mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hs
  rw [S.layers.one (single i), S.layers.one (single j)] at hs
  have htot : layerTotals r 1 = ∑ u : Fin 4, segreWeight r {u} := by
    rw [layerTotals, cubeVertices_explicit]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
    simp [layerIndex, Fin.sum_univ_succ]
  simp only [middleLayerProfile, Pi.sub_apply, Pi.single_apply, layerIndex,
    card_singleton, single_val] at he hs
  norm_num at he
  norm_num [layers, residualHessianLayers] at hs
  rw [htot] at he
  have he' : (∑ u : Fin 4, segreWeight r {u} * cubicTensor S.poly {u} {i} {j}) -
      (∑ u : Fin 4, segreWeight r {u}) * H =
        S.lam 1 / segreWeight r {i} + S.kap * segreWeight r {i} +
        (S.lam 1 / segreWeight r {j} + S.kap * segreWeight r {j}) := by
    simpa [Fin.sum_univ_succ] using he
  change (segreWeight r {i} + segreWeight r {j}) * H = 0
  linear_combination (1 / 2 : K) * (hs - he')

end CubicResidual

private theorem pair_self (i : Fin 4) : pair i i = single i := by
  apply Subtype.ext
  simp [pair, single]

private theorem hessian_nonincident [CharZero K] {r : Fin 4 → K} (T : EndpointCubicTensor r)
    (i j k : Fin 4) (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k) :
    T.hessian (single i) (pair j k) =
      momentWeight r i j {j,k} * T.hessian (single i) (single j) +
        momentWeight r i k {j,k} * T.hessian (single i) (single k) := by
  rw [T.single_pair i j k hjk, ite_eq_right hij, ite_eq_right hik]

set_option maxHeartbeats 2000000 in
private theorem HessianLayers.single_pair_zero [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) {T : EndpointCubicTensor r}
    (L : HessianLayers r T) (hss : ∀ i j, T.hessian (single i) (single j) = 0)
    (i j k : Fin 4) : T.hessian (single i) (pair j k) = 0 := by
  have e := incident_equations hr hr3 T
  simp only [hss, mul_zero, sub_zero] at e
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩ := e
  have p01 := L.one (pair 0 1)
  have p02 := L.one (pair 0 2)
  have p03 := L.one (pair 0 3)
  have p12 := L.one (pair 1 2)
  have p13 := L.one (pair 1 3)
  have p23 := L.one (pair 2 3)
  have s0 := L.two (single 0)
  simp only [pairHessianSum, T.hessian_symm _ (single 0)] at s0
  simp (disch := decide) only [Fin.sum_univ_succ, hessian_nonincident, hss,
    mul_zero, add_zero, zero_add, layerIndex, single_val, pair_val] at p01 p02 p03 p12 p13 p23 s0
  norm_num [segreWeight, hr3, show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,
    Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton] at p01 p02 p03 p12 p13 p23 s0
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  simp only [incidentEntry, EndpointCubicTensor.pair_comm] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  have hx : ∀ a b, incidentEntry T a b = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [incidentEntry, EndpointCubicTensor.pair_comm]
    all_goals grind only [T.hessian_diag, EndpointCubicTensor.pair_comm, pair_self]
  by_cases hij : i = j
  · subst i
    exact hx j k
  by_cases hik : i = k
  · subst i
    rw [EndpointCubicTensor.pair_comm j k]
    exact hx k j
  by_cases hjk : j = k
  · subst k
    simpa [pair, single] using hss i j
  rw [hessian_nonincident T i j k hjk hij hik, hss, hss, mul_zero, mul_zero, add_zero]

private def asMiddle (v : CubeVertex) (h0 : v ≠ ∅) (h4 : v ≠ univ) : Middle :=
  ⟨v, Finset.nonempty_iff_ne_empty.mpr h0, by
    have hc : v.card ≤ 4 := by simpa using Finset.card_le_univ v
    have hn : v.card ≠ 4 := fun h ↦ h4 (Finset.eq_univ_of_card v h)
    omega⟩

private theorem cubicTensor_coeff {R : MvPolynomial CubeVertex K}
    (hR : HomogeneousSquarefreeOn 3 R) (u v w : CubeVertex)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    cubicTensor R u v w = R.coeff (squarefreeExponent {u,v,w}) := by
  rw [cubicTensor_pair_coeff R u v w hvw, hR.coeff_pderiv]
  simp [huv, huw]

private theorem cubic_eq_zero_of_tensors {R : MvPolynomial CubeVertex K}
    (hR : HomogeneousSquarefreeOn 3 R) (hT : ∀ u v w, cubicTensor R u v w = 0) : R = 0 := by
  rw [hR]
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
  rw [← cubicTensor_coeff hR u v w huv huw hvw, hT]
  simp

namespace CubicResidual

variable {r : Fin 4 → K} (S : CubicResidual r)

private theorem eq_zero_of_hessian_zero [CharZero K] (hr : ∀ i, r i ≠ 0)
    (hH : ∀ a b, S.tensor.hessian a b = 0) : S.poly = 0 := by
  let T := S.tensor
  have hH' : ∀ a b, T.hessian a b = 0 := hH
  have hscalar (j : Fin 4) : S.lam 1 / segreWeight r {j} + S.kap * segreWeight r {j} = 0 := by
    have he := S.layers.one (single j)
    simpa [hH, layerIndex, layers, residualHessianLayers] using he.symm
  have hterm (a : Middle) :
      (S.lam (layerIndex a.val) / segreWeight r a.val + S.kap * segreWeight r a.val) *
        (middleLayerProfile r 1).val (layerIndex a.val) = 0 := by
    by_cases h1 : layerIndex a.val = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (congrArg Fin.val h1)
      simp [hj, layerIndex, hscalar]
    have h4 : layerIndex a.val ≠ 4 := fun he ↦
      middle_ne_top a (Finset.eq_univ_of_card a.val (congrArg Fin.val he))
    simp [middleLayerProfile, h1, h4]
  have ht (i : Fin 4) (a b : Middle) :
      cubicTensor S.poly {i} a.val b.val = T.value (single i) a b := by
    have he := cubicPolarization_contrasts S.homogeneous (single i) a b
    change T.value (single i) a b = cubicTensor S.poly {i} a.val b.val -
      T.hessian a b - T.hessian (single i) b - T.hessian (single i) a at he
    simpa only [hH', sub_zero] using he.symm
  have hc (a b : Middle) : ∑ i : Fin 4, segreWeight r {i} * T.value (single i) a b = 0 := by
    by_cases hab : a = b
    · subst b
      simp [T.repeated23, hH']
    have hvw : a.val ≠ b.val := fun he ↦ hab (Subtype.ext he)
    have he := S.layer (middleLayerProfile r 1) a.val b.val hvw
    rw [middleLayer_tensor r 1 S.poly a.val b.val hvw, hterm a, hterm b] at he
    have hep : cubicTensor S.poly univ a.val b.val = 0 := by
      rw [← cubicTensor_endpoint S.endpoint]
      exact hH a b
    rw [hep, mul_zero, sub_zero, zero_add, cubeVertices_explicit] at he
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at he
    have he' : (∑ i : Fin 4, segreWeight r {i} * cubicTensor S.poly {i} a.val b.val) = 0 := by
      simpa [layerIndex, Fin.sum_univ_succ] using he
    simpa only [ht] using he'
  let U : ReplacementTensor (fun k j a ↦ momentWeight r k j a.val)
      (fun j ↦ segreWeight r {j}) :=
    { value := T.value
      swap12 := T.swap12
      swap23 := T.swap23
      repeated := fun a b ↦ by simp [T.repeated, hH']
      replace := T.replace
      contract := hc }
  have hV (a b c : Middle) : T.value a b c = 0 :=
    U.eq_zero (fun k j a _ _ ↦ momentWeight_ne_zero hr k j a.val)
      (fun j ↦ segreWeight_ne_zero hr {j}) a b c
  have he (v w : CubeVertex) : cubicTensor S.poly ∅ v w = 0 := by
    by_cases hv0 : v = ∅
    · subst v; exact S.homogeneous.cubicTensor_repeated ∅ w
    by_cases hv4 : v = univ
    · subst v; exact cubicTensor_both_endpoints S.homogeneous S.endpoint w
    by_cases hw0 : w = ∅
    · subst w; exact S.homogeneous.cubicTensor_repeated13 ∅ v
    by_cases hw4 : w = univ
    · subst w; rw [cubicTensor_swap23]; exact cubicTensor_both_endpoints S.homogeneous S.endpoint v
    exact hH (asMiddle v hv0 hv4) (asMiddle w hw0 hw4)
  apply cubic_eq_zero_of_tensors S.homogeneous
  intro u v w
  have hu (v w : CubeVertex) : cubicTensor S.poly univ v w = 0 := by
    rw [← cubicTensor_endpoint S.endpoint, he]
  by_cases hu0 : u = ∅
  · subst u; exact he v w
  by_cases hu4 : u = univ
  · subst u; exact hu v w
  by_cases hv0 : v = ∅
  · subst v; rw [cubicTensor_swap12]; exact he u w
  by_cases hv4 : v = univ
  · subst v; rw [cubicTensor_swap12]; exact hu u w
  by_cases hw0 : w = ∅
  · subst w; rw [cubicTensor_swap23, cubicTensor_swap12]; exact he u v
  by_cases hw4 : w = univ
  · subst w; rw [cubicTensor_swap23, cubicTensor_swap12]; exact hu u v
  have hp := cubicPolarization_contrasts S.homogeneous
    (asMiddle u hu0 hu4) (asMiddle v hv0 hv4) (asMiddle w hw0 hw4)
  change T.value (asMiddle u hu0 hu4) (asMiddle v hv0 hv4) (asMiddle w hw0 hw4) =
    cubicTensor S.poly u v w - cubicTensor S.poly ∅ v w -
      cubicTensor S.poly ∅ u w - cubicTensor S.poly ∅ u v at hp
  simpa only [hV, he, sub_zero] using hp.symm

private theorem eq_zero_of_singletons_zero [CharZero K] (hr : ∀ i, r i ≠ 0)
    (hr3 : r 3 = 1) (hss : ∀ i j, S.tensor.hessian (single i) (single j) = 0) : S.poly = 0 := by
  apply S.eq_zero_of_hessian_zero hr
  exact S.tensor.hessian_zero_of_single_pair_zero hr hss (S.layers.single_pair_zero hr hr3 hss)

end CubicResidual

private theorem HessianLayers.singleton_equation {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {T : EndpointCubicTensor r} (L : HessianLayers r T) (j : Fin 4) :
    segreWeight r {j} * (∑ i : Fin 4, segreWeight r {i} * T.hessian (single i) (single j)) =
      L.lam 1 + L.kap * segreWeight r {j} ^ 2 := by
  have he := L.one (single j)
  norm_num [layerIndex] at he
  linear_combination (norm := (field_simp [segreWeight_ne_zero hr {j}]; ring)) segreWeight r {j} * he

private theorem HessianLayers.pair_equation {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {T : EndpointCubicTensor r} (L : HessianLayers r T) (i j : Fin 4) (hij : i ≠ j) :
    segreWeight r {i,j} * pairHessianSum r T (pair i j) =
      L.lam 2 + L.kap * segreWeight r {i,j} ^ 2 := by
  have he := L.two (pair i j)
  simp [layerIndex, Finset.card_pair hij] at he
  linear_combination (norm := (field_simp [segreWeight_ne_zero hr {i,j}]; ring)) segreWeight r {i,j} * he

private theorem remote_edges [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (T : EndpointCubicTensor r) :
    (r 1 - r 2) * T.hessian (single 0) (single 1) = 0 ∧
      (r 1 - r 2) * T.hessian (single 2) (single 3) = 0 := by
  have e1 := T.hessian_expand_pair 0 2 (by decide) (pair 1 3) 1 (by decide) (by decide) (by decide)
  have e3 := T.hessian_expand_pair 0 2 (by decide) (pair 1 3) 3 (by decide) (by decide) (by decide)
  have e0 := T.hessian_expand_pair 1 3 (by decide) (pair 0 2) 0 (by decide) (by decide) (by decide)
  have e2 := T.hessian_expand_pair 1 3 (by decide) (pair 0 2) 2 (by decide) (by decide) (by decide)
  have h03 := T.nonadjacent_singletons_zero hr 0 1 3 (by decide) (by decide)
  have h13 := T.nonadjacent_singletons_zero hr 1 2 3 (by decide) (by decide)
  simp (disch := decide) only [hessian_nonincident] at e1 e3 e0 e2
  simp only [T.hessian_symm (single 3) (single 0),
    T.hessian_symm (single 3) (single 2), h03] at e1 e3 e0 e2
  norm_num [momentWeight, stepToward] at e1 e3 e0 e2
  constructor
  · linear_combination (norm := (field_simp [hr 1]; ring)) r 1 * (e3 - e1)
  · linear_combination (norm := (field_simp [hr 2]; ring)) r 2 * (e2 - e0)

set_option maxHeartbeats 4000000 in
private theorem CubicResidual.singleton_classification [CharZero K] {r : Fin 4 → K}
    (S : CubicResidual r) (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) :
    S.tensor.hessian (single 0) (single 1) = 0 ∧
    S.tensor.hessian (single 2) (single 3) = 0 ∧
    (S.tensor.hessian (single 1) (single 2) = 0 ∨
      r 0 ^ 2 = 1 ∧ r 1 ^ 2 = -1 ∧ r 2 = -r 1) := by
  let L := S.layers
  have e := incident_equations hr hr3 S.tensor
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩ := e
  have rem := remote_edges hr S.tensor
  have b01 := S.balance 0 1 (by decide)
  have b12 := S.balance 1 2 (by decide)
  have b23 := S.balance 2 3 (by decide)
  have s0 := L.singleton_equation hr 0
  have s1 := L.singleton_equation hr 1
  have s2 := L.singleton_equation hr 2
  have s3 := L.singleton_equation hr 3
  have p01 := L.one (pair 0 1)
  have p02 := L.one (pair 0 2)
  have p03 := L.one (pair 0 3)
  have p12 := L.one (pair 1 2)
  have p13 := L.one (pair 1 3)
  have p23 := L.one (pair 2 3)
  have q01 := L.pair_equation hr 0 1 (by decide)
  have q03 := L.pair_equation hr 0 3 (by decide)
  have q12 := L.pair_equation hr 1 2 (by decide)
  have h02 := S.tensor.nonadjacent_singletons_zero hr 0 1 2 (by decide) (by decide)
  have h03 := S.tensor.nonadjacent_singletons_zero hr 0 1 3 (by decide) (by decide)
  have h13 := S.tensor.nonadjacent_singletons_zero hr 1 2 3 (by decide) (by decide)
  change (segreWeight r {0} + segreWeight r {1}) * S.tensor.hessian (single 0) (single 1) = 0 at b01
  change (segreWeight r {1} + segreWeight r {2}) * S.tensor.hessian (single 1) (single 2) = 0 at b12
  change (segreWeight r {2} + segreWeight r {3}) * S.tensor.hessian (single 2) (single 3) = 0 at b23
  simp (disch := decide) only [pairHessianSum, S.tensor.pair_pair, hessian_nonincident,
    Fin.sum_univ_succ] at s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 q01 q03 q12
  simp only [S.tensor.hessian_symm (single 1) (single 0), S.tensor.hessian_symm (single 2) (single 0),
    S.tensor.hessian_symm (single 3) (single 0), S.tensor.hessian_symm (single 2) (single 1),
    S.tensor.hessian_symm (single 3) (single 1), S.tensor.hessian_symm (single 3) (single 2),
    S.tensor.hessian_diag, h02, h03, h13] at s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 q01 q03 q12
  norm_num [momentWeight, stepToward, segreWeight, hr3, layerIndex,
    show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,
    Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton] at b01 b12 b23 s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 q01 q03 q12
  simp only [S.tensor.hessian_symm (single 1) (single 0), S.tensor.hessian_symm (single 2) (single 0),
    S.tensor.hessian_symm (single 3) (single 0), S.tensor.hessian_symm (single 2) (single 1),
    S.tensor.hessian_symm (single 3) (single 1), S.tensor.hessian_symm (single 3) (single 2),
    S.tensor.hessian_diag, h02, h03, h13] at s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 q01 q03 q12
  simp only [incidentEntry, EndpointCubicTensor.pair_comm] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  field_simp [hr 0, hr 1, hr 2] at p01 p02 p03 p12 p13 p23 q01 q03 q12
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hh : S.tensor.hessian (single 0) (single 1) = 0 := by
    by_contra hh
    have hbc : r 1 = r 2 := sub_eq_zero.mp ((mul_eq_zero.mp rem.1).resolve_right hh)
    have ht : S.tensor.hessian (single 1) (single 2) = 0 := by grind only
    have hz : S.tensor.hessian (single 2) (single 3) ≠ 0 := by intro hz; grind only
    have hc : r 2 = -1 := by grind only
    have hb : r 1 = -1 := hbc.trans hc
    have ha : r 0 = 1 := by grind only
    simp only [ha, hb, hc] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 q01 q03 q12
    grind only
  have hz : S.tensor.hessian (single 2) (single 3) = 0 := by
    by_contra hz
    have hbc : r 1 = r 2 := sub_eq_zero.mp ((mul_eq_zero.mp rem.2).resolve_right hz)
    have hc : r 2 = -1 := by grind only
    have ht : S.tensor.hessian (single 1) (single 2) = 0 := by grind only
    grind only
  refine ⟨hh, hz, ?_⟩
  by_cases ht : S.tensor.hessian (single 1) (single 2) = 0
  · exact Or.inl ht
  right
  have hc : r 2 = -r 1 := by grind only
  have ha : r 0 ^ 2 = 1 := by grind only
  have hb : r 1 ^ 2 = -1 := by grind only
  exact ⟨ha, hb, hc⟩

private theorem cubicPolarization_sub_C_mul (P Q : MvPolynomial CubeVertex K)
    (c : K) (u v w : CubeVertex → K) :
    cubicPolarization (P - C c * Q) u v w =
      cubicPolarization P u v w - c * cubicPolarization Q u v w := by
  simp [cubicPolarization, coeff_C_mul]

private theorem cubicTensor_sub_C_mul (P Q : MvPolynomial CubeVertex K)
    (c : K) (u v w : CubeVertex) :
    cubicTensor (P - C c * Q) u v w = cubicTensor P u v w - c * cubicTensor Q u v w := by
  simp [cubicTensor, coeff_C_mul]

private noncomputable def CubicResidual.sub_scaled {r : Fin 4 → K}
    (S U : CubicResidual r) (c : K) : CubicResidual r where
  poly := S.poly - C c * U.poly
  homogeneous := S.homogeneous.sub (U.homogeneous.C_mul c)
  endpoint := by simp [S.endpoint, U.endpoint]
  kap := S.kap - c * U.kap
  lam := fun m ↦ S.lam m - c * U.lam m
  replace a b d k hb ha := by
    simp only [cubicPolarization_sub_C_mul]
    rw [S.replace a b d k hb ha, U.replace a b d k hb ha]
    simp [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_left_comm]
  layer a v w hvw := by
    simp only [map_sub, directional_mul, directional_C, zero_mul, zero_add, coeff_sub, coeff_C_mul]
    rw [S.layer a v w hvw, U.layer a v w hvw]
    ring


def inSpecialSet (v : CubeVertex) : Bool := decide (1 ∈ v) != decide (2 ∈ v)

noncomputable def specialCubic : MvPolynomial CubeVertex K :=
  ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset CubeVertex),
    if 2 ≤ (S.filter (fun v ↦ inSpecialSet v = true)).card then
      monomial (squarefreeExponent S) (1 : K) else 0

private theorem specialCubic_form : (specialCubic : MvPolynomial CubeVertex K) =
    squarefreeForm 3 (fun S ↦ if 2 ≤ (S.filter (fun v ↦ inSpecialSet v = true)).card then 1 else 0) := by
  unfold specialCubic squarefreeForm
  apply Finset.sum_congr rfl
  intro S _
  split_ifs with h <;> simp [h]

private theorem specialCubic_homogeneous : HomogeneousSquarefreeOn 3 (specialCubic : MvPolynomial CubeVertex K) := by
  rw [specialCubic_form]
  exact homogeneousSquarefreeOn_squarefreeForm _ _

private theorem specialCubic_coeff (S : Finset CubeVertex) (hS : S.card = 3) :
    (specialCubic : MvPolynomial CubeVertex K).coeff (squarefreeExponent S) =
      if 2 ≤ (S.filter (fun v ↦ inSpecialSet v = true)).card then 1 else 0 := by
  rw [specialCubic_form, coeff_squarefreeForm _ _ _ hS]

private theorem specialTensor (u v w : CubeVertex) :
    cubicTensor (specialCubic : MvPolynomial CubeVertex K) u v w =
      if u = v ∨ u = w ∨ v = w then 0 else
        if (inSpecialSet u && inSpecialSet v) || (inSpecialSet u && inSpecialSet w) ||
          (inSpecialSet v && inSpecialSet w) then 1 else 0 := by
  by_cases huv : u = v
  · subst v; simp [specialCubic_homogeneous.cubicTensor_repeated]
  by_cases huw : u = w
  · subst w; simp [specialCubic_homogeneous.cubicTensor_repeated13]
  by_cases hvw : v = w
  · subst w; simp [specialCubic_homogeneous.cubicTensor_repeated23]
  have he : cubicTensor (specialCubic : MvPolynomial CubeVertex K) u v w =
      (specialCubic : MvPolynomial CubeVertex K).coeff (squarefreeExponent {u,v,w}) := by
    rw [cubicTensor_swap12 (specialCubic : MvPolynomial CubeVertex K) u v w,
      cubicTensor_swap23 (specialCubic : MvPolynomial CubeVertex K) v u w]
    have hp : cubicTensor (specialCubic : MvPolynomial CubeVertex K) v w u =
        (pderiv u (specialCubic : MvPolynomial CubeVertex K)).coeff (squarefreeExponent {v,w}) := by
      simp [cubicTensor, coeff_pderiv, squarefreeExponent, hvw, Ne.symm hvw]
    rw [hp, specialCubic_homogeneous.coeff_pderiv]
    simp [huv, huw]
  rw [he, specialCubic_coeff _ (by simp [huv, huw, hvw])]
  cases hu : inSpecialSet u <;> cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;>
    simp [huv, huw, hvw, hu, hv, hw, Finset.filter_insert, Finset.filter_singleton]

private theorem special_directional (z : CubeVertex → K) (hz : sigma z = 0)
    (hs : (∑ u : CubeVertex, if inSpecialSet u then z u else 0) = 0)
    (v w : CubeVertex) (hvw : v ≠ w) :
    (directional z (specialCubic : MvPolynomial CubeVertex K)).coeff (squarefreeExponent {v,w}) =
      -(if inSpecialSet v then z v else 0) - (if inSpecialSet w then z w else 0) := by
  rw [specialCubic_homogeneous.directional_coeff]
  have he (u : CubeVertex) :
      z u * (if u ∈ ({v,w} : Finset CubeVertex) then 0 else
        (specialCubic : MvPolynomial CubeVertex K).coeff (squarefreeExponent (insert u {v,w}))) =
      (if inSpecialSet v && inSpecialSet w then z u else
        if inSpecialSet v || inSpecialSet w then (if inSpecialSet u then z u else 0) else 0) -
        (if u = v then (if inSpecialSet v then z v else 0) else 0) -
        (if u = w then (if inSpecialSet w then z w else 0) else 0) := by
    by_cases huv : u = v
    · subst u
      cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;> simp [hvw]
    by_cases huw : u = w
    · subst u
      cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;> simp [hvw.symm]
    rw [ite_eq_right (by simp [huv, huw]), specialCubic_coeff _ (by simp [huv, huw, hvw])]
    cases hu : inSpecialSet u <;> cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;>
      simp [huv, huw, hvw, hu, hv, hw, Finset.filter_insert, Finset.filter_singleton]
  simp_rw [he]
  cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;>
    simp [Finset.sum_sub_distrib, hs, show (∑ u, z u) = 0 from hz]

private theorem specialHessian (a b : Middle) :
    cubicTensor (specialCubic : MvPolynomial CubeVertex K) ∅ a.val b.val =
      if a = b then 0 else if inSpecialSet a.val && inSpecialSet b.val then 1 else 0 := by
  have h0 (a : Middle) : a.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp a.property.1
  have hv (a b : Middle) : a.val = b.val ↔ a = b := Subtype.val_injective.eq_iff
  simp [specialTensor, hv, (h0 a).symm, (h0 b).symm, show inSpecialSet ∅ = false by decide]

private theorem specialPolarization_ne (a b c : Middle) (hab : a ≠ b) :
    cubicPolarization (specialCubic : MvPolynomial CubeVertex K)
      (middleContrast a) (middleContrast b) (middleContrast c) =
        if inSpecialSet a.val && inSpecialSet b.val && inSpecialSet c.val then -2 else 0 := by
  rw [cubicPolarization_contrasts specialCubic_homogeneous,
    specialHessian, specialHessian, specialHessian, specialTensor]
  have hv (a b : Middle) : a.val = b.val ↔ a = b := Subtype.val_injective.eq_iff
  by_cases hac : a = c
  · subst c
    cases ha : inSpecialSet a.val <;> cases hb : inSpecialSet b.val <;> norm_num [hv, hab, hab.symm, ha, hb]
  by_cases hbc : b = c
  · subst c
    cases ha : inSpecialSet a.val <;> cases hb : inSpecialSet b.val <;> norm_num [hv, hab, hab.symm, ha, hb]
  cases ha : inSpecialSet a.val <;> cases hb : inSpecialSet b.val <;> cases hc : inSpecialSet c.val <;>
    norm_num [hv, hab, hac, hbc, ha, hb, hc]

private theorem stepToward_table (i j : Fin 4) : stepToward i j =
    (![![0,1,1,1], ![0,0,2,2], ![1,1,1,3], ![2,2,2,2]] : Fin 4 → Fin 4 → Fin 4) i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem special_moment_sum {r : Fin 4 → K} (hr1 : r 1 ≠ 0) (hr2 : r 2 = -r 1)
    (k : Fin 4) (v : CubeVertex) (hk : k ∉ v) :
    (∑ j ∈ v, momentWeight r k j v * (if inSpecialSet {j} then (1 : K) else 0)) =
      if inSpecialSet v then 1 else 0 := by
  have hv := Finset.mem_univ v
  rw [cubeVertices_explicit] at hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases k <;> norm_num [inSpecialSet, momentWeight, stepToward_table, hr2] at hk <;>
      norm_num [inSpecialSet, momentWeight, stepToward_table, hr2] <;>
      field_simp [hr1] <;> ring

private theorem special_replace {r : Fin 4 → K} (hr1 : r 1 ≠ 0) (hr2 : r 2 = -r 1)
    (a b c : Middle) (k : Fin 4) (hb : k ∈ b.val) (ha : k ∉ a.val) :
    cubicPolarization (specialCubic : MvPolynomial CubeVertex K)
      (middleContrast a) (middleContrast b) (middleContrast c) =
      ∑ j ∈ a.val, momentWeight r k j a.val *
        cubicPolarization (specialCubic : MvPolynomial CubeVertex K)
          (middleContrast (single j)) (middleContrast b) (middleContrast c) := by
  have hab : a ≠ b := by intro he; subst b; exact ha hb
  rw [specialPolarization_ne a b c hab]
  have he : (∑ j ∈ a.val, momentWeight r k j a.val *
      cubicPolarization (specialCubic : MvPolynomial CubeVertex K)
        (middleContrast (single j)) (middleContrast b) (middleContrast c)) =
      ∑ j ∈ a.val, momentWeight r k j a.val *
        (if inSpecialSet {j} && inSpecialSet b.val && inSpecialSet c.val then -2 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjb : single j ≠ b := by
      intro he
      have hkj : k = j := by simpa [← he] using hb
      subst k
      exact ha hj
    rw [specialPolarization_ne (single j) b c hjb]
    rfl
  rw [he]
  cases hbsp : inSpecialSet b.val <;> cases hcsp : inSpecialSet c.val
  all_goals simp
  have hf : (∑ j ∈ a.val, if inSpecialSet {j} then -(momentWeight r k j a.val * 2) else (0 : K)) =
      -2 * ∑ j ∈ a.val, momentWeight r k j a.val * (if inSpecialSet {j} then (1 : K) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases hj : inSpecialSet {j} <;> simp
    ring
  rw [hf, special_moment_sum hr1 hr2 k a.val ha]
  cases hsp : inSpecialSet a.val <;> simp

private theorem endpoint_special_selected (v : CubeVertex) :
    (if inSpecialSet v then (endpointDirection v : K) else 0) = 0 := by
  fin_cases v <;> norm_num [inSpecialSet, endpointDirection, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

private theorem special_endpoint : directional endpointDirection
    (specialCubic : MvPolynomial CubeVertex K) = 0 := by
  apply squarefree_quadratic_ext (specialCubic_homogeneous.directional _)
    (by simp [HomogeneousSquarefreeOn])
  intro v w hvw
  rw [special_directional endpointDirection (by
      simp [sigma, endpointDirection, Pi.single_apply, Finset.sum_sub_distrib])
    (by simp [endpoint_special_selected]) v w hvw]
  simp [endpoint_special_selected]

private theorem special_weight_square {r : Fin 4 → K} (hr3 : r 3 = 1)
    (hr0 : r 0 ^ 2 = 1) (hr1 : r 1 ^ 2 = -1) (hr2 : r 2 = -r 1) (v : CubeVertex) :
    segreWeight r v ^ 2 = if inSpecialSet v then -1 else 1 := by
  fin_cases v <;> norm_num [segreWeight, inSpecialSet, hr3, hr2, mul_pow, hr0, hr1,
    show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,
    Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton]

private theorem special_layer_sum {r : Fin 4 → K} (hr3 : r 3 = 1) (hr2 : r 2 = -r 1)
    (a : Fin 5 → K) : (∑ v : CubeVertex, if inSpecialSet v then layerDirection r a v else 0) = 0 := by
  rw [cubeVertices_explicit]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [layerDirection, segreWeight, layerIndex, inSpecialSet, hr3, hr2,
    show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,
    Finset.sdiff_eq_filter, Finset.filter_insert, Finset.filter_singleton]

private theorem special_layer [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hr3 : r 3 = 1) (hr0 : r 0 ^ 2 = 1) (hr1 : r 1 ^ 2 = -1) (hr2 : r 2 = -r 1)
    (a : LayerHyperplane (layerTotals r)) (v w : CubeVertex) (hvw : v ≠ w) :
    (directional (layerDirection r a.val) (specialCubic : MvPolynomial CubeVertex K)).coeff
      (squarefreeExponent {v,w}) =
      ((1 / 2 : K) / segreWeight r v + (-1 / 2 : K) * segreWeight r v) * a.val (layerIndex v) +
      ((1 / 2 : K) / segreWeight r w + (-1 / 2 : K) * segreWeight r w) * a.val (layerIndex w) := by
  rw [special_directional _ ((sigma_layerDirection r a.val).trans a.property)
    (special_layer_sum hr3 hr2 a.val) v w hvw]
  have he (u : CubeVertex) :
      (1 / 2 : K) / segreWeight r u + (-1 / 2 : K) * segreWeight r u =
        if inSpecialSet u then -segreWeight r u else 0 := by
    have hg := special_weight_square hr3 hr0 hr1 hr2 u
    have hn := segreWeight_ne_zero hr u
    cases hu : inSpecialSet u <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hg ⊢ <;>
      grind only
  rw [he v, he w]
  cases hv : inSpecialSet v <;> cases hw : inSpecialSet w <;> simp [layerDirection]
  ring

private noncomputable def specialResidual [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hr0 : r 0 ^ 2 = 1) (hr1 : r 1 ^ 2 = -1) (hr2 : r 2 = -r 1) : CubicResidual r where
  poly := specialCubic
  homogeneous := specialCubic_homogeneous
  endpoint := special_endpoint
  kap := -1 / 2
  lam := fun _ ↦ 1 / 2
  replace := special_replace (hr 1) hr2
  layer := special_layer hr hr3 hr0 hr1 hr2

private theorem singleton_hessian_zero [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (T : EndpointCubicTensor r)
    (h01 : T.hessian (single 0) (single 1) = 0)
    (h12 : T.hessian (single 1) (single 2) = 0)
    (h23 : T.hessian (single 2) (single 3) = 0) (i j : Fin 4) :
    T.hessian (single i) (single j) = 0 := by
  rw [T.singleton_table hr i j, h01, h12, h23]
  fin_cases i <;> fin_cases j <;> rfl

private theorem CubicResidual.span [CharZero K] {r : Fin 4 → K} (S : CubicResidual r)
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) :
    ∃ t : K, S.poly = C t * specialCubic ∧
      (t = 0 ∨ r 0 ^ 2 = 1 ∧ r 1 ^ 2 = -1 ∧ r 2 = -r 1) := by
  obtain ⟨h01,h23,hcase⟩ := S.singleton_classification hr hr3
  rcases hcase with ht | ⟨ha,hb,hc⟩
  · have hz := S.eq_zero_of_singletons_zero hr hr3 (singleton_hessian_zero hr S.tensor h01 ht h23)
    exact ⟨0, by simpa using hz, Or.inl rfl⟩
  let t := S.tensor.hessian (single 1) (single 2)
  let U := specialResidual hr hr3 ha hb hc
  let W := S.sub_scaled U t
  have he (i j : Fin 4) : W.tensor.hessian (single i) (single j) =
      S.tensor.hessian (single i) (single j) -
        t * cubicTensor (specialCubic : MvPolynomial CubeVertex K) ∅ {i} {j} := by
    exact cubicTensor_sub_C_mul S.poly specialCubic t ∅ {i} {j}
  have hw01 : W.tensor.hessian (single 0) (single 1) = 0 := by
    rw [he]
    norm_num [specialHessian, inSpecialSet, single, specialTensor, h01]
    exact h01
  have hw12 : W.tensor.hessian (single 1) (single 2) = 0 := by
    rw [he]
    norm_num [specialHessian, inSpecialSet, single, specialTensor, t]
  have hw23 : W.tensor.hessian (single 2) (single 3) = 0 := by
    rw [he]
    norm_num [specialHessian, inSpecialSet, single, specialTensor, h23]
    exact h23
  have hz := W.eq_zero_of_singletons_zero hr hr3 (singleton_hessian_zero hr W.tensor hw01 hw12 hw23)
  exact ⟨t, sub_eq_zero.mp hz, Or.inr ⟨ha,hb,hc⟩⟩

private theorem cubic_lower_span [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1) (hQuad : QuadraticKernelClassification r)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ c t : K, F = C c * esymm CubeVertex K 3 + C t * specialCubic ∧
      (t = 0 ∨ r 0 ^ 2 = 1 ∧ r 1 ^ 2 = -1 ∧ r 2 = -r 1) := by
  obtain ⟨kap,lam,hD,hcoeff⟩ := cubic_endpoint_residual hr hQuad h
  let S : CubicResidual r :=
    { poly := F - C kap * esymm CubeVertex K 3
      homogeneous := h.lower.sub ((homogeneousSquarefreeOn_esymm 3).C_mul kap)
      endpoint := hD
      kap := kap
      lam := lam
      replace := residual_replace hr h kap hD
      layer := hcoeff }
  obtain ⟨t,ht,hcase⟩ := S.span hr hr3
  refine ⟨kap,t,?_,hcase⟩
  change F - C kap * esymm CubeVertex K 3 = C t * specialCubic at ht
  linear_combination ht

private theorem inSpecialSet_compl (v : CubeVertex) : inSpecialSet vᶜ = inSpecialSet v := by
  fin_cases v <;> decide

private theorem special_rename : rename (compl : CubeVertex → CubeVertex)
    (specialCubic : MvPolynomial CubeVertex K) = specialCubic := by
  have hp := specialCubic_homogeneous (K := K) |>.rename_equiv cubeAntipode
  calc
    _ = ∑ S ∈ (univ : Finset CubeVertex).powersetCard 3,
      monomial (squarefreeExponent S) ((rename compl (specialCubic : MvPolynomial CubeVertex K)).coeff
        (squarefreeExponent S)) := hp
    _ = specialCubic := by
      conv_rhs => rw [specialCubic_homogeneous (K := K)]
      apply Finset.sum_congr rfl
      intro S hS
      apply congrArg (monomial (squarefreeExponent S))
      have hc : (S.image compl).image compl = S := by ext v; simp
      have he := coeff_rename_mapDomain (compl : CubeVertex → CubeVertex) cubeAntipode.injective
        (specialCubic : MvPolynomial CubeVertex K) (squarefreeExponent (S.image compl))
      rw [mapDomain_squarefreeExponent (compl : CubeVertex → CubeVertex) compl_injective, hc] at he
      rw [he, specialCubic_coeff _ (by simpa [Finset.card_image_of_injective _ (show Function.Injective (compl : CubeVertex → CubeVertex) from compl_injective)]
        using (Finset.mem_powersetCard.mp hS).2),
        specialCubic_coeff _ (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.filter_image]
      simp only [inSpecialSet_compl]
      rw [Finset.card_image_of_injective _ (show Function.Injective (compl : CubeVertex → CubeVertex) from compl_injective)]

private theorem eval_squarefree {V : Type*} [DecidableEq V] (x : V → K) (S : Finset V) (c : K) :
    eval x (monomial (squarefreeExponent S) c) = c * ∏ u ∈ S, x u := by
  rw [squarefreeExponent, monomial_sum_index]
  simp [eval_monomial]

private theorem eval_on_support {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {P : MvPolynomial V K}
    (hP : HomogeneousSquarefreeOn d P) (x : V → K) (A : Finset V)
    (hx : ∀ u, u ∉ A → x u = 0) :
    eval x P = ∑ S ∈ A.powersetCard d, P.coeff (squarefreeExponent S) * ∏ u ∈ S, x u := by
  conv_lhs => rw [hP]
  simp only [map_sum, eval_squarefree]
  symm
  apply Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ A))
  intro S hS hSA
  have hn : ¬ S ⊆ A := fun h ↦ hSA (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp hS).2⟩)
  obtain ⟨u, hu, hua⟩ := Finset.not_subset.mp hn
  rw [Finset.prod_eq_zero hu (hx u hua), mul_zero]

private theorem slicePolynomial_coeff (k : Fin 4) (P : MvPolynomial CubeVertex K)
    (S : Finset (Bool × SliceVertex)) :
    (slicePolynomial k P).coeff (squarefreeExponent S) =
      P.coeff (squarefreeExponent (S.image (cubeVertex k))) := by
  let e := cubeVertexEquiv k
  have he := coeff_rename_mapDomain e.symm e.symm.injective P
    (squarefreeExponent (S.image e))
  rw [mapDomain_squarefreeExponent e.symm e.symm.injective] at he
  have hi : (S.image e).image e.symm = S := by
    rw [Finset.image_image, e.symm_comp_self, Finset.image_id]
  rw [hi] at he
  exact he

private theorem specialSliceCoeff (S : Finset (Bool × SliceVertex)) (hS : S.card = 3) :
    (slicePolynomial 2 (specialCubic : MvPolynomial CubeVertex K)).coeff (squarefreeExponent S) =
      if 2 ≤ (S.filter (fun p ↦ inSpecialSet (cubeVertex 2 p) = true)).card then 1 else 0 := by
  have hi := (cubeVertex_bijective 2).injective
  rw [slicePolynomial_coeff, specialCubic_coeff _ (by rw [Finset.card_image_of_injective _ hi]; exact hS),
    Finset.filter_image, Finset.card_image_of_injective _ hi]

private theorem completed_empty (s : K) (t : Fin 3 → K) :
    momentRightInverse s t ∅ = s - ∑ j, t j := by
  simp [momentRightInverse, sliceUnit]

private theorem completed_single (s : K) (t : Fin 3 → K) (j : Fin 3) :
    momentRightInverse s t {j} = t j := by
  simp [momentRightInverse, sliceUnit, Pi.single_apply]

private def e2four (a b c d : K) := a*b + a*c + a*d + b*c + b*d + c*d
private def e3four (a b c d : K) := a*b*c + a*b*d + a*c*d + b*c*d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem eval_special_completed (s q : K) (t u : Fin 3 → K) :
    eval (cubeConcatenate 2 (momentRightInverse s t) (momentRightInverse q u))
      (specialCubic : MvPolynomial CubeVertex K) =
      e3four (t 1) (q - ∑ j, u j) (u 0) (u 2) +
        e2four (t 1) (q - ∑ j, u j) (u 0) (u 2) * (s - t 1 + u 1) := by
  rw [← eval_slicePolynomial]
  let A : Finset (Bool × SliceVertex) :=
    {(false,∅),(false,{0}),(false,{1}),(false,{2}),
      (true,∅),(true,{0}),(true,{1}),(true,{2})}
  have hp : HomogeneousSquarefreeOn 3 (slicePolynomial 2 (specialCubic : MvPolynomial CubeVertex K)) :=
    specialCubic_homogeneous.rename_equiv (cubeVertexEquiv 2).symm
  rw [eval_on_support hp
    (concatenate (momentRightInverse s t) (momentRightInverse q u)) A (by
      rintro ⟨b,v⟩ hv
      cases b <;> rcases sliceVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [A] at hv
      all_goals norm_num [concatenate, momentRightInverse, sliceUnit, Pi.single_apply,
          Fin.sum_univ_succ, Finset.ext_iff, Fin.forall_fin_succ])]
  have he : (∑ S ∈ A.powersetCard 3,
      (slicePolynomial 2 (specialCubic : MvPolynomial CubeVertex K)).coeff (squarefreeExponent S) *
        ∏ v ∈ S, concatenate (momentRightInverse s t) (momentRightInverse q u) v) =
      ∑ S ∈ A.powersetCard 3, if 2 ≤ (S.filter (fun p ↦ inSpecialSet (cubeVertex 2 p) = true)).card then
        ∏ v ∈ S, concatenate (momentRightInverse s t) (momentRightInverse q u) v else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [specialSliceCoeff S (Finset.mem_powersetCard.mp hS).2]
    split_ifs <;> simp
  rw [he, ← Finset.sum_filter]
  -- The 28 triples containing at least two selected coordinates.
  let E : Finset (Finset (Bool × SliceVertex)) :=
    Finset.cons {(false,∅),(false,{1}),(true,∅)} (
      Finset.cons {(false,∅),(false,{1}),(true,{0})} (
      Finset.cons {(false,∅),(false,{1}),(true,{2})} (
      Finset.cons {(false,∅),(true,∅),(true,{0})} (
      Finset.cons {(false,∅),(true,∅),(true,{2})} (
      Finset.cons {(false,∅),(true,{0}),(true,{2})} (
      Finset.cons {(false,{0}),(false,{1}),(true,∅)} (
      Finset.cons {(false,{0}),(false,{1}),(true,{0})} (
      Finset.cons {(false,{0}),(false,{1}),(true,{2})} (
      Finset.cons {(false,{0}),(true,∅),(true,{0})} (
      Finset.cons {(false,{0}),(true,∅),(true,{2})} (
      Finset.cons {(false,{0}),(true,{0}),(true,{2})} (
      Finset.cons {(false,{1}),(false,{2}),(true,∅)} (
      Finset.cons {(false,{1}),(false,{2}),(true,{0})} (
      Finset.cons {(false,{1}),(false,{2}),(true,{2})} (
      Finset.cons {(false,{1}),(true,∅),(true,{0})} (
      Finset.cons {(false,{1}),(true,∅),(true,{1})} (
      Finset.cons {(false,{1}),(true,∅),(true,{2})} (
      Finset.cons {(false,{1}),(true,{0}),(true,{1})} (
      Finset.cons {(false,{1}),(true,{0}),(true,{2})} (
      Finset.cons {(false,{1}),(true,{1}),(true,{2})} (
      Finset.cons {(false,{2}),(true,∅),(true,{0})} (
      Finset.cons {(false,{2}),(true,∅),(true,{2})} (
      Finset.cons {(false,{2}),(true,{0}),(true,{2})} (
      Finset.cons {(true,∅),(true,{0}),(true,{1})} (
      Finset.cons {(true,∅),(true,{0}),(true,{2})} (
      Finset.cons {(true,∅),(true,{1}),(true,{2})} (
      Finset.cons {(true,{0}),(true,{1}),(true,{2})} ((∅ : Finset (Finset (Bool × SliceVertex)))) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have hE : (A.powersetCard 3).filter
      (fun S ↦ 2 ≤ (S.filter (fun p ↦ inSpecialSet (cubeVertex 2 p) = true)).card) = E := by decide
  rw [hE]
  simp only [E, Finset.sum_cons, Finset.sum_empty]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton]
  norm_num [concatenate, completed_empty, completed_single, Fin.sum_univ_succ]
  unfold e2four e3four
  ring

private def exceptionA : Slice K := sliceUnit {0}
private def exceptionB : Slice K := sliceUnit {1} - fun v ↦ 2 * sliceUnit ∅ v
private def exceptionC : Slice K := sliceUnit {2} - fun v ↦ 2 * sliceUnit ∅ v

private theorem exception_completed {r : Fin 4 → K} (hr1 : r 1 ≠ 0)
    (hr3 : r 3 = 1) (hb : r 1 ^ 2 = -1) (hr2 : r 2 = -r 1) :
    completeD r 2 exceptionA exceptionB exceptionC =
      momentRightInverse 1 ![1, 1, -r 1] := by
  unfold completeD
  congr 1
  · simp [exceptionA]
  funext j
  fin_cases j <;>
    norm_num [exceptionA, exceptionB, exceptionC, moment_sub, moment_scale,
      momentP, momentQ, neighbor, stepToward, sliceVertex, Fin.succAbove, Fin.succAboveEmb, hr2, hr3] <;> grind only

private theorem exception_units :
    (exceptionA : Slice K) = momentRightInverse 1 ![1,0,0] ∧
    (exceptionB : Slice K) = momentRightInverse (-1) ![0,1,0] ∧
    (exceptionC : Slice K) = momentRightInverse (-1) ![0,0,1] := by
  refine ⟨?_,?_,?_⟩ <;> funext v <;>
    simp [exceptionA, exceptionB, exceptionC, momentRightInverse, Fin.sum_univ_succ] <;> ring

private theorem exception_cube_sum :
    (∑ v, (exceptionB v : K) ^ 3) = ∑ v, (exceptionC v : K) ^ 3 := by
  rw [sliceVertices_explicit]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [exceptionB, exceptionC, sliceUnit, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

private theorem e3_equal_of_cube_sum [CharZero K] {r : Fin 4 → K} {k : Fin 4}
    {A B C D : Slice K} (hc : CompatibleSlices r k A B C D)
    (h3 : (∑ v, B v ^ 3) = ∑ v, C v ^ 3) :
    eval (cubeConcatenate k A B) (esymm CubeVertex K 3) -
      eval (cubeConcatenate k A C) (esymm CubeVertex K 3) = 0 ∧
    eval (cubeConcatenate k B D) (esymm CubeVertex K 3) -
      eval (cubeConcatenate k C D) (esymm CubeVertex K 3) = 0 := by
  have hBD : sigma B + sigma D = 0 := by linear_combination hc.sumAB - hc.sumAD
  have hCD : sigma C + sigma D = 0 := by linear_combination hc.sumAC - hc.sumAD
  have eAB := three_eval_e3 (cubeConcatenate k A B) (by rw [sigma_cubeConcatenate]; exact hc.sumAB)
  have eAC := three_eval_e3 (cubeConcatenate k A C) (by rw [sigma_cubeConcatenate]; exact hc.sumAC)
  have eBD := three_eval_e3 (cubeConcatenate k B D) (by rw [sigma_cubeConcatenate]; exact hBD)
  have eCD := three_eval_e3 (cubeConcatenate k C D) (by rw [sigma_cubeConcatenate]; exact hCD)
  simp only [sum_cubeConcatenate_pow, h3] at eAB eAC eBD eCD
  constructor
  · linear_combination (1 / 3 : K) * (eAB - eAC)
  · linear_combination (1 / 3 : K) * (eBD - eCD)

private theorem cubic_exception_test [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hex : r 0 ^ 2 = 1 ∧ r 1 ^ 2 = -1 ∧ r 2 = -r 1)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G)
    {cLo tLo cUp tUp : K}
    (hF : F = C cLo * esymm CubeVertex K 3 + C tLo * specialCubic)
    (hG : G = C cUp * esymm CubeVertex K 3 + C tUp * specialCubic) : tLo = 0 := by
  let D := completeD r 2 exceptionA exceptionB exceptionC
  have hc : CompatibleSlices r 2 exceptionA exceptionB exceptionC D :=
    completeD_compatible hr 2 exceptionA exceptionB exceptionC
      (by norm_num [exceptionA, exceptionB, sigma_sub, sigma_scale])
      (by norm_num [exceptionA, exceptionC, sigma_sub, sigma_scale])
  have hD : D = momentRightInverse 1 ![1,1,-r 1] :=
    exception_completed (hr 1) hr3 hex.2.1 hex.2.2
  obtain ⟨hA,hB,hC⟩ := exception_units (K := K)
  have hSlo : eval (cubeConcatenate 2 exceptionA exceptionB) (specialCubic : MvPolynomial CubeVertex K) -
      eval (cubeConcatenate 2 exceptionA exceptionC) specialCubic = 2 := by
    rw [hA,hB,hC,eval_special_completed,eval_special_completed]
    norm_num [e2four,e3four,Fin.sum_univ_succ]
  have hSup : eval (cubeConcatenate 2 exceptionB D) (specialCubic : MvPolynomial CubeVertex K) -
      eval (cubeConcatenate 2 exceptionC D) specialCubic = 0 := by
    rw [hD,hB,hC,eval_special_completed,eval_special_completed]
    norm_num [e2four,e3four,Fin.sum_univ_succ]
    ring
  have hE := e3_equal_of_cube_sum hc (exception_cube_sum (K := K))
  have he := h.equation 2 exceptionA exceptionB exceptionC D hc
  rw [hF,hG] at he
  simp only [Nat.reduceSub, map_add, map_mul, eval_C] at he
  linear_combination (1 / 2 : K) *
    (he - cLo * hE.1 - tLo * hSlo + r 2 ^ 2 * cUp * hE.2 + r 2 ^ 2 * tUp * hSup)

private theorem rename_cubic_span (c t : K) :
    rename (compl : CubeVertex → CubeVertex)
      (C c * esymm CubeVertex K 3 + C t * specialCubic) =
      C c * esymm CubeVertex K 3 + C t * specialCubic := by
  simp only [map_add, map_mul, rename_C, special_rename,
    show rename (compl : CubeVertex → CubeVertex) (esymm CubeVertex K 3) =
      esymm CubeVertex K 3 from rename_esymm CubeVertex K 3 cubeAntipode]

/-- Direct symbolic classification of a normalized cubic pair, over every characteristic-zero field. -/
theorem offdiag_cubic_eq_e3 [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hQuad : QuadraticKernelClassification r)
    (hQuadInv : QuadraticKernelClassification (fun i ↦ (r i)⁻¹))
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ c : K, F = C c * esymm CubeVertex K 3 ∧ G = C c * esymm CubeVertex K 3 ∧
      ∀ i : Fin 4, (r i ^ 2 - 1) * c = 0 := by
  obtain ⟨cLo,tLo,hF,hLo⟩ := cubic_lower_span hr hr3 hQuad h
  have hrI : ∀ i, (r i)⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (hr i)
  have hrI3 : (r 3)⁻¹ = 1 := by simp [hr3]
  obtain ⟨cUp,tUp,hG,hUp⟩ := cubic_lower_span hrI hrI3 hQuadInv (h.antipodal hr)
  have hG' : G = C cUp * esymm CubeVertex K 3 + C tUp * specialCubic := by
    have he := congrArg (rename (compl : CubeVertex → CubeVertex)) hG
    have hi : (compl : CubeVertex → CubeVertex) ∘ compl = id := by funext v; exact compl_compl v
    rw [rename_rename, hi, rename_id_apply, rename_cubic_span] at he
    exact he
  have htLo : tLo = 0 := by
    rcases hLo with hz | hex
    · exact hz
    · exact cubic_exception_test hr hr3 hex h hF hG'
  have htUp : tUp = 0 := by
    rcases hUp with hz | hex
    · exact hz
    · have hAF : rename (compl : CubeVertex → CubeVertex) F =
          C cLo * esymm CubeVertex K 3 + C tLo * specialCubic := by
        rw [hF, rename_cubic_span]
      exact cubic_exception_test hrI hrI3 hex (h.antipodal hr) hG hAF
  have hFE : F = C cLo * esymm CubeVertex K 3 := by simpa [htLo] using hF
  have hGE : G = C cUp * esymm CubeVertex K 3 := by simpa [htUp] using hG'
  have hk : NormalizedPairKernel r 3 (C cLo * esymm CubeVertex K 3)
      (C cUp * esymm CubeVertex K 3) := by simpa only [← hFE, ← hGE] using h
  obtain ⟨heq,hscalar⟩ := elementary_cubic_pair_scalars hr hr3 cLo cUp hk
  exact ⟨cUp, heq ▸ hFE, hGE, hscalar⟩

theorem offdiag_cubic_lo_eq_e3 [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hQuad : QuadraticKernelClassification r)
    (hQuadInv : QuadraticKernelClassification (fun i ↦ (r i)⁻¹))
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ c : K, F = C c * esymm CubeVertex K 3 := by
  obtain ⟨c,hF,_⟩ := offdiag_cubic_eq_e3 hr hr3 hQuad hQuadInv h; exact ⟨c,hF⟩

end IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

end
