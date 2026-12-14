module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1LayeredFinish

import Mathlib.Tactic
import Mathlib.Algebra.CharZero.Infinite

/-!
# All-degree vanishing of the normalized pair kernel

Astra 6.3, §4.6, including the diagonal. Middle coefficient extraction
implements the endpoint decomposition: first kill the endpoint derivative,
then the remaining middle form, using Step D in both cases. A duplicated
third tangent slot supplies replacement for the endpoint derivative.
Antipodal reversal and degree induction complete the argument.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

open Finset MvPolynomial

variable {K : Type*} [Field K]

/-- Coordinate and tangent coordinate vectors. -/
def coord {V : Type*} [DecidableEq V] (v : V) : V → K := Pi.single v 1

def contrast {V : Type*} [DecidableEq V] (o v : V) : V → K := coord v - coord o

@[simp] theorem directional_coord {V : Type*} [DecidableEq V] (v : V) :
    directional (coord v : V → K) = pderiv v := by
  ext x
  simp [directional, coord, pderiv_X, Pi.single_apply]

theorem directional_contrast {V : Type*} [DecidableEq V] (o v : V) :
    directional (contrast o v : V → K) = pderiv v - pderiv o :=
  by simpa only [contrast, directional_coord] using
    (directional_sub_direction (coord v : V → K) (coord o))

/-- The unnormalized coordinate polarization, on any finite variable set. -/
noncomputable def coordTensor {V : Type*} [DecidableEq V]
    (F : MvPolynomial V K) (l : List V) : K :=
  if l.Nodup then F.coeff (squarefreeExponent l.toFinset) else 0

@[simp] theorem coordTensor_cons {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F)
    (a : V) (l : List V) :
    coordTensor (pderiv a F) l = coordTensor F (a :: l) := by
  by_cases hl : l.Nodup
  · simp only [coordTensor, hl, ↓reduceIte, List.nodup_cons, List.mem_toFinset,
      hF.coeff_pderiv]
    by_cases ha : a ∈ l <;> simp [ha]
  · simp [coordTensor, hl]

theorem eval_iterated_coord {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (l : List V) :
    eval (0 : V → K) (iteratedDirectional (l.map coord) F) = coordTensor F l := by
  induction l generalizing d F with
  | nil => simp [iteratedDirectional, coordTensor, squarefreeExponent, eval_zero, constantCoeff]
  | cons a l ih =>
    have hc : ∀ ws : List (V → K), ∀ P : MvPolynomial V K,
        directional (coord a) (iteratedDirectional ws P) =
          iteratedDirectional ws (directional (coord a) P) := by
      intro ws P
      induction ws with
      | nil => rfl
      | cons w ws hw => simp only [iteratedDirectional, directional_comm (coord a) w, hw]
    rw [List.map_cons, iteratedDirectional, hc]
    simpa only [directional_coord, coordTensor_cons hF] using ih (hF.directional (coord a))

/-- Squarefree forms have zero second coordinate derivatives. -/
theorem HomogeneousSquarefreeOn.pderiv_twice {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (a : V) :
    pderiv a (pderiv a F) = 0 := by
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  rw [hF.coeff_zero_of_repeated _ a (by simp)]
  simp

/-- Commuting a derivative through any finite polarization. -/
theorem iterated_comm {V : Type*} (w : V → K) (ws : List (V → K))
    (F : MvPolynomial V K) :
    directional w (iteratedDirectional ws F) = iteratedDirectional ws (directional w F) := by
  induction ws with
  | nil => rfl
  | cons u ws ih => simp only [iteratedDirectional, directional_comm w u, ih]

theorem iterated_perm {V : Type*} {ws us : List (V → K)} (h : ws.Perm us)
    (F : MvPolynomial V K) : iteratedDirectional ws F = iteratedDirectional us F := by
  induction h with
  | nil => rfl
  | cons w h ih => exact congrArg (directional w) ih
  | swap w u ws => exact directional_comm _ _ _
  | trans h h' ih ih' => exact ih.trans ih'

@[simp] theorem iterated_zero {V : Type*} (ws : List (V → K)) :
    iteratedDirectional ws (0 : MvPolynomial V K) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [iteratedDirectional, ih]

@[simp] theorem iterated_C_mul {V : Type*} (ws : List (V → K))
    (a : K) (F : MvPolynomial V K) :
    iteratedDirectional ws (C a * F) = C a * iteratedDirectional ws F := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [iteratedDirectional, ih]

/-- Endpoint-independent forms see tangent coordinates as ordinary coordinates. -/
theorem iterated_contrast_eq {V : Type*} [DecidableEq V] (o : V)
    {F : MvPolynomial V K} (h : pderiv o F = 0) (l : List V) :
    iteratedDirectional (l.map (contrast o)) F = iteratedDirectional (l.map coord) F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, iteratedDirectional, iteratedDirectional, ih,
      directional_contrast]
    have hz : pderiv o (iteratedDirectional (l.map coord) F) = 0 := by
      rw [← directional_coord, iterated_comm, directional_coord, h, iterated_zero]
    simp [hz]

/-- Duplicating a third slot recovers the endpoint polarization with factor −2. -/
theorem duplicated_contrast {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F)
    (o u : V) (l : List V) :
    eval (0 : V → K) (iteratedDirectional ((contrast o u) :: (contrast o u) ::
      l.map (contrast o)) F) = -2 * coordTensor F (o :: u :: l) := by
  have hdup : directional (contrast o u) (directional (contrast o u) F) =
      C (-2 : K) * pderiv u (pderiv o F) := by
    simp only [directional_contrast, sub_apply, map_sub,
      hF.pderiv_twice, pderiv_comm u o F, map_neg, map_ofNat]
    ring
  have hp : pderiv o (pderiv u (pderiv o F)) = 0 := by
    rw [pderiv_comm o u, hF.pderiv_twice, map_zero]
  rw [iteratedDirectional, iteratedDirectional, iterated_comm, iterated_comm, hdup,
    iterated_C_mul, iterated_contrast_eq o hp, map_mul, eval_C]
  have h1 : HomogeneousSquarefreeOn (d - 1) (pderiv o F) := by
    simpa only [directional_coord] using hF.directional (coord o)
  have h2 : HomogeneousSquarefreeOn (d - 1 - 1) (pderiv u (pderiv o F)) := by
    simpa only [directional_coord] using h1.directional (coord u)
  rw [eval_iterated_coord h2, coordTensor_cons h1, coordTensor_cons hF]

@[simp] theorem middle_ne_bottom (a : Middle) : a.val ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp a.property.1

@[simp] theorem middle_ne_top (a : Middle) : a.val ≠ Finset.univ := by
  intro h
  have := a.property.2
  simp [h] at this

/-- Directional differentiation commutes with renaming variables. -/
theorem highDeg_directional_rename {V W : Type*} (f : V → W) (w : W → K)
    (F : MvPolynomial V K) :
    directional w (rename f F) = rename f (directional (w ∘ f) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F v hF => simp [hF]

theorem iterated_rename {V W : Type*} (f : V → W) (ws : List (W → K))
    (F : MvPolynomial V K) :
    iteratedDirectional ws (rename f F) =
      rename f (iteratedDirectional (ws.map (fun w ↦ w ∘ f)) F) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [iteratedDirectional, ih, highDeg_directional_rename]

@[simp] theorem sigma_contrast {V : Type*} [Fintype V] [DecidableEq V] (o v : V) :
    sigma (contrast o v : V → K) = 0 := by
  simp [contrast, coord, sigma, Pi.single_apply]

theorem sigma_pullback (k : Fin 4) (w : CubeVertex → K) :
    sigma (w ∘ cubeVertex k) = sigma w := by
  exact (cubeVertexEquiv k).sum_comp w

/-- Global form of the iterated mixed identity. -/
theorem mixed_global [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (k : Fin 4) (v : SliceVertex) (q : Slice K) (hq : sigma q = 0)
    (ws : List (CubeVertex → K)) (hws : ∀ w ∈ ws, sigma w = 0) :
    eval (0 : CubeVertex → K) (iteratedDirectional ws
      (directional (cubeConcatenate k 0 q)
        (directional (cubeConcatenate k (momentResidual r k v) 0) F))) = 0 := by
  have hz := mixed_replacement_iterated_zero hr (h.slice_equation k) q hq v
    (ws.map (fun w ↦ w ∘ cubeVertex k)) (by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [sigma_pullback]
      exact hws u hu) 0 (by simp [sigma])
  have hp (U V : Slice K) :
      concatenate U V ∘ (cubeVertexEquiv k).symm = cubeConcatenate k U V := rfl
  simpa only [slicePolynomial, highDeg_directional_rename, iterated_rename, hp,
    eval_rename, List.map_map, Function.comp_assoc, ← cubeVertexEquiv_apply, Equiv.apply_symm_apply,
    Function.comp_def, Pi.zero_apply, Pi.zero_def,
    show (fun x : CubeVertex → K ↦ fun y ↦ x y) = id from rfl, List.map_id] using hz

theorem cubeConcatenate_contrast (k : Fin 4) (b : Bool) (v w : SliceVertex) :
    cubeConcatenate k (if b then (0 : Slice K) else contrast v w) (if b then contrast v w else 0) =
      contrast (cubeVertex k (b, v)) (cubeVertex k (b, w)) := by
  funext x
  obtain ⟨⟨c, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective x
  rw [cubeVertexEquiv_apply, cubeConcatenate_vertex]
  have hi := (cubeVertexEquiv k).injective
  have he (p q : Bool × SliceVertex) : cubeVertex k p = cubeVertex k q ↔ p = q :=
    hi.eq_iff
  cases b <;> cases c <;>
    simp [concatenate, contrast, coord, Pi.single_apply, he, eq_comm]

@[simp] theorem cubeVertex_bottom (k : Fin 4) : cubeVertex k (false, ∅) = ∅ := by
  simp [cubeVertex, sliceVertex]

@[simp] theorem cubeVertex_top (k : Fin 4) :
    cubeVertex k (true, Finset.univ) = Finset.univ := by
  fin_cases k <;> decide

@[simp] theorem cubeVertex_single (k : Fin 4) (j : Fin 3) :
    cubeVertex k (false, {j}) = {k.succAbove j} := by
  simp [cubeVertex, sliceVertex]

/-- The residual direction in global coordinates. -/
theorem directional_global_residual (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) :
    directional (cubeConcatenate k (momentResidual r k v) 0) =
      directional (contrast ∅ (sliceVertex k v)) -
        ∑ j ∈ v, momentWeight r k (k.succAbove j) (sliceVertex k v) •
          directional (contrast ∅ {k.succAbove j}) := by
  apply MvPolynomial.derivation_ext
  intro x
  obtain ⟨⟨b, a⟩, rfl⟩ := (cubeVertexEquiv k).surjective x
  rw [cubeVertexEquiv_apply]
  have he (p q : Bool × SliceVertex) : cubeVertex k p = cubeVertex k q ↔ p = q :=
    (cubeVertexEquiv k).injective.eq_iff
  have hc (w : SliceVertex) :
      contrast (∅ : CubeVertex) (sliceVertex k w) (cubeVertex k (b, a)) =
      concatenate (contrast (K := K) ∅ w) 0 (b, a) := by
    have hh := congrFun (cubeConcatenate_contrast (K := K) k false ∅ w)
      (cubeVertex k (b, a))
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    rw [cubeConcatenate_vertex, cubeVertex_bottom] at hh
    exact hh.symm
  simp only [directional_X, sub_apply, _root_.sum_apply, _root_.smul_apply,
    cubeConcatenate_vertex, Algebra.smul_def, hc]
  have hcj (j : Fin 3) :
      contrast (∅ : CubeVertex) {k.succAbove j} (cubeVertex k (b, a)) =
      concatenate (contrast (K := K) ∅ {j}) 0 (b, a) := by
    simpa [sliceVertex] using hc {j}
  simp only [hcj]
  cases b <;> simp [momentResidual, sliceContrast, sliceUnit, contrast, coord, concatenate,
    map_sub, map_sum]

@[simp] theorem iterated_sub {V : Type*} (ws : List (V → K))
    (F G : MvPolynomial V K) :
    iteratedDirectional ws (F - G) = iteratedDirectional ws F - iteratedDirectional ws G := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [iteratedDirectional, ih]

@[simp] theorem iterated_sum {V I : Type*} (ws : List (V → K))
    (s : Finset I) (F : I → MvPolynomial V K) :
    iteratedDirectional ws (∑ i ∈ s, F i) = ∑ i ∈ s, iteratedDirectional ws (F i) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [iteratedDirectional, ih]

noncomputable def tangentTensor (F : MvPolynomial CubeVertex K) (l : List CubeVertex) : K :=
  eval (0 : CubeVertex → K) (iteratedDirectional (l.map (contrast ∅)) F)

theorem tangentTensor_perm (F : MvPolynomial CubeVertex K) {l l' : List CubeVertex}
    (h : l.Perm l') : tangentTensor F l = tangentTensor F l' :=
  congrArg (eval 0) (iterated_perm (h.map _) F)

theorem endpoint_contrast_eq {F : MvPolynomial CubeVertex K}
    (h : directional endpointDirection F = 0) (v : CubeVertex) :
    directional (contrast Finset.univ v) F = directional (contrast ∅ v) F := by
  rw [directional_endpoint, sub_eq_zero] at h
  simp only [directional_contrast, sub_apply, h]

/-- Replacement in arbitrary tangent tensor slots. -/
theorem tangent_replacement_slice [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (hend : directional endpointDirection F = 0) (k : Fin 4) (v w : SliceVertex)
    (tail : List CubeVertex) :
    tangentTensor F (sliceVertex k v :: cubeVertex k (true, w) :: tail) =
      ∑ j ∈ v, momentWeight r k (k.succAbove j) (sliceVertex k v) *
        tangentTensor F ({k.succAbove j} :: cubeVertex k (true, w) :: tail) := by
  have hz := mixed_global hr h k v (contrast Finset.univ w) (sigma_contrast _ _)
    (tail.map (contrast ∅)) (by
      intro u hu
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      exact sigma_contrast _ _)
  have hq : cubeConcatenate k 0 (contrast Finset.univ w : Slice K) =
      contrast Finset.univ (cubeVertex k (true, w)) := by
    simpa only [Bool.true_eq, ↓reduceIte, cubeVertex_top] using
      cubeConcatenate_contrast (K := K) k true Finset.univ w
  rw [hq, directional_comm, endpoint_contrast_eq hend,
    directional_global_residual] at hz
  simp only [sub_apply, _root_.sum_apply, _root_.smul_apply, Algebra.smul_def, algebraMap_eq,
    iterated_sub, iterated_sum, iterated_C_mul, map_sub, map_sum, map_mul, eval_C,
    sub_eq_zero] at hz
  simpa only [tangentTensor, List.map_cons, iteratedDirectional,
    iterated_comm] using hz

@[simp] theorem notMem_sliceVertex (k : Fin 4) (v : SliceVertex) : k ∉ sliceVertex k v := by
  simp [sliceVertex, Finset.mem_map, Fin.succAbove_ne]

theorem sliceVertex_exists (k : Fin 4) (a : CubeVertex) (ha : k ∉ a) :
    ∃ v : SliceVertex, sliceVertex k v = a := by
  obtain ⟨⟨b, v⟩, he⟩ := (cubeVertexEquiv k).surjective a
  cases b
  · exact ⟨v, he⟩
  · have : k ∈ a := by rw [← he]; simp [cubeVertexEquiv_apply, cubeVertex]
    exact (ha this).elim

theorem upper_sliceVertex_exists (k : Fin 4) (a : CubeVertex) (ha : k ∈ a) :
    ∃ v : SliceVertex, cubeVertex k (true, v) = a := by
  obtain ⟨⟨b, v⟩, he⟩ := (cubeVertexEquiv k).surjective a
  cases b
  · have : k ∉ a := by rw [← he]; exact notMem_sliceVertex k v
    exact (this ha).elim
  · exact ⟨v, he⟩

theorem tangent_replacement [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (hend : directional endpointDirection F = 0) (a b : CubeVertex)
    (k : Fin 4) (hb : k ∈ b) (ha : k ∉ a) (tail : List CubeVertex) :
    tangentTensor F (a :: b :: tail) = ∑ j ∈ a, momentWeight r k j a *
      tangentTensor F ({j} :: b :: tail) := by
  obtain ⟨v, rfl⟩ := sliceVertex_exists k a ha
  obtain ⟨w, rfl⟩ := upper_sliceVertex_exists k b hb
  simpa only [sliceVertex, Finset.sum_map, Fin.coe_succAboveEmb] using
    tangent_replacement_slice hr h hend k v w tail

theorem coordTensor_perm {V : Type*} [DecidableEq V] (F : MvPolynomial V K)
    {l l' : List V} (h : l.Perm l') : coordTensor F l = coordTensor F l' := by
  simp only [coordTensor, h.nodup_iff, List.toFinset_eq_of_perm _ _ h]

theorem tangentTensor_duplicate {d : ℕ} {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn d F) (a b c : CubeVertex) (tail : List CubeVertex) :
    tangentTensor F (a :: b :: c :: c :: tail) =
      -2 * coordTensor (pderiv ∅ F) (a :: b :: c :: tail) := by
  have hp : (a :: b :: c :: c :: tail).Perm (c :: c :: a :: b :: tail) := by
    exact (List.perm_append_comm (l₁ := [a, b]) (l₂ := [c, c])).append_right tail
  rw [tangentTensor_perm F hp]
  rw [tangentTensor, List.map_cons, List.map_cons, duplicated_contrast hF,
    coordTensor_cons hF]
  congr 1
  exact coordTensor_perm F (List.Perm.cons _ (by
    simpa using (List.perm_append_comm (l₁ := [c]) (l₂ := [a, b])).append_right tail))

theorem HomogeneousSquarefreeOn.pderiv {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (a : V) :
    HomogeneousSquarefreeOn (d - 1) (pderiv a F) := by
  simpa only [directional_coord] using hF.directional (coord a)

/-- Extract the part supported entirely on middle vertices. -/
noncomputable def middleForm (n : ℕ) (F : MvPolynomial CubeVertex K) : MvPolynomial Middle K :=
  squarefreeForm n (fun S ↦ F.coeff (squarefreeExponent (S.image Subtype.val)))

theorem middleForm_tensor (n : ℕ) (F : MvPolynomial CubeVertex K) (l : List Middle)
    (hl : l.length = n) :
    coefficientTensor (middleForm n F) l = coordTensor F (l.map Subtype.val) := by
  have hi : Function.Injective (Subtype.val : Middle → CubeVertex) := Subtype.val_injective
  by_cases hn : l.Nodup
  · simp only [coefficientTensor, coordTensor, hn, List.nodup_map_iff hi, ↓reduceIte]
    rw [middleForm, coeff_squarefreeForm _ _ _ (by simpa [List.toFinset_card_of_nodup hn] using hl)]
    congr 2
    ext v
    simp
  · have hn' : ¬(l.map (Subtype.val : Middle → CubeVertex)).Nodup :=
      fun h ↦ hn ((List.nodup_map_iff hi).mp h)
    simp only [coefficientTensor, coordTensor, hn, hn', ↓reduceIte]

/-- No information is lost by middle extraction when both endpoints are absent. -/
theorem eq_zero_of_middleForm_eq_zero {n : ℕ} {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn n F) (h0 : pderiv ∅ F = 0)
    (h1 : pderiv Finset.univ F = 0) (hM : middleForm n F = 0) : F = 0 := by
  apply MvPolynomial.ext
  intro m
  by_contra hm
  have hc : F.coeff m ≠ 0 := by simpa using hm
  obtain ⟨S, hS, rfl⟩ := (homogeneousSquarefreeOn_iff _ _).mp hF m hc
  have hn (v : CubeVertex) (hv : pderiv v F = 0) : v ∉ S := by
    intro hmem
    have he := congrArg (fun P : MvPolynomial CubeVertex K ↦
      P.coeff (squarefreeExponent (S.erase v))) hv
    rw [hF.coeff_pderiv] at he
    exact hc (by simpa [Finset.insert_erase hmem] using he)
  have hall : ∀ v ∈ S, v.Nonempty ∧ v.card ≤ 3 := by
    intro v hv
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (fun he ↦ hn ∅ h0 (he ▸ hv)), ?_⟩
    have htop : v ≠ Finset.univ := fun he ↦ hn Finset.univ h1 (he ▸ hv)
    have hle := Finset.card_le_univ v
    have hne : v.card ≠ 4 := fun he ↦ htop (Finset.eq_univ_of_card v he)
    simp only [Fintype.card_fin] at hle
    omega
  let T : Finset Middle := S.subtype (fun v ↦ v.Nonempty ∧ v.card ≤ 3)
  have himage : T.image Subtype.val = S := by
    simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
      (Finset.subtype_map_of_mem hall)
  have hcard : T.card = n := by
    rw [← hS, ← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  have he := congrArg (fun P : MvPolynomial Middle K ↦ P.coeff (squarefreeExponent T)) hM
  rw [middleForm, coeff_squarefreeForm _ _ _ hcard, himage] at he
  exact hc (by simpa using he)

/-- The singleton layer compensated at the bottom endpoint. -/
def singletonLayerProfile {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    LayerHyperplane (layerTotals r) :=
  ⟨Pi.single 1 1 - fun m ↦ (layerTotals r 1 / segreWeight r ∅) * ((Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) m), by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_ite, layerTotals_bottom]
    field_simp [segreWeight_ne_zero hr ∅]
    ring⟩

set_option maxHeartbeats 400000 in
theorem directional_singletonLayer {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    directional (layerDirection r (singletonLayerProfile hr).val) =
      (∑ i : Fin 4, segreWeight r {i} • pderiv {i}) - layerTotals r 1 • pderiv ∅ := by
  apply MvPolynomial.derivation_ext
  intro v
  have hv : v ∈ (Finset.univ : Finset CubeVertex) := Finset.mem_univ v
  rw [cubeVertices_explicit] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [directional_X, layerDirection, singletonLayerProfile, layerIndex,
      Pi.single_apply, Algebra.smul_def, Fin.sum_univ_succ, segreWeight_ne_zero hr ∅] <;>
    first
    | (rw [← map_mul, mul_div_cancel₀ _ (segreWeight_ne_zero hr ∅)])
    | (norm_num [Finset.ext_iff, Fin.forall_fin_succ])

theorem singleton_derivative_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {F : MvPolynomial CubeVertex K} (h0 : pderiv ∅ F = 0)
    (hD : directional (layerDirection r (singletonLayerProfile hr).val) F = 0) :
    (∑ i : Fin 4, C (segreWeight r {i}) * pderiv {i} F) = 0 := by
  rw [directional_singletonLayer] at hD
  simpa [h0, Algebra.smul_def, algebraMap_eq] using hD

theorem coordTensor_contraction {n : ℕ} {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn n F) (d : Fin 4 → K)
    (hD : (∑ i : Fin 4, C (d i) * pderiv {i} F) = 0) (l : List CubeVertex) :
    ∑ i : Fin 4, d i * coordTensor F ({i} :: l) = 0 := by
  have he := congrArg (fun P : MvPolynomial CubeVertex K ↦
    eval (0 : CubeVertex → K) (iteratedDirectional (l.map coord) P)) hD
  simpa only [iterated_sum, iterated_C_mul, iterated_zero, map_sum, map_mul, eval_C,
    map_zero, eval_iterated_coord (hF.pderiv _), coordTensor_cons hF] using he

/-- Step D applied after extracting middle coefficients. -/
theorem middleForm_zero_of_rules [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn n F)
    (hrep : ∀ tail : List Middle, tail.length + 3 = n → ∀ a b c : Middle, ∀ k : Fin 4,
      k ∈ b.val → k ∉ a.val →
      coordTensor F (a.val :: b.val :: c.val :: tail.map Subtype.val) =
        ∑ j ∈ a.val, momentWeight r k j a.val *
          coordTensor F ({j} :: b.val :: c.val :: tail.map Subtype.val))
    (hD : (∑ i : Fin 4, C (segreWeight r {i}) * pderiv {i} F) = 0) :
    middleForm n F = 0 := by
  apply squarefree_zero_of_replacement (F := middleForm n F) hn
    (homogeneousSquarefreeOn_squarefreeForm _ _)
    (fun k j a _ _ ↦ momentWeight_ne_zero hr k j a.val)
    (fun i ↦ segreWeight_ne_zero hr {i})
  · intro tail ht a b c k hb ha
    have he (a b c : Middle) :
        coefficientTensor (middleForm n F) (a :: b :: c :: tail) =
          coordTensor F (a.val :: b.val :: c.val :: tail.map Subtype.val) :=
      middleForm_tensor n F _ (by simpa using ht)
    simpa only [he, single_val] using hrep tail ht a b c k hb ha
  · intro tail ht a b
    have he (i : Fin 4) :
        coefficientTensor (middleForm n F) (single i :: a :: b :: tail) =
          coordTensor F ({i} :: a.val :: b.val :: tail.map Subtype.val) :=
      middleForm_tensor n F _ (by simpa using ht)
    simpa only [he] using coordTensor_contraction hF (fun i ↦ segreWeight r {i}) hD
      (a.val :: b.val :: tail.map Subtype.val)

/-- The all-degree middle argument: a stationary layered pair of degree at least
four vanishes on its lower face, with no condition distinguishing the diagonal. -/
theorem lower_zero_of_layered_derivatives_zero [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {d : ℕ} (hd : 4 ≤ d)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G)
    (hD : ∀ a : LayerHyperplane (layerTotals r),
      directional (layerDirection r a.val) F = 0) : F = 0 := by
  have hend : directional endpointDirection F = 0 := by
    simpa only [layerDirection_endpoint] using hD (endpointLayerProfile hr)
  have heq : pderiv ∅ F = pderiv Finset.univ F := by
    simpa only [directional_endpoint, sub_eq_zero] using hend
  have hH := h.lower.pderiv (∅ : CubeVertex)
  have hH0 := h.lower.pderiv_twice (∅ : CubeVertex)
  have hH1 : pderiv Finset.univ (pderiv ∅ F) = 0 := by
    rw [pderiv_comm, ← heq, hH0]
  have hHD : (∑ i : Fin 4, C (segreWeight r {i}) * pderiv {i} (pderiv ∅ F)) = 0 := by
    apply singleton_derivative_zero hr hH0
    rw [← directional_coord (∅ : CubeVertex), directional_comm, hD, map_zero]
  have hHM : middleForm (d - 1) (pderiv ∅ F) = 0 := by
    apply middleForm_zero_of_rules hr (by omega) hH _ hHD
    intro tail ht a b c k hb ha
    have he := tangent_replacement hr h hend a.val b.val k hb ha
      (c.val :: c.val :: tail.map Subtype.val)
    simp only [tangentTensor_duplicate h.lower] at he
    simp_rw [mul_left_comm _ (-2 : K), ← Finset.mul_sum] at he
    exact mul_left_cancel₀ (by norm_num : (-2 : K) ≠ 0) he
  have h0 : pderiv ∅ F = 0 := eq_zero_of_middleForm_eq_zero hH hH0 hH1 hHM
  have h1 : pderiv Finset.univ F = 0 := heq.symm.trans h0
  apply eq_zero_of_middleForm_eq_zero h.lower h0 h1
  apply middleForm_zero_of_rules hr (by omega) h.lower _
    (singleton_derivative_zero hr h0 (hD _))
  intro tail ht a b c k hb ha
  have he := tangent_replacement hr h hend a.val b.val k hb ha
    (c.val :: tail.map Subtype.val)
  have hT (l : List CubeVertex) : tangentTensor F l = coordTensor F l := by
    rw [tangentTensor, iterated_contrast_eq ∅ h0, eval_iterated_coord h.lower]
  simpa only [hT] using he

/-- The lower all-degree zero-kernel theorem, assuming the cubic span. -/
theorem pair_deg_ge_four_lo_zero [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hCubSpan : ∀ F G, NormalizedPairKernel r 3 F G →
      ∃ a b : K, F = C a * esymm CubeVertex K 3 + C b * majCubic 5)
    {d : ℕ} (hd : 4 ≤ d) {F G : MvPolynomial CubeVertex K}
    (hker : NormalizedPairKernel r d F G) : F = 0 := by
  induction d, hd using Nat.le_induction generalizing F G with
  | base =>
    exact lower_zero_of_layered_derivatives_zero hr (by omega) hker
      (quartic_layered_derivatives_zero hr hCubSpan hker)
  | succ d hd ih =>
    apply lower_zero_of_layered_derivatives_zero hr (by omega) hker
    intro a
    obtain ⟨G', h'⟩ := hker.lower_layer_derivative hr a
    exact ih (by simpa using h')

/-- Complementation of vertices, including both endpoints. -/
def antipode (n : ℕ) : Finset (Fin n) ≃ Finset (Fin n) :=
  ⟨compl, compl, compl_compl, compl_compl⟩

noncomputable def highDegReverseSlice (A : Slice K) : Slice K := A ∘ antipode 3

@[simp] theorem sigma_highDegReverseSlice (A : Slice K) : sigma (highDegReverseSlice A) = sigma A :=
  (antipode 3).sum_comp A

theorem momentWeight_inv (r : Fin 4 → K) (k j : Fin 4) (v : CubeVertex) :
    momentWeight (fun i ↦ (r i)⁻¹) k j v = (momentWeight r k j v)⁻¹ := by
  unfold momentWeight
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

theorem momentWeight_slice_compl {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k j : Fin 4) (v : SliceVertex) :
    momentWeight r k j (sliceVertex k vᶜ) =
      momentWeight r k j (sliceVertex k Finset.univ) *
        momentWeight (fun i ↦ (r i)⁻¹) k j (sliceVertex k v) := by
  rw [momentWeight_inv, ← div_eq_mul_inv]
  apply (eq_div_iff (momentWeight_ne_zero hr _ _ _)).mpr
  simp only [momentWeight, sliceVertex, Finset.prod_map]
  exact Finset.prod_compl_mul_prod v _


def weightedSigma (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) (A : Slice K) : K :=
  ∑ v, momentWeight r k (k.succAbove j) (sliceVertex k v) * A v

def weightIncrement (r : Fin 4 → K) (k : Fin 4) (j i : Fin 3) : K :=
  if (k < k.succAbove i ∧ k.succAbove i < k.succAbove j) ∨
      (k.succAbove j < k.succAbove i ∧ k.succAbove i < k)
  then r (stepToward (k.succAbove i) (k.succAbove j)) / r (k.succAbove i) - 1 else 0

set_option maxHeartbeats 800000 in
theorem weight_increment_identity {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (j : Fin 3) (v : SliceVertex) :
    momentWeight (fun i ↦ (r i)⁻¹) k (k.succAbove j) (sliceVertex k v) = 1 +
      ∑ i : Fin 3, weightIncrement r k j i *
        (if i ∈ v then momentWeight (fun i ↦ (r i)⁻¹) k (k.succAbove i) (sliceVertex k v) else 0) := by
  simp only [Fin.sum_univ_succ]
  fin_cases k <;> fin_cases j <;>
    rcases sliceVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightIncrement, momentWeight, sliceVertex, Fin.succAbove, Fin.succAboveEmb] <;>
    norm_num [stepToward] <;> field_simp [hr 0, hr 1, hr 2, hr 3] <;> ring

theorem weightedSigma_identity {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (j : Fin 3) (A : Slice K) :
    weightedSigma (fun i ↦ (r i)⁻¹) k j A = sigma A +
      ∑ i : Fin 3, weightIncrement r k j i * moment (fun i ↦ (r i)⁻¹) k i A := by
  unfold weightedSigma
  conv_lhs => enter [2, v]; rw [weight_increment_identity hr]
  simp only [add_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_mul, sigma, moment, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem moment_highDegReverseSlice {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (j : Fin 3) (A : Slice K) :
    moment r k j (highDegReverseSlice A) =
      momentWeight r k (k.succAbove j) (sliceVertex k Finset.univ) *
        (weightedSigma (fun i ↦ (r i)⁻¹) k j A - moment (fun i ↦ (r i)⁻¹) k j A) := by
  unfold moment
  rw [← (antipode 3).sum_comp]
  simp only [highDegReverseSlice, Function.comp_apply, antipode, Equiv.coe_fn_mk,
    compl_compl, Finset.mem_compl, momentWeight_slice_compl hr]
  simp only [weightedSigma, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hj : j ∈ v <;> simp [hj, mul_assoc]

theorem inverse_moment_balance {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {A B C D : Slice K}
    (h : CompatibleSlices (fun i ↦ (r i)⁻¹) k A B C D) (j : Fin 3) :
    r k * moment (fun i ↦ (r i)⁻¹) k j A +
      momentQ r k j * moment (fun i ↦ (r i)⁻¹) k j B +
      momentP r k j * moment (fun i ↦ (r i)⁻¹) k j C +
      neighbor r k j * moment (fun i ↦ (r i)⁻¹) k j D = 0 := by
  have he := h.moments j
  by_cases hj : k < k.succAbove j <;>
    simp only [momentP, momentQ, neighbor, hj, ↓reduceIte] at he ⊢ <;>
    field_simp [hr k, hr (stepToward k (k.succAbove j))] at he <;>
    simpa only [one_div, mul_comm, mul_add, zero_mul] using he

set_option maxHeartbeats 400000 in
theorem weightIncrement_balance (r : Fin 4 → K) (k : Fin 4) (j i : Fin 3)
    (a b c d : K) :
    weightIncrement r k j i * (r k * a + momentQ r k j * b + momentP r k j * c + neighbor r k j * d) =
      weightIncrement r k j i * (r k * a + momentQ r k i * b + momentP r k i * c + neighbor r k i * d) := by
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    norm_num [weightIncrement, momentQ, momentP, neighbor, stepToward, Fin.succAbove]

/-- Compatibility is preserved by antipodal reversal and parameter inversion. -/
theorem CompatibleSlices.highDeg_antipodal {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {A B C D : Slice K}
    (h : CompatibleSlices (fun i ↦ (r i)⁻¹) k A B C D) :
    CompatibleSlices r k (highDegReverseSlice D) (highDegReverseSlice C) (highDegReverseSlice B) (highDegReverseSlice A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigma_highDegReverseSlice]
    linear_combination h.sumAC - h.sumAD
  · simp only [sigma_highDegReverseSlice]
    linear_combination h.sumAB - h.sumAD
  · simpa only [sigma_highDegReverseSlice] using h.sumAD.symm
  · intro j
    have hsum : r k * sigma A + momentQ r k j * sigma B +
        momentP r k j * sigma C + neighbor r k j * sigma D = 0 := by
      have hpq : momentP r k j + momentQ r k j = r k + neighbor r k j := by
        by_cases hj : k < k.succAbove j <;> simp [momentP, momentQ, hj, add_comm]
      linear_combination momentQ r k j * h.sumAB + momentP r k j * h.sumAC -
        neighbor r k j * h.sumAD - sigma A * hpq
    have hinc : (∑ i : Fin 3, weightIncrement r k j i *
        (r k * moment (fun i ↦ (r i)⁻¹) k i A +
          momentQ r k j * moment (fun i ↦ (r i)⁻¹) k i B +
          momentP r k j * moment (fun i ↦ (r i)⁻¹) k i C +
          neighbor r k j * moment (fun i ↦ (r i)⁻¹) k i D)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [weightIncrement_balance, inverse_moment_balance hr h, mul_zero]
    simp only [moment_highDegReverseSlice hr, weightedSigma_identity hr]
    simp only [Fin.sum_univ_succ] at hinc ⊢
    linear_combination
      momentWeight r k (k.succAbove j) (sliceVertex k Finset.univ) *
        (hsum + hinc - inverse_moment_balance hr h j)

theorem HomogeneousSquarefreeOn.highDeg_rename_equiv {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {n : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn n F) (e : V ≃ W) :
    HomogeneousSquarefreeOn n (rename e F) := by
  rw [homogeneousSquarefreeOn_iff] at hF ⊢
  intro m hm
  obtain ⟨u, hu, hc⟩ := coeff_rename_ne_zero e F m hm
  obtain ⟨S, hS, rfl⟩ := hF u hc
  refine ⟨S.image e, by rw [Finset.card_image_of_injective _ e.injective, hS], ?_⟩
  rw [← hu]
  ext v
  have hmem : v ∈ S.image e ↔ e.symm v ∈ S := by
    constructor
    · rintro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      simpa using hx
    · intro hv
      exact Finset.mem_image.mpr ⟨e.symm v, hv, e.apply_symm_apply v⟩
  simp only [Finsupp.mapDomain_equiv_apply, squarefreeExponent_apply, hmem]

theorem cubeVertex_antipode (k : Fin 4) (b : Bool) (v : SliceVertex) :
    antipode 4 (cubeVertex k (b, v)) = cubeVertex k (!b, antipode 3 v) := by
  cases b <;> fin_cases k <;>
    rcases sliceVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Field K] in
theorem cubeConcatenate_antipode (k : Fin 4) (A B : Slice K) :
    cubeConcatenate k A B ∘ antipode 4 =
      cubeConcatenate k (highDegReverseSlice B) (highDegReverseSlice A) := by
  funext x
  obtain ⟨⟨b, v⟩, rfl⟩ := (cubeVertexEquiv k).surjective x
  simp only [cubeVertexEquiv_apply, Function.comp_apply, cubeVertex_antipode,
    cubeConcatenate_vertex]
  cases b <;> rfl

/-- Normalized antipodal reversal exchanges the two faces and inverts the parameters. -/
theorem NormalizedPairKernel.highDeg_antipodal {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G) :
    NormalizedPairKernel (fun i ↦ (r i)⁻¹) d
      (rename (antipode 4) G) (rename (antipode 4) F) := by
  refine ⟨h.upper.highDeg_rename_equiv _, h.lower.highDeg_rename_equiv _, ?_⟩
  intro k A B C D hc
  have he := h.equation k _ _ _ _ (hc.highDeg_antipodal hr)
  simp only [eval_rename, cubeConcatenate_antipode]
  rw [inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero (d - 1) (hr k))
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (d - 1) (hr k)), one_mul]
  linear_combination he

/-- All homogeneous squarefree pair kernels of degree at least four vanish,
on and off the diagonal, assuming the two cubic-span statements. -/
theorem pair_deg_ge_four_zero [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hCubSpan : ∀ F G, NormalizedPairKernel r 3 F G →
      ∃ a b : K, F = C a * esymm CubeVertex K 3 + C b * majCubic 5)
    (hCubSpanInv : ∀ F G, NormalizedPairKernel (fun i ↦ (r i)⁻¹) 3 F G →
      ∃ a b : K, F = C a * esymm CubeVertex K 3 + C b * majCubic 5)
    {d : ℕ} (hd : 4 ≤ d) {F G : MvPolynomial CubeVertex K}
    (hker : NormalizedPairKernel r d F G) : F = 0 ∧ G = 0 := by
  refine ⟨pair_deg_ge_four_lo_zero hr hCubSpan hd hker, ?_⟩
  have he := pair_deg_ge_four_lo_zero (fun i ↦ inv_ne_zero (hr i)) hCubSpanInv hd
    (hker.highDeg_antipodal hr)
  have hh := congrArg (rename (antipode 4)) he
  simpa only [map_zero, rename_rename, Function.comp_def, antipode, Equiv.coe_fn_mk,
    compl_compl, show (fun x : CubeVertex ↦ x) = id from rfl, rename_id, AlgHom.id_apply] using hh

end IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

end
