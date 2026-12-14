module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectRecovery

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

variable {K : Type*} [Field K]

def rawPairDefect (r : Fin 4 → K) (F G : MvPolynomial (Vertex 4) K)
    (x : Vertex 5 → K) (k : Fin 4) : K :=
  eval (fun v ↦ x (Fin.insertNth k.castSucc true v)) G -
    eval (fun v ↦ x (Fin.insertNth k.succ true v)) G +
    r k * (eval (fun v ↦ x (Fin.insertNth k.castSucc false v)) F -
      eval (fun v ↦ x (Fin.insertNth k.succ false v)) F)

theorem sliceWeight_ne_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (s : SliceVertex) : sliceWeight r k s ≠ 0 := by
  unfold sliceWeight
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    split_ifs
    · exact one_ne_zero
    · exact hr _

theorem eval_homogeneous_smul (d : ℕ) (a : K) (x : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    eval (fun v ↦ a * x v) F = a ^ d * eval x F := by
  classical
  rw [← hF]
  unfold homogSqPart
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X, Finset.prod_mul_distrib,
    Finset.prod_const]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]
  ring

theorem sliceBoolVertex_surjective (k : Fin 4) (v : Vertex 4) :
    ∃ b s, v = sliceBoolVertex k b s := by
  obtain ⟨⟨b, s⟩, h⟩ := (cubeVertexEquiv k).surjective (vertexEquivCube v)
  exact ⟨b, s, vertexEquivCube.injective
    (h.symm.trans (vertexEquivCube_sliceBoolVertex k b s).symm)⟩

theorem sliceAssignment_lower_castSucc (r : Fin 4 → K) (k : Fin 4)
    (A B C D : Slice K) (v : Vertex 4) :
    sliceAssignment r k A B C D (Fin.insertNth k.castSucc false v) =
      cubeConcatenate k A B (vertexEquivCube v) / segreWeight r (vertexEquivCube v) := by
  obtain ⟨b, s, rfl⟩ := sliceBoolVertex_surjective k v
  change sliceAssignment r k A B C D (doubleVertex k (false, b, s)) = _
  rw [sliceAssignment_doubleVertex, vertexEquivCube_sliceBoolVertex,
    cubeConcatenate_vertex, segreWeight_cubeVertex]
  cases b <;> simp [sliceData, concatenate, div_div]

theorem sliceAssignment_lower_succ (r : Fin 4 → K) (k : Fin 4)
    (A B C D : Slice K) (v : Vertex 4) :
    sliceAssignment r k A B C D (Fin.insertNth k.succ false v) =
      cubeConcatenate k A C (vertexEquivCube v) / segreWeight r (vertexEquivCube v) := by
  obtain ⟨b, s, rfl⟩ := sliceBoolVertex_surjective k v
  rw [doubleVertex_succ, sliceAssignment_doubleVertex, vertexEquivCube_sliceBoolVertex,
    cubeConcatenate_vertex, segreWeight_cubeVertex]
  cases b <;> simp [sliceData, concatenate, div_div]

theorem sliceAssignment_upper_castSucc {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) (v : Vertex 4) :
    sliceAssignment r k A B C D (Fin.insertNth k.castSucc true v) =
      r k * (cubeConcatenate k C D (vertexEquivCube v) /
        segreWeight r (vertexEquivCube v)) := by
  obtain ⟨b, s, rfl⟩ := sliceBoolVertex_surjective k v
  change sliceAssignment r k A B C D (doubleVertex k (true, b, s)) = _
  rw [sliceAssignment_doubleVertex, vertexEquivCube_sliceBoolVertex,
    cubeConcatenate_vertex, segreWeight_cubeVertex]
  cases b <;> simp [sliceData, concatenate] <;>
    field_simp [hr k, sliceWeight_ne_zero hr k s]

theorem sliceAssignment_upper_succ {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) (v : Vertex 4) :
    sliceAssignment r k A B C D (Fin.insertNth k.succ true v) =
      r k * (cubeConcatenate k B D (vertexEquivCube v) /
        segreWeight r (vertexEquivCube v)) := by
  obtain ⟨b, s, rfl⟩ := sliceBoolVertex_surjective k v
  rw [doubleVertex_succ, sliceAssignment_doubleVertex, vertexEquivCube_sliceBoolVertex,
    cubeConcatenate_vertex, segreWeight_cubeVertex]
  cases b <;> simp [sliceData, concatenate] <;>
    field_simp [hr k, sliceWeight_ne_zero hr k s]

theorem rawFace_lower_succ {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) :
    rawFace r (sliceAssignment r k A B C D) k.succ false = sigma A + sigma C := by
  rw [← rawFace_lower_castSucc hr k A C B D]
  unfold rawFace
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sliceAssignment_lower_succ, sliceAssignment_lower_castSucc]

theorem rawFace_upper_castSucc {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) :
    rawFace r (sliceAssignment r k A B C D) k.castSucc true = r k * (sigma C + sigma D) := by
  rw [← rawFace_lower_castSucc hr k C D A B]
  unfold rawFace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sliceAssignment_upper_castSucc hr, sliceAssignment_lower_castSucc]
  ring

def slicesOfAssignment (r : Fin 4 → K) (k : Fin 4) (x : Vertex 5 → K) : Fin 4 → Slice K :=
  ![fun s ↦ r k * sliceWeight r k s * x (doubleVertex k (false, false, s)),
    fun s ↦ sliceWeight r k s * x (doubleVertex k (false, true, s)),
    fun s ↦ sliceWeight r k s * x (doubleVertex k (true, false, s)),
    fun s ↦ (sliceWeight r k s / r k) * x (doubleVertex k (true, true, s))]

theorem sliceAssignment_slicesOfAssignment {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (x : Vertex 5 → K) :
    sliceAssignment r k (slicesOfAssignment r k x 0) (slicesOfAssignment r k x 1)
      (slicesOfAssignment r k x 2) (slicesOfAssignment r k x 3) = x := by
  funext v
  obtain ⟨⟨b, c, s⟩, rfl⟩ := (doubleVertexEquiv k).surjective v
  change sliceAssignment r k _ _ _ _ (doubleVertex k (b, c, s)) = _
  rw [sliceAssignment_doubleVertex]
  cases b <;> cases c <;> simp [sliceData, slicesOfAssignment] <;>
    field_simp [hr k, sliceWeight_ne_zero hr k s]
  all_goals rfl

theorem pairConsecDefect_on_assignment {r : Fin 4 → K}
    {F G : MvPolynomial (Vertex 4) K}
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0)
    (x : Vertex 5 → K) (hx : ∀ j b, rawFace r x j b = 0) (k : Fin 4) :
    eval (fun v ↦ x (Fin.insertNth k.castSucc true v)) G -
      eval (fun v ↦ x (Fin.insertNth k.succ true v)) G +
      r k * (eval (fun v ↦ x (Fin.insertNth k.castSucc false v)) F -
        eval (fun v ↦ x (Fin.insertNth k.succ false v)) F) = 0 := by
  have hu : (fun w ↦ x (vtx5 w)) = linSolTorus r (fun a ↦ x (vtx5 (initBit a))) :=
    linSolTorus_unique
      (fun j ↦ by simpa only [rawFace, vtx5_insertBit] using hx j false)
      (by simpa only [rawFace, vtx5_insertBit] using hx 0 true)
  have he := hdef (fun a ↦ x (vtx5 (initBit a))) k
  unfold pairConsecDefect at he
  rw [← hu] at he
  change eval (fun v ↦ x (vtx5 (insertBit (vtxBit v) k.castSucc true))) G -
      eval (fun v ↦ x (vtx5 (insertBit (vtxBit v) k.succ true))) G +
      r k * (eval (fun v ↦ x (vtx5 (insertBit (vtxBit v) k.castSucc false))) F -
        eval (fun v ↦ x (vtx5 (insertBit (vtxBit v) k.succ false))) F) = 0 at he
  simpa only [GlobalO1Branch1.faceEval, vtx5_insertBit, vtx_vtxBit] using he

theorem normalizedEquation_of_assignment {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) {F G : MvPolynomial (Vertex 4) K}
    (hG : homogSqPart d G = G) (hdef : ∀ e k, pairConsecDefect r F G e k = 0)
    (k : Fin 4) (A B C D : Slice K)
    (hx : ∀ j b, rawFace r (sliceAssignment r k A B C D) j b = 0) :
    eval (cubeConcatenate k A B) (normalize r F) -
        eval (cubeConcatenate k A C) (normalize r F) =
      r k ^ (d - 1) * (eval (cubeConcatenate k B D) (normalize r G) -
        eval (cubeConcatenate k C D) (normalize r G)) := by
  have he := pairConsecDefect_on_assignment hdef (sliceAssignment r k A B C D) hx k
  simp_rw [sliceAssignment_upper_castSucc hr, sliceAssignment_upper_succ hr,
    sliceAssignment_lower_castSucc, sliceAssignment_lower_succ] at he
  rw [eval_homogeneous_smul d _ _ hG, eval_homogeneous_smul d _ _ hG] at he
  simp only [← eval_normalize] at he
  have hp : r k ^ d = r k * r k ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hp] at he
  apply mul_left_cancel₀ (hr k)
  linear_combination he

theorem rawPairDefect_sliceAssignment {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) (F : MvPolynomial (Vertex 4) K)
    {G : MvPolynomial (Vertex 4) K} (hG : homogSqPart d G = G)
    (k : Fin 4) (A B C D : Slice K) :
    rawPairDefect r F G (sliceAssignment r k A B C D) k =
      r k * (eval (cubeConcatenate k A B) (normalize r F) -
        eval (cubeConcatenate k A C) (normalize r F) -
        r k ^ (d - 1) * (eval (cubeConcatenate k B D) (normalize r G) -
          eval (cubeConcatenate k C D) (normalize r G))) := by
  unfold rawPairDefect
  simp_rw [sliceAssignment_upper_castSucc hr, sliceAssignment_upper_succ hr,
    sliceAssignment_lower_castSucc, sliceAssignment_lower_succ]
  rw [eval_homogeneous_smul d _ _ hG, eval_homogeneous_smul d _ _ hG]
  simp only [← eval_normalize]
  have hp : r k ^ d = r k * r k ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hp]
  ring

theorem rawPairDefect_linSolTorus (r : Fin 4 → K) (F G : MvPolynomial (Vertex 4) K)
    (e : Fin 26 → K) (k : Fin 4) :
    rawPairDefect r F G (fun v ↦ linSolTorus r e (vtx5Bit v)) k =
      pairConsecDefect r F G e k := by
  have hf (j : Fin 5) (b : Bool) : GlobalO1Branch1.faceEval (linSolTorus r e) j b =
      fun v ↦ linSolTorus r e (vtx5Bit (Fin.insertNth j b v)) := by
    funext v
    change linSolTorus r e (insertBit (vtxBit v) j b) = _
    rw [insertBit, vtx_vtxBit]
  simp only [rawPairDefect, pairConsecDefect, hf]

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
