module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlot

/-!
# World II: the slot principle for weight-2 perturbations (lane L7i)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`.

Let `W = (x₀, x₁, x₂, x₃)` be a layered zero of the top pair of a multiaffine `P`, with gradients
`DA = layeredGradA`, `DB = layeredGradB`, and `layeredGradG v = DA bot · DB v − DB bot · DA v`
(`α₃` times the gradient of `P` at `(W, top = −β₃/α₃)`). Along the directions
`e_bot + (weight-2 part)` the general slot lemma `topSlotPropAt_of_layeredZero_of_slotWitness`
gives, with no condition on the weight-3 part of `DA`:

* `topSlotPropAt_one_of_weight2`: if `α₃ ≠ 0`, `G` is nonzero at a weight-2 vertex through `1`
  and at a weight-2 vertex through `3`, then the top solve on the profile `(x₁, x₂, x₃)` does not
  depend on slot `1`;
* `topSlotPropAt_two_of_weight2`: the same for slot `2`, with vertices through `2` and through `0`.

For a World II polynomial (`Δ = 0`, `W₀(REV P) = 0`, all cross polynomials zero):

* `sum_weight2_layeredGradG_eq_zero`: the weight-2 entries of `G` have zero sum at a layered zero;
* `topSlotPropAt_one_all_or_weight2_support`, `topSlotPropAt_two_all_or_weight2_support`: slot
  independence at every triple, or `G` vanishes on a star of weight-2 vertices at every generic
  pole point;
* `gradZero_or_slot_one_or_slot_two`: **(G)** the weight-2 part of `G` vanishes at every generic
  pole point, or **(T₁)** `TopSlotPropAt P p q r 1` at every triple, or **(T₂)**
  `TopSlotPropAt P p q r 2` at every triple;
* `hypWorldIIS2_of_slot_split`: `HypWorldIIS2` follows from `HypWorldIIS2FifthSing`,
  `HypWorldIIS2SlotOne`, `HypWorldIIS2SlotTwo`. All three are open.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section FaceSums

variable {K : Type*} [Field K]

private theorem weight_insertNth_false_fw : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i false v : Vertex 5) = Cube.weight v := by
  decide

private theorem ext0_single_fw (w : InitialVertex 4) (x : Vertex 5) :
    ext0 (Pi.single w (1 : K)) x = if x = w.val then 1 else 0 := by
  unfold ext0
  split_ifs with h hx hx
  · have hw : (⟨x, h⟩ : InitialVertex 4) = w := Subtype.ext hx
    rw [hw, Pi.single_eq_same]
  · exact Pi.single_eq_of_ne (fun heq ↦ hx (congrArg Subtype.val heq)) _
  · exact absurd (by rw [hx]; exact w.property) h
  · rfl

/-- The sum over lower face `j` for the direction `e_w`: the entry of `D` at the position of `w`
in face `j`, or `0` if `w` is not in that face. -/
private theorem faceSum_single_fw (w : InitialVertex 4) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single w (1 : K)) j v * D v =
      if w.val j = false then D (Fin.removeNth j w.val) else 0 := by
  classical
  have hterm (v : Vertex 4) : lower4 (Pi.single w (1 : K)) j v =
      if (Fin.insertNth j false v : Vertex 5) = w.val then 1 else 0 := ext0_single_fw w _
  simp only [hterm]
  split_ifs with hw
  · rw [Finset.sum_eq_single (Fin.removeNth j w.val)]
    · have hins : (Fin.insertNth j false (Fin.removeNth j w.val) : Vertex 5) = w.val := by
        have h := Fin.insertNth_self_removeNth j w.val
        rwa [hw] at h
      rw [if_pos hins, one_mul]
    · intro v _ hv
      rw [if_neg, zero_mul]
      intro heq
      exact hv (by rw [← heq, Fin.removeNth_insertNth])
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [if_neg, zero_mul]
    intro heq
    have hsame : (Fin.insertNth j false v : Vertex 5) j = false := by simp
    exact hw (by rw [← heq]; exact hsame)

private theorem faceSum_add_fw (σ₁ σ₂ : InitialData 4 K) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (fun w ↦ σ₁ w + σ₂ w) j v * D v =
      ∑ v, lower4 σ₁ j v * D v + ∑ v, lower4 σ₂ j v * D v := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h : lower4 (fun w ↦ σ₁ w + σ₂ w) j v = lower4 σ₁ j v + lower4 σ₂ j v := by
    simp only [lower4, ext0]
    split_ifs <;> simp
  rw [h]
  ring

/-- The bottom vertex of the five-cube as an initial vertex. -/
private def botInit_fw : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- The weight-2 initial vertex that lower face `k` sees at the weight-2 vertex `v`. -/
private def pairInit_fw (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) : InitialVertex 4 :=
  ⟨Fin.insertNth k false v, by rw [weight_insertNth_false_fw, hv]; decide⟩

private theorem faceSum_bot_fw (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single botInit_fw (1 : K)) j v * D v = D bot4V := by
  rw [faceSum_single_fw, if_pos (show botInit_fw.val j = false from rfl)]
  rfl

private theorem faceSum_pair_same_fw (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2)
    (D : Vertex 4 → K) :
    ∑ v', lower4 (Pi.single (pairInit_fw k v hv) (1 : K)) k v' * D v' = D v := by
  have hsame : (pairInit_fw k v hv).val k = false := by simp [pairInit_fw]
  rw [faceSum_single_fw, if_pos hsame]
  simp [pairInit_fw]

private theorem faceSum_pair_of_true_fw (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2)
    (k' : Fin 5) (D : Vertex 4 → K) (h : (Fin.insertNth k false v : Vertex 5) k' = true) :
    ∑ v', lower4 (Pi.single (pairInit_fw k v hv) (1 : K)) k' v' * D v' = 0 := by
  rw [faceSum_single_fw, if_neg]
  intro hf
  have h' : (Fin.insertNth k false v : Vertex 5) k' = false := hf
  rw [h] at h'
  exact Bool.noConfusion h'

private theorem faceSum_pair_of_false_fw (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2)
    (k' : Fin 5) (D : Vertex 4 → K) (h : (Fin.insertNth k false v : Vertex 5) k' = false) :
    ∑ v', lower4 (Pi.single (pairInit_fw k v hv) (1 : K)) k' v' * D v' =
      D (Fin.removeNth k' (Fin.insertNth k false v : Vertex 5)) := by
  rw [faceSum_single_fw, if_pos (show (pairInit_fw k v hv).val k' = false from h)]
  rfl

private theorem det3_upper_fw (A : Matrix (Fin 3) (Fin 3) K) (h10 : A 1 0 = 0) (h20 : A 2 0 = 0)
    (h21 : A 2 1 = 0) : A.det = A 0 0 * A 1 1 * A 2 2 := by
  rw [Matrix.det_fin_three, h10, h20, h21]
  ring

private theorem det3_lower_fw (A : Matrix (Fin 3) (Fin 3) K) (h01 : A 0 1 = 0) (h02 : A 0 2 = 0)
    (h12 : A 1 2 = 0) : A.det = A 0 0 * A 1 1 * A 2 2 := by
  rw [Matrix.det_fin_three, h01, h02, h12]
  ring

end FaceSums

section PointwiseSlots

variable {K : Type*} [Field K]

/-- `DA bot · DB v − DB bot · DA v` at the layered point `(x₀, x₁, x₂, x₃)`: where `DA bot ≠ 0`
this is `DA bot` times the gradient of `P` at the layered point with top value `−DB bot / DA bot`. -/
def layeredGradG (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) : K :=
  layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v -
    layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v

/-- The Jacobian matrix of the three common limit values at the direction `e_bot`, for the columns
"face `slotCommonFace m c` at the weight-2 vertex `u`". -/
private def jacG_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4) (u : Vertex 4)
    (hu : Cube.weight u = 2) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c : Fin 3 ↦
    ∑ v, lower4 (Pi.single (pairInit_fw (slotCommonFace m c) u hu) (1 : K))
      (slotCommonFace m r) v * layeredGradG P x₀ x₁ x₂ x₃ v

private theorem jacG_diag_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4)
    (u : Vertex 4) (hu : Cube.weight u = 2) (r : Fin 3) :
    jacG_fw P x₀ x₁ x₂ x₃ m u hu r r = layeredGradG P x₀ x₁ x₂ x₃ u := by
  simp only [jacG_fw, Matrix.of_apply]
  exact faceSum_pair_same_fw _ u hu _

private theorem jacG_of_true_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4)
    (u : Vertex 4) (hu : Cube.weight u = 2) (r c : Fin 3)
    (h : (Fin.insertNth (slotCommonFace m c) false u : Vertex 5) (slotCommonFace m r) = true) :
    jacG_fw P x₀ x₁ x₂ x₃ m u hu r c = 0 := by
  simp only [jacG_fw, Matrix.of_apply]
  exact faceSum_pair_of_true_fw _ u hu _ _ h

private theorem jacG_of_false_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4)
    (u : Vertex 4) (hu : Cube.weight u = 2) (r c : Fin 3)
    (h : (Fin.insertNth (slotCommonFace m c) false u : Vertex 5) (slotCommonFace m r) = false) :
    jacG_fw P x₀ x₁ x₂ x₃ m u hu r c =
      layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth (slotCommonFace m r)
        (Fin.insertNth (slotCommonFace m c) false u : Vertex 5)) := by
  simp only [jacG_fw, Matrix.of_apply]
  exact faceSum_pair_of_false_fw _ u hu _ _ h

/-- **Slot lemma for weight-2 directions, from a Jacobian witness.** At a layered zero with
`DA bot ≠ 0`: if `G` is nonzero at a weight-2 vertex through `m` and, for some weight-2 vertex `u`,
the matrix `jacG` has nonzero determinant, then the top solve does not depend on slot `m`. -/
private theorem slot_of_jacG_fw [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hm : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v m = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (u : Vertex 4) (hu : Cube.weight u = 2) (hdet : (jacG_fw P x₀ x₁ x₂ x₃ m u hu).det ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ m := by
  classical
  refine topSlotPropAt_of_layeredZero_of_slotWitness hMA x₀ x₁ x₂ x₃ hA0 hB0 m hcross
    (fun j ↦ ⟨Pi.single botInit_fw 1, ?_⟩) ?_ ?_
  · rw [layeredSlopeForm, faceSum_bot_fw]
    exact hα
  · obtain ⟨v, hw, hvm, hG⟩ := hm
    refine ⟨fun w ↦ (Pi.single botInit_fw (1 : K) : InitialData 4 K) w +
      (Pi.single (pairInit_fw m.castSucc v hw) (1 : K) : InitialData 4 K) w, ?_⟩
    have htrue : (Fin.insertNth m.castSucc false v : Vertex 5) m.succ = true := by
      rw [← Fin.succAbove_castSucc_self m, Fin.insertNth_apply_succAbove]
      exact hvm
    simp only [layeredSlopeForm, layeredConstForm, faceSum_add_fw, faceSum_bot_fw,
      faceSum_pair_same_fw,
      (fun D ↦ faceSum_pair_of_true_fw m.castSucc v hw m.succ D htrue), add_zero]
    intro h
    apply hG
    unfold layeredGradG
    linear_combination h
  · refine ⟨Pi.single botInit_fw 1, fun c ↦ pairInit_fw (slotCommonFace m c) u hu, ?_⟩
    have hM : (Matrix.of fun r c : Fin 3 ↦
        layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInit_fw 1) (slotCommonFace m r) *
            layeredConstForm P x₀ x₁ x₂ x₃
              (Pi.single (pairInit_fw (slotCommonFace m c) u hu) 1) (slotCommonFace m r) -
          layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single botInit_fw 1) (slotCommonFace m r) *
            layeredSlopeForm P x₀ x₁ x₂ x₃
              (Pi.single (pairInit_fw (slotCommonFace m c) u hu) 1) (slotCommonFace m r)) =
        jacG_fw P x₀ x₁ x₂ x₃ m u hu := by
      ext r c
      simp only [jacG_fw, Matrix.of_apply, layeredSlopeForm, layeredConstForm, faceSum_bot_fw]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold layeredGradG
      ring
    rw [hM]
    exact hdet

private theorem jacG_det_upper_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4)
    (u : Vertex 4) (hu : Cube.weight u = 2)
    (h10 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 1 0 = 0) (h20 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 2 0 = 0)
    (h21 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 2 1 = 0) (hG : layeredGradG P x₀ x₁ x₂ x₃ u ≠ 0) :
    (jacG_fw P x₀ x₁ x₂ x₃ m u hu).det ≠ 0 := by
  rw [det3_upper_fw _ h10 h20 h21, jacG_diag_fw, jacG_diag_fw, jacG_diag_fw]
  exact mul_ne_zero (mul_ne_zero hG hG) hG

private theorem jacG_det_lower_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4)
    (u : Vertex 4) (hu : Cube.weight u = 2)
    (h01 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 0 1 = 0) (h02 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 0 2 = 0)
    (h12 : jacG_fw P x₀ x₁ x₂ x₃ m u hu 1 2 = 0) (hG : layeredGradG P x₀ x₁ x₂ x₃ u ≠ 0) :
    (jacG_fw P x₀ x₁ x₂ x₃ m u hu).det ≠ 0 := by
  rw [det3_lower_fw _ h01 h02 h12, jacG_diag_fw, jacG_diag_fw, jacG_diag_fw]
  exact mul_ne_zero (mul_ne_zero hG hG) hG

private theorem pairs_through_three_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 3 = true →
    v = pairV 0 3 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  decide

private theorem pairs_through_zero_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 0 = true →
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 := by
  decide

/-- **Slot 1 from weight-2 directions.** At a layered zero of the top pair with `DA bot ≠ 0`: if
`G = DA bot · DB − DB bot · DA` is nonzero at a weight-2 vertex through `1` and at a weight-2
vertex through `3`, the top solve on the profile `(x₁, x₂, x₃)` does not depend on slot `1`. -/
theorem topSlotPropAt_one_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hcross : crossPoly4 (polyFn P) (1 : Fin 4).castSucc (1 : Fin 4).succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (h1 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 1 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h3 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 3 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 1 := by
  have hw23 : Cube.weight (pairV 2 3) = 2 := by decide
  have hw03 : Cube.weight (pairV 0 3) = 2 := by decide
  have hw13 : Cube.weight (pairV 1 3) = 2 := by decide
  by_cases g23 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0
  · by_cases g03 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = 0
    · have g13 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ≠ 0 := by
        obtain ⟨v, hw, hv3, hG⟩ := h3
        rcases pairs_through_three_fw v hw hv3 with rfl | rfl | rfl
        · exact absurd g03 hG
        · exact hG
        · exact absurd g23 hG
      have h10 : jacG_fw P x₀ x₁ x₂ x₃ 1 (pairV 1 3) hw13 1 0 = 0 := by
        rw [jacG_of_false_fw P x₀ x₁ x₂ x₃ 1 (pairV 1 3) hw13 1 0 (by decide)]
        have he : Fin.removeNth (slotCommonFace 1 1)
            (Fin.insertNth (slotCommonFace 1 0) false (pairV 1 3) : Vertex 5) = pairV 2 3 := by
          decide
        rw [he]
        exact g23
      exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 1 hcross hα h1 (pairV 1 3) hw13
        (jacG_det_upper_fw P x₀ x₁ x₂ x₃ 1 (pairV 1 3) hw13 h10
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 1 3) hw13 2 0 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 1 3) hw13 2 1 (by decide)) g13)
    · exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 1 hcross hα h1 (pairV 0 3) hw03
        (jacG_det_lower_fw P x₀ x₁ x₂ x₃ 1 (pairV 0 3) hw03
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 0 3) hw03 0 1 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 0 3) hw03 0 2 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 0 3) hw03 1 2 (by decide)) g03)
  · exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 1 hcross hα h1 (pairV 2 3) hw23
      (jacG_det_upper_fw P x₀ x₁ x₂ x₃ 1 (pairV 2 3) hw23
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 2 3) hw23 1 0 (by decide))
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 2 3) hw23 2 0 (by decide))
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 1 (pairV 2 3) hw23 2 1 (by decide)) g23)

/-- **Slot 2 from weight-2 directions.** At a layered zero of the top pair with `DA bot ≠ 0`: if
`G = DA bot · DB − DB bot · DA` is nonzero at a weight-2 vertex through `2` and at a weight-2
vertex through `0`, the top solve on the profile `(x₁, x₂, x₃)` does not depend on slot `2`. -/
theorem topSlotPropAt_two_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hcross : crossPoly4 (polyFn P) (2 : Fin 4).castSucc (2 : Fin 4).succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (h2 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 2 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h0 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 0 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 2 := by
  have hw01 : Cube.weight (pairV 0 1) = 2 := by decide
  have hw03 : Cube.weight (pairV 0 3) = 2 := by decide
  have hw02 : Cube.weight (pairV 0 2) = 2 := by decide
  by_cases g01 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0
  · by_cases g03 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = 0
    · have g02 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ≠ 0 := by
        obtain ⟨v, hw, hv0, hG⟩ := h0
        rcases pairs_through_zero_fw v hw hv0 with rfl | rfl | rfl
        · exact absurd g01 hG
        · exact hG
        · exact absurd g03 hG
      have h12 : jacG_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 2) hw02 1 2 = 0 := by
        rw [jacG_of_false_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 2) hw02 1 2 (by decide)]
        have he : Fin.removeNth (slotCommonFace 2 1)
            (Fin.insertNth (slotCommonFace 2 2) false (pairV 0 2) : Vertex 5) = pairV 0 1 := by
          decide
        rw [he]
        exact g01
      exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 2 hcross hα h2 (pairV 0 2) hw02
        (jacG_det_lower_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 2) hw02
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 2) hw02 0 1 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 2) hw02 0 2 (by decide)) h12 g02)
    · exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 2 hcross hα h2 (pairV 0 3) hw03
        (jacG_det_upper_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 3) hw03
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 3) hw03 1 0 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 3) hw03 2 0 (by decide))
          (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 3) hw03 2 1 (by decide)) g03)
  · exact slot_of_jacG_fw hMA x₀ x₁ x₂ x₃ hA0 hB0 2 hcross hα h2 (pairV 0 1) hw01
      (jacG_det_lower_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 1) hw01
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 1) hw01 0 1 (by decide))
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 1) hw01 0 2 (by decide))
        (jacG_of_true_fw P x₀ x₁ x₂ x₃ 2 (pairV 0 1) hw01 1 2 (by decide)) g01)

end PointwiseSlots

section ZeroSum

variable {K : Type*} [Field K]

/-- The restriction of a polynomial to a line, with its value and its derivative at `ε = 0`. -/
private theorem exists_lineDeriv_fw {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : MvPolynomial σ K) (w d : σ → K) :
    ∃ q : Polynomial K, (∀ ε : K, eval (fun v ↦ w v + ε * d v) F = eval w F + ε * q.eval ε) ∧
      q.eval 0 = ∑ v, d v * eval w (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun ε ↦ by simp, by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hq₁, hq₁0⟩ := h₁
    obtain ⟨q₂, hq₂, hq₂0⟩ := h₂
    refine ⟨q₁ + q₂, fun ε ↦ ?_, ?_⟩
    · rw [map_add, hq₁, hq₂, map_add, Polynomial.eval_add]; ring
    · rw [Polynomial.eval_add, hq₁0, hq₂0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [map_add, map_add]; ring
  | mul_X p i ih =>
    obtain ⟨q, hq, hq0⟩ := ih
    refine ⟨q * Polynomial.C (w i) + Polynomial.C (eval w p * d i) +
      Polynomial.X * q * Polynomial.C (d i), fun ε ↦ ?_, ?_⟩
    · rw [map_mul, hq, eval_X, map_mul, eval_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        zero_mul, add_zero, hq0, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
        eval_X]
      rw [Finset.sum_mul]
      have hsingle : ∑ v, d v * (eval w p *
          eval w (Pi.single (M := fun _ ↦ MvPolynomial σ K) v 1 i)) = eval w p * d i := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hsingle, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring

private theorem eval_allDegA_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_fw (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem topProfile_add_w2_fw (c x₁ x₂ x₃ s : K) :
    (fun v ↦ topProfile c x₁ x₂ (fun _ ↦ x₃) 0 v + s * (if Cube.weight v = 2 then (1 : K) else 0)) =
      topProfile c x₁ (x₂ + s) (fun _ ↦ x₃) 0 := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [topProfile, h]

/-- **Zero sum on weight 2.** Let `P` be multiaffine with `Δ = 0`. At a layered zero of the top
pair, the weight-2 entries of `G = DA bot · DB − DB bot · DA` have zero sum. -/
theorem sum_weight2_layeredGradG_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (fun _ ↦ x₃) (topA P x₀ x₁ x₂) = 0)
    (hB0 : eval (fun _ ↦ x₃) (topB P x₀ x₁ x₂) = 0) :
    ∑ v : Vertex 4, (if Cube.weight v = 2 then (1 : K) else 0) * layeredGradG P x₀ x₁ x₂ x₃ v = 0 := by
  classical
  set d : Vertex 4 → K := fun v ↦ if Cube.weight v = 2 then (1 : K) else 0 with hd
  set W₀ : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW₀
  set W₁ : Vertex 4 → K := topProfile (x₀ + 1) x₁ x₂ (fun _ ↦ x₃) 0 with hW₁
  obtain ⟨qa₀, hqa₀, hqa₀0⟩ := exists_lineDeriv_fw (pderiv top4V P) W₀ d
  obtain ⟨qb₀, hqb₀, hqb₀0⟩ := exists_lineDeriv_fw P W₀ d
  obtain ⟨qa₁, hqa₁, -⟩ := exists_lineDeriv_fw (pderiv top4V P) W₁ d
  obtain ⟨qb₁, hqb₁, -⟩ := exists_lineDeriv_fw P W₁ d
  have hA0' : eval W₀ (pderiv top4V P) = 0 := by rw [hW₀, ← eval_topA]; exact hA0
  have hB0' : eval W₀ P = 0 := by rw [hW₀, ← eval_topB]; exact hB0
  -- the layer identity `A(x₀+1) B(x₀) − B(x₀+1) A(x₀) = Δ = 0` along the weight-2 line
  have hid (s : K) :
      eval (fun v ↦ W₁ v + s * d v) (pderiv top4V P) * eval (fun v ↦ W₀ v + s * d v) P -
        eval (fun v ↦ W₁ v + s * d v) P * eval (fun v ↦ W₀ v + s * d v) (pderiv top4V P) = 0 := by
    rw [hW₀, hW₁, hd, topProfile_add_w2_fw, topProfile_add_w2_fw, ← eval_topA, ← eval_topB,
      ← eval_topA, ← eval_topB,
      (eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ (x₂ + s) x₃).1,
      (eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ (x₂ + s) x₃).2,
      (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ (x₂ + s) x₃).1,
      (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ (x₂ + s) x₃).2,
      eval_allDegA_fw, eval_allDegB_fw, eval_allDegA_fw, eval_allDegB_fw]
    have hΔs := congrArg (MvPolynomial.eval ![x₁, x₂ + s, x₃]) hΔ
    simp only [allDegDisc, map_sub, map_mul, map_zero] at hΔs
    linear_combination hΔs
  set A1 : K := eval W₁ (pderiv top4V P) with hA1
  set B1 : K := eval W₁ P with hB1
  have hR : Polynomial.X * ((Polynomial.C A1 + Polynomial.X * qa₁) * qb₀ -
      (Polynomial.C B1 + Polynomial.X * qb₁) * qa₀) = 0 := by
    refine Polynomial.funext fun s ↦ ?_
    have h := hid s
    rw [hqa₁ s, hqb₀ s, hqb₁ s, hqa₀ s, hA0', hB0'] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero]
    linear_combination h
  have hR0 := (mul_eq_zero.mp hR).resolve_left Polynomial.X_ne_zero
  have h0 := congrArg (Polynomial.eval 0) hR0
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, hqa₀0, hqb₀0] at h0
  have hAbot : layeredGradA P x₀ x₁ x₂ x₃ bot4V = A1 := by
    rw [layeredGradA_bot hMA hA0, hA1, hW₁, eval_topA]
  have hBbot : layeredGradB P x₀ x₁ x₂ x₃ bot4V = B1 := by
    rw [layeredGradB_bot hMA hB0, hB1, hW₁, eval_topB]
  have hsum : ∑ v : Vertex 4, d v * layeredGradG P x₀ x₁ x₂ x₃ v =
      A1 * ∑ v, d v * eval W₀ (pderiv v P) - B1 * ∑ v, d v * eval W₀ (pderiv v (pderiv top4V P)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold layeredGradG
    rw [hAbot, hBbot]
    unfold layeredGradA layeredGradB
    ring
  rw [hsum]
  exact h0

end ZeroSum

section GlobalSlots

variable {K : Type*} [Field K]

/-- `layeredGradG P · v` as a polynomial in `(x₀, x₁, x₂, x₃)`. -/
def layeredGradGPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  layeredGradAPoly P bot4V * layeredGradBPoly P v - layeredGradBPoly P bot4V * layeredGradAPoly P v

theorem eval_layeredGradGPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (layeredGradGPoly P v) = layeredGradG P y₀ y₁ y₂ y₃ v := by
  simp only [layeredGradGPoly, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly]
  rfl

/-- **Density step for a slot with two star conditions.** Suppose that at every generic pole point
with `DA bot ≠ 0`, a nonzero value of `G` at a weight-2 vertex through `n₁` and one at a weight-2
vertex through `n₂` give `TopSlotPropAt P x₁ x₂ x₃ m`. Then `TopSlotPropAt P p q r m` holds at
every triple, or `G` vanishes on all weight-2 vertices through `n₁` at every generic pole point,
or on all weight-2 vertices through `n₂` at every generic pole point. -/
theorem topSlotPropAt_all_or_weight2_stars [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (m n₁ n₂ : Fin 4)
    (hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0 →
      (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₁ = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) →
      (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₂ = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) →
      TopSlotPropAt P x₁ x₂ x₃ m) :
    (∀ p q r : K, TopSlotPropAt P p q r m) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v n₁ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v n₂ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0 := by
  classical
  by_cases hS1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v n₁ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inl hS1)
  by_cases hS2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v n₂ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inr hS2)
  refine Or.inl ?_
  push Not at hS1 hS2
  obtain ⟨x₀, x₁, x₂, x₃, hgen, v₁, hw₁, hv₁, hG₁⟩ := hS1
  obtain ⟨y₀, y₁, y₂, y₃, hgen', v₂, hw₂, hv₂, hG₂⟩ := hS2
  set M₀ : MvPolynomial (Fin 4) K := layeredGradAPoly P bot4V with hM₀
  set M : MvPolynomial (Fin 4) K := M₀ * layeredGradGPoly P v₁ * layeredGradGPoly P v₂ with hM
  have hM₀ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] M₀ = 0 := by
    intro h0
    obtain ⟨t₀, ht₀⟩ := exists_layeredGradA_bot_ne_zero_of_genericPoleTriple hMA hΔ hW0R hgen
    exact ht₀ (by rw [← eval_layeredGradAPoly]; exact h0 _ _ _ t₀ hgen)
  have h1ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] (layeredGradGPoly P v₁) = 0 := fun h0 ↦
    hG₁ (by rw [← eval_layeredGradGPoly]; exact h0 _ _ _ _ hgen)
  have h2ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] (layeredGradGPoly P v₂) = 0 := fun h0 ↦
    hG₂ (by rw [← eval_layeredGradGPoly]; exact h0 _ _ _ _ hgen')
  have hMne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] M = 0 := by
    intro h0
    have hA := (genericPole_eval_eq_zero_or_of_mul (P := P) (M₀ * layeredGradGPoly P v₁)
      (layeredGradGPoly P v₂) (fun z₀ z₁ z₂ z₃ hg ↦ by
        have h := h0 z₀ z₁ z₂ z₃ hg
        rwa [hM, map_mul] at h)).resolve_right h2ne
    have hB := genericPole_eval_eq_zero_or_of_mul (P := P) M₀ (layeredGradGPoly P v₁)
      (fun z₀ z₁ z₂ z₃ hg ↦ by
        have h := hA z₀ z₁ z₂ z₃ hg
        rwa [map_mul] at h)
    rcases hB with hB | hB
    · exact hM₀ne hB
    · exact h1ne hB
  push Not at hMne
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hMne
  intro p q r
  refine topSlotPropAt_all_of_genericPole m M (fun w₀ w₁ w₂ w₃ hg hMw ↦ ?_) hgz hMz p q r
  rw [hM, map_mul, map_mul, hM₀, eval_layeredGradAPoly, eval_layeredGradGPoly,
    eval_layeredGradGPoly] at hMw
  exact hpt w₀ w₁ w₂ w₃ hg (left_ne_zero_of_mul (left_ne_zero_of_mul hMw))
    ⟨v₁, hw₁, hv₁, right_ne_zero_of_mul (left_ne_zero_of_mul hMw)⟩
    ⟨v₂, hw₂, hv₂, right_ne_zero_of_mul hMw⟩

/-- **Slot 1, global form.** In World II: the top solve on every profile does not depend on
slot `1`, or `G` vanishes on the weight-2 vertices through `1` at every generic pole point, or
on the weight-2 vertices through `3` at every generic pole point. -/
theorem topSlotPropAt_one_all_or_weight2_support [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ p q r : K, TopSlotPropAt P p q r 1) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 1 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0 :=
  topSlotPropAt_all_or_weight2_stars hMA hΔ hW0R 1 1 3 fun x₀ x₁ x₂ x₃ hg hα h1 h3 ↦ by
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact topSlotPropAt_one_of_weight2 hMA x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)
      (hcross _ _) hα h1 h3

/-- **Slot 2, global form.** In World II: the top solve on every profile does not depend on
slot `2`, or `G` vanishes on the weight-2 vertices through `2` at every generic pole point, or
on the weight-2 vertices through `0` at every generic pole point. -/
theorem topSlotPropAt_two_all_or_weight2_support [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ p q r : K, TopSlotPropAt P p q r 2) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 2 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0 :=
  topSlotPropAt_all_or_weight2_stars hMA hΔ hW0R 2 2 0 fun x₀ x₁ x₂ x₃ hg hα h2 h0 ↦ by
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact topSlotPropAt_two_of_weight2 hMA x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)
      (hcross _ _) hα h2 h0

private theorem pair_avoiding_12_aux_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 1 = false →
    v 2 = false → v = pairV 0 3 := by
  decide

private theorem pair_avoiding_12_fw (e v : Vertex 4) (he : Cube.weight e = 2) (he1 : e 1 = false)
    (he2 : e 2 = false) (hv : Cube.weight v = 2) (hv1 : v 1 = false) (hv2 : v 2 = false) :
    v = e := by
  rw [pair_avoiding_12_aux_fw e he he1 he2, pair_avoiding_12_aux_fw v hv hv1 hv2]

private theorem pair_avoiding_10_aux_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 1 = false →
    v 0 = false → v = pairV 2 3 := by
  decide

private theorem pair_avoiding_10_fw (e v : Vertex 4) (he : Cube.weight e = 2) (he1 : e 1 = false)
    (he2 : e 0 = false) (hv : Cube.weight v = 2) (hv1 : v 1 = false) (hv2 : v 0 = false) :
    v = e := by
  rw [pair_avoiding_10_aux_fw e he he1 he2, pair_avoiding_10_aux_fw v hv hv1 hv2]

private theorem pair_avoiding_32_aux_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 3 = false →
    v 2 = false → v = pairV 0 1 := by
  decide

private theorem pair_avoiding_32_fw (e v : Vertex 4) (he : Cube.weight e = 2) (he1 : e 3 = false)
    (he2 : e 2 = false) (hv : Cube.weight v = 2) (hv1 : v 3 = false) (hv2 : v 2 = false) :
    v = e := by
  rw [pair_avoiding_32_aux_fw e he he1 he2, pair_avoiding_32_aux_fw v hv hv1 hv2]

private theorem pair_avoiding_30_aux_fw : ∀ v : Vertex 4, Cube.weight v = 2 → v 3 = false →
    v 0 = false → v = pairV 1 2 := by
  decide

private theorem pair_avoiding_30_fw (e v : Vertex 4) (he : Cube.weight e = 2) (he1 : e 3 = false)
    (he2 : e 0 = false) (hv : Cube.weight v = 2) (hv1 : v 3 = false) (hv2 : v 0 = false) :
    v = e := by
  rw [pair_avoiding_30_aux_fw e he he1 he2, pair_avoiding_30_aux_fw v hv hv1 hv2]

/-- **(G), (T₁) or (T₂).** Let `P` be multiaffine with vanishing cross polynomials, `Δ = 0` and
`W₀(REV P) = 0`. Then the weight-2 part of `G` vanishes at every generic pole point, or the top
solve on every profile does not depend on slot `1`, or it does not depend on slot `2`. -/
theorem gradZero_or_slot_one_or_slot_two [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradG P x₀ x₁ x₂ x₃ v₂ = 0) ∨
      (∀ p q r : K, TopSlotPropAt P p q r 1) ∨ ∀ p q r : K, TopSlotPropAt P p q r 2 := by
  classical
  -- two stars with different centres and the zero sum leave nothing
  have key (a b : Fin 4)
      (hun : ∀ e v : Vertex 4, Cube.weight e = 2 → e a = false → e b = false →
        Cube.weight v = 2 → v a = false → v b = false → v = e)
      (ha : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
        Cube.weight v = 2 → v a = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0)
      (hb : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
        Cube.weight v = 2 → v b = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) :
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradG P x₀ x₁ x₂ x₃ v₂ = 0 := by
    intro x₀ x₁ x₂ x₃ hg v₂ hw₂
    by_cases hva : v₂ a = true
    · exact ha x₀ x₁ x₂ x₃ hg v₂ hw₂ hva
    by_cases hvb : v₂ b = true
    · exact hb x₀ x₁ x₂ x₃ hg v₂ hw₂ hvb
    have hva' : v₂ a = false := Bool.eq_false_iff.mpr hva
    have hvb' : v₂ b = false := Bool.eq_false_iff.mpr hvb
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    have hsum := sum_weight2_layeredGradG_eq_zero hMA hΔ x₀ x₁ x₂ x₃ (hpole.1 x₃) (hpole.2 x₃)
    rw [Finset.sum_eq_single v₂] at hsum
    · rwa [if_pos hw₂, one_mul] at hsum
    · intro v _ hv
      by_cases hw : Cube.weight v = 2
      · by_cases hva2 : v a = true
        · rw [ha x₀ x₁ x₂ x₃ hg v hw hva2, mul_zero]
        by_cases hvb2 : v b = true
        · rw [hb x₀ x₁ x₂ x₃ hg v hw hvb2, mul_zero]
        exact absurd (hun v₂ v hw₂ hva' hvb' hw (Bool.eq_false_iff.mpr hva2)
          (Bool.eq_false_iff.mpr hvb2)) hv
      · rw [if_neg hw, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rcases topSlotPropAt_one_all_or_weight2_support hMA hcross hΔ hW0R with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases topSlotPropAt_two_all_or_weight2_support hMA hcross hΔ hW0R with h2 | h2 | h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inl (key 1 2 pair_avoiding_12_fw h1 h2)
    · exact Or.inl (key 1 0 pair_avoiding_10_fw h1 h2)
  · rcases topSlotPropAt_two_all_or_weight2_support hMA hcross hΔ hW0R with h2 | h2 | h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inl (key 3 2 pair_avoiding_32_fw h1 h2)
    · exact Or.inl (key 3 0 pair_avoiding_30_fw h1 h2)

end GlobalSlots

section S2SlotSplit

variable {K : Type*} [Field K]

/-- **OPEN residual of S2, case (T₁).** `Q` is in S2 and the top solve on every profile does not
depend on the weight-3 slot `1`. -/
def HypWorldIIS2SlotOne (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopSlotPropAt Q p q r 1) → False

/-- **OPEN residual of S2, case (T₂).** `Q` is in S2 and the top solve on every profile does not
depend on the weight-3 slot `2`. -/
def HypWorldIIS2SlotTwo (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopSlotPropAt Q p q r 2) → False

/-- **Conditional S2, slot split.** `HypWorldIIS2` follows from the residuals (G), (T₁), (T₂).
All three are open. Case (A) of the fifth split is not needed. -/
theorem hypWorldIIS2_of_slot_split [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSing K) (h1 : HypWorldIIS2SlotOne K) (h2 : HypWorldIIS2SlotTwo K) :
    HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i j
  rcases gradZero_or_slot_one_or_slot_two hC.multiAffine hcross hΔ hW0R with h | h | h
  · exact hG Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h
  · exact h1 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h
  · exact h2 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h

/-- The three residuals of the slot split are together equivalent to `HypWorldIIS2`. -/
theorem hypWorldIIS2_iff_slot_split [IsAlgClosed K] [CharZero K] :
    HypWorldIIS2 K ↔
      HypWorldIIS2FifthSing K ∧ HypWorldIIS2SlotOne K ∧ HypWorldIIS2SlotTwo K :=
  ⟨fun h ↦ ⟨fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1,
      fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1,
      fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1⟩,
    fun h ↦ hypWorldIIS2_of_slot_split h.1 h.2.1 h.2.2⟩

end S2SlotSplit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
