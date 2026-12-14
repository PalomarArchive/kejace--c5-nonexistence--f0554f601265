module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2

/-!
# World II: the boundary slots `0` and `3` for weight-2 perturbations (lane L7i)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`.

Setting of `World2S2FifthSlotW2`: `W = (x₀, x₁, x₂, x₃)` is a layered zero of the top pair of a
multiaffine `P`, and `G = layeredGradG P x₀ x₁ x₂ x₃`. Write `g_ab = G (pairV a b)`. Along the
directions `e_bot + e_Q` (`Q` a weight-2 initial vertex) the general slot lemma gives:

* `topSlotPropAt_zero_of_weight2`: if `α₃ ≠ 0`, `G` is nonzero at weight-2 vertices through `0`,
  through `2` and through `3`, and not (`g01 = g23 = 0`, `g03 = −g02`, `g13 = −g12`), then the top
  solve on the profile `(x₁, x₂, x₃)` does not depend on slot `0`;
* `topSlotPropAt_three_of_weight2`: the mirror statement for slot `3` (vertices through `3`, `1`
  and `0`; exceptional set `g01 = g23 = 0`, `g03 = −g13`, `g02 = −g12`).

Unlike slots `1` and `2`, the three Jacobian columns are here three different weight-2 initial
vertices. The entries of each column are computed by `decide` (lemmas `colM_R_AB_fb`), and the
`3 × 3` minors by `ring` (lemmas `det_*_fb`).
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

private theorem weight_insertNth_false_fb : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i false v : Vertex 5) = Cube.weight v := by
  decide

private theorem ext0_single_fb (w : InitialVertex 4) (x : Vertex 5) :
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
private theorem faceSum_single_fb (w : InitialVertex 4) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single w (1 : K)) j v * D v =
      if w.val j = false then D (Fin.removeNth j w.val) else 0 := by
  classical
  have hterm (v : Vertex 4) : lower4 (Pi.single w (1 : K)) j v =
      if (Fin.insertNth j false v : Vertex 5) = w.val then 1 else 0 := ext0_single_fb w _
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

private theorem faceSum_add_fb (σ₁ σ₂ : InitialData 4 K) (j : Fin 5) (D : Vertex 4 → K) :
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
private def botInit_fb : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- The weight-2 initial vertex that lower face `k` sees at the weight-2 vertex `v`. -/
private def pairInit_fb (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) : InitialVertex 4 :=
  ⟨Fin.insertNth k false v, by rw [weight_insertNth_false_fb, hv]; decide⟩

private theorem faceSum_bot_fb (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single botInit_fb (1 : K)) j v * D v = D bot4V := by
  rw [faceSum_single_fb, if_pos (show botInit_fb.val j = false from rfl)]
  rfl

private theorem faceSum_pair_same_fb (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2)
    (D : Vertex 4 → K) :
    ∑ v', lower4 (Pi.single (pairInit_fb k v hv) (1 : K)) k v' * D v' = D v := by
  have hsame : (pairInit_fb k v hv).val k = false := by simp [pairInit_fb]
  rw [faceSum_single_fb, if_pos hsame]
  simp [pairInit_fb]

private theorem faceSum_pair_of_true_fb (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2)
    (k' : Fin 5) (D : Vertex 4 → K) (h : (Fin.insertNth k false v : Vertex 5) k' = true) :
    ∑ v', lower4 (Pi.single (pairInit_fb k v hv) (1 : K)) k' v' * D v' = 0 := by
  rw [faceSum_single_fb, if_neg]
  intro hf
  have h' : (Fin.insertNth k false v : Vertex 5) k' = false := hf
  rw [h] at h'
  exact Bool.noConfusion h'

/-- The pair `{a, b}` of the five-cube (`a ≠ b` in all uses). -/
private def pair5_fb (a b : Fin 5) : Vertex 5 := fun x ↦ decide (x = a) || decide (x = b)

private theorem weight_pair5_fb : ∀ a : Fin 5, ∀ b : Fin 5, Cube.weight (pair5_fb a b) < 4 := by
  decide

/-- The pair `{a, b}` as an initial vertex of the five-cube. -/
private def pairI_fb (a b : Fin 5) : InitialVertex 4 := ⟨pair5_fb a b, weight_pair5_fb a b⟩

/-! ### The column entries

`colM_R_AB_fb`: the entry of the column `e_{AB}` in row `R` (lower face `slotCommonFace M R`).
Face `f` sees the pair `{a, b}` iff `f ∉ {a, b}`, at the 4-cube pair of the positions of `a`, `b`
in `{0, …, 4} ∖ {f}`. -/

private theorem col0_0_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 1).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 0 1).val =
    pairV 0 1 by decide)

private theorem col0_0_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 0 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 2).val (slotCommonFace 0 0) = false)
    by decide)]

private theorem col0_0_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 3).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 0 3).val =
    pairV 0 2 by decide)

private theorem col0_0_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 4).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 0 4).val =
    pairV 0 3 by decide)

private theorem col0_0_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 0 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 2).val (slotCommonFace 0 0) = false)
    by decide)]

private theorem col0_0_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 3).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 1 3).val =
    pairV 1 2 by decide)

private theorem col0_0_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 4).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 1 4).val =
    pairV 1 3 by decide)

private theorem col0_0_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 0 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 3).val (slotCommonFace 0 0) = false)
    by decide)]

private theorem col0_0_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 0 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 4).val (slotCommonFace 0 0) = false)
    by decide)]

private theorem col0_0_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 0 0) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 3 4).val (slotCommonFace 0 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 0) (pairI_fb 3 4).val =
    pairV 2 3 by decide)

private theorem col0_1_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 1).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 0 1).val =
    pairV 0 1 by decide)

private theorem col0_1_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 2).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 0 2).val =
    pairV 0 2 by decide)

private theorem col0_1_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 0 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 3).val (slotCommonFace 0 1) = false)
    by decide)]

private theorem col0_1_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 4).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 0 4).val =
    pairV 0 3 by decide)

private theorem col0_1_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 2).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 1 2).val =
    pairV 1 2 by decide)

private theorem col0_1_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 0 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 3).val (slotCommonFace 0 1) = false)
    by decide)]

private theorem col0_1_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 4).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 1 4).val =
    pairV 1 3 by decide)

private theorem col0_1_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 0 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 3).val (slotCommonFace 0 1) = false)
    by decide)]

private theorem col0_1_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 0 1) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 4).val (slotCommonFace 0 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 1) (pairI_fb 2 4).val =
    pairV 2 3 by decide)

private theorem col0_1_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 0 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 3 4).val (slotCommonFace 0 1) = false)
    by decide)]

private theorem col0_2_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 1).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 0 1).val =
    pairV 0 1 by decide)

private theorem col0_2_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 2).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 0 2).val =
    pairV 0 2 by decide)

private theorem col0_2_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 3).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 0 3).val =
    pairV 0 3 by decide)

private theorem col0_2_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 0 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 4).val (slotCommonFace 0 2) = false)
    by decide)]

private theorem col0_2_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 2).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 1 2).val =
    pairV 1 2 by decide)

private theorem col0_2_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 3).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 1 3).val =
    pairV 1 3 by decide)

private theorem col0_2_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 0 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 4).val (slotCommonFace 0 2) = false)
    by decide)]

private theorem col0_2_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 0 2) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 3).val (slotCommonFace 0 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 0 2) (pairI_fb 2 3).val =
    pairV 2 3 by decide)

private theorem col0_2_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 0 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 4).val (slotCommonFace 0 2) = false)
    by decide)]

private theorem col0_2_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 0 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 3 4).val (slotCommonFace 0 2) = false)
    by decide)]

private theorem col3_0_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 3 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 1).val (slotCommonFace 3 0) = false)
    by decide)]

private theorem col3_0_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 3 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 2).val (slotCommonFace 3 0) = false)
    by decide)]

private theorem col3_0_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 3 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 3).val (slotCommonFace 3 0) = false)
    by decide)]

private theorem col3_0_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 3 0) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 4).val (slotCommonFace 3 0) = false)
    by decide)]

private theorem col3_0_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 2).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 1 2).val =
    pairV 0 1 by decide)

private theorem col3_0_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 3).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 1 3).val =
    pairV 0 2 by decide)

private theorem col3_0_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 4).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 1 4).val =
    pairV 0 3 by decide)

private theorem col3_0_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 3).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 2 3).val =
    pairV 1 2 by decide)

private theorem col3_0_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 4).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 2 4).val =
    pairV 1 3 by decide)

private theorem col3_0_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 3 0) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 3 4).val (slotCommonFace 3 0) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 0) (pairI_fb 3 4).val =
    pairV 2 3 by decide)

private theorem col3_1_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 3 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 1).val (slotCommonFace 3 1) = false)
    by decide)]

private theorem col3_1_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 2).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 0 2).val =
    pairV 0 1 by decide)

private theorem col3_1_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 3).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 0 3).val =
    pairV 0 2 by decide)

private theorem col3_1_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 4).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 0 4).val =
    pairV 0 3 by decide)

private theorem col3_1_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 3 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 2).val (slotCommonFace 3 1) = false)
    by decide)]

private theorem col3_1_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 3 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 3).val (slotCommonFace 3 1) = false)
    by decide)]

private theorem col3_1_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 3 1) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 4).val (slotCommonFace 3 1) = false)
    by decide)]

private theorem col3_1_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 3).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 2 3).val =
    pairV 1 2 by decide)

private theorem col3_1_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 2 4).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 2 4).val =
    pairV 1 3 by decide)

private theorem col3_1_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 3 1) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 3 4).val (slotCommonFace 3 1) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 1) (pairI_fb 3 4).val =
    pairV 2 3 by decide)

private theorem col3_2_01_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 1) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 0 1) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 1).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 0 1).val =
    pairV 0 1 by decide)

private theorem col3_2_02_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 2) (1 : K)) (slotCommonFace 3 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 0 2).val (slotCommonFace 3 2) = false)
    by decide)]

private theorem col3_2_03_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 3) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 0 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 3).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 0 3).val =
    pairV 0 2 by decide)

private theorem col3_2_04_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 0 4) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 0 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 0 4).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 0 4).val =
    pairV 0 3 by decide)

private theorem col3_2_12_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 2) (1 : K)) (slotCommonFace 3 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 1 2).val (slotCommonFace 3 2) = false)
    by decide)]

private theorem col3_2_13_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 3) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 1 2) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 3).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 1 3).val =
    pairV 1 2 by decide)

private theorem col3_2_14_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 1 4) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 1 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 1 4).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 1 4).val =
    pairV 1 3 by decide)

private theorem col3_2_23_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 3) (1 : K)) (slotCommonFace 3 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 3).val (slotCommonFace 3 2) = false)
    by decide)]

private theorem col3_2_24_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 2 4) (1 : K)) (slotCommonFace 3 2) v * D v =
      0 := by
  rw [faceSum_single_fb, if_neg (show ¬ ((pairI_fb 2 4).val (slotCommonFace 3 2) = false)
    by decide)]

private theorem col3_2_34_fb (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single (pairI_fb 3 4) (1 : K)) (slotCommonFace 3 2) v * D v =
      D (pairV 2 3) := by
  rw [faceSum_single_fb, if_pos (show (pairI_fb 3 4).val (slotCommonFace 3 2) = false
    by decide)]
  exact congrArg D (show Fin.removeNth (slotCommonFace 3 2) (pairI_fb 3 4).val =
    pairV 2 3 by decide)


end FaceSums

section BoundarySlots

variable {K : Type*} [Field K]

/-- The Jacobian matrix of the three common limit values at `e_bot` (with `D` in place of `G`),
for the columns `e_{ι c}`. -/
private def jacD_fb (D : Vertex 4 → K) (m : Fin 4) (ι : Fin 3 → InitialVertex 4) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c : Fin 3 ↦ ∑ v, lower4 (Pi.single (ι c) (1 : K)) (slotCommonFace m r) v * D v

private theorem det_s0_a_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 3 4, pairI_fb 2 4, pairI_fb 2 3]).det =
      D (pairV 2 3) * D (pairV 2 3) * D (pairV 2 3) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_34_fb, col0_0_24_fb, col0_0_23_fb, col0_1_34_fb,
    col0_1_24_fb, col0_1_23_fb, col0_2_34_fb, col0_2_24_fb, col0_2_23_fb]
  ring

private theorem det_s0_b000_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 2, pairI_fb 0 3, pairI_fb 0 4]).det =
      D (pairV 0 2) * D (pairV 0 3) * (D (pairV 0 2) + D (pairV 0 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_02_fb, col0_0_03_fb, col0_0_04_fb, col0_1_02_fb,
    col0_1_03_fb, col0_1_04_fb, col0_2_02_fb, col0_2_03_fb, col0_2_04_fb]
  ring

private theorem det_s0_b001_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 2, pairI_fb 0 3, pairI_fb 1 4]).det =
      D (pairV 0 2) * D (pairV 1 3) * (D (pairV 0 2) + D (pairV 0 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_02_fb, col0_0_03_fb, col0_0_14_fb, col0_1_02_fb,
    col0_1_03_fb, col0_1_14_fb, col0_2_02_fb, col0_2_03_fb, col0_2_14_fb]
  ring

private theorem det_s0_b010_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 2, pairI_fb 1 3, pairI_fb 0 4]).det =
      D (pairV 0 2) * D (pairV 0 3) * (D (pairV 1 2) + D (pairV 1 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_02_fb, col0_0_13_fb, col0_0_04_fb, col0_1_02_fb,
    col0_1_13_fb, col0_1_04_fb, col0_2_02_fb, col0_2_13_fb, col0_2_04_fb]
  ring

private theorem det_s0_b011_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 2, pairI_fb 1 3, pairI_fb 1 4]).det =
      D (pairV 0 2) * D (pairV 1 3) * (D (pairV 1 2) + D (pairV 1 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_02_fb, col0_0_13_fb, col0_0_14_fb, col0_1_02_fb,
    col0_1_13_fb, col0_1_14_fb, col0_2_02_fb, col0_2_13_fb, col0_2_14_fb]
  ring

private theorem det_s0_b100_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 1 2, pairI_fb 0 3, pairI_fb 0 4]).det =
      D (pairV 1 2) * D (pairV 0 3) * (D (pairV 0 2) + D (pairV 0 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_12_fb, col0_0_03_fb, col0_0_04_fb, col0_1_12_fb,
    col0_1_03_fb, col0_1_04_fb, col0_2_12_fb, col0_2_03_fb, col0_2_04_fb]
  ring

private theorem det_s0_b101_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 1 2, pairI_fb 0 3, pairI_fb 1 4]).det =
      D (pairV 1 2) * D (pairV 1 3) * (D (pairV 0 2) + D (pairV 0 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_12_fb, col0_0_03_fb, col0_0_14_fb, col0_1_12_fb,
    col0_1_03_fb, col0_1_14_fb, col0_2_12_fb, col0_2_03_fb, col0_2_14_fb]
  ring

private theorem det_s0_b110_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 1 2, pairI_fb 1 3, pairI_fb 0 4]).det =
      D (pairV 1 2) * D (pairV 0 3) * (D (pairV 1 2) + D (pairV 1 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_12_fb, col0_0_13_fb, col0_0_04_fb, col0_1_12_fb,
    col0_1_13_fb, col0_1_04_fb, col0_2_12_fb, col0_2_13_fb, col0_2_04_fb]
  ring

private theorem det_s0_b111_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 1 2, pairI_fb 1 3, pairI_fb 1 4]).det =
      D (pairV 1 2) * D (pairV 1 3) * (D (pairV 1 2) + D (pairV 1 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_12_fb, col0_0_13_fb, col0_0_14_fb, col0_1_12_fb,
    col0_1_13_fb, col0_1_14_fb, col0_2_12_fb, col0_2_13_fb, col0_2_14_fb]
  ring

private theorem det_s0_c0_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 1, pairI_fb 0 2, pairI_fb 0 3]).det =
      D (pairV 0 1) * D (pairV 0 2) * D (pairV 0 3) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_01_fb, col0_0_02_fb, col0_0_03_fb, col0_1_01_fb,
    col0_1_02_fb, col0_1_03_fb, col0_2_01_fb, col0_2_02_fb, col0_2_03_fb]
  ring

private theorem det_s0_c1_fb (D : Vertex 4 → K) :
    (jacD_fb D 0 ![pairI_fb 0 1, pairI_fb 1 2, pairI_fb 1 3]).det =
      D (pairV 0 1) * D (pairV 1 2) * D (pairV 1 3) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col0_0_01_fb, col0_0_12_fb, col0_0_13_fb, col0_1_01_fb,
    col0_1_12_fb, col0_1_13_fb, col0_2_01_fb, col0_2_12_fb, col0_2_13_fb]
  ring

private theorem det_s3_a_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 1 2, pairI_fb 0 2, pairI_fb 0 1]).det =
      D (pairV 0 1) * D (pairV 0 1) * D (pairV 0 1) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_12_fb, col3_0_02_fb, col3_0_01_fb, col3_1_12_fb,
    col3_1_02_fb, col3_1_01_fb, col3_2_12_fb, col3_2_02_fb, col3_2_01_fb]
  ring

private theorem det_s3_b222_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 3, pairI_fb 1 3, pairI_fb 0 3]).det =
      -(D (pairV 1 2) * D (pairV 0 2) * (D (pairV 0 2) + D (pairV 1 2))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_23_fb, col3_0_13_fb, col3_0_03_fb, col3_1_23_fb,
    col3_1_13_fb, col3_1_03_fb, col3_2_23_fb, col3_2_13_fb, col3_2_03_fb]
  ring

private theorem det_s3_b223_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 3, pairI_fb 1 3, pairI_fb 0 4]).det =
      -(D (pairV 1 2) * D (pairV 0 3) * (D (pairV 0 2) + D (pairV 1 2))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_23_fb, col3_0_13_fb, col3_0_04_fb, col3_1_23_fb,
    col3_1_13_fb, col3_1_04_fb, col3_2_23_fb, col3_2_13_fb, col3_2_04_fb]
  ring

private theorem det_s3_b232_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 3, pairI_fb 1 4, pairI_fb 0 3]).det =
      -(D (pairV 1 2) * D (pairV 0 2) * (D (pairV 0 3) + D (pairV 1 3))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_23_fb, col3_0_14_fb, col3_0_03_fb, col3_1_23_fb,
    col3_1_14_fb, col3_1_03_fb, col3_2_23_fb, col3_2_14_fb, col3_2_03_fb]
  ring

private theorem det_s3_b233_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 3, pairI_fb 1 4, pairI_fb 0 4]).det =
      -(D (pairV 1 2) * D (pairV 0 3) * (D (pairV 0 3) + D (pairV 1 3))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_23_fb, col3_0_14_fb, col3_0_04_fb, col3_1_23_fb,
    col3_1_14_fb, col3_1_04_fb, col3_2_23_fb, col3_2_14_fb, col3_2_04_fb]
  ring

private theorem det_s3_b322_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 4, pairI_fb 1 3, pairI_fb 0 3]).det =
      -(D (pairV 1 3) * D (pairV 0 2) * (D (pairV 0 2) + D (pairV 1 2))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_24_fb, col3_0_13_fb, col3_0_03_fb, col3_1_24_fb,
    col3_1_13_fb, col3_1_03_fb, col3_2_24_fb, col3_2_13_fb, col3_2_03_fb]
  ring

private theorem det_s3_b323_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 4, pairI_fb 1 3, pairI_fb 0 4]).det =
      -(D (pairV 1 3) * D (pairV 0 3) * (D (pairV 0 2) + D (pairV 1 2))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_24_fb, col3_0_13_fb, col3_0_04_fb, col3_1_24_fb,
    col3_1_13_fb, col3_1_04_fb, col3_2_24_fb, col3_2_13_fb, col3_2_04_fb]
  ring

private theorem det_s3_b332_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 4, pairI_fb 1 4, pairI_fb 0 3]).det =
      -(D (pairV 1 3) * D (pairV 0 2) * (D (pairV 0 3) + D (pairV 1 3))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_24_fb, col3_0_14_fb, col3_0_03_fb, col3_1_24_fb,
    col3_1_14_fb, col3_1_03_fb, col3_2_24_fb, col3_2_14_fb, col3_2_03_fb]
  ring

private theorem det_s3_b333_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 2 4, pairI_fb 1 4, pairI_fb 0 4]).det =
      -(D (pairV 1 3) * D (pairV 0 3) * (D (pairV 0 3) + D (pairV 1 3))) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_24_fb, col3_0_14_fb, col3_0_04_fb, col3_1_24_fb,
    col3_1_14_fb, col3_1_04_fb, col3_2_24_fb, col3_2_14_fb, col3_2_04_fb]
  ring

private theorem det_s3_c2_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 3 4, pairI_fb 2 3, pairI_fb 1 3]).det =
      -(D (pairV 0 2) * D (pairV 1 2) * D (pairV 2 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_34_fb, col3_0_23_fb, col3_0_13_fb, col3_1_34_fb,
    col3_1_23_fb, col3_1_13_fb, col3_2_34_fb, col3_2_23_fb, col3_2_13_fb]
  ring

private theorem det_s3_c3_fb (D : Vertex 4 → K) :
    (jacD_fb D 3 ![pairI_fb 3 4, pairI_fb 2 4, pairI_fb 1 4]).det =
      -(D (pairV 0 3) * D (pairV 1 3) * D (pairV 2 3)) := by
  rw [Matrix.det_fin_three]
  simp only [jacD_fb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    col3_0_34_fb, col3_0_24_fb, col3_0_14_fb, col3_1_34_fb,
    col3_1_24_fb, col3_1_14_fb, col3_2_34_fb, col3_2_24_fb, col3_2_14_fb]
  ring

/-- **Slot lemma from a Jacobian witness with three columns.** At a layered zero with
`DA bot ≠ 0`: if `G` is nonzero at a weight-2 vertex through `m` and, for some three initial
vertices `ι`, the matrix `jacD G m ι` has nonzero determinant, then the top solve does not depend
on slot `m`. -/
private theorem slot_of_jacD_fb [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hm : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v m = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (ι : Fin 3 → InitialVertex 4) (hdet : (jacD_fb (layeredGradG P x₀ x₁ x₂ x₃) m ι).det ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ m := by
  classical
  refine topSlotPropAt_of_layeredZero_of_slotWitness hMA x₀ x₁ x₂ x₃ hA0 hB0 m hcross
    (fun j ↦ ⟨Pi.single botInit_fb 1, ?_⟩) ?_ ?_
  · rw [layeredSlopeForm, faceSum_bot_fb]
    exact hα
  · obtain ⟨v, hw, hvm, hG⟩ := hm
    refine ⟨fun w ↦ (Pi.single botInit_fb (1 : K) : InitialData 4 K) w +
      (Pi.single (pairInit_fb m.castSucc v hw) (1 : K) : InitialData 4 K) w, ?_⟩
    have htrue : (Fin.insertNth m.castSucc false v : Vertex 5) m.succ = true := by
      rw [← Fin.succAbove_castSucc_self m, Fin.insertNth_apply_succAbove]
      exact hvm
    simp only [layeredSlopeForm, layeredConstForm, faceSum_add_fb, faceSum_bot_fb,
      faceSum_pair_same_fb,
      (fun D ↦ faceSum_pair_of_true_fb m.castSucc v hw m.succ D htrue), add_zero]
    intro h
    apply hG
    unfold layeredGradG
    linear_combination h
  · refine ⟨Pi.single botInit_fb 1, ι, ?_⟩
    have hM : (Matrix.of fun r c : Fin 3 ↦
        layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInit_fb 1) (slotCommonFace m r) *
            layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1) (slotCommonFace m r) -
          layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single botInit_fb 1) (slotCommonFace m r) *
            layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1) (slotCommonFace m r)) =
        jacD_fb (layeredGradG P x₀ x₁ x₂ x₃) m ι := by
      ext r c
      simp only [jacD_fb, Matrix.of_apply, layeredSlopeForm, layeredConstForm, faceSum_bot_fb]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold layeredGradG
      ring
    rw [hM]
    exact hdet

private theorem pairs_through_zero_fb : ∀ v : Vertex 4, Cube.weight v = 2 → v 0 = true →
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 := by
  decide

private theorem pairs_through_one_fb : ∀ v : Vertex 4, Cube.weight v = 2 → v 1 = true →
    v = pairV 0 1 ∨ v = pairV 1 2 ∨ v = pairV 1 3 := by
  decide

private theorem pairs_through_two_fb : ∀ v : Vertex 4, Cube.weight v = 2 → v 2 = true →
    v = pairV 0 2 ∨ v = pairV 1 2 ∨ v = pairV 2 3 := by
  decide

private theorem pairs_through_three_fb : ∀ v : Vertex 4, Cube.weight v = 2 → v 3 = true →
    v = pairV 0 3 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  decide

/-- **Slot 0 from weight-2 directions.** At a layered zero of the top pair with `DA bot ≠ 0`: if
`G = DA bot · DB − DB bot · DA` is nonzero at weight-2 vertices through `0`, through `2` and
through `3`, and not (`g01 = g23 = 0`, `g03 = −g02`, `g13 = −g12`), then the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `0`. -/
theorem topSlotPropAt_zero_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hcross : crossPoly4 (polyFn P) (0 : Fin 4).castSucc (0 : Fin 4).succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (h0 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 0 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h2 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 2 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h3 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 3 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (hL : ¬ (layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2))) :
    TopSlotPropAt P x₁ x₂ x₃ 0 := by
  have key : ∀ ι : Fin 3 → InitialVertex 4,
      (jacD_fb (layeredGradG P x₀ x₁ x₂ x₃) 0 ι).det ≠ 0 → TopSlotPropAt P x₁ x₂ x₃ 0 :=
    fun ι h ↦ slot_of_jacD_fb hMA x₀ x₁ x₂ x₃ hA0 hB0 0 hcross hα h0 ι h
  set G := layeredGradG P x₀ x₁ x₂ x₃ with hGdef
  by_cases g23 : G (pairV 2 3) = 0
  swap
  · exact key _ (by rw [det_s0_a_fb]; exact mul_ne_zero (mul_ne_zero g23 g23) g23)
  have hx : G (pairV 0 2) ≠ 0 ∨ G (pairV 1 2) ≠ 0 := by
    obtain ⟨v, hw, hv, hGv⟩ := h2
    rcases pairs_through_two_fb v hw hv with rfl | rfl | rfl
    · exact Or.inl hGv
    · exact Or.inr hGv
    · exact absurd g23 hGv
  have hz : G (pairV 0 3) ≠ 0 ∨ G (pairV 1 3) ≠ 0 := by
    obtain ⟨v, hw, hv, hGv⟩ := h3
    rcases pairs_through_three_fb v hw hv with rfl | rfl | rfl
    · exact Or.inl hGv
    · exact Or.inr hGv
    · exact absurd g23 hGv
  by_cases y0 : G (pairV 0 2) + G (pairV 0 3) = 0
  · by_cases y1 : G (pairV 1 2) + G (pairV 1 3) = 0
    · have g01 : G (pairV 0 1) ≠ 0 := fun h ↦
        hL ⟨h, g23, by linear_combination y0, by linear_combination y1⟩
      rcases hx with hx | hx
      · have h03 : G (pairV 0 3) ≠ 0 := fun h ↦ hx (by linear_combination y0 - h)
        exact key _ (by rw [det_s0_c0_fb]; exact mul_ne_zero (mul_ne_zero g01 hx) h03)
      · have h13 : G (pairV 1 3) ≠ 0 := fun h ↦ hx (by linear_combination y1 - h)
        exact key _ (by rw [det_s0_c1_fb]; exact mul_ne_zero (mul_ne_zero g01 hx) h13)
    · rcases hx with hx | hx <;> rcases hz with hz | hz
      · exact key _ (by rw [det_s0_b010_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y1)
      · exact key _ (by rw [det_s0_b011_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y1)
      · exact key _ (by rw [det_s0_b110_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y1)
      · exact key _ (by rw [det_s0_b111_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y1)
  · rcases hx with hx | hx <;> rcases hz with hz | hz
    · exact key _ (by rw [det_s0_b000_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y0)
    · exact key _ (by rw [det_s0_b001_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y0)
    · exact key _ (by rw [det_s0_b100_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y0)
    · exact key _ (by rw [det_s0_b101_fb]; exact mul_ne_zero (mul_ne_zero hx hz) y0)

/-- **Slot 3 from weight-2 directions.** At a layered zero of the top pair with `DA bot ≠ 0`: if
`G = DA bot · DB − DB bot · DA` is nonzero at weight-2 vertices through `3`, through `1` and
through `0`, and not (`g01 = g23 = 0`, `g03 = −g13`, `g02 = −g12`), then the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `3`. -/
theorem topSlotPropAt_three_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hcross : crossPoly4 (polyFn P) (3 : Fin 4).castSucc (3 : Fin 4).succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (h3 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 3 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h1 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 1 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (h0 : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v 0 = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0)
    (hL : ¬ (layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ∧
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2))) :
    TopSlotPropAt P x₁ x₂ x₃ 3 := by
  have key : ∀ ι : Fin 3 → InitialVertex 4,
      (jacD_fb (layeredGradG P x₀ x₁ x₂ x₃) 3 ι).det ≠ 0 → TopSlotPropAt P x₁ x₂ x₃ 3 :=
    fun ι h ↦ slot_of_jacD_fb hMA x₀ x₁ x₂ x₃ hA0 hB0 3 hcross hα h3 ι h
  set G := layeredGradG P x₀ x₁ x₂ x₃ with hGdef
  by_cases g01 : G (pairV 0 1) = 0
  swap
  · exact key _ (by rw [det_s3_a_fb]; exact mul_ne_zero (mul_ne_zero g01 g01) g01)
  have hs : G (pairV 1 2) ≠ 0 ∨ G (pairV 1 3) ≠ 0 := by
    obtain ⟨v, hw, hv, hGv⟩ := h1
    rcases pairs_through_one_fb v hw hv with rfl | rfl | rfl
    · exact absurd g01 hGv
    · exact Or.inl hGv
    · exact Or.inr hGv
  have ht : G (pairV 0 2) ≠ 0 ∨ G (pairV 0 3) ≠ 0 := by
    obtain ⟨v, hw, hv, hGv⟩ := h0
    rcases pairs_through_zero_fb v hw hv with rfl | rfl | rfl
    · exact absurd g01 hGv
    · exact Or.inl hGv
    · exact Or.inr hGv
  by_cases u3 : G (pairV 0 3) + G (pairV 1 3) = 0
  · by_cases u2 : G (pairV 0 2) + G (pairV 1 2) = 0
    · have g23 : G (pairV 2 3) ≠ 0 := fun h ↦
        hL ⟨g01, h, by linear_combination u3, by linear_combination u2⟩
      rcases hs with hs | hs
      · have h02 : G (pairV 0 2) ≠ 0 := fun h ↦ hs (by linear_combination u2 - h)
        exact key _ (by
          rw [det_s3_c2_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h02 hs) g23))
      · have h03 : G (pairV 0 3) ≠ 0 := fun h ↦ hs (by linear_combination u3 - h)
        exact key _ (by
          rw [det_s3_c3_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h03 hs) g23))
    · rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact key _ (by
          rw [det_s3_b222_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u2))
      · exact key _ (by
          rw [det_s3_b223_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u2))
      · exact key _ (by
          rw [det_s3_b322_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u2))
      · exact key _ (by
          rw [det_s3_b323_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u2))
  · rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact key _ (by
        rw [det_s3_b232_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u3))
    · exact key _ (by
        rw [det_s3_b233_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u3))
    · exact key _ (by
        rw [det_s3_b332_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u3))
    · exact key _ (by
        rw [det_s3_b333_fb]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs ht) u3))

end BoundarySlots

end IntegrableSystems.BHCC.GlobalO1Branch2W2
