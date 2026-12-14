module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Gen

/-!
# World II, stratum `(1,1)`: `HypN11PiFacetDegAt K 3 2` (lane N11H, generated)

The slot statements of the case `r = 2` at the pair `(3,2)` (configurations found by
`scripts/cas/o1-branch2-w2/n11h_r2_search.py`, the same method as `World2N1N1BoundaryR2ZeroOne`, `…ZeroOneSig`), and the
assembly **`hypN11PiFacetDegAt_3_2`**. `s = singV 2`, `v₁ = pairV 1 2`, `v₂ = pairV 0 2`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Pair32

variable {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}

private theorem sym32_34 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 3 4).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 3 4).val) := by
  decide

private theorem sym32_24 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 2 4).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 2 3).val) := by
  decide

private theorem sym32_23 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 2 3).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 2 4).val) := by
  decide

private theorem sym32_14 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 1 4).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 1 3).val) := by
  decide

private theorem sym32_13 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 1 3).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 1 4).val) := by
  decide

private theorem sym32_12 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 1 2).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 1 2).val) := by
  decide

private theorem sym32_04 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 0 4).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 0 3).val) := by
  decide

private theorem sym32_03 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 0 3).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 0 4).val) := by
  decide

private theorem sym32_02 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 0 2).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 0 2).val) := by
  decide

private theorem sym32_01 : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = (iv2R1 0 1).val ↔ (Fin.insertNth 4 false v : Vertex 5) = (iv2R1 0 1).val) := by
  decide

private theorem sym32_bot : ∀ v : Vertex 4,
    ((Fin.insertNth 3 false v : Vertex 5) = botInitR1.val ↔
      (Fin.insertNth 4 false v : Vertex 5) = botInitR1.val) := by
  decide

/-- The first-order direction of the `τ`-family for slot 2. -/
def fT32m2 (t : K) : Vertex 5 → K := fun y ↦
  (if y = botInitR1.val then t else 0) +
    (if y = (iv2R1 2 4).val then (1 : K) else 0) +
    (if y = (iv2R1 2 3).val then (1 : K) else 0) +
    (if y = (iv2R1 1 2).val then (1 : K) else 0)

theorem slope_fT32m2 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ fT32m2 (-layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) /
      layeredGradA P x₀ x₁ x₂ x₃ bot4V) x.val) j =
      layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j - 1) := by
  rw [h.slope_eq]
  have hα := h.hα
  fin_cases j <;> simp (config := {decide := true}) [fT32m2] <;> field_simp <;> ring

theorem N_fT32m2 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (t : K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ fT32m2 t x.val) j (pairV 1 2) -
      lower4 (fun x : InitialVertex 4 ↦ fT32m2 t x.val) j (pairV 0 2) = ![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j := by
  rw [h.N_eq]
  fin_cases j <;> simp (config := {decide := true}) [fT32m2] <;> norm_num

def colsT32m2 : Fin 3 → InitialVertex 4 := ![iv2R1 2 3, iv2R1 1 3, iv2R1 1 2]


/-- **Pair `(3,2)`, `r = 2`, `β ≠ 0`: slot 2.** -/
theorem slot2_32_tau [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 2 := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fT32m2 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ∈ ({0, 1, 3, 4} : Finset (Fin 5))
  let Sp := tauSp (k := 3) σ
  let Tp := tauTp (K := K) colsT32m2
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown Sp Tp
  have hinj : Function.Injective (colOf colsT32m2) := colOf_injective (by decide) (by decide)
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (β * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j - 1)) := by
    rw [famSlope_tau, slope_fT32m2 h]
  have hBN : ∀ j, blown j → (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j : K) = 1 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hBN' : ∀ j, ¬ blown j → (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j : K) - 1 ≠ 0 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, hBN j hj, sub_self, mul_zero, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 0 2) Sp j = C (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j) := by
    rw [famN_tau, N_fT32m2 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : blown j
    · simp only [pa, famPa, if_pos hj]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
    · simp only [pa, famPa, if_neg hj, hfS]
      exact C_ne_zero.mpr (mul_ne_zero hβ (hBN' j hj))
  refine slotAbs_full (isMultiAffine_topA h.hMA x₁ x₂ x₃ 2)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 2) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    ?_ ?_
  · have e1 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    have e2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [show ∀ p q r t : MvPolynomial (Option (Fin 3)) K, p * q - r * t ≠ 0 ↔ r * t - p * q ≠ 0 from fun p q r t ↦ by rw [ne_eq, ne_eq, sub_eq_zero, sub_eq_zero, eq_comm]]
    rw [fam_diff_mixed P x₀ x₁ x₂ x₃ c _ _ blown _ _ (show blown 3 by decide) (show ¬ blown 2 by decide)]
    rw [hN]
    simp only [famPa, show ¬ blown 2 by decide, if_false, hfS]
    rw [← map_pow, ← map_mul, ← map_mul, ne_eq, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero h.hc (pow_ne_zero _ (by rw [hBN 3 (by decide)]; exact one_ne_zero)))
      (mul_ne_zero hβ (hBN' 2 (by decide)))
  · refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : blown F) (i : Fin 3) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] F) ^ 2 * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m2 i then (1 : K) else 0) F) := by
      rw [family_jac_blown hF]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 0 2) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m2 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hF, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul]
      ring
    have hcf (i : Fin 3) : blown (slotCommonFace 2 i) := by revert i; decide
    simp only [hent _ (hcf _)]
    have s_0_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 0 then (1 : K) else 0) 0 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_1_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 1 then (1 : K) else 0) 0 =
        -layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_2_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 2 then (1 : K) else 0) 0 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_0_1 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 0 then (1 : K) else 0) 1 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_1_1 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 1 then (1 : K) else 0) 1 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_2_1 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 2 then (1 : K) else 0) 1 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_0_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 0 then (1 : K) else 0) 4 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_1_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 1 then (1 : K) else 0) 4 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    have s_2_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m2 2 then (1 : K) else 0) 4 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m2]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 1 = 1 by decide, show slotCommonFace 2 2 = 4 by decide, s_0_0, s_1_0, s_2_0, s_0_1, s_1_1, s_2_1, s_0_4, s_1_4, s_2_4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hne : c * α * β ≠ 0 := mul_ne_zero (mul_ne_zero h.hc hα) hβ
    intro h0
    apply pow_ne_zero 3 hne
    have h1 : (-1 : K) * (c * α * β) ^ 3 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

/-- The first-order direction of the `τ`-family for slot 1. -/
def fT32m1 (t : K) : Vertex 5 → K := fun y ↦
  (if y = botInitR1.val then t else 0) +
    (if y = (iv2R1 2 4).val then (1 : K) else 0) +
    (if y = (iv2R1 2 3).val then (1 : K) else 0) +
    (if y = (iv2R1 1 2).val then (1 : K) else 0)

theorem slope_fT32m1 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ fT32m1 (-layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) /
      layeredGradA P x₀ x₁ x₂ x₃ bot4V) x.val) j =
      layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j - 1) := by
  rw [h.slope_eq]
  have hα := h.hα
  fin_cases j <;> simp (config := {decide := true}) [fT32m1] <;> field_simp <;> ring

theorem N_fT32m1 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (t : K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ fT32m1 t x.val) j (pairV 1 2) -
      lower4 (fun x : InitialVertex 4 ↦ fT32m1 t x.val) j (pairV 0 2) = ![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j := by
  rw [h.N_eq]
  fin_cases j <;> simp (config := {decide := true}) [fT32m1] <;> norm_num

def colsT32m1 : Fin 2 → InitialVertex 4 := ![iv2R1 2 3, iv2R1 1 2]

theorem fT32m1_sym (t : K) (v : Vertex 4) (_ : v ≠ top4V) :
    fT32m1 t (Fin.insertNth 3 false v) = fT32m1 t (Fin.insertNth 4 false v) := by
  simp only [fT32m1, sym32_bot v, sym32_34 v, sym32_24 v, sym32_23 v, sym32_14 v, sym32_13 v, sym32_12 v, sym32_04 v, sym32_03 v, sym32_02 v, sym32_01 v]
  try ring


/-- **Pair `(3,2)`, `r = 2`, `β ≠ 0`: slot 1.** -/
theorem slot1_32_tau [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) (y : Fin 4 → K) (hy : y 2 = y 3) (c' : K) :
    eval (update y 1 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 1 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fT32m1 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ∈ ({0, 1, 3, 4} : Finset (Fin 5))
  let Sp := tauSp (k := 2) σ
  let Tp := tauTp (K := K) colsT32m1
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown Sp Tp
  have hinj : Function.Injective (colOf colsT32m1) := colOf_injective (by decide) (by decide)
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (β * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j - 1)) := by
    rw [famSlope_tau, slope_fT32m1 h]
  have hBN : ∀ j, blown j → (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j : K) = 1 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hBN' : ∀ j, ¬ blown j → (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j : K) - 1 ≠ 0 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, hBN j hj, sub_self, mul_zero, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 0 2) Sp j = C (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] j) := by
    rw [famN_tau, N_fT32m1 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : blown j
    · simp only [pa, famPa, if_pos hj]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
    · simp only [pa, famPa, if_neg hj, hfS]
      exact C_ne_zero.mpr (mul_ne_zero hβ (hBN' j hj))
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown Sp Tp
    (i := 3) (i' := 4) (by simp [blown])
    (fun v ↦ by simp only [Sp, lowerPolyR2_tauSp, σ, lower4_ident _ (fT32m1_sym _) v])
    (h.Tp_ident Tp (by decide) (by decide) (by decide) (by decide))
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 1)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 1) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    1 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (1 : Fin 4).succAbove 1 = 2 by decide,
          show (1 : Fin 4).succAbove 2 = 3 by decide]
        exact hy) c'
  · rw [show slotCommonFace 1 1 = 3 by decide, show slotCommonFace 1 2 = 4 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · have e1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    have e2 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_mixed P x₀ x₁ x₂ x₃ c _ _ blown _ _ (show blown 1 by decide) (show ¬ blown 2 by decide)]
    rw [hN]
    simp only [famPa, show ¬ blown 2 by decide, if_false, hfS]
    rw [← map_pow, ← map_mul, ← map_mul, ne_eq, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero h.hc (pow_ne_zero _ (by rw [hBN 1 (by decide)]; exact one_ne_zero)))
      (mul_ne_zero hβ (hBN' 2 (by decide)))
  · refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : blown F) (i : Fin 2) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * (![(1 : K), (1 : K), (0 : K), (1 : K), (1 : K)] F) ^ 2 * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m1 i then (1 : K) else 0) F) := by
      rw [family_jac_blown hF]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 0 2) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m1 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hF, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul]
      ring
    have hcf (i : Fin 2) : blown (slotCommonFace 1 (![1, 0] i)) := by revert i; decide
    simp only [hent _ (hcf _)]
    have s_0_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m1 0 then (1 : K) else 0) 3 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m1]
    have s_1_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m1 1 then (1 : K) else 0) 3 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m1]
    have s_0_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m1 0 then (1 : K) else 0) 0 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m1]
    have s_1_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m1 1 then (1 : K) else 0) 0 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m1]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, show slotCommonFace 1 1 = 3 by decide, show slotCommonFace 1 0 = 0 by decide, s_0_3, s_1_3, s_0_0, s_1_0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hne : c * α * β ≠ 0 := mul_ne_zero (mul_ne_zero h.hc hα) hβ
    intro h0
    apply pow_ne_zero 2 hne
    have h1 : (-1 : K) * (c * α * β) ^ 2 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

/-- The first-order direction of the `τ`-family for slot 0. -/
def fT32m0 (t : K) : Vertex 5 → K := fun y ↦
  (if y = botInitR1.val then t else 0) +
    (if y = (iv2R1 2 4).val then (1 : K) else 0) +
    (if y = (iv2R1 2 3).val then (1 : K) else 0) +
    (if y = (iv2R1 1 4).val then (1 : K) else 0) +
    (if y = (iv2R1 1 3).val then (1 : K) else 0) +
    (if y = (iv2R1 1 2).val then (1 : K) else 0)

theorem slope_fT32m0 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ fT32m0 (-layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) /
      layeredGradA P x₀ x₁ x₂ x₃ bot4V) x.val) j =
      layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) * (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j - 1) := by
  rw [h.slope_eq]
  have hα := h.hα
  fin_cases j <;> simp (config := {decide := true}) [fT32m0] <;> field_simp <;> ring

theorem N_fT32m0 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2)) (t : K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ fT32m0 t x.val) j (pairV 1 2) -
      lower4 (fun x : InitialVertex 4 ↦ fT32m0 t x.val) j (pairV 0 2) = ![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j := by
  rw [h.N_eq]
  fin_cases j <;> simp (config := {decide := true}) [fT32m0] <;> norm_num

def colsT32m0 : Fin 2 → InitialVertex 4 := ![iv2R1 1 3, iv2R1 1 2]

theorem fT32m0_sym (t : K) (v : Vertex 4) (_ : v ≠ top4V) :
    fT32m0 t (Fin.insertNth 3 false v) = fT32m0 t (Fin.insertNth 4 false v) := by
  simp only [fT32m0, sym32_bot v, sym32_34 v, sym32_24 v, sym32_23 v, sym32_14 v, sym32_13 v, sym32_12 v, sym32_04 v, sym32_03 v, sym32_02 v, sym32_01 v]
  try ring


/-- **Pair `(3,2)`, `r = 2`, `β ≠ 0`: slot 0.** -/
theorem slot0_32_tau [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) (y : Fin 4 → K) (hy : y 2 = y 3) (c' : K) :
    eval (update y 0 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 0 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fT32m0 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ∈ ({1, 2, 3, 4} : Finset (Fin 5))
  let Sp := tauSp (k := 2) σ
  let Tp := tauTp (K := K) colsT32m0
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown Sp Tp
  have hinj : Function.Injective (colOf colsT32m0) := colOf_injective (by decide) (by decide)
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (β * (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j - 1)) := by
    rw [famSlope_tau, slope_fT32m0 h]
  have hBN : ∀ j, blown j → (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j : K) = 1 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hBN' : ∀ j, ¬ blown j → (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j : K) - 1 ≠ 0 := by
    intro j hj; fin_cases j <;> simp_all [blown] <;> norm_num
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, hBN j hj, sub_self, mul_zero, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 0 2) Sp j = C (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] j) := by
    rw [famN_tau, N_fT32m0 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : blown j
    · simp only [pa, famPa, if_pos hj]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
    · simp only [pa, famPa, if_neg hj, hfS]
      exact C_ne_zero.mpr (mul_ne_zero hβ (hBN' j hj))
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown Sp Tp
    (i := 3) (i' := 4) (by simp [blown])
    (fun v ↦ by simp only [Sp, lowerPolyR2_tauSp, σ, lower4_ident _ (fT32m0_sym _) v])
    (h.Tp_ident Tp (by decide) (by decide) (by decide) (by decide))
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 0)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 0) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    1 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (0 : Fin 4).succAbove 1 = 2 by decide,
          show (0 : Fin 4).succAbove 2 = 3 by decide]
        exact hy) c'
  · rw [show slotCommonFace 0 1 = 3 by decide, show slotCommonFace 0 2 = 4 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · have e1 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
    have e2 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [show ∀ p q r t : MvPolynomial (Option (Fin 2)) K, p * q - r * t ≠ 0 ↔ r * t - p * q ≠ 0 from fun p q r t ↦ by rw [ne_eq, ne_eq, sub_eq_zero, sub_eq_zero, eq_comm]]
    rw [fam_diff_mixed P x₀ x₁ x₂ x₃ c _ _ blown _ _ (show blown 1 by decide) (show ¬ blown 0 by decide)]
    rw [hN]
    simp only [famPa, show ¬ blown 0 by decide, if_false, hfS]
    rw [← map_pow, ← map_mul, ← map_mul, ne_eq, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero h.hc (pow_ne_zero _ (by rw [hBN 1 (by decide)]; exact one_ne_zero)))
      (mul_ne_zero hβ (hBN' 0 (by decide)))
  · refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : blown F) (i : Fin 2) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * (![(0 : K), (1 : K), (1 : K), (1 : K), (1 : K)] F) ^ 2 * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m0 i then (1 : K) else 0) F) := by
      rw [family_jac_blown hF]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 0 2) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = colsT32m0 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hF, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ hinj, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul]
      ring
    have hcf (i : Fin 2) : blown (slotCommonFace 0 (![1, 0] i)) := by revert i; decide
    simp only [hent _ (hcf _)]
    have s_0_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m0 0 then (1 : K) else 0) 3 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m0]
    have s_1_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m0 1 then (1 : K) else 0) 3 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m0]
    have s_0_2 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m0 0 then (1 : K) else 0) 2 =
        layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m0]
    have s_1_2 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colsT32m0 1 then (1 : K) else 0) 2 =
        0 := by
      rw [h.slope_col]; simp (config := {decide := true}) [colsT32m0]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, show slotCommonFace 0 1 = 3 by decide, show slotCommonFace 0 0 = 2 by decide, s_0_3, s_1_3, s_0_2, s_1_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hne : c * α * β ≠ 0 := mul_ne_zero (mul_ne_zero h.hc hα) hβ
    intro h0
    apply pow_ne_zero 2 hne
    have h1 : (-1 : K) * (c * α * β) ^ 2 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)


/-- The directions of the `σ`-family for slot 2. -/
def dS32m2 : Fin 3 → Vertex 5 → K := ![fun y ↦ (if y = (iv2R1 2 3).val then (1 : K) else 0), fun y ↦ (if y = (iv2R1 1 3).val then (1 : K) else 0), fun y ↦ (if y = (iv2R1 1 2).val then (1 : K) else 0)]


/-- **Pair `(3,2)`, `r = 2`, `β = 0`: slot 2.** -/
theorem slot2_32_sig [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) :
    TopSlotPropAt P x₁ x₂ x₃ 2 := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 3 → Vertex 5 → K := dS32m2
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_init]; fin_cases i <;> simp (config := {decide := true}) [d, dS32m2]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, dS32m2]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero' h d
  have hNpoly (F : Fin 5) : famN (pairV 1 2) (pairV 0 2) (sigSp d) F = rename some (∑ i,
      C (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))) * X i) :=
    famN_sig d _ _ h.h1t h.h2t F
  refine slotAbs_full (isMultiAffine_topA h.hMA x₁ x₂ x₃ 2)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 2) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    ?_ ?_
  · have e1 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    have e2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    refine mul_ne_zero (C_ne_zero.mpr h.hc) fun h0 ↦ ?_
    set ρ := MvPolynomial.eval (vT ![(0 : K), (0 : K), (1 : K)] 0 ∘ some) (sigRho P x₀ x₁ x₂ x₃ d 2)
    have hev := congrArg (MvPolynomial.eval (vT ![(0 : K), (0 : K), (1 : K)] ((1 - ρ) / α))) h0
    have hpaZ : MvPolynomial.eval (vT ![(0 : K), (0 : K), (1 : K)] ((1 - ρ) / α))
        (famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp 2) = α * 1 := by
      simp only [famPa, blown, if_true, famKappa_sig, map_mul, map_add, eval_C, eval_X,
        eval_rename]
      have hX : MvPolynomial.eval (vT ![(0 : K), (0 : K), (1 : K)] ((1 - ρ) / α) ∘ some) (sigRho P x₀ x₁ x₂ x₃ d 2) = ρ :=
        rfl
      rw [hX]
      simp only [vT]
      field_simp
      ring
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, hNpoly, hNpoly, map_zero, hpaZ] at hev
    simp (config := {decide := true}) only [eval_rename, map_sum, map_mul, map_add, eval_C, eval_X,
      Fin.sum_univ_three, d, dS32m2, vT, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true, if_false] at hev
    ring_nf at hev
    norm_num at hev
    try exact hα hev
    try exact hα (by simpa using hev)
  · set û : Fin 3 → K := ![(1 : K), (2 : K), (1 : K)] with hû
    let F : Fin 3 → Fin 5 := fun r ↦ slotCommonFace 2 r
    let n : Fin 5 → Fin 3 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))
    let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp (config := {decide := true}) only [A, n, d, dS32m2, F, û, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true, if_false, show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 1 = 1 by decide, show slotCommonFace 2 2 = 4 by decide]
      intro h0
      apply pow_ne_zero 3 (mul_ne_zero h.hc (pow_ne_zero 2 hα))
      have h1 : (-8 : K) * (c * α ^ 2) ^ 3 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    obtain ⟨T, hT, -⟩ := exists_T_det_ne_zero A B hA 1 one_ne_zero
    refine ⟨vT û T, fun i ↦ some i, ?_⟩
    have hM : (Matrix.of fun r i : Fin 3 ↦ MvPolynomial.eval (vT û T)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))) =
        T • A + B := by
      ext r i
      have := sigFam_jac_affine (P := P) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (c := c)
        h.h1t h.h2t d (F r) i (vT û T)
      simp only at this
      rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [pa, pb, blown]
      rw [this, update_vT]
      simp only [A, B, Matrix.of_apply, vT, pa, pb, blown, n]
      rfl
    exact hM ▸ hT

/-- The directions of the `σ`-family for slot 1. -/
def dS32m1 : Fin 2 → Vertex 5 → K := ![fun y ↦ (if y = (iv2R1 2 4).val then (1 : K) else 0) + (if y = (iv2R1 2 3).val then (1 : K) else 0), fun y ↦ (if y = (iv2R1 1 2).val then (1 : K) else 0)]

theorem dS32m1_sym (q : Fin 2) (v : Vertex 4) (_ : v ≠ top4V) :
    dS32m1 (K := K) q (Fin.insertNth 3 false v) = dS32m1 q (Fin.insertNth 4 false v) := by
  fin_cases q <;> simp only [dS32m1, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] <;> simp only [sym32_bot v, sym32_34 v, sym32_24 v, sym32_23 v, sym32_14 v, sym32_13 v, sym32_12 v, sym32_04 v, sym32_03 v, sym32_02 v, sym32_01 v] <;> try ring


/-- **Pair `(3,2)`, `r = 2`, `β = 0`: slot 1.** -/
theorem slot1_32_sig [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) (y : Fin 4 → K) (hy : y 2 = y 3) (c' : K) :
    eval (update y 1 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 1 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 2 → Vertex 5 → K := dS32m1
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_init]; fin_cases i <;> simp (config := {decide := true}) [d, dS32m1]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, dS32m1]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero' h d
  have hNpoly (F : Fin 5) : famN (pairV 1 2) (pairV 0 2) (sigSp d) F = rename some (∑ i,
      C (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))) * X i) :=
    famN_sig d _ _ h.h1t h.h2t F
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown (sigSp d) sigTp
    (i := 3) (i' := 4) Iff.rfl (sigSp_ident d (fun q v hv ↦ dS32m1_sym q v hv))
    (h.Tp_ident sigTp (by decide) (by decide) (by decide) (by decide))
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 1)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 1) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    1 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (1 : Fin 4).succAbove 1 = 2 by decide,
          show (1 : Fin 4).succAbove 2 = 3 by decide]
        exact hy) c'
  · rw [show slotCommonFace 1 1 = 3 by decide, show slotCommonFace 1 2 = 4 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · have e1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    have e2 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    have hZ : famN (pairV 1 2) (pairV 0 2) (sigSp d) 2 = 0 := by
      rw [hNpoly]; simp (config := {decide := true}) [d, dS32m1]
    have hNZ : famN (pairV 1 2) (pairV 0 2) (sigSp d) 1 ≠ 0 := by
      refine ne_zero_of_pderiv_ne_zero (some 0) ?_
      rw [hNpoly, pderiv_rename (Option.some_injective _), map_sum]
      simp (config := {decide := true}) [d, dS32m1, Fin.sum_univ_two, pderiv_X]
    rw [hZ]
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_ne_zero]
    exact mul_ne_zero (C_ne_zero.mpr h.hc) (mul_ne_zero (pow_ne_zero _ hNZ) (hpa _))
  · set û : Fin 2 → K := ![(1 : K), (1 : K)] with hû
    let F : Fin 2 → Fin 5 := fun r ↦ slotCommonFace 1 (![1, 0] r)
    let n : Fin 5 → Fin 2 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp (config := {decide := true}) only [A, n, d, dS32m1, F, û, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_true, if_false, show slotCommonFace 1 1 = 3 by decide, show slotCommonFace 1 0 = 0 by decide]
      intro h0
      apply pow_ne_zero 2 (mul_ne_zero h.hc (pow_ne_zero 2 hα))
      have h1 : (-4 : K) * (c * α ^ 2) ^ 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    obtain ⟨T, hT, -⟩ := exists_T_det_ne_zero A B hA 1 one_ne_zero
    refine ⟨vT û T, fun i ↦ some i, ?_⟩
    have hM : (Matrix.of fun r i : Fin 2 ↦ MvPolynomial.eval (vT û T)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))) =
        T • A + B := by
      ext r i
      have := sigFam_jac_affine (P := P) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (c := c)
        h.h1t h.h2t d (F r) i (vT û T)
      simp only at this
      rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [pa, pb, blown]
      rw [this, update_vT]
      simp only [A, B, Matrix.of_apply, vT, pa, pb, blown, n]
      rfl
    exact hM ▸ hT

/-- The directions of the `σ`-family for slot 0. -/
def dS32m0 : Fin 2 → Vertex 5 → K := ![fun y ↦ (if y = (iv2R1 1 4).val then (1 : K) else 0) + (if y = (iv2R1 1 3).val then (1 : K) else 0), fun y ↦ (if y = (iv2R1 1 2).val then (1 : K) else 0)]

theorem dS32m0_sym (q : Fin 2) (v : Vertex 4) (_ : v ≠ top4V) :
    dS32m0 (K := K) q (Fin.insertNth 3 false v) = dS32m0 q (Fin.insertNth 4 false v) := by
  fin_cases q <;> simp only [dS32m0, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] <;> simp only [sym32_bot v, sym32_34 v, sym32_24 v, sym32_23 v, sym32_14 v, sym32_13 v, sym32_12 v, sym32_04 v, sym32_03 v, sym32_02 v, sym32_01 v] <;> try ring


/-- **Pair `(3,2)`, `r = 2`, `β = 0`: slot 0.** -/
theorem slot0_32_sig [CharZero K] (h : R2Point P x₀ x₁ x₂ x₃ c (singV 2) (pairV 1 2) (pairV 0 2))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) (y : Fin 4 → K) (hy : y 2 = y 3) (c' : K) :
    eval (update y 0 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 0 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 2 → Vertex 5 → K := dS32m0
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_init]; fin_cases i <;> simp (config := {decide := true}) [d, dS32m0]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, dS32m0]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero' h d
  have hNpoly (F : Fin 5) : famN (pairV 1 2) (pairV 0 2) (sigSp d) F = rename some (∑ i,
      C (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))) * X i) :=
    famN_sig d _ _ h.h1t h.h2t F
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 0 2) blown (sigSp d) sigTp
    (i := 3) (i' := 4) Iff.rfl (sigSp_ident d (fun q v hv ↦ dS32m0_sym q v hv))
    (h.Tp_ident sigTp (by decide) (by decide) (by decide) (by decide))
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 0)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 0) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    1 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (0 : Fin 4).succAbove 1 = 2 by decide,
          show (0 : Fin 4).succAbove 2 = 3 by decide]
        exact hy) c'
  · rw [show slotCommonFace 0 1 = 3 by decide, show slotCommonFace 0 2 = 4 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · have e1 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
    have e2 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    have hZ : famN (pairV 1 2) (pairV 0 2) (sigSp d) 1 = 0 := by
      rw [hNpoly]; simp (config := {decide := true}) [d, dS32m0]
    have hNZ : famN (pairV 1 2) (pairV 0 2) (sigSp d) 0 ≠ 0 := by
      refine ne_zero_of_pderiv_ne_zero (some 0) ?_
      rw [hNpoly, pderiv_rename (Option.some_injective _), map_sum]
      simp (config := {decide := true}) [d, dS32m0, Fin.sum_univ_two, pderiv_X]
    rw [hZ]
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_ne_zero]
    exact mul_ne_zero (C_ne_zero.mpr h.hc) (mul_ne_zero (pow_ne_zero _ hNZ) (hpa _))
  · set û : Fin 2 → K := ![(1 : K), (1 : K)] with hû
    let F : Fin 2 → Fin 5 := fun r ↦ slotCommonFace 0 (![1, 0] r)
    let n : Fin 5 → Fin 2 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 0 2))
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp (config := {decide := true}) only [A, n, d, dS32m0, F, û, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_true, if_false, show slotCommonFace 0 1 = 3 by decide, show slotCommonFace 0 0 = 2 by decide]
      intro h0
      apply pow_ne_zero 2 (mul_ne_zero h.hc (pow_ne_zero 2 hα))
      have h1 : (-4 : K) * (c * α ^ 2) ^ 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    obtain ⟨T, hT, -⟩ := exists_T_det_ne_zero A B hA 1 one_ne_zero
    refine ⟨vT û T, fun i ↦ some i, ?_⟩
    have hM : (Matrix.of fun r i : Fin 2 ↦ MvPolynomial.eval (vT û T)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))) =
        T • A + B := by
      ext r i
      have := sigFam_jac_affine (P := P) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (c := c)
        h.h1t h.h2t d (F r) i (vT û T)
      simp only at this
      rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [pa, pb, blown]
      rw [this, update_vT]
      simp only [A, B, Matrix.of_apply, vT, pa, pb, blown, n]
      rfl
    exact hM ▸ hT

private theorem pairCases32 : ∀ u : Vertex 4, Cube.weight u = 2 → u 3 = false → u 2 = true →
    u = pairV 1 2 ∨ u = pairV 0 2 := by decide


/-- **Kernel-checked: `HypN11PiFacetDegAt K 3 2`.** -/
theorem hypN11PiFacetDegAt_3_2 [IsAlgClosed K] [CharZero K] : HypN11PiFacetDegAt K 3 2 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' hdeg
  obtain ⟨v, hv, hv0, hv1, hGv⟩ := hdeg
  obtain ⟨b', c, M, hbv, hb2, hb0, hb1, -, hc, hM, hpt⟩ :=
    layeredGradA_R1_shape_of_degHyp hQ hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' hv hv0 hv1 hGv
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA := hcand.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hcand.consistent
  have hvb : (v = pairV 1 2 ∧ b' = pairV 0 2) ∨ (v = pairV 0 2 ∧ b' = pairV 1 2) := by
    rcases pairCases32 v hv hv0 hv1 with rfl | rfl <;>
      rcases pairCases32 b' hb2 hb0 hb1 with rfl | rfl
    · exact absurd rfl hbv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hbv
  have hdata : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      R2Point Q x₀ x₁ x₂ x₃ (MvPolynomial.eval ![x₁, x₂, x₃] c) (singV 2) (pairV 1 2) (pairV 0 2) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    obtain ⟨hA0, hB0, hDA, hG, hcx, -, hsh, hsum⟩ := hpt x₀ x₁ x₂ x₃ hg hMx
    refine ⟨hMA, hcross, hA0, hB0, hG, hDA, hcx, ?_, ?_, ?_, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    · rw [hc]
      rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ring
    · intro w h1 h2 h3 h4
      rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsh w h1 h2 h3 h4
      · exact hsh w h1 h2 h4 h3
    · rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsum
      · linear_combination hsum
  have hWx : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt Q x₁ x₂ x₃ 2 ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c' : K,
        eval (update y 1 c') (topB Q x₁ x₂ x₃) * eval y (topA Q x₁ x₂ x₃) =
          eval y (topB Q x₁ x₂ x₃) * eval (update y 1 c') (topA Q x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c' : K,
        eval (update y 0 c') (topB Q x₁ x₂ x₃) * eval y (topA Q x₁ x₂ x₃) =
          eval y (topB Q x₁ x₂ x₃) * eval (update y 0 c') (topA Q x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    have hd := hdata x₀ x₁ x₂ x₃ hg hMx
    by_cases hβ : layeredGradA Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
    · exact ⟨slot2_32_sig hd hβ, slot1_32_sig hd hβ, slot0_32_sig hd hβ⟩
    · exact ⟨slot2_32_tau hd hβ, slot1_32_tau hd hβ, slot0_32_tau hd hβ⟩
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  have SF : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_all_of_genericPole 2 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have SA (y : Fin 4 → K) (hy : y 2 = y 3) (c' p q r : K) :=
    cross_all_of_genericPole M (update y 1 c') y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c') hgz hMz p q r
  have SB (y : Fin 4 → K) (hy : y 2 = y 3) (c' p q r : K) :=
    cross_all_of_genericPole M (update y 0 c') y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c') hgz hMz p q r
  intro b x₁ x₂ u u' h0
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have hupd (a b c d e : K) :
      update (![a, b, c, d] : Fin 4 → K) 0 e = ![e, b, c, d] ∧
        update (![a, b, c, d] : Fin 4 → K) 1 e = ![a, e, c, d] ∧
        update (![a, b, c, d] : Fin 4 → K) 2 e = ![a, b, e, d] ∧
        update (![a, b, c, d] : Fin 4 → K) 3 e = ![a, b, c, e] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp [Function.update])
  have hconst : (![φ, φ, φ, φ] : Fin 4 → K) = fun _ ↦ φ := by funext i; fin_cases i <;> rfl
  have key := crossΞ_zero_of_poleLimits_rev (A := topA Q b x₁ x₂) (B := topB Q b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 2) (isMultiAffine_topB hMA _ _ _ 2) (φ := φ)
    (by rw [hconst]; exact hA)
    (fun τ a ↦ by
      have h := SA ![φ, a, τ, τ] rfl φ b x₁ x₂
      rw [(hupd φ a τ τ φ).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b'' ↦ by
      have h := SB ![b'', a, τ, τ] rfl φ b x₁ x₂
      rw [(hupd b'' a τ τ φ).1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b'' ↦ by
      have h := SF b x₁ x₂ ![b'', a, τ, τ] φ
      rw [(hupd b'' a τ τ φ).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h0
  unfold crossΞ at key
  exact sub_eq_zero.mp key

end R2Pair32

end IntegrableSystems.BHCC.GlobalO1Branch2W2

