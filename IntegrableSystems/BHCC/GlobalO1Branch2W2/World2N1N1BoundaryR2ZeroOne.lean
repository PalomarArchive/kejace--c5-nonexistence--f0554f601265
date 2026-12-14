module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Point

/-!
# World II, stratum `(1,1)`, pair `(0,1)`, case `r = 2`: the slot statements (lane N11H, step 4)

Pointwise slot statements of Lemma 15.7 (`crossΞ_zero_of_slots`) at one generic pole point with
the data `R2Point` (`s = singV 1`, `v₁ = pairV 1 2`, `v₂ = pairV 1 3`).

Case `β = DA v₁ ≠ 0` (`β′ ≢ 0` of §15.4): the first-order direction
`σ_A = −(β/α) e_∅ + e_{23} + e_{12} + e_{02}` blows up the lower faces `0, 1, 3, 4` (each with
`N = 1`) and not face `2`; the second-order direction varies in `τ_∅, τ_{23}, τ_{14}, τ_{13}`.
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

section R2ZeroOne

variable {K : Type*} [Field K]

/-- The first-order direction `σ_A` (as a function of the five-cube vertex). -/
def fA01 (t : K) : Vertex 5 → K := fun y ↦
  if y = botInitR1.val then t
  else if y = (iv2R1 2 3).val ∨ y = (iv2R1 1 2).val ∨ y = (iv2R1 0 2).val then 1 else 0

/-- The coordinate directions of `τ` for slot 1. -/
def cols01S1 : Fin 3 → InitialVertex 4 := ![iv2R1 2 3, iv2R1 1 4, iv2R1 1 3]

theorem colOf_cols01S1_injective : Function.Injective (colOf cols01S1) :=
  colOf_injective (by decide) (by decide)

variable {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}

/-- Slopes of `σ_A`. -/
theorem slope_fA01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3)) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ fA01 (-layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) /
      layeredGradA P x₀ x₁ x₂ x₃ bot4V) x.val) j =
      if j = 2 then -layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) else 0 := by
  rw [h.slope_eq]
  have hα := h.hα
  fin_cases j <;> simp (config := {decide := true}) [fA01] <;> field_simp <;> ring

/-- Weight-2 differences of `σ_A`. -/
theorem N_fA01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3)) (t : K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ fA01 t x.val) j (pairV 1 2) -
      lower4 (fun x : InitialVertex 4 ↦ fA01 t x.val) j (pairV 1 3) =
      if j = 2 then 0 else 1 := by
  rw [h.N_eq]
  fin_cases j <;> simp (config := {decide := true}) [fA01]

/-- Slopes of the coordinate directions `e_{23}`, `e_{14}`, `e_{13}` along faces `0, 3, 4`. -/
theorem slope_col01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (w : InitialVertex 4) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = w then (1 : K) else 0) j =
      ((if (Fin.insertNth j false (singV 1) : Vertex 5) = w.val then (1 : K) else 0) *
          layeredGradA P x₀ x₁ x₂ x₃ (singV 1) +
        ((if (Fin.insertNth j false (pairV 1 2) : Vertex 5) = w.val then (1 : K) else 0) -
          (if (Fin.insertNth j false (pairV 1 3) : Vertex 5) = w.val then (1 : K) else 0)) *
          layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2)) +
        (if (Fin.insertNth j false bot4V : Vertex 5) = w.val then (1 : K) else 0) *
          layeredGradA P x₀ x₁ x₂ x₃ bot4V := by
  refine (h.slope_col_eq w j).trans ((h.slope_eq (fun y : Vertex 5 ↦ if y = w.val then (1 : K) else 0) j).trans ?_)
  ring

/-- **Pair `(0,1)`, `r = 2`, `β ≠ 0`: slot 1.** The top solve does not depend on slot `1`. -/
theorem slot1_zeroOne_tau [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) : TopSlotPropAt P x₁ x₂ x₃ 1 := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fA01 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ≠ 2
  let Sp := tauSp (k := 3) σ
  let Tp := tauTp (K := K) cols01S1
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown Sp Tp
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (if j = 2 then -β else 0) := by
    rw [famSlope_tau, slope_fA01 h]
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, if_neg hj, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S1_injective]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 1 3) Sp j = C (if j = 2 then 0 else 1) := by
    rw [famN_tau, N_fA01 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : j = 2
    · simp only [pa, famPa, blown, hj, ne_eq, not_true_eq_false, if_false, hfS, if_true]
      exact C_ne_zero.mpr (neg_ne_zero.mpr hβ)
    · simp only [pa, famPa, blown, ne_eq, hj, not_false_eq_true, if_true]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
  refine slotAbs_full (isMultiAffine_topA h.hMA x₁ x₂ x₃ 1) (isMultiAffine_topB h.hMA x₁ x₂ x₃ 1)
    pa pb hpa one_ne_zero (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown
      _ _ (h.hcross _ _) u hu) ?_ ?_
  · -- `z 1 ≢ z 2`
    have e1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    have e2 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
    rw [e1, e2]
    have hb1 : blown 1 := by decide
    have hb2 : ¬ blown 2 := by simp [blown]
    simp only [pb, pa, famPb, famPa, if_pos hb1, if_neg hb2, hN, hfS]
    simp only [show (1 : Fin 5) = 2 ↔ False by decide, if_false, if_true]
    intro h0
    have h1 : (C c * C (1 : K) ^ 2 * C (-β) : MvPolynomial (Option (Fin 3)) K) = 0 := by
      linear_combination h0
    simp only [← map_pow, ← map_mul, C_eq_zero, one_pow, mul_one] at h1
    exact mul_ne_zero h.hc (neg_ne_zero.mpr hβ) h1
  · -- the Jacobian of the three common values `z 0, z 3, z 4` in `τ_{23}, τ_{14}, τ_{13}`
    refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : F ≠ 2) (i : Fin 3) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S1 i then (1 : K) else 0) F) := by
      have hb : blown F := hF
      rw [family_jac_blown hb]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 1 3) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S1 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hb, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S1_injective, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN, if_neg hF]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul, one_pow, one_mul]
      ring
    have hcf (i : Fin 3) : slotCommonFace 1 i ≠ 2 := by revert i; decide
    simp only [hent _ (hcf _)]
    have s_0_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 0 then (1 : K) else 0) 0 =
        β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_1_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 1 then (1 : K) else 0) 0 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_2_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 2 then (1 : K) else 0) 0 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_0_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 0 then (1 : K) else 0) 3 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_1_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 1 then (1 : K) else 0) 3 =
        -β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_2_3 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 2 then (1 : K) else 0) 3 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_0_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 0 then (1 : K) else 0) 4 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_1_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 1 then (1 : K) else 0) 4 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    have s_2_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S1 2 then (1 : K) else 0) 4 =
        -β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S1, β]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, show slotCommonFace 1 0 = 0 by decide,
      show slotCommonFace 1 1 = 3 by decide, show slotCommonFace 1 2 = 4 by decide, s_0_0, s_1_0, s_2_0, s_0_3, s_1_3, s_2_3, s_0_4, s_1_4, s_2_4]
    ring_nf
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα))
      (pow_ne_zero _ hβ))


/-! ### Faces `0` and `1` see the same data -/

theorem lowerPolyR2_congr {ι : Type*} (S : InitialVertex 4 → MvPolynomial ι K) {j j' : Fin 5}
    {v : Vertex 4} (hv : (Fin.insertNth j false v : Vertex 5) = Fin.insertNth j' false v) :
    lowerPolyR2 S j v = lowerPolyR2 S j' v := by
  unfold lowerPolyR2
  by_cases h1 : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4
  · have h2 : Cube.weight (Fin.insertNth j' false v : Vertex 5) < 4 := hv ▸ h1
    rw [dif_pos h1, dif_pos h2]
    congr 1
    exact Subtype.ext hv
  · have h2 : ¬ Cube.weight (Fin.insertNth j' false v : Vertex 5) < 4 := hv ▸ h1
    rw [dif_neg h1, dif_neg h2]

/-- Two faces with the same data along the family have the same limit values. -/
theorem fam_ident {ι : Type*} (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ c : K)
    (v₁ v₂ : Vertex 4) (blown : Fin 5 → Prop) [DecidablePred blown]
    (Sp Tp : InitialVertex 4 → MvPolynomial ι K) {i i' : Fin 5} (hb : blown i ↔ blown i')
    (hS : ∀ v, lowerPolyR2 Sp i v = lowerPolyR2 Sp i' v)
    (hT : ∀ v, layeredGradA P x₀ x₁ x₂ x₃ v ≠ 0 → lowerPolyR2 Tp i v = lowerPolyR2 Tp i' v) :
    famPa P x₀ x₁ x₂ x₃ blown Sp Tp i = famPa P x₀ x₁ x₂ x₃ blown Sp Tp i' ∧
      famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp i = famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp i' := by
  have hSl : famSlope P x₀ x₁ x₂ x₃ Sp i = famSlope P x₀ x₁ x₂ x₃ Sp i' := by
    simp only [famSlope, hS]
  have hSfun : lowerPolyR2 Sp i = lowerPolyR2 Sp i' := funext hS
  have hK : famKappa P x₀ x₁ x₂ x₃ Sp Tp i = famKappa P x₀ x₁ x₂ x₃ Sp Tp i' := by
    have hsum : ∑ v, lowerPolyR2 Tp i v * C (layeredGradA P x₀ x₁ x₂ x₃ v) =
        ∑ v, lowerPolyR2 Tp i' v * C (layeredGradA P x₀ x₁ x₂ x₃ v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : layeredGradA P x₀ x₁ x₂ x₃ v = 0
      · rw [hv, map_zero, mul_zero, mul_zero]
      · rw [hT v hv]
    simp only [famKappa]
    rw [hsum, hSfun]
  have hN : famN v₁ v₂ Sp i = famN v₁ v₂ Sp i' := by simp only [famN, hS]
  have hPa : famPa P x₀ x₁ x₂ x₃ blown Sp Tp i = famPa P x₀ x₁ x₂ x₃ blown Sp Tp i' := by
    unfold famPa
    by_cases h1 : blown i
    · rw [if_pos h1, if_pos (hb.mp h1), hK]
    · rw [if_neg h1, if_neg (fun h2 ↦ h1 (hb.mpr h2)), hSl]
  refine ⟨hPa, ?_⟩
  unfold famPb
  rw [hPa, hN]
  by_cases h1 : blown i
  · rw [if_pos h1, if_pos (hb.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 ↦ h1 (hb.mpr h2))]

/-- On the support of `DA` (shape (R1) for `(0,1)`), faces `0` and `1` read the same vertex. -/
theorem tauTp_ident01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3)) {k : ℕ}
    (cols : Fin k → InitialVertex 4) (v : Vertex 4) (hv : layeredGradA P x₀ x₁ x₂ x₃ v ≠ 0) :
    lowerPolyR2 (tauTp (K := K) cols) 0 v = lowerPolyR2 (tauTp (K := K) cols) 1 v := by
  refine lowerPolyR2_congr _ ?_
  by_cases h1 : v = bot4V
  · subst h1; decide
  by_cases h2 : v = singV 1
  · subst h2; decide
  by_cases h3 : v = pairV 1 2
  · subst h3; decide
  by_cases h4 : v = pairV 1 3
  · subst h4; decide
  exact absurd (h.hsh v h1 h2 h3 h4) hv

theorem lower4_ident01 (f : Vertex 5 → K)
    (hf : ∀ v : Vertex 4, v ≠ top4V → f (Fin.insertNth 0 false v) = f (Fin.insertNth 1 false v))
    (v : Vertex 4) :
    lower4 (fun x : InitialVertex 4 ↦ f x.val) 0 v = lower4 (fun x : InitialVertex 4 ↦ f x.val) 1 v := by
  by_cases hvt : v = top4V
  · subst hvt
    have h0 : ∀ j : Fin 5, ¬ Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by decide
    unfold lower4 ext0
    rw [dif_neg (h0 0), dif_neg (h0 1)]
  · rw [lower4_fun_val f 0 hvt, lower4_fun_val f 1 hvt, hf v hvt]

private theorem fA01_sym_bot : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = botInitR1.val ↔
      (Fin.insertNth 1 false v : Vertex 5) = botInitR1.val) := by decide

private theorem fA01_sym_set : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 2 3).val ∨
        (Fin.insertNth 0 false v : Vertex 5) = (iv2R1 1 2).val ∨
        (Fin.insertNth 0 false v : Vertex 5) = (iv2R1 0 2).val) ↔
      ((Fin.insertNth 1 false v : Vertex 5) = (iv2R1 2 3).val ∨
        (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 1 2).val ∨
        (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 0 2).val) := by decide

theorem fA01_sym (t : K) (v : Vertex 4) (_ : v ≠ top4V) :
    fA01 t (Fin.insertNth 0 false v) = fA01 t (Fin.insertNth 1 false v) := by
  simp only [fA01, fA01_sym_bot v, fA01_sym_set v]

/-- The coordinate directions of `τ` for slot 2. -/
def cols01S2 : Fin 2 → InitialVertex 4 := ![iv2R1 2 3, iv2R1 1 3]

theorem colOf_cols01S2_injective : Function.Injective (colOf cols01S2) :=
  colOf_injective (by decide) (by decide)

/-- **Pair `(0,1)`, `r = 2`, `β ≠ 0`: slot 2 on the plane `y 0 = y 1`.** -/
theorem slot2_zeroOne_tau [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) (y : Fin 4 → K) (hy : y 0 = y 1) (c' : K) :
    eval (update y 2 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 2 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fA01 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ≠ 2
  let Sp := tauSp (k := 2) σ
  let Tp := tauTp (K := K) cols01S2
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown Sp Tp
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (if j = 2 then -β else 0) := by
    rw [famSlope_tau, slope_fA01 h]
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, if_neg hj, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S2_injective]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 1 3) Sp j = C (if j = 2 then 0 else 1) := by
    rw [famN_tau, N_fA01 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : j = 2
    · simp only [pa, famPa, blown, hj, ne_eq, not_true_eq_false, if_false, hfS, if_true]
      exact C_ne_zero.mpr (neg_ne_zero.mpr hβ)
    · simp only [pa, famPa, blown, ne_eq, hj, not_false_eq_true, if_true]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown Sp Tp
    (i := 0) (i' := 1) (by simp [blown])
    (fun v ↦ by simp only [Sp, lowerPolyR2_tauSp, σ, lower4_ident01 _ (fA01_sym _) v])
    (tauTp_ident01 h cols01S2)
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 2)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 2) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide]
        exact hy) c'
  · -- faces `0` and `1` agree
    rw [show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 1 = 1 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · -- `z 2 ≢ z 3`
    have e1 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    have e2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
    rw [e1, e2]
    have hb3 : blown 3 := by decide
    have hb2 : ¬ blown 2 := by simp [blown]
    simp only [pb, pa, famPb, famPa, if_pos hb3, if_neg hb2, hN, hfS]
    simp only [show (3 : Fin 5) = 2 ↔ False by decide, if_false, if_true]
    intro h0
    have h1 : (C c * C (1 : K) ^ 2 * C (-β) : MvPolynomial (Option (Fin 2)) K) = 0 := by
      linear_combination -h0
    simp only [← map_pow, ← map_mul, C_eq_zero, one_pow, mul_one] at h1
    exact mul_ne_zero h.hc (neg_ne_zero.mpr hβ) h1
  · -- the Jacobian of `z 0`, `z 4` in `τ_{23}, τ_{13}`
    refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : F ≠ 2) (i : Fin 2) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S2 i then (1 : K) else 0) F) := by
      have hb : blown F := hF
      rw [family_jac_blown hb]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 1 3) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S2 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hb, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S2_injective, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN, if_neg hF]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul, one_pow, one_mul]
      ring
    have hcf (i : Fin 3) (hi : i ≠ 1) : slotCommonFace 2 i ≠ 2 := by revert i; decide
    have hsel (i : Fin 2) : (![0, 2] : Fin 2 → Fin 3) i ≠ 1 := by revert i; decide
    simp only [hent _ (hcf _ (hsel _))]
    have s_0_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S2 0 then (1 : K) else 0) 0 =
        β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S2, β]
    have s_1_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S2 1 then (1 : K) else 0) 0 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S2, β]
    have s_0_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S2 0 then (1 : K) else 0) 4 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S2, β]
    have s_1_4 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S2 1 then (1 : K) else 0) 4 =
        -β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S2, β]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 2 = 4 by decide,
      s_0_0, s_1_0, s_0_4, s_1_4]
    ring_nf
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα))
      (pow_ne_zero _ hβ))


/-- The first-order direction `σ_B` for slot 3. -/
def fB01 (t : K) : Vertex 5 → K := fun y ↦
  if y = botInitR1.val then t
  else if y = (iv2R1 2 3).val ∨ y = (iv2R1 1 3).val ∨ y = (iv2R1 0 3).val then 1
  else if y = (iv2R1 1 2).val ∨ y = (iv2R1 0 2).val then 2 else 0

theorem slope_fB01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3)) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ fB01 (-layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) /
      layeredGradA P x₀ x₁ x₂ x₃ bot4V) x.val) j =
      if j = 3 then layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) else 0 := by
  rw [h.slope_eq]
  have hα := h.hα
  fin_cases j <;> simp (config := {decide := true}) [fB01] <;> field_simp <;> ring

theorem N_fB01 (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3)) (t : K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ fB01 t x.val) j (pairV 1 2) -
      lower4 (fun x : InitialVertex 4 ↦ fB01 t x.val) j (pairV 1 3) =
      if j = 3 then 2 else 1 := by
  rw [h.N_eq]
  fin_cases j <;> simp (config := {decide := true}) [fB01] <;> norm_num

private theorem fB01_sym_set1 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 2 3).val ∨
        (Fin.insertNth 0 false v : Vertex 5) = (iv2R1 1 3).val ∨
        (Fin.insertNth 0 false v : Vertex 5) = (iv2R1 0 3).val) ↔
      ((Fin.insertNth 1 false v : Vertex 5) = (iv2R1 2 3).val ∨
        (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 1 3).val ∨
        (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 0 3).val) := by decide

private theorem fB01_sym_set2 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 1 2).val ∨
        (Fin.insertNth 0 false v : Vertex 5) = (iv2R1 0 2).val) ↔
      ((Fin.insertNth 1 false v : Vertex 5) = (iv2R1 1 2).val ∨
        (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 0 2).val) := by decide

theorem fB01_sym (t : K) (v : Vertex 4) (_ : v ≠ top4V) :
    fB01 t (Fin.insertNth 0 false v) = fB01 t (Fin.insertNth 1 false v) := by
  simp only [fB01, fA01_sym_bot v, fB01_sym_set1 v, fB01_sym_set2 v]

/-- The coordinate directions of `τ` for slot 3. -/
def cols01S3 : Fin 2 → InitialVertex 4 := ![iv2R1 2 3, iv2R1 1 4]

theorem colOf_cols01S3_injective : Function.Injective (colOf cols01S3) :=
  colOf_injective (by decide) (by decide)

/-- **Pair `(0,1)`, `r = 2`, `β ≠ 0`: slot 3 on the plane `y 0 = y 1`.** -/
theorem slot3_zeroOne_tau [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) (y : Fin 4 → K) (hy : y 0 = y 1) (c' : K) :
    eval (update y 3 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 3 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set β := layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) with hβdef
  have hα : α ≠ 0 := h.hα
  let σ : InitialData 4 K := fun x ↦ fB01 (-β / α) x.val
  let blown : Fin 5 → Prop := fun j ↦ j ≠ 3
  let Sp := tauSp (k := 2) σ
  let Tp := tauTp (K := K) cols01S3
  let pa := famPa P x₀ x₁ x₂ x₃ blown Sp Tp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown Sp Tp
  have hfS (j : Fin 5) : famSlope P x₀ x₁ x₂ x₃ Sp j = C (if j = 3 then β else 0) := by
    rw [famSlope_tau, slope_fB01 h]
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0 := fun j hj ↦ by
    rw [hfS, if_neg hj, map_zero]
  have hκ (j : Fin 5) : pderiv none (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) = C α := by
    rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S3_injective]
    exact congrArg C (slope_bot_tau P x₀ x₁ x₂ x₃ j)
  have hN (j : Fin 5) : famN (pairV 1 2) (pairV 1 3) Sp j = C (if j = 3 then 2 else 1) := by
    rw [famN_tau, N_fB01 h]
  have hpa : ∀ j, pa j ≠ 0 := by
    intro j
    by_cases hj : j = 3
    · simp only [pa, famPa, blown, hj, ne_eq, not_true_eq_false, if_false, hfS, if_true]
      exact C_ne_zero.mpr hβ
    · simp only [pa, famPa, blown, ne_eq, hj, not_false_eq_true, if_true]
      exact mul_ne_zero (C_ne_zero.mpr hα)
        (ne_zero_of_pderiv_ne_zero none (by rw [hκ]; exact C_ne_zero.mpr hα))
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown Sp Tp
    (i := 0) (i' := 1) (by simp [blown])
    (fun v ↦ by simp only [Sp, lowerPolyR2_tauSp, σ, lower4_ident01 _ (fB01_sym _) v])
    (tauTp_ident01 h cols01S3)
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 3)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 3) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (3 : Fin 4).succAbove 0 = 0 by decide, show (3 : Fin 4).succAbove 1 = 1 by decide]
        exact hy) c'
  · rw [show slotCommonFace 3 0 = 0 by decide, show slotCommonFace 3 1 = 1 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · -- `z 3 ≢ z 4`
    have e1 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
    have e2 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
    rw [e1, e2]
    have hb4 : blown 4 := by decide
    have hb3 : ¬ blown 3 := by simp [blown]
    simp only [pb, pa, famPb, famPa, if_pos hb4, if_neg hb3, hN, hfS]
    simp only [show (4 : Fin 5) = 3 ↔ False by decide, if_false, if_true]
    intro h0
    have h1 : (C c * C (1 : K) ^ 2 * C β : MvPolynomial (Option (Fin 2)) K) = 0 := by
      linear_combination -h0
    simp only [← map_pow, ← map_mul, C_eq_zero, one_pow, mul_one] at h1
    exact mul_ne_zero h.hc hβ h1
  · refine ⟨0, fun i ↦ some i, ?_⟩
    have hent (F : Fin 5) (hF : F ≠ 3) (i : Fin 2) :
        eval 0 (pa F * pderiv (some i) (pb F) - pb F * pderiv (some i) (pa F)) =
          -(c * α * layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S3 i then (1 : K) else 0) F) := by
      have hb : blown F := hF
      rw [family_jac_blown hb]
      have hpN : pderiv (some i) (famN (pairV 1 2) (pairV 1 3) Sp F) = 0 := by
        rw [hN, pderiv_C]
      have hpa' : pderiv (some i) (famPa P x₀ x₁ x₂ x₃ blown Sp Tp F) =
          C α * C (layeredSlopeForm P x₀ x₁ x₂ x₃
            (fun x ↦ if x = cols01S3 i then (1 : K) else 0) F) := by
        simp only [famPa, if_pos hb, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
          smul_eq_mul]
        rw [pderiv_famKappa_tau _ _ _ _ _ _ colOf_cols01S3_injective, mul_zero, add_zero]
        rfl
      rw [hpN, hpa', hN, if_neg hF]
      simp only [map_zero, mul_zero, zero_sub, eval_C, map_mul, one_pow, one_mul]
      ring
    have hcf (i : Fin 3) (hi : i ≠ 1) : slotCommonFace 3 i ≠ 3 := by revert i; decide
    have hsel (i : Fin 2) : (![0, 2] : Fin 2 → Fin 3) i ≠ 1 := by revert i; decide
    simp only [hent _ (hcf _ (hsel _))]
    have s_0_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S3 0 then (1 : K) else 0) 0 =
        β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S3, β]
    have s_1_0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S3 1 then (1 : K) else 0) 0 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S3, β]
    have s_0_2 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S3 0 then (1 : K) else 0) 2 =
        0 := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S3, β]
    have s_1_2 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = cols01S3 1 then (1 : K) else 0) 2 =
        -β := by
      rw [slope_col01 h]; simp (config := {decide := true}) [cols01S3, β]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      show slotCommonFace 3 0 = 0 by decide, show slotCommonFace 3 2 = 2 by decide,
      s_0_0, s_1_0, s_0_2, s_1_2]
    ring_nf
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα))
      (pow_ne_zero _ hβ))


end R2ZeroOne

end IntegrableSystems.BHCC.GlobalO1Branch2W2
