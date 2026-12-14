module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Sigma
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2ZeroOne

/-!
# World II, stratum `(1,1)`, pair `(0,1)`, case `r = 2`, `β = 0`: the slot statements (lane N11H)

The case `β′ ≡ 0` (`DA v₁ = 0`): every lower face blows up along directions supported on weight-2
vertices, and the slot statements follow from `σ`-families (`World2N1N1BoundaryR2Sigma`) with the
scale `T` of `τ = T e_bot` chosen by `exists_T_det_ne_zero` (Lemma 15.8 of the dossier, `e = 2`).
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

section R2ZeroOneSig

variable {K : Type*} [Field K] {k : ℕ}

/-- The indicator of the initial vertex `{a, b}`. -/
def ind2 (a b : Fin 5) : Vertex 5 → K := fun y ↦ if y = (iv2R1 a b).val then 1 else 0

/-- The point `(û, T)` of the parameter space `Option (Fin k)`. -/
def vT (û : Fin k → K) (T : K) : Option (Fin k) → K
  | none => T
  | some i => û i

theorem update_vT (û : Fin k → K) (T : K) : Function.update (vT û T) none 0 = vT û 0 := by
  funext o; cases o <;> simp [vT]

theorem pderiv_none_rename_some (p : MvPolynomial (Fin k) K) :
    pderiv (none : Option (Fin k)) (rename some p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i ih =>
    rw [map_mul, Derivation.leibniz, ih, rename_X, pderiv_X_of_ne (by simp)]
    simp

variable {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}

/-- Every face of a `σ`-family has a nonzero denominator. -/
theorem famPa_sig_ne_zero (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (d : Fin k → Vertex 5 → K) (j : Fin 5) :
    famPa P x₀ x₁ x₂ x₃ (fun _ ↦ True) (sigSp d) sigTp j ≠ 0 := by
  simp only [famPa, if_true]
  refine mul_ne_zero (C_ne_zero.mpr h.hα) (ne_zero_of_pderiv_ne_zero none ?_)
  rw [famKappa_sig, map_add, Derivation.leibniz, pderiv_C, smul_zero, zero_add, pderiv_X_self,
    smul_eq_mul, mul_one, pderiv_none_rename_some, add_zero]
  exact C_ne_zero.mpr h.hα

/-- The difference numerator of two blown faces. -/
theorem fam_diff_blown {ι : Type*} (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ c : K)
    (v₁ v₂ : Vertex 4) (blown : Fin 5 → Prop) [DecidablePred blown]
    (Sp Tp : InitialVertex 4 → MvPolynomial ι K) {a b : Fin 5} (ha : blown a) (hb : blown b) :
    famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp a * famPa P x₀ x₁ x₂ x₃ blown Sp Tp b -
        famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp b * famPa P x₀ x₁ x₂ x₃ blown Sp Tp a =
      C c * (famN v₁ v₂ Sp a ^ 2 * famPa P x₀ x₁ x₂ x₃ blown Sp Tp b -
        famN v₁ v₂ Sp b ^ 2 * famPa P x₀ x₁ x₂ x₃ blown Sp Tp a) := by
  simp only [famPb, if_pos ha, if_pos hb]
  ring

private theorem ins_bot_eq_s : ∀ j : Fin 5, (Fin.insertNth j false bot4V : Vertex 5) = botInitR1.val := by
  decide

/-- The directions of slot 1: `e_{23}, e_{12}, e_{13}`. -/
def d01S1 : Fin 3 → Vertex 5 → K := ![ind2 2 3, ind2 1 2, ind2 1 3]

/-- **Pair `(0,1)`, `r = 2`, `β = 0`: slot 1.** -/
theorem slot1_zeroOne_sig [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) : TopSlotPropAt P x₁ x₂ x₃ 1 := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 3 → Vertex 5 → K := d01S1
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_s]; fin_cases i <;> simp (config := {decide := true}) [d, d01S1, ind2]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, d01S1, ind2]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero h d
  have hN (F : Fin 5) (u : Option (Fin 3) → K) :
      eval u (famN (pairV 1 2) (pairV 1 3) (sigSp d) F) =
        ∑ i, (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))) *
          u (some i) := by
    rw [famN_sig d _ _ h.h1t h.h2t F]; simp [eval_rename]
  have hpaev (F : Fin 5) (u : Option (Fin 3) → K) :
      eval u (pa F) = α * (u none * α + eval (u ∘ some) (sigRho P x₀ x₁ x₂ x₃ d F)) := by
    simp only [pa, famPa, blown, if_true, famKappa_sig, map_mul, map_add, eval_C, eval_X,
      eval_rename]
    rfl
  refine slotAbs_full (isMultiAffine_topA h.hMA x₁ x₂ x₃ 1) (isMultiAffine_topB h.hMA x₁ x₂ x₃ 1)
    pa pb hpa one_ne_zero (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown
      _ _ (h.hcross _ _) u hu) ?_ ?_
  · -- `z 1 ≢ z 2`
    have e1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    have e2 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    refine mul_ne_zero (C_ne_zero.mpr h.hc) fun h0 ↦ ?_
    set û : Fin 3 → K := ![1, 0, 0]
    set ρ := MvPolynomial.eval (vT û 0 ∘ some) (sigRho P x₀ x₁ x₂ x₃ d 2)
    have hev := congrArg (MvPolynomial.eval (vT û ((1 - ρ) / α))) h0
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, hN, hN, map_zero] at hev
    rw [show MvPolynomial.eval (vT û ((1 - ρ) / α)) (famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp 2) =
      MvPolynomial.eval (vT û ((1 - ρ) / α)) (pa 2) from rfl, hpaev] at hev
    have hcomp (T : K) : vT û T ∘ some = vT û 0 ∘ some := rfl
    rw [hcomp] at hev
    simp (config := {decide := true}) only [Fin.sum_univ_three, d, d01S1, ind2, vT, û,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, if_true, if_false] at hev
    have hX : MvPolynomial.eval (vT ![1, 0, 0] 0 ∘ some)
        (sigRho P x₀ x₁ x₂ x₃ ![ind2 2 3, ind2 1 2, ind2 1 3] 2) = ρ := rfl
    rw [hX] at hev
    have h1 : (1 - ρ) / α * α + ρ = 1 := by field_simp; ring
    rw [h1] at hev
    norm_num at hev
    exact hα hev
  · -- the Jacobian of `z 0, z 3, z 4` in the three directions, at a suitable scale `T`
    set û : Fin 3 → K := ![1, 1, 2] with hû
    let F : Fin 3 → Fin 5 := slotCommonFace 1
    let n : Fin 5 → Fin 3 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))
    let E : Option (Fin 3) → Fin 3 → Fin 3 → K := fun v r i ↦
      MvPolynomial.eval (vT û (match v with | none => 0 | some _ => 0))
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp (config := {decide := true}) only [A, n, d, d01S1, ind2, F, û, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, if_true, if_false,
        show slotCommonFace 1 0 = 0 by decide, show slotCommonFace 1 1 = 3 by decide,
        show slotCommonFace 1 2 = 4 by decide]
      ring_nf
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα)) (by norm_num)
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


/-- The directions of slot 2. -/
def d01S2 : Fin 2 → Vertex 5 → K := ![ind2 2 3, fun y ↦ ind2 1 2 y + ind2 0 2 y]

private theorem d01S2_sym1 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 2 3).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 2 3).val) := by decide

private theorem d01S2_sym2 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 1 2).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 0 2).val) := by decide

private theorem d01S2_sym3 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 0 2).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 1 2).val) := by decide

theorem d01S2_sym (i : Fin 2) (v : Vertex 4) :
    d01S2 (K := K) i (Fin.insertNth 0 false v) = d01S2 i (Fin.insertNth 1 false v) := by
  fin_cases i
  · simp only [d01S2, ind2, Fin.zero_eta, Matrix.cons_val_zero, d01S2_sym1 v]
  · simp only [d01S2, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
    simp only [ind2, d01S2_sym2 v, d01S2_sym3 v]
    ring

/-- **Pair `(0,1)`, `r = 2`, `β = 0`: slot 2 on the plane `y 0 = y 1`.** -/
theorem slot2_zeroOne_sig [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) (y : Fin 4 → K) (hy : y 0 = y 1) (c' : K) :
    eval (update y 2 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 2 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 2 → Vertex 5 → K := d01S2
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_s]; fin_cases i <;> simp (config := {decide := true}) [d, d01S2, ind2]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, d01S2, ind2]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero h d
  have hNpoly (F : Fin 5) : famN (pairV 1 2) (pairV 1 3) (sigSp d) F = rename some (∑ i,
      C (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))) * X i) :=
    famN_sig d _ _ h.h1t h.h2t F
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown (sigSp d) sigTp
    (i := 0) (i' := 1) Iff.rfl
    (fun v ↦ by
      rw [lowerPolyR2_sigSp, lowerPolyR2_sigSp]
      by_cases hvt : v = top4V
      · subst hvt
        have h0 : ∀ j : Fin 5, ¬ Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
          decide
        unfold lowerPolyR2; rw [dif_neg (h0 0), dif_neg (h0 1)]
      · rw [lowerPolyR2_sigS' d 0 hvt, lowerPolyR2_sigS' d 1 hvt]
        simp only [d, d01S2_sym])
    (fun v hv ↦ by
      refine lowerPolyR2_congr _ ?_
      by_cases h1 : v = bot4V
      · subst h1; decide
      by_cases h2 : v = singV 1
      · subst h2; decide
      by_cases h3 : v = pairV 1 2
      · subst h3; decide
      by_cases h4 : v = pairV 1 3
      · subst h4; decide
      exact absurd (h.hsh v h1 h2 h3 h4) hv)
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 2)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 2) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (2 : Fin 4).succAbove 0 = 0 by decide,
          show (2 : Fin 4).succAbove 1 = 1 by decide]
        exact hy) c'
  · rw [show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 1 = 1 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · -- `z 2 ≢ z 2+1`
    have e1 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    have e2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    have hZ : famN (pairV 1 2) (pairV 1 3) (sigSp d) 2 = 0 := by
      rw [hNpoly]; simp (config := {decide := true}) [d, d01S2, ind2]
    have hNZ : famN (pairV 1 2) (pairV 1 3) (sigSp d) 3 ≠ 0 := by
      refine ne_zero_of_pderiv_ne_zero (some 1) ?_
      rw [hNpoly, pderiv_rename (Option.some_injective _), map_sum]
      simp (config := {decide := true}) [d, d01S2, ind2, Fin.sum_univ_two, pderiv_X]
    rw [hZ]
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_ne_zero]
    exact mul_ne_zero (C_ne_zero.mpr h.hc) (mul_ne_zero (pow_ne_zero _ hNZ) (hpa _))
  · -- the Jacobian of `z 0`, `z 4` in the two directions, at a suitable scale `T`
    set û : Fin 2 → K := ![1, 1] with hû
    let F : Fin 2 → Fin 5 := fun r ↦ slotCommonFace 2 (![0, 2] r)
    let n : Fin 5 → Fin 2 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp (config := {decide := true}) only [A, n, d, d01S2, ind2, F, û, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, if_true, if_false,
        show slotCommonFace 2 0 = 0 by decide, show slotCommonFace 2 2 = 4 by decide]
      ring_nf
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα)) (by norm_num)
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

/-- The directions of slot 3. -/
def d01S3 : Fin 2 → Vertex 5 → K := ![ind2 2 3, fun y ↦ ind2 1 3 y + ind2 0 3 y]

private theorem d01S3_sym1 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 2 3).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 2 3).val) := by decide

private theorem d01S3_sym2 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 1 3).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 0 3).val) := by decide

private theorem d01S3_sym3 : ∀ v : Vertex 4,
    ((Fin.insertNth 0 false v : Vertex 5) = (iv2R1 0 3).val ↔
      (Fin.insertNth 1 false v : Vertex 5) = (iv2R1 1 3).val) := by decide

theorem d01S3_sym (i : Fin 2) (v : Vertex 4) :
    d01S3 (K := K) i (Fin.insertNth 0 false v) = d01S3 i (Fin.insertNth 1 false v) := by
  fin_cases i
  · simp only [d01S3, ind2, Fin.zero_eta, Matrix.cons_val_zero, d01S3_sym1 v]
  · simp only [d01S3, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
    simp only [ind2, d01S3_sym2 v, d01S3_sym3 v]
    ring

/-- **Pair `(0,1)`, `r = 2`, `β = 0`: slot 3 on the plane `y 0 = y 1`.** -/
theorem slot3_zeroOne_sig [CharZero K]
    (h : R2Point P x₀ x₁ x₂ x₃ c (singV 1) (pairV 1 2) (pairV 1 3))
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ (pairV 1 2) = 0) (y : Fin 4 → K) (hy : y 0 = y 1) (c' : K) :
    eval (update y 3 c') (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y 3 c') (topA P x₁ x₂ x₃) := by
  classical
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  have hα : α ≠ 0 := h.hα
  let d : Fin 2 → Vertex 5 → K := d01S3
  let blown : Fin 5 → Prop := fun _ ↦ True
  let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp
  let pb := famPb P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown (sigSp d) sigTp
  have hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
    intro j _
    refine famSlope_sig_zero h hβ d j (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [ins_bot_eq_s]; fin_cases i <;> simp (config := {decide := true}) [d, d01S3, ind2]
    · fin_cases j <;> fin_cases i <;> simp (config := {decide := true}) [d, d01S3, ind2]
  have hpa : ∀ j, pa j ≠ 0 := famPa_sig_ne_zero h d
  have hNpoly (F : Fin 5) : famN (pairV 1 2) (pairV 1 3) (sigSp d) F = rename some (∑ i,
      C (d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))) * X i) :=
    famN_sig d _ _ h.h1t h.h2t F
  have hid := fam_ident P x₀ x₁ x₂ x₃ c (pairV 1 2) (pairV 1 3) blown (sigSp d) sigTp
    (i := 0) (i' := 1) Iff.rfl
    (fun v ↦ by
      rw [lowerPolyR2_sigSp, lowerPolyR2_sigSp]
      by_cases hvt : v = top4V
      · subst hvt
        have h0 : ∀ j : Fin 5, ¬ Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
          decide
        unfold lowerPolyR2; rw [dif_neg (h0 0), dif_neg (h0 1)]
      · rw [lowerPolyR2_sigS' d 0 hvt, lowerPolyR2_sigS' d 1 hvt]
        simp only [d, d01S3_sym])
    (fun v hv ↦ by
      refine lowerPolyR2_congr _ ?_
      by_cases h1 : v = bot4V
      · subst h1; decide
      by_cases h2 : v = singV 1
      · subst h2; decide
      by_cases h3 : v = pairV 1 2
      · subst h3; decide
      by_cases h4 : v = pairV 1 3
      · subst h4; decide
      exact absurd (h.hsh v h1 h2 h3 h4) hv)
  refine slotAbs_restricted (isMultiAffine_topA h.hMA x₁ x₂ x₃ 3)
    (isMultiAffine_topB h.hMA x₁ x₂ x₃ 3) pa pb hpa one_ne_zero
    (fun u _ hu ↦ family_cross h.hMA h.hA0 h.hB0 h.hG h.hα h.hD2 hblown _ _ (h.hcross _ _) u hu)
    0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ y
    (by rw [show (3 : Fin 4).succAbove 0 = 0 by decide,
          show (3 : Fin 4).succAbove 1 = 1 by decide]
        exact hy) c'
  · rw [show slotCommonFace 3 0 = 0 by decide, show slotCommonFace 3 1 = 1 by decide]
    simp only [pa, pb, hid.1, hid.2]
  · -- `z 3 ≢ z 3+1`
    have e1 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
    have e2 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
    rw [e1, e2]
    simp only [pa, pb]
    rw [fam_diff_blown P x₀ x₁ x₂ x₃ c _ _ blown _ _ trivial trivial]
    have hZ : famN (pairV 1 2) (pairV 1 3) (sigSp d) 3 = 0 := by
      rw [hNpoly]; simp (config := {decide := true}) [d, d01S3, ind2]
    have hNZ : famN (pairV 1 2) (pairV 1 3) (sigSp d) 4 ≠ 0 := by
      refine ne_zero_of_pderiv_ne_zero (some 1) ?_
      rw [hNpoly, pderiv_rename (Option.some_injective _), map_sum]
      simp (config := {decide := true}) [d, d01S3, ind2, Fin.sum_univ_two, pderiv_X]
    rw [hZ]
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_ne_zero]
    exact mul_ne_zero (C_ne_zero.mpr h.hc) (mul_ne_zero (pow_ne_zero _ hNZ) (hpa _))
  · -- the Jacobian of `z 0`, `z 2` in the two directions, at a suitable scale `T`
    set û : Fin 2 → K := ![1, 1] with hû
    let F : Fin 2 → Fin 5 := fun r ↦ slotCommonFace 3 (![0, 2] r)
    let n : Fin 5 → Fin 2 → K := fun F i ↦
      d i (Fin.insertNth F false (pairV 1 2)) - d i (Fin.insertNth F false (pairV 1 3))
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      2 * c * α ^ 2 * (∑ i', n (F r) i' * û i') * n (F r) i
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r i ↦
      MvPolynomial.eval (vT û 0)
        (pa (F r) * pderiv (some i) (pb (F r)) - pb (F r) * pderiv (some i) (pa (F r)))
    have hA : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp (config := {decide := true}) only [A, n, d, d01S3, ind2, F, û, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, if_true, if_false,
        show slotCommonFace 3 0 = 0 by decide, show slotCommonFace 3 2 = 2 by decide]
      ring_nf
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.hc) (pow_ne_zero _ hα)) (by norm_num)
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

end R2ZeroOneSig

end IntegrableSystems.BHCC.GlobalO1Branch2W2
