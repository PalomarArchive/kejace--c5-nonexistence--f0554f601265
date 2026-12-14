/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0W01CancelN12

/-!
# Unconditional Closure of `Sing1DomEmptyW01` and `Sing1DomEmptyCancel` (`O1SingCell1`, `Dom = ∅`)

Proves one unified master theorem `false_of_sing1_pne` covering arbitrary `p = a₀₁ ≠ 0`,
arbitrary `q = a₀₂`, and `g = g₁ ≠ 0` on `Sing {1}` (`W₃ = {1}`, `W₁ = 0`, `W₂ ⊆ {w₀₁, w₀₂}`),
yielding BOTH unconditional stratum eliminations as 1-line corollaries:
- `false_of_sing1_w01 : SingData Q → Sing1DomEmptyW01 Q → False`
- `false_of_sing1_cancel : SingData Q → Sing1DomEmptyCancel Q → False`

## Proof Architecture
1. **Section 1 — Power-Series Bridge (`d0SrcToSer`, `d0FaceSer`, `d0Shift`):**
   Maps `D0SrcLoc Q x →ₐ[K] Ser (Fin 11) K` with exact constant term `d0SrcAtBase` and exact
   first-order Jacobian `d0Jac Q x c = genericJac (fun _ ↦ ν) c`.
2. **Section 2 — `g`-Scaling Bridge & Layered Minors:**
   Connects `d0Jac Q x c` to `stratumJac (p/g) (q/g) c` via diagonal scaling of lags by `g ≠ 0`,
   transporting `closure_pne_face2/3/4` and `stratumJac_pne_W12_proj_face3/4`, plus the Face-2
   and Face-4 dead-face minors and the 3×3 Face-4 `{s₀, w₀₁, l₁}` projection minor.
3. **Section 3 — `Fam₀` Aliveness & Non-Dead Face Dominance:**
   Shows `¬ InactiveLagHessZero Q` forces `l₂` or `l₃` alive on `Fam₀`, hence at every generic `x`
   either `(Face 2, Face 3)` are both non-dead or `Face 4` is non-dead (using `s0_alive_on_fam0_singData`
   + `generic_onto_face2_of_l2` / `face3_of_l2` / `face4_of_l3` + `poly_eq_zero_of_eval_rat_zero_of_jac_det_ne_zero`).
4. **Section 4 — Pointwise Proportionality of `(upA7 Q x, upB7 Q x)`:**
   Closes both Case (a) (regular / reciprocal-polar via `d0_closure_face4` / dead-face-4 + `d0_closure_face3`)
   and Case (b) (indeterminate via `d0_n12_g2_unit_of_nondead` + `RegCascade.reg_false_of_order` +
   `d0_W12_proj_face3/4` + Face-2 degree exhaustion `{0,1,4}` + Face-4 `{0,1,4}` projection).
5. **Section 5 — Global Lift to `ConstG0` & Unconditional Closure:**
   Lifts pointwise proportionality on a nonempty Zariski open of `x : Fin 4 → K` to `ConstG0 Q S_κ P_κ`,
   closing via `World2S2ZSing1PolarKill.false_of_constG0_singData`.
-/

@[expose] public section

set_option maxHeartbeats 500000
set_option maxRecDepth 2000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel

open MvPolynomial Matrix _root_.IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open IntegrableSystems.BHCC.RegCascade

/-! ## Section 1. Power-Series Bridge (`d0SrcToSer`, `d0FaceSer`, `d0Shift`) -/

section D0PowerSeries

variable {K : Type*} [Field K]

/-- Polynomial Taylor expansion around `d0BasePt x` into `Ser (Fin 11) K`. -/
def d0PolyToSer (x : Fin 4 → K) : D0Ring K →ₐ[K] Ser (Fin 11) K :=
  aeval fun j : Fin 11 ↦
    PowerSeries.C (C (d0BasePt x j)) + PowerSeries.C (X j) * PowerSeries.X

theorem constantCoeff_d0PolyToSer (x : Fin 4 → K) (P : D0Ring K) :
    PowerSeries.constantCoeff (d0PolyToSer x P) = C (eval (d0BasePt x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [d0PolyToSer, aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.constantCoeff_C, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    rw [map_mul, map_mul, ih, map_mul, map_mul, eval_X]
    simp [d0PolyToSer]

theorem coeff_one_d0PolyToSer (x : Fin 4 → K) (P : D0Ring K) :
    PowerSeries.coeff 1 (d0PolyToSer x P) =
      linForm (fun j : Fin 11 ↦ eval (d0BasePt x) (pderiv j P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [d0PolyToSer, aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, PowerSeries.coeff_C, ite_eq_right one_ne_zero]
    simp [linForm]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    unfold linForm; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_add]; ring
  | mul_X p j ih =>
    rw [map_mul, PowerSeries.coeff_one_mul, constantCoeff_d0PolyToSer, constantCoeff_d0PolyToSer, ih]
    have hc1 : PowerSeries.coeff 1 (d0PolyToSer x (X j)) = X j := by
      simp [d0PolyToSer]
    rw [hc1, eval_X]
    unfold linForm
    rw [Finset.sum_mul]
    have hX : X j * C (eval (d0BasePt x) p) =
        ∑ k : Fin 11, C (eval (d0BasePt x) p * (if k = j then 1 else 0)) * X k := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      Pi.single_apply, eq_comm (a := j)]
    split_ifs <;> simp <;> ring

theorem d0PolyToSer_srcDen_isUnit [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) :
    IsUnit (d0PolyToSer x (d0SrcDen Q x)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_d0PolyToSer]
  exact (isUnit_iff_ne_zero.mpr (eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1)).map C

/-- Localized Taylor expansion `D0SrcLoc Q x →ₐ[K] Ser (Fin 11) K`. -/
def d0SrcToSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0SrcLoc Q x →ₐ[K] Ser (Fin 11) K :=
  awayLiftAlgHom (d0SrcDen Q x) (d0PolyToSer x)
    (d0PolyToSer_srcDen_isUnit hMA hΔ hα hA hg1)

theorem constantCoeff_d0SrcToSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (z : D0SrcLoc Q x) :
    PowerSeries.constantCoeff (d0SrcToSer hMA hΔ hα hA hg1 z) =
      C (d0SrcAtBase hMA hΔ hα hA hg1 z) := by
  obtain ⟨⟨P, ⟨_, k, rfl⟩⟩, hPz⟩ := IsLocalization.surj (Submonoid.powers (d0SrcDen Q x)) z
  have h1 := congrArg (fun u ↦ PowerSeries.constantCoeff (d0SrcToSer hMA hΔ hα hA hg1 u)) hPz
  have h2 := congrArg (fun u ↦ (C : K →+* D0Ring K) (d0SrcAtBase hMA hΔ hα hA hg1 u)) hPz
  have hL1 (R : D0Ring K) : d0SrcToSer hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) R) =
      d0PolyToSer x R := IsLocalization.lift_eq _ R
  have hL2 (R : D0Ring K) : d0SrcAtBase hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) R) =
      eval (d0BasePt x) R := by
    rw [d0SrcAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval]
  simp only [map_mul, hL1, hL2] at h1 h2
  rw [constantCoeff_d0PolyToSer, constantCoeff_d0PolyToSer] at h1
  have hne : (C (eval (d0BasePt x) (d0SrcDen Q x ^ k)) : D0Ring K) ≠ 0 :=
    C_ne_zero.mpr (by rw [map_pow]; exact pow_ne_zero k (eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1))
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Base-point 7×11 face Jacobian `d0Jac Q x c` built from `rationalNormal (-lowB7) lowA7 (uLow x)`. -/
def d0Jac (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : Fin 4) : Matrix (Fin 7) (Fin 11) K :=
  genericJac (fun _ i ↦ rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i) c

/-- Centered upper-face `c.succ` power-series coordinate map `Fin 7 → Ser (Fin 11) K`. -/
def d0FaceSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (i : Fin 7) : Ser (Fin 11) K :=
  d0SrcToSer hMA hΔ hα hA hg1 (d0UpLoc Q x c (X i)) - PowerSeries.C (C (uUp Q x i))

theorem d0SrcAtBase_d0UpLoc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (P : MvPolynomial (Fin 7) K) :
    d0SrcAtBase hMA hΔ hα hA hg1 (d0UpLoc Q x c P) = eval (uUp Q x) P := by
  have hcomp : (d0SrcAtBase hMA hΔ hα hA hg1).comp (d0UpLoc Q x c) = aeval (uUp Q x) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, d0UpLoc, aeval_X]
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceDIte, d0SrcAtBase, awayLiftAlgHom_algebraMap, aeval_X]
      dsimp only [uUp, d0BasePt]
      change baseInit x (d0Src (upDirectIdx c ⟨i.val, hi⟩)) = layU Q (x 0) (x 1) (x 2) (x 3) (fam0Free i).1
      have hU := congrFun (upLimB_layB_eq_layU hMA hΔ hα hA c.succ) (fam0Free i).1
      rw [← hU]
      have hfin : i = Fin.castAdd 3 ⟨i.val, hi⟩ := Fin.ext rfl
      have hlt_all : ∀ (c' : Fin 4) (k' : Fin 4),
          weight (Fin.insertNth c'.succ true (fam0Free (Fin.castAdd 3 k')).1) < 4 := by decide
      have hlt : weight (Fin.insertNth c.succ true (fam0Free i).1) < 4 := by
        rw [hfin]; exact hlt_all c ⟨i.val, hi⟩
      simp only [S2T.upLimB, hlt, ↓reduceDIte]
      have hsub := upperInitMap_fam0Free_direct_eq c ⟨i.val, hi⟩
      rw [← hfin] at hsub
      simpa [upperInitMap, hlt] using (congrArg (baseInit x) hsub).symm
    · simp only [hi, ↓reduceDIte, map_mul]
      set k : Fin 3 := ⟨i.val - 4, by omega⟩
      set m := upSolveFace c k
      have hik : i = Fin.natAdd 4 k := Fin.ext (by dsimp [k]; omega)
      rw [hik, uUp_lag_eq_x4Val hMA hΔ hα hA k]
      have hA_ev : d0SrcAtBase hMA hΔ hα hA hg1
          (algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx m) (lowA7 Q x))) =
          eval x (allDegA Q) := by
        simp only [d0SrcAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval, eval_rename]
        have hc : d0BasePt x ∘ lowVarIdx m = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x m)
        rw [hc, eval_uLow_lowA7 hMA]
      have hB_ev : d0SrcAtBase hMA hΔ hα hA hg1
          (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x))) =
          -eval (uLow x) (lowB7 Q x) := by
        simp only [d0SrcAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval, map_neg, eval_rename]
        have hc : d0BasePt x ∘ lowVarIdx m = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x m)
        rw [hc]
      have hinv := congrArg (d0SrcAtBase hMA hΔ hα hA hg1) (mul_regularInv (d0Src_lowA7_isUnit Q x m))
      rw [map_mul, map_one, hA_ev] at hinv
      have hBadd := eval_uLow_lowB7_add hMA hΔ hα
      rw [eval_uLow_lowA7 hMA] at hBadd
      rw [hB_ev]
      apply mul_left_cancel₀ hA
      linear_combination -eval (uLow x) (lowB7 Q x) * hinv - hBadd
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun hcomp P

theorem constantCoeff_d0FaceSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (i : Fin 7) :
    PowerSeries.constantCoeff (d0FaceSer hMA hΔ hα hA hg1 c i) = 0 := by
  simp only [d0FaceSer, map_sub, constantCoeff_d0SrcToSer, d0SrcAtBase_d0UpLoc, eval_X,
    PowerSeries.constantCoeff_C, sub_self]

theorem coeff_one_d0FaceSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (i : Fin 7) :
    PowerSeries.coeff 1 (d0FaceSer hMA hΔ hα hA hg1 c i) = linForm (d0Jac Q x c i) := by
  rw [d0FaceSer, map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
  by_cases hi : i.val < 4
  · simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte, d0SrcToSer, awayLiftAlgHom_algebraMap]
    rw [coeff_one_d0PolyToSer]
    congr 1; funext j
    simp only [d0Jac, genericJac, pderiv_X, Pi.single_apply]
    fin_cases i
    · by_cases hje : j = upDirectIdx c 0 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 1 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 2 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 3 <;> simp [hje, eq_comm]
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte]
    set k : Fin 3 := ⟨i.val - 4, by omega⟩
    set m := upSolveFace c k
    set z := d0SrcToSer hMA hΔ hα hA hg1
      (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x m))
    have hmul : d0PolyToSer x (rename (lowVarIdx m) (lowA7 Q x)) * z =
        d0PolyToSer x (-rename (lowVarIdx m) (lowB7 Q x)) := by
      have h1 : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx m) (lowA7 Q x)) *
          (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) *
            regularInv (d0Src_lowA7_isUnit Q x m)) =
          algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) := by
        have hinv := mul_regularInv (d0Src_lowA7_isUnit Q x m)
        linear_combination algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) * hinv
      have hL (R : D0Ring K) : d0SrcToSer hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) R) =
          d0PolyToSer x R := IsLocalization.lift_eq _ R
      have h2 := congrArg (d0SrcToSer hMA hΔ hα hA hg1) h1
      rw [map_mul, hL, hL] at h2
      exact h2
    have hc1 := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_one_mul, constantCoeff_d0PolyToSer, coeff_one_d0PolyToSer,
      coeff_one_d0PolyToSer] at hc1
    have hcz : PowerSeries.constantCoeff z = C (x4Val Q x) := by
      rw [constantCoeff_d0SrcToSer]
      have hup := d0SrcAtBase_d0UpLoc hMA hΔ hα hA hg1 c (X i)
      simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte, eval_X] at hup
      have hik : i = Fin.natAdd 4 k := Fin.ext (by dsimp [k]; omega)
      have hup_val : uUp Q x i = x4Val Q x := by rw [hik]; exact uUp_lag_eq_x4Val hMA hΔ hα hA k
      rw [hup_val] at hup
      exact congrArg C hup
    have hA_ev : eval (d0BasePt x) (rename (lowVarIdx m) (lowA7 Q x)) = eval (uLow x) (lowA7 Q x) := by
      rw [eval_rename, show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)]
    have hB_ev : eval (uLow x) (-lowB7 Q x) = x4Val Q x * eval (uLow x) (lowA7 Q x) := by
      have := eval_uLow_lowB7_add hMA hΔ hα; rw [map_neg]; linear_combination -this
    have hA_ne : eval (uLow x) (lowA7 Q x) ≠ 0 := by rw [eval_uLow_lowA7 hMA]; exact hA
    rw [hcz, hA_ev] at hc1
    have hC_ne : (C (eval (uLow x) (lowA7 Q x)) : D0Ring K) ≠ 0 := C_ne_zero.mpr hA_ne
    apply mul_left_cancel₀ hC_ne
    rw [show C (eval (uLow x) (lowA7 Q x)) * PowerSeries.coeff 1 z =
      linForm (fun j ↦ eval (d0BasePt x) (pderiv j (-rename (lowVarIdx m) (lowB7 Q x)))) -
      linForm (fun j ↦ eval (d0BasePt x) (pderiv j (rename (lowVarIdx m) (lowA7 Q x)))) * C (x4Val Q x) by
        linear_combination hc1]
    unfold linForm
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpd_ren (P : MvPolynomial (Fin 7) K) :
        eval (d0BasePt x) (pderiv j (rename (lowVarIdx m) P)) =
          match lowVarSlot m j with
          | some a => eval (uLow x) (pderiv a P)
          | none => 0 := by
      rw [pderiv_rename_sum, map_sum]
      cases hs : lowVarSlot m j with
      | none =>
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [(lowVarSlot_eq_none_iff m j).mp hs a]
      | some a =>
        rw [Finset.sum_eq_single a]
        · simp [(lowVarSlot_eq_some_iff m j a).mp hs, eval_rename,
            show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)]
        · intro b _ hba
          have hne : lowVarIdx m b ≠ j := fun h ↦ hba (lowVarIdx_injective m (h.trans ((lowVarSlot_eq_some_iff m j a).mp hs).symm))
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    dsimp only
    rw [show -rename (lowVarIdx m) (lowB7 Q x) = rename (lowVarIdx m) (-lowB7 Q x) by rw [map_neg],
      hpd_ren (-lowB7 Q x), hpd_ren (lowA7 Q x)]
    have hd0j : d0Jac Q x c i j =
        match lowVarSlot m j with
        | some a => rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) a
        | none => 0 := by
      dsimp only [d0Jac, genericJac, m, k]
      fin_cases i
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · rfl
      · rfl
      · rfl
    rw [hd0j]
    cases lowVarSlot m j with
    | none => simp
    | some a =>
      have hval : eval (uLow x) (pderiv a (-lowB7 Q x)) - eval (uLow x) (pderiv a (lowA7 Q x)) * x4Val Q x =
          eval (uLow x) (lowA7 Q x) * rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) a := by
        unfold rationalNormal
        field_simp [hA_ne]
        linear_combination eval (uLow x) (pderiv a (lowA7 Q x)) * hB_ev
      have hC := congrArg (fun r : K ↦ (C r : D0Ring K) * X j) hval
      simp only [map_sub, map_mul] at hC
      linear_combination hC

/-- Translation `AlgEquiv` `P(X) ↦ P(X + u)` on `MvPolynomial (Fin 7) K`. -/
def d0Shift (u : Fin 7 → K) : MvPolynomial (Fin 7) K ≃ₐ[K] MvPolynomial (Fin 7) K :=
  AlgEquiv.ofAlgHom
    (aeval fun i : Fin 7 ↦ X i + C (u i))
    (aeval fun i : Fin 7 ↦ X i - C (u i))
    (by apply MvPolynomial.algHom_ext; intro i; simp)
    (by apply MvPolynomial.algHom_ext; intro i; simp)

theorem eval_zero_d0Shift (u : Fin 7 → K) (P : MvPolynomial (Fin 7) K) :
    eval (0 : Fin 7 → K) (d0Shift u P) = eval u P := by
  rw [d0Shift, AlgEquiv.ofAlgHom_apply, eval_aeval_eq]
  congr 2; funext i; simp

theorem eval_d0Shift (u v : Fin 7 → K) (P : MvPolynomial (Fin 7) K) :
    eval v (d0Shift u P) = eval (v + u) P := by
  rw [d0Shift, AlgEquiv.ofAlgHom_apply, eval_aeval_eq]
  congr 2; funext i; simp

theorem d0SrcToSer_d0UpLoc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (P : MvPolynomial (Fin 7) K) :
    d0SrcToSer hMA hΔ hα hA hg1 (d0UpLoc Q x c P) =
      aeval (d0FaceSer hMA hΔ hα hA hg1 c) (d0Shift (uUp Q x) P) := by
  have hcomp : (d0SrcToSer hMA hΔ hα hA hg1).comp (d0UpLoc Q x c) =
      (aeval (d0FaceSer hMA hΔ hα hA hg1 c)).comp (d0Shift (uUp Q x)).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i
    change d0SrcToSer hMA hΔ hα hA hg1 (d0UpLoc Q x c (X i)) =
      aeval (d0FaceSer hMA hΔ hα hA hg1 c) (d0Shift (uUp Q x) (X i))
    rw [d0Shift, AlgEquiv.ofAlgHom_apply, aeval_X, map_add, aeval_X, aeval_C, d0FaceSer,
      IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq]
    ring
  exact AlgHom.congr_fun hcomp P

theorem isRelPrime_d0Shift (u : Fin 7 → K) {a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b) :
    IsRelPrime (d0Shift u a) (d0Shift u b) := by
  intro d hda hdb
  have hu : IsUnit ((d0Shift u).symm d) :=
    hcop (by simpa using map_dvd (d0Shift u).symm hda) (by simpa using map_dvd (d0Shift u).symm hdb)
  simpa using hu.map (d0Shift u).toRingHom

theorem notMem_vars_d0Shift {u : Fin 7 → K} {P : MvPolynomial (Fin 7) K} {i : Fin 7}
    (hi : i ∉ P.vars) : i ∉ (d0Shift u P).vars := by
  have hdeg0 : P.degreeOf i = 0 := by
    by_contra hne; exact hi (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hdeg_s : (d0Shift u P).degreeOf i = 0 := by
    rw [d0Shift, AlgEquiv.ofAlgHom_apply]
    conv_lhs => rw [P.as_sum, map_sum]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le i P.support _).trans (Finset.sup_le fun s hs ↦ ?_))
    rw [aeval_monomial]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have hC : (algebraMap K (MvPolynomial (Fin 7) K) (P.coeff s)).degreeOf i = 0 := by
      rw [MvPolynomial.algebraMap_eq]; simp
    rw [hC, zero_add, Finsupp.prod]
    have hsi : s i = 0 := by
      have := (MvPolynomial.le_degreeOf_of_mem_support i hs).trans (le_of_eq hdeg0); omega
    have hprod0 : ∀ t : Finset (Fin 7), (∀ j ∈ t, j ≠ i) →
        (∏ k ∈ t, (X k + C (u k) : MvPolynomial (Fin 7) K) ^ s k).degreeOf i = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert j t' hj ih =>
        intro hall
        rw [Finset.prod_insert hj]
        have hji : j ≠ i := hall j (Finset.mem_insert_self j t')
        have hj0 : ((X j + C (u j) : MvPolynomial (Fin 7) K) ^ s j).degreeOf i = 0 := by
          have h0 : (X j + C (u j) : MvPolynomial (Fin 7) K).degreeOf i ≤ 0 :=
            (MvPolynomial.degreeOf_add_le i (X j) (C (u j))).trans
              (by simp [MvPolynomial.degreeOf_X, Ne.symm hji])
          have h1 := (MvPolynomial.degreeOf_pow_le i (X j + C (u j)) (s j)).trans
            (Nat.mul_le_mul_left _ h0)
          omega
        have ht0 := ih (fun k hk ↦ hall k (Finset.mem_insert_of_mem hk))
        have hle := (MvPolynomial.degreeOf_mul_le i _ _).trans (add_le_add (le_of_eq hj0) (le_of_eq ht0))
        omega
    exact le_of_eq (hprod0 s.support fun j hj hji ↦ by
      subst hji; exact (Finsupp.mem_support_iff.mp hj) hsi)
  intro hmem; exact mem_vars_iff_degreeOf_ne_zero.mp hmem hdeg_s

end D0PowerSeries

/-! ## Section 2. `g`-Scaling Bridge & Layered Minors -/

section D0ScalingAndMinors

variable {K : Type*} [Field K]

/-- Invertible diagonal scaling `scaleG g` on `Fin 7 → K` multiplying lag slots `4, 5, 6` by `g`. -/
def scaleG (g : K) : (Fin 7 → K) →ₗ[K] (Fin 7 → K) where
  toFun v i := if i.val < 4 then v i else g * v i
  map_add' u v := by ext i; dsimp; by_cases hi : i.val < 4 <;> simp [hi, mul_add]
  map_smul' a v := by ext i; dsimp; by_cases hi : i.val < 4 <;> simp [hi]; ring

theorem scaleG_mul_inv {g : K} (hg : g ≠ 0) (v : Fin 7 → K) :
    scaleG g (scaleG g⁻¹ v) = v := by
  ext i; dsimp only [scaleG, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.val < 4 <;> simp [hi, mul_inv_cancel_left₀ hg]

theorem scaleG_inv_mul {g : K} (hg : g ≠ 0) (v : Fin 7 → K) :
    scaleG g⁻¹ (scaleG g v) = v := by
  ext i; dsimp only [scaleG, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.val < 4 <;> simp [hi, inv_mul_cancel_left₀ hg]

/-- Exact relation `act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c) n = scaleG g (act (stratumJac (p/g) (q/g) c) n)`. -/
theorem act_genericJac_eq_scaleG {p q g : K} (hg : g ≠ 0) (c : Fin 4) (n : Fin 11 → K) :
    RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c) n =
      scaleG g (RegCascade.act (stratumJac (p / g) (q / g) c) n) := by
  ext i
  fin_cases i
  · simp [RegCascade.act, scaleG, stratumJac, genericJac]
  · simp [RegCascade.act, scaleG, stratumJac, genericJac]
  · simp [RegCascade.act, scaleG, stratumJac, genericJac]
  · simp [RegCascade.act, scaleG, stratumJac, genericJac]
  · dsimp only [RegCascade.act, scaleG, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_right (by decide : ¬ (4 : ℕ) < 4), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [stratumJac, genericJac]
    cases lowVarSlot (upSolveFace c 0) j with
    | none => simp
    | some a => fin_cases a <;> simp <;> field_simp [hg]
  · dsimp only [RegCascade.act, scaleG, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_right (by decide : ¬ (5 : ℕ) < 4), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [stratumJac, genericJac]
    cases lowVarSlot (upSolveFace c 1) j with
    | none => simp
    | some a => fin_cases a <;> simp <;> field_simp [hg]
  · dsimp only [RegCascade.act, scaleG, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_right (by decide : ¬ (6 : ℕ) < 4), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [stratumJac, genericJac]
    cases lowVarSlot (upSolveFace c 2) j with
    | none => simp
    | some a => fin_cases a <;> simp <;> field_simp [hg]

/-- Face 1 surjectivity of `genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0` for `g ≠ 0`. -/
theorem genericJac_face1_surjective {p q g : K} (hg : g ≠ 0) :
    Function.Surjective (RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0)) := by
  let cols : Fin 7 → Fin 11 := ![1, 5, 6, 7, 8, 9, 10]
  have hdet : ((genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0).submatrix id cols).det ≠ 0 := by
    rw [generic_onto_face1]
    simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hg hg) hg)
  let M7 := (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0).submatrix id cols
  have hu : IsUnit M7.det := isUnit_iff_ne_zero.mpr hdet
  intro y
  let w7 : Fin 7 → K := M7⁻¹ *ᵥ y
  let n : Fin 11 → K := fun j ↦ ∑ k : Fin 7, if cols k = j then w7 k else 0
  refine ⟨n, ?_⟩
  ext i
  have h1 : RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n i = (M7 *ᵥ w7) i := by
    simp only [RegCascade.act, Matrix.mulVec, dotProduct, n, M7, Matrix.submatrix_apply, id]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (cols k)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ (cols k)) h
  rw [h1]
  have hmul : (M7 * M7⁻¹) *ᵥ y = y := by rw [Matrix.mul_nonsing_inv M7 hu, Matrix.one_mulVec]
  simpa only [w7, Matrix.mulVec_mulVec] using congrFun hmul i

/-- Transported `d0_closure_face4` for `genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0])`. -/
theorem d0_closure_face4 {p q g : K} (hp : p ≠ 0) (hg : g ≠ 0) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K,
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3) n ∈ T →
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n ∈ T) :
    ∀ e : Fin 7 → K, e ∈ T := by
  have hT' := closure_pne_face4 (p := p / g) (q := q / g) (div_ne_zero hp hg) (T.comap (scaleG g))
    fun n hn ↦ by
      change scaleG g (RegCascade.act (stratumJac (p / g) (q / g) 0) n) ∈ T
      rw [← act_genericJac_eq_scaleG hg]
      exact hclos n (by rw [act_genericJac_eq_scaleG hg]; exact hn)
  intro e
  have h := hT' (scaleG g⁻¹ e)
  change scaleG g (scaleG g⁻¹ e) ∈ T at h
  rwa [scaleG_mul_inv hg] at h

/-- Transported `d0_closure_face3` for `genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0])`. -/
theorem d0_closure_face3 {p q g : K} (hp : p ≠ 0) (hg : g ≠ 0) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K,
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 2) n ∈ T →
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n ∈ T) :
    ∀ e : Fin 7 → K, e 6 = 0 → e ∈ T := by
  have hT' := closure_pne_face3 (p := p / g) (q := q / g) (div_ne_zero hp hg) (T.comap (scaleG g))
    fun n hn ↦ by
      change scaleG g (RegCascade.act (stratumJac (p / g) (q / g) 0) n) ∈ T
      rw [← act_genericJac_eq_scaleG hg]
      exact hclos n (by rw [act_genericJac_eq_scaleG hg]; exact hn)
  intro e he6
  have h := hT' (scaleG g⁻¹ e) (by simp [scaleG, he6])
  change scaleG g (scaleG g⁻¹ e) ∈ T at h
  rwa [scaleG_mul_inv hg] at h

/-- Transported `d0_closure_face2` for `genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0])`. -/
theorem d0_closure_face2 {p q g : K} (hg : g ≠ 0) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K,
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 1) n ∈ T →
      RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n ∈ T) :
    Pi.single (2 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (3 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (0 : Fin 7) (1 : K) + p • Pi.single (4 : Fin 7) (1 : K) ∈ T := by
  obtain ⟨h2, h3, h04⟩ := closure_pne_face2 (p := p / g) (q := q / g) (T.comap (scaleG g))
    fun n hn ↦ by
      change scaleG g (RegCascade.act (stratumJac (p / g) (q / g) 0) n) ∈ T
      rw [← act_genericJac_eq_scaleG hg]
      exact hclos n (by rw [act_genericJac_eq_scaleG hg]; exact hn)
  change scaleG g (Pi.single (2 : Fin 7) (1 : K)) ∈ T at h2
  change scaleG g (Pi.single (3 : Fin 7) (1 : K)) ∈ T at h3
  change scaleG g (Pi.single (0 : Fin 7) (1 : K) + (p / g) • Pi.single (4 : Fin 7) (1 : K)) ∈ T at h04
  refine ⟨?_, ?_, ?_⟩
  · convert h2 using 1; ext i; fin_cases i <;> simp [scaleG]
  · convert h3 using 1; ext i; fin_cases i <;> simp [scaleG]
  · convert h04 using 1; ext i; fin_cases i <;> simp [scaleG, mul_div_cancel₀ _ hg]

/-- `W(1,2)` 4-row projection matrix `(w₀₁, l₂, l₃, l₁ - p s₀)` for general `(p, g)`. -/
def d0W12Mat (p : K) : Matrix (Fin 4) (Fin 7) K :=
  Matrix.of ![![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
              ![0, 0, 0, 0, 0, 0, 1], ![-p, 0, 0, 0, 1, 0, 0]]

/-- Surjectivity of `d0W12Mat p ∘ genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c` for `c = 2` (Face 3)
and `c = 3` (Face 4). -/
theorem d0W12_proj_surjective {p q g : K} (hp : p ≠ 0) (hg : g ≠ 0) {c : Fin 4} (hc : c = 2 ∨ c = 3) :
    Function.Surjective fun n : Fin 11 → K ↦
      d0W12Mat p *ᵥ RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c) n := by
  let W₀ : Matrix (Fin 4) (Fin 7) K := d0W12Mat (p / g)
  have hrel (n : Fin 11 → K) :
      d0W12Mat p *ᵥ RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c) n =
        fun r : Fin 4 ↦ (if r = 0 then (1 : K) else g) *
          (W₀ *ᵥ RegCascade.act (stratumJac (p / g) (q / g) c) n) r := by
    rw [act_genericJac_eq_scaleG hg]
    ext r
    simp only [Matrix.mulVec, dotProduct, d0W12Mat, W₀, Matrix.of_apply, scaleG,
      LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases r
    · simp [Fin.sum_univ_seven]
    · simp [Fin.sum_univ_seven]
    · simp [Fin.sum_univ_seven]
    · rw [Fin.sum_univ_seven, Fin.sum_univ_seven]
      set v := RegCascade.act (stratumJac (p / g) (q / g) c) n
      change (-p * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 1 * (g * v 4) + 0 * (g * v 5) + 0 * (g * v 6)) =
        g * (-(p / g) * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 1 * v 4 + 0 * v 5 + 0 * v 6)
      field_simp [hg]; ring
  have hsurj0 : Function.Surjective fun n : Fin 11 → K ↦
      W₀ *ᵥ RegCascade.act (stratumJac (p / g) (q / g) c) n := by
    have hcols : ∃ cols : Fin 4 → Fin 11,
        ((W₀ * stratumJac (p / g) (q / g) c).submatrix id cols).det ≠ 0 := by
      rcases hc with rfl | rfl
      · refine ⟨![6, 10, 8, 3], ?_⟩
        dsimp only [W₀, d0W12Mat]
        rw [stratumJac_pne_W12_proj_face3 (p / g) (q / g)]
        exact neg_ne_zero.mpr (div_ne_zero hp hg)
      · refine ⟨![7, 10, 9, 4], ?_⟩
        dsimp only [W₀, d0W12Mat]
        rw [stratumJac_pne_W12_proj_face4 (p / g) (q / g)]
        exact neg_ne_zero.mpr (div_ne_zero hp hg)
    obtain ⟨cols, hdet⟩ := hcols
    let M4 := (W₀ * stratumJac (p / g) (q / g) c).submatrix id cols
    have hu : IsUnit M4.det := isUnit_iff_ne_zero.mpr hdet
    intro y
    let w4 : Fin 4 → K := M4⁻¹ *ᵥ y
    let n : Fin 11 → K := fun j ↦ ∑ k : Fin 4, if cols k = j then w4 k else 0
    refine ⟨n, ?_⟩
    dsimp only
    have hact : W₀ *ᵥ RegCascade.act (stratumJac (p / g) (q / g) c) n =
        (W₀ * stratumJac (p / g) (q / g) c) *ᵥ n := by
      ext r
      simp only [Matrix.mulVec, dotProduct, RegCascade.act, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hact]
    ext r
    have h1 : ((W₀ * stratumJac (p / g) (q / g) c) *ᵥ n) r = (M4 *ᵥ w4) r := by
      simp only [Matrix.mulVec, dotProduct, n, M4, Matrix.submatrix_apply, id]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (cols k)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ (cols k)) h
    rw [h1]
    have hmul : (M4 * M4⁻¹) *ᵥ y = y := by rw [Matrix.mul_nonsing_inv M4 hu, Matrix.one_mulVec]
    simpa only [w4, Matrix.mulVec_mulVec] using congrFun hmul r
  intro y
  obtain ⟨n, hn⟩ := hsurj0 (fun r ↦ if r = 0 then y r else g⁻¹ * y r)
  refine ⟨n, ?_⟩
  dsimp only at hn ⊢
  rw [hrel, hn]
  ext r; by_cases hr : r = 0 <;> simp [hr, mul_inv_cancel_left₀ hg]

private theorem det_fin6_block_id4_w01 (M : Matrix (Fin 6) (Fin 6) K)
    (h0 : ∀ j : Fin 6, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 6, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 6, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 6, M 3 j = if j = 3 then 1 else 0) :
    M.det = M 4 4 * M 5 5 - M 4 5 * M 5 4 := by
  have hrow0 : ∀ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
      (∀ j : Fin (n + 1), A 0 j = if j = 0 then 1 else 0) →
      A.det = (A.submatrix Fin.succ Fin.succ).det := by
    intro n A hA
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [hA, Fin.succAbove_zero]
    · intro j _ hj; simp [hA j, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrow0 M h0]
  rw [hrow0 _ (fun j ↦ by
    simp only [Matrix.submatrix_apply]
    change M 1 (Fin.succ j) = if j = 0 then 1 else 0
    rw [h1 (Fin.succ j)]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, show Fin.succ j ≠ (1 : Fin 6) from fun h ↦ hj (Fin.succ_injective _ h)])]
  rw [hrow0 _ (fun j ↦ by
    simp only [Matrix.submatrix_apply]
    change M 2 (Fin.succ (Fin.succ j)) = if j = 0 then 1 else 0
    rw [h2 (Fin.succ (Fin.succ j))]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, show Fin.succ (Fin.succ j) ≠ (2 : Fin 6) from fun h ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ h))])]
  rw [hrow0 _ (fun j ↦ by
    simp only [Matrix.submatrix_apply]
    change M 3 (Fin.succ (Fin.succ (Fin.succ j))) = if j = 0 then 1 else 0
    rw [h3 (Fin.succ (Fin.succ (Fin.succ j)))]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, show Fin.succ (Fin.succ (Fin.succ j)) ≠ (3 : Fin 6) from fun h ↦
        hj (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ h)))])]
  rw [Matrix.det_fin_two]
  rfl

/-- Face 4 (`c = 3`) 6×6 minor deleting row `6` (`l₃`) at `![0, p, q, 0, g, 0, 0]` using columns `![4, 7, 9, 10, 1, 2]`: `det = -p²`. -/
theorem d0_face4_del_l3_minor' (p q g : K) :
    ((genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3).submatrix (Fin.succAbove (6 : Fin 7))
      ![4, 7, 9, 10, 1, 2]).det = -p ^ 2 := by
  rw [det_fin6_block_id4_w01]
  · change (0 : K) * 0 - p * p = -p ^ 2; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Face 4 (`c = 3`) 3×3 projection onto `{0, 1, 4}` (`{s₀, w₀₁, l₁}`) using columns `![4, 7, 2]`: `det = p`. -/
theorem d0_face4_proj_014_minor (p q g : K) :
    ((genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3).submatrix (![0, 1, 4] : Fin 3 → Fin 7)
      ![4, 7, 2]).det = p := by
  rw [Matrix.det_fin_three]
  dsimp [genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- Surjectivity of Face-4 projection onto `{0, 1, 4}` (`s₀, w₀₁, l₁`) when `p ≠ 0`. -/
theorem d0_face4_proj_014_surjective {p q g : K} (hp : p ≠ 0) :
    Function.Surjective fun n : Fin 11 → K ↦
      fun k : Fin 3 ↦ RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3) n (![0, 1, 4] k) := by
  let rows : Fin 3 → Fin 7 := ![0, 1, 4]
  let cols : Fin 3 → Fin 11 := ![4, 7, 2]
  let M3 := (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3).submatrix rows cols
  have hu : IsUnit M3.det := isUnit_iff_ne_zero.mpr (by rw [d0_face4_proj_014_minor]; exact hp)
  intro y
  let w3 : Fin 3 → K := M3⁻¹ *ᵥ y
  let n : Fin 11 → K := fun j ↦ ∑ k : Fin 3, if cols k = j then w3 k else 0
  refine ⟨n, ?_⟩
  ext r
  dsimp only
  have h1 : RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3) n (rows r) = (M3 *ᵥ w3) r := by
    simp only [RegCascade.act, Matrix.mulVec, dotProduct, n, M3, Matrix.submatrix_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (cols k)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ (cols k)) h
  rw [h1]
  have hmul : (M3 * M3⁻¹) *ᵥ y = y := by rw [Matrix.mul_nonsing_inv M3 hu, Matrix.one_mulVec]
  simpa only [w3, Matrix.mulVec_mulVec] using congrFun hmul r

end D0ScalingAndMinors

/-! ## Section 3. `Fam₀` Aliveness & Non-Dead Face Dominance -/

section D0Aliveness

variable {K : Type*} [Field K]

/-- Fixed-`x` Wronskian of `(-lowB7, lowA7)` in slot `i : Fin 7`:
`lowA7 * (-∂_i lowB7) - (-lowB7) * ∂_i lowA7 = -(lowA7 * ∂_i lowB7 - lowB7 * ∂_i lowA7)`. -/
def d0Wronskian7 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i : Fin 7) :
    MvPolynomial (Fin 7) K :=
  lowA7 Q x * pderiv i (-lowB7 Q x) - (-lowB7 Q x) * pderiv i (lowA7 Q x)

/-- Rational lower-face derivative `d(m, i)` in `D0Frac K` on `𝒟₀`. -/
def d0RatDeriv (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 4) (i : Fin 7) :
    D0Frac K :=
  algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (d0Wronskian7 Q x i)) /
    algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (lowA7 Q x)) ^ 2

theorem fracDeriv_d0UpCoord_eq_genericJac [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (c : Fin 4) (i : Fin 7) (j : Fin 11) :
    fracDeriv j (d0UpCoord Q x c i) = genericJac (d0RatDeriv Q x) c i j := by
  have hlow (m : Fin 4) :
      fracDeriv j (d0LowSolve Q x m) =
        match lowVarSlot m j with
        | some a => d0RatDeriv Q x m a
        | none => 0 := by
    rw [d0LowSolve, fracDeriv_div j _ _ (rename_lowA7_ne_zero hMA hA m),
      show (-rename (lowVarIdx m) (lowB7 Q x)) = rename (lowVarIdx m) (-lowB7 Q x) by rw [map_neg],
      pderiv_rename_sum, pderiv_rename_sum]
    have hsum (P : MvPolynomial (Fin 7) K) :
        (∑ a : Fin 7, if lowVarIdx m a = j then rename (lowVarIdx m) (pderiv a P) else 0) =
          match lowVarSlot m j with
          | some a => rename (lowVarIdx m) (pderiv a P)
          | none => 0 := by
      cases hs : lowVarSlot m j with
      | none =>
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [(lowVarSlot_eq_none_iff m j).mp hs a]
      | some a =>
        rw [Finset.sum_eq_single a]
        · simp [(lowVarSlot_eq_some_iff m j a).mp hs]
        · intro b _ hba
          have hne : lowVarIdx m b ≠ j := fun h ↦
            hba (lowVarIdx_injective m (h.trans ((lowVarSlot_eq_some_iff m j a).mp hs).symm))
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum (-lowB7 Q x), hsum (lowA7 Q x)]
    cases lowVarSlot m j with
    | none => simp
    | some a =>
      simp only [d0RatDeriv, d0Wronskian7, map_sub, map_mul, map_neg]
      ring
  by_cases hi : i.val < 4
  · rw [d0UpCoord, dite_eq_left hi, fracDeriv_algebraMap, pderiv_X]
    simp only [genericJac]
    fin_cases i
    · by_cases hje : j = upDirectIdx c 0 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 1 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 2 <;> simp [hje, eq_comm]
    · by_cases hje : j = upDirectIdx c 3 <;> simp [hje, eq_comm]
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · rw [d0UpCoord, dite_eq_right hi, hlow]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · rfl
    · rfl
    · rfl

theorem d0RatDeriv_ne_zero_of_wronskian_ne [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (m : Fin 4) {i : Fin 7} (hw : d0Wronskian7 Q x i ≠ 0) :
    d0RatDeriv Q x m i ≠ 0 := by
  have hnum : algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (d0Wronskian7 Q x i)) ≠ 0 :=
    fun hz ↦ hw ((rename_injective (lowVarIdx m) (lowVarIdx_injective m))
      (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz)))
  have hden : algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (lowA7 Q x)) ≠ 0 :=
    fun hz ↦ rename_lowA7_ne_zero hMA hA m
      (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))
  exact div_ne_zero hnum (pow_ne_zero 2 hden)

/-- Face 1 (`c = 0`) is ALWAYS non-dead when `g₁ ≠ 0` and `h ≠ 0`. -/
theorem d0_face1_nondead [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0) :
    aeval (d0UpCoord Q x 0) h ≠ 0 := by
  have hw4 : d0Wronskian7 Q x 4 ≠ 0 := by
    intro hz
    have he := congrArg (eval (uLow x)) hz
    rw [map_zero] at he
    have hr := rationalNormal_low7_eq hMA hΔ hα hA 4
    rw [fam0Free_val_eq.2.2.2.2.1] at hr
    apply hg1
    change -eval (splitProfX Q x) (pderiv (lagW3 1) Q) / eval x (allDegA Q) = 0
    rw [← hr]; unfold rationalNormal
    have hnum : eval (uLow x) (lowA7 Q x) * eval (uLow x) (pderiv 4 (-lowB7 Q x)) -
        eval (uLow x) (-lowB7 Q x) * eval (uLow x) (pderiv 4 (lowA7 Q x)) = 0 := by
      simpa [d0Wronskian7] using he
    rw [hnum, zero_div]
  intro hzero
  apply hh
  refine algIndep_of_jacobian_det_ne_zero (d0UpCoord Q x 0) ![1, 5, 6, 7, 8, 9, 10] ?_ h hzero
  have hmat : Matrix.of (fun i j : Fin 7 ↦ fracDeriv (![1, 5, 6, 7, 8, 9, 10] j) (d0UpCoord Q x 0 i)) =
      (genericJac (d0RatDeriv Q x) 0).submatrix id ![1, 5, 6, 7, 8, 9, 10] := by
    ext i j; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA 0 i _
  rw [hmat, generic_onto_face1]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 1 hw4)
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 2 hw4))
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 3 hw4))

/-- Faces 2 and 3 are BOTH non-dead when `s₀` and `l₂` are alive on `Fam₀_x`. -/
theorem d0_face23_nondead_of_l2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (hw0 : d0Wronskian7 Q x 0 ≠ 0) (hw5 : d0Wronskian7 Q x 5 ≠ 0)
    {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0) :
    aeval (d0UpCoord Q x 1) h ≠ 0 ∧ aeval (d0UpCoord Q x 2) h ≠ 0 := by
  constructor
  · intro hzero; apply hh
    refine algIndep_of_jacobian_det_ne_zero (d0UpCoord Q x 1) ![2, 5, 8, 9, 0, 6, 7] ?_ h hzero
    have hmat : Matrix.of (fun i j : Fin 7 ↦ fracDeriv (![2, 5, 8, 9, 0, 6, 7] j) (d0UpCoord Q x 1 i)) =
        (genericJac (d0RatDeriv Q x) 1).submatrix id ![2, 5, 8, 9, 0, 6, 7] := by
      ext i j; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA 1 i _
    rw [hmat, generic_onto_face2_of_l2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 0 hw0)
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 2 hw5))
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 3 hw5))
  · intro hzero; apply hh
    refine algIndep_of_jacobian_det_ne_zero (d0UpCoord Q x 2) ![3, 6, 8, 10, 0, 7, 9] ?_ h hzero
    have hmat : Matrix.of (fun i j : Fin 7 ↦ fracDeriv (![3, 6, 8, 10, 0, 7, 9] j) (d0UpCoord Q x 2 i)) =
        (genericJac (d0RatDeriv Q x) 2).submatrix id ![3, 6, 8, 10, 0, 7, 9] := by
      ext i j; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA 2 i _
    rw [hmat, generic_onto_face3_of_l2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 0 hw5)
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 1 hw5))
      (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 3 hw0))

/-- Face 4 is non-dead when `s₀` and `l₃` are alive on `Fam₀_x`. -/
theorem d0_face4_nondead_of_l3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (hw0 : d0Wronskian7 Q x 0 ≠ 0) (hw6 : d0Wronskian7 Q x 6 ≠ 0)
    {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0) :
    aeval (d0UpCoord Q x 3) h ≠ 0 := by
  intro hzero; apply hh
  refine algIndep_of_jacobian_det_ne_zero (d0UpCoord Q x 3) ![4, 7, 9, 10, 0, 5, 6] ?_ h hzero
  have hmat : Matrix.of (fun i j : Fin 7 ↦ fracDeriv (![4, 7, 9, 10, 0, 5, 6] j) (d0UpCoord Q x 3 i)) =
      (genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 5, 6] := by
    ext i j; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA 3 i _
  rw [hmat, generic_onto_face4_of_l3]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 0 hw0)
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 1 hw6))
    (d0RatDeriv_ne_zero_of_wronskian_ne hMA hA 2 hw6))

/-- On `Sing {1}` with `¬ InactiveLagHessZero Q`, either `l₂` or `l₃` is alive on `Fam₀`
(`rename s1Collapse4 (wronskianSub Q (w3Sub 2)) ≠ 0 ∨ rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0`). -/
theorem s1Alive_l2_or_l3_of_hNe [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hg0 : clearedGradX Q (lagW3 0) = 0) (hg2 : clearedGradX Q (lagW3 2) = 0)
    (hg3 : clearedGradX Q (lagW3 3) = 0) (hH_ne : ¬ InactiveLagHessZero Q) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 2)) ≠ 0 ∨
      rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hW2, hW3⟩ := hboth
  apply hH_ne
  -- Helper: `pderiv (w3Sub i) (rename s1Collapse4 P) = rename s1Collapse4 (pderiv (w3Sub i) P)`
  have hpd_s1 (i : Fin 4) (P : MvPolynomial NonTop4 K) :
      pderiv (w3Sub i) (rename s1Collapse4 P) = rename s1Collapse4 (pderiv (w3Sub i) P) := by
    have huniq : ∀ u : NonTop4, s1Collapse4 u = w3Sub i ↔ u = w3Sub i := by revert i; decide
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      by_cases hu : u = w3Sub i
      · subst hu; simp [(huniq _).mpr rfl]
      · have hne : s1Collapse4 u ≠ w3Sub i := fun h ↦ hu ((huniq u).mp h)
        simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
  -- Helper: `eval (wLowNonTop x) (pderiv (w3Sub i) (wronskianSub Q (w3Sub j))) = -A(x) * h_{ij}(x)`
  have hprof (x : Fin 4 → K) :
      splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  have hext (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
    have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
    have hupd : update (extTop4 g 0) top4V t = extTop4 g t := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    have hupd0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    rw [hupd] at hlin
    rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
      eval_evalZeroVar, hupd0]
  have hpd_ext (v : NonTop4) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) (pderiv v.1 Q) =
        eval g (pderiv v (topBSub Q)) + t * eval g (pderiv v (topASub Q)) := by
    have hQ1 := eval_update_linear (hMA v.1) (extTop4 g t) 1
    have hQ0 := eval_update_linear (hMA v.1) (extTop4 g t) 0
    have hupd (s : K) : update (extTop4 g t) v.1 s = extTop4 (update g v s) t := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne v.2.symm]; simp
      · by_cases hwv : w = v.1
        · subst hwv; simp [v.2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
          simp [hw, hwv, hne]
    rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
    have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
    have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
    have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
    have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
    linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)
  have hpd2_ext (u v : NonTop4) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) (pderiv u.1 (pderiv v.1 Q)) =
        eval g (pderiv u (pderiv v (topBSub Q))) + t * eval g (pderiv u (pderiv v (topASub Q))) := by
    have hdegQ : (pderiv v.1 Q).degreeOf u.1 ≤ 1 := (degreeOf_pderiv_le' v.1 u.1 Q).trans (hMA u.1)
    have hdegB : (pderiv v (topBSub Q)).degreeOf u ≤ 1 :=
      (degreeOf_pderiv_le' v u _).trans (degreeOf_topBSub_le_one hMA u)
    have hdegA : (pderiv v (topASub Q)).degreeOf u ≤ 1 :=
      (degreeOf_pderiv_le' v u _).trans (degreeOf_topASub_le_one hMA u)
    have hQ1 := eval_update_linear hdegQ (extTop4 g t) 1
    have hQ0 := eval_update_linear hdegQ (extTop4 g t) 0
    have hupd (s : K) : update (extTop4 g t) u.1 s = extTop4 (update g u s) t := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne u.2.symm]; simp
      · by_cases hwu : w = u.1
        · subst hwu; simp [u.2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ u := fun h' ↦ hwu (congrArg Subtype.val h')
          simp [hw, hwu, hne]
    rw [hupd 1, hpd_ext v] at hQ1; rw [hupd 0, hpd_ext v] at hQ0
    have hB1 := eval_update_linear hdegB g 1; have hB0 := eval_update_linear hdegB g 0
    have hA1 := eval_update_linear hdegA g 1; have hA0 := eval_update_linear hdegA g 0
    linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)
  have hvan_ij (i j : Fin 4) (hgi : clearedGradX Q (lagW3 i) = 0)
      (hgj : clearedGradX Q (lagW3 j) = 0) (hWj : rename s1Collapse4 (wronskianSub Q (w3Sub j)) = 0) :
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        eval (splitProfX Q x) (pderiv (lagW3 i) (pderiv (lagW3 j) Q)) = 0 := by
    have hA_ne : allDegA Q ≠ 0 := by
      intro hz
      have hα_zero : allDegAlpha Q = 0 := by
        have hpd := congrArg (pderiv (0 : Fin 4)) hz
        simp only [allDegA, map_add, pderiv_X, Pi.single_eq_same, mul_one,
          Derivation.leibniz, smul_eq_mul, map_zero] at hpd
        have hnot (P : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ P) = 0 := by
          rw [pderiv_rename_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]
        rw [hnot, hnot, mul_zero, add_zero, add_zero] at hpd
        exact rename_injective Fin.succ (Fin.succ_injective _) (by simpa using hpd)
      exact hα hα_zero
    let Hij := clearX4 (allDegAlpha Q) (allDegBeta Q) (layerPoly (pderiv (lagW3 i) (pderiv (lagW3 j) Q)))
    have hHij_ev (y : Fin 4 → K) (hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0) :
        eval y Hij = eval (midTriple y) (allDegAlpha Q) ^
            (layerPoly (pderiv (lagW3 i) (pderiv (lagW3 j) Q))).totalDegree *
          eval (splitProfX Q y) (pderiv (lagW3 i) (pderiv (lagW3 j) Q)) := by
      rw [eval_clearX4 _ _ _ y hyα, eval_layerPoly]
      have hfn : (fun v : Vertex 4 ↦
          ![y 0, y 1, y 2, y 3, -eval (midTriple y) (allDegBeta Q) / eval (midTriple y) (allDegAlpha Q)]
            (weightFin5 v)) = splitProfX Q y := by
        funext v; rw [splitProfX_eq_weightFin5]; unfold x4Val; fin_cases v <;> rfl
      rw [hfn]
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (rename_injective Fin.succ (Fin.succ_injective _) (by simpa using h0))
    have hHij0 : Hij = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hA_ne) fun y hy ↦ ?_
      rw [map_mul, eval_rename] at hy
      have hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0 := by
        simpa only [show y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y from funext fun k ↦ by fin_cases k <;> rfl]
          using left_ne_zero_of_mul hy
      have hyA : eval y (allDegA Q) ≠ 0 := right_ne_zero_of_mul hy
      rw [hHij_ev y hyα]
      have hpd0 := congrArg (fun P ↦ eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub i) P)) hWj
      rw [hpd_s1, eval_rename, map_zero, map_zero] at hpd0
      have hc : wLowNonTop (y 0) (y 1) (y 2) (y 3) ∘ s1Collapse4 = wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
        funext u; unfold wLowNonTop wLowCollapse; fin_cases u <;> rfl
      rw [hc] at hpd0
      have hBA : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topBSub Q) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) = 0 := by
        rw [← hext, ← hprof y]; exact eval_splitProfX_eq_zero hMA hΔ hyα
      have hgi_ev : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub i) (topBSub Q)) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub i) (topASub Q)) = 0 := by
        rw [← hpd_ext (w3Sub i), ← hprof y]
        have h := congrArg (eval y) hgi
        rw [map_zero, eval_clearedGradX Q (lagW3 i) y hyα] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hyα)
      have hgj_ev : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub j) (topBSub Q)) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub j) (topASub Q)) = 0 := by
        rw [← hpd_ext (w3Sub j), ← hprof y]
        have h := congrArg (eval y) hgj
        rw [map_zero, eval_clearedGradX Q (lagW3 j) y hyα] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hyα)
      have hAy : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) = eval y (allDegA Q) := by
        have h1 := eval_uLow_lowA7 hMA y
        rw [lowA7, eval_aeval_eq] at h1
        have hprof' : (fun u : NonTop4 ↦ eval (uLow y) (lowFam0Map y u)) =
            wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
          funext u; dsimp only [lowFam0Map]
          cases hu : fam0FreeIdx u with
          | none => simp
          | some k => have hk := (fam0FreeIdx_eq_some_iff u k).mp hu; subst hk; simp [uLow]
        rwa [hprof'] at h1
      have hrel : -eval y (allDegA Q) * eval (splitProfX Q y) (pderiv (lagW3 i) (pderiv (lagW3 j) Q)) = 0 := by
        rw [hprof y]
        change -eval y (allDegA Q) *
          eval (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y))
            (pderiv (w3Sub i).1 (pderiv (w3Sub j).1 Q)) = 0
        rw [hpd2_ext (w3Sub i) (w3Sub j), ← hAy]
        unfold wronskianSub at hpd0
        rw [map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at hpd0
        linear_combination hpd0 -
          eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub i) (pderiv (w3Sub j) (topASub Q))) * hBA -
          eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub j) (topASub Q)) * hgi_ev +
          eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub i) (topASub Q)) * hgj_ev
      have h0 := (mul_eq_zero.mp hrel).resolve_left (neg_ne_zero.mpr hyA)
      rw [h0, mul_zero]
    intro x hxα
    have he := congrArg (eval x) hHij0
    rw [hHij_ev x hxα, map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hxα)
  exact ⟨hvan_ij 0 2 hg0 hg2 hW2, hvan_ij 0 3 hg0 hg3 hW3, hvan_ij 2 3 hg2 hg3 hW3⟩

/-- Converting `rename s1Collapse4 (wronskianSub Q (fam0Free i)) ≠ 0` into a nonzero polynomial
`Ω_i : MvPolynomial (Fin 4) K` whose nonvanishing implies `d0Wronskian7 Q x i ≠ 0`! -/
theorem exists_open_d0Wronskian7_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (i : Fin 7) (hW : rename s1Collapse4 (wronskianSub Q (fam0Free i)) ≠ 0) :
    ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧ ∀ x : Fin 4 → K, eval x Ω ≠ 0 → d0Wronskian7 Q x i ≠ 0 := by
  let fam0Split : NonTop4 → Fin 4 ⊕ Fin 7 := fun u ↦
    match fam0FreeIdx u with
    | some k => .inr k
    | none => .inl (⟨Cube.weight u.1, (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u⟩)
  let W11 : MvPolynomial (Fin 4 ⊕ Fin 7) K := rename fam0Split (wronskianSub Q (fam0Free i))
  have hW11_ne : W11 ≠ 0 := by
    intro hz
    apply hW
    let back : Fin 4 ⊕ Fin 7 → NonTop4 :=
      Sum.elim ![bSub, w1Sub 1, w2Sub 1 2 (by decide), w3Sub 0] fam0Free
    have hcomp : back ∘ fam0Split = s1Collapse4 := by
      funext u; fin_cases u <;> decide
    have h1 := congrArg (rename back) hz
    rw [rename_rename, hcomp, map_zero] at h1
    exact h1
  let W_curried : MvPolynomial (Fin 7) (MvPolynomial (Fin 4) K) :=
    sumAlgEquiv K (Fin 7) (Fin 4) (rename (Equiv.sumComm (Fin 4) (Fin 7)) W11)
  have hWc_ne : W_curried ≠ 0 := by
    intro hz; apply hW11_ne
    have h1 := (sumAlgEquiv K (Fin 7) (Fin 4)).injective (by simpa [W_curried] using hz)
    exact rename_injective _ (Equiv.sumComm (Fin 4) (Fin 7)).injective (by simpa using h1)
  obtain ⟨m, hm⟩ : ∃ m : Fin 7 →₀ ℕ, W_curried.coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hWc_ne (MvPolynomial.ext W_curried 0 fun k ↦ by simpa using h k)
  refine ⟨W_curried.coeff m, hm, fun x hx hw0 ↦ hx ?_⟩
  -- Show `eval (Sum.elim x v) W11 = eval v (d0Wronskian7 Q x i)` for all `v : Fin 7 → K`!
  have hev_eq (v : Fin 7 → K) :
      eval (Sum.elim x v) W11 = eval v (d0Wronskian7 Q x i) := by
    have hvec : (Sum.elim x v) ∘ fam0Split = fun u ↦ eval v (lowFam0Map x u) := by
      funext u
      dsimp only [Function.comp_apply, fam0Split, lowFam0Map]
      cases hu : fam0FreeIdx u with
      | some k => simp
      | none =>
        simp only [Sum.elim_inl, eval_C]
        have hlt : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
        unfold wLowNonTop wLowCollapse
        by_cases h0 : Cube.weight u.1 = 0
        · simp [h0]
        · by_cases h1 : Cube.weight u.1 = 1
          · simp [h1]
          · by_cases h2 : Cube.weight u.1 = 2
            · simp [h2]
            · have h3 : Cube.weight u.1 = 3 := by omega
              simp [h3]
    rw [show W11 = rename fam0Split (wronskianSub Q (fam0Free i)) from rfl, eval_rename, hvec]
    simp only [d0Wronskian7, wronskianSub, lowA7, lowB7, map_neg, pderiv_aeval_lowFam0Map,
      map_sub, map_mul, eval_aeval_eq]
    ring
  -- Therefore `map (eval x) W_curried = 0`, so `(map (eval x) W_curried).coeff m = eval x (W_curried.coeff m) = 0`!
  have hmap0 : MvPolynomial.map (eval x) W_curried = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    have hcur (P : MvPolynomial (Fin 4 ⊕ Fin 7) K) :
        eval v (MvPolynomial.map (eval x)
          (sumAlgEquiv K (Fin 7) (Fin 4) (rename (Equiv.sumComm (Fin 4) (Fin 7)) P))) =
          eval (Sum.elim x v) P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp [sumAlgEquiv_C_inl]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p s ih =>
        simp only [map_mul, rename_X, ih]
        rcases s with a | b <;> simp
    rw [hcur W11, hev_eq v, hw0, map_zero]
  have hc := congrArg (fun p : MvPolynomial (Fin 7) K ↦ p.coeff m) hmap0
  rw [MvPolynomial.coeff_map] at hc
  simpa using hc

end D0Aliveness

/-! ## Section 4. Pointwise Proportionality of `(upA7 Q x, upB7 Q x)` -/

section D0PointwiseProp

variable {K : Type*} [Field K]

/-- `[CharZero K]` translation-invariance submodule `T(P) = {e | ∀ v, eval (v + e) P = eval v P}`. -/
def invSubmoduleCZ [CharZero K] (P : MvPolynomial (Fin 7) K) : Submodule K (Fin 7 → K) where
  carrier := {e | ∀ v : Fin 7 → K, eval (v + e) P = eval v P}
  zero_mem' := fun v ↦ by simp
  add_mem' := fun {e₁ e₂} h₁ h₂ v ↦ by rw [← add_assoc, h₂ (v + e₁), h₁ v]
  smul_mem' := fun c {e} he v ↦ by
    classical
    have hnat : ∀ n : ℕ, eval (v + (n : K) • e) P = eval v P := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, he (v + (k : K) • e), ih]
    let poly : Polynomial K :=
      MvPolynomial.aeval (fun i : Fin 7 ↦ Polynomial.C (v i) + Polynomial.C (e i) * Polynomial.X) P -
        Polynomial.C (eval v P)
    have hpeval_aux (t : K) (R : MvPolynomial (Fin 7) K) :
        Polynomial.eval t
          (MvPolynomial.aeval (fun i : Fin 7 ↦ Polynomial.C (v i) + Polynomial.C (e i) * Polynomial.X) R) =
          eval (v + t • e) R := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
        ring
    have hpeval (t : K) : poly.eval t = eval (v + t • e) P - eval v P := by
      dsimp only [poly]
      rw [Polynomial.eval_sub, Polynomial.eval_C, hpeval_aux t P]
    have hpoly0 : poly = 0 := by
      by_contra hne
      have hfin : (poly.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → K)) :=
        Set.infinite_range_of_injective Nat.cast_injective
      obtain ⟨_, ⟨n, rfl⟩, hnot⟩ := (hinf.sdiff hfin).nonempty
      apply hnot
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        hpeval (n : K), hnat n, sub_self]
    have hc := congrArg (Polynomial.eval c) hpoly0
    rw [Polynomial.eval_zero, hpeval c] at hc
    exact sub_eq_zero.mp hc

/-- Order extraction: any nonzero `P : MvPolynomial (Fin 7) K` has a minimal degree `d` with
`P ∈ idealOfVars (Fin 7) K ^ d` and `homogeneousComponent d P ≠ 0`. -/
theorem exists_min_homog {P : MvPolynomial (Fin 7) K} (hP : P ≠ 0) :
    ∃ d : ℕ, P ∈ idealOfVars (Fin 7) K ^ d ∧ homogeneousComponent d P ≠ 0 ∧
      (eval (0 : Fin 7 → K) P = 0 → 1 ≤ d) := by
  classical
  have hne : (P.support.image fun m : Fin 7 →₀ ℕ ↦ m.sum fun _ k ↦ k).Nonempty :=
    (MvPolynomial.support_nonempty.mpr hP).image _
  let d := (P.support.image fun m : Fin 7 →₀ ℕ ↦ m.sum fun _ k ↦ k).min' hne
  have hd_mem : d ∈ P.support.image fun m : Fin 7 →₀ ℕ ↦ m.sum fun _ k ↦ k := Finset.min'_mem _ hne
  obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := Finset.mem_image.mp hd_mem
  have hd_le : ∀ m ∈ P.support, d ≤ m.sum fun _ k ↦ k := fun m hm ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [P.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    -- `m.prod (X i ^ m i) ∈ idealOfVars ^ (m.sum m) ≤ idealOfVars ^ d`
    have hpow : (m.prod fun i k ↦ (X i : MvPolynomial (Fin 7) K) ^ k) ∈
        idealOfVars (Fin 7) K ^ (m.sum fun _ k ↦ k) := by
      rw [Finsupp.prod, Finsupp.sum]
      induction m.support using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
        refine Ideal.mul_mem_mul ?_ ih
        have hXi : (X i : MvPolynomial (Fin 7) K) ∈ idealOfVars (Fin 7) K :=
          Ideal.subset_span ⟨i, rfl⟩
        exact Ideal.pow_mem_pow hXi (m i)
    exact Ideal.pow_le_pow_right (hd_le m hm) hpow
  · intro hz
    have hc := congrArg (fun p : MvPolynomial (Fin 7) K ↦ p.coeff m₀) hz
    have hm₀_deg' : m₀.degree = d := hm₀_deg
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hm₀_deg'] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀_supp (by simpa using hc)
  · intro h0
    by_contra hlt
    have hd0 : d = 0 := by omega
    rw [hd0] at hm₀_deg
    have hm0 : m₀ = 0 := by
      ext i
      by_contra hni
      have hpos : 0 < m₀ i := Nat.pos_of_ne_zero hni
      have hle : m₀ i ≤ m₀.sum fun _ k ↦ k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hni)
      omega
    subst hm0
    have hcz : P.coeff 0 = 0 := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h0; exact h0
    exact MvPolynomial.mem_support_iff.mp hm₀_supp hcz

/-- Helper: `pull M P = 0` iff `∀ w, eval (act M w) P = 0` (over `[Infinite K]`). -/
theorem eval_act_eq_eval_pull (M : Fin 7 → Fin 11 → K) (P : MvPolynomial (Fin 7) K) (w : Fin 11 → K) :
    eval w (RegCascade.pull M P) = eval (RegCascade.act M w) P := by
  rw [RegCascade.pull, eval_aeval_eq]
  congr 2; funext i; exact RegCascade.eval_linForm (M i) w

/-- Helper: if `e ∈ invSubmoduleCZ P` for every `e : Fin 7 → K` and `P` is homogeneous of degree `d ≥ 1`, then `P = 0`. -/
theorem eq_zero_of_invSubmoduleCZ_top [CharZero K] {P : MvPolynomial (Fin 7) K} {d : ℕ}
    (hd : 1 ≤ d) (hH : P.IsHomogeneous d) (htop : ∀ e : Fin 7 → K, e ∈ invSubmoduleCZ P) :
    P = 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [map_zero]
  have h1 := htop v 0
  rw [zero_add] at h1
  rw [h1]
  have h0 : eval (0 : Fin 7 → K) P = 0 := by
    rw [MvPolynomial.eval_zero]
    by_contra hne
    have h0_deg := hH hne
    simp at h0_deg; omega
  exact h0

/-- Helper: `e_i ∈ invSubmoduleCZ P` whenever `i ∉ P.vars`. -/
theorem single_mem_invSubmoduleCZ_of_notMem_vars [CharZero K] {P : MvPolynomial (Fin 7) K} {i : Fin 7}
    (hi : i ∉ P.vars) : Pi.single i (1 : K) ∈ invSubmoduleCZ P := by
  intro v
  refine eval_congr_vars fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  simp [Pi.single_eq_of_ne hji]

/-- Helper: if `pull M₂ P = c • pull M₁ P` (`c ≠ 0`) and `act M₁` is surjective, then `invSubmoduleCZ P`
is closed under `M₁ M₂⁻¹`. -/
theorem invSubmoduleCZ_closed_of_pull_smul [CharZero K] {M₁ M₂ : Fin 7 → Fin 11 → K}
    {P : MvPolynomial (Fin 7) K} {c : K} (hc : c ≠ 0)
    (honto : Function.Surjective (RegCascade.act M₁))
    (hpull : RegCascade.pull M₂ P = c • RegCascade.pull M₁ P) :
    ∀ n : Fin 11 → K, RegCascade.act M₂ n ∈ invSubmoduleCZ P →
      RegCascade.act M₁ n ∈ invSubmoduleCZ P := by
  have heq (w : Fin 11 → K) : eval (RegCascade.act M₂ w) P = c * eval (RegCascade.act M₁ w) P := by
    have h := congrArg (eval w) hpull
    simpa only [eval_act_eq_eval_pull, smul_eq_C_mul, map_mul, eval_C] using h
  intro n hn v
  obtain ⟨w, rfl⟩ := honto v
  apply mul_left_cancel₀ hc
  have hadd₁ : RegCascade.act M₁ w + RegCascade.act M₁ n = RegCascade.act M₁ (w + n) := by
    ext i; simp [RegCascade.act, mul_add, Finset.sum_add_distrib]
  have hadd₂ : RegCascade.act M₂ w + RegCascade.act M₂ n = RegCascade.act M₂ (w + n) := by
    ext i; simp [RegCascade.act, mul_add, Finset.sum_add_distrib]
  rw [hadd₁, ← heq (w + n), ← hadd₂, hn (RegCascade.act M₂ w), heq w]

/-- Helper: dead face `c` with nonzero rational 6×6 minor deleting slot `k` forces `k ∈ h.vars`. -/
theorem mem_vars_of_dead_face_rat_del_minor [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (c : Fin 4) (k : Fin 7) (cols : Fin 6 → Fin 11)
    (hdet_rat : ((genericJac (d0RatDeriv Q x) c).submatrix (Fin.succAbove k) cols).det ≠ 0)
    {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0) (hdead : aeval (d0UpCoord Q x c) h = 0) :
    k ∈ h.vars := by
  let M_rat : Matrix (Fin 6) (Fin 6) (D0Frac K) :=
    Matrix.of fun r s ↦ fracDeriv (cols s) (d0UpCoord Q x c (Fin.succAbove k r))
  have hM_eq : M_rat = (genericJac (d0RatDeriv Q x) c).submatrix (Fin.succAbove k) cols := by
    ext r s; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA c (Fin.succAbove k r) (cols s)
  by_contra hnot
  let drop : Fin 7 → MvPolynomial (Fin 6) K := fun i ↦
    if hlt : i.val < k.val then X ⟨i.val, by omega⟩
    else if hgt : k.val < i.val then X ⟨i.val - 1, by omega⟩
    else 0
  let g : MvPolynomial (Fin 6) K := aeval drop h
  have hcomp : rename k.succAbove g = h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    conv_rhs => rw [← AlgHom.id_apply (R := K) h, ← aeval_X_left (R := K)]
    refine aeval_congr_vars fun i hi ↦ ?_
    have hik : i ≠ k := fun heq ↦ hnot (heq ▸ hi)
    dsimp only [Function.comp_apply, drop]
    by_cases hlt : i.val < k.val
    · simp only [hlt, ↓reduceDIte, rename_X]
      congr 1; apply Fin.ext
      have hlt_fin : i < k := hlt
      simp [Fin.succAbove, hlt_fin]
    · have hgt : k.val < i.val := by have := Fin.val_ne_of_ne hik; omega
      simp only [hlt, hgt, ↓reduceDIte, rename_X]
      congr 1; apply Fin.ext
      have hge' : ¬ (⟨i.val - 1, by omega⟩ : Fin 6).castSucc < k := by
        change ¬ i.val - 1 < k.val; omega
      simp only [Fin.succAbove, hge', ↓reduceIte, Fin.val_succ]; omega
  have hg0 : aeval (fun r : Fin 6 ↦ d0UpCoord Q x c (k.succAbove r)) g = 0 := by
    rw [show (fun r : Fin 6 ↦ d0UpCoord Q x c (k.succAbove r)) = d0UpCoord Q x c ∘ k.succAbove from rfl,
      ← aeval_rename, hcomp]
    exact hdead
  have hg_eq : g = 0 :=
    algIndep_of_jacobian_det_ne_zero (fun r : Fin 6 ↦ d0UpCoord Q x c (k.succAbove r)) cols
      (by rw [← hM_eq] at hdet_rat; exact hdet_rat) g hg0
  exact hh (by rw [← hcomp, hg_eq, map_zero])

/-- Helper: dead face `c` with nonzero base-point 6×6 minor deleting slot `k` forces `k ∈ h.vars`. -/
theorem mem_vars_of_dead_face_del_minor [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (c : Fin 4) (k : Fin 7) (cols : Fin 6 → Fin 11)
    (hdet : ((d0Jac Q x c).submatrix (Fin.succAbove k) cols).det ≠ 0)
    {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0) (hdead : aeval (d0UpCoord Q x c) h = 0) :
    k ∈ h.vars := by
  refine mem_vars_of_dead_face_rat_del_minor hMA hA c k cols ?_ hh hdead
  let dA : D0Ring K := ∏ m : Fin 4, rename (lowVarIdx m) (lowA7 Q x)
  have hdA_ev : eval (d0BasePt x) dA ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
    rw [eval_rename, show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m),
      eval_uLow_lowA7 hMA]
    exact hA
  have hdA_ne : dA ≠ 0 := fun hz ↦ hdA_ev (by rw [hz, map_zero])
  let LA := Localization.Away dA
  have huA (m : Fin 4) : IsUnit (algebraMap (D0Ring K) LA (rename (lowVarIdx m) (lowA7 Q x))) :=
    IsLocalization.Away.isUnit_of_dvd dA (Finset.dvd_prod_of_mem _ (Finset.mem_univ m))
  let dLA (m : Fin 4) (a : Fin 7) : LA :=
    algebraMap (D0Ring K) LA (rename (lowVarIdx m) (d0Wronskian7 Q x a)) *
      regularInv ((huA m).pow 2)
  let toF : LA →ₐ[K] D0Frac K :=
    awayLiftAlgHom dA (IsScalarTower.toAlgHom K (D0Ring K) (D0Frac K))
      (isUnit_iff_ne_zero.mpr fun hz ↦ hdA_ne
        (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz)))
  let evA : LA →ₐ[K] K := awayLiftAlgHom dA (aeval (d0BasePt x))
    (isUnit_iff_ne_zero.mpr (by rw [aeval_eq_eval]; exact hdA_ev))
  have htoF_d (m : Fin 4) (a : Fin 7) : toF (dLA m a) = d0RatDeriv Q x m a := by
    dsimp only [dLA, d0RatDeriv]
    rw [map_mul, awayLiftAlgHom_algebraMap, IsScalarTower.coe_toAlgHom']
    have hAne : algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (lowA7 Q x)) ≠ 0 :=
      fun hz ↦ rename_lowA7_ne_zero hMA hA m
        (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))
    have hinv := congrArg toF (mul_regularInv ((huA m).pow 2))
    rw [map_mul, map_one, map_pow, awayLiftAlgHom_algebraMap, IsScalarTower.coe_toAlgHom'] at hinv
    apply mul_left_cancel₀ (pow_ne_zero 2 hAne)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hAne)]
    linear_combination algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (d0Wronskian7 Q x a)) * hinv
  have hevA_d (m : Fin 4) (a : Fin 7) :
      evA (dLA m a) = rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) a := by
    dsimp only [dLA, rationalNormal]
    rw [map_mul, awayLiftAlgHom_algebraMap, aeval_eq_eval, eval_rename,
      show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)]
    have hA7_ne : eval (uLow x) (lowA7 Q x) ≠ 0 := by rw [eval_uLow_lowA7 hMA]; exact hA
    have hinv := congrArg evA (mul_regularInv ((huA m).pow 2))
    rw [map_mul, map_one, map_pow, awayLiftAlgHom_algebraMap, aeval_eq_eval, eval_rename,
      show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)] at hinv
    apply mul_left_cancel₀ (pow_ne_zero 2 hA7_ne)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hA7_ne)]
    have hW_ev : eval (uLow x) (d0Wronskian7 Q x a) =
        eval (uLow x) (lowA7 Q x) * eval (uLow x) (pderiv a (-lowB7 Q x)) -
        eval (uLow x) (-lowB7 Q x) * eval (uLow x) (pderiv a (lowA7 Q x)) := by
      simp [d0Wronskian7]
    rw [← hW_ev]
    linear_combination eval (uLow x) (d0Wronskian7 Q x a) * hinv
  let MLA : Matrix (Fin 6) (Fin 6) LA := (genericJac dLA c).submatrix (Fin.succAbove k) cols
  have hMLA_toF : MLA.map toF = (genericJac (d0RatDeriv Q x) c).submatrix (Fin.succAbove k) cols := by
    ext r s
    simp only [MLA, Matrix.map_apply, Matrix.submatrix_apply, genericJac]
    generalize k.succAbove r = i
    fin_cases i
    · by_cases h : cols s = upDirectIdx c 0 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 1 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 2 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 3 <;> simp [h]
    · cases lowVarSlot (upSolveFace c 0) (cols s) <;> simp [htoF_d]
    · cases lowVarSlot (upSolveFace c 1) (cols s) <;> simp [htoF_d]
    · cases lowVarSlot (upSolveFace c 2) (cols s) <;> simp [htoF_d]
  have hMLA_evA : MLA.map evA = (d0Jac Q x c).submatrix (Fin.succAbove k) cols := by
    ext r s
    simp only [MLA, Matrix.map_apply, Matrix.submatrix_apply, d0Jac, genericJac]
    generalize k.succAbove r = i
    fin_cases i
    · by_cases h : cols s = upDirectIdx c 0 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 1 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 2 <;> simp [h]
    · by_cases h : cols s = upDirectIdx c 3 <;> simp [h]
    · cases lowVarSlot (upSolveFace c 0) (cols s) <;> simp [hevA_d]
    · cases lowVarSlot (upSolveFace c 1) (cols s) <;> simp [hevA_d]
    · cases lowVarSlot (upSolveFace c 2) (cols s) <;> simp [hevA_d]
  intro hzero
  apply hdet
  rw [← hMLA_evA]
  have hdet_evA : (MLA.map evA).det = evA MLA.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det evA.toRingHom MLA).symm
  have hdet_toF : (MLA.map toF).det = toF MLA.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det toF.toRingHom MLA).symm
  rw [hdet_evA]
  have hdet0 : MLA.det = 0 := by
    have h1 : toF MLA.det = 0 := by rw [← hdet_toF, hMLA_toF]; exact hzero
    obtain ⟨⟨p, ⟨_, e, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers dA) MLA.det
    have h2 := congrArg toF hp
    rw [map_mul, h1, zero_mul, awayLiftAlgHom_algebraMap, IsScalarTower.coe_toAlgHom'] at h2
    have hp0 : p = 0 := IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using h2.symm)
    rw [hp0, map_zero] at hp
    exact ((IsLocalization.Away.algebraMap_isUnit dA).pow e).mul_left_eq_zero.mp (by simpa [map_pow] using hp)
  rw [hdet0, map_zero]

/-- **Pointwise Proportionality Theorem (`upA7_upB7_proportional_at_generic_x`):**
At any `x : Fin 4 → K` where `α ≠ 0`, `A ≠ 0`, `p ≠ 0`, `g ≠ 0`, `W₁ = 0`, `w₀₃ = 0`, `g₂ = g₃ = 0`,
`s₀` is alive on `Fam₀_x`, and (`l₂` is alive on `Fam₀_x` OR `l₃` is alive on `Fam₀_x`),
`upA7 Q x` and `upB7 Q x` are proportional over `K`! -/
theorem upA7_upB7_proportional_at_generic_x [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    (hs0_grad : eval (splitProfX Q x) (pderiv (singV 0) Q) = 0)
    (hp_grad : eval (splitProfX Q x) (pderiv (w2V 5) Q) ≠ 0)
    (hw03_grad : eval (splitProfX Q x) (pderiv (w2V 3) Q) = 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 = 0) (hg3 : normG Q x 3 = 0)
    (hw0 : d0Wronskian7 Q x 0 ≠ 0)
    (hl23 : d0Wronskian7 Q x 5 ≠ 0 ∨ d0Wronskian7 Q x 6 ≠ 0) :
    ∀ v₁ v₂ : Fin 7 → K,
      eval v₁ (upA7 Q x) * eval v₂ (upB7 Q x) - eval v₂ (upA7 Q x) * eval v₁ (upB7 Q x) = 0 := by
  by_cases hupA0 : upA7 Q x = 0
  · intro v₁ v₂; rw [hupA0]; simp
  by_cases hupB0 : upB7 Q x = 0
  · intro v₁ v₂; rw [hupB0]; simp
  -- Factor `upA7 = h * a`, `upB7 = h * b` with `IsRelPrime a b`
  obtain ⟨h, a, b, hh_ne, ha_ne, hupA_eq, hupB_eq, hcop_raw⟩ :=
    exists_coprime_factor (upA7 Q x) (upB7 Q x) hupA0
  have hcop : IsRelPrime a b := fun d hda hdb ↦ hcop_raw d hda hdb
  have hb_ne : b ≠ 0 := fun hz ↦ hupB0 (by rw [hupB_eq, hz, mul_zero])
  -- If `a` and `b` are proportional, we are done! So suppose for contradiction they are NOT.
  by_contra hnot
  push Not at hnot
  obtain ⟨v₁, v₂, hdet_ne⟩ := hnot
  have hnot_prop : ∀ c₁ c₂ : K, (c₁ ≠ 0 ∨ c₂ ≠ 0) → C c₁ * a + C c₂ * b ≠ 0 := by
    intro c₁ c₂ hne hlin
    have h1 := congrArg (eval v₁) hlin
    have h2 := congrArg (eval v₂) hlin
    simp only [map_add, map_mul, eval_C, map_zero] at h1 h2
    have hup1 : eval v₁ (upA7 Q x) = eval v₁ h * eval v₁ a ∧ eval v₁ (upB7 Q x) = eval v₁ h * eval v₁ b := by
      rw [hupA_eq, hupB_eq, map_mul, map_mul]; exact ⟨rfl, rfl⟩
    have hup2 : eval v₂ (upA7 Q x) = eval v₂ h * eval v₂ a ∧ eval v₂ (upB7 Q x) = eval v₂ h * eval v₂ b := by
      rw [hupA_eq, hupB_eq, map_mul, map_mul]; exact ⟨rfl, rfl⟩
    apply hdet_ne
    rw [hup1.1, hup1.2, hup2.1, hup2.2]
    rcases hne with hc1 | hc2
    · apply mul_left_cancel₀ hc1
      linear_combination eval v₁ h * eval v₂ h * (eval v₂ b * h1 - eval v₁ b * h2)
    · apply mul_left_cancel₀ hc2
      linear_combination eval v₁ h * eval v₂ h * (eval v₁ a * h2 - eval v₂ a * h1)
  -- Compute exact `d0Jac Q x c = genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c`
  let p : K := -eval (splitProfX Q x) (pderiv (w2V 5) Q) / eval x (allDegA Q)
  let q : K := -eval (splitProfX Q x) (pderiv (w2V 4) Q) / eval x (allDegA Q)
  let g : K := normG Q x 1
  have hp_ne : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp_grad) hA
  have hg_ne : g ≠ 0 := hg1
  have hν_eq : (fun i : Fin 7 ↦ rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i) =
      ![0, p, q, 0, g, 0, 0] := by
    funext i
    rw [rationalNormal_low7_eq hMA hΔ hα hA i]
    fin_cases i
    · change -eval (splitProfX Q x) (pderiv (fam0Free 0).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.1, hs0_grad]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 1).1 Q) / eval x (allDegA Q) = p
      rw [fam0Free_val_eq.2.1]
    · change -eval (splitProfX Q x) (pderiv (fam0Free 2).1 Q) / eval x (allDegA Q) = q
      rw [fam0Free_val_eq.2.2.1]
    · change -eval (splitProfX Q x) (pderiv (fam0Free 3).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.1, hw03_grad]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 4).1 Q) / eval x (allDegA Q) = g
      rw [fam0Free_val_eq.2.2.2.2.1]; rfl
    · change -eval (splitProfX Q x) (pderiv (fam0Free 5).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.2.2.1]; exact hg2
    · change -eval (splitProfX Q x) (pderiv (fam0Free 6).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.2.2.2]; exact hg3
  have hd0Jac_eq (c : Fin 4) : d0Jac Q x c = genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) c := by
    unfold d0Jac; rw [hν_eq]
  have hface1_nd : aeval (d0UpCoord Q x 0) h ≠ 0 := d0_face1_nondead hMA hΔ hα hA hg1 hh_ne
  have hface1_onto : Function.Surjective (RegCascade.act (d0Jac Q x 0)) := by
    rw [hd0Jac_eq 0]; exact genericJac_face1_surjective hg_ne
  -- Direct cross identity for `(a, b)` on any pair of non-dead faces `(c₁, c₂)`:
  have hab_cross_ser (c₁ c₂ : Fin 4) (hnd1 : aeval (d0UpCoord Q x c₁) h ≠ 0)
      (hnd2 : aeval (d0UpCoord Q x c₂) h ≠ 0) :
      aeval (d0FaceSer hMA hΔ hα hA hg1 c₁) (d0Shift (uUp Q x) b) *
        aeval (d0FaceSer hMA hΔ hα hA hg1 c₂) (d0Shift (uUp Q x) a) =
      aeval (d0FaceSer hMA hΔ hα hA hg1 c₂) (d0Shift (uUp Q x) b) *
        aeval (d0FaceSer hMA hΔ hα hA hg1 c₁) (d0Shift (uUp Q x) a) := by
    rw [← d0SrcToSer_d0UpLoc, ← d0SrcToSer_d0UpLoc, ← d0SrcToSer_d0UpLoc, ← d0SrcToSer_d0UpLoc,
      ← map_mul, ← map_mul]
    congr 1
    apply d0SrcLocToFrac_injective hMA hΔ hα hA hg1
    simp only [map_mul, ← AlgHom.comp_apply, d0SrcLocToFrac_comp_d0UpLoc hMA hΔ hα hA hg1]
    have hcr := d0_rat_cross hMA hC hΔ hα hA c₂ c₁
    rw [hupA_eq, hupB_eq, map_mul, map_mul, map_mul, map_mul] at hcr
    apply mul_left_cancel₀ (mul_ne_zero hnd2 hnd1)
    linear_combination hcr
  -- Helper: Case (a) core engine — given `a', b'` with `IsRelPrime a' b'`, `upA/upB` multiples of `h`,
  -- `eval (uUp Q x) a' ≠ 0`, `eval (uUp Q x) b' = 0`, `b' ≠ 0`, derive `False`!
  have hcase_reg : ∀ (a' b' : MvPolynomial (Fin 7) K),
      IsRelPrime a' b' →
      (∀ c : Fin 4, aeval (d0UpCoord Q x c) h ≠ 0 →
        ∃ g_c : D0SrcLoc Q x, d0UpLoc Q x c a' = g_c * d0UpLoc Q x 0 a' ∧
          d0UpLoc Q x c b' = g_c * d0UpLoc Q x 0 b') →
      eval (uUp Q x) a' ≠ 0 → eval (uUp Q x) b' = 0 → b' ≠ 0 →
      (∀ i : Fin 7, i ∈ h.vars → i ∉ b'.vars) → False := by
    intro a' b' _ hfac ha'_ev hb'_ev hb'_ne hnot_b'
    let b0 := d0Shift (uUp Q x) b'
    have hb0_ne : b0 ≠ 0 := fun hz ↦ hb'_ne ((d0Shift (uUp Q x)).injective (by simpa [b0] using hz))
    have hb0_ev : eval (0 : Fin 7 → K) b0 = 0 := by rw [eval_zero_d0Shift]; exact hb'_ev
    obtain ⟨r, hr_mem, hr_ne, hr_pos⟩ := exists_min_homog hb0_ne
    have hr1 : 1 ≤ r := hr_pos hb0_ev
    let Pr := homogeneousComponent r b0
    -- Helper: for any non-dead face `c`, `pull (d0Jac Q x c) Pr = pull (d0Jac Q x 0) Pr`!
    have hpull_eq (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) h ≠ 0) :
        RegCascade.pull (d0Jac Q x c) Pr = RegCascade.pull (d0Jac Q x 0) Pr := by
      obtain ⟨g_c, hgA, hgB⟩ := hfac c hnd
      have hgc1 : d0SrcAtBase hMA hΔ hα hA hg1 g_c = 1 := by
        have h1 := congrArg (d0SrcAtBase hMA hΔ hα hA hg1) hgA
        rw [map_mul, d0SrcAtBase_d0UpLoc, d0SrcAtBase_d0UpLoc] at h1
        apply mul_right_cancel₀ ha'_ev; linear_combination -h1
      have hserB := congrArg (d0SrcToSer hMA hΔ hα hA hg1) hgB
      rw [map_mul, d0SrcToSer_d0UpLoc, d0SrcToSer_d0UpLoc] at hserB
      obtain ⟨ρc, hρc, hρc0⟩ := aeval_ser_order (constantCoeff_d0FaceSer hMA hΔ hα hA hg1 c) hr_mem
      obtain ⟨ρ0, hρ0, hρ00⟩ := aeval_ser_order (constantCoeff_d0FaceSer hMA hΔ hα hA hg1 0) hr_mem
      rw [funext (coeff_one_d0FaceSer hMA hΔ hα hA hg1 c)] at hρc0
      rw [funext (coeff_one_d0FaceSer hMA hΔ hα hA hg1 0)] at hρ00
      rw [hρc, hρ0, show d0SrcToSer hMA hΔ hα hA hg1 g_c * (PowerSeries.X ^ r * ρ0) =
        PowerSeries.X ^ r * (d0SrcToSer hMA hΔ hα hA hg1 g_c * ρ0) by ring] at hserB
      have hρeq : ρc = d0SrcToSer hMA hΔ hα hA hg1 g_c * ρ0 :=
        mul_left_cancel₀ (pow_ne_zero r PowerSeries.X_ne_zero) hserB
      have hc0 := congrArg PowerSeries.constantCoeff hρeq
      rw [map_mul, constantCoeff_d0SrcToSer, hgc1, map_one, one_mul, hρc0, hρ00] at hc0
      exact hc0
    -- Split on whether Face 4 is non-dead!
    by_cases hnd4 : aeval (d0UpCoord Q x 3) h ≠ 0
    · have hclos := invSubmoduleCZ_closed_of_pull_smul one_ne_zero hface1_onto
        (by rw [one_smul]; exact hpull_eq 3 hnd4)
      have htop : ∀ e : Fin 7 → K, e ∈ invSubmoduleCZ Pr := by
        rw [hd0Jac_eq 3, hd0Jac_eq 0] at hclos
        exact d0_closure_face4 hp_ne hg_ne (invSubmoduleCZ Pr) hclos
      exact hr_ne (eq_zero_of_invSubmoduleCZ_top hr1 (homogeneousComponent_isHomogeneous r b0) htop)
    · push Not at hnd4
      -- Face 4 is dead ⇒ `6 ∈ h.vars` ⇒ `6 ∉ b'.vars` ⇒ `6 ∉ Pr.vars`!
      have h6_in_h : (6 : Fin 7) ∈ h.vars := by
        refine mem_vars_of_dead_face_del_minor hMA hA 3 6 ![4, 7, 9, 10, 1, 2] ?_ hh_ne hnd4
        rw [hd0Jac_eq 3, d0_face4_del_l3_minor']
        exact neg_ne_zero.mpr (pow_ne_zero 2 hp_ne)
      have h6_not_Pr : (6 : Fin 7) ∉ Pr.vars := by
        have h6_not_b0 : (6 : Fin 7) ∉ b0.vars := notMem_vars_d0Shift (hnot_b' 6 h6_in_h)
        intro hmem
        obtain ⟨m, hm_supp, hm6⟩ := (mem_vars_iff_mem_support 6).mp hmem
        have hc := MvPolynomial.mem_support_iff.mp hm_supp
        rw [MvPolynomial.coeff_homogeneousComponent] at hc
        split_ifs at hc with hdeg
        · exact h6_not_b0 ((mem_vars_iff_mem_support 6).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hc, hm6⟩)
        · exact hc rfl
      -- Since Face 4 is dead, `l₃` CANNOT be alive, so `l₂` MUST be alive ⇒ Face 3 is non-dead!
      have hnd3 : aeval (d0UpCoord Q x 2) h ≠ 0 := by
        rcases hl23 with hw5 | hw6
        · exact (d0_face23_nondead_of_l2 hMA hA hw0 hw5 hh_ne).2
        · exact absurd hnd4 (d0_face4_nondead_of_l3 hMA hA hw0 hw6 hh_ne)
      have hclos := invSubmoduleCZ_closed_of_pull_smul one_ne_zero hface1_onto
        (by rw [one_smul]; exact hpull_eq 2 hnd3)
      have hhyp : ∀ e : Fin 7 → K, e 6 = 0 → e ∈ invSubmoduleCZ Pr := by
        rw [hd0Jac_eq 2, hd0Jac_eq 0] at hclos
        exact d0_closure_face3 hp_ne hg_ne (invSubmoduleCZ Pr) hclos
      have he6 : Pi.single (6 : Fin 7) (1 : K) ∈ invSubmoduleCZ Pr :=
        single_mem_invSubmoduleCZ_of_notMem_vars h6_not_Pr
      have htop : ∀ e : Fin 7 → K, e ∈ invSubmoduleCZ Pr := fun e ↦ by
        have hdecomp : e = (e - e 6 • Pi.single (6 : Fin 7) (1 : K)) + e 6 • Pi.single (6 : Fin 7) (1 : K) := by
          ext i; simp
        rw [hdecomp]
        exact (invSubmoduleCZ Pr).add_mem (hhyp _ (by simp)) ((invSubmoduleCZ Pr).smul_mem _ he6)
      exact hr_ne (eq_zero_of_invSubmoduleCZ_top hr1 (homogeneousComponent_isHomogeneous r b0) htop)
  -- Case (a1): `eval (uUp Q x) a ≠ 0`
  by_cases ha_ev : eval (uUp Q x) a ≠ 0
  · let c0 : K := eval (uUp Q x) b / eval (uUp Q x) a
    let b' : MvPolynomial (Fin 7) K := b - C c0 * a
    have hcop' : IsRelPrime a b' := by
      intro d hda hdb'
      refine hcop hda ?_
      have hb_eq : b = b' + C c0 * a := by dsimp [b']; ring
      rw [hb_eq]; exact dvd_add hdb' (dvd_mul_of_dvd_right hda _)
    have hb'_ev : eval (uUp Q x) b' = 0 := by
      simp only [b', c0, map_sub, map_mul, eval_C]; field_simp [ha_ev]; ring
    have hb'_ne : b' ≠ 0 := by
      have h := hnot_prop (-c0) 1 (Or.inr one_ne_zero)
      intro hz; apply h; rw [map_neg, map_one, one_mul]; linear_combination hz
    have hnot_b' (i : Fin 7) (hi : i ∈ h.vars) : i ∉ b'.vars := by
      have ha_not : i ∉ a.vars :=
        notMem_vars_of_multiaffine_mul_mem_vars i hh_ne ha_ne (hupA_eq ▸ degreeOf_upA7_le_one hMA x i) hi
      have hb_not : i ∉ b.vars :=
        notMem_vars_of_multiaffine_mul_mem_vars i hh_ne hb_ne (hupB_eq ▸ degreeOf_upB7_le_one hMA x i) hi
      have hda : a.degreeOf i = 0 := by by_contra h'; exact ha_not (mem_vars_iff_degreeOf_ne_zero.mpr h')
      have hdb : b.degreeOf i = 0 := by by_contra h'; exact hb_not (mem_vars_iff_degreeOf_ne_zero.mpr h')
      intro hmem
      have hdeg0 : b'.degreeOf i = 0 := by
        have h1 : b'.degreeOf i ≤ max (b.degreeOf i) ((C c0 * a).degreeOf i) :=
          MvPolynomial.degreeOf_sub_le i b (C c0 * a)
        have h2 : (C c0 * a).degreeOf i ≤ 0 :=
          (MvPolynomial.degreeOf_mul_le i (C c0) a).trans (by simp [hda])
        omega
      exact mem_vars_iff_degreeOf_ne_zero.mp hmem hdeg0
    exact hcase_reg a b' hcop' (fun c hnd ↦ by
      obtain ⟨g_c, hgA, hgB⟩ := d0_factor_of_nondead hMA hC hΔ hα hA hg1 hcop hupA_eq hupB_eq c hnd hface1_nd
      refine ⟨g_c, hgA, ?_⟩
      simp only [b', map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hgA, hgB]; ring) ha_ev hb'_ev hb'_ne hnot_b'
  -- Case (a2): `eval (uUp Q x) b ≠ 0`
  push Not at ha_ev
  by_cases hb_ev : eval (uUp Q x) b ≠ 0
  · let c0 : K := eval (uUp Q x) a / eval (uUp Q x) b
    let a' : MvPolynomial (Fin 7) K := a - C c0 * b
    have hcop' : IsRelPrime b a' := by
      intro d hdb hda'
      refine hcop ?_ hdb
      have ha_eq : a = a' + C c0 * b := by dsimp [a']; ring
      rw [ha_eq]; exact dvd_add hda' (dvd_mul_of_dvd_right hdb _)
    have ha'_ev : eval (uUp Q x) a' = 0 := by
      simp only [a', c0, map_sub, map_mul, eval_C]; field_simp [hb_ev]; ring
    have ha'_ne : a' ≠ 0 := by
      have h := hnot_prop 1 (-c0) (Or.inl one_ne_zero)
      intro hz; apply h; rw [map_neg, map_one, one_mul]; linear_combination hz
    have hnot_a' (i : Fin 7) (hi : i ∈ h.vars) : i ∉ a'.vars := by
      have ha_not : i ∉ a.vars :=
        notMem_vars_of_multiaffine_mul_mem_vars i hh_ne ha_ne (hupA_eq ▸ degreeOf_upA7_le_one hMA x i) hi
      have hb_not : i ∉ b.vars :=
        notMem_vars_of_multiaffine_mul_mem_vars i hh_ne hb_ne (hupB_eq ▸ degreeOf_upB7_le_one hMA x i) hi
      have hda : a.degreeOf i = 0 := by by_contra h'; exact ha_not (mem_vars_iff_degreeOf_ne_zero.mpr h')
      have hdb : b.degreeOf i = 0 := by by_contra h'; exact hb_not (mem_vars_iff_degreeOf_ne_zero.mpr h')
      intro hmem
      have hdeg0 : a'.degreeOf i = 0 := by
        have h1 : a'.degreeOf i ≤ max (a.degreeOf i) ((C c0 * b).degreeOf i) :=
          MvPolynomial.degreeOf_sub_le i a (C c0 * b)
        have h2 : (C c0 * b).degreeOf i ≤ 0 :=
          (MvPolynomial.degreeOf_mul_le i (C c0) b).trans (by simp [hdb])
        omega
      exact mem_vars_iff_degreeOf_ne_zero.mp hmem hdeg0
    exact hcase_reg b a' hcop' (fun c hnd ↦ by
      obtain ⟨g_c, hgA, hgB⟩ := d0_factor_of_nondead hMA hC hΔ hα hA hg1 hcop hupA_eq hupB_eq c hnd hface1_nd
      refine ⟨g_c, hgB, ?_⟩
      simp only [a', map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hgA, hgB]; ring) hb_ev ha'_ev ha'_ne hnot_a'
  -- Case (b): INDETERMINATE (`eval (uUp Q x) a = 0 ∧ eval (uUp Q x) b = 0`)!
  push Not at hb_ev
  let a0 := d0Shift (uUp Q x) a
  let b0 := d0Shift (uUp Q x) b
  have ha0_ne : a0 ≠ 0 := fun hz ↦ ha_ne ((d0Shift (uUp Q x)).injective (by simpa [a0] using hz))
  have hb0_ne : b0 ≠ 0 := fun hz ↦ hb_ne ((d0Shift (uUp Q x)).injective (by simpa [b0] using hz))
  have ha0_ev : eval (0 : Fin 7 → K) a0 = 0 := by rw [eval_zero_d0Shift]; exact ha_ev
  have hb0_ev : eval (0 : Fin 7 → K) b0 = 0 := by rw [eval_zero_d0Shift]; exact hb_ev
  obtain ⟨da, hda_mem, hda_ne, hda_pos⟩ := exists_min_homog ha0_ne
  obtain ⟨db, hdb_mem, hdb_ne, hdb_pos⟩ := exists_min_homog hb0_ne
  -- Unified indeterminate engine for `(A0, B0)` with `dA ≤ dB`!
  have hindet : ∀ (A_raw B_raw : MvPolynomial (Fin 7) K) (dA : ℕ),
      IsRelPrime A_raw B_raw →
      (∀ i : Fin 7, i ∈ h.vars → i ∉ A_raw.vars) →
      (∀ c₁ c₂ : Fin 4, aeval (d0UpCoord Q x c₁) h ≠ 0 → aeval (d0UpCoord Q x c₂) h ≠ 0 →
        aeval (d0FaceSer hMA hΔ hα hA hg1 c₁) (d0Shift (uUp Q x) B_raw) *
          aeval (d0FaceSer hMA hΔ hα hA hg1 c₂) (d0Shift (uUp Q x) A_raw) =
        aeval (d0FaceSer hMA hΔ hα hA hg1 c₂) (d0Shift (uUp Q x) B_raw) *
          aeval (d0FaceSer hMA hΔ hα hA hg1 c₁) (d0Shift (uUp Q x) A_raw)) →
      (aeval (d0UpCoord Q x 1) h ≠ 0 → ∃ g₂ : D0SrcLoc Q x,
        d0UpLoc Q x 1 A_raw = g₂ * d0UpLoc Q x 0 A_raw ∧
        d0UpLoc Q x 1 B_raw = g₂ * d0UpLoc Q x 0 B_raw) →
      eval (0 : Fin 7 → K) (d0Shift (uUp Q x) A_raw) = 0 →
      d0Shift (uUp Q x) A_raw ∈ idealOfVars (Fin 7) K ^ dA →
      d0Shift (uUp Q x) B_raw ∈ idealOfVars (Fin 7) K ^ dA →
      homogeneousComponent dA (d0Shift (uUp Q x) A_raw) ≠ 0 → False := by
    intro A_raw B_raw dA hcopAB hnotA hcrossAB hfac2 hA0_ev hAdA hBdA hL_ne
    let A0 := d0Shift (uUp Q x) A_raw
    let B0 := d0Shift (uUp Q x) B_raw
    let L := homogeneousComponent dA A0
    have hL_pull0_ne : RegCascade.pull (d0Jac Q x 0) L ≠ 0 := by
      intro hz; apply hL_ne
      refine MvPolynomial.funext fun v ↦ ?_
      obtain ⟨w, rfl⟩ := hface1_onto v
      have h0 := congrArg (eval w) hz
      rw [eval_act_eq_eval_pull (fun i j ↦ d0Jac Q x 0 i j) L w, map_zero] at h0
      simpa only [map_zero] using h0
    -- Helper: if Face 2 is non-dead, then Reduced Theorem N12 forces `pull (d0Jac Q x c) L ≠ 0`
    -- for BOTH `c = 2` (Face 3) and `c = 3` (Face 4)!
    have hpull_ne_of_face2_nd (hnd2 : aeval (d0UpCoord Q x 1) h ≠ 0) {c : Fin 4}
        (hc : c = 2 ∨ c = 3) : RegCascade.pull (d0Jac Q x c) L ≠ 0 := by
      obtain ⟨g₂, hgA, hgB⟩ := hfac2 hnd2
      have hgc2_ne : d0SrcAtBase hMA hΔ hα hA hg1 g₂ ≠ 0 :=
        d0_n12_g2_unit_of_nondead hMA hΔ hα hA hp_grad hg1 hg2 hcopAB hgA hgB
      -- Extract `pull (d0Jac Q x 1) L = c₂ • pull (d0Jac Q x 0) L`!
      have hpull1 : RegCascade.pull (d0Jac Q x 1) L =
          d0SrcAtBase hMA hΔ hα hA hg1 g₂ • RegCascade.pull (d0Jac Q x 0) L := by
        have hserA := congrArg (d0SrcToSer hMA hΔ hα hA hg1) hgA
        rw [map_mul, d0SrcToSer_d0UpLoc, d0SrcToSer_d0UpLoc] at hserA
        obtain ⟨ρ1, hρ1, hρ10⟩ := aeval_ser_order (constantCoeff_d0FaceSer hMA hΔ hα hA hg1 1) hAdA
        obtain ⟨ρ0, hρ0, hρ00⟩ := aeval_ser_order (constantCoeff_d0FaceSer hMA hΔ hα hA hg1 0) hAdA
        rw [funext (coeff_one_d0FaceSer hMA hΔ hα hA hg1 1)] at hρ10
        rw [funext (coeff_one_d0FaceSer hMA hΔ hα hA hg1 0)] at hρ00
        rw [hρ1, hρ0, show d0SrcToSer hMA hΔ hα hA hg1 g₂ * (PowerSeries.X ^ dA * ρ0) =
          PowerSeries.X ^ dA * (d0SrcToSer hMA hΔ hα hA hg1 g₂ * ρ0) by ring] at hserA
        have hρeq : ρ1 = d0SrcToSer hMA hΔ hα hA hg1 g₂ * ρ0 :=
          mul_left_cancel₀ (pow_ne_zero dA PowerSeries.X_ne_zero) hserA
        have hc0 := congrArg PowerSeries.constantCoeff hρeq
        rw [map_mul, constantCoeff_d0SrcToSer, hρ10, hρ00, ← smul_eq_C_mul] at hc0
        exact hc0
      have hclos2 := invSubmoduleCZ_closed_of_pull_smul hgc2_ne hface1_onto hpull1
      rw [hd0Jac_eq 1, hd0Jac_eq 0] at hclos2
      obtain ⟨he2, he3, he04⟩ := d0_closure_face2 hg_ne (invSubmoduleCZ L) hclos2
      intro hpull_c0
      apply hL_ne
      refine MvPolynomial.funext fun v ↦ ?_
      rw [map_zero]
      -- Find `n : Fin 11 → K` with `d0W12Mat p *ᵥ act (d0Jac Q x c) n = d0W12Mat p *ᵥ v`!
      obtain ⟨n, hn⟩ := d0W12_proj_surjective hp_ne hg_ne hc (d0W12Mat p *ᵥ v)
      rw [← hd0Jac_eq c] at hn
      let w : Fin 7 → K := RegCascade.act (d0Jac Q x c) n
      have hdiff : v - w ∈ invSubmoduleCZ L := by
        have hW0 : w 1 = v 1 := by
          have h0 := congrFun hn 0
          dsimp only [Matrix.mulVec, dotProduct] at h0
          rw [Fin.sum_univ_seven, Fin.sum_univ_seven] at h0
          change 0 * w 0 + 1 * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 + 0 * w 5 + 0 * w 6 =
            0 * v 0 + 1 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 0 * v 5 + 0 * v 6 at h0
          linear_combination h0
        have hW1 : w 5 = v 5 := by
          have h1 := congrFun hn 1
          dsimp only [Matrix.mulVec, dotProduct] at h1
          rw [Fin.sum_univ_seven, Fin.sum_univ_seven] at h1
          change 0 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 + 1 * w 5 + 0 * w 6 =
            0 * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 1 * v 5 + 0 * v 6 at h1
          linear_combination h1
        have hW2 : w 6 = v 6 := by
          have h2 := congrFun hn 2
          dsimp only [Matrix.mulVec, dotProduct] at h2
          rw [Fin.sum_univ_seven, Fin.sum_univ_seven] at h2
          change 0 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 + 0 * w 5 + 1 * w 6 =
            0 * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 0 * v 5 + 1 * v 6 at h2
          linear_combination h2
        have hW3 : -p * w 0 + w 4 = -p * v 0 + v 4 := by
          have h3 := congrFun hn 3
          dsimp only [Matrix.mulVec, dotProduct] at h3
          rw [Fin.sum_univ_seven, Fin.sum_univ_seven] at h3
          change -p * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + 1 * w 4 + 0 * w 5 + 0 * w 6 =
            -p * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 1 * v 4 + 0 * v 5 + 0 * v 6 at h3
          linear_combination h3
        have hsub : v - w = (v 2 - w 2) • Pi.single (2 : Fin 7) (1 : K) +
            (v 3 - w 3) • Pi.single (3 : Fin 7) (1 : K) +
            (v 0 - w 0) • (Pi.single (0 : Fin 7) (1 : K) + p • Pi.single (4 : Fin 7) (1 : K)) := by
          ext i
          fin_cases i
          · simp
          · simp; linear_combination -hW0
          · simp
          · simp
          · simp; linear_combination -hW3
          · simp; linear_combination -hW1
          · simp; linear_combination -hW2
        rw [hsub]
        exact (invSubmoduleCZ L).add_mem
          ((invSubmoduleCZ L).add_mem ((invSubmoduleCZ L).smul_mem _ he2) ((invSubmoduleCZ L).smul_mem _ he3))
          ((invSubmoduleCZ L).smul_mem _ he04)
      have hv_eq : v = w + (v - w) := by abel
      rw [hv_eq, hdiff w]
      have hw0 := congrArg (eval n) hpull_c0
      rw [eval_act_eq_eval_pull (fun i j ↦ d0Jac Q x c i j) L n, map_zero] at hw0
      exact hw0
    -- Split on `l₂` alive vs `l₃` alive!
    rcases hl23 with hw5 | hw6
    · -- `l₂` alive ⇒ BOTH Face 2 and Face 3 are non-dead!
      obtain ⟨hnd2, hnd3⟩ := d0_face23_nondead_of_l2 hMA hA hw0 hw5 hh_ne
      have huse3 : RegCascade.pull (d0Jac Q x 2) L ≠ 0 := hpull_ne_of_face2_nd hnd2 (Or.inl rfl)
      exact reg_false_of_order (d0FaceSer hMA hΔ hα hA hg1)
        (constantCoeff_d0FaceSer hMA hΔ hα hA hg1) (d0Jac Q x)
        (coeff_one_d0FaceSer hMA hΔ hα hA hg1) (isRelPrime_d0Shift (uUp Q x) hcopAB)
        hA0_ev dA hAdA hBdA hL_ne ({0} : Set (Fin 4)) ({0, 2} : Set (Fin 4))
        (by intro i hi; simp only [Set.mem_singleton_iff] at hi; simp [hi])
        (fun i hi j hj ↦ by
          have hndi : aeval (d0UpCoord Q x i) h ≠ 0 := by
            rcases hi with rfl | hi'
            · exact hface1_nd
            · rw [Set.mem_singleton_iff.mp hi']; exact hnd3
          have hndj : aeval (d0UpCoord Q x j) h ≠ 0 := by
            rcases hj with rfl | hj'
            · exact hface1_nd
            · rw [Set.mem_singleton_iff.mp hj']; exact hnd3
          exact hcrossAB i j hndi hndj)
        (fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi]; exact hface1_onto)
        (fun i hi ↦ by
          rcases hi with rfl | hi'
          · exact hL_pull0_ne
          · rw [Set.mem_singleton_iff.mp hi']; exact huse3)
        (Pi.single (6 : Fin 7) (1 : K))
        (fun T hT e he ↦ by
          have he6 : e 6 = 0 := by simpa [Fin.sum_univ_seven] using he
          have hcl : ∀ n : Fin 11 → K,
              RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 2) n ∈ T →
              RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n ∈ T := by
            intro n hn
            rw [← hd0Jac_eq 0]; rw [← hd0Jac_eq 2] at hn
            exact hT 0 rfl 2 (Or.inr rfl) n hn
          exact d0_closure_face3 hp_ne hg_ne T hcl e he6)
    · -- `l₃` alive ⇒ Face 4 is non-dead!
      have hnd4 : aeval (d0UpCoord Q x 3) h ≠ 0 := d0_face4_nondead_of_l3 hMA hA hw0 hw6 hh_ne
      have huse4 : RegCascade.pull (d0Jac Q x 3) L ≠ 0 := by
        by_cases hnd2 : aeval (d0UpCoord Q x 1) h ≠ 0
        · exact hpull_ne_of_face2_nd hnd2 (Or.inr rfl)
        · -- Face 2 is DEAD ⇒ `{2, 3, 5, 6} ⊆ h.vars` via `df2_minor_del_*` on `d0RatDeriv Q x` (`s₀` and `l₁` alive)!
          push Not at hnd2
          have hw4 : d0Wronskian7 Q x 4 ≠ 0 := by
            intro hz
            have he := congrArg (eval (uLow x)) hz
            rw [map_zero] at he
            have hr := rationalNormal_low7_eq hMA hΔ hα hA 4
            rw [fam0Free_val_eq.2.2.2.2.1] at hr
            apply hg1
            change -eval (splitProfX Q x) (pderiv (lagW3 1) Q) / eval x (allDegA Q) = 0
            rw [← hr]; unfold rationalNormal
            have hnum : eval (uLow x) (lowA7 Q x) * eval (uLow x) (pderiv 4 (-lowB7 Q x)) -
                eval (uLow x) (-lowB7 Q x) * eval (uLow x) (pderiv 4 (lowA7 Q x)) = 0 := by
              simpa [d0Wronskian7] using he
            rw [hnum, zero_div]
          have hd0 (m : Fin 4) : d0RatDeriv Q x m 0 ≠ 0 :=
            d0RatDeriv_ne_zero_of_wronskian_ne hMA hA m hw0
          have hd4 (m : Fin 4) : d0RatDeriv Q x m 4 ≠ 0 :=
            d0RatDeriv_ne_zero_of_wronskian_ne hMA hA m hw4
          have h2h : (2 : Fin 7) ∈ h.vars := by
            refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 2 ![2, 5, 9, 0, 8, 10] ?_ hh_ne hnd2
            rw [df2_minor_del_w02]
            exact mul_ne_zero (mul_ne_zero (hd4 0) (hd0 2)) (hd4 3)
          have h3h : (3 : Fin 7) ∈ h.vars := by
            refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 3 ![2, 5, 8, 0, 9, 10] ?_ hh_ne hnd2
            rw [df2_minor_del_w03]
            exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd4 0) (hd4 2)) (hd0 3))
          have h5h : (5 : Fin 7) ∈ h.vars := by
            refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 5 ![2, 5, 8, 9, 0, 10] ?_ hh_ne hnd2
            rw [df2_minor_del_l2]
            exact neg_ne_zero.mpr (mul_ne_zero (hd4 0) (hd0 3))
          have h6h : (6 : Fin 7) ∈ h.vars := by
            refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 6 ![2, 5, 8, 9, 0, 10] ?_ hh_ne hnd2
            rw [df2_minor_del_l3]
            exact neg_ne_zero.mpr (mul_ne_zero (hd4 0) (hd0 2))
          have hL_not (i : Fin 7) (hi : i ∈ h.vars) : i ∉ L.vars := by
            have hnot0 : i ∉ A0.vars := notMem_vars_d0Shift (hnotA i hi)
            intro hmem
            obtain ⟨m, hm_supp, hmi⟩ := (mem_vars_iff_mem_support i).mp hmem
            have hc := MvPolynomial.mem_support_iff.mp hm_supp
            rw [MvPolynomial.coeff_homogeneousComponent] at hc
            split_ifs at hc with hdeg
            · exact hnot0 ((mem_vars_iff_mem_support i).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hc, hmi⟩)
            · exact hc rfl
          intro hpull4_0
          apply hL_ne
          refine MvPolynomial.funext fun v ↦ ?_
          rw [map_zero]
          obtain ⟨n, hn⟩ := d0_face4_proj_014_surjective (q := q) (g := g) hp_ne ![v 0, v 1, v 4]
          have hagree : ∀ i ∈ L.vars, v i = RegCascade.act (d0Jac Q x 3) n i := by
            intro i hi
            rw [hd0Jac_eq 3]
            fin_cases i
            · exact (congrFun hn 0).symm
            · exact (congrFun hn 1).symm
            · exact absurd hi (hL_not 2 h2h)
            · exact absurd hi (hL_not 3 h3h)
            · exact (congrFun hn 2).symm
            · exact absurd hi (hL_not 5 h5h)
            · exact absurd hi (hL_not 6 h6h)
          rw [eval_congr_vars hagree, ← eval_act_eq_eval_pull (fun i j ↦ d0Jac Q x 3 i j) L n,
            hpull4_0, map_zero]
      exact reg_false_of_order (d0FaceSer hMA hΔ hα hA hg1)
        (constantCoeff_d0FaceSer hMA hΔ hα hA hg1) (d0Jac Q x)
        (coeff_one_d0FaceSer hMA hΔ hα hA hg1) (isRelPrime_d0Shift (uUp Q x) hcopAB)
        hA0_ev dA hAdA hBdA hL_ne ({0} : Set (Fin 4)) ({0, 3} : Set (Fin 4))
        (by intro i hi; simp only [Set.mem_singleton_iff] at hi; simp [hi])
        (fun i hi j hj ↦ by
          have hndi : aeval (d0UpCoord Q x i) h ≠ 0 := by
            rcases hi with rfl | hi'
            · exact hface1_nd
            · rw [Set.mem_singleton_iff.mp hi']; exact hnd4
          have hndj : aeval (d0UpCoord Q x j) h ≠ 0 := by
            rcases hj with rfl | hj'
            · exact hface1_nd
            · rw [Set.mem_singleton_iff.mp hj']; exact hnd4
          exact hcrossAB i j hndi hndj)
        (fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi]; exact hface1_onto)
        (fun i hi ↦ by
          rcases hi with rfl | hi'
          · exact hL_pull0_ne
          · rw [Set.mem_singleton_iff.mp hi']; exact huse4)
        (0 : Fin 7 → K)
        (fun T hT e _ ↦ by
          have hcl : ∀ n : Fin 11 → K,
              RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 3) n ∈ T →
              RegCascade.act (genericJac (fun _ ↦ ![0, p, q, 0, g, 0, 0]) 0) n ∈ T := by
            intro n hn
            rw [← hd0Jac_eq 0]; rw [← hd0Jac_eq 3] at hn
            exact hT 0 rfl 3 (Or.inr rfl) n hn
          exact d0_closure_face4 hp_ne hg_ne T hcl e)
  by_cases hle : da ≤ db
  · exact hindet a b da hcop
      (fun i hi ↦ notMem_vars_of_multiaffine_mul_mem_vars i hh_ne ha_ne (hupA_eq ▸ degreeOf_upA7_le_one hMA x i) hi)
      hab_cross_ser
      (fun hnd2 ↦ d0_factor_of_nondead hMA hC hΔ hα hA hg1 hcop hupA_eq hupB_eq 1 hnd2 hface1_nd)
      ha0_ev hda_mem (Ideal.pow_le_pow_right hle hdb_mem) hda_ne
  · have hle' : db ≤ da := by omega
    exact hindet b a db hcop.symm
      (fun i hi ↦ notMem_vars_of_multiaffine_mul_mem_vars i hh_ne hb_ne (hupB_eq ▸ degreeOf_upB7_le_one hMA x i) hi)
      (fun c₁ c₂ hnd1 hnd2 ↦ by
        have hcr := hab_cross_ser c₁ c₂ hnd1 hnd2
        rw [mul_comm (aeval (d0FaceSer hMA hΔ hα hA hg1 c₁) (d0Shift (uUp Q x) a)),
          mul_comm (aeval (d0FaceSer hMA hΔ hα hA hg1 c₂) (d0Shift (uUp Q x) a))]
        exact hcr.symm)
      (fun hnd2 ↦ by
        obtain ⟨g₂, hgA, hgB⟩ := d0_factor_of_nondead hMA hC hΔ hα hA hg1 hcop hupA_eq hupB_eq 1 hnd2 hface1_nd
        exact ⟨g₂, hgB, hgA⟩)
      hb0_ev hdb_mem (Ideal.pow_le_pow_right hle' hda_mem) hdb_ne

end D0PointwiseProp

/-! ## Section 5. Global Lift to `ConstG0` & Unconditional Closure (`false_of_sing1_w01`, `false_of_sing1_cancel`) -/

section GlobalLiftAndClosure

variable {K : Type*} [Field K]

/-- Extract coprime `S₃, P₃` independent of variable `0` from `allDegAlpha Q ≠ 0` and `wronskian0 Q = 0`. -/
private theorem exists_coprime_SP_w01 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (hW0 : wronskian0 Q = 0) :
    ∃ (d S₃ P₃ : MvPolynomial (Fin 3) K),
      d ≠ 0 ∧ S₃ ≠ 0 ∧ allDegAlpha Q = d * S₃ ∧ allDegBeta Q = -(d * P₃) ∧
      (0 : Fin 3) ∉ S₃.vars ∧ (0 : Fin 3) ∉ P₃.vars := by
  obtain ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_eq, hcop⟩ :=
    exists_coprime_factor (allDegAlpha Q) (-allDegBeta Q) hα
  have hβ_neg : allDegBeta Q = -(d * P₃) := by linear_combination -hβ_eq
  have hmul : d * d * (P₃ * pderiv 0 S₃ - S₃ * pderiv 0 P₃) = 0 := by
    have hW := hW0; unfold wronskian0 at hW
    rw [hα_eq, hβ_neg, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
    simp only [smul_eq_mul] at hW; linear_combination hW
  have hcross : P₃ * pderiv 0 S₃ = S₃ * pderiv 0 P₃ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd))
  have hrel : IsRelPrime S₃ P₃ := fun r hrS hrP ↦ hcop r hrS hrP
  have hS_dvd : S₃ ∣ pderiv 0 S₃ := hrel.dvd_of_dvd_mul_left ⟨pderiv 0 P₃, hcross⟩
  have hpdS : pderiv 0 S₃ = 0 := pderiv_eq_zero_of_dvd hS_dvd
  have hpdP : pderiv 0 P₃ = 0 := by
    rw [hpdS, mul_zero] at hcross; exact (mul_eq_zero.mp hcross.symm).resolve_left hS3
  exact ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_neg,
    fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h (degreeOf_eq_zero_of_pderiv_eq_zero hpdS),
    fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h (degreeOf_eq_zero_of_pderiv_eq_zero hpdP)⟩

/-- `S₃`-cleared `𝒢₀` slice polynomial in `MvPolynomial (Fin 3 ⊕ Fin 7) K` for any `R : MvPolynomial NonTop4 K`. -/
def clearG0Poly (S₃ P₃ : MvPolynomial (Fin 3) K) (R : MvPolynomial NonTop4 K) :
    MvPolynomial (Fin 3 ⊕ Fin 7) K :=
  let sub : NonTop4 → MvPolynomial (Fin 3 ⊕ Fin 7) K := fun u ↦
    match fam0FreeIdx u with
    | some i => X (.inr i)
    | none =>
      if Cube.weight u.1 = 0 then X (.inl 0)
      else if Cube.weight u.1 = 1 then X (.inl 1)
      else if Cube.weight u.1 = 2 then X (.inl 2)
      else 0
  rename Sum.inl S₃ * aeval sub (evalZeroVar (w3Sub 0) R) +
    rename Sum.inl P₃ * aeval sub (pderiv (w3Sub 0) R)

private theorem notMem_vars_pderiv_of_deg1_g0 {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {i : σ} (hdeg : F.degreeOf i ≤ 1) : i ∉ (pderiv i F).vars := by
  intro hi
  obtain ⟨m, hm_supp, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
  have hcoeff_ne : (pderiv i F).coeff m ≠ 0 := mem_support_iff.mp hm_supp
  rw [coeff_pderiv] at hcoeff_ne
  have hm1_le : (m + Finsupp.single i 1 : σ →₀ ℕ) i ≤ F.degreeOf i :=
    MvPolynomial.le_degreeOf_of_mem_support i (mem_support_iff.mpr (left_ne_zero_of_mul hcoeff_ne))
  rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_left rfl] at hm1_le
  omega

/-- Exact evaluation of `clearG0Poly` at `(bsw, v)` when `R.degreeOf (w3Sub 0) ≤ 1` and `α(t, s, w) ≠ 0`. -/
theorem eval_clearG0Poly_eq_s1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d S₃ P₃ : MvPolynomial (Fin 3) K} (hα_eq : allDegAlpha Q = d * S₃)
    (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    {R : MvPolynomial NonTop4 K} (hR : R.degreeOf (w3Sub 0) ≤ 1)
    (g : NonTop4 → K) (t : K)
    (hα_ev : eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0) :
    let r : K :=
      -eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegBeta Q) /
        eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q)
    eval (Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (fun i : Fin 7 ↦ g (fam0Free i)))
        (clearG0Poly S₃ P₃ R) =
      eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ *
        eval (update g (w3Sub 0) r) (rename s1Collapse4 R) := by
  intro r
  have hS_ind (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hS0; rfl; rfl
  have hP_ind (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hP0; rfl; rfl
  have hαv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
  have hβv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hβ_eq
  simp only [map_mul, map_neg] at hαv hβv
  have hd_ne : eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] d ≠ 0 :=
    left_ne_zero_of_mul (hαv ▸ hα_ev)
  have hS_ne : eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 :=
    right_ne_zero_of_mul (hαv ▸ hα_ev)
  have hr_mul : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ * r =
      eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ := by
    rw [hS_ind, hP_ind]
    have h1 : eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by rwa [← hS_ind t]
    dsimp only [r]; rw [hαv, hβv, hS_ind t, hP_ind t]; field_simp [hd_ne, h1]
  -- Expand `R = X (w3Sub 0) * pderiv (w3Sub 0) R + evalZeroVar (w3Sub 0) R`!
  have hlin := eq_X_mul_pderiv_add_evalZeroVar hR
  have hev_lin := congrArg (eval ((update g (w3Sub 0) r) ∘ s1Collapse4)) hlin
  simp only [map_add, map_mul, eval_X, Function.comp_apply,
    show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide, Function.update_self] at hev_lin
  rw [eval_rename, hev_lin]
  dsimp only [clearG0Poly]
  simp only [map_add, map_mul, eval_rename, eval_aeval_eq]
  have hcomp : (Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
      (fun i : Fin 7 ↦ g (fam0Free i))) ∘ Sum.inl =
      ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by funext i; rfl
  rw [hcomp]
  have hagree (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) :
      eval (fun u ↦ eval (Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
          (fun i : Fin 7 ↦ g (fam0Free i)))
        (match fam0FreeIdx u with
          | some i => X (.inr i)
          | none => if Cube.weight u.1 = 0 then X (.inl 0)
            else if Cube.weight u.1 = 1 then X (.inl 1)
            else if Cube.weight u.1 = 2 then X (.inl 2) else 0)) P =
      eval (update g (w3Sub 0) r ∘ s1Collapse4) P := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hune : u ≠ w3Sub 0 := fun h ↦ h0 (h ▸ hu)
    cases hidx : fam0FreeIdx u with
    | some i =>
      have hi : fam0Free i = u := (fam0FreeIdx_eq_some_iff u i).mp hidx
      have hs1 : s1Collapse4 u = u := by
        rw [← hi]; exact (show ∀ k : Fin 7, s1Collapse4 (fam0Free k) = fam0Free k by decide) i
      simp [hi, hs1, Function.update_of_ne hune]
    | none =>
      have hbit0 : u.1 0 = false := (fam0FreeIdx_eq_none_iff u).mp hidx
      have hwt_lt3 : Cube.weight u.1 < 3 := by
        have hlt4 : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
        by_contra hge
        have hw3 : Cube.weight u.1 = 3 := by omega
        exact hune ((show ∀ v : NonTop4, v.1 0 = false → Cube.weight v.1 = 3 → v = w3Sub 0 by decide) u hbit0 hw3)
      by_cases hw0 : Cube.weight u.1 = 0
      · have hs1 : s1Collapse4 u = bSub :=
          (show ∀ v : NonTop4, Cube.weight v.1 = 0 → s1Collapse4 v = bSub by decide) u hw0
        simp [hw0, hs1, Function.update_of_ne (show bSub ≠ w3Sub 0 by decide)]
      · by_cases hw1 : Cube.weight u.1 = 1
        · have hs1 : s1Collapse4 u = w1Sub 1 :=
            (show ∀ v : NonTop4, v.1 0 = false → Cube.weight v.1 = 1 → s1Collapse4 v = w1Sub 1 by decide) u hbit0 hw1
          simp [hw1, hs1, Function.update_of_ne (show w1Sub 1 ≠ w3Sub 0 by decide)]
        · have hw2 : Cube.weight u.1 = 2 := by omega
          have hs1 : s1Collapse4 u = w2Sub 1 2 (by decide) :=
            (show ∀ v : NonTop4, v.1 0 = false → Cube.weight v.1 = 2 → s1Collapse4 v = w2Sub 1 2 (by decide) by decide) u hbit0 hw2
          simp [hw2, hs1, Function.update_of_ne (show w2Sub 1 2 (by decide) ≠ w3Sub 0 by decide)]
  rw [hagree _ (notMem_vars_evalZeroVar (w3Sub 0) R),
    hagree _ (notMem_vars_pderiv_of_deg1_g0 hR)]
  linear_combination eval (update g (w3Sub 0) r ∘ s1Collapse4) (pderiv (w3Sub 0) R) * hr_mul.symm

/-- Exact evaluation of `clearG0Poly` at `(midTriple x, v)` equals `eval (midTriple x) S₃ * eval v (aeval (upFam0Map Q x) R)`. -/
theorem eval_clearG0Poly_eq_up7 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {d S₃ P₃ : MvPolynomial (Fin 3) K} (hα_eq : allDegAlpha Q = d * S₃)
    (hβ_eq : allDegBeta Q = -(d * P₃))
    {R : MvPolynomial NonTop4 K} (hR : R.degreeOf (w3Sub 0) ≤ 1)
    (x : Fin 4 → K) (hα_ev : eval (midTriple x) (allDegAlpha Q) ≠ 0) (v : Fin 7 → K) :
    eval (Sum.elim (midTriple x) v) (clearG0Poly S₃ P₃ R) =
      eval (midTriple x) S₃ * eval v (aeval (upFam0Map Q x) R) := by
  have hαv := congrArg (eval (midTriple x)) hα_eq
  have hβv := congrArg (eval (midTriple x)) hβ_eq
  simp only [map_mul, map_neg] at hαv hβv
  have hd_ne : eval (midTriple x) d ≠ 0 := left_ne_zero_of_mul (hαv ▸ hα_ev)
  have hS_ne : eval (midTriple x) S₃ ≠ 0 := right_ne_zero_of_mul (hαv ▸ hα_ev)
  have hr_mul : eval (midTriple x) S₃ * x4Val Q x = eval (midTriple x) P₃ := by
    unfold x4Val; rw [hαv, hβv]; field_simp [hd_ne, hS_ne]
  have hlin := eq_X_mul_pderiv_add_evalZeroVar hR
  have hev_lin := congrArg (fun P ↦ eval v (aeval (upFam0Map Q x) P)) hlin
  simp only [map_add, map_mul, aeval_X] at hev_lin
  have hw30 : eval v (upFam0Map Q x (w3Sub 0)) = x4Val Q x := by
    simp only [upFam0Map, show fam0FreeIdx (w3Sub 0) = none by decide, eval_C]
    change layU Q (x 0) (x 1) (x 2) (x 3) (w3Sub 0).1 = x4Val Q x
    have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    simp [layU, topProfile, hx, show Cube.weight (w3Sub 0).1 = 3 by decide]
  rw [hev_lin, hw30]
  dsimp only [clearG0Poly]
  simp only [map_add, map_mul, eval_rename, eval_aeval_eq]
  have hcomp : (Sum.elim (midTriple x) v) ∘ Sum.inl = midTriple x := by funext i; rfl
  rw [hcomp]
  have hagree (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) :
      eval (fun u ↦ eval (Sum.elim (midTriple x) v)
        (match fam0FreeIdx u with
          | some i => X (.inr i)
          | none => if Cube.weight u.1 = 0 then X (.inl 0)
            else if Cube.weight u.1 = 1 then X (.inl 1)
            else if Cube.weight u.1 = 2 then X (.inl 2) else 0)) P =
      eval (fun u ↦ eval v (upFam0Map Q x u)) P := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hune : u ≠ w3Sub 0 := fun h ↦ h0 (h ▸ hu)
    cases hidx : fam0FreeIdx u with
    | some i => simp [upFam0Map, hidx]
    | none =>
      have hbit0 : u.1 0 = false := (fam0FreeIdx_eq_none_iff u).mp hidx
      have hwt_lt3 : Cube.weight u.1 < 3 := by
        have hlt4 : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
        by_contra hge
        have hw3 : Cube.weight u.1 = 3 := by omega
        exact hune ((show ∀ v : NonTop4, v.1 0 = false → Cube.weight v.1 = 3 → v = w3Sub 0 by decide) u hbit0 hw3)
      simp only [upFam0Map, hidx, eval_C]
      change eval (Sum.elim (midTriple x) v)
          (if Cube.weight u.1 = 0 then X (.inl 0)
            else if Cube.weight u.1 = 1 then X (.inl 1)
            else if Cube.weight u.1 = 2 then X (.inl 2) else 0) =
        layU Q (x 0) (x 1) (x 2) (x 3) u.1
      by_cases hw0 : Cube.weight u.1 = 0
      · simp [hw0, midTriple, layU, topProfile]
      · by_cases hw1 : Cube.weight u.1 = 1
        · simp [hw1, midTriple, layU, topProfile]
        · have hw2 : Cube.weight u.1 = 2 := by omega
          simp [hw2, midTriple, layU, topProfile]
  rw [hagree _ (notMem_vars_evalZeroVar (w3Sub 0) R),
    hagree _ (notMem_vars_pderiv_of_deg1_g0 hR)]
  linear_combination eval (fun u ↦ eval v (upFam0Map Q x u)) (pderiv (w3Sub 0) R) * hr_mul.symm

/-- **Unified Master Elimination Theorem (`false_of_sing1_pne`):**
Unconditionally eliminates ALL `Sing {1}` candidates with `W₁ = 0`, `W₂ ⊆ {w₀₁, w₀₂}`,
and `a₀₁ ≠ 0` (`clearedGradX Q (w2V 5) ≠ 0`), covering BOTH `Sing1DomEmptyW01` and
`Sing1DomEmptyCancel` simultaneously! -/
theorem false_of_sing1_pne [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hSupp : SingW3SuppEq Q {1})
    (hW1 : ∀ p : Fin 4, clearedGradX Q (singV p) = 0)
    (hp : clearedGradX Q (w2V 5) ≠ 0)
    (hW2_off : ∀ r : Fin 6, r ≠ 4 → r ≠ 5 → clearedGradX Q (w2V r) = 0) : False := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hC := hcan.consistent
  have hΔ := h.hΔ
  -- Step 1: Exclude `InactiveLagHessZero Q` via `World2S2ZSing1HZero.false_of_sing1_hZero`
  by_cases hH : InactiveLagHessZero Q
  · exact false_of_sing1_hZero h hSupp hH
  -- Step 2: Extract `d, S₃, P₃` independent of variable `0`
  obtain ⟨d, S₃, P₃, hd_ne, hS3_ne, hα_eq, hβ_eq, hS0, hP0⟩ :=
    exists_coprime_SP_w01 h.hα h.hW0
  -- Step 3: Build cleared `𝒢₀` polynomials `G0_A, G0_B : MvPolynomial (Fin 3 ⊕ Fin 7) K`
  let G0_A : MvPolynomial (Fin 3 ⊕ Fin 7) K := clearG0Poly S₃ P₃ (topASub Q)
  let G0_B : MvPolynomial (Fin 3 ⊕ Fin 7) K := clearG0Poly S₃ P₃ (topBSub Q)
  -- If `G0_A = 0`, then `ConstG0 Q 0 1` (`PolarG0 Q`) holds → `false_of_constG0_singData`!
  by_cases hG0A_zero : G0_A = 0
  · refine false_of_constG0_singData h hSupp (S_κ := 0) (P_κ := 1) ⟨Or.inr one_ne_zero, ?_⟩
    intro g t hα_ev
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    have hev := eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topASub_le_one hMA (w3Sub 0)) g t hα_ev
    rw [show clearG0Poly S₃ P₃ (topASub Q) = G0_A from rfl, hG0A_zero, map_zero] at hev
    have hS_ne : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by
      have hαv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
      rw [map_mul] at hαv
      have h1 := right_ne_zero_of_mul (hαv ▸ hα_ev)
      rwa [show eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ =
        eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ from
          eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hS0; rfl; rfl]
    exact (mul_eq_zero.mp hev.symm).resolve_left hS_ne
  -- Step 4: Pick ONE `(bsw₀, v₀)` where `eval (Sum.elim bsw₀ v₀) G0_A ≠ 0` and define `(S_κ, P_κ)`!
  obtain ⟨pt₀, hpt₀⟩ : ∃ pt : Fin 3 ⊕ Fin 7 → K, eval pt G0_A ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG0A_zero (MvPolynomial.funext fun pt ↦ by rw [map_zero]; exact hall pt)
  let bsw₀ : Fin 3 → K := pt₀ ∘ Sum.inl
  let v₀ : Fin 7 → K := pt₀ ∘ Sum.inr
  let S_κ : MvPolynomial (Fin 3) K := aeval (Sum.elim X (fun i ↦ C (v₀ i))) G0_A
  let P_κ : MvPolynomial (Fin 3) K := -aeval (Sum.elim X (fun i ↦ C (v₀ i))) G0_B
  have hSκ_ne : S_κ ≠ 0 := by
    intro hz
    have he := congrArg (eval bsw₀) hz
    rw [map_zero, eval_aeval_eq] at he
    have hpt : (fun s : Fin 3 ⊕ Fin 7 ↦ eval bsw₀ (Sum.elim X (fun i ↦ C (v₀ i)) s)) = pt₀ := by
      funext s; rcases s with i | j <;> simp [bsw₀, v₀]
    rw [hpt] at he; exact hpt₀ he
  -- Step 5: Build the nonempty Zariski open `Ω : MvPolynomial (Fin 4) K` where ALL generic conditions hold!
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg1_poly : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  have hs0_alive : rename s1Collapse4 (wronskianSub Q (fam0Free 0)) ≠ 0 :=
    s0_alive_on_fam0_singData h hSupp
  obtain ⟨Ω₀, hΩ₀_ne, hΩ₀⟩ := exists_open_d0Wronskian7_ne_zero 0 hs0_alive
  have hl23_alive : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) ≠ 0 ∨
      rename s1Collapse4 (wronskianSub Q (fam0Free 6)) ≠ 0 :=
    s1Alive_l2_or_l3_of_hNe hMA h.hα hΔ hg0 hg2 hg3 hH
  obtain ⟨Ω₂₃, hΩ₂₃_ne, hΩ₂₃⟩ : ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
      ∀ x : Fin 4 → K, eval x Ω ≠ 0 → d0Wronskian7 Q x 5 ≠ 0 ∨ d0Wronskian7 Q x 6 ≠ 0 := by
    rcases hl23_alive with h5 | h6
    · obtain ⟨Ω, hne, hΩ⟩ := exists_open_d0Wronskian7_ne_zero 5 h5
      exact ⟨Ω, hne, fun x hx ↦ Or.inl (hΩ x hx)⟩
    · obtain ⟨Ω, hne, hΩ⟩ := exists_open_d0Wronskian7_ne_zero 6 h6
      exact ⟨Ω, hne, fun x hx ↦ Or.inr (hΩ x hx)⟩
  have hα4_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    h.hα (rename_injective Fin.succ (Fin.succ_injective _) (by simpa using hz))
  have hA4_ne : allDegA Q ≠ 0 := by
    intro hz
    have hpd := congrArg (pderiv (0 : Fin 4)) hz
    simp only [allDegA, map_add, pderiv_X, Pi.single_eq_same, mul_one,
      Derivation.leibniz, smul_eq_mul, map_zero] at hpd
    have hnot (P : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ P) = 0 := by
      rw [pderiv_rename_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]
    rw [hnot, hnot, mul_zero, add_zero, add_zero] at hpd
    exact hα4_ne hpd
  let Ω : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * allDegA Q *
      clearedGradX Q (w2V 5) * clearedGradX Q (lagW3 1) * Ω₀ * Ω₂₃
  have hΩ_ne : Ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA4_ne) hp) hg1_poly) hΩ₀_ne) hΩ₂₃_ne
  -- Step 6: Prove the global polynomial identity `rename Sum.inl S_κ * G0_B + rename Sum.inl P_κ * G0_A = 0`!
  let Φ : MvPolynomial (Fin 3 ⊕ Fin 7) K := rename Sum.inl S_κ * G0_B + rename Sum.inl P_κ * G0_A
  have hΦ_zero : Φ = 0 := by
    -- Lift `Φ` to `MvPolynomial (Fin 4 ⊕ Fin 7) K` via `(x, v) ↦ (midTriple x, v)` and kill on `eval x Ω ≠ 0`!
    let liftMap : Fin 3 ⊕ Fin 7 → Fin 4 ⊕ Fin 7 := Sum.map Fin.succ id
    have hlift_inj : Function.Injective liftMap := (Fin.succ_injective 3).sumMap injective_id
    apply rename_injective liftMap hlift_inj
    rw [map_zero]
    have hΩ_lift_ne : rename (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 7) Ω ≠ 0 := fun hz ↦
      hΩ_ne (rename_injective Sum.inl Sum.inl_injective (by simpa using hz))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hΩ_lift_ne fun y hy ↦ ?_
    let x : Fin 4 → K := y ∘ Sum.inl
    let v : Fin 7 → K := y ∘ Sum.inr
    have hyΩ : eval x Ω ≠ 0 := by simpa only [eval_rename, x] using hy
    simp only [Ω, map_mul] at hyΩ
    have hα_ev : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hyΩ))))
      simpa only [eval_rename, show x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x from funext fun k ↦ by fin_cases k <;> rfl] using h1
    have hA_ev : eval x (allDegA Q) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hyΩ))))
    have hp_ev : eval (splitProfX Q x) (pderiv (w2V 5) Q) ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hyΩ)))
      rw [eval_clearedGradX Q (w2V 5) x hα_ev] at h1
      exact right_ne_zero_of_mul h1
    have hg1_ev : normG Q x 1 ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hyΩ))
      rw [eval_clearedGradX Q (lagW3 1) x hα_ev] at h1
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h1)) hA_ev
    have hw0_x : d0Wronskian7 Q x 0 ≠ 0 :=
      hΩ₀ x (right_ne_zero_of_mul (left_ne_zero_of_mul hyΩ))
    have hl23_x : d0Wronskian7 Q x 5 ≠ 0 ∨ d0Wronskian7 Q x 6 ≠ 0 :=
      hΩ₂₃ x (right_ne_zero_of_mul hyΩ)
    have hclear0 (V : Vertex 4) (hV : clearedGradX Q V = 0) :
        eval (splitProfX Q x) (pderiv V Q) = 0 := by
      have h1 := congrArg (eval x) hV
      rw [map_zero, eval_clearedGradX Q V x hα_ev] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hα_ev)
    have hs0_ev : eval (splitProfX Q x) (pderiv (singV 0) Q) = 0 := hclear0 _ (hW1 0)
    have hw03_ev : eval (splitProfX Q x) (pderiv (w2V 3) Q) = 0 := hclear0 _ (hW2_off 3 (by decide) (by decide))
    have hg2_ev : normG Q x 2 = 0 := by unfold normG; rw [hclear0 _ hg2]; simp
    have hg3_ev : normG Q x 3 = 0 := by unfold normG; rw [hclear0 _ hg3]; simp
    have hprop := upA7_upB7_proportional_at_generic_x hMA hC hΔ hα_ev hA_ev
      hs0_ev hp_ev hw03_ev hg1_ev hg2_ev hg3_ev hw0_x hl23_x v₀ v
    -- Evaluate `rename liftMap Φ` at `y`!
    have hy_eq : y ∘ liftMap = Sum.elim (midTriple x) v := by
      funext s; rcases s with i | j
      · fin_cases i <;> rfl
      · rfl
    rw [eval_rename, hy_eq]
    simp only [Φ, map_add, map_mul, eval_rename]
    have hcomp_inl : Sum.elim (midTriple x) v ∘ Sum.inl = midTriple x := by funext i; rfl
    rw [hcomp_inl]
    have hev_Sκ : eval (midTriple x) S_κ = eval (Sum.elim (midTriple x) v₀) G0_A := by
      rw [eval_aeval_eq]; congr 2; funext s; rcases s with i | j <;> simp
    have hev_Pκ : eval (midTriple x) P_κ = -eval (Sum.elim (midTriple x) v₀) G0_B := by
      rw [map_neg, eval_aeval_eq]; congr 3; funext s; rcases s with i | j <;> simp
    rw [hev_Sκ, hev_Pκ,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topASub_le_one hMA (w3Sub 0)) x hα_ev v₀,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topBSub_le_one hMA (w3Sub 0)) x hα_ev v₀,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topASub_le_one hMA (w3Sub 0)) x hα_ev v,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topBSub_le_one hMA (w3Sub 0)) x hα_ev v]
    change eval (midTriple x) S₃ * eval v₀ (upA7 Q x) * (eval (midTriple x) S₃ * eval v (upB7 Q x)) +
      -(eval (midTriple x) S₃ * eval v₀ (upB7 Q x)) * (eval (midTriple x) S₃ * eval v (upA7 Q x)) = 0
    linear_combination eval (midTriple x) S₃ ^ 2 * hprop
  -- Step 7: Deduce `ConstG0 Q S_κ P_κ` and close via `false_of_constG0_singData`!
  refine false_of_constG0_singData h hSupp (S_κ := S_κ) (P_κ := P_κ) ⟨Or.inl hSκ_ne, ?_⟩
  intro g t hα_ev
  have hev := congrArg (eval (Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
    (fun i : Fin 7 ↦ g (fam0Free i)))) hΦ_zero
  simp only [Φ, map_add, map_mul, eval_rename, map_zero] at hev
  have hcomp_inl : Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
      (fun i : Fin 7 ↦ g (fam0Free i)) ∘ Sum.inl =
      ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by funext i; rfl
  rw [hcomp_inl,
    eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topBSub_le_one hMA (w3Sub 0)) g t hα_ev,
    eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topASub_le_one hMA (w3Sub 0)) g t hα_ev] at hev
  have hS_ne : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by
    have hαv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
    rw [map_mul] at hαv
    have h1 := right_ne_zero_of_mul (hαv ▸ hα_ev)
    rwa [show eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ =
      eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ from
        eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hS0; rfl; rfl]
  apply mul_left_cancel₀ hS_ne
  linear_combination hev

/-- **Unconditional Elimination of `Sing1DomEmptyW01` (`O1SingCell1`, `Dom = ∅`):** -/
theorem false_of_sing1_w01 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hS : Sing1DomEmptyW01 Q) : False :=
  false_of_sing1_pne h hS.1 hS.2.1 hS.2.2.1 (fun r _ hr5 ↦ hS.2.2.2 r hr5)

/-- **Unconditional Elimination of `Sing1DomEmptyCancel` (`O1SingCell1`, `Dom = ∅`):** -/
theorem false_of_sing1_cancel [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hS : Sing1DomEmptyCancel Q) : False :=
  false_of_sing1_pne h hS.1 hS.2.1 hS.2.2.2.1 hS.2.2.2.2.1

end GlobalLiftAndClosure

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel.false_of_sing1_pne
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel.false_of_sing1_w01
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel.false_of_sing1_cancel
