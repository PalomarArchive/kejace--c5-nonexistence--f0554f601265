/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1DomNEBase

/-!
# Astra's Theorem 4.1 (Finite-Chart Algebraic-Independence NV Links)

Formalizes Astra's Theorem 4.1 (`nv_report.md` §4.1–4.2) in Lean 4 via a single 14×14
block-lower-triangular Jacobian theorem (`thm41_link_of_triple`) in `FractionRing (MvPolynomial (Fin 19) K)`,
combining:
- `World2S2ZBootstrapHeight.algIndep_of_jacobian_det_ne_zero`
- `UnitLinks.privateDisc_ne_zero` (for the generic injective lower face)
- Multiaffine coprime elimination (`exists_elim_of_isRelPrime_ma`)

Exports the three unconditional `SingData` link theorems needed for `O1SingCell1` `Dom ≠ ∅`:
1. `thm41_link01`: `normC Q x 2 ≠ 0 ∨ normC Q x 3 ≠ 0 ∨ normA Q x 0 ≠ 0`
   `⇒ deltaMap 0 (hatA Q 0) ≠ 0 ∨ deltaMap 0 (hatB Q 0) ≠ 0`.
2. `thm41_link12`: `normC Q x 3 ≠ 0 ∨ normA Q x 3 ≠ 0`
   `⇒ deltaMap 1 (hatA Q 1) ≠ 0 ∨ deltaMap 1 (hatB Q 1) ≠ 0`.
3. `thm41_link23`: `normA Q x 3 ≠ 0`
   `⇒ deltaMap 2 (hatA Q 2) ≠ 0 ∨ deltaMap 2 (hatB Q 2) ≠ 0`.
-/

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

open MvPolynomial IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

variable {K : Type*} [Field K]

/-! ### Section 1: 19-Variable Delta Ring & Coordinate Pulling -/

/-- The 19-variable polynomial ring of an adjacent symmetric locus `Δ_{pair, pair+1}`. -/
abbrev Delta19Ring (K : Type*) [Field K] := MvPolynomial (Fin 19) K

/-- Its rational function field `K(Δ_{pair, pair+1})`. -/
abbrev Delta19Frac (K : Type*) [Field K] := FractionRing (Delta19Ring K)

/-- Quotient-ring projection `InitRing K →ₐ[K] Delta19Ring K` onto the 19 orbit variables. -/
def delta19InitHom (pair : Fin 4) : InitRing K →ₐ[K] Delta19Ring K :=
  rename fun M : InitialVertex 4 ↦ delta19Index4 pair ((v5InitIdx M.val).getD 0)

private theorem delta19InitHom_comp_deltaMap (pair : Fin 4) :
    (delta19InitHom (K := K) pair).comp (deltaMap pair) = delta19InitHom pair := by
  have hdec : ∀ (pair : Fin 4) (M : InitialVertex 4),
      delta19Index4 pair ((v5InitIdx (deltaRep pair M).val).getD 0) =
        delta19Index4 pair ((v5InitIdx M.val).getD 0) := by decide
  apply MvPolynomial.algHom_ext
  intro M
  simp only [AlgHom.comp_apply, deltaMap, delta19InitHom, rename_X]
  congr 1
  exact hdec pair M

/-- Layered base point in `Fin 19 → K` on `Δ_{pair, pair+1}`. -/
def baseDelta19 (pair : Fin 4) (x : Fin 4 → K) : Fin 19 → K :=
  fun j ↦ baseInit x (initialColumn (delta19Rep4 pair j))

private theorem eval_baseDelta19_initHom (pair : Fin 4) (x : Fin 4 → K) (P : InitRing K) :
    eval (baseDelta19 pair x) (delta19InitHom pair P) = eval (baseInit x) P := by
  rw [delta19InitHom, eval_rename]
  apply congrArg (fun f ↦ eval f P)
  funext M
  simp only [Function.comp_apply, baseDelta19, baseInit, layB, w3PerturbInit]
  have hw : weight (initialColumn (delta19Rep4 pair
      (delta19Index4 pair ((v5InitIdx M.val).getD 0)))).val = weight M.val := by
    revert pair M; decide
  simp [hw]

/-- The 19-coordinate orbit index of slot `r : Fin 15` of lower face `m : Fin 5` on `Δ_{pair}`. -/
def lowDelta19Col (pair : Fin 4) (m : Fin 5) (r : Fin 15) : Fin 19 :=
  delta19Index4 pair ((v5InitIdx (Fin.insertNth m false (v4Low r))).getD 0)

/-- The 19-coordinate orbit index of direct slot `r : Fin 11` of upper face `d : Fin 5` on `Δ_{pair}`. -/
def dirDelta19Col (pair : Fin 4) (d : Fin 5) (r : Fin 11) : Fin 19 :=
  delta19Index4 pair ((v5InitIdx (Fin.insertNth d true (v4Low ⟨r.val, by omega⟩))).getD 0)

private theorem delta19InitHom_lowerVec (pair : Fin 4) (m : Fin 5) (r : Fin 15) :
    delta19InitHom (K := K) pair (lowerVec4 (0 : InitRing K) m (v4Low r)) =
      X (lowDelta19Col pair m r) := by
  have hw : weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by
    revert m r; decide
  simp only [lowerVec4, hw, ↓reduceDIte, delta19InitHom, rename_X, lowDelta19Col]

private theorem delta19InitHom_lowerA4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (pair : Fin 4) (m : Fin 5) :
    delta19InitHom pair (lowerA4 (polyFn Q) m) = rename (lowDelta19Col pair m) (n12A15 Q) := by
  rw [lowerA4_eq_aeval hMA, n12A15, regPsi, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    comp_aeval, comp_aeval]
  apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : ¬ weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [v4LowIdx_top4V, regG15, lowerVec4, hw]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp only [regG15, v4LowIdx_v4Low, Option.elim_some, Pi.zero_apply,
      map_zero, add_zero, rename_X]
    exact delta19InitHom_lowerVec pair m r

private theorem delta19InitHom_lowerB4 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (pair : Fin 4) (m : Fin 5) :
    delta19InitHom pair (lowerB4 (polyFn Q) m) = rename (lowDelta19Col pair m) (n12B15 Q) := by
  rw [lowerB4_eq_aeval hMA, n12B15, regPsi, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    comp_aeval, comp_aeval]
  apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : ¬ weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [v4LowIdx_top4V, regG15, lowerVec4, hw]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp only [regG15, v4LowIdx_v4Low, Option.elim_some, Pi.zero_apply,
      map_zero, add_zero, rename_X]
    exact delta19InitHom_lowerVec pair m r

private theorem weight_insertNth_false_v4Low :
    ∀ (m : Fin 5) (r : Fin 15), weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by decide

private theorem weight_insertNth_true_lt11 :
    ∀ (d : Fin 5) (r : Fin 11),
      weight (Fin.insertNth d true (v4Low ⟨r.val, by omega⟩) : Vertex 5) < 4 := by decide

private theorem weight_insertNth_true_lagW3 :
    ∀ (d : Fin 5) (q : Fin 4), weight (Fin.insertNth d true (lagW3 q) : Vertex 5) = 4 := by decide

private theorem degreeOf_pderiv_le_t41 {σ : Type*} [DecidableEq σ] (u v : σ)
    {P : MvPolynomial σ K} : (pderiv u P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single u 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle := monomial_le_degreeOf v hm'
  simp only [Finsupp.add_apply] at hle
  omega

private theorem fracDeriv_X_19 (t u : Fin 19) :
    fracDeriv t (algebraMap (Delta19Ring K) (Delta19Frac K) (X u)) =
      if t = u then 1 else 0 := by
  rw [fracDeriv_algebraMap, pderiv_X]
  by_cases h : t = u
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem baseDelta19_comp_lowDelta19Col (pair : Fin 4) (x : Fin 4 → K) (m : Fin 5)
    (r : Fin 15) :
    baseDelta19 pair x (lowDelta19Col pair m r) = lower4 (baseInit x) m (v4Low r) := by
  have h1 := eval_baseDelta19_initHom pair x (lowerVec4 (0 : InitRing K) m (v4Low r))
  rw [delta19InitHom_lowerVec, eval_X] at h1
  rw [h1]
  have hw := weight_insertNth_false_v4Low m r
  simp [lowerVec4, lower4, ext0, hw]

/-- Upper face `d` coordinate map in `Delta19Frac K` on `Δ_{pair}`. -/
def psiDelta19Coord (Q : MvPolynomial (Vertex 4) K) (pair : Fin 4) (d : Fin 5) (r : Fin 15) :
    Delta19Frac K :=
  if hr : r.val < 11 then
    algebraMap (Delta19Ring K) (Delta19Frac K) (X (dirDelta19Col pair d ⟨r.val, hr⟩))
  else
    let m : Fin 5 := d.succAbove ⟨r.val - 11, by omega⟩
    algebraMap (Delta19Ring K) (Delta19Frac K) (-delta19InitHom pair (lowerB4 (polyFn Q) m)) /
      algebraMap (Delta19Ring K) (Delta19Frac K) (delta19InitHom pair (lowerA4 (polyFn Q) m))

/-- Algebra homomorphism `K[Fin 15] →ₐ[K] Delta19Frac K` pulling back upper face `d` on `Δ_{pair}`. -/
def psiDelta19 (Q : MvPolynomial (Vertex 4) K) (pair : Fin 4) (d : Fin 5) :
    MvPolynomial (Fin 15) K →ₐ[K] Delta19Frac K :=
  aeval (psiDelta19Coord Q pair d)

/-! ### Section 2: Derivative Nonvanishing on Companion and Generic Lower Faces -/

private theorem delta19_lowerA4_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 4) (m : Fin 5) :
    delta19InitHom pair (lowerA4 (polyFn Q) m) ≠ 0 := by
  intro hz
  have he := congrArg (eval (baseDelta19 pair x)) hz
  rw [eval_baseDelta19_initHom, eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x m).1,
    map_zero] at he
  exact hA he

private theorem fracDeriv_psiLag_eq_zero_of_notMem [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) {x : Fin 4 → K}
    (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 4) (d : Fin 5) (q : Fin 4) (j : Fin 19)
    (hnot : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q) r ≠ j) :
    fracDeriv j (psiDelta19Coord Q pair d ⟨q.val + 11, by omega⟩) = 0 := by
  have hlt : ¬ (q.val + 11 < 11) := by omega
  have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
    Fin.ext (show q.val + 11 - 11 = q.val by omega)
  simp only [psiDelta19Coord, hlt, ↓reduceDIte, hsub]
  have hAne := delta19_lowerA4_ne_zero hMA hA pair (d.succAbove q)
  rw [fracDeriv_div _ _ _ hAne, delta19InitHom_lowerA4 hMA, delta19InitHom_lowerB4 hMA,
    map_neg, pderiv_rename_sum, pderiv_rename_sum]
  have h0 (P : MvPolynomial (Fin 15) K) :
      ∑ r : Fin 15, (if lowDelta19Col pair (d.succAbove q) r = j then
          rename (lowDelta19Col pair (d.succAbove q)) (pderiv r P) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [hnot r]
  rw [h0, h0]
  simp

private theorem fracDeriv_psiLag_ne_zero_of_unique [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) {x : Fin 4 → K}
    (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 4) (d : Fin 5) (q : Fin 4) (j : Fin 19) (r₀ : Fin 15)
    (huniq : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q) r = j ↔ r = r₀)
    (hgrad : lowGrad Q (baseInit x) (d.succAbove q) r₀ ≠ 0) :
    fracDeriv j (psiDelta19Coord Q pair d ⟨q.val + 11, by omega⟩) ≠ 0 := by
  have hlt : ¬ (q.val + 11 < 11) := by omega
  have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
    Fin.ext (show q.val + 11 - 11 = q.val by omega)
  simp only [psiDelta19Coord, hlt, ↓reduceDIte, hsub]
  have hAne := delta19_lowerA4_ne_zero hMA hA pair (d.succAbove q)
  rw [fracDeriv_div _ _ _ hAne]
  intro hz
  have hden : (algebraMap (Delta19Ring K) (Delta19Frac K)
      (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa only [map_zero] using
      (IsFractionRing.injective (Delta19Ring K) (Delta19Frac K)).ne hAne)
  have hnum0 : algebraMap (Delta19Ring K) (Delta19Frac K)
      (pderiv j (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)) -
      (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        pderiv j (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)))) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hden
  have hpoly0 : pderiv j (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)) -
      (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        pderiv j (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q))) = 0 :=
    IsFractionRing.injective (Delta19Ring K) (Delta19Frac K) (by simpa using hnum0)
  rw [delta19InitHom_lowerA4 hMA, delta19InitHom_lowerB4 hMA, map_neg,
    pderiv_rename_sum, pderiv_rename_sum] at hpoly0
  have hsum (P : MvPolynomial (Fin 15) K) :
      ∑ r : Fin 15, (if lowDelta19Col pair (d.succAbove q) r = j then
          rename (lowDelta19Col pair (d.succAbove q)) (pderiv r P) else 0) =
        rename (lowDelta19Col pair (d.succAbove q)) (pderiv r₀ P) := by
    rw [Finset.sum_eq_single r₀]
    · simp [(huniq r₀).mpr rfl]
    · intro r _ hr; simp [mt (huniq r).mp hr]
    · intro hr; exact absurd (Finset.mem_univ r₀) hr
  rw [hsum, hsum] at hpoly0
  have hev := congrArg (eval (baseDelta19 pair x)) hpoly0
  simp only [map_sub, map_mul, map_neg, eval_rename, map_zero] at hev
  have hcomp : baseDelta19 pair x ∘ lowDelta19Col pair (d.succAbove q) =
      fun r ↦ lower4 (baseInit x) (d.succAbove q) (v4Low r) := by
    funext r; exact baseDelta19_comp_lowDelta19Col pair x (d.succAbove q) r
  rw [hcomp] at hev
  have hAeq : eval (fun r ↦ lower4 (baseInit x) (d.succAbove q) (v4Low r)) (n12A15 Q) =
      eval (lower4 (baseInit x) (d.succAbove q)) (pderiv top4V Q) :=
    eval_regPsi_lower4 _ (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) (baseInit x) (d.succAbove q)
  have hBeq : eval (fun r ↦ lower4 (baseInit x) (d.succAbove q) (v4Low r)) (n12B15 Q) =
      eval (lower4 (baseInit x) (d.succAbove q)) (killVarBT top4V Q) :=
    eval_regPsi_lower4 _ (degreeOf_killVarBT_self top4V Q) (baseInit x) (d.succAbove q)
  have hdA : eval (fun r ↦ lower4 (baseInit x) (d.succAbove q) (v4Low r)) (pderiv r₀ (n12A15 Q)) =
      eval (lower4 (baseInit x) (d.succAbove q)) (pderiv (v4Low r₀) (pderiv top4V Q)) := by
    rw [n12A15, pderiv_regPsi_zero]
    exact eval_regPsi_lower4 _ (degreeOf_pderiv_le_t41 _ _ |>.trans
      (Nat.le_zero.mpr (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))) |> Nat.eq_zero_of_le_zero)
      (baseInit x) (d.succAbove q)
  have hdB : eval (fun r ↦ lower4 (baseInit x) (d.succAbove q) (v4Low r)) (pderiv r₀ (n12B15 Q)) =
      eval (lower4 (baseInit x) (d.succAbove q)) (pderiv (v4Low r₀) (killVarBT top4V Q)) := by
    rw [n12B15, pderiv_regPsi_zero]
    exact eval_regPsi_lower4 _ (degreeOf_pderiv_le_t41 _ _ |>.trans
      (Nat.le_zero.mpr (degreeOf_killVarBT_self top4V Q)) |> Nat.eq_zero_of_le_zero)
      (baseInit x) (d.succAbove q)
  rw [hAeq, hBeq, hdA, hdB] at hev
  apply hgrad
  dsimp only [lowGrad]
  have hnum_zero : -(eval (lower4 (baseInit x) (d.succAbove q)) (pderiv (v4Low r₀) (killVarBT top4V Q)) *
      eval (lower4 (baseInit x) (d.succAbove q)) (pderiv top4V Q) -
    eval (lower4 (baseInit x) (d.succAbove q)) (killVarBT top4V Q) *
      eval (lower4 (baseInit x) (d.succAbove q)) (pderiv (v4Low r₀) (pderiv top4V Q))) = 0 := by
    linear_combination hev
  rw [hnum_zero, zero_div]

private theorem fracDeriv_psiLag_ne_zero_of_injective [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (ht : Q.degreeOf top4V = 1) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 4) (d : Fin 5) (q : Fin 4) (j : Fin 19) (r₀ : Fin 15)
    (hr₀ : Q.degreeOf (v4Low r₀) = 1)
    (hinj : Function.Injective (lowDelta19Col pair (d.succAbove q)))
    (hcol : lowDelta19Col pair (d.succAbove q) r₀ = j) :
    fracDeriv j (psiDelta19Coord Q pair d ⟨q.val + 11, by omega⟩) ≠ 0 := by
  have hlt : ¬ (q.val + 11 < 11) := by omega
  have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
    Fin.ext (show q.val + 11 - 11 = q.val by omega)
  simp only [psiDelta19Coord, hlt, ↓reduceDIte, hsub]
  have hAne := delta19_lowerA4_ne_zero hMA hA pair (d.succAbove q)
  rw [fracDeriv_div _ _ _ hAne]
  intro hz
  have hden : (algebraMap (Delta19Ring K) (Delta19Frac K)
      (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa only [map_zero] using
      (IsFractionRing.injective (Delta19Ring K) (Delta19Frac K)).ne hAne)
  have hnum0 := (div_eq_zero_iff.mp hz).resolve_right hden
  have hpoly0 : pderiv j (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q)) -
      (-delta19InitHom pair (lowerB4 (polyFn Q) (d.succAbove q))) *
        pderiv j (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q))) = 0 :=
    IsFractionRing.injective (Delta19Ring K) (Delta19Frac K) (by simpa using hnum0)
  rw [delta19InitHom_lowerA4 hMA, delta19InitHom_lowerB4 hMA, map_neg,
    pderiv_rename_sum, pderiv_rename_sum] at hpoly0
  have hsum (P : MvPolynomial (Fin 15) K) :
      ∑ r : Fin 15, (if lowDelta19Col pair (d.succAbove q) r = j then
          rename (lowDelta19Col pair (d.succAbove q)) (pderiv r P) else 0) =
        rename (lowDelta19Col pair (d.succAbove q)) (pderiv r₀ P) := by
    rw [Finset.sum_eq_single r₀]
    · simp [hcol]
    · intro r _ hr
      have hne : lowDelta19Col pair (d.succAbove q) r ≠ j := fun h ↦ hr (hinj (h.trans hcol.symm))
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r₀) hr
  rw [hsum, hsum] at hpoly0
  have hren0 : rename (lowDelta19Col pair (d.succAbove q))
      (-(pderiv r₀ (n12B15 Q)) * n12A15 Q - (-(n12B15 Q)) * pderiv r₀ (n12A15 Q)) = 0 := by
    simpa only [map_sub, map_mul, map_neg] using hpoly0
  have h15 : -(pderiv r₀ (n12B15 Q)) * n12A15 Q - (-(n12B15 Q)) * pderiv r₀ (n12A15 Q) = 0 :=
    rename_injective _ hinj (by simpa only [map_zero] using hren0)
  -- Pull back to `MvPolynomial (Vertex 4) K` via `regIota 0` to recover `privateDisc Q (v4Low r₀) top4V`!
  have hdisc0 : privateDisc Q (v4Low r₀) top4V = 0 := by
    have hhi := congrArg (regIota (0 : Vertex 4 → K)) h15
    simp only [map_sub, map_mul, map_neg, map_zero, n12A15, n12B15, pderiv_regPsi_zero] at hhi
    rw [regIota_regPsi _ (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)),
      regIota_regPsi _ (degreeOf_killVarBT_self top4V Q),
      regIota_regPsi _ (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_t41 _ _).trans
        (Nat.le_zero.mpr (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))),
      regIota_regPsi _ (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_t41 _ _).trans
        (Nat.le_zero.mpr (degreeOf_killVarBT_self top4V Q))))] at hhi
    rw [privateDisc_eq_free (hMA top4V) (v4Low_ne_top r₀)]
    linear_combination -hhi
  exact privateDisc_ne_zero hI hr₀ ht hdisc0

/-! ### Section 3: Master Theorem 4.1 (`thm41_link_of_triple`) and Its Three Instantiations -/

/-- Upper clearing of `hatA Q d` and `hatB Q d` in `Delta19Frac K` under `psiDelta19`. -/
private theorem delta19_upper_clearing [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 4) (d : Fin 5) :
    let φ : InitRing K →ₐ[K] Delta19Frac K :=
      (IsScalarTower.toAlgHom K (Delta19Ring K) (Delta19Frac K)).comp (delta19InitHom pair)
    φ (hatA Q d) = (∏ m ∈ Finset.univ.erase d, φ (lowerA4 (polyFn Q) m)) *
        psiDelta19 Q pair d (n12A15 Q) ∧
      φ (hatB Q d) = (∏ m ∈ Finset.univ.erase d, φ (lowerA4 (polyFn Q) m)) *
        psiDelta19 Q pair d (n12B15 Q) := by
  intro φ
  let raw : Vertex 4 → Delta19Frac K := fun v ↦
    (v4LowIdx v).elim 0 (psiDelta19Coord Q pair d)
  have htop : raw top4V = 0 := by simp [raw, v4LowIdx_top4V]
  have hscale (v : Vertex 4) :
      φ (upperN4 (polyFn Q) 0 d v) = φ (upperD4 (polyFn Q) 1 d v) * raw v := by
    by_cases hv : v = top4V
    · subst hv
      have ht : ¬ weight (Fin.insertNth d true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth d true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [upperN4, upperD4, ht, raw, v4LowIdx_top4V]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp only [raw, v4LowIdx_v4Low, Option.elim_some]
      by_cases hr : r.val < 11
      · have hw : weight (Fin.insertNth d true (v4Low r) : Vertex 5) < 4 :=
          weight_insertNth_true_lt11 d ⟨r.val, hr⟩
        simp only [upperN4, upperD4, hw, ↓reduceDIte, ↓reduceIte, map_one, one_mul,
          psiDelta19Coord, hr, φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
          delta19InitHom, rename_X, dirDelta19Col]
      · let q : Fin 4 := ⟨r.val - 11, by omega⟩
        have hrq : r = ⟨q.val + 11, by omega⟩ := Fin.ext (by dsimp [q]; omega)
        rw [hrq, v4Low_lagW3]
        have hw : weight (Fin.insertNth d true (lagW3 q) : Vertex 5) = 4 :=
          weight_insertNth_true_lagW3 d q
        have hlt : ¬ (q.val + 11 < 11) := by omega
        have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
          Fin.ext (show q.val + 11 - 11 = q.val by omega)
        simp only [upperN4, upperD4, hw, show ¬ (4 : ℕ) < 4 by omega, ↓reduceDIte, ↓reduceIte,
          missCoord_insertNth_true_lagW3, map_neg, psiDelta19Coord, hlt, hsub]
        have hAne : algebraMap (Delta19Ring K) (Delta19Frac K)
            (delta19InitHom pair (lowerA4 (polyFn Q) (d.succAbove q))) ≠ 0 := by
          simpa only [map_zero] using (IsFractionRing.injective (Delta19Ring K) (Delta19Frac K)).ne
            (delta19_lowerA4_ne_zero hMA hA pair (d.succAbove q))
        simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        field_simp [hAne]
  obtain ⟨hcA, hcB⟩ := regular_upper_clearing hMA φ d raw htop hscale
  have hraw (P : MvPolynomial (Vertex 4) K) :
      (aeval (R := K)) raw P = psiDelta19 Q pair d (regPsi (0 : Vertex 4 → K) P) := by
    rw [psiDelta19, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f P)
    funext v
    simp only [raw, regG15, Pi.zero_apply, map_zero, add_zero]
    cases v4LowIdx v <;> simp
  rw [hraw] at hcA
  rw [hraw] at hcB
  exact ⟨hcA, hcB⟩

/-- **Master Theorem 4.1 (`thm41_link_of_triple`)**: given an adjacent pair `pair : Fin 4`, upper
face `d : Fin 5`, two companion lag indices `q1, q2` with private columns `j1, j2` reading the
same slot `r_slot` where `lowGrad ≠ 0`, and one generic injective lower face `q3` with private
column `j3` reading slot `r_gen` (of degree 1 in `Q`), leaving `omit_q` omitted, proves
`deltaMap pair (hatA Q d) ≠ 0 ∨ deltaMap pair (hatB Q d) ≠ 0`. -/
theorem thm41_link_of_triple [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 4) (d : Fin 5)
    (q1 q2 q3 omit_q : Fin 4) (j1 j2 j3 : Fin 19) (r_slot r_gen : Fin 15)
    (hdir_inj : Function.Injective (dirDelta19Col pair d))
    (hj_not_dir : ∀ r : Fin 11, dirDelta19Col pair d r ≠ j1 ∧
      dirDelta19Col pair d r ≠ j2 ∧ dirDelta19Col pair d r ≠ j3)
    (hq_omit : q1 ≠ omit_q ∧ q2 ≠ omit_q ∧ q3 ≠ omit_q ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3)
    (hq1_uniq : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q1) r = j1 ↔ r = r_slot)
    (hq1_not2 : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q1) r ≠ j2)
    (hq1_not3 : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q1) r ≠ j3)
    (hq2_uniq : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q2) r = j2 ↔ r = r_slot)
    (hq2_not3 : ∀ r : Fin 15, lowDelta19Col pair (d.succAbove q2) r ≠ j3)
    (hq3_inj : Function.Injective (lowDelta19Col pair (d.succAbove q3)))
    (hq3_col : lowDelta19Col pair (d.succAbove q3) r_gen = j3)
    (hgrad : -eval (splitProfX Q x) (pderiv (v4Low r_slot) Q) / eval x (allDegA Q) ≠ 0) :
    deltaMap pair (hatA Q d) ≠ 0 ∨ deltaMap pair (hatB Q d) ≠ 0 := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hI := hcan.irreducible
  have ht : Q.degreeOf top4V = 1 := h.hQ.degreeOf_eq_one top4V
  have hrgen : Q.degreeOf (v4Low r_gen) = 1 := h.hQ.degreeOf_eq_one (v4Low r_gen)
  -- Build the 14 rows (omitting `k := ⟨omit_q.val + 11, _⟩`) and 14 columns `(direct11, j1, j2, j3)`!
  let k : Fin 15 := ⟨omit_q.val + 11, by omega⟩
  let rows14 : Fin 14 → Fin 15 := fun i ↦
    if hi : i.val < 11 then ⟨i.val, by omega⟩
    else if i.val = 11 then ⟨q1.val + 11, by omega⟩
    else if i.val = 12 then ⟨q2.val + 11, by omega⟩
    else ⟨q3.val + 11, by omega⟩
  let cols14 : Fin 14 → Fin 19 := fun i ↦
    if hi : i.val < 11 then dirDelta19Col pair d ⟨i.val, hi⟩
    else if i.val = 11 then j1
    else if i.val = 12 then j2
    else j3
  have hd1 : fracDeriv j1 (psiDelta19Coord Q pair d ⟨q1.val + 11, by omega⟩) ≠ 0 :=
    fracDeriv_psiLag_ne_zero_of_unique hMA hA pair d q1 j1 r_slot hq1_uniq
      (by rwa [lowGrad_layB_eq hMA h.hΔ hα hA])
  have hd2 : fracDeriv j2 (psiDelta19Coord Q pair d ⟨q2.val + 11, by omega⟩) ≠ 0 :=
    fracDeriv_psiLag_ne_zero_of_unique hMA hA pair d q2 j2 r_slot hq2_uniq
      (by rwa [lowGrad_layB_eq hMA h.hΔ hα hA])
  have hd3 : fracDeriv j3 (psiDelta19Coord Q pair d ⟨q3.val + 11, by omega⟩) ≠ 0 :=
    fracDeriv_psiLag_ne_zero_of_injective hMA hI ht hA pair d q3 j3 r_gen hrgen hq3_inj hq3_col
  have hd12 : fracDeriv j2 (psiDelta19Coord Q pair d ⟨q1.val + 11, by omega⟩) = 0 :=
    fracDeriv_psiLag_eq_zero_of_notMem hMA hA pair d q1 j2 hq1_not2
  have hd13 : fracDeriv j3 (psiDelta19Coord Q pair d ⟨q1.val + 11, by omega⟩) = 0 :=
    fracDeriv_psiLag_eq_zero_of_notMem hMA hA pair d q1 j3 hq1_not3
  have hd23 : fracDeriv j3 (psiDelta19Coord Q pair d ⟨q2.val + 11, by omega⟩) = 0 :=
    fracDeriv_psiLag_eq_zero_of_notMem hMA hA pair d q2 j3 hq2_not3
  -- 14×14 lower-triangular Jacobian matrix `J`
  let J : Matrix (Fin 14) (Fin 14) (Delta19Frac K) :=
    Matrix.of fun i j ↦ fracDeriv (cols14 j) (psiDelta19Coord Q pair d (rows14 i))
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    by_cases hi : i.val < 11
    · have hrow : psiDelta19Coord Q pair d (rows14 i) =
          algebraMap (Delta19Ring K) (Delta19Frac K) (X (dirDelta19Col pair d ⟨i.val, hi⟩)) := by
        simp [rows14, psiDelta19Coord, hi]
      have hne : cols14 j ≠ dirDelta19Col pair d ⟨i.val, hi⟩ := by
        dsimp only [cols14]
        split_ifs with hj hj11 hj12
        · exact hdir_inj.ne (fun heq ↦ ne_of_gt hlt (Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) heq)))
        · exact (hj_not_dir ⟨i.val, hi⟩).1.symm
        · exact (hj_not_dir ⟨i.val, hi⟩).2.1.symm
        · exact (hj_not_dir ⟨i.val, hi⟩).2.2.symm
      simp [J, Matrix.of_apply, hrow, fracDeriv_X_19, hne]
    · have hi_cases : i.val = 11 ∨ i.val = 12 := by have := j.isLt; have := hlt; omega
      rcases hi_cases with hi11 | hi12
      · have hj_cases : j.val = 12 ∨ j.val = 13 := by have := j.isLt; have := hlt; omega
        rcases hj_cases with hj12 | hj13
        · simpa [J, Matrix.of_apply, rows14, cols14, hi11, hj12] using hd12
        · simpa [J, Matrix.of_apply, rows14, cols14, hi11, hj13] using hd13
      · have hj13 : j.val = 13 := by have := j.isLt; have := hlt; omega
        simpa [J, Matrix.of_apply, rows14, cols14, hi12, hj13] using hd23
  have hdet_ne : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : i.val < 11
    · have hrow : psiDelta19Coord Q pair d (rows14 i) =
          algebraMap (Delta19Ring K) (Delta19Frac K) (X (dirDelta19Col pair d ⟨i.val, hi⟩)) := by
        simp [rows14, psiDelta19Coord, hi]
      have hcol : cols14 i = dirDelta19Col pair d ⟨i.val, hi⟩ := by simp [cols14, hi]
      simp [J, Matrix.of_apply, hrow, hcol, fracDeriv_X_19]
    · have hic : i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by have := i.isLt; omega
      rcases hic with h11 | h12 | h13
      · simpa [J, Matrix.of_apply, rows14, cols14, h11] using hd1
      · simpa [J, Matrix.of_apply, rows14, cols14, h12] using hd2
      · simpa [J, Matrix.of_apply, rows14, cols14, h13] using hd3
  -- Coprime multiaffine elimination of `X k` from `(n12A15 Q, n12B15 Q)`!
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz; have he := (eval_layB_A_B hMA x (0 : Fin 5)).1; rw [hz, map_zero] at he; exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  have hA15_ne : n12A15 Q ≠ 0 := fun hz ↦ hp (by
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rwa [n12A15, regIota_regPsi _ hdA, map_zero] at he)
  have hcop15 : IsRelPrime (n12A15 Q) (n12B15 Q) :=
    isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)
  have hAma15 (v : Fin 15) : (n12A15 Q).degreeOf v ≤ 1 := by
    have h1 := degreeOf_regPsi_le (0 : Vertex 4 → K) hdA v
    exact h1.trans ((degreeOf_pderiv_le_t41 _ _).trans (hMA _))
  have hBma15 (v : Fin 15) : (n12B15 Q).degreeOf v ≤ 1 := by
    have h1 := degreeOf_regPsi_le (0 : Vertex 4 → K) hdB v
    exact h1.trans ((GlobalO1Branch2.degreeOf_killVarBT_le top4V (v4Low v) Q).trans (hMA _))
  -- Eliminate `X k` directly in `K[Fin 15]`
  have hR_exists : ∃ (R' : MvPolynomial (Fin 14) K) (u v : MvPolynomial (Fin 15) K),
      R' ≠ 0 ∧ rename rows14 R' = u * n12A15 Q + v * n12B15 Q := by
    have hrows_inj : Function.Injective rows14 := by
      intro a b hab
      have hval : (rows14 a).val = (rows14 b).val := congrArg Fin.val hab
      dsimp only [rows14] at hval
      split_ifs at hval with ha hb hb11 hb12 ha11 ha12 <;> simp only at hval
      · exact Fin.ext hval
      · omega
      · omega
      · omega
      · omega
      · exact Fin.ext (by omega)
      · exact (hq_omit.2.2.2.1 (Fin.ext (by omega))).elim
      · exact (hq_omit.2.2.2.2.1 (Fin.ext (by omega))).elim
      · omega
      · exact (hq_omit.2.2.2.1 (Fin.ext (by omega)).symm).elim
      · exact Fin.ext (by omega)
      · exact (hq_omit.2.2.2.2.2 (Fin.ext (by omega))).elim
      · omega
      · exact (hq_omit.2.2.2.2.1 (Fin.ext (by omega)).symm).elim
      · exact (hq_omit.2.2.2.2.2 (Fin.ext (by omega)).symm).elim
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    have hrows_range : ∀ w : Fin 15, w ≠ k → w ∈ Set.range rows14 := by
      intro w hw
      by_cases hw11 : w.val < 11
      · exact ⟨⟨w.val, by omega⟩, by simp [rows14, hw11]⟩
      · let qw : Fin 4 := ⟨w.val - 11, by omega⟩
        have hne_o : qw ≠ omit_q := fun heq ↦ hw (Fin.ext (by
          have hv : w.val - 11 = omit_q.val := congrArg Fin.val heq
          change w.val = omit_q.val + 11
          omega))
        have hq_ex : qw = q1 ∨ qw = q2 ∨ qw = q3 := by
          by_contra hnone; push Not at hnone
          have hcard : ({q1, q2, q3, omit_q} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hq_omit.2.2.1]
            · simp [hq_omit.2.1, hq_omit.2.2.2.2.2]
            · simp [hq_omit.1, hq_omit.2.2.2.1, hq_omit.2.2.2.2.1]
          have hall : ({q1, q2, q3, omit_q} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hcard)
          have hmem : qw ∈ ({q1, q2, q3, omit_q} : Finset (Fin 4)) := hall ▸ Finset.mem_univ qw
          simp [hnone.1, hnone.2.1, hnone.2.2, hne_o] at hmem
        rcases hq_ex with hq1 | hq2 | hq3
        · refine ⟨⟨11, by omega⟩, Fin.ext ?_⟩
          have hv : w.val - 11 = q1.val := congrArg Fin.val hq1
          simp only [rows14, show ¬ (11 < 11) by omega, ↓reduceDIte, ↓reduceIte]; omega
        · refine ⟨⟨12, by omega⟩, Fin.ext ?_⟩
          have hv : w.val - 11 = q2.val := congrArg Fin.val hq2
          simp only [rows14, show ¬ (12 < 11) by omega, show (12 : ℕ) ≠ 11 by omega, ↓reduceDIte, ↓reduceIte]; omega
        · refine ⟨⟨13, by omega⟩, Fin.ext ?_⟩
          have hv : w.val - 11 = q3.val := congrArg Fin.val hq3
          simp only [rows14, show ¬ (13 < 11) by omega, show (13 : ℕ) ≠ 11 by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceDIte, ↓reduceIte]; omega
    have to_rows14 {P : MvPolynomial (Fin 15) K} (hP : P.degreeOf k = 0) :
        ∃ R' : MvPolynomial (Fin 14) K, rename rows14 R' = P :=
      exists_rename_eq_of_vars_subset_range P rows14 hrows_inj fun w hw ↦
        hrows_range w (fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hw) (he ▸ hP))
    by_cases hA0 : (n12A15 Q).degreeOf k = 0
    · obtain ⟨R', hR'⟩ := to_rows14 hA0
      exact ⟨R', 1, 0, fun hz ↦ hA15_ne (by rw [← hR', hz, map_zero]), by rw [hR']; ring⟩
    · by_cases hB0 : (n12B15 Q).degreeOf k = 0
      · by_cases hBne : n12B15 Q = 0
        · exfalso
          have hunit : IsUnit (n12A15 Q) := isRelPrime_zero_right.mp (hBne ▸ hcop15)
          have hdeg0 : (n12A15 Q).degreeOf k = 0 := by
            obtain ⟨g, hg⟩ := hunit.exists_right_inv
            have hgne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
            have h1 := congrArg (MvPolynomial.degreeOf k) hg
            rw [degreeOf_mul_eq hA15_ne hgne, degreeOf_one] at h1
            omega
          exact hA0 hdeg0
        · obtain ⟨R', hR'⟩ := to_rows14 hB0
          exact ⟨R', 0, 1, fun hz ↦ hBne (by rw [← hR', hz, map_zero]), by rw [hR']; ring⟩
      · set a0 := killVarBT k (n12A15 Q)
        set a1 := pderiv k (n12A15 Q)
        set b0 := killVarBT k (n12B15 Q)
        set b1 := pderiv k (n12B15 Q)
        have hAsplit : n12A15 Q = a0 + X k * a1 := eq_killVarBT_add_X_mul_pderiv (hAma15 k)
        have hBsplit : n12B15 Q = b0 + X k * b1 := eq_killVarBT_add_X_mul_pderiv (hBma15 k)
        set R : MvPolynomial (Fin 15) K := b1 * n12A15 Q - a1 * n12B15 Q
        have hReq : R = b1 * a0 - a1 * b0 := by dsimp [R]; linear_combination b1 * hAsplit - a1 * hBsplit
        have hRdeg : R.degreeOf k = 0 := by
          rw [hReq]
          have ha0 : a0.degreeOf k = 0 := degreeOf_killVarBT_self k _
          have hb0 : b0.degreeOf k = 0 := degreeOf_killVarBT_self k _
          have ha1 : a1.degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt (hAma15 k)
          have hb1 : b1.degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt (hBma15 k)
          exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
            ((degreeOf_mul_le _ _ _).trans (by omega))
            ((degreeOf_mul_le _ _ _).trans (by omega))))
        have hRne : R ≠ 0 := by
          intro hR0
          have heq : b1 * n12A15 Q = a1 * n12B15 Q := sub_eq_zero.mp hR0
          have hdvd_a1 : n12A15 Q ∣ a1 := hcop15.dvd_of_dvd_mul_right ⟨b1, by rw [← heq, mul_comm]⟩
          have ha1_ne : a1 ≠ 0 := fun hz ↦ hA0 (by
            have hAk : n12A15 Q = a0 := by rw [hAsplit, hz, mul_zero, add_zero]
            rw [hAk]; exact degreeOf_killVarBT_self k _)
          obtain ⟨q, hq⟩ := hdvd_a1
          have hqne : q ≠ 0 := fun hz ↦ ha1_ne (by rw [hq, hz, mul_zero])
          have hdeg := degreeOf_pderiv_self_eq_zero_bt (hAma15 k)
          change a1.degreeOf k = 0 at hdeg
          rw [hq, degreeOf_mul_eq hA15_ne hqne] at hdeg
          omega
        obtain ⟨R', hR'⟩ := to_rows14 hRdeg
        exact ⟨R', b1, -a1, fun hz ↦ hRne (by rw [← hR', hz, map_zero]), by rw [hR']; dsimp [R]; ring⟩
  -- Suppose BOTH `deltaMap pair (hatA Q d) = 0` and `deltaMap pair (hatB Q d) = 0`
  by_contra hboth
  push Not at hboth
  obtain ⟨hAd0, hBd0⟩ := hboth
  obtain ⟨hcA, hcB⟩ := delta19_upper_clearing hMA hA pair d
  let φ : InitRing K →ₐ[K] Delta19Frac K :=
    (IsScalarTower.toAlgHom K (Delta19Ring K) (Delta19Frac K)).comp (delta19InitHom pair)
  have hprod_ne : (∏ m ∈ Finset.univ.erase d, φ (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
      simpa only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_zero] using
        (IsFractionRing.injective (Delta19Ring K) (Delta19Frac K)).ne
          (delta19_lowerA4_ne_zero hMA hA pair m)
  have hφA0 : φ (hatA Q d) = 0 := by
    simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [← AlgHom.congr_fun (delta19InitHom_comp_deltaMap pair), AlgHom.comp_apply, hAd0, map_zero, map_zero]
  have hφB0 : φ (hatB Q d) = 0 := by
    simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [← AlgHom.congr_fun (delta19InitHom_comp_deltaMap pair), AlgHom.comp_apply, hBd0, map_zero, map_zero]
  have hpsiA0 : psiDelta19 Q pair d (n12A15 Q) = 0 :=
    (mul_eq_zero.mp (hcA.symm.trans hφA0)).resolve_left hprod_ne
  have hpsiB0 : psiDelta19 Q pair d (n12B15 Q) = 0 :=
    (mul_eq_zero.mp (hcB.symm.trans hφB0)).resolve_left hprod_ne
  obtain ⟨R', u, v, hR'ne, hR'eq⟩ := hR_exists
  have hR'0 : aeval (fun i : Fin 14 ↦ psiDelta19Coord Q pair d (rows14 i)) R' = 0 := by
    have h1 := congrArg (psiDelta19 Q pair d) hR'eq
    rw [map_add, map_mul, map_mul, hpsiA0, hpsiB0, mul_zero, mul_zero, add_zero,
      psiDelta19, aeval_rename] at h1
    exact h1
  exact hR'ne (algIndep_of_jacobian_det_ne_zero _ cols14 hdet_ne R' hR'0)

/-- **Astra Theorem 4.1 (Row `01`)**: `c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ a₀ ≠ 0` implies `LINK(01)`. -/
theorem thm41_link01 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hne : normC Q x 2 ≠ 0 ∨ normC Q x 3 ≠ 0 ∨ normA Q x 0 ≠ 0) :
    deltaMap 0 (hatA Q 0) ≠ 0 ∨ deltaMap 0 (hatB Q 0) ≠ 0 := by
  rcases hne with hc2 | hc3 | ha0
  · exact thm41_link_of_triple h hα hA 0 0 1 2 0 3 3 2 18 3 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show v4Low (3 : Fin 15) = singV 2 by decide]; exact hc2)
  · exact thm41_link_of_triple h hα hA 0 0 2 3 0 1 4 3 18 4 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show v4Low (4 : Fin 15) = singV 3 by decide]; exact hc3)
  · exact thm41_link_of_triple h hα hA 0 0 1 2 0 3 11 10 18 5 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show v4Low (5 : Fin 15) = w2V 0 by decide]; exact ha0)

/-- **Astra Theorem 4.1 (Row `12`)**: `c₃ ≠ 0 ∨ a₃ ≠ 0` implies `LINK(12)`. -/
theorem thm41_link12 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hne : normC Q x 3 ≠ 0 ∨ normA Q x 3 ≠ 0) :
    deltaMap 1 (hatA Q 1) ≠ 0 ∨ deltaMap 1 (hatB Q 1) ≠ 0 := by
  rcases hne with hc3 | ha3
  · exact thm41_link_of_triple h hα hA 1 1 2 3 1 0 4 3 15 4 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show v4Low (4 : Fin 15) = singV 3 by decide]; exact hc3)
  · exact thm41_link_of_triple h hα hA 1 1 2 3 1 0 7 6 15 8 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [show v4Low (8 : Fin 15) = w2V 3 by decide]; exact ha3)

/-- **Astra Theorem 4.1 (Row `23`)**: `a₃ ≠ 0` implies `LINK(23)`. -/
theorem thm41_link23 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (ha3 : normA Q x 3 ≠ 0) :
    deltaMap 2 (hatA Q 2) ≠ 0 ∨ deltaMap 2 (hatB Q 2) ≠ 0 :=
  thm41_link_of_triple h hα hA 2 2 0 1 2 3 9 7 13 8 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [show v4Low (8 : Fin 15) = w2V 3 by decide]; exact ha3)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE
