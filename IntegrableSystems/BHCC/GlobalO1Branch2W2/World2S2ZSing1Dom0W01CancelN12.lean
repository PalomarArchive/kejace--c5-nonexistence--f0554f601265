/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Minors
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Loc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapComponents
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapHeight
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# `O1SingCell1` (`Dom = ∅`, `w01` & `cancel`): 1-Step Face-1 Local Chart & Reduced Theorem N12

For any `Sing {1}` candidate (`W₃ = {1}`, `W₁ = 0`, `W₂ ⊆ {w₀₁, w₀₂}`, `p = a₀₁ ≠ 0`, `q = a₀₂`
arbitrary, `g = g₁ ≠ 0` — covering BOTH `Sing1DomEmptyW01` and `Sing1DomEmptyCancel` uniformly),
this module establishes the fixed-`x` reduced-slice localization and N12 machinery on `𝒟₀ → 𝒢₀`:

1. **Section 1 — Fixed-`x` `Fam₀`/`𝒢₀`/`𝒟₀` Polynomial & Rational Maps:**
   `lowA7 Q x`, `lowB7 Q x`, `upA7 Q x`, `upB7 Q x`, `d0InitHom x`, `d0UpCoord Q x c`,
   `d0_rat_cross`, and exact base-point gradient `eval_uLow_low_grad`.
2. **Section 2 — 1-Step Diagonal Face-1 Local Chart (`d0ChartEquiv : D0SrcLoc Q x ≃ₐ[K] D0TgtLoc Q x`):**
   Single-step `Localization.Away` isomorphism inverting the three diagonal private Möbius solves
   `(y₀₃₄, y₀₂₄, y₀₂₃)` simultaneously, yielding `d0_factor_of_nondead` for every non-dead face.
3. **Section 3 — Reduced Theorem N12 (`d0_n12_g2_unit_of_nondead`):**
   Proves `d0SrcAtBase g₂ ≠ 0` (non-dead face 2 must be usable) via the 8-variable swap locus `Δ₁₂`,
   height-2 prime `d0DiagPrime`, 3-variable reduced fraction `R_F / S_F`, 1-step carrier domain `E₁`,
   `same_prime_of_coprime_of_height_two`, height-1 lower prime `P_low` on `L₃`, and
   `normal_parallel_of_common_height_one_prime` against `det [[q, g], [p + q, g]] = -p g ≠ 0`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open UnitLinks

/-! ## Section 1. Fixed-`x` `Fam₀`/`𝒢₀`/`𝒟₀` Polynomial & Rational Maps -/

section D0SliceSetup

variable {K : Type*} [Field K]

/-- Lookup index `j : Fin 11` for `w : InitialVertex 4` inside `d0Src`. -/
def d0SrcIdx (w : InitialVertex 4) : Option (Fin 11) :=
  (List.finRange 11).find? fun j ↦ d0Src j == w

/-- Lookup index `i : Fin 7` for `u : NonTop4` inside `fam0Free`. -/
def fam0FreeIdx (u : NonTop4) : Option (Fin 7) :=
  (List.finRange 7).find? fun i ↦ fam0Free i == u

theorem d0SrcIdx_d0Src : ∀ j : Fin 11, d0SrcIdx (d0Src j) = some j := by decide

theorem d0SrcIdx_eq_some_iff : ∀ (w : InitialVertex 4) (j : Fin 11),
    d0SrcIdx w = some j ↔ d0Src j = w := by decide

theorem d0SrcIdx_eq_none_iff : ∀ w : InitialVertex 4,
    d0SrcIdx w = none ↔ w.1 0 = false := by decide

theorem fam0FreeIdx_fam0Free : ∀ i : Fin 7, fam0FreeIdx (fam0Free i) = some i := by decide

theorem fam0FreeIdx_eq_some_iff : ∀ (u : NonTop4) (i : Fin 7),
    fam0FreeIdx u = some i ↔ fam0Free i = u := by decide

theorem fam0FreeIdx_eq_none_iff : ∀ u : NonTop4,
    fam0FreeIdx u = none ↔ u.1 0 = false := by decide

theorem fam0Free_val_eq :
    (fam0Free 0).1 = singV 0 ∧ (fam0Free 1).1 = w2V 5 ∧ (fam0Free 2).1 = w2V 4 ∧
    (fam0Free 3).1 = w2V 3 ∧ (fam0Free 4).1 = lagW3 1 ∧ (fam0Free 5).1 = lagW3 2 ∧
    (fam0Free 6).1 = lagW3 3 := by decide

/-- Layered base point in `Fin 11 → K` (coordinates of `d0Src` at `baseInit x`). -/
def d0BasePt (x : Fin 4 → K) : Fin 11 → K :=
  fun j ↦ baseInit x (d0Src j)

/-- Layered base point in the lower `Fam₀` fiber `Fin 7 → K`. -/
def uLow (x : Fin 4 → K) : Fin 7 → K :=
  fun i ↦ wLowNonTop (x 0) (x 1) (x 2) (x 3) (fam0Free i)

/-- Layered base point in the upper `𝒢₀` fiber `Fin 7 → K`. -/
def uUp (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 7 → K :=
  fun i ↦ upperPoint Q x (fam0Free i).1

/-- Polynomial substitution `InitialVertex 4 → MvPolynomial (Fin 11) K` for `𝒟₀` at fixed `x`. -/
def d0InitMap (x : Fin 4 → K) (w : InitialVertex 4) : MvPolynomial (Fin 11) K :=
  match d0SrcIdx w with
  | some j => X j
  | none => C (baseInit x w)

/-- Algebra hom `InitRing K →ₐ[K] MvPolynomial (Fin 11) K` restricting to `𝒟₀` at fixed `x`. -/
def d0InitHom (x : Fin 4 → K) : InitRing K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (d0InitMap x)

/-- Substitution `NonTop4 → MvPolynomial (Fin 7) K` for the lower `Fam₀` fiber at fixed `x`. -/
def lowFam0Map (x : Fin 4 → K) (u : NonTop4) : MvPolynomial (Fin 7) K :=
  match fam0FreeIdx u with
  | some i => X i
  | none => C (wLowNonTop (x 0) (x 1) (x 2) (x 3) u)

/-- Substitution `NonTop4 → MvPolynomial (Fin 7) K` for the upper `𝒢₀` fiber at fixed `x`. -/
def upFam0Map (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : NonTop4) :
    MvPolynomial (Fin 7) K :=
  match fam0FreeIdx u with
  | some i => X i
  | none => C (upperPoint Q x u.1)

/-- Lower `Fam₀` fiber slope `A_low(v)` in `MvPolynomial (Fin 7) K`. -/
def lowA7 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 7) K :=
  aeval (lowFam0Map x) (topASub Q)

/-- Lower `Fam₀` fiber constant term `B_low(v)` in `MvPolynomial (Fin 7) K`. -/
def lowB7 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 7) K :=
  aeval (lowFam0Map x) (topBSub Q)

/-- Upper `𝒢₀` fiber slope `A_up(v)` in `MvPolynomial (Fin 7) K`. -/
def upA7 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 7) K :=
  aeval (upFam0Map Q x) (topASub Q)

/-- Upper `𝒢₀` fiber constant term `B_up(v)` in `MvPolynomial (Fin 7) K`. -/
def upB7 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 7) K :=
  aeval (upFam0Map Q x) (topBSub Q)

/-- Helper: `eval g (aeval f P) = eval (fun u ↦ eval g (f u)) P`. -/
theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K) (P : MvPolynomial σ K) :
    eval g (aeval f P) = eval (fun u ↦ eval g (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- Helper: `eval₂` across an `AlgHom` commutes with `aeval`. -/
theorem map_aeval_eq {R S σ : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (f : σ → R) (P : MvPolynomial σ K) :
    φ (aeval f P) = aeval (fun i ↦ φ (f i)) P := by
  change (φ.comp (aeval f)) P = aeval (fun i ↦ φ (f i)) P
  rw [comp_aeval]

/-- Helper: `aeval` depends only on variables in `P.vars`. -/
theorem aeval_congr_vars {R σ : Type*} [DecidableEq σ] [CommRing R] [Algebra K R]
    {f g : σ → R} {P : MvPolynomial σ K} (h : ∀ i ∈ P.vars, f i = g i) :
    aeval f P = aeval g P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  dsimp only
  rw [h i ((mem_vars_iff_mem_support i).mpr ⟨s, hs, hi⟩)]

/-- Helper: `regularInv hu` is itself a unit. -/
theorem isUnit_regularInv {R : Type*} [CommRing R] {a : R} (hu : IsUnit a) :
    IsUnit (regularInv hu) :=
  isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact mul_regularInv hu⟩

/-- Helper: degree bound under a coordinate-specializing map `NonTop4 → MvPolynomial (Fin 7) K`. -/
theorem degreeOf_aeval_fam0_le {f : NonTop4 → MvPolynomial (Fin 7) K} {i : Fin 7}
    (hf_i : f (fam0Free i) = X i)
    (hf_ne : ∀ u : NonTop4, u ≠ fam0Free i → (f u).degreeOf i = 0)
    (P : MvPolynomial NonTop4 K) :
    (aeval f P).degreeOf i ≤ P.degreeOf (fam0Free i) := by
  classical
  have hprod0 : ∀ (s : NonTop4 →₀ ℕ) (t : Finset NonTop4), fam0Free i ∉ t →
      (∏ x ∈ t, f x ^ s x).degreeOf i = 0 := by
    intro s t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert v t' hv ih' =>
      intro hnot
      rw [Finset.prod_insert hv]
      have hvne : v ≠ fam0Free i := fun h ↦ hnot (h ▸ Finset.mem_insert_self v t')
      have ht'0 : (∏ x ∈ t', f x ^ s x).degreeOf i = 0 :=
        ih' (fun hm ↦ hnot (Finset.mem_insert_of_mem hm))
      have hv0 : (f v ^ s v).degreeOf i = 0 := by
        have h1 := (MvPolynomial.degreeOf_pow_le i (f v) (s v)).trans (by rw [hf_ne v hvne, mul_zero])
        omega
      have hle := (MvPolynomial.degreeOf_mul_le i (f v ^ s v) _).trans
        (add_le_add (le_of_eq hv0) (le_of_eq ht'0))
      omega
  have hprod_deg (s : NonTop4 →₀ ℕ) :
      (s.prod fun u e ↦ f u ^ e).degreeOf i ≤ s (fam0Free i) := by
    rw [Finsupp.prod]
    by_cases hmem : fam0Free i ∈ s.support
    · rw [← Finset.mul_prod_erase s.support _ hmem]
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have hpow : (f (fam0Free i) ^ s (fam0Free i)).degreeOf i ≤ s (fam0Free i) := by
        rw [hf_i]
        have h1 := MvPolynomial.degreeOf_pow_le i (X i : MvPolynomial (Fin 7) K) (s (fam0Free i))
        rw [MvPolynomial.degreeOf_X, ite_eq_left rfl, mul_one] at h1
        exact h1
      have her := hprod0 s (s.support.erase (fam0Free i)) (Finset.notMem_erase _ _)
      omega
    · rw [hprod0 s s.support hmem]; exact Nat.zero_le _
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le i P.support _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial]
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  have hC : (algebraMap K (MvPolynomial (Fin 7) K) (P.coeff s)).degreeOf i = 0 := by
    rw [MvPolynomial.algebraMap_eq]; simp
  rw [hC, zero_add]
  exact (hprod_deg s).trans (MvPolynomial.le_degreeOf_of_mem_support (fam0Free i) hs)

theorem degreeOf_lowA7_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7) : (lowA7 Q x).degreeOf i ≤ 1 := by
  refine (degreeOf_aeval_fam0_le (by simp [lowFam0Map, fam0FreeIdx_fam0Free]) (fun u hu ↦ ?_) _).trans
    (degreeOf_topASub_le_one hMA (fam0Free i))
  dsimp only [lowFam0Map]
  cases h : fam0FreeIdx u with
  | none => simp
  | some j =>
    have hj := (fam0FreeIdx_eq_some_iff u j).mp h
    have hji : j ≠ i := fun heq ↦ hu (heq ▸ hj.symm)
    simp [MvPolynomial.degreeOf_X, Ne.symm hji]

theorem degreeOf_lowB7_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7) : (lowB7 Q x).degreeOf i ≤ 1 := by
  refine (degreeOf_aeval_fam0_le (by simp [lowFam0Map, fam0FreeIdx_fam0Free]) (fun u hu ↦ ?_) _).trans
    (degreeOf_topBSub_le_one hMA (fam0Free i))
  dsimp only [lowFam0Map]
  cases h : fam0FreeIdx u with
  | none => simp
  | some j =>
    have hj := (fam0FreeIdx_eq_some_iff u j).mp h
    have hji : j ≠ i := fun heq ↦ hu (heq ▸ hj.symm)
    simp [MvPolynomial.degreeOf_X, Ne.symm hji]

theorem degreeOf_upA7_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7) : (upA7 Q x).degreeOf i ≤ 1 := by
  refine (degreeOf_aeval_fam0_le (by simp [upFam0Map, fam0FreeIdx_fam0Free]) (fun u hu ↦ ?_) _).trans
    (degreeOf_topASub_le_one hMA (fam0Free i))
  dsimp only [upFam0Map]
  cases h : fam0FreeIdx u with
  | none => simp
  | some j =>
    have hj := (fam0FreeIdx_eq_some_iff u j).mp h
    have hji : j ≠ i := fun heq ↦ hu (heq ▸ hj.symm)
    simp [MvPolynomial.degreeOf_X, Ne.symm hji]

theorem degreeOf_upB7_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7) : (upB7 Q x).degreeOf i ≤ 1 := by
  refine (degreeOf_aeval_fam0_le (by simp [upFam0Map, fam0FreeIdx_fam0Free]) (fun u hu ↦ ?_) _).trans
    (degreeOf_topBSub_le_one hMA (fam0Free i))
  dsimp only [upFam0Map]
  cases h : fam0FreeIdx u with
  | none => simp
  | some j =>
    have hj := (fam0FreeIdx_eq_some_iff u j).mp h
    have hji : j ≠ i := fun heq ↦ hu (heq ▸ hj.symm)
    simp [MvPolynomial.degreeOf_X, Ne.symm hji]

/-- Evaluating `d0InitHom x P` at `d0BasePt x` equals `eval (baseInit x) P`. -/
theorem eval_d0BasePt_d0InitHom (x : Fin 4 → K) (P : InitRing K) :
    eval (d0BasePt x) (d0InitHom x P) = eval (baseInit x) P := by
  rw [d0InitHom, eval_aeval_eq]
  apply congrArg (fun f ↦ eval f P); funext w
  dsimp only [d0InitMap]
  cases hw : d0SrcIdx w with
  | none => simp
  | some j =>
    have hj := (d0SrcIdx_eq_some_iff w j).mp hw
    simp [d0BasePt, hj]

private theorem lowerInitSub_succ_bit0_false : ∀ (m : Fin 4) (u : NonTop4),
    u.1 0 = false → (lowerInitSub m.succ u).1 0 = false ∧
      Cube.weight (lowerInitSub m.succ u).1 = Cube.weight u.1 := by decide

private theorem lowerInitSub_zero_bit0_false : ∀ u : NonTop4,
    (lowerInitSub 0 u).1 0 = false ∧ Cube.weight (lowerInitSub 0 u).1 = Cube.weight u.1 := by decide

private theorem baseInit_eq_wLow_of_weight (x : Fin 4 → K) (w : InitialVertex 4) (u : NonTop4)
    (hwt : Cube.weight w.1 = Cube.weight u.1) :
    baseInit x w = wLowNonTop (x 0) (x 1) (x 2) (x 3) u := by
  simp only [baseInit, layB, w3PerturbInit, wLowNonTop, wLowCollapse, hwt]
  have hlt : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
  by_cases h0 : Cube.weight u.1 = 0
  · simp [h0]
  · by_cases h1 : Cube.weight u.1 = 1
    · simp [h1]
    · by_cases h2 : Cube.weight u.1 = 2
      · simp [h2]
      · have h3 : Cube.weight u.1 = 3 := by omega
        simp [h3]

theorem uLow_eq_d0BasePt_lowVarIdx (x : Fin 4 → K) (m : Fin 4) (i : Fin 7) :
    d0BasePt x (lowVarIdx m i) = uLow x i := by
  simp only [d0BasePt, uLow, ← lowerInitSub_fam0Free_eq m i]
  apply baseInit_eq_wLow_of_weight
  revert m i; decide

theorem d0InitMap_lowerInitSub_succ (x : Fin 4 → K) (m : Fin 4) (u : NonTop4) :
    d0InitMap x (lowerInitSub m.succ u) = rename (lowVarIdx m) (lowFam0Map x u) := by
  dsimp only [lowFam0Map]
  cases hu : fam0FreeIdx u with
  | some i =>
    have hi : fam0Free i = u := (fam0FreeIdx_eq_some_iff u i).mp hu
    subst hi
    rw [lowerInitSub_fam0Free_eq m i, d0InitMap, d0SrcIdx_d0Src, rename_X]
  | none =>
    have h0 : u.1 0 = false := (fam0FreeIdx_eq_none_iff u).mp hu
    obtain ⟨hb, hwt⟩ := lowerInitSub_succ_bit0_false m u h0
    rw [d0InitMap, (d0SrcIdx_eq_none_iff _).mpr hb, rename_C]
    exact congrArg C (baseInit_eq_wLow_of_weight x _ u hwt)

/-- Pulling `lowerA4 m.succ` back to `𝒟₀` gives `rename (lowVarIdx m) (lowA7 Q x)`. -/
theorem d0InitHom_lowerA4_succ [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (m : Fin 4) :
    d0InitHom x (lowerA4 (polyFn Q) m.succ) = rename (lowVarIdx m) (lowA7 Q x) := by
  rw [lowerA4_eq_aeval hMA, d0InitHom, lowA7]
  change aeval (d0InitMap x) (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have h1 : rename (lowVarIdx m) (aeval (lowFam0Map x) (topASub Q)) =
      aeval (fun u : NonTop4 ↦ rename (lowVarIdx m) (lowFam0Map x u)) (topASub Q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
  rw [h1]
  have htopA : topASub Q = aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, hv⟩) (pderiv top4V Q) := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_topASub_eq_eval_pderiv, eval_aeval_eq]
    apply congrArg (fun f ↦ eval f (pderiv top4V Q)); funext v
    unfold extTop4; split_ifs with hv <;> simp
  rw [htopA, ← AlgHom.comp_apply, comp_aeval]
  change (aeval (R := K)) _ (pderiv top4V Q) = (aeval (R := K)) _ (pderiv top4V Q)
  apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hwt : weight (Fin.insertNth m.succ false top4V : Vertex 5) = 4 :=
      (show ∀ m : Fin 4, weight (Fin.insertNth m.succ false top4V : Vertex 5) = 4 by decide) m
    simp [lowerVec4, hwt]
  · have hlt : weight (Fin.insertNth m.succ false v : Vertex 5) < 4 := by
      have hvlt : weight v < 4 := (show ∀ u : NonTop4, weight u.1 < 4 by decide) ⟨v, hv⟩
      have hweq : weight (Fin.insertNth m.succ false v : Vertex 5) = weight v :=
        (show ∀ (m : Fin 4) (v : Vertex 4), weight (Fin.insertNth m.succ false v : Vertex 5) = weight v by decide) m v
      omega
    simp only [lowerVec4, hlt, ↓reduceDIte, hv, aeval_X]
    exact d0InitMap_lowerInitSub_succ x m ⟨v, hv⟩

/-- Pulling `lowerB4 m.succ` back to `𝒟₀` gives `rename (lowVarIdx m) (lowB7 Q x)`. -/
theorem d0InitHom_lowerB4_succ [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (m : Fin 4) :
    d0InitHom x (lowerB4 (polyFn Q) m.succ) = rename (lowVarIdx m) (lowB7 Q x) := by
  rw [lowerB4_eq_aeval hMA, d0InitHom, lowB7]
  change aeval (d0InitMap x) (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have h1 : rename (lowVarIdx m) (aeval (lowFam0Map x) (topBSub Q)) =
      aeval (fun u : NonTop4 ↦ rename (lowVarIdx m) (lowFam0Map x u)) (topBSub Q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
  rw [h1]
  have htopB : topBSub Q = aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, hv⟩) (killVarBT top4V Q) := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_topBSub_eq_eval_killVarBT, eval_aeval_eq]
    apply congrArg (fun f ↦ eval f (killVarBT top4V Q)); funext v
    unfold extTop4; split_ifs with hv <;> simp
  rw [htopB, ← AlgHom.comp_apply, comp_aeval]
  change (aeval (R := K)) _ (killVarBT top4V Q) = (aeval (R := K)) _ (killVarBT top4V Q)
  apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hwt : weight (Fin.insertNth m.succ false top4V : Vertex 5) = 4 :=
      (show ∀ m : Fin 4, weight (Fin.insertNth m.succ false top4V : Vertex 5) = 4 by decide) m
    simp [lowerVec4, hwt]
  · have hlt : weight (Fin.insertNth m.succ false v : Vertex 5) < 4 := by
      have hvlt : weight v < 4 := (show ∀ u : NonTop4, weight u.1 < 4 by decide) ⟨v, hv⟩
      have hweq : weight (Fin.insertNth m.succ false v : Vertex 5) = weight v :=
        (show ∀ (m : Fin 4) (v : Vertex 4), weight (Fin.insertNth m.succ false v : Vertex 5) = weight v by decide) m v
      omega
    simp only [lowerVec4, hlt, ↓reduceDIte, hv, aeval_X]
    exact d0InitMap_lowerInitSub_succ x m ⟨v, hv⟩

private theorem d0InitHom_eval_lowerVec4_zero (x : Fin 4 → K) (R : MvPolynomial (Vertex 4) K) :
    d0InitHom x (aeval (lowerVec4 (0 : InitRing K) 0) R) =
      C (eval (lower4 (baseInit x) 0) R) := by
  rw [d0InitHom, ← AlgHom.comp_apply, comp_aeval]
  have harg : (fun v : Vertex 4 ↦ aeval (d0InitMap x) (lowerVec4 (0 : InitRing K) 0 v)) =
      (fun v : Vertex 4 ↦ (C (lower4 (baseInit x) 0 v) : MvPolynomial (Fin 11) K)) := by
    funext v; unfold lowerVec4 lower4 ext0
    split_ifs with hlt
    · have hv_ne : v ≠ top4V := fun h ↦ by subst h; exact absurd hlt (by decide)
      have hb0 : (⟨Fin.insertNth (0 : Fin 5) false v, hlt⟩ : InitialVertex 4).1 0 = false :=
        (lowerInitSub_zero_bit0_false ⟨v, hv_ne⟩).1
      rw [aeval_X, d0InitMap, (d0SrcIdx_eq_none_iff _).mpr hb0]
    · simp
  change aeval (fun v : Vertex 4 ↦ aeval (d0InitMap x) (lowerVec4 (0 : InitRing K) 0 v)) R = _
  rw [harg]
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v ih => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]

/-- Pulling `lowerA4 0` back to `𝒟₀` gives the constant `C (eval x (allDegA Q))`. -/
theorem d0InitHom_lowerA4_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    d0InitHom x (lowerA4 (polyFn Q) 0) = C (eval x (allDegA Q)) := by
  rw [lowerA4_eq_aeval hMA, d0InitHom_eval_lowerVec4_zero, (eval_layB_A_B hMA x 0).1]

/-- Pulling `lowerB4 0` back to `𝒟₀` gives `C (eval (lower4 (baseInit x) 0) (killVarBT top4V Q))`. -/
theorem d0InitHom_lowerB4_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    d0InitHom x (lowerB4 (polyFn Q) 0) = C (eval (lower4 (baseInit x) 0) (killVarBT top4V Q)) := by
  rw [lowerB4_eq_aeval hMA, d0InitHom_eval_lowerVec4_zero]

/-- Evaluating `lowA7 Q x` at `uLow x` equals `eval x (allDegA Q)`. -/
theorem eval_uLow_lowA7 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    eval (uLow x) (lowA7 Q x) = eval x (allDegA Q) := by
  have h1 := congrArg (eval (d0BasePt x)) (d0InitHom_lowerA4_succ hMA x 0)
  rw [eval_d0BasePt_d0InitHom, eval_lowerA4_derivative hMA,
    (eval_layB_A_B hMA x (0 : Fin 4).succ).1, eval_rename] at h1
  have hc : d0BasePt x ∘ lowVarIdx 0 = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x 0)
  rw [hc] at h1
  exact h1.symm

/-- Exact vanishing `B_low(uLow x) + x4Val Q x * A_low(uLow x) = 0`. -/
theorem eval_uLow_lowB7_add [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval (uLow x) (lowB7 Q x) + x4Val Q x * eval (uLow x) (lowA7 Q x) = 0 := by
  have hprof : (fun u : NonTop4 ↦ eval (uLow x) (lowFam0Map x u)) =
      wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; dsimp only [lowFam0Map]
    cases hu : fam0FreeIdx u with
    | none => simp
    | some i =>
      have hi := (fam0FreeIdx_eq_some_iff u i).mp hu
      subst hi; simp [uLow]
  rw [lowB7, lowA7, eval_aeval_eq, eval_aeval_eq, hprof]
  have hQ0 : eval (splitProfX Q x) Q = 0 := eval_splitProfX_eq_zero hMA hΔ hα
  have hsp : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  rw [hsp] at hQ0
  have hlin := eval_update_linear (hMA top4V) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (x4Val Q x)
  have hupd : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V (x4Val Q x) =
      extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  have hupd0 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V 0 =
      extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  rw [hupd, hQ0, eval_evalZeroVar, hupd0] at hlin
  rw [eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT, hupd0]
  linear_combination -hlin

/-- Partial derivative commutes with `aeval (lowFam0Map x)` at every free coordinate `i : Fin 7`. -/
theorem pderiv_aeval_lowFam0Map (x : Fin 4 → K) (i : Fin 7) (P : MvPolynomial NonTop4 K) :
    pderiv i (aeval (lowFam0Map x) P) = aeval (lowFam0Map x) (pderiv (fam0Free i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
    by_cases hu : u = fam0Free i
    · subst hu
      simp [lowFam0Map, fam0FreeIdx_fam0Free, pderiv_X]
    · have hpd0 : pderiv i (lowFam0Map x u) = 0 := by
        dsimp only [lowFam0Map]
        cases hidx : fam0FreeIdx u with
        | none => simp
        | some j =>
          have hj := (fam0FreeIdx_eq_some_iff u j).mp hidx
          have hji : j ≠ i := fun h ↦ hu (h ▸ hj.symm)
          simp [pderiv_X, Pi.single_eq_of_ne hji]
      simp [hpd0, Pi.single_eq_of_ne hu]

/-- Exact base-point gradient identity:
`∂_i B_low(uLow x) + x4Val Q x * ∂_i A_low(uLow x) = (∂_{fam0Free i} Q)(splitProfX Q x)`. -/
theorem eval_uLow_low_grad [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7) :
    eval (uLow x) (pderiv i (lowB7 Q x)) + x4Val Q x * eval (uLow x) (pderiv i (lowA7 Q x)) =
      eval (splitProfX Q x) (pderiv (fam0Free i).1 Q) := by
  have hprof : (fun u : NonTop4 ↦ eval (uLow x) (lowFam0Map x u)) =
      wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; dsimp only [lowFam0Map]
    cases hu : fam0FreeIdx u with
    | none => simp
    | some j =>
      have hj := (fam0FreeIdx_eq_some_iff u j).mp hu
      subst hj; simp [uLow]
  rw [lowB7, lowA7, pderiv_aeval_lowFam0Map, pderiv_aeval_lowFam0Map, eval_aeval_eq, eval_aeval_eq,
    hprof]
  have hsp : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  rw [hsp]
  set g := wLowNonTop (x 0) (x 1) (x 2) (x 3)
  set t := x4Val Q x
  set v := fam0Free i
  have hext (g' : NonTop4 → K) (t' : K) :
      eval (extTop4 g' t') Q = eval g' (topBSub Q) + t' * eval g' (topASub Q) := by
    have hlin := eval_update_linear (hMA top4V) (extTop4 g' 0) t'
    have hupd : update (extTop4 g' 0) top4V t' = extTop4 g' t' := by
      funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
    have hupd0 : update (extTop4 g' 0) top4V 0 = extTop4 g' 0 := by
      funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
    rw [hupd, eval_evalZeroVar, hupd0] at hlin
    rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT, hupd0]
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
  linear_combination (hQ1 - hQ0) - (hB1 - hB0) - t * (hA1 - hA0)

/-! ### `𝒟₀` Rational Upper-Face Maps and Cross Identity -/

abbrev D0Ring (K : Type*) [Field K] := MvPolynomial (Fin 11) K
abbrev D0Frac (K : Type*) [Field K] := FractionRing (D0Ring K)

/-- `InitRing K →ₐ[K] D0Frac K` on `𝒟₀` at fixed `x`. -/
def d0FracHom (x : Fin 4 → K) : InitRing K →ₐ[K] D0Frac K :=
  (IsScalarTower.toAlgHom K (D0Ring K) (D0Frac K)).comp (d0InitHom x)

/-- Rational lower-face solve `z_{m+1} = -B_low(L_{m+1}) / A_low(L_{m+1})` in `D0Frac K`. -/
def d0LowSolve (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 4) : D0Frac K :=
  algebraMap (D0Ring K) (D0Frac K) (-rename (lowVarIdx m) (lowB7 Q x)) /
    algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (lowA7 Q x))

/-- The 7 rational coordinates of upper face `c.succ` (`U₁..U₄`) on `𝒟₀` in `D0Frac K`. -/
def d0UpCoord (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : Fin 4) (i : Fin 7) : D0Frac K :=
  if hi : i.val < 4 then
    algebraMap (D0Ring K) (D0Frac K) (X (upDirectIdx c ⟨i.val, hi⟩))
  else
    d0LowSolve Q x (upSolveFace c ⟨i.val - 4, by omega⟩)

/-- `lowA7 Q x` renamed along `lowVarIdx m` is nonzero when `eval x (allDegA Q) ≠ 0`. -/
theorem rename_lowA7_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (m : Fin 4) :
    rename (lowVarIdx m) (lowA7 Q x) ≠ 0 := by
  intro hz
  have h1 := congrArg (eval (d0BasePt x)) hz
  rw [eval_rename, map_zero] at h1
  have hc : d0BasePt x ∘ lowVarIdx m = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x m)
  rw [hc, eval_uLow_lowA7 hMA] at h1
  exact hA h1

private theorem upper_wt_lt4_iff : ∀ (c : Fin 4) (u : NonTop4),
    Cube.weight (Fin.insertNth c.succ true u.1) < 4 ↔
      u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by decide

private theorem upper_wt4_missCoord_eq : ∀ (c : Fin 4) (k : Fin 3),
    missCoord (Fin.insertNth c.succ true (fam0Free (Fin.natAdd 4 k)).1) = (upSolveFace c k).succ := by
  decide

private theorem upper_wt4_w3Sub0_missCoord : ∀ c : Fin 4,
    missCoord (Fin.insertNth c.succ true (w3Sub 0).1) = 0 := by decide

private theorem upper_nonfree_wt_lt4_bit0 : ∀ (c : Fin 4) (u : NonTop4),
    u.1 0 = false → (hw : Cube.weight (Fin.insertNth c.succ true u.1) < 4) →
    (⟨Fin.insertNth c.succ true u.1, hw⟩ : InitialVertex 4).1 0 = false := by decide

/-- Clearing identity for upper face `c.succ` (`U₁..U₄`) inside `D0Frac K`. -/
theorem d0FracHom_upper_clearing [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (c : Fin 4) :
    d0FracHom x (hatA Q c.succ) =
        (∏ m ∈ Finset.univ.erase c.succ, d0FracHom x (lowerA4 (polyFn Q) m)) *
          aeval (d0UpCoord Q x c) (upA7 Q x) ∧
      d0FracHom x (hatB Q c.succ) =
        (∏ m ∈ Finset.univ.erase c.succ, d0FracHom x (lowerA4 (polyFn Q) m)) *
          aeval (d0UpCoord Q x c) (upB7 Q x) := by
  let V : Vertex 4 → D0Frac K := fun v ↦
    if hv : v = top4V then 0
    else
      match fam0FreeIdx ⟨v, hv⟩ with
      | some i => d0UpCoord Q x c i
      | none => algebraMap K (D0Frac K) (upperPoint Q x v)
  have hU_eq : S2T.upLimB (baseInit x) (lowVal Q (baseInit x)) c.succ = upperPoint Q x :=
    upLimB_layB_eq_layU hMA hΔ hα hA c.succ
  have hscale (v : Vertex 4) :
      d0FracHom x (upperN4 (polyFn Q) 0 c.succ v) =
        d0FracHom x (upperD4 (polyFn Q) 1 c.succ v) * V v := by
    by_cases hv : v = top4V
    · subst hv
      have htop : ¬ weight (Fin.insertNth c.succ true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth c.succ true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [V, upperN4, upperD4, htop]
    · simp only [V, hv, ↓reduceDIte]
      have hne_top : (⟨v, hv⟩ : NonTop4).1 = v := rfl
      by_cases hlt : weight (Fin.insertNth c.succ true v : Vertex 5) < 4
      · simp only [upperN4, upperD4, hlt, ↓reduceDIte, ↓reduceIte, map_one, one_mul]
        cases hidx : fam0FreeIdx ⟨v, hv⟩ with
        | some i =>
          have hi : fam0Free i = ⟨v, hv⟩ := (fam0FreeIdx_eq_some_iff ⟨v, hv⟩ i).mp hidx
          have hi_lt : i.val < 4 := by
            have hne := (upper_wt_lt4_iff c ⟨v, hv⟩).mp hlt
            rw [← hi] at hne
            have h4 : ∀ j : Fin 7, j ≠ 4 → j ≠ 5 → j ≠ 6 → j.val < 4 := by decide
            refine h4 i (fun h ↦ hne.2.1 (by rw [h]; decide))
              (fun h ↦ hne.2.2.1 (by rw [h]; decide)) (fun h ↦ hne.2.2.2 (by rw [h]; decide))
          have hfin : i = Fin.castAdd 3 ⟨i.val, hi_lt⟩ := Fin.ext rfl
          have hins : (⟨Fin.insertNth c.succ true v, hlt⟩ : InitialVertex 4) =
              d0Src (upDirectIdx c ⟨i.val, hi_lt⟩) := by
            have := upperInitMap_fam0Free_direct_eq c ⟨i.val, hi_lt⟩
            rw [← hfin, hi] at this
            simpa [upperInitMap, hlt] using this
          simp only [d0FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', d0InitHom, aeval_X,
            d0InitMap, hins, d0SrcIdx_d0Src, d0UpCoord, hi_lt, ↓reduceDIte]
        | none =>
          have hb0 := upper_nonfree_wt_lt4_bit0 c ⟨v, hv⟩ ((fam0FreeIdx_eq_none_iff _).mp hidx) hlt
          have hval : baseInit x ⟨Fin.insertNth c.succ true v, hlt⟩ = upperPoint Q x v := by
            rw [← hU_eq]; simp [S2T.upLimB, hlt]
          simp only [d0FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', d0InitHom, aeval_X,
            d0InitMap, (d0SrcIdx_eq_none_iff _).mpr hb0, hval, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply]
      · have hw4 : weight (Fin.insertNth c.succ true v : Vertex 5) = 4 := by
          rcases AffineSource.upper_weight c.succ ⟨v, hv⟩ with h | h
          · exact absurd h hlt
          · exact h
        simp only [upperN4, upperD4, hw4, show ¬ (4 : ℕ) < 4 by omega, ↓reduceDIte, ↓reduceIte, map_neg]
        cases hidx : fam0FreeIdx ⟨v, hv⟩ with
        | some i =>
          have hi : fam0Free i = ⟨v, hv⟩ := (fam0FreeIdx_eq_some_iff ⟨v, hv⟩ i).mp hidx
          have hi_ge : ¬ i.val < 4 := by
            intro hlt4
            have hne : fam0Free i ≠ w3Sub 0 ∧ fam0Free i ≠ w3Sub 1 ∧ fam0Free i ≠ w3Sub 2 ∧ fam0Free i ≠ w3Sub 3 :=
              (show ∀ j : Fin 7, j.val < 4 → fam0Free j ≠ w3Sub 0 ∧ fam0Free j ≠ w3Sub 1 ∧
                fam0Free j ≠ w3Sub 2 ∧ fam0Free j ≠ w3Sub 3 by decide) i hlt4
            rw [hi] at hne
            exact hlt ((upper_wt_lt4_iff c ⟨v, hv⟩).mpr hne)
          set k : Fin 3 := ⟨i.val - 4, by omega⟩
          have hik : i = Fin.natAdd 4 k := Fin.ext (by dsimp [k]; omega)
          have hmiss : missCoord (Fin.insertNth c.succ true v) = (upSolveFace c k).succ := by
            have := upper_wt4_missCoord_eq c k
            rwa [← hik, hi] at this
          rw [hmiss]
          simp only [d0UpCoord, hi_ge, ↓reduceDIte, d0LowSolve, d0FracHom, AlgHom.comp_apply,
            IsScalarTower.coe_toAlgHom', d0InitHom_lowerA4_succ hMA x, d0InitHom_lowerB4_succ hMA x,
            map_neg]
          have hAne : algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx (upSolveFace c k)) (lowA7 Q x)) ≠ 0 :=
            fun hz ↦ rename_lowA7_ne_zero hMA hA _ (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))
          have hk_eq : (⟨i.val - 4, by omega⟩ : Fin 3) = k := rfl
          rw [hk_eq]
          field_simp [hAne]
        | none =>
          have hv0 : (⟨v, hv⟩ : NonTop4) = w3Sub 0 := by
            have h0 := (fam0FreeIdx_eq_none_iff ⟨v, hv⟩).mp hidx
            have hw_add : Cube.weight (Fin.insertNth c.succ true v) = Cube.weight v + 1 :=
              (show ∀ (c : Fin 4) (u : Vertex 4),
                Cube.weight (Fin.insertNth c.succ true u) = Cube.weight u + 1 by decide) c v
            have hw3 : Cube.weight v = 3 := by omega
            exact (show ∀ u : NonTop4, u.1 0 = false → Cube.weight u.1 = 3 → u = w3Sub 0 by decide) ⟨v, hv⟩ h0 hw3
          have hv_eq : v = (w3Sub 0).1 := congrArg Subtype.val hv0
          subst hv_eq
          rw [upper_wt4_w3Sub0_missCoord c]
          simp only [d0FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
            d0InitHom_lowerA4_zero hMA x, d0InitHom_lowerB4_zero hMA x,
            ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          have hup0 : upperPoint Q x (w3Sub 0).1 = lowVal Q (baseInit x) 0 := by
            rw [← hU_eq]; simp [S2T.upLimB, hw4, upper_wt4_w3Sub0_missCoord c]
          rw [hup0]
          have hA0 : eval (lower4 (baseInit x) 0) (pderiv top4V Q) = eval x (allDegA Q) :=
            (eval_layB_A_B hMA x 0).1
          have hval_eq : eval x (allDegA Q) * lowVal Q (baseInit x) 0 =
              -eval (lower4 (baseInit x) 0) (killVarBT top4V Q) := by
            unfold lowVal
            rw [hA0]
            field_simp [hA]
          rw [← map_mul (algebraMap K (D0Frac K)), hval_eq, map_neg]
  obtain ⟨hcA, hcB⟩ := regular_upper_clearing hMA (d0FracHom x) c.succ V (by simp [V]) hscale
  have haev_up (R : MvPolynomial (Vertex 4) K) (hR : top4V ∉ R.vars) :
      (aeval (R := K)) V R = aeval (d0UpCoord Q x c) (aeval (upFam0Map Q x)
        (aeval (fun v : Vertex 4 ↦ if hv : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, hv⟩) R)) := by
    rw [← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
    refine aeval_congr_vars fun v hv_mem ↦ ?_
    have hv : v ≠ top4V := fun heq ↦ hR (heq ▸ hv_mem)
    simp only [V, hv, ↓reduceDIte, aeval_X, upFam0Map]
    cases fam0FreeIdx ⟨v, hv⟩ <;> simp
  have htopA : topASub Q = aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, hv⟩) (pderiv top4V Q) := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_topASub_eq_eval_pderiv, eval_aeval_eq]
    apply congrArg (fun f ↦ eval f (pderiv top4V Q)); funext v
    unfold extTop4; split_ifs with hv <;> simp
  have htopB : topBSub Q = aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, hv⟩) (killVarBT top4V Q) := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_topBSub_eq_eval_killVarBT, eval_aeval_eq]
    apply congrArg (fun f ↦ eval f (killVarBT top4V Q)); funext v
    unfold extTop4; split_ifs with hv <;> simp
  have hnotA : top4V ∉ (pderiv top4V Q).vars := by
    intro hmem
    obtain ⟨s, hs, hst⟩ := (mem_vars_iff_mem_support top4V).mp hmem
    have hpos : 0 < s top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hst)
    have hc := mem_support_iff.mp hs
    rw [coeff_pderiv] at hc
    have hle := MvPolynomial.le_degreeOf_of_mem_support top4V (mem_support_iff.mpr (left_ne_zero_of_mul hc))
    have hma := hMA top4V
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hnotB : top4V ∉ (killVarBT top4V Q).vars := by
    intro hmem
    exact absurd (degreeOf_killVarBT_self top4V Q) (mem_vars_iff_degreeOf_ne_zero.mp hmem)
  rw [haev_up (pderiv top4V Q) hnotA, ← htopA] at hcA
  rw [haev_up (killVarBT top4V Q) hnotB, ← htopB] at hcB
  exact ⟨hcA, hcB⟩

/-- **Rational `𝒟₀` cross identity** for every pair of faces `c₁, c₂ : Fin 4` (`U₁..U₄`). -/
theorem d0_rat_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (c₁ c₂ : Fin 4) :
    aeval (d0UpCoord Q x c₁) (upA7 Q x) * aeval (d0UpCoord Q x c₂) (upB7 Q x) =
      aeval (d0UpCoord Q x c₂) (upA7 Q x) * aeval (d0UpCoord Q x c₁) (upB7 Q x) := by
  have hcross := congrArg (d0FracHom x) (UnitLinks.cleared_cross hMA hC c₁.succ c₂.succ)
  simp only [map_mul] at hcross
  obtain ⟨hA1, hB1⟩ := d0FracHom_upper_clearing hMA hΔ hα hA c₁
  obtain ⟨hA2, hB2⟩ := d0FracHom_upper_clearing hMA hΔ hα hA c₂
  rw [hA1, hB1, hA2, hB2] at hcross
  have hprod_ne (c : Fin 4) :
      (∏ m ∈ Finset.univ.erase c.succ, d0FracHom x (lowerA4 (polyFn Q) m)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
    cases m using Fin.cases with
    | zero =>
      simp only [d0FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        d0InitHom_lowerA4_zero hMA x, ← MvPolynomial.algebraMap_eq]
      exact (map_ne_zero_iff (algebraMap K (D0Frac K)) (algebraMap K (D0Frac K)).injective).mpr hA
    | succ m' =>
      simp only [d0FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        d0InitHom_lowerA4_succ hMA x]
      intro hz
      exact rename_lowA7_ne_zero hMA hA m'
        (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))
  have hmul : (∏ m ∈ Finset.univ.erase c₁.succ, d0FracHom x (lowerA4 (polyFn Q) m)) *
      (∏ m ∈ Finset.univ.erase c₂.succ, d0FracHom x (lowerA4 (polyFn Q) m)) ≠ 0 :=
    mul_ne_zero (hprod_ne c₁) (hprod_ne c₂)
  apply mul_left_cancel₀ hmul
  linear_combination hcross

end D0SliceSetup

/-! ## Section 2. 1-Step Diagonal Face-1 Local Chart (`d0ChartEquiv`) -/

section D0LocalChart

variable {K : Type*} [Field K]

/-- Target polynomial ring `K[s₀, w₀₁, w₀₂, w₀₃, l₁, l₂, l₃; y₀, y₀₂, y₀₃, y₀₄]`. -/
abbrev D0TgtRing (K : Type*) [Field K] := MvPolynomial (Fin 7 ⊕ Fin 4) K

/-- Mapping of the 8 non-private `𝒟₀` source indices `{0..7}` into `Fin 7 ⊕ Fin 4`. -/
def d0NonPrivToTgt : Fin 11 → Fin 7 ⊕ Fin 4 :=
  ![.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 0, .inr 0, .inr 0]

/-- Mapping of the 4 fibre coordinates into `Fin 11`. -/
def d0FibreIdx : Fin 4 → Fin 11 := ![0, 2, 3, 4]

/-- The 3 private lag source indices of `U₁` (`10, 9, 8` for `L₂, L₃, L₄` respectively). -/
def d0PrivIdx : Fin 3 → Fin 11 := ![10, 9, 8]

theorem d0NonPriv_lowVarIdx_succ : ∀ (k : Fin 3) (a : Fin 7),
    a ≠ 4 → (lowVarIdx k.succ a).val < 8 := by decide

/-- Layered base point in `Fin 7 ⊕ Fin 4 → K`. -/
def d0BaseTgt (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 7 ⊕ Fin 4 → K :=
  Sum.elim (uUp Q x) (fun j ↦ d0BasePt x (d0FibreIdx j))

/-- Substitution of the non-private variables of `L_{k+2}` (`k : Fin 3`) into `D0TgtRing K`. -/
def d0MobMap (k : Fin 3) (a : Fin 7) : D0TgtRing K :=
  if a = 4 then 0 else X (d0NonPrivToTgt (lowVarIdx k.succ a))

/-- The 4 Möbius coefficients `(A_k, B_k, C_k, D_k)` of `L_{k+2}` (`lowA7 = X 4 * A_k + B_k`, `lowB7 = X 4 * C_k + D_k`). -/
def d0MobA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  aeval (d0MobMap k) (pderiv 4 (lowA7 Q x))

def d0MobB (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  aeval (d0MobMap k) (evalZeroVar 4 (lowA7 Q x))

def d0MobC (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  aeval (d0MobMap k) (pderiv 4 (lowB7 Q x))

def d0MobD (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  aeval (d0MobMap k) (evalZeroVar 4 (lowB7 Q x))

/-- Möbius denominator `A_k * z_k + C_k` for inverting `y_{10 - k}` in `D0TgtRing K`. -/
def d0MobDen (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  d0MobA Q x k * X (.inl (Fin.natAdd 4 k)) + d0MobC Q x k

/-- Möbius numerator `-(B_k * z_k + D_k)` for inverting `y_{10 - k}` in `D0TgtRing K`. -/
def d0MobNum (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  -(d0MobB Q x k * X (.inl (Fin.natAdd 4 k)) + d0MobD Q x k)

/-- Möbius discriminant `A_k * D_k - B_k * C_k` in `D0TgtRing K`. -/
def d0MobDisc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0TgtRing K :=
  d0MobA Q x k * d0MobD Q x k - d0MobB Q x k * d0MobC Q x k

/-- Cleared numerator of `lowA7(L₁)` expressed in `D0TgtRing K`
(equals `(∏ k : Fin 3, d0MobDen Q x k) * lowA7(L₁)`). -/
def d0TgtL1Num (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : D0TgtRing K :=
  ∑ s ∈ (lowA7 Q x).support,
    C ((lowA7 Q x).coeff s) *
      (∏ i : Fin 4, X (d0NonPrivToTgt (lowVarIdx 0 (Fin.castAdd 3 i))) ^ s (Fin.castAdd 3 i)) *
      (∏ k : Fin 3, if s (Fin.natAdd 4 k) = 0 then d0MobDen Q x k else d0MobNum Q x k)

/-- Private discriminant of `L_{k+2}` in `D0Ring K`. -/
def d0SrcDisc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) : D0Ring K :=
  rename (lowVarIdx k.succ)
    (pderiv 4 (lowA7 Q x) * evalZeroVar 4 (lowB7 Q x) -
      evalZeroVar 4 (lowA7 Q x) * pderiv 4 (lowB7 Q x))

/-- Source denominator inverting all 4 lower slopes `L₁..L₄` and all 3 private discriminants. -/
def d0SrcDen (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : D0Ring K :=
  (∏ m : Fin 4, rename (lowVarIdx m) (lowA7 Q x)) * (∏ k : Fin 3, d0SrcDisc Q x k)

/-- Target denominator inverting all 3 Möbius denominators, 3 discriminants, and `d0TgtL1Num`. -/
def d0TgtDen (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : D0TgtRing K :=
  (∏ k : Fin 3, d0MobDen Q x k) * (∏ k : Fin 3, d0MobDisc Q x k) * d0TgtL1Num Q x

abbrev D0SrcLoc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  Localization.Away (d0SrcDen Q x)

abbrev D0TgtLoc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  Localization.Away (d0TgtDen Q x)

/-- Base-point equality: `d0BaseTgt Q x` at `d0NonPrivToTgt j` equals `d0BasePt x j` for `j < 8`. -/
theorem d0BaseTgt_nonPriv [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (j : Fin 11) (hj : j.val < 8) :
    d0BaseTgt Q x (d0NonPrivToTgt j) = d0BasePt x j := by
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA 1
  have hdir (i : Fin 4) : uUp Q x (Fin.castAdd 3 i) = d0BasePt x (upDirectIdx 0 i) := by
    change layU Q (x 0) (x 1) (x 2) (x 3) (fam0Free (Fin.castAdd 3 i)).1 = baseInit x (d0Src (upDirectIdx 0 i))
    rw [← hU]
    have hlt : weight (Fin.insertNth (1 : Fin 5) true (fam0Free (Fin.castAdd 3 i)).1) < 4 := by
      revert i; decide
    simp only [S2T.upLimB, hlt, ↓reduceDIte]
    have hsub := upperInitMap_fam0Free_direct_eq 0 i
    simpa [upperInitMap, hlt] using congrArg (baseInit x) hsub
  fin_cases j <;> try (dsimp at hj; omega)
  · rfl
  · exact hdir 0
  · rfl
  · rfl
  · rfl
  · exact hdir 1
  · exact hdir 2
  · exact hdir 3

/-- Base-point value of `uUp Q x (Fin.natAdd 4 k)` is `x4Val Q x`. -/
theorem uUp_lag_eq_x4Val [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (k : Fin 3) :
    uUp Q x (Fin.natAdd 4 k) = x4Val Q x := by
  change layU Q (x 0) (x 1) (x 2) (x 3) (fam0Free (Fin.natAdd 4 k)).1 = x4Val Q x
  have hU := congrFun (upLimB_layB_eq_layU hMA hΔ hα hA 1) (fam0Free (Fin.natAdd 4 k)).1
  rw [← hU]
  have hw4 : weight (Fin.insertNth (1 : Fin 5) true (fam0Free (Fin.natAdd 4 k)).1) = 4 :=
    (show ∀ k : Fin 3, weight (Fin.insertNth (1 : Fin 5) true (fam0Free (Fin.natAdd 4 k)).1) = 4 by decide) k
  simp only [S2T.upLimB, hw4, ↓reduceIte]
  exact lowVal_layB_eq_x4Val hMA hΔ hα hA _

private theorem notMem_vars_pderiv_of_deg1 {σ : Type*} [DecidableEq σ]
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

/-- Evaluating `d0MobA/B/C/D` at `d0BaseTgt Q x` recovers `uLow x`. -/
theorem eval_d0BaseTgt_d0Mob [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (k : Fin 3)
    {P : MvPolynomial (Fin 7) K} (h4 : (4 : Fin 7) ∉ P.vars) :
    eval (d0BaseTgt Q x) (aeval (d0MobMap k) P) = eval (uLow x) P := by
  rw [eval_aeval_eq]
  refine eval_congr_vars fun a ha ↦ ?_
  have ha4 : a ≠ 4 := fun h ↦ h4 (h ▸ ha)
  simp only [d0MobMap, ha4, ↓reduceIte, eval_X]
  rw [d0BaseTgt_nonPriv hMA hΔ hα hA _ (d0NonPriv_lowVarIdx_succ k a ha4),
    uLow_eq_d0BasePt_lowVarIdx]

/-- Exact base-point value of `d0MobDen Q x k`: equals `-eval x (allDegA Q) * normG Q x 1`. -/
theorem eval_d0BaseTgt_d0MobDen [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (k : Fin 3) :
    eval (d0BaseTgt Q x) (d0MobDen Q x k) = -eval x (allDegA Q) * normG Q x 1 := by
  rw [d0MobDen, map_add, map_mul, eval_X]
  change eval (d0BaseTgt Q x) (d0MobA Q x k) * uUp Q x (Fin.natAdd 4 k) +
      eval (d0BaseTgt Q x) (d0MobC Q x k) = _
  rw [d0MobA, d0MobC,
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4)),
    uUp_lag_eq_x4Val hMA hΔ hα hA k]
  have hgrad := eval_uLow_low_grad hMA x 4
  rw [fam0Free_val_eq.2.2.2.2.1] at hgrad
  have hng : eval (splitProfX Q x) (pderiv (lagW3 1) Q) = -eval x (allDegA Q) * normG Q x 1 := by
    unfold normG; field_simp [hA]
  linear_combination hgrad + hng

/-- Exact base-point value of `d0MobDisc Q x k` (and `d0SrcDisc Q x k`): equals `eval x (allDegA Q)² * normG Q x 1`. -/
theorem eval_uLow_disc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval (uLow x) (pderiv 4 (lowA7 Q x) * evalZeroVar 4 (lowB7 Q x) -
        evalZeroVar 4 (lowA7 Q x) * pderiv 4 (lowB7 Q x)) =
      eval x (allDegA Q) ^ 2 * normG Q x 1 := by
  have heA := congrArg (eval (uLow x)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowA7_le_one hMA x 4))
  have heB := congrArg (eval (uLow x)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowB7_le_one hMA x 4))
  simp only [map_add, map_mul, eval_X] at heA heB
  have hBadd := eval_uLow_lowB7_add hMA hΔ hα
  have hgrad := eval_uLow_low_grad hMA x 4
  rw [fam0Free_val_eq.2.2.2.2.1] at hgrad
  have hng : eval (splitProfX Q x) (pderiv (lagW3 1) Q) = -eval x (allDegA Q) * normG Q x 1 := by
    unfold normG; field_simp [hA]
  have hAeq := eval_uLow_lowA7 hMA x
  rw [hAeq] at heA hBadd
  simp only [map_sub, map_mul]
  linear_combination
    eval (uLow x) (pderiv 4 (lowA7 Q x)) * (hBadd - heB) +
    eval (uLow x) (pderiv 4 (lowB7 Q x)) * heA -
    eval x (allDegA Q) * (hgrad + hng)

theorem eval_d0BaseTgt_d0MobDisc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (k : Fin 3) :
    eval (d0BaseTgt Q x) (d0MobDisc Q x k) = eval x (allDegA Q) ^ 2 * normG Q x 1 := by
  rw [d0MobDisc, map_sub, map_mul, map_mul, d0MobA, d0MobB, d0MobC, d0MobD,
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_evalZeroVar 4 (lowA7 Q x)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_evalZeroVar 4 (lowB7 Q x))]
  simpa only [map_sub, map_mul] using eval_uLow_disc hMA hΔ hα hA

theorem eval_d0BaseTgt_d0MobNum [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (k : Fin 3) :
    eval (d0BaseTgt Q x) (d0MobNum Q x k) = uLow x 4 * eval (d0BaseTgt Q x) (d0MobDen Q x k) := by
  rw [d0MobNum, d0MobDen, map_neg, map_add, map_mul, map_add, map_mul, eval_X]
  change -(eval (d0BaseTgt Q x) (d0MobB Q x k) * uUp Q x (Fin.natAdd 4 k) +
      eval (d0BaseTgt Q x) (d0MobD Q x k)) =
    uLow x 4 * (eval (d0BaseTgt Q x) (d0MobA Q x k) * uUp Q x (Fin.natAdd 4 k) +
      eval (d0BaseTgt Q x) (d0MobC Q x k))
  rw [d0MobA, d0MobB, d0MobC, d0MobD,
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_evalZeroVar 4 (lowA7 Q x)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4)),
    eval_d0BaseTgt_d0Mob hMA hΔ hα hA k (notMem_vars_evalZeroVar 4 (lowB7 Q x)),
    uUp_lag_eq_x4Val hMA hΔ hα hA k]
  have heA := congrArg (eval (uLow x)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowA7_le_one hMA x 4))
  have heB := congrArg (eval (uLow x)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowB7_le_one hMA x 4))
  simp only [map_add, map_mul, eval_X] at heA heB
  have hBadd := eval_uLow_lowB7_add hMA hΔ hα
  linear_combination -(hBadd - heB - x4Val Q x * heA)

/-- General algebraic clearing identity for `d0TgtL1Num`:
in any `K`-algebra `R`, for any `φ : D0TgtRing K →ₐ[K] R` and `y : Fin 3 → R` satisfying
`φ (d0MobDen Q x k) * y k = φ (d0MobNum Q x k)`, `φ (d0TgtL1Num Q x)` equals
`(∏ k, φ (d0MobDen Q x k)) * aeval (v) (lowA7 Q x)`! -/
theorem map_d0TgtL1Num {R : Type*} [CommRing R] [Algebra K R]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K)
    (φ : D0TgtRing K →ₐ[K] R) (y : Fin 3 → R)
    (hy : ∀ k : Fin 3, φ (d0MobDen Q x k) * y k = φ (d0MobNum Q x k)) :
    φ (d0TgtL1Num Q x) =
      (∏ k : Fin 3, φ (d0MobDen Q x k)) *
        aeval (fun i : Fin 7 ↦
          if hi : i.val < 4 then φ (X (d0NonPrivToTgt (lowVarIdx 0 i)))
          else y ⟨i.val - 4, by omega⟩) (lowA7 Q x) := by
  dsimp only [d0TgtL1Num]
  rw [map_sum]
  conv_rhs => arg 2; rw [(lowA7 Q x).as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_mul, map_mul, map_prod, map_prod, aeval_monomial]
  have hsp : (s.prod fun i e ↦ (if hi : i.val < 4 then φ (X (d0NonPrivToTgt (lowVarIdx 0 i)))
      else y ⟨i.val - 4, by omega⟩) ^ e) =
      (∏ i : Fin 4, φ (X (d0NonPrivToTgt (lowVarIdx 0 (Fin.castAdd 3 i)))) ^ s (Fin.castAdd 3 i)) *
      (∏ k : Fin 3, y k ^ s (Fin.natAdd 4 k)) := by
    rw [Finsupp.prod]
    have hall : (∏ i ∈ s.support, (if hi : i.val < 4 then φ (X (d0NonPrivToTgt (lowVarIdx 0 i)))
          else y ⟨i.val - 4, by omega⟩) ^ s i) =
        ∏ i : Fin 7, (if hi : i.val < 4 then φ (X (d0NonPrivToTgt (lowVarIdx 0 i)))
          else y ⟨i.val - 4, by omega⟩) ^ s i :=
      Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hall]
    have h43 := Fin.prod_univ_add (a := 4) (b := 3)
      (fun i : Fin (4 + 3) ↦ (if hi : i.val < 4 then φ (X (d0NonPrivToTgt (lowVarIdx 0 i)))
        else y ⟨i.val - 4, by omega⟩) ^ s i)
    rw [h43]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [Fin.castAdd]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp
  rw [hsp]
  have hC : φ (C ((lowA7 Q x).coeff s)) = algebraMap K R ((lowA7 Q x).coeff s) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hC]
  have hprod_k : (∏ k : Fin 3, φ (if s (Fin.natAdd 4 k) = 0 then d0MobDen Q x k else d0MobNum Q x k)) =
      (∏ k : Fin 3, φ (d0MobDen Q x k)) * (∏ k : Fin 3, y k ^ s (Fin.natAdd 4 k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hle : s (Fin.natAdd 4 k) ≤ 1 :=
      (MvPolynomial.le_degreeOf_of_mem_support _ hs).trans (degreeOf_lowA7_le_one hMA x _)
    by_cases h0 : s (Fin.natAdd 4 k) = 0
    · simp [h0]
    · have h1 : s (Fin.natAdd 4 k) = 1 := by omega
      simp [h1, hy k]
  rw [hprod_k]
  have hpow_map : (∏ i : Fin 4, φ (X (d0NonPrivToTgt (lowVarIdx 0 (Fin.castAdd 3 i))) ^ s (Fin.castAdd 3 i))) =
      ∏ i : Fin 4, φ (X (d0NonPrivToTgt (lowVarIdx 0 (Fin.castAdd 3 i)))) ^ s (Fin.castAdd 3 i) :=
    Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
  rw [hpow_map]; ring

theorem eval_d0BaseTgt_d0TgtDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) :
    eval (d0BaseTgt Q x) (d0TgtDen Q x) ≠ 0 := by
  have hden (k : Fin 3) : eval (d0BaseTgt Q x) (d0MobDen Q x k) ≠ 0 := by
    rw [eval_d0BaseTgt_d0MobDen hMA hΔ hα hA k]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg1
  have hdisc (k : Fin 3) : eval (d0BaseTgt Q x) (d0MobDisc Q x k) ≠ 0 := by
    rw [eval_d0BaseTgt_d0MobDisc hMA hΔ hα hA k]
    exact mul_ne_zero (pow_ne_zero 2 hA) hg1
  have hL1 : eval (d0BaseTgt Q x) (d0TgtL1Num Q x) ≠ 0 := by
    have hmap := map_d0TgtL1Num hMA x (aeval (d0BaseTgt Q x)) (fun _ ↦ uLow x 4) fun k ↦ by
      simp only [aeval_eq_eval]
      rw [eval_d0BaseTgt_d0MobNum hMA hΔ hα hA k]; ring
    simp only [aeval_eq_eval] at hmap
    have hvec : (fun i : Fin 7 ↦ if hi : i.val < 4 then eval (d0BaseTgt Q x) (X (d0NonPrivToTgt (lowVarIdx 0 i)))
        else uLow x 4) = uLow x := by
      funext i
      by_cases hi : i.val < 4
      · simp only [hi, ↓reduceDIte, eval_X]
        have hlt : (lowVarIdx 0 i).val < 8 :=
          (show ∀ i : Fin 7, i.val < 4 → (lowVarIdx 0 i).val < 8 by decide) i hi
        rw [d0BaseTgt_nonPriv hMA hΔ hα hA _ hlt, uLow_eq_d0BasePt_lowVarIdx]
      · simp only [hi, ↓reduceDIte]
        have hwt : Cube.weight (fam0Free i).1 = 3 :=
          (show ∀ i : Fin 7, ¬ i.val < 4 → Cube.weight (fam0Free i).1 = 3 by decide) i hi
        dsimp only [uLow, wLowNonTop, wLowCollapse]
        have hwt4 : Cube.weight (fam0Free 4).1 = 3 := by decide
        simp [hwt, hwt4]
    rw [hvec, eval_uLow_lowA7 hMA] at hmap
    rw [hmap]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k) hA
  rw [d0TgtDen, map_mul, map_mul, map_prod, map_prod]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdisc k)) hL1

theorem eval_d0BasePt_d0SrcDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) :
    eval (d0BasePt x) (d0SrcDen Q x) ≠ 0 := by
  rw [d0SrcDen, map_mul, map_prod, map_prod]
  apply mul_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
    rw [eval_rename]
    have hc : d0BasePt x ∘ lowVarIdx m = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x m)
    rw [hc, eval_uLow_lowA7 hMA]; exact hA
  · refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [d0SrcDisc, eval_rename]
    have hc : d0BasePt x ∘ lowVarIdx k.succ = uLow x := funext (uLow_eq_d0BasePt_lowVarIdx x k.succ)
    rw [hc, eval_uLow_disc hMA hΔ hα hA]
    exact mul_ne_zero (pow_ne_zero 2 hA) hg1

theorem d0SrcDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : d0SrcDen Q x ≠ 0 :=
  fun hz ↦ eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1 (by rw [hz, map_zero])

theorem d0TgtDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : d0TgtDen Q x ≠ 0 :=
  fun hz ↦ eval_d0BaseTgt_d0TgtDen_ne_zero hMA hΔ hα hA hg1 (by rw [hz, map_zero])

/-- Base-point evaluation `D0SrcLoc Q x →ₐ[K] K`. -/
def d0SrcAtBase [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0SrcLoc Q x →ₐ[K] K :=
  awayLiftAlgHom (d0SrcDen Q x) (aeval (d0BasePt x))
    (isUnit_iff_ne_zero.mpr (by rw [aeval_eq_eval]; exact eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1))

/-- Base-point evaluation `D0TgtLoc Q x →ₐ[K] K`. -/
def d0TgtAtBase [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0TgtLoc Q x →ₐ[K] K :=
  awayLiftAlgHom (d0TgtDen Q x) (aeval (d0BaseTgt Q x))
    (isUnit_iff_ne_zero.mpr (by rw [aeval_eq_eval]; exact eval_d0BaseTgt_d0TgtDen_ne_zero hMA hΔ hα hA hg1))

/-- Units in `D0SrcLoc Q x` and `D0TgtLoc Q x`. -/
theorem d0Src_lowA7_isUnit (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 4) :
    IsUnit (algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx m) (lowA7 Q x))) :=
  IsLocalization.Away.isUnit_of_dvd (d0SrcDen Q x)
    ((Finset.dvd_prod_of_mem (fun m ↦ rename (lowVarIdx m) (lowA7 Q x)) (Finset.mem_univ m)).trans
      (dvd_mul_right _ _))

theorem d0Src_disc_isUnit (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) :
    IsUnit (algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDisc Q x k)) :=
  IsLocalization.Away.isUnit_of_dvd (d0SrcDen Q x)
    ((Finset.dvd_prod_of_mem (d0SrcDisc Q x) (Finset.mem_univ k)).trans (dvd_mul_left _ _))

theorem d0Tgt_mobDen_isUnit (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) :
    IsUnit (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDen Q x k)) :=
  IsLocalization.Away.isUnit_of_dvd (d0TgtDen Q x)
    ((Finset.dvd_prod_of_mem (d0MobDen Q x) (Finset.mem_univ k)).trans
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))

theorem d0Tgt_mobDisc_isUnit (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3) :
    IsUnit (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDisc Q x k)) :=
  IsLocalization.Away.isUnit_of_dvd (d0TgtDen Q x)
    ((Finset.dvd_prod_of_mem (d0MobDisc Q x) (Finset.mem_univ k)).trans
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _)))

theorem d0Tgt_L1Num_isUnit (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    IsUnit (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0TgtL1Num Q x)) :=
  IsLocalization.Away.isUnit_of_dvd (d0TgtDen Q x) (dvd_mul_left _ _)

/-- Upper-face `c.succ` pullback `MvPolynomial (Fin 7) K →ₐ[K] D0SrcLoc Q x`. -/
def d0UpLoc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : Fin 4) :
    MvPolynomial (Fin 7) K →ₐ[K] D0SrcLoc Q x :=
  aeval fun i : Fin 7 ↦
    if hi : i.val < 4 then
      algebraMap (D0Ring K) (D0SrcLoc Q x) (X (upDirectIdx c ⟨i.val, hi⟩))
    else
      let m := upSolveFace c ⟨i.val - 4, by omega⟩
      algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x m)

/-- Inclusion `D0SrcLoc Q x →ₐ[K] D0Frac K`. -/
def d0SrcLocToFrac [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0SrcLoc Q x →ₐ[K] D0Frac K :=
  awayLiftAlgHom (d0SrcDen Q x) (IsScalarTower.toAlgHom K (D0Ring K) (D0Frac K))
    (isUnit_iff_ne_zero.mpr fun hz ↦ d0SrcDen_ne_zero hMA hΔ hα hA hg1
      (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz)))

theorem d0SrcLocToFrac_injective [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : Function.Injective (d0SrcLocToFrac hMA hΔ hα hA hg1) := by
  intro a b hab
  obtain ⟨⟨p₁, ⟨_, k₁, rfl⟩⟩, hp₁⟩ := IsLocalization.surj (Submonoid.powers (d0SrcDen Q x)) a
  obtain ⟨⟨p₂, ⟨_, k₂, rfl⟩⟩, hp₂⟩ := IsLocalization.surj (Submonoid.powers (d0SrcDen Q x)) b
  have hto (p : D0Ring K) :
      d0SrcLocToFrac hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) p) =
        algebraMap (D0Ring K) (D0Frac K) p := IsLocalization.lift_eq _ p
  have hmul : algebraMap (D0Ring K) (D0Frac K) (p₁ * d0SrcDen Q x ^ k₂) =
      algebraMap (D0Ring K) (D0Frac K) (p₂ * d0SrcDen Q x ^ k₁) := by
    have h1 := congrArg (d0SrcLocToFrac hMA hΔ hα hA hg1) hp₁
    have h2 := congrArg (d0SrcLocToFrac hMA hΔ hα hA hg1) hp₂
    simp only [map_mul, hto] at h1 h2
    rw [map_mul, map_mul, ← h1, ← h2, hab]; ring
  have heq : p₁ * d0SrcDen Q x ^ k₂ = p₂ * d0SrcDen Q x ^ k₁ :=
    IsFractionRing.injective (D0Ring K) (D0Frac K) hmul
  have hu1 : IsUnit (algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₁)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (d0SrcDen Q x)).pow k₁
  have hu2 : IsUnit (algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₂)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (d0SrcDen Q x)).pow k₂
  have hL : a * algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₁) *
      algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₂) =
      b * algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₁) *
      algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDen Q x ^ k₂) := by
    calc _ = algebraMap (D0Ring K) (D0SrcLoc Q x) (p₁ * d0SrcDen Q x ^ k₂) := by rw [map_mul, ← hp₁]
      _ = algebraMap (D0Ring K) (D0SrcLoc Q x) (p₂ * d0SrcDen Q x ^ k₁) := by rw [heq]
      _ = _ := by rw [map_mul, ← hp₂]; ring
  exact (hu1.mul hu2).mul_right_cancel (by linear_combination hL)

theorem d0SrcLocToFrac_comp_d0UpLoc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) :
    (d0SrcLocToFrac hMA hΔ hα hA hg1).comp (d0UpLoc Q x c) = aeval (d0UpCoord Q x c) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, d0UpLoc, aeval_X]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceDIte, d0UpCoord, d0SrcLocToFrac, awayLiftAlgHom_algebraMap,
      IsScalarTower.coe_toAlgHom']
  · simp only [hi, ↓reduceDIte, d0UpCoord, d0LowSolve, map_mul]
    set m := upSolveFace c ⟨i.val - 4, by omega⟩
    have hto (p : D0Ring K) :
        d0SrcLocToFrac hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) p) =
          algebraMap (D0Ring K) (D0Frac K) p := IsLocalization.lift_eq _ p
    rw [hto]
    have hAne : algebraMap (D0Ring K) (D0Frac K) (rename (lowVarIdx m) (lowA7 Q x)) ≠ 0 :=
      fun hz ↦ rename_lowA7_ne_zero hMA hA m (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))
    have hinv := congrArg (d0SrcLocToFrac hMA hΔ hα hA hg1) (mul_regularInv (d0Src_lowA7_isUnit Q x m))
    rw [map_mul, map_one, hto] at hinv
    apply mul_left_cancel₀ hAne
    rw [mul_div_cancel₀ _ hAne]
    linear_combination algebraMap (D0Ring K) (D0Frac K) (-rename (lowVarIdx m) (lowB7 Q x)) * hinv

/-- Polynomial forward map `D0Ring K →ₐ[K] D0TgtLoc Q x`. -/
def d0SrcToTgtLoc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    D0Ring K →ₐ[K] D0TgtLoc Q x :=
  aeval fun j : Fin 11 ↦
    if hj : j.val < 8 then
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (X (d0NonPrivToTgt j))
    else
      let k : Fin 3 := ⟨10 - j.val, by omega⟩
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobNum Q x k) *
        regularInv (d0Tgt_mobDen_isUnit Q x k)

/-- Polynomial backward map `D0TgtRing K →ₐ[K] D0SrcLoc Q x`. -/
def d0TgtToSrcLoc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    D0TgtRing K →ₐ[K] D0SrcLoc Q x :=
  aeval (Sum.elim (fun i : Fin 7 ↦ d0UpLoc Q x 0 (X i))
    (fun j : Fin 4 ↦ algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0FibreIdx j))))

private theorem d0LowVar0_priv_idx : ∀ j : Fin 7, (hj : ¬ j.val < 4) →
    (⟨10 - (lowVarIdx 0 j).val, by
      have := (show ∀ t : Fin 7, ¬ t.val < 4 → ¬ (lowVarIdx 0 t).val < 8 by decide) j hj; omega⟩ : Fin 3) =
    ⟨j.val - 4, by omega⟩ := by decide

theorem d0PrivIdx_of_ge8 : ∀ j : Fin 11, (hj : ¬ j.val < 8) →
    d0PrivIdx ⟨10 - j.val, by omega⟩ = j := by decide

private theorem d0LowVarSucc_of_ge8 : ∀ j : Fin 11, (hj : ¬ j.val < 8) →
    j = lowVarIdx (⟨10 - j.val, by omega⟩ : Fin 3).succ 4 := by decide

/-- Forward map takes `rename (lowVarIdx k.succ) P` (for `4 ∉ P.vars`) to `aeval (d0MobMap k) P`. -/
theorem d0SrcToTgtLoc_rename_nonPriv (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3)
    {P : MvPolynomial (Fin 7) K} (h4 : (4 : Fin 7) ∉ P.vars) :
    d0SrcToTgtLoc Q x (rename (lowVarIdx k.succ) P) =
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (aeval (d0MobMap k) P) := by
  have h1 : algebraMap (D0TgtRing K) (D0TgtLoc Q x) (aeval (d0MobMap k) P) =
      aeval (fun a : Fin 7 ↦ algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobMap k a)) P :=
    map_aeval_eq (IsScalarTower.toAlgHom K (D0TgtRing K) (D0TgtLoc Q x)) (d0MobMap k) P
  rw [h1, d0SrcToTgtLoc, aeval_rename]
  refine aeval_congr_vars fun a ha ↦ ?_
  have ha4 : a ≠ 4 := fun h ↦ h4 (h ▸ ha)
  have hlt := d0NonPriv_lowVarIdx_succ k a ha4
  simp [d0MobMap, ha4, hlt]

theorem d0SrcToTgtLoc_lowA7_succ [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (k : Fin 3) :
    d0SrcToTgtLoc Q x (rename (lowVarIdx k.succ) (lowA7 Q x)) =
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (-d0MobDisc Q x k) *
        regularInv (d0Tgt_mobDen_isUnit Q x k) := by
  have hlin := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowA7_le_one hMA x 4)
  conv_lhs => rw [hlin, map_add, map_mul, rename_X, map_add, map_mul]
  rw [d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_evalZeroVar 4 (lowA7 Q x))]
  have hpriv : lowVarIdx k.succ 4 = d0PrivIdx k := by fin_cases k <;> rfl
  have hge : ¬ (d0PrivIdx k).val < 8 := by fin_cases k <;> decide
  have hk_eq : (⟨10 - (d0PrivIdx k).val, by omega⟩ : Fin 3) = k := by fin_cases k <;> rfl
  rw [hpriv, d0SrcToTgtLoc, aeval_X]
  simp only [hge, ↓reduceDIte, hk_eq]
  change (algebraMap _ _ (d0MobNum Q x k) * regularInv (d0Tgt_mobDen_isUnit Q x k)) *
      algebraMap _ _ (d0MobA Q x k) + algebraMap _ _ (d0MobB Q x k) = _
  have hinv := mul_regularInv (d0Tgt_mobDen_isUnit Q x k)
  apply (d0Tgt_mobDen_isUnit Q x k).mul_left_cancel
  calc algebraMap _ _ (d0MobDen Q x k) *
        ((algebraMap _ _ (d0MobNum Q x k) * regularInv (d0Tgt_mobDen_isUnit Q x k)) *
          algebraMap _ _ (d0MobA Q x k) + algebraMap _ _ (d0MobB Q x k))
      = algebraMap _ _ (d0MobNum Q x k) * algebraMap _ _ (d0MobA Q x k) +
          algebraMap _ _ (d0MobDen Q x k) * algebraMap _ _ (d0MobB Q x k) := by
        linear_combination (algebraMap _ _ (d0MobNum Q x k) * algebraMap _ _ (d0MobA Q x k)) * hinv
    _ = algebraMap _ _ (d0MobNum Q x k * d0MobA Q x k + d0MobDen Q x k * d0MobB Q x k) := by
        simp [map_add, map_mul]
    _ = algebraMap _ _ (-d0MobDisc Q x k) := by
        congr 1; unfold d0MobNum d0MobDen d0MobDisc; ring
    _ = algebraMap _ _ (d0MobDen Q x k) *
          (algebraMap _ _ (-d0MobDisc Q x k) * regularInv (d0Tgt_mobDen_isUnit Q x k)) := by
        linear_combination -algebraMap _ _ (-d0MobDisc Q x k) * hinv

theorem d0SrcToTgtLoc_lowB7_succ [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (k : Fin 3) :
    d0SrcToTgtLoc Q x (rename (lowVarIdx k.succ) (lowB7 Q x)) =
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDisc Q x k * X (.inl (Fin.natAdd 4 k))) *
        regularInv (d0Tgt_mobDen_isUnit Q x k) := by
  have hlin := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowB7_le_one hMA x 4)
  conv_lhs => rw [hlin, map_add, map_mul, rename_X, map_add, map_mul]
  rw [d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4)),
    d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_evalZeroVar 4 (lowB7 Q x))]
  have hpriv : lowVarIdx k.succ 4 = d0PrivIdx k := by fin_cases k <;> rfl
  have hge : ¬ (d0PrivIdx k).val < 8 := by fin_cases k <;> decide
  have hk_eq : (⟨10 - (d0PrivIdx k).val, by omega⟩ : Fin 3) = k := by fin_cases k <;> rfl
  rw [hpriv, d0SrcToTgtLoc, aeval_X]
  simp only [hge, ↓reduceDIte, hk_eq]
  change (algebraMap _ _ (d0MobNum Q x k) * regularInv (d0Tgt_mobDen_isUnit Q x k)) *
      algebraMap _ _ (d0MobC Q x k) + algebraMap _ _ (d0MobD Q x k) = _
  have hinv := mul_regularInv (d0Tgt_mobDen_isUnit Q x k)
  apply (d0Tgt_mobDen_isUnit Q x k).mul_left_cancel
  calc algebraMap _ _ (d0MobDen Q x k) *
        ((algebraMap _ _ (d0MobNum Q x k) * regularInv (d0Tgt_mobDen_isUnit Q x k)) *
          algebraMap _ _ (d0MobC Q x k) + algebraMap _ _ (d0MobD Q x k))
      = algebraMap _ _ (d0MobNum Q x k) * algebraMap _ _ (d0MobC Q x k) +
          algebraMap _ _ (d0MobDen Q x k) * algebraMap _ _ (d0MobD Q x k) := by
        linear_combination (algebraMap _ _ (d0MobNum Q x k) * algebraMap _ _ (d0MobC Q x k)) * hinv
    _ = algebraMap _ _ (d0MobNum Q x k * d0MobC Q x k + d0MobDen Q x k * d0MobD Q x k) := by
        simp [map_add, map_mul]
    _ = algebraMap _ _ (d0MobDisc Q x k * X (.inl (Fin.natAdd 4 k))) := by
        congr 1; unfold d0MobNum d0MobDen d0MobDisc; ring
    _ = algebraMap _ _ (d0MobDen Q x k) *
          (algebraMap _ _ (d0MobDisc Q x k * X (.inl (Fin.natAdd 4 k))) *
            regularInv (d0Tgt_mobDen_isUnit Q x k)) := by
        linear_combination -algebraMap _ _ (d0MobDisc Q x k * X (.inl (Fin.natAdd 4 k))) * hinv

theorem d0SrcToTgtLoc_lowA7_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    (∏ k : Fin 3, algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDen Q x k)) *
        d0SrcToTgtLoc Q x (rename (lowVarIdx 0) (lowA7 Q x)) =
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0TgtL1Num Q x) := by
  let y : Fin 3 → D0TgtLoc Q x := fun k ↦
    algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobNum Q x k) *
      regularInv (d0Tgt_mobDen_isUnit Q x k)
  have hy (k : Fin 3) :
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDen Q x k) * y k =
        algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobNum Q x k) := by
    dsimp only [y]
    have hinv := mul_regularInv (d0Tgt_mobDen_isUnit Q x k)
    linear_combination algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobNum Q x k) * hinv
  have hmap := map_d0TgtL1Num hMA x (IsScalarTower.toAlgHom K (D0TgtRing K) (D0TgtLoc Q x)) y hy
  simp only [IsScalarTower.coe_toAlgHom'] at hmap
  rw [hmap]; congr 1
  rw [d0SrcToTgtLoc, aeval_rename]
  apply congrArg (fun f ↦ (aeval (R := K)) f (lowA7 Q x))
  funext i
  by_cases hi : i.val < 4
  · have hlt : (lowVarIdx 0 i).val < 8 :=
      (show ∀ i : Fin 7, i.val < 4 → (lowVarIdx 0 i).val < 8 by decide) i hi
    simp [hi, hlt]
  · have hge : ¬ (lowVarIdx 0 i).val < 8 :=
      (show ∀ i : Fin 7, ¬ i.val < 4 → ¬ (lowVarIdx 0 i).val < 8 by decide) i hi
    have hk : (⟨10 - (lowVarIdx 0 i).val, by omega⟩ : Fin 3) = ⟨i.val - 4, by omega⟩ :=
      d0LowVar0_priv_idx i hi
    simp only [Function.comp_apply, hi, hge, ↓reduceDIte, y, hk]

theorem d0SrcToTgtLoc_srcDen_isUnit [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    IsUnit (d0SrcToTgtLoc Q x (d0SrcDen Q x)) := by
  rw [d0SrcDen, map_mul, map_prod, map_prod]
  apply IsUnit.mul
  · refine IsUnit.prod_iff.mpr fun m _ ↦ ?_
    cases m using Fin.cases with
    | zero =>
      have hL1_u : IsUnit ((∏ k : Fin 3, algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDen Q x k)) *
          d0SrcToTgtLoc Q x (rename (lowVarIdx 0) (lowA7 Q x))) := by
        rw [d0SrcToTgtLoc_lowA7_zero hMA x]; exact d0Tgt_L1Num_isUnit Q x
      exact isUnit_of_mul_isUnit_right hL1_u
    | succ k =>
      rw [d0SrcToTgtLoc_lowA7_succ hMA x k, map_neg]
      exact (d0Tgt_mobDisc_isUnit Q x k).neg.mul (isUnit_regularInv _)
  · refine IsUnit.prod_iff.mpr fun k _ ↦ ?_
    rw [d0SrcDisc, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
      d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
      d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_evalZeroVar 4 (lowB7 Q x)),
      d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_evalZeroVar 4 (lowA7 Q x)),
      d0SrcToTgtLoc_rename_nonPriv Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4))]
    have heq : algebraMap _ _ (d0MobA Q x k) * algebraMap _ _ (d0MobD Q x k) -
        algebraMap _ _ (d0MobB Q x k) * algebraMap _ _ (d0MobC Q x k) =
        algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDisc Q x k) := by
      simp [d0MobDisc]
    rw [← d0MobA, ← d0MobB, ← d0MobC, ← d0MobD, heq]
    exact d0Tgt_mobDisc_isUnit Q x k

/-- Forward `K`-algebra hom `D0SrcLoc Q x →ₐ[K] D0TgtLoc Q x`. -/
def d0ChartFwd [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    D0SrcLoc Q x →ₐ[K] D0TgtLoc Q x :=
  awayLiftAlgHom (d0SrcDen Q x) (d0SrcToTgtLoc Q x) (d0SrcToTgtLoc_srcDen_isUnit hMA x)

/-- Backward map sends `d0MobMap k` to `lowVarIdx k.succ` (off slot 4). -/
theorem d0TgtToSrcLoc_mob (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 3)
    {P : MvPolynomial (Fin 7) K} (h4 : (4 : Fin 7) ∉ P.vars) :
    d0TgtToSrcLoc Q x (aeval (d0MobMap k) P) =
      algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) P) := by
  rw [d0TgtToSrcLoc, ← AlgHom.comp_apply, comp_aeval,
    ← IsScalarTower.coe_toAlgHom' (R := K) (S := D0Ring K) (A := D0SrcLoc Q x)]
  change aeval _ P = ((IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x)).comp (rename (lowVarIdx k.succ))) P
  rw [show (IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x)).comp (rename (lowVarIdx k.succ)) =
    aeval (fun a : Fin 7 ↦ algebraMap (D0Ring K) (D0SrcLoc Q x) (X (lowVarIdx k.succ a))) from by
      apply MvPolynomial.algHom_ext; intro a; simp]
  refine aeval_congr_vars fun a ha ↦ ?_
  have ha4 : a ≠ 4 := fun h ↦ h4 (h ▸ ha)
  have hlt := d0NonPriv_lowVarIdx_succ k a ha4
  simp only [d0MobMap, ha4, ↓reduceIte, aeval_X]
  have hback (j : Fin 11) (hj : j.val < 8) :
      Sum.elim (fun i : Fin 7 ↦ d0UpLoc Q x 0 (X i))
        (fun l : Fin 4 ↦ algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0FibreIdx l)))
        (d0NonPrivToTgt j) = algebraMap (D0Ring K) (D0SrcLoc Q x) (X j) := by
    fin_cases j <;> try (dsimp at hj; omega)
    all_goals simp [d0NonPrivToTgt, d0FibreIdx, d0UpLoc, upDirectIdx]
  exact hback (lowVarIdx k.succ a) hlt

theorem d0TgtToSrcLoc_mobDen [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (k : Fin 3) :
    d0TgtToSrcLoc Q x (d0MobDen Q x k) =
      algebraMap (D0Ring K) (D0SrcLoc Q x) (-d0SrcDisc Q x k) *
        regularInv (d0Src_lowA7_isUnit Q x k.succ) := by
  rw [d0MobDen, map_add, map_mul, d0MobA, d0MobC,
    d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4))]
  have hX : d0TgtToSrcLoc Q x (X (.inl (Fin.natAdd 4 k))) =
      algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x k.succ) := by
    simp only [d0TgtToSrcLoc, aeval_X, Sum.elim_inl, d0UpLoc]
    have huf : upSolveFace 0 k = k.succ := (show ∀ k : Fin 3, upSolveFace 0 k = k.succ by decide) k
    simp [huf]
  rw [hX]
  have hinv := mul_regularInv (d0Src_lowA7_isUnit Q x k.succ)
  apply (d0Src_lowA7_isUnit Q x k.succ).mul_left_cancel
  have hlinA := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowA7_le_one hMA x 4)
  have hlinB := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowB7_le_one hMA x 4)
  have hrA := congrArg (rename (lowVarIdx k.succ)) hlinA
  have hrB := congrArg (rename (lowVarIdx k.succ)) hlinB
  simp only [map_add, map_mul] at hrA hrB
  calc algebraMap _ _ (rename (lowVarIdx k.succ) (lowA7 Q x)) *
        (algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
          (algebraMap _ _ (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
            regularInv (d0Src_lowA7_isUnit Q x k.succ)) +
          algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x))))
      = algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
          algebraMap _ _ (-rename (lowVarIdx k.succ) (lowB7 Q x)) +
        algebraMap _ _ (rename (lowVarIdx k.succ) (lowA7 Q x)) *
          algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x))) := by
        linear_combination (algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
          algebraMap _ _ (-rename (lowVarIdx k.succ) (lowB7 Q x))) * hinv
    _ = algebraMap _ _ (-d0SrcDisc Q x k) := by
        rw [← map_mul, ← map_mul, ← map_add]
        congr 1; unfold d0SrcDisc; simp only [map_sub, map_mul]
        linear_combination
          -rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x)) * hrB +
          rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x)) * hrA
    _ = algebraMap _ _ (rename (lowVarIdx k.succ) (lowA7 Q x)) *
          (algebraMap _ _ (-d0SrcDisc Q x k) * regularInv (d0Src_lowA7_isUnit Q x k.succ)) := by
        linear_combination -algebraMap _ _ (-d0SrcDisc Q x k) * hinv

theorem d0TgtToSrcLoc_mobNum [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (k : Fin 3) :
    d0TgtToSrcLoc Q x (d0MobNum Q x k) =
      d0TgtToSrcLoc Q x (d0MobDen Q x k) *
        algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0PrivIdx k)) := by
  rw [d0MobNum, d0MobDen, map_neg, map_add, map_mul, map_add, map_mul,
    d0MobA, d0MobB, d0MobC, d0MobD,
    d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
    d0TgtToSrcLoc_mob Q x k (notMem_vars_evalZeroVar 4 (lowA7 Q x)),
    d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4)),
    d0TgtToSrcLoc_mob Q x k (notMem_vars_evalZeroVar 4 (lowB7 Q x))]
  have hX : d0TgtToSrcLoc Q x (X (.inl (Fin.natAdd 4 k))) =
      algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x k.succ) := by
    simp only [d0TgtToSrcLoc, aeval_X, Sum.elim_inl, d0UpLoc]
    have huf : upSolveFace 0 k = k.succ := (show ∀ k : Fin 3, upSolveFace 0 k = k.succ by decide) k
    simp [huf]
  rw [hX]
  have hinv := mul_regularInv (d0Src_lowA7_isUnit Q x k.succ)
  apply (d0Src_lowA7_isUnit Q x k.succ).mul_left_cancel
  have hpriv : lowVarIdx k.succ 4 = d0PrivIdx k := by fin_cases k <;> rfl
  have hrA := congrArg (rename (lowVarIdx k.succ)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowA7_le_one hMA x 4))
  have hrB := congrArg (rename (lowVarIdx k.succ)) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_lowB7_le_one hMA x 4))
  simp only [map_add, map_mul, rename_X, hpriv] at hrA hrB
  have hR : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x)) *
      (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x k.succ)) =
      algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) := by
    linear_combination algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) * hinv
  have hLHS : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x)) *
      -(algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowA7 Q x))) *
        (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x k.succ)) +
        algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowB7 Q x)))) =
      algebraMap (D0Ring K) (D0SrcLoc Q x)
        (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowA7 Q x)) * rename (lowVarIdx k.succ) (lowB7 Q x) -
         rename (lowVarIdx k.succ) (lowA7 Q x) * rename (lowVarIdx k.succ) (evalZeroVar 4 (lowB7 Q x))) := by
    simp only [map_sub, map_mul]
    have hR' : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x)) *
        (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x k.succ)) =
        -algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowB7 Q x)) := by
      simpa only [map_neg] using hR
    linear_combination -algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowA7 Q x))) * hR'
  have hRHS : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x)) *
      ((algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
        (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x k.succ)) +
        algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x)))) *
        algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0PrivIdx k))) =
      algebraMap (D0Ring K) (D0SrcLoc Q x)
        ((-rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x)) * rename (lowVarIdx k.succ) (lowB7 Q x) +
          rename (lowVarIdx k.succ) (lowA7 Q x) * rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x))) * X (d0PrivIdx k)) := by
    have hR' : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x)) *
        (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x k.succ)) =
        -algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowB7 Q x)) := by
      simpa only [map_neg] using hR
    simp only [map_mul, map_add, map_neg] at hR' ⊢
    linear_combination (algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
      algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0PrivIdx k))) * hR'
  rw [hLHS, hRHS]; congr 1
  linear_combination
    rename (lowVarIdx k.succ) (lowB7 Q x) * hrA.symm -
    rename (lowVarIdx k.succ) (lowA7 Q x) * hrB.symm

theorem d0TgtToSrcLoc_tgtDen_isUnit [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) :
    IsUnit (d0TgtToSrcLoc Q x (d0TgtDen Q x)) := by
  have hden (k : Fin 3) : IsUnit (d0TgtToSrcLoc Q x (d0MobDen Q x k)) := by
    rw [d0TgtToSrcLoc_mobDen hMA x k, map_neg]
    exact (d0Src_disc_isUnit Q x k).neg.mul (isUnit_regularInv _)
  have hdisc (k : Fin 3) : IsUnit (d0TgtToSrcLoc Q x (d0MobDisc Q x k)) := by
    rw [d0MobDisc, map_sub, map_mul, map_mul, d0MobA, d0MobB, d0MobC, d0MobD,
      d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowA7_le_one hMA x 4)),
      d0TgtToSrcLoc_mob Q x k (notMem_vars_evalZeroVar 4 (lowB7 Q x)),
      d0TgtToSrcLoc_mob Q x k (notMem_vars_evalZeroVar 4 (lowA7 Q x)),
      d0TgtToSrcLoc_mob Q x k (notMem_vars_pderiv_of_deg1 (degreeOf_lowB7_le_one hMA x 4))]
    have heq : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (pderiv 4 (lowA7 Q x))) *
          algebraMap _ _ (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowB7 Q x))) -
        algebraMap _ _ (rename (lowVarIdx k.succ) (evalZeroVar 4 (lowA7 Q x))) *
          algebraMap _ _ (rename (lowVarIdx k.succ) (pderiv 4 (lowB7 Q x))) =
        algebraMap (D0Ring K) (D0SrcLoc Q x) (d0SrcDisc Q x k) := by
      simp [d0SrcDisc]
    rw [heq]; exact d0Src_disc_isUnit Q x k
  have hL1 : IsUnit (d0TgtToSrcLoc Q x (d0TgtL1Num Q x)) := by
    have hmap := map_d0TgtL1Num hMA x (d0TgtToSrcLoc Q x)
      (fun k ↦ algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0PrivIdx k)))
      (fun k ↦ (d0TgtToSrcLoc_mobNum hMA x k).symm)
    rw [hmap]
    refine (IsUnit.prod_iff.mpr fun k _ ↦ hden k).mul ?_
    have haev : aeval (fun i : Fin 7 ↦
        if hi : i.val < 4 then d0TgtToSrcLoc Q x (X (d0NonPrivToTgt (lowVarIdx 0 i)))
        else algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0PrivIdx ⟨i.val - 4, by omega⟩))) (lowA7 Q x) =
        algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx 0) (lowA7 Q x)) := by
      change aeval _ (lowA7 Q x) = ((IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x)).comp (rename (lowVarIdx 0))) (lowA7 Q x)
      rw [show (IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x)).comp (rename (lowVarIdx 0)) =
        aeval (fun i : Fin 7 ↦ algebraMap (D0Ring K) (D0SrcLoc Q x) (X (lowVarIdx 0 i))) from by
          apply MvPolynomial.algHom_ext; intro i; simp]
      apply congrArg (fun f ↦ (aeval (R := K)) f (lowA7 Q x))
      funext i
      fin_cases i <;>
        simp [d0TgtToSrcLoc, d0NonPrivToTgt, d0FibreIdx, d0PrivIdx, d0UpLoc, lowVarIdx, upDirectIdx]
    rw [haev]; exact d0Src_lowA7_isUnit Q x 0
  rw [d0TgtDen, map_mul, map_mul, map_prod, map_prod]
  exact ((IsUnit.prod_iff.mpr fun k _ ↦ hden k).mul (IsUnit.prod_iff.mpr fun k _ ↦ hdisc k)).mul hL1

/-- Backward `K`-algebra hom `D0TgtLoc Q x →ₐ[K] D0SrcLoc Q x`. -/
def d0ChartBwd [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    D0TgtLoc Q x →ₐ[K] D0SrcLoc Q x :=
  awayLiftAlgHom (d0TgtDen Q x) (d0TgtToSrcLoc Q x) (d0TgtToSrcLoc_tgtDen_isUnit hMA x)

/-- **1-Step Diagonal Face-1 Local Chart Equivalence `D0SrcLoc Q x ≃ₐ[K] D0TgtLoc Q x`.** -/
def d0ChartEquiv [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    D0SrcLoc Q x ≃ₐ[K] D0TgtLoc Q x :=
  AlgEquiv.ofAlgHom (d0ChartFwd hMA x) (d0ChartBwd hMA x)
    (by
      apply awayAlgHom_ext (d0TgtDen Q x)
      intro P
      change d0ChartFwd hMA x (d0ChartBwd hMA x (algebraMap _ _ P)) = algebraMap _ _ P
      have hcomp : (d0ChartFwd hMA x).comp (d0TgtToSrcLoc Q x) =
          IsScalarTower.toAlgHom K (D0TgtRing K) (D0TgtLoc Q x) := by
        apply MvPolynomial.algHom_ext; rintro (i | j)
        · simp only [AlgHom.comp_apply, d0TgtToSrcLoc, aeval_X, Sum.elim_inl,
            IsScalarTower.coe_toAlgHom']
          by_cases hi : i.val < 4
          · simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte, d0ChartFwd, awayLiftAlgHom_algebraMap]
            have hlt : (upDirectIdx 0 ⟨i.val, hi⟩).val < 8 :=
              (show ∀ i : Fin 7, (hi : i.val < 4) → (upDirectIdx 0 ⟨i.val, hi⟩).val < 8 by decide) i hi
            have hinv : d0NonPrivToTgt (upDirectIdx 0 ⟨i.val, hi⟩) = .inl i :=
              (show ∀ i : Fin 7, (hi : i.val < 4) → d0NonPrivToTgt (upDirectIdx 0 ⟨i.val, hi⟩) = .inl i by decide) i hi
            simp [d0SrcToTgtLoc, hlt, hinv]
          · simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte, map_mul]
            set k : Fin 3 := ⟨i.val - 4, by omega⟩
            have hik : i = Fin.natAdd 4 k := Fin.ext (by dsimp [k]; omega)
            have huf : upSolveFace 0 k = k.succ :=
              (show ∀ k : Fin 3, upSolveFace 0 k = k.succ by decide) k
            rw [huf]
            have hB : d0ChartFwd hMA x (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx k.succ) (lowB7 Q x))) =
                algebraMap (D0TgtRing K) (D0TgtLoc Q x) (-(d0MobDisc Q x k * X (.inl (Fin.natAdd 4 k)))) *
                  regularInv (d0Tgt_mobDen_isUnit Q x k) := by
              rw [d0ChartFwd, awayLiftAlgHom_algebraMap, map_neg, d0SrcToTgtLoc_lowB7_succ hMA x k,
                map_neg, neg_mul]
            have hA_eq : d0ChartFwd hMA x (algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx k.succ) (lowA7 Q x))) =
                algebraMap (D0TgtRing K) (D0TgtLoc Q x) (-d0MobDisc Q x k) *
                  regularInv (d0Tgt_mobDen_isUnit Q x k) := by
              rw [d0ChartFwd, awayLiftAlgHom_algebraMap, d0SrcToTgtLoc_lowA7_succ hMA x k]
            have hinv := congrArg (d0ChartFwd hMA x) (mul_regularInv (d0Src_lowA7_isUnit Q x k.succ))
            rw [map_mul, map_one, hA_eq] at hinv
            rw [hB, hik]
            have hu : IsUnit (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (-d0MobDisc Q x k) *
                regularInv (d0Tgt_mobDen_isUnit Q x k)) := by
              rw [map_neg]; exact (d0Tgt_mobDisc_isUnit Q x k).neg.mul (isUnit_regularInv _)
            apply hu.mul_left_cancel
            set u_den := regularInv (d0Tgt_mobDen_isUnit Q x k)
            set u_src := d0ChartFwd hMA x (regularInv (d0Src_lowA7_isUnit Q x k.succ))
            set Dk := algebraMap (D0TgtRing K) (D0TgtLoc Q x) (d0MobDisc Q x k)
            set Xk := algebraMap (D0TgtRing K) (D0TgtLoc Q x) (X (.inl (Fin.natAdd 4 k)))
            have hinv' : (-Dk * u_den) * u_src = 1 := by simpa only [map_neg] using hinv
            simp only [map_neg, map_mul]
            change (-Dk * u_den) * ((-(Dk * Xk) * u_den) * u_src) = (-Dk * u_den) * Xk
            rw [show (-Dk * u_den) * ((-(Dk * Xk) * u_den) * u_src) =
              (-(Dk * Xk) * u_den) * ((-Dk * u_den) * u_src) by ring, hinv', mul_one]
            ring
        · simp only [AlgHom.comp_apply, d0TgtToSrcLoc, aeval_X, Sum.elim_inr, d0ChartFwd,
            awayLiftAlgHom_algebraMap, IsScalarTower.coe_toAlgHom']
          have hlt : (d0FibreIdx j).val < 8 := by fin_cases j <;> decide
          have hinv : d0NonPrivToTgt (d0FibreIdx j) = .inr j := by fin_cases j <;> rfl
          simp [d0SrcToTgtLoc, hlt, hinv]
      rw [d0ChartBwd, awayLiftAlgHom_algebraMap]
      exact congrArg (fun f : D0TgtRing K →ₐ[K] D0TgtLoc Q x ↦ f P) hcomp)
    (by
      apply awayAlgHom_ext (d0SrcDen Q x)
      intro P
      change d0ChartBwd hMA x (d0ChartFwd hMA x (algebraMap _ _ P)) = algebraMap _ _ P
      have hcomp : (d0ChartBwd hMA x).comp (d0SrcToTgtLoc Q x) =
          IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x) := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.comp_apply, d0SrcToTgtLoc, aeval_X, IsScalarTower.coe_toAlgHom']
        by_cases hj : j.val < 8
        · simp only [hj, ↓reduceDIte, d0ChartBwd, awayLiftAlgHom_algebraMap, d0TgtToSrcLoc, aeval_X]
          fin_cases j <;> try (dsimp at hj; omega)
          all_goals simp [d0NonPrivToTgt, d0FibreIdx, d0UpLoc, upDirectIdx]
        · simp only [hj, ↓reduceDIte, map_mul]
          set k : Fin 3 := ⟨10 - j.val, by omega⟩
          have hj_eq : d0PrivIdx k = j := d0PrivIdx_of_ge8 j hj
          rw [d0ChartBwd, awayLiftAlgHom_algebraMap, d0TgtToSrcLoc_mobNum hMA x k, hj_eq]
          have hinv := congrArg (d0ChartBwd hMA x) (mul_regularInv (d0Tgt_mobDen_isUnit Q x k))
          rw [map_mul, map_one, d0ChartBwd, awayLiftAlgHom_algebraMap] at hinv
          linear_combination algebraMap (D0Ring K) (D0SrcLoc Q x) (X j) * hinv
      rw [d0ChartFwd, awayLiftAlgHom_algebraMap]
      exact congrArg (fun f : D0Ring K →ₐ[K] D0SrcLoc Q x ↦ f P) hcomp)

/-- Forward chart sends `d0UpLoc Q x 0 P` to `algebraMap (rename Sum.inl P)` in `D0TgtLoc Q x`! -/
theorem d0ChartFwd_d0UpLoc_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (P : MvPolynomial (Fin 7) K) :
    d0ChartFwd hMA x (d0UpLoc Q x 0 P) =
      algebraMap (D0TgtRing K) (D0TgtLoc Q x) (rename Sum.inl P) := by
  have h1 : (d0ChartFwd hMA x).comp (d0UpLoc Q x 0) =
      (IsScalarTower.toAlgHom K (D0TgtRing K) (D0TgtLoc Q x)).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext; intro i
    have hinv := (d0ChartEquiv hMA x).apply_symm_apply
      (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (X (.inl i)))
    simpa [d0ChartEquiv, d0ChartBwd, d0TgtToSrcLoc] using hinv
  exact congrArg (fun f : MvPolynomial (Fin 7) K →ₐ[K] D0TgtLoc Q x ↦ f P) h1

/-- Base-point evaluation compatibility across `d0ChartEquiv`. -/
theorem d0TgtAtBase_comp_d0ChartFwd [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (z : D0SrcLoc Q x) :
    d0TgtAtBase hMA hΔ hα hA hg1 (d0ChartFwd hMA x z) =
      d0SrcAtBase hMA hΔ hα hA hg1 z := by
  have hcomp : (d0TgtAtBase hMA hΔ hα hA hg1).comp (d0ChartFwd hMA x) =
      d0SrcAtBase hMA hΔ hα hA hg1 := by
    apply awayAlgHom_ext (d0SrcDen Q x); intro P
    simp only [AlgHom.comp_apply, d0ChartFwd, d0SrcAtBase, awayLiftAlgHom_algebraMap]
    have hpoly : (d0TgtAtBase hMA hΔ hα hA hg1).comp (d0SrcToTgtLoc Q x) = aeval (d0BasePt x) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, d0SrcToTgtLoc, aeval_X]
      by_cases hj : j.val < 8
      · simp only [hj, ↓reduceDIte, d0TgtAtBase, awayLiftAlgHom_algebraMap, aeval_X]
        exact d0BaseTgt_nonPriv hMA hΔ hα hA j hj
      · simp only [hj, ↓reduceDIte, map_mul, d0TgtAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval]
        set k : Fin 3 := ⟨10 - j.val, by omega⟩
        have hj_u : d0BasePt x j = uLow x 4 := by
          rw [d0LowVarSucc_of_ge8 j hj, uLow_eq_d0BasePt_lowVarIdx]
        rw [hj_u, eval_d0BaseTgt_d0MobNum hMA hΔ hα hA k]
        have hinv := congrArg (d0TgtAtBase hMA hΔ hα hA hg1) (mul_regularInv (d0Tgt_mobDen_isUnit Q x k))
        simp only [map_mul, map_one, d0TgtAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval] at hinv
        linear_combination uLow x 4 * hinv
    exact congrArg (fun f : D0Ring K →ₐ[K] K ↦ f P) hpoly
  exact congrArg (fun f : D0SrcLoc Q x →ₐ[K] K ↦ f z) hcomp

/-- `IsRelPrime` lifts from `MvPolynomial (Fin 7) K` to `D0TgtRing K` via `rename Sum.inl`. -/
theorem isRelPrime_rename_inl {a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b) :
    IsRelPrime (rename Sum.inl a : D0TgtRing K) (rename Sum.inl b : D0TgtRing K) := by
  let e : D0TgtRing K ≃ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) :=
    (renameEquiv K (Equiv.sumComm (Fin 7) (Fin 4))).trans (sumAlgEquiv K (Fin 4) (Fin 7))
  have he_C (P : MvPolynomial (Fin 7) K) : e (rename Sum.inl P) = C P := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [e, sumAlgEquiv_C_inl]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, rename_X, ih, map_mul]
      congr 1
      simp [e]
  intro d hdA hdB
  have h1 : e d ∣ C a := he_C a ▸ map_dvd e hdA
  have h2 : e d ∣ C b := he_C b ▸ map_dvd e hdB
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hdeg_i (i : Fin 4) : (e d).degreeOf i = 0 := by
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · exfalso
        have hunit : IsUnit (X (0 : Fin 7) : MvPolynomial (Fin 7) K) :=
          hcop (by rw [ha0]; exact dvd_zero _) (by rw [hb0]; exact dvd_zero _)
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
        have he0 := congrArg (eval (0 : Fin 7 → K)) hw
        simp at he0
      · have hv0 : v ≠ 0 := fun h ↦ hb0 (by
          have := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hv
          simp [h] at this; exact this)
        have hd0 : e d ≠ 0 := fun h ↦ hb0 (by
          have := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hv
          simp [h] at this; exact this)
        have hmul : (e d * v).degreeOf i = (e d).degreeOf i + v.degreeOf i :=
          degreeOf_mul_eq hd0 hv0
        rw [← hv, MvPolynomial.degreeOf_C] at hmul; omega
    · have hu0 : u ≠ 0 := fun h ↦ ha0 (by
        have := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hu
        simp [h] at this; exact this)
      have hd0 : e d ≠ 0 := fun h ↦ ha0 (by
        have := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hu
        simp [h] at this; exact this)
      have hmul : (e d * u).degreeOf i = (e d).degreeOf i + u.degreeOf i :=
        degreeOf_mul_eq hd0 hu0
      rw [← hu, MvPolynomial.degreeOf_C] at hmul; omega
  have hed_C : e d = C ((e d).coeff 0) := by
    apply MvPolynomial.ext; intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
      by_contra hne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
      have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle := MvPolynomial.le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hne)
      rw [hdeg_i i] at hle; omega
  have hd_dvd_a : (e d).coeff 0 ∣ a := by
    refine ⟨u.coeff 0, ?_⟩
    have hc := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hu
    rw [MvPolynomial.coeff_C, ite_eq_left rfl, hed_C, MvPolynomial.coeff_C_mul] at hc
    exact hc
  have hd_dvd_b : (e d).coeff 0 ∣ b := by
    refine ⟨v.coeff 0, ?_⟩
    have hc := congrArg (fun p : MvPolynomial (Fin 4) (MvPolynomial (Fin 7) K) ↦ p.coeff 0) hv
    rw [MvPolynomial.coeff_C, ite_eq_left rfl, hed_C, MvPolynomial.coeff_C_mul] at hc
    exact hc
  have hu0 : IsUnit ((e d).coeff 0) := hcop hd_dvd_a hd_dvd_b
  have he_u : IsUnit (e d) := by rw [hed_C]; exact hu0.map C
  obtain ⟨w, hw⟩ := he_u
  exact isUnit_iff_exists_inv.mpr ⟨e.symm w.inv, by
    apply e.injective; rw [map_mul, map_one, e.apply_symm_apply, ← hw]; exact w.val_inv⟩

/-- **`IsRelPrime` preservation across `Localization.Away` of a UFD.** -/
theorem isRelPrime_away {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b d : R} (hd : d ≠ 0) (hcop : IsRelPrime a b) :
    IsRelPrime (algebraMap R (Localization.Away d) a) (algebraMap R (Localization.Away d) b) := by
  let _ : IsDomain (Localization.Away d) := isDomain_away hd
  intro g hga hgb
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hrg⟩ := IsLocalization.surj (Submonoid.powers d) g
  have hgu : IsUnit (algebraMap R (Localization.Away d) (d ^ k)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k
  suffices hr_u : IsUnit (algebraMap R (Localization.Away d) r) by
    have : IsUnit (g * algebraMap R (Localization.Away d) (d ^ k)) := hrg ▸ hr_u
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨ua, hua⟩ := hga
  obtain ⟨ub, hub⟩ := hgb
  obtain ⟨⟨ra, ⟨_, ka, rfl⟩⟩, hra⟩ := IsLocalization.surj (Submonoid.powers d) ua
  obtain ⟨⟨rb, ⟨_, kb, rfl⟩⟩, hrb⟩ := IsLocalization.surj (Submonoid.powers d) ub
  have ha_eq : a * d ^ (k + ka) = r * ra := by
    have hmul : algebraMap R (Localization.Away d) (a * d ^ (k + ka)) =
        algebraMap R (Localization.Away d) (r * ra) := by
      rw [map_mul, pow_add, map_mul, map_mul, ← hrg, ← hra, hua]; ring
    exact IsLocalization.injective (Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd) hmul
  have hb_eq : b * d ^ (k + kb) = r * rb := by
    have hmul : algebraMap R (Localization.Away d) (b * d ^ (k + kb)) =
        algebraMap R (Localization.Away d) (r * rb) := by
      rw [map_mul, pow_add, map_mul, map_mul, ← hrg, ← hrb, hub]; ring
    exact IsLocalization.injective (Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd) hmul
  have hr_ne : r ≠ 0 := by
    intro hr0; rw [hr0, zero_mul] at ha_eq hb_eq
    have ha0 : a = 0 := (mul_eq_zero.mp ha_eq).resolve_right (pow_ne_zero _ hd)
    have hb0 : b = 0 := (mul_eq_zero.mp hb_eq).resolve_right (pow_ne_zero _ hd)
    exact (hcop (ha0 ▸ dvd_zero (0 : R)) (hb0 ▸ dvd_zero (0 : R))).ne_zero rfl
  obtain ⟨fs, hfs_irr, hfs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors r hr_ne
  obtain ⟨u_ass, hu_ass⟩ := hfs_ass
  rw [← hu_ass, map_mul, map_multiset_prod]
  refine IsUnit.mul ?_ (u_ass.isUnit.map _)
  have hprod_u : ∀ s : Multiset R, (∀ p ∈ s, IsUnit (algebraMap R (Localization.Away d) p)) →
      IsUnit (s.map (algebraMap R (Localization.Away d))).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons p t ih =>
      intro hall
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hall p (Multiset.mem_cons_self p t)).mul
        (ih fun q hq ↦ hall q (Multiset.mem_cons_of_mem hq))
  refine hprod_u fs fun p hp ↦ ?_
  have hp_prime : Prime p := hfs_irr p hp
  have hp_dvd_r : p ∣ r := by
    rw [← hu_ass]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hp) _
  have hp_a : p ∣ a * d ^ (k + ka) := ha_eq ▸ hp_dvd_r.trans (dvd_mul_right r ra)
  have hp_b : p ∣ b * d ^ (k + kb) := hb_eq ▸ hp_dvd_r.trans (dvd_mul_right r rb)
  have hp_d : p ∣ d := by
    rcases hp_prime.dvd_or_dvd hp_a with hpa | hpd
    · rcases hp_prime.dvd_or_dvd hp_b with hpb | hpd
      · exact absurd (hcop hpa hpb) hp_prime.not_isUnit
      · exact hp_prime.dvd_of_dvd_pow hpd
    · exact hp_prime.dvd_of_dvd_pow hpd
  exact IsLocalization.Away.isUnit_of_dvd d hp_d

/-- **Face-1 Pullback Coprimality & Non-Dead Face Factorization (`d0_factor_of_nondead`):**
If `upA7 = h * a`, `upB7 = h * b` with `IsRelPrime a b` in `MvPolynomial (Fin 7) K`, and face `c`
is non-dead (`aeval (d0UpCoord Q x c) h ≠ 0`), then there exists `g_c : D0SrcLoc Q x` with
`d0UpLoc Q x c a = g_c * d0UpLoc Q x 0 a` and `d0UpLoc Q x c b = g_c * d0UpLoc Q x 0 b`! -/
theorem d0_factor_of_nondead [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0)
    {h a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b)
    (hupA : upA7 Q x = h * a) (hupB : upB7 Q x = h * b)
    (c : Fin 4) (hnondead : aeval (d0UpCoord Q x c) h ≠ 0)
    (hnondead0 : aeval (d0UpCoord Q x 0) h ≠ 0) :
    ∃ g_c : D0SrcLoc Q x,
      d0UpLoc Q x c a = g_c * d0UpLoc Q x 0 a ∧
      d0UpLoc Q x c b = g_c * d0UpLoc Q x 0 b := by
  have hcross_loc : d0UpLoc Q x 0 a * d0UpLoc Q x c b = d0UpLoc Q x c a * d0UpLoc Q x 0 b := by
    apply d0SrcLocToFrac_injective hMA hΔ hα hA hg1
    simp only [map_mul, ← AlgHom.comp_apply, d0SrcLocToFrac_comp_d0UpLoc hMA hΔ hα hA hg1]
    have hcr := d0_rat_cross hMA hC hΔ hα hA 0 c
    rw [hupA, hupB, map_mul, map_mul, map_mul, map_mul] at hcr
    apply mul_left_cancel₀ (mul_ne_zero hnondead0 hnondead)
    linear_combination hcr
  have hcop_tgt : IsRelPrime (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (rename Sum.inl a))
      (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (rename Sum.inl b)) :=
    isRelPrime_away (d0TgtDen_ne_zero hMA hΔ hα hA hg1) (isRelPrime_rename_inl hcop)
  have hcop_src : IsRelPrime (d0UpLoc Q x 0 a) (d0UpLoc Q x 0 b) := by
    intro d hda hdb
    have h1 := map_dvd (d0ChartFwd hMA x) hda
    have h2 := map_dvd (d0ChartFwd hMA x) hdb
    rw [d0ChartFwd_d0UpLoc_zero hMA x] at h1 h2
    have hu := hcop_tgt h1 h2
    obtain ⟨w, hw⟩ := hu
    exact isUnit_iff_exists_inv.mpr ⟨d0ChartBwd hMA x w.inv, by
      have hback := (d0ChartEquiv hMA x).symm_apply_apply d
      change d0ChartBwd hMA x (d0ChartFwd hMA x d) = d at hback
      rw [← hback, ← map_mul, ← hw, w.val_inv, map_one]⟩
  by_cases ha0 : d0UpLoc Q x 0 a = 0
  · have hu_b : IsUnit (d0UpLoc Q x 0 b) := hcop_src (by rw [ha0]; exact dvd_zero _) dvd_rfl
    have ha_c : d0UpLoc Q x c a = 0 := by
      rw [ha0, zero_mul] at hcross_loc
      exact (hu_b.mul_left_eq_zero).mp hcross_loc.symm
    refine ⟨d0UpLoc Q x c b * regularInv hu_b, by rw [ha0, ha_c, mul_zero], ?_⟩
    have hinv := mul_regularInv hu_b
    linear_combination -d0UpLoc Q x c b * hinv
  · obtain ⟨g_c, hg_c⟩ := hcop_src.dvd_of_dvd_mul_right ⟨d0UpLoc Q x c b, hcross_loc.symm⟩
    refine ⟨g_c, by linear_combination hg_c, ?_⟩
    let _ : IsDomain (D0SrcLoc Q x) := isDomain_away (d0SrcDen_ne_zero hMA hΔ hα hA hg1)
    apply mul_left_cancel₀ ha0
    linear_combination hcross_loc + d0UpLoc Q x 0 b * hg_c

end D0LocalChart

/-! ## Section 3. Reduced Theorem N12 on `𝒟₀` (`d0_n12_g2_unit_of_nondead`) -/

section D0ReducedN12

variable {K : Type*} [Field K]

/-- 8-variable swap-invariant coordinate ring `K[Δ₁₂ ∩ 𝒟₀]`. -/
abbrev D0Delta8Ring (K : Type*) [Field K] := MvPolynomial (Fin 8) K
abbrev D0Delta8Frac (K : Type*) [Field K] := FractionRing (D0Delta8Ring K)

/-- Adjacent `1 ↔ 2` swap quotient map `Fin 11 → Fin 8` on `𝒟₀`:
merges `1 ↔ 2` (`y₀₁ ↔ y₀₂`), `6 ↔ 8` (`y₀₁₃ ↔ y₀₂₃`), `7 ↔ 9` (`y₀₁₄ ↔ y₀₂₄`). -/
def d0Swap8 : Fin 11 → Fin 8 := ![0, 1, 1, 2, 3, 4, 5, 6, 5, 6, 7]

/-- Representative section `Fin 8 → Fin 11` of `d0Swap8`. -/
def d0Swap8Rep : Fin 8 → Fin 11 := ![0, 1, 3, 4, 5, 6, 7, 10]

/-- Lower face `m : Fin 4` variable indices on `Δ₁₂`. -/
def d0Low8 (m : Fin 4) (i : Fin 7) : Fin 8 := d0Swap8 (lowVarIdx m i)

/-- The 4 direct `U₁` (= `U₂`) coordinates on `Δ₁₂`: `![1, 4, 5, 6]`. -/
def d0Direct8 : Fin 4 → Fin 8 := ![1, 4, 5, 6]

/-- The 5 independent coordinates `(s₀, w₀₁, w₀₂, w₀₃, l₁)` = `(X 1, X 4, X 5, X 6, z₂)` on `Δ₁₂`. -/
def d0Indep5Rows : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
def d0Indep5Cols : Fin 5 → Fin 8 := ![1, 4, 5, 6, 7]

/-- The 6 dependent coordinates `(0, 1, 2, 3, 5, 4)` = `(X 1, X 4, X 5, X 6, z₃, z₂)` on `Δ₁₂`. -/
def d0Dep6Rows : Fin 6 → Fin 7 := ![0, 1, 2, 3, 5, 4]
def d0Dep6Cols (col : Fin 8) : Fin 6 → Fin 8 := ![1, 4, 5, 6, col, 7]

/-- The 3 retained `Δ₁₂` coordinates of `z₃`: `![1, 4, 6]` (`y₀₁=y₀₂, y₀₁₂, y₀₁₄=y₀₂₄`). -/
def d0Red3 : Fin 3 → Fin 8 := ![1, 4, 6]

/-- The 3 upper-face direct slots matching `d0Red3`: `![0, 1, 3]` (`s₀, w₀₁, w₀₃`). -/
def d0UpperRead3 : Fin 3 → Fin 7 := ![0, 1, 3]

/-- The 3 slots of `L₃` read by `U₁` (`d0ReadA3 = ![1, 6, 5]`) and by `U₂` (`d0ReadB3 = ![2, 6, 4]`). -/
def d0ReadA3 : Fin 3 → Fin 7 := ![1, 6, 5]
def d0ReadB3 : Fin 3 → Fin 7 := ![2, 6, 4]

/-- Layered base point in `Fin 8 → K`. -/
def d0Base8 (x : Fin 4 → K) : Fin 8 → K := fun t ↦ d0BasePt x (d0Swap8Rep t)

theorem d0Swap8_low0_eq_low1 : ∀ i : Fin 7, d0Low8 0 i = d0Low8 1 i := by decide

theorem d0Swap8_upDirect0_eq : ∀ i : Fin 4, d0Swap8 (upDirectIdx 0 i) = d0Direct8 i := by decide

theorem d0Swap8_upDirect1_eq : ∀ i : Fin 4, d0Swap8 (upDirectIdx 1 i) = d0Direct8 i := by decide

theorem d0Swap8_weight_eq : ∀ j : Fin 11,
    Cube.weight (d0Src (d0Swap8Rep (d0Swap8 j))).1 = Cube.weight (d0Src j).1 := by decide

theorem d0Base8_comp_d0Swap8 (x : Fin 4 → K) : d0Base8 x ∘ d0Swap8 = d0BasePt x := by
  funext j
  change baseInit x (d0Src (d0Swap8Rep (d0Swap8 j))) = baseInit x (d0Src j)
  unfold baseInit layB w3PerturbInit
  rw [d0Swap8_weight_eq j]; simp

theorem d0Base8_comp_d0Low8 (x : Fin 4 → K) (m : Fin 4) : d0Base8 x ∘ d0Low8 m = uLow x := by
  funext i
  change d0Base8 x (d0Swap8 (lowVarIdx m i)) = uLow x i
  rw [show d0Base8 x (d0Swap8 (lowVarIdx m i)) = d0BasePt x (lowVarIdx m i) from
    congrFun (d0Base8_comp_d0Swap8 x) (lowVarIdx m i)]
  exact uLow_eq_d0BasePt_lowVarIdx x m i

/-- Exact base-point `rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i`. -/
theorem rationalNormal_low7_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) (i : Fin 7) :
    rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i =
      -eval (splitProfX Q x) (pderiv (fam0Free i).1 Q) / eval x (allDegA Q) := by
  unfold rationalNormal
  have hAeq := eval_uLow_lowA7 hMA x
  have hBadd := eval_uLow_lowB7_add hMA hΔ hα
  have hgrad := eval_uLow_low_grad hMA x i
  simp only [map_neg]
  rw [hAeq] at hBadd ⊢
  field_simp [hA]
  linear_combination -eval x (allDegA Q) * hgrad + eval (uLow x) (pderiv i (lowA7 Q x)) * hBadd

/-- `rename d0Swap8 (d0SrcDen Q x)` is nonzero at `d0Base8 x`. -/
theorem eval_d0Base8_swap_srcDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) :
    eval (d0Base8 x) (rename d0Swap8 (d0SrcDen Q x)) ≠ 0 := by
  rw [eval_rename, d0Base8_comp_d0Swap8]
  exact eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1

theorem rename_d0Low8_lowA7_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (m : Fin 4) :
    rename (d0Low8 m) (lowA7 Q x) ≠ 0 := by
  intro hz
  have h1 := congrArg (eval (d0Base8 x)) hz
  rw [eval_rename, d0Base8_comp_d0Low8, eval_uLow_lowA7 hMA, map_zero] at h1
  exact hA h1

/-- Upper face 1 (= upper face 2) rational coordinates on `Δ₁₂` in `D0Delta8Frac K`. -/
def psi1D0DeltaCoord (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i : Fin 7) : D0Delta8Frac K :=
  if hi : i.val < 4 then
    algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X (d0Direct8 ⟨i.val, hi⟩))
  else
    let m := upSolveFace 0 ⟨i.val - 4, by omega⟩
    algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (-rename (d0Low8 m) (lowB7 Q x)) /
      algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 m) (lowA7 Q x))

/-- Upper face 1 rational pullback `MvPolynomial (Fin 7) K →ₐ[K] D0Delta8Frac K` on `Δ₁₂`. -/
def psi1D0Delta (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    MvPolynomial (Fin 7) K →ₐ[K] D0Delta8Frac K :=
  aeval (psi1D0DeltaCoord Q x)

/-- The diagonal image prime `d0DiagPrime Q x = ker(psi1D0Delta Q x)` in `MvPolynomial (Fin 7) K`. -/
def d0DiagPrime (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    Ideal (MvPolynomial (Fin 7) K) :=
  RingHom.ker (psi1D0Delta Q x).toRingHom

instance (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : (d0DiagPrime Q x).IsPrime :=
  RingHom.ker_isPrime (psi1D0Delta Q x).toRingHom

/-- Localized `Δ₁₂` ring inverting `rename d0Swap8 (d0SrcDen Q x)`. -/
abbrev D0Delta8Loc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  Localization.Away (rename d0Swap8 (d0SrcDen Q x))

/-- Specialization `D0SrcLoc Q x →ₐ[K] D0Delta8Loc Q x`. -/
def d0SrcToDelta8Loc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    D0SrcLoc Q x →ₐ[K] D0Delta8Loc Q x :=
  awayLiftAlgHom (d0SrcDen Q x)
    ((IsScalarTower.toAlgHom K (D0Delta8Ring K) (D0Delta8Loc Q x)).comp (rename d0Swap8))
    (IsLocalization.Away.algebraMap_isUnit (rename d0Swap8 (d0SrcDen Q x)))

/-- Inclusion `D0Delta8Loc Q x →ₐ[K] D0Delta8Frac K`. -/
def d0Delta8LocToFrac [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0Delta8Loc Q x →ₐ[K] D0Delta8Frac K :=
  awayLiftAlgHom (rename d0Swap8 (d0SrcDen Q x))
    (IsScalarTower.toAlgHom K (D0Delta8Ring K) (D0Delta8Frac K))
    (isUnit_iff_ne_zero.mpr fun hz ↦
      eval_d0Base8_swap_srcDen_ne_zero hMA hΔ hα hA hg1 (by
        have h0 := IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hz)
        rw [h0, map_zero]))

/-- Composite specialization `D0SrcLoc Q x →ₐ[K] D0Delta8Frac K`. -/
def d0SrcToDelta8Frac [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0SrcLoc Q x →ₐ[K] D0Delta8Frac K :=
  (d0Delta8LocToFrac hMA hΔ hα hA hg1).comp (d0SrcToDelta8Loc Q x)

/-- Base-point evaluation `D0Delta8Loc Q x →ₐ[K] K`. -/
def d0Delta8AtBase [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : D0Delta8Loc Q x →ₐ[K] K :=
  awayLiftAlgHom (rename d0Swap8 (d0SrcDen Q x)) (aeval (d0Base8 x))
    (isUnit_iff_ne_zero.mpr (by
      rw [aeval_eq_eval]; exact eval_d0Base8_swap_srcDen_ne_zero hMA hΔ hα hA hg1))

theorem d0Delta8AtBase_comp_d0SrcToDelta8Loc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) :
    (d0Delta8AtBase hMA hΔ hα hA hg1).comp (d0SrcToDelta8Loc Q x) =
      d0SrcAtBase hMA hΔ hα hA hg1 := by
  apply awayAlgHom_ext (d0SrcDen Q x); intro P
  change d0Delta8AtBase hMA hΔ hα hA hg1 (d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) P)) =
    d0SrcAtBase hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) P)
  have h1 : d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) P) =
      algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 P) :=
    IsLocalization.lift_eq _ P
  have h2 : d0Delta8AtBase hMA hΔ hα hA hg1 (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 P)) =
      aeval (d0Base8 x) (rename d0Swap8 P) :=
    IsLocalization.lift_eq _ (rename d0Swap8 P)
  have h3 : d0SrcAtBase hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) P) =
      aeval (d0BasePt x) P :=
    IsLocalization.lift_eq _ P
  rw [h1, h2, h3, aeval_eq_eval, aeval_eq_eval, eval_rename, d0Base8_comp_d0Swap8]

theorem d0Delta8LocToFrac_injective [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : Function.Injective (d0Delta8LocToFrac hMA hΔ hα hA hg1) := by
  set d := rename d0Swap8 (d0SrcDen Q x)
  intro a b hab
  obtain ⟨⟨p₁, ⟨_, k₁, rfl⟩⟩, hp₁⟩ := IsLocalization.surj (Submonoid.powers d) a
  obtain ⟨⟨p₂, ⟨_, k₂, rfl⟩⟩, hp₂⟩ := IsLocalization.surj (Submonoid.powers d) b
  have hto (p : D0Delta8Ring K) :
      d0Delta8LocToFrac hMA hΔ hα hA hg1 (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) p) =
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) p := IsLocalization.lift_eq _ p
  have hmul : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (p₁ * d ^ k₂) =
      algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (p₂ * d ^ k₁) := by
    have h1 := congrArg (d0Delta8LocToFrac hMA hΔ hα hA hg1) hp₁
    have h2 := congrArg (d0Delta8LocToFrac hMA hΔ hα hA hg1) hp₂
    simp only [map_mul, hto] at h1 h2
    rw [map_mul, map_mul, ← h1, ← h2, hab]; ring
  have heq : p₁ * d ^ k₂ = p₂ * d ^ k₁ :=
    IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) hmul
  have hu1 : IsUnit (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₁)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k₁
  have hu2 : IsUnit (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₂)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k₂
  have hL : a * algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₁) *
      algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₂) =
      b * algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₁) *
      algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (d ^ k₂) := by
    calc _ = algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (p₁ * d ^ k₂) := by rw [map_mul, ← hp₁]
      _ = algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (p₂ * d ^ k₁) := by rw [heq]
      _ = _ := by rw [map_mul, ← hp₂]; ring
  exact (hu1.mul hu2).mul_right_cancel (by linear_combination hL)

/-- `d0SrcToDelta8Frac` maps BOTH `d0UpLoc Q x 0` and `d0UpLoc Q x 1` to `psi1D0Delta Q x`! -/
theorem d0SrcToDelta8Frac_comp_d0UpLoc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {c : Fin 4} (hc : c = 0 ∨ c = 1) :
    (d0SrcToDelta8Frac hMA hΔ hα hA hg1).comp (d0UpLoc Q x c) = psi1D0Delta Q x := by
  have hto (p : D0Ring K) :
      d0SrcToDelta8Frac hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) p) =
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Swap8 p) := by
    change d0Delta8LocToFrac hMA hΔ hα hA hg1 (d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) p)) = _
    have h1 : d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) p) =
        algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 p) :=
      IsLocalization.lift_eq _ p
    have h2 : d0Delta8LocToFrac hMA hΔ hα hA hg1 (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 p)) =
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Swap8 p) :=
      IsLocalization.lift_eq _ (rename d0Swap8 p)
    rw [h1, h2]
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, d0UpLoc, psi1D0Delta, aeval_X]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceDIte, psi1D0DeltaCoord, hto, rename_X]
    rcases hc with rfl | rfl
    · rw [d0Swap8_upDirect0_eq]
    · rw [d0Swap8_upDirect1_eq]
  · simp only [hi, ↓reduceDIte, psi1D0DeltaCoord, map_mul, hto]
    set k : Fin 3 := ⟨i.val - 4, by omega⟩
    set mc := upSolveFace c k
    set m0 := upSolveFace 0 k
    have hlow_eq : d0Low8 mc = d0Low8 m0 := by
      rcases hc with rfl | rfl
      · rfl
      · exact funext ((show ∀ (k : Fin 3) (j : Fin 7), d0Low8 (upSolveFace 1 k) j = d0Low8 (upSolveFace 0 k) j by decide) k)
    have hrenA : rename d0Swap8 (rename (lowVarIdx mc) (lowA7 Q x)) = rename (d0Low8 m0) (lowA7 Q x) := by
      rw [rename_rename]; exact congrArg (fun f ↦ rename f (lowA7 Q x)) hlow_eq
    have hrenB : rename d0Swap8 (-rename (lowVarIdx mc) (lowB7 Q x)) = -rename (d0Low8 m0) (lowB7 Q x) := by
      rw [map_neg, rename_rename]; exact congrArg (fun f ↦ -rename f (lowB7 Q x)) hlow_eq
    rw [hrenB]
    have hAne : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 m0) (lowA7 Q x)) ≠ 0 :=
      fun hz ↦ rename_d0Low8_lowA7_ne_zero hMA hA m0
        (IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hz))
    have hinv := congrArg (d0SrcToDelta8Frac hMA hΔ hα hA hg1) (mul_regularInv (d0Src_lowA7_isUnit Q x mc))
    rw [map_mul, map_one, hto, hrenA] at hinv
    apply mul_left_cancel₀ hAne
    rw [mul_div_cancel₀ _ hAne]
    linear_combination algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (-rename (d0Low8 m0) (lowB7 Q x)) * hinv

/-- Every element of `d0DiagPrime Q x` vanishes at `uUp Q x`. -/
theorem eval_uUp_eq_zero_of_mem_d0DiagPrime [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {P : MvPolynomial (Fin 7) K} (hP : P ∈ d0DiagPrime Q x) :
    eval (uUp Q x) P = 0 := by
  have h0 : d0SrcToDelta8Loc Q x (d0UpLoc Q x 0 P) = 0 := by
    apply d0Delta8LocToFrac_injective hMA hΔ hα hA hg1
    rw [map_zero, ← AlgHom.comp_apply, show (d0Delta8LocToFrac hMA hΔ hα hA hg1).comp
      (d0SrcToDelta8Loc Q x) = d0SrcToDelta8Frac hMA hΔ hα hA hg1 from rfl,
      ← AlgHom.comp_apply, d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inl rfl)]
    exact hP
  have he := congrArg (d0Delta8AtBase hMA hΔ hα hA hg1) h0
  rw [map_zero, ← AlgHom.comp_apply, d0Delta8AtBase_comp_d0SrcToDelta8Loc hMA hΔ hα hA hg1] at he
  rw [← d0TgtAtBase_comp_d0ChartFwd hMA hΔ hα hA hg1, d0ChartFwd_d0UpLoc_zero hMA x,
    d0TgtAtBase, awayLiftAlgHom_algebraMap, aeval_eq_eval, eval_rename] at he
  exact he

/-! ### `fracDeriv` on `Δ₁₂`, Exact Height `2`, and 3-Variable Reduced Fraction `R_F / S_F` -/

private theorem fracDeriv_d0Delta8_X (t u : Fin 8) :
    fracDeriv t (algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X u)) = if t = u then 1 else 0 := by
  rw [fracDeriv_algebraMap, pderiv_X]
  by_cases h : t = u
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem fracDeriv_psi1D0Lag_eq_zero_of_notMem [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (k : Fin 3) (t : Fin 8) (ht : ∀ i : Fin 7, d0Low8 (upSolveFace 0 k) i ≠ t) :
    fracDeriv t (psi1D0DeltaCoord Q x (Fin.natAdd 4 k)) = 0 := by
  have hge : ¬ (Fin.natAdd 4 k : Fin 7).val < 4 := by simp [Fin.natAdd]
  have hsub : (⟨(Fin.natAdd 4 k : Fin 7).val - 4, by omega⟩ : Fin 3) = k := by ext; simp [Fin.natAdd]
  simp only [psi1D0DeltaCoord, hge, ↓reduceDIte, hsub]
  rw [fracDeriv_div t _ _ (rename_d0Low8_lowA7_ne_zero hMA hA _),
    map_neg, pderiv_rename_sum, pderiv_rename_sum]
  have hsum (P : MvPolynomial (Fin 7) K) :
      (∑ i : Fin 7, if d0Low8 (upSolveFace 0 k) i = t then
        rename (d0Low8 (upSolveFace 0 k)) (pderiv i P) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [ht i]
  rw [hsum, hsum]; simp

private theorem fracDeriv_psi1D0Lag_ne_zero_of_unique [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K}
    (hA : eval x (allDegA Q) ≠ 0)
    (k : Fin 3) (t : Fin 8) (s : Fin 7)
    (huniq : ∀ i : Fin 7, d0Low8 (upSolveFace 0 k) i = t ↔ i = s)
    (hgrad : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s ≠ 0) :
    fracDeriv t (psi1D0DeltaCoord Q x (Fin.natAdd 4 k)) ≠ 0 := by
  have hge : ¬ (Fin.natAdd 4 k : Fin 7).val < 4 := by simp [Fin.natAdd]
  have hsub : (⟨(Fin.natAdd 4 k : Fin 7).val - 4, by omega⟩ : Fin 3) = k := by ext; simp [Fin.natAdd]
  simp only [psi1D0DeltaCoord, hge, ↓reduceDIte, hsub]
  rw [fracDeriv_div t _ _ (rename_d0Low8_lowA7_ne_zero hMA hA _)]
  have hden0 : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 (upSolveFace 0 k)) (lowA7 Q x)) ≠ 0 :=
    fun hz ↦ rename_d0Low8_lowA7_ne_zero hMA hA _
      (IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hz))
  apply div_ne_zero _ (pow_ne_zero 2 hden0)
  intro hnum
  have hpoly : pderiv t (-rename (d0Low8 (upSolveFace 0 k)) (lowB7 Q x)) *
        rename (d0Low8 (upSolveFace 0 k)) (lowA7 Q x) -
      (-rename (d0Low8 (upSolveFace 0 k)) (lowB7 Q x)) *
        pderiv t (rename (d0Low8 (upSolveFace 0 k)) (lowA7 Q x)) = 0 :=
    IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hnum)
  rw [← map_neg, pderiv_rename_sum, pderiv_rename_sum] at hpoly
  have hsum (P : MvPolynomial (Fin 7) K) :
      (∑ i : Fin 7, if d0Low8 (upSolveFace 0 k) i = t then
        rename (d0Low8 (upSolveFace 0 k)) (pderiv i P) else 0) =
        rename (d0Low8 (upSolveFace 0 k)) (pderiv s P) := by
    rw [Finset.sum_eq_single s]
    · simp [(huniq s).mpr rfl]
    · intro i _ his
      simp [show d0Low8 (upSolveFace 0 k) i ≠ t from fun hi ↦ his ((huniq i).mp hi)]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [hsum, hsum] at hpoly
  have hev := congrArg (eval (d0Base8 x)) hpoly
  simp only [map_sub, map_mul, eval_rename, d0Base8_comp_d0Low8, map_zero] at hev
  apply hgrad
  unfold rationalNormal
  have hnum0 : eval (uLow x) (lowA7 Q x) * eval (uLow x) (pderiv s (-lowB7 Q x)) -
      eval (uLow x) (-lowB7 Q x) * eval (uLow x) (pderiv s (lowA7 Q x)) = 0 := by
    linear_combination hev
  rw [hnum0, zero_div]

/-- Exact height `2` of `d0DiagPrime Q x` when `a, b ∈ d0DiagPrime Q x` are coprime and `g₁ ≠ 0`. -/
theorem d0DiagPrime_height_eq_two [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b)
    (ha_mem : a ∈ d0DiagPrime Q x) (hb_mem : b ∈ d0DiagPrime Q x) :
    (d0DiagPrime Q x).height = 2 := by
  have ha_ne : a ≠ 0 := by
    intro ha0; subst ha0
    have hu : IsUnit b := hcop (dvd_zero _) dvd_rfl
    exact Ideal.IsPrime.ne_top (inferInstance : (d0DiagPrime Q x).IsPrime)
      ((d0DiagPrime Q x).eq_top_of_isUnit_mem hb_mem hu)
  have hge2 : 2 ≤ (d0DiagPrime Q x).height :=
    two_le_height_of_coprime_mem ha_ne hcop (d0DiagPrime Q x) ha_mem hb_mem
  -- Upper bound `height ≤ 2` via 5×5 lower-triangular Jacobian on `(X 1, X 4, X 5, X 6, z₂)`!
  have hgrad4 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 4 ≠ 0 := by
    rw [rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]
    exact hg1
  have hd7_z2 : fracDeriv 7 (psi1D0DeltaCoord Q x 4) ≠ 0 :=
    fracDeriv_psi1D0Lag_ne_zero_of_unique hMA hA 0 7 4 (by decide) hgrad4
  have hrow5 (i : Fin 5) (hi : i.val < 4) :
      psi1D0DeltaCoord Q x (d0Indep5Rows i) =
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X (d0Indep5Cols i)) := by
    have h1 : (d0Indep5Rows i).val < 4 :=
      (show ∀ i : Fin 5, i.val < 4 → (d0Indep5Rows i).val < 4 by decide) i hi
    have h2 : d0Direct8 ⟨(d0Indep5Rows i).val, h1⟩ = d0Indep5Cols i :=
      (show ∀ i : Fin 5, (hi : i.val < 4) →
        d0Direct8 ⟨(d0Indep5Rows i).val, (show ∀ j : Fin 5, j.val < 4 → (d0Indep5Rows j).val < 4 by decide) i hi⟩ =
          d0Indep5Cols i by decide) i hi
    simp only [psi1D0DeltaCoord, h1, ↓reduceDIte, h2]
  let J : Matrix (Fin 5) (Fin 5) (D0Delta8Frac K) :=
    Matrix.of fun i j ↦ fracDeriv (d0Indep5Cols j) (psi1D0DeltaCoord Q x (d0Indep5Rows i))
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hi : i.val < 4 := by have := j.isLt; omega
    simp only [J, Matrix.of_apply, hrow5 i hi, fracDeriv_d0Delta8_X]
    have hinj : Function.Injective d0Indep5Cols := by decide
    simp [hinj.ne (ne_of_gt hlt)]
  have hdet_ne : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi : i.val < 4
    · simp [J, Matrix.of_apply, hrow5 i hi, fracDeriv_d0Delta8_X]
    · have hi4 : i = 4 := by ext; omega
      subst hi4; exact hd7_z2
  let S₅ : Finset (Fin 7) := Finset.univ.image d0Indep5Rows
  have hS5card : S₅.card = 5 := by decide
  have hdisj : ∀ f : MvPolynomial S₅ K, rename Subtype.val f ∈ d0DiagPrime Q x → f = 0 := by
    intro f hf
    let eS : Fin 5 ≃ S₅ := Equiv.ofBijective
      (fun i ↦ ⟨d0Indep5Rows i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ (show Function.Injective d0Indep5Rows by decide) (congrArg Subtype.val h),
       fun ⟨r, hr⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact ⟨i, rfl⟩⟩
    let g : MvPolynomial (Fin 5) K := rename eS.symm f
    have hcomp : psi1D0Delta Q x (rename Subtype.val f) =
        aeval (fun i : Fin 5 ↦ psi1D0DeltaCoord Q x (d0Indep5Rows i)) g := by
      rw [psi1D0Delta, aeval_rename, aeval_rename]
      apply congrArg (fun h ↦ (aeval (R := K)) h f)
      funext s; simp only [Function.comp_apply]
      exact congrArg (psi1D0DeltaCoord Q x) (congrArg Subtype.val (eS.apply_symm_apply s)).symm
    have hg0 : aeval (fun i : Fin 5 ↦ psi1D0DeltaCoord Q x (d0Indep5Rows i)) g = 0 := by
      rw [← hcomp]; exact hf
    have hg : g = 0 := algIndep_of_jacobian_det_ne_zero _ d0Indep5Cols hdet_ne g hg0
    exact (rename_injective eS.symm eS.symm.injective) (by simpa [g] using hg)
  have hle2 : (d0DiagPrime Q x).height ≤ 2 := by
    have h := height_le_card_compl_of_disjoint_subring S₅ (d0DiagPrime Q x) hdisj
    rw [Fintype.card_fin, hS5card] at h
    simpa using h
  exact le_antisymm hle2 hge2

/-- 3-variable reduced fraction `R_F / S_F` for `z₃` on `Δ₁₂`, with cross identity on `L₃|Δ₁₂`,
base-point denominator regularity, and graph membership in `d0DiagPrime Q x`. -/
theorem d0_reduced_fraction_z3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b)
    (ha_mem : a ∈ d0DiagPrime Q x) (hb_mem : b ∈ d0DiagPrime Q x) :
    ∃ R S : MvPolynomial (Fin 3) K,
      rename (d0Low8 2) (-lowB7 Q x) * rename d0Red3 S =
        rename d0Red3 R * rename (d0Low8 2) (lowA7 Q x) ∧
      eval (d0Base8 x ∘ d0Red3) S ≠ 0 ∧
      X 5 * rename d0UpperRead3 S - rename d0UpperRead3 R ∈ d0DiagPrime Q x := by
  have hh2 := d0DiagPrime_height_eq_two hMA hΔ hα hA hg1 hcop ha_mem hb_mem
  let S₆ : Finset (Fin 7) := Finset.univ.image d0Dep6Rows
  have hS6card : S₆.card = 6 := by decide
  have hlt6 : ((Fintype.card (Fin 7) - S₆.card : ℕ) : ℕ∞) < (d0DiagPrime Q x).height := by
    rw [Fintype.card_fin, hS6card, hh2]; norm_num
  obtain ⟨f, hf0, hfmem⟩ := exists_nonzero_dep_of_height_ge S₆ (d0DiagPrime Q x) hlt6
  let e6 : Fin 6 ≃ S₆ := Equiv.ofBijective
    (fun i ↦ ⟨d0Dep6Rows i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h ↦ (show Function.Injective d0Dep6Rows by decide) (congrArg Subtype.val h),
     fun ⟨r, hr⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact ⟨i, rfl⟩⟩
  let g : MvPolynomial (Fin 6) K := rename e6.symm f
  have hg0 : g ≠ 0 := fun hz ↦ hf0 ((rename_injective e6.symm e6.symm.injective) (by simpa [g] using hz))
  have hgz : aeval (fun i : Fin 6 ↦ psi1D0DeltaCoord Q x (d0Dep6Rows i)) g = 0 := by
    have hcomp : psi1D0Delta Q x (rename Subtype.val f) =
        aeval (fun i : Fin 6 ↦ psi1D0DeltaCoord Q x (d0Dep6Rows i)) g := by
      rw [psi1D0Delta, aeval_rename, aeval_rename]
      apply congrArg (fun h ↦ (aeval (R := K)) h f)
      funext s; simp only [Function.comp_apply]
      exact congrArg (psi1D0DeltaCoord Q x) (congrArg Subtype.val (e6.apply_symm_apply s)).symm
    rw [← hcomp]; exact hfmem
  have hgrad4 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 4 ≠ 0 := by
    rw [rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]; exact hg1
  have hd7_z2 : fracDeriv 7 (psi1D0DeltaCoord Q x 4) ≠ 0 :=
    fracDeriv_psi1D0Lag_ne_zero_of_unique hMA hA 0 7 4 (by decide) hgrad4
  have hd7_z3 : fracDeriv 7 (psi1D0DeltaCoord Q x 5) = 0 :=
    fracDeriv_psi1D0Lag_eq_zero_of_notMem hMA hA 1 7 (by decide)
  have hkill_extra (col : Fin 8) (hcol : col = 0 ∨ col = 3) :
      fracDeriv col (psi1D0DeltaCoord Q x 5) = 0 := by
    have hrow6 (i : Fin 6) (hi : i.val < 4) :
        psi1D0DeltaCoord Q x (d0Dep6Rows i) =
          algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X (d0Dep6Cols col i)) := by
      have h1 : (d0Dep6Rows i).val < 4 :=
        (show ∀ i : Fin 6, i.val < 4 → (d0Dep6Rows i).val < 4 by decide) i hi
      have h2 : d0Direct8 ⟨(d0Dep6Rows i).val, h1⟩ = d0Dep6Cols col i := by
        rcases hcol with rfl | rfl
        · exact (show ∀ i : Fin 6, (hi : i.val < 4) →
            d0Direct8 ⟨(d0Dep6Rows i).val, (show ∀ j : Fin 6, j.val < 4 → (d0Dep6Rows j).val < 4 by decide) i hi⟩ =
              d0Dep6Cols 0 i by decide) i hi
        · exact (show ∀ i : Fin 6, (hi : i.val < 4) →
            d0Direct8 ⟨(d0Dep6Rows i).val, (show ∀ j : Fin 6, j.val < 4 → (d0Dep6Rows j).val < 4 by decide) i hi⟩ =
              d0Dep6Cols 3 i by decide) i hi
      simp only [psi1D0DeltaCoord, h1, ↓reduceDIte, h2]
    let J : Matrix (Fin 6) (Fin 6) (D0Delta8Frac K) :=
      Matrix.of fun i j ↦ fracDeriv (d0Dep6Cols col j) (psi1D0DeltaCoord Q x (d0Dep6Rows i))
    have hdet0 : J.det = 0 := jacobian_det_eq_zero_of_algDep _ ⟨g, hg0, hgz⟩ (d0Dep6Cols col)
    have hinj : Function.Injective (d0Dep6Cols col) := by rcases hcol with rfl | rfl <;> decide
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      by_cases hi : i.val < 4
      · simp only [J, Matrix.of_apply, hrow6 i hi, fracDeriv_d0Delta8_X]
        simp [hinj.ne (ne_of_gt hlt)]
      · have hi4 : i = 4 := by ext; have := j.isLt; omega
        have hj5 : j = 5 := by ext; have := j.isLt; omega
        subst hi4; subst hj5
        exact hd7_z3
    have hprod0 : (∏ i : Fin 6, J i i) = 0 := by
      rw [← Matrix.det_of_isLowerTriangular J htri]; exact hdet0
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    by_cases hi : i.val < 4
    · have h1 : J i i = 1 := by simp [J, Matrix.of_apply, hrow6 i hi, fracDeriv_d0Delta8_X]
      exact absurd (h1.symm.trans hi0) one_ne_zero
    · have hic : i = 4 ∨ i = 5 := by omega
      rcases hic with rfl | rfl
      · exact hi0
      · exact (hd7_z2 hi0).elim
  have hzero_outside : ∀ t : Fin 8, t ∉ Set.range d0Red3 → fracDeriv t (psi1D0DeltaCoord Q x 5) = 0 := by
    intro t ht
    by_cases hmem : ∃ i : Fin 7, d0Low8 2 i = t
    · have hcase : t = 0 ∨ t = 3 := by
        obtain ⟨i, rfl⟩ := hmem
        have h3 : ∀ i : Fin 7, (∃ j : Fin 3, d0Red3 j = d0Low8 2 i) ∨
            (d0Low8 2 i = 0 ∨ d0Low8 2 i = 3) := by decide
        rcases h3 i with ⟨j, hj⟩ | h2
        · exact (ht ⟨j, hj⟩).elim
        · exact h2
      exact hkill_extra t hcase
    · push Not at hmem
      exact fracDeriv_psi1D0Lag_eq_zero_of_notMem hMA hA 1 t hmem
  have hred_inj : Function.Injective d0Red3 := by decide
  obtain ⟨R, S, hS0, hrel, hfrac⟩ :=
    exists_rename_reduced_fraction_of_fracDeriv_eq_zero d0Red3 hred_inj (psi1D0DeltaCoord Q x 5) hzero_outside
  have hA2_ne : rename (d0Low8 2) (lowA7 Q x) ≠ 0 := rename_d0Low8_lowA7_ne_zero hMA hA 2
  have hmapA2 : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 2) (lowA7 Q x)) ≠ 0 :=
    fun hz ↦ hA2_ne (IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hz))
  have hmapS : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Red3 S) ≠ 0 :=
    fun hz ↦ hS0 ((rename_injective d0Red3 hred_inj)
      (IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hz)))
  have hcross8 : rename (d0Low8 2) (-lowB7 Q x) * rename d0Red3 S =
      rename d0Red3 R * rename (d0Low8 2) (lowA7 Q x) := by
    have he := hfrac
    change algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (-rename (d0Low8 2) (lowB7 Q x)) /
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 2) (lowA7 Q x)) = _ at he
    have hmul : algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (-rename (d0Low8 2) (lowB7 Q x)) *
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Red3 S) =
        algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Red3 R) *
          algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename (d0Low8 2) (lowA7 Q x)) := by
      field_simp [hmapA2, hmapS] at he; linear_combination he
    have hpoly : (-rename (d0Low8 2) (lowB7 Q x)) * rename d0Red3 S =
        rename d0Red3 R * rename (d0Low8 2) (lowA7 Q x) :=
      IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by rw [map_mul, map_mul]; exact hmul)
    simpa only [map_neg] using hpoly
  refine ⟨R, S, hcross8, ?_, ?_⟩
  · -- Regularity of `S` at `d0Base8 x ∘ d0Red3`
    have hdvd : rename d0Red3 S ∣ rename (d0Low8 2) (lowA7 Q x) :=
      hrel.symm.dvd_of_dvd_mul_left ⟨rename (d0Low8 2) (-lowB7 Q x), by linear_combination -hcross8⟩
    obtain ⟨U, hU⟩ := hdvd
    intro hSz
    have hev := congrArg (eval (d0Base8 x)) hU
    rw [eval_rename, d0Base8_comp_d0Low8, eval_uLow_lowA7 hMA, map_mul, eval_rename, hSz, zero_mul] at hev
    exact hA hev
  · -- Graph membership in `d0DiagPrime Q x`
    change psi1D0Delta Q x (X 5 * rename d0UpperRead3 S - rename d0UpperRead3 R) = 0
    have hup (P : MvPolynomial (Fin 3) K) :
        psi1D0Delta Q x (rename d0UpperRead3 P) =
          algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Red3 P) := by
      have h1 : (psi1D0Delta Q x).comp (rename d0UpperRead3) =
          (IsScalarTower.toAlgHom K (D0Delta8Ring K) (D0Delta8Frac K)).comp (rename d0Red3) := by
        apply MvPolynomial.algHom_ext; intro j
        fin_cases j <;> simp [d0UpperRead3, d0Red3, psi1D0Delta, psi1D0DeltaCoord, d0Direct8]
      exact AlgHom.congr_fun h1 P
    rw [map_sub, map_mul, hup S, hup R, psi1D0Delta, aeval_X, hfrac, div_mul_cancel₀ _ hmapS, sub_self]

/-! ### 1-Step Carrier Domain `D0Carrier0 → D0Carrier1`, Same-Component Propagation, and Height-1 Lower Prime -/

private def d0MvEvalAlgHom {A B σ : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (g : σ → B) : MvPolynomial σ A →ₐ[K] B :=
  { MvPolynomial.eval₂Hom f.toRingHom g with
    commutes' := fun k ↦ by
      change eval₂ f.toRingHom g (C (algebraMap K A k)) = algebraMap K B k
      rw [eval₂_C]; exact f.commutes k }

@[simp] private theorem d0MvEvalAlgHom_C {A B σ : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (g : σ → B) (a : A) : d0MvEvalAlgHom f g (C a) = f a := by
  simp [d0MvEvalAlgHom]

@[simp] private theorem d0MvEvalAlgHom_X {A B σ : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (g : σ → B) (i : σ) : d0MvEvalAlgHom f g (X i) = g i := by
  simp [d0MvEvalAlgHom]

/-- Base quotient domain `K[Fin 7] / d0DiagPrime Q x`. -/
abbrev D0DiagQuot (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  MvPolynomial (Fin 7) K ⧸ d0DiagPrime Q x

instance (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : IsDomain (D0DiagQuot Q x) :=
  Ideal.Quotient.isDomain (d0DiagPrime Q x)

/-- Base carrier domain `E₀ = (K[Fin 7] / d0DiagPrime Q x)[F₀, F₁, F₂, F₃]`. -/
abbrev D0Carrier0 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  MvPolynomial (Fin 4) (D0DiagQuot Q x)

/-- Canonical `K`-algebra hom `D0TgtRing K →ₐ[K] D0Carrier0 Q x`. -/
def d0TgtToCarrier0 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    D0TgtRing K →ₐ[K] D0Carrier0 Q x :=
  aeval (Sum.elim (fun i : Fin 7 ↦ C (Ideal.Quotient.mk (d0DiagPrime Q x) (X i)))
    (fun j : Fin 4 ↦ X j))

/-- 1-step localized carrier ring `E₁ = Localization.Away (d0TgtToCarrier0 (d0TgtDen Q x))`. -/
abbrev D0Carrier1 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :=
  Localization.Away (d0TgtToCarrier0 Q x (d0TgtDen Q x))

/-- Lift `D0TgtLoc Q x →ₐ[K] D0Carrier1 Q x`. -/
def d0TgtLocToCarrier1 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    D0TgtLoc Q x →ₐ[K] D0Carrier1 Q x :=
  awayLiftAlgHom (d0TgtDen Q x)
    ((IsScalarTower.toAlgHom K (D0Carrier0 Q x) (D0Carrier1 Q x)).comp (d0TgtToCarrier0 Q x))
    (IsLocalization.Away.algebraMap_isUnit (d0TgtToCarrier0 Q x (d0TgtDen Q x)))

/-- Source-to-carrier hom `D0SrcLoc Q x →ₐ[K] D0Carrier1 Q x` via `d0ChartFwd`. -/
def d0SrcToCarrier1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    D0SrcLoc Q x →ₐ[K] D0Carrier1 Q x :=
  (d0TgtLocToCarrier1 Q x).comp (d0ChartFwd hMA x)

/-- `d0TgtToCarrier0` kills `rename Sum.inl P` for every `P ∈ d0DiagPrime Q x`. -/
theorem d0TgtToCarrier0_rename_inl (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (P : MvPolynomial (Fin 7) K) :
    d0TgtToCarrier0 Q x (rename Sum.inl P) = C (Ideal.Quotient.mk (d0DiagPrime Q x) P) := by
  let ψ₁ : MvPolynomial (Fin 7) K →ₐ[K] D0Carrier0 Q x :=
    (d0TgtToCarrier0 Q x).comp (rename Sum.inl)
  let ψ₂ : MvPolynomial (Fin 7) K →ₐ[K] D0Carrier0 Q x :=
    (IsScalarTower.toAlgHom K (D0DiagQuot Q x) (D0Carrier0 Q x)).comp
      (Ideal.Quotient.mkₐ K (d0DiagPrime Q x))
  have h : ψ₁ = ψ₂ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [ψ₁, ψ₂, d0TgtToCarrier0, MvPolynomial.algebraMap_eq]
  simpa [ψ₁, ψ₂, MvPolynomial.algebraMap_eq] using AlgHom.congr_fun h P

/-- **Reduced Theorem N12 (`d0_n12_g2_unit_of_nondead`):**
Under `p = ∂_{w₀₁} Q(splitProfX) ≠ 0`, `g₁ ≠ 0`, `g₂ = 0`, if `a, b` are coprime in
`MvPolynomial (Fin 7) K` and `g₂ : D0SrcLoc Q x` satisfies
`d0UpLoc 1 a = g₂ * d0UpLoc 0 a` and `d0UpLoc 1 b = g₂ * d0UpLoc 0 b`,
then `d0SrcAtBase g₂ ≠ 0`! -/
theorem d0_n12_g2_unit_of_nondead [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hp : eval (splitProfX Q x) (pderiv (w2V 5) Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 = 0)
    {a b : MvPolynomial (Fin 7) K} (hcop : IsRelPrime a b)
    {g₂ : D0SrcLoc Q x}
    (hfacA : d0UpLoc Q x 1 a = g₂ * d0UpLoc Q x 0 a)
    (hfacB : d0UpLoc Q x 1 b = g₂ * d0UpLoc Q x 0 b) :
    d0SrcAtBase hMA hΔ hα hA hg1 g₂ ≠ 0 := by
  intro hg2_zero
  -- Step 1: `a, b ∈ d0DiagPrime Q x`
  have h1_sub_ne : (1 : D0Delta8Frac K) - d0SrcToDelta8Frac hMA hΔ hα hA hg1 g₂ ≠ 0 := by
    intro hzero
    have heq1 : d0Delta8LocToFrac hMA hΔ hα hA hg1 (d0SrcToDelta8Loc Q x g₂) =
        d0Delta8LocToFrac hMA hΔ hα hA hg1 1 := by
      rw [map_one]; exact (sub_eq_zero.mp hzero).symm
    have hloc1 : d0SrcToDelta8Loc Q x g₂ = 1 :=
      d0Delta8LocToFrac_injective hMA hΔ hα hA hg1 heq1
    have hev := congrArg (d0Delta8AtBase hMA hΔ hα hA hg1) hloc1
    rw [← AlgHom.comp_apply, d0Delta8AtBase_comp_d0SrcToDelta8Loc hMA hΔ hα hA hg1,
      hg2_zero, map_one] at hev
    exact zero_ne_one hev
  have ha_mem : a ∈ d0DiagPrime Q x := by
    have h1 := congrArg (d0SrcToDelta8Frac hMA hΔ hα hA hg1) hfacA
    rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inr rfl),
      d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inl rfl)] at h1
    have hmul : (1 - d0SrcToDelta8Frac hMA hΔ hα hA hg1 g₂) * psi1D0Delta Q x a = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left h1_sub_ne
  have hb_mem : b ∈ d0DiagPrime Q x := by
    have h1 := congrArg (d0SrcToDelta8Frac hMA hΔ hα hA hg1) hfacB
    rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inr rfl),
      d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inl rfl)] at h1
    have hmul : (1 - d0SrcToDelta8Frac hMA hΔ hα hA hg1 g₂) * psi1D0Delta Q x b = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left h1_sub_ne
  -- Step 2: Height 2 and 3-variable reduced fraction `R / S` for `z₃`
  have hh2 := d0DiagPrime_height_eq_two hMA hΔ hα hA hg1 hcop ha_mem hb_mem
  obtain ⟨R, S, hcross8, hSreg, hgraph⟩ :=
    d0_reduced_fraction_z3 hMA hΔ hα hA hg1 hcop ha_mem hb_mem
  -- Step 3: Base-point evaluation and diagonal map on the 1-step carrier domain `D0Carrier1 Q x`
  let qEv : D0DiagQuot Q x →ₐ[K] K :=
    Ideal.Quotient.liftₐ (d0DiagPrime Q x) (aeval (uUp Q x)) fun P hP ↦ by
      rw [aeval_eq_eval]; exact eval_uUp_eq_zero_of_mem_d0DiagPrime hMA hΔ hα hA hg1 hP
  let ev0 : D0Carrier0 Q x →ₐ[K] K := d0MvEvalAlgHom qEv (fun j ↦ d0BasePt x (d0FibreIdx j))
  have hev0_comp : ev0.comp (d0TgtToCarrier0 Q x) = aeval (d0BaseTgt Q x) := by
    apply MvPolynomial.algHom_ext; rintro (i | j)
    · simp [ev0, qEv, d0TgtToCarrier0, d0MvEvalAlgHom, d0BaseTgt]
    · simp [ev0, d0TgtToCarrier0, d0MvEvalAlgHom, d0BaseTgt]
  have hden_ev : ev0 (d0TgtToCarrier0 Q x (d0TgtDen Q x)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hev0_comp, aeval_eq_eval]
    exact eval_d0BaseTgt_d0TgtDen_ne_zero hMA hΔ hα hA hg1
  have hden0_ne : d0TgtToCarrier0 Q x (d0TgtDen Q x) ≠ 0 :=
    fun hz ↦ hden_ev (by rw [hz, map_zero])
  have : IsDomain (D0Carrier1 Q x) := isDomain_away hden0_ne
  have hinj01 : Function.Injective (algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x)) :=
    IsLocalization.injective (R := D0Carrier0 Q x) (D0Carrier1 Q x)
      (M := Submonoid.powers (d0TgtToCarrier0 Q x (d0TgtDen Q x)))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden0_ne)
  let ev1 : D0Carrier1 Q x →ₐ[K] K :=
    awayLiftAlgHom (d0TgtToCarrier0 Q x (d0TgtDen Q x)) ev0 (isUnit_iff_ne_zero.mpr hden_ev)
  have hev1_tgt : ev1.comp (d0TgtLocToCarrier1 Q x) = d0TgtAtBase hMA hΔ hα hA hg1 := by
    apply awayAlgHom_ext (d0TgtDen Q x); intro P
    have h1 : d0TgtLocToCarrier1 Q x (algebraMap (D0TgtRing K) (D0TgtLoc Q x) P) =
        algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x) (d0TgtToCarrier0 Q x P) :=
      IsLocalization.lift_eq _ P
    have h2 : ev1 (algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x) (d0TgtToCarrier0 Q x P)) =
        ev0 (d0TgtToCarrier0 Q x P) :=
      IsLocalization.lift_eq _ (d0TgtToCarrier0 Q x P)
    have h3 : d0TgtAtBase hMA hΔ hα hA hg1 (algebraMap (D0TgtRing K) (D0TgtLoc Q x) P) =
        aeval (d0BaseTgt Q x) P :=
      IsLocalization.lift_eq _ P
    simp only [AlgHom.comp_apply, h1, h2, h3]
    exact AlgHom.congr_fun hev0_comp P
  have hev1_src : ev1.comp (d0SrcToCarrier1 hMA x) = d0SrcAtBase hMA hΔ hα hA hg1 :=
    AlgHom.ext fun z ↦ by
      change (ev1.comp (d0TgtLocToCarrier1 Q x)) (d0ChartFwd hMA x z) = _
      rw [hev1_tgt]
      exact d0TgtAtBase_comp_d0ChartFwd hMA hΔ hα hA hg1 z
  -- Diagonal specialization `d1ToDelta8 : D0Carrier1 Q x →ₐ[K] D0Delta8Frac K`
  let qDelta : D0DiagQuot Q x →ₐ[K] D0Delta8Frac K :=
    Ideal.Quotient.liftₐ (d0DiagPrime Q x) (psi1D0Delta Q x) fun _ hP ↦ hP
  let d0Delta : D0Carrier0 Q x →ₐ[K] D0Delta8Frac K :=
    d0MvEvalAlgHom qDelta (fun j ↦ algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X (d0Swap8 (d0FibreIdx j))))
  have hd0_comp : d0Delta.comp (d0TgtToCarrier0 Q x) =
      (d0SrcToDelta8Frac hMA hΔ hα hA hg1).comp (d0TgtToSrcLoc Q x) := by
    apply MvPolynomial.algHom_ext; rintro (i | j)
    · simp only [AlgHom.comp_apply, d0TgtToCarrier0, aeval_X, Sum.elim_inl, d0Delta,
        d0MvEvalAlgHom_C, qDelta, d0TgtToSrcLoc]
      rw [← AlgHom.comp_apply, d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inl rfl)]
      rfl
    · simp only [AlgHom.comp_apply, d0TgtToCarrier0, aeval_X, Sum.elim_inr, d0Delta,
        d0MvEvalAlgHom_X, d0TgtToSrcLoc]
      change algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (X (d0Swap8 (d0FibreIdx j))) =
        d0Delta8LocToFrac hMA hΔ hα hA hg1
          (d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0FibreIdx j))))
      have h1 : d0SrcToDelta8Loc Q x (algebraMap (D0Ring K) (D0SrcLoc Q x) (X (d0FibreIdx j))) =
          algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 (X (d0FibreIdx j))) :=
        IsLocalization.lift_eq _ _
      have h2 : d0Delta8LocToFrac hMA hΔ hα hA hg1
          (algebraMap (D0Delta8Ring K) (D0Delta8Loc Q x) (rename d0Swap8 (X (d0FibreIdx j)))) =
          algebraMap (D0Delta8Ring K) (D0Delta8Frac K) (rename d0Swap8 (X (d0FibreIdx j))) :=
        IsLocalization.lift_eq _ _
      rw [h1, h2, rename_X]
  have hden_delta : IsUnit (d0Delta (d0TgtToCarrier0 Q x (d0TgtDen Q x))) := by
    rw [← AlgHom.comp_apply, hd0_comp, AlgHom.comp_apply]
    exact (d0TgtToSrcLoc_tgtDen_isUnit hMA x).map (d0SrcToDelta8Frac hMA hΔ hα hA hg1).toRingHom
  let d1ToDelta : D0Carrier1 Q x →ₐ[K] D0Delta8Frac K :=
    awayLiftAlgHom (d0TgtToCarrier0 Q x (d0TgtDen Q x)) d0Delta hden_delta
  have hd1_tgt : d1ToDelta.comp (d0TgtLocToCarrier1 Q x) =
      (d0SrcToDelta8Frac hMA hΔ hα hA hg1).comp (d0ChartBwd hMA x) := by
    apply awayAlgHom_ext (d0TgtDen Q x); intro P
    have h1 : d0TgtLocToCarrier1 Q x (algebraMap (D0TgtRing K) (D0TgtLoc Q x) P) =
        algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x) (d0TgtToCarrier0 Q x P) :=
      IsLocalization.lift_eq _ P
    have h2 : d1ToDelta (algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x) (d0TgtToCarrier0 Q x P)) =
        d0Delta (d0TgtToCarrier0 Q x P) :=
      IsLocalization.lift_eq _ (d0TgtToCarrier0 Q x P)
    have h3 : d0ChartBwd hMA x (algebraMap (D0TgtRing K) (D0TgtLoc Q x) P) =
        d0TgtToSrcLoc Q x P :=
      IsLocalization.lift_eq _ P
    simp only [AlgHom.comp_apply, h1, h2, h3]
    exact AlgHom.congr_fun hd0_comp P
  have hd1_src : d1ToDelta.comp (d0SrcToCarrier1 hMA x) = d0SrcToDelta8Frac hMA hΔ hα hA hg1 :=
    AlgHom.ext fun z ↦ by
      change (d1ToDelta.comp (d0TgtLocToCarrier1 Q x)) (d0ChartFwd hMA x z) = _
      rw [hd1_tgt, AlgHom.comp_apply]
      have hback := (d0ChartEquiv hMA x).symm_apply_apply z
      change d0ChartBwd hMA x (d0ChartFwd hMA x z) = z at hback
      rw [hback]
  -- Step 4: Same-component equality `P₂ = d0DiagPrime Q x`
  let φC := d0SrcToCarrier1 hMA x
  have hkill_diag (P : MvPolynomial (Fin 7) K) (hP : P ∈ d0DiagPrime Q x) :
      φC (d0UpLoc Q x 0 P) = 0 := by
    change d0TgtLocToCarrier1 Q x (d0ChartFwd hMA x (d0UpLoc Q x 0 P)) = 0
    rw [d0ChartFwd_d0UpLoc_zero hMA x]
    have h1 : d0TgtLocToCarrier1 Q x (algebraMap (D0TgtRing K) (D0TgtLoc Q x) (rename Sum.inl P)) =
        algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x) (d0TgtToCarrier0 Q x (rename Sum.inl P)) :=
      IsLocalization.lift_eq _ _
    rw [h1, d0TgtToCarrier0_rename_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero, map_zero]
  let psi2C : MvPolynomial (Fin 7) K →ₐ[K] D0Carrier1 Q x := φC.comp (d0UpLoc Q x 1)
  let P₂ : Ideal (MvPolynomial (Fin 7) K) := RingHom.ker psi2C.toRingHom
  have : P₂.IsPrime := RingHom.ker_isPrime psi2C.toRingHom
  have ha_P₂ : a ∈ P₂ := by
    change φC (d0UpLoc Q x 1 a) = 0
    rw [hfacA, map_mul, hkill_diag a ha_mem, mul_zero]
  have hb_P₂ : b ∈ P₂ := by
    change φC (d0UpLoc Q x 1 b) = 0
    rw [hfacB, map_mul, hkill_diag b hb_mem, mul_zero]
  have hP₂_le : P₂ ≤ d0DiagPrime Q x := by
    intro f hf
    change psi1D0Delta Q x f = 0
    have hcomp : d1ToDelta.comp psi2C = psi1D0Delta Q x := by
      rw [show d1ToDelta.comp psi2C = (d1ToDelta.comp φC).comp (d0UpLoc Q x 1) from rfl,
        hd1_src, d0SrcToDelta8Frac_comp_d0UpLoc hMA hΔ hα hA hg1 (Or.inr rfl)]
    rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply, show psi2C f = 0 from hf, map_zero]
  have ha_ne : a ≠ 0 := by
    intro ha0; subst ha0
    exact Ideal.IsPrime.ne_top (inferInstance : (d0DiagPrime Q x).IsPrime)
      ((d0DiagPrime Q x).eq_top_of_isUnit_mem hb_mem (hcop (dvd_zero _) dvd_rfl))
  have hP₂_eq : P₂ = d0DiagPrime Q x :=
    same_prime_of_coprime_of_height_two ha_ne hcop (d0DiagPrime Q x) P₂ hh2 hP₂_le ha_P₂ hb_P₂
  -- Step 5: Height-1 lower prime `P_low` on `L₃`
  let low3C : MvPolynomial (Fin 7) K →ₐ[K] D0Carrier1 Q x :=
    (φC.comp (IsScalarTower.toAlgHom K (D0Ring K) (D0SrcLoc Q x))).comp (rename (lowVarIdx 2))
  let P_low : Ideal (MvPolynomial (Fin 7) K) := RingHom.ker low3C.toRingHom
  have : P_low.IsPrime := RingHom.ker_isPrime low3C.toRingHom
  -- `P_low.height ≤ 1` via the 6 non-private coordinates `{0, 1, 2, 3, 5, 6}` of `L₃`!
  have hPlow_le1 : P_low.height ≤ 1 := by
    let idx6 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 5, 6]
    let S₆ : Finset (Fin 7) := Finset.univ.image idx6
    have hS6card : S₆.card = 6 := by decide
    have hdisj : ∀ f : MvPolynomial S₆ K, rename Subtype.val f ∈ P_low → f = 0 := by
      intro f hf
      let e6 : Fin 6 ≃ S₆ := Equiv.ofBijective
        (fun i ↦ ⟨idx6 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ (show Function.Injective idx6 by decide) (congrArg Subtype.val h),
         fun ⟨r, hr⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact ⟨i, rfl⟩⟩
      let g : MvPolynomial (Fin 6) K := rename e6.symm f
      let e33 : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
        { toFun := Sum.elim (fun i ↦ ![0, 2, 3] i) (fun i ↦ ![1, 4, 5] i)
          invFun := ![.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2]
          left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl
          right_inv := fun r ↦ by fin_cases r <;> rfl }
      let idxF3 : Fin 3 → Fin 4 := ![0, 1, 3]
      let idxD3 : Fin 3 → Fin 7 := ![0, 3, 1]
      have hidxF3_inj : Function.Injective idxF3 := by decide
      have hlow_eq (r : Fin 6) :
          low3C (X (idx6 r)) = algebraMap (D0Carrier0 Q x) (D0Carrier1 Q x)
            (d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 r))))) := by
        have hlt : (lowVarIdx 2 (idx6 r)).val < 8 := by fin_cases r <;> decide
        simp only [low3C, φC, d0SrcToCarrier1, AlgHom.comp_apply, rename_X,
          IsScalarTower.coe_toAlgHom', d0ChartFwd, awayLiftAlgHom_algebraMap, d0SrcToTgtLoc,
          aeval_X, hlt, ↓reduceDIte]
        exact IsLocalization.lift_eq _ _
      have hg_zero0 : (aeval (R := K))
          (fun r : Fin 6 ↦ d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 r))))) g = 0 := by
        apply hinj01
        rw [map_zero, ← IsScalarTower.coe_toAlgHom' K (D0Carrier0 Q x) (D0Carrier1 Q x),
          ← AlgHom.comp_apply, comp_aeval]
        have hcomp : (aeval (R := K))
            (fun r : Fin 6 ↦ (IsScalarTower.toAlgHom K (D0Carrier0 Q x) (D0Carrier1 Q x))
              (d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 r)))))) =
            low3C.comp (rename idx6) := by
          apply MvPolynomial.algHom_ext; intro r
          simp only [AlgHom.comp_apply, aeval_X, rename_X, IsScalarTower.coe_toAlgHom', hlow_eq r]
        change (aeval (R := K))
            (fun r : Fin 6 ↦ (IsScalarTower.toAlgHom K (D0Carrier0 Q x) (D0Carrier1 Q x))
              (d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 r)))))) g = 0
        rw [hcomp, AlgHom.comp_apply]
        have hren : rename idx6 g = rename Subtype.val f := by
          rw [rename_rename]
          exact congrArg (fun h ↦ rename h f) (funext fun s ↦ congrArg Subtype.val (e6.apply_symm_apply s))
        rw [hren]; exact hf
      let dirHom : MvPolynomial (Fin 3) K →ₐ[K] D0DiagQuot Q x :=
        (Ideal.Quotient.mkₐ K (d0DiagPrime Q x)).comp (rename idxD3)
      have hdirHom_inj : Function.Injective dirHom := by
        rw [injective_iff_map_eq_zero]; intro p hp
        have hpsi : psi1D0Delta Q x (rename idxD3 p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp hp
        have h1 : (psi1D0Delta Q x).comp (rename idxD3) =
            (IsScalarTower.toAlgHom K (D0Delta8Ring K) (D0Delta8Frac K)).comp (rename (![1, 6, 4] : Fin 3 → Fin 8)) := by
          apply MvPolynomial.algHom_ext; intro i
          fin_cases i <;> simp [idxD3, psi1D0Delta, psi1D0DeltaCoord, d0Direct8]
        rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hpsi
        have h0 := IsFractionRing.injective (D0Delta8Ring K) (D0Delta8Frac K) (by simpa using hpsi)
        exact (rename_injective (![1, 6, 4] : Fin 3 → Fin 8) (by decide)) (by simpa using h0)
      let g33 : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K) :=
        sumAlgEquiv K (Fin 3) (Fin 3) (rename e33.symm g)
      have hmap_eq : rename idxF3 (MvPolynomial.map dirHom.toRingHom g33) =
          (aeval (R := K))
            (fun r : Fin 6 ↦ d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 r))))) g := by
        have h1 : ∀ h : MvPolynomial (Fin 3 ⊕ Fin 3) K,
            rename idxF3 (MvPolynomial.map dirHom.toRingHom (sumAlgEquiv K (Fin 3) (Fin 3) h)) =
              (aeval (R := K)) (fun s : Fin 3 ⊕ Fin 3 ↦
                d0TgtToCarrier0 Q x (X (d0NonPrivToTgt (lowVarIdx 2 (idx6 (e33 s)))))) h := by
          intro h
          induction h using MvPolynomial.induction_on with
          | C a => rw [sumAlgEquiv_C_inl]; simp [dirHom]
          | add h₁ h₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | mul_X h s ih =>
            simp only [map_mul, ih]; congr 1
            rcases s with i | i
            · rw [sumAlgEquiv_X_inl, map_X, rename_X, aeval_X]
              fin_cases i <;> simp [e33, idx6, lowVarIdx, d0NonPrivToTgt, d0TgtToCarrier0, idxF3]
            · rw [sumAlgEquiv_X_inr, map_C, rename_C, aeval_X]
              fin_cases i <;> simp [e33, idx6, lowVarIdx, d0NonPrivToTgt, d0TgtToCarrier0, dirHom, idxD3]
        have h2 := h1 (rename e33.symm g)
        rw [h2, aeval_rename]
        exact congrArg (fun w ↦ (aeval (R := K)) w g) (funext fun r ↦ by simp [e33.apply_symm_apply r])
      rw [← hmap_eq] at hg_zero0
      have hg33_0 : g33 = 0 := MvPolynomial.map_injective dirHom.toRingHom hdirHom_inj
        ((rename_injective idxF3 hidxF3_inj) (by simpa using hg_zero0))
      have hg0 : g = 0 := (rename_injective e33.symm e33.symm.injective)
        ((sumAlgEquiv K (Fin 3) (Fin 3)).injective (by simpa [g33] using hg33_0))
      exact (rename_injective e6.symm e6.symm.injective) (by simpa [g] using hg0)
    have h := height_le_card_compl_of_disjoint_subring S₆ P_low hdisj
    rw [Fintype.card_fin, hS6card] at h
    exact h
  -- `P_low` vanishes at `uLow x`
  have hPlow_pt : ∀ f ∈ P_low, eval (uLow x) f = 0 := by
    intro f hf
    have hev_low3 : ev1.comp low3C = aeval (uLow x) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, low3C, φC, rename_X, IsScalarTower.coe_toAlgHom']
      rw [← AlgHom.comp_apply, hev1_src, d0SrcAtBase, awayLiftAlgHom_algebraMap, aeval_X,
        uLow_eq_d0BasePt_lowVarIdx, aeval_X]
    have he := congrArg ev1 (show low3C f = 0 from hf)
    rw [map_zero, ← AlgHom.comp_apply, hev_low3, aeval_eq_eval] at he
    exact he
  -- Helper: `low3C (lowA7 Q x)` is a unit in `D0Carrier1 Q x`
  have huA3 : IsUnit (low3C (lowA7 Q x)) :=
    (d0Src_lowA7_isUnit Q x 2).map φC.toRingHom
  -- Pull back `hgraph` along `U₁` → `Pa ∈ P_low`
  let Pa : MvPolynomial (Fin 7) K := (-lowB7 Q x) * rename d0ReadA3 S - rename d0ReadA3 R * lowA7 Q x
  have hPa_mem : Pa ∈ P_low := by
    have hg0 := hkill_diag _ hgraph
    have hX5 : φC (d0UpLoc Q x 0 (X 5)) =
        low3C (-lowB7 Q x) * φC (regularInv (d0Src_lowA7_isUnit Q x 2)) := by
      simp only [d0UpLoc, aeval_X, show ¬ (5 : Fin 7).val < 4 by decide, ↓reduceDIte,
        show upSolveFace 0 ⟨(5 : Fin 7).val - 4, by decide⟩ = 2 by decide,
        map_mul, low3C, AlgHom.comp_apply, map_neg, IsScalarTower.coe_toAlgHom']
    have hReadA (P : MvPolynomial (Fin 3) K) :
        φC (d0UpLoc Q x 0 (rename d0UpperRead3 P)) = low3C (rename d0ReadA3 P) := by
      have h1 : (φC.comp (d0UpLoc Q x 0)).comp (rename d0UpperRead3) = low3C.comp (rename d0ReadA3) := by
        apply MvPolynomial.algHom_ext; intro j
        fin_cases j <;> simp [d0UpperRead3, d0ReadA3, d0UpLoc, upDirectIdx, low3C, lowVarIdx]
      exact AlgHom.congr_fun h1 P
    simp only [map_sub, map_mul, hX5, hReadA] at hg0
    change low3C Pa = 0
    simp only [Pa, map_sub, map_mul]
    have hinv := congrArg φC (mul_regularInv (d0Src_lowA7_isUnit Q x 2))
    rw [map_mul, map_one] at hinv
    change low3C (lowA7 Q x) * φC (regularInv (d0Src_lowA7_isUnit Q x 2)) = 1 at hinv
    linear_combination low3C (lowA7 Q x) * hg0 - low3C (-lowB7 Q x) * low3C (rename d0ReadA3 S) * hinv
  -- Pull back `hgraph` along `U₂` (using `hP₂_eq`!) → `Pb ∈ P_low`
  let Pb : MvPolynomial (Fin 7) K := (-lowB7 Q x) * rename d0ReadB3 S - rename d0ReadB3 R * lowA7 Q x
  have hPb_mem : Pb ∈ P_low := by
    have hg0 : psi2C (X 5 * rename d0UpperRead3 S - rename d0UpperRead3 R) = 0 := by
      rw [← hP₂_eq] at hgraph; exact hgraph
    have hX5 : psi2C (X 5) = low3C (-lowB7 Q x) * φC (regularInv (d0Src_lowA7_isUnit Q x 2)) := by
      simp only [psi2C, AlgHom.comp_apply, d0UpLoc, aeval_X, show ¬ (5 : Fin 7).val < 4 by decide,
        ↓reduceDIte, show upSolveFace 1 ⟨(5 : Fin 7).val - 4, by decide⟩ = 2 by decide,
        map_mul, low3C, map_neg, IsScalarTower.coe_toAlgHom']
    have hReadB (P : MvPolynomial (Fin 3) K) :
        psi2C (rename d0UpperRead3 P) = low3C (rename d0ReadB3 P) := by
      have h1 : psi2C.comp (rename d0UpperRead3) = low3C.comp (rename d0ReadB3) := by
        apply MvPolynomial.algHom_ext; intro j
        fin_cases j <;> simp [psi2C, d0UpperRead3, d0ReadB3, d0UpLoc, upDirectIdx, low3C, lowVarIdx]
      exact AlgHom.congr_fun h1 P
    simp only [map_sub, map_mul, hX5, hReadB] at hg0
    change low3C Pb = 0
    simp only [Pb, map_sub, map_mul]
    have hinv := congrArg φC (mul_regularInv (d0Src_lowA7_isUnit Q x 2))
    rw [map_mul, map_one] at hinv
    change low3C (lowA7 Q x) * φC (regularInv (d0Src_lowA7_isUnit Q x 2)) = 1 at hinv
    linear_combination low3C (lowA7 Q x) * hg0 - low3C (-lowB7 Q x) * low3C (rename d0ReadB3 S) * hinv
  -- Step 6: Compute exact normals of `Pa` and `Pb` at `uLow x` and apply `normal_parallel_of_common_height_one_prime`!
  have hptA : uLow x ∘ d0ReadA3 = d0Base8 x ∘ d0Red3 := by
    funext j; rw [← d0Base8_comp_d0Low8 x 2]
    fin_cases j <;> rfl
  have hptB : uLow x ∘ d0ReadB3 = d0Base8 x ∘ d0Red3 := by
    funext j; rw [← d0Base8_comp_d0Low8 x 2]
    fin_cases j <;> rfl
  have hSA_ne : eval (uLow x) (rename d0ReadA3 S) ≠ 0 := by rw [eval_rename, hptA]; exact hSreg
  have hSB_ne : eval (uLow x) (rename d0ReadB3 S) ≠ 0 := by rw [eval_rename, hptB]; exact hSreg
  have hA7_ne : eval (uLow x) (lowA7 Q x) ≠ 0 := by rw [eval_uLow_lowA7 hMA]; exact hA
  have hDA_ne : eval (uLow x) (lowA7 Q x * rename d0ReadA3 S) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA7_ne hSA_ne
  have hDB_ne : eval (uLow x) (lowA7 Q x * rename d0ReadB3 S) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA7_ne hSB_ne
  -- Value equality `eval (-lowB7) * eval S = eval R * eval lowA7`
  have hval_cross : eval (uLow x) (-lowB7 Q x) * eval (d0Base8 x ∘ d0Red3) S =
      eval (d0Base8 x ∘ d0Red3) R * eval (uLow x) (lowA7 Q x) := by
    have h := congrArg (eval (d0Base8 x)) hcross8
    simpa only [map_mul, eval_rename, d0Base8_comp_d0Low8] using h
  -- General quotient-difference normal identity:
  have hdiff_normal (idx : Fin 3 → Fin 7) (hpt : uLow x ∘ idx = d0Base8 x ∘ d0Red3) (s : Fin 7) :
      rationalNormal ((-lowB7 Q x) * rename idx S - rename idx R * lowA7 Q x)
          (lowA7 Q x * rename idx S) (uLow x) s =
        rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s -
          ∑ j : Fin 3, if idx j = s then rationalNormal R S (d0Base8 x ∘ d0Red3) j else 0 := by
    unfold rationalNormal
    have hSev : eval (uLow x) (rename idx S) = eval (d0Base8 x ∘ d0Red3) S := by rw [eval_rename, hpt]
    have hRev : eval (uLow x) (rename idx R) = eval (d0Base8 x ∘ d0Red3) R := by rw [eval_rename, hpt]
    have hS0 : eval (d0Base8 x ∘ d0Red3) S ≠ 0 := hSreg
    have hpR : eval (uLow x) (pderiv s (rename idx R)) =
        ∑ j : Fin 3, if idx j = s then eval (d0Base8 x ∘ d0Red3) (pderiv j R) else 0 := by
      rw [pderiv_rename_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [eval_rename, hpt]
    have hpS : eval (uLow x) (pderiv s (rename idx S)) =
        ∑ j : Fin 3, if idx j = s then eval (d0Base8 x ∘ d0Red3) (pderiv j S) else 0 := by
      rw [pderiv_rename_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [eval_rename, hpt]
    simp only [map_sub, map_mul, pderiv_mul, map_add, hSev, hRev, hpR, hpS]
    have hsum_eq : (∑ j : Fin 3, if idx j = s then
        (eval (d0Base8 x ∘ d0Red3) S * eval (d0Base8 x ∘ d0Red3) (pderiv j R) -
          eval (d0Base8 x ∘ d0Red3) R * eval (d0Base8 x ∘ d0Red3) (pderiv j S)) /
          eval (d0Base8 x ∘ d0Red3) S ^ 2 else 0) =
        (eval (d0Base8 x ∘ d0Red3) S * (∑ j : Fin 3, if idx j = s then eval (d0Base8 x ∘ d0Red3) (pderiv j R) else 0) -
          eval (d0Base8 x ∘ d0Red3) R * (∑ j : Fin 3, if idx j = s then eval (d0Base8 x ∘ d0Red3) (pderiv j S) else 0)) /
          eval (d0Base8 x ∘ d0Red3) S ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_eq]
    field_simp [hA7_ne, hS0]
    ring
  -- Compute `rationalNormal R S (d0Base8 x ∘ d0Red3) 2 = normG Q x 1` by differentiating `hcross8` at `t = 6`!
  have hG2 : rationalNormal R S (d0Base8 x ∘ d0Red3) 2 = normG Q x 1 := by
    have hd6 := congrArg (fun P ↦ eval (d0Base8 x) (pderiv (6 : Fin 8) P)) hcross8
    simp only [pderiv_mul, map_add, map_mul, pderiv_rename_sum, map_sum] at hd6
    have hsumL (P : MvPolynomial (Fin 7) K) :
        (∑ i : Fin 7, eval (d0Base8 x) (if d0Low8 2 i = 6 then rename (d0Low8 2) (pderiv i P) else 0)) =
          eval (uLow x) (pderiv 4 P) + eval (uLow x) (pderiv 5 P) := by
      rw [Fin.sum_univ_seven]
      simp only [show d0Low8 2 0 ≠ 6 by decide, show d0Low8 2 1 ≠ 6 by decide,
        show d0Low8 2 2 ≠ 6 by decide, show d0Low8 2 3 ≠ 6 by decide,
        show d0Low8 2 4 = 6 by decide, show d0Low8 2 5 = 6 by decide,
        show d0Low8 2 6 ≠ 6 by decide, ↓reduceIte, map_zero, zero_add, add_zero,
        eval_rename, d0Base8_comp_d0Low8]
    have hsumR (P : MvPolynomial (Fin 3) K) :
        (∑ j : Fin 3, eval (d0Base8 x) (if d0Red3 j = 6 then rename d0Red3 (pderiv j P) else 0)) =
          eval (d0Base8 x ∘ d0Red3) (pderiv 2 P) := by
      rw [Fin.sum_univ_three]
      simp only [show d0Red3 0 ≠ 6 by decide, show d0Red3 1 ≠ 6 by decide,
        show d0Red3 2 = 6 by decide, ↓reduceIte, map_zero, zero_add, eval_rename]
    rw [hsumL, hsumL, hsumR, hsumR, eval_rename, eval_rename, eval_rename, eval_rename,
      d0Base8_comp_d0Low8] at hd6
    have hν4 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 4 = normG Q x 1 := by
      rw [rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]; rfl
    have hν5 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 5 = 0 := by
      rw [rationalNormal_low7_eq hMA hΔ hα hA 5, fam0Free_val_eq.2.2.2.2.2.1]; exact hg2
    rw [← hν4]
    have hsum45 : rationalNormal R S (d0Base8 x ∘ d0Red3) 2 =
        rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 4 +
        rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 5 := by
      unfold rationalNormal
      field_simp [hA7_ne, hSreg]
      linear_combination
        -eval (uLow x) (lowA7 Q x) * eval (d0Base8 x ∘ d0Red3) S * hd6 +
        (eval (uLow x) (lowA7 Q x) * eval (d0Base8 x ∘ d0Red3) (pderiv 2 S) +
          (eval (uLow x) (pderiv 4 (lowA7 Q x)) + eval (uLow x) (pderiv 5 (lowA7 Q x))) *
            eval (d0Base8 x ∘ d0Red3) S) * hval_cross
    rw [hsum45, hν5, add_zero]
  -- Exact normal entries: `nB 1 ≠ 0`, `nB 4 = 0`, `nA 4 = normG Q x 1 ≠ 0`!
  have hnB1 : rationalNormal Pb (lowA7 Q x * rename d0ReadB3 S) (uLow x) 1 ≠ 0 := by
    rw [hdiff_normal d0ReadB3 hptB 1]
    have h0 : (∑ j : Fin 3, if d0ReadB3 j = 1 then rationalNormal R S (d0Base8 x ∘ d0Red3) j else 0) = 0 := by
      simp [Fin.sum_univ_three, d0ReadB3]
    rw [h0, sub_zero, rationalNormal_low7_eq hMA hΔ hα hA 1, fam0Free_val_eq.2.1]
    exact div_ne_zero (neg_ne_zero.mpr hp) hA
  have hnB4 : rationalNormal Pb (lowA7 Q x * rename d0ReadB3 S) (uLow x) 4 = 0 := by
    rw [hdiff_normal d0ReadB3 hptB 4]
    have h1 : (∑ j : Fin 3, if d0ReadB3 j = 4 then rationalNormal R S (d0Base8 x ∘ d0Red3) j else 0) =
        rationalNormal R S (d0Base8 x ∘ d0Red3) 2 := by
      simp [Fin.sum_univ_three, d0ReadB3]
    rw [h1, hG2, rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]
    exact sub_self (normG Q x 1)
  have hnA4 : rationalNormal Pa (lowA7 Q x * rename d0ReadA3 S) (uLow x) 4 = normG Q x 1 := by
    rw [hdiff_normal d0ReadA3 hptA 4]
    have h0 : (∑ j : Fin 3, if d0ReadA3 j = 4 then rationalNormal R S (d0Base8 x ∘ d0Red3) j else 0) = 0 := by
      simp [Fin.sum_univ_three, d0ReadA3]
    rw [h0, sub_zero, rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]
    rfl
  have hPb_ne : Pb ≠ 0 := by
    intro hz; rw [hz] at hnB1; simp [rationalNormal] at hnB1
  have hPlow_ht1 : P_low.height = 1 := by
    refine le_antisymm hPlow_le1 (Order.one_le_iff_ne_zero.mpr fun hz ↦ ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.mp hz
    exact hPb_ne (by simpa only [hb, Ideal.mem_bot] using hPb_mem)
  have hnB_ne : rationalNormal Pb (lowA7 Q x * rename d0ReadB3 S) (uLow x) ≠ 0 :=
    fun hz ↦ hnB1 (congrFun hz 1)
  obtain ⟨t, ht⟩ := normal_parallel_of_common_height_one_prime P_low hPlow_ht1 (uLow x) hPlow_pt
    Pb (lowA7 Q x * rename d0ReadB3 S) Pa (lowA7 Q x * rename d0ReadA3 S)
    hPb_mem hPa_mem hDB_ne hDA_ne hnB_ne
  have h4 := congrFun ht 4
  simp only [Pi.smul_apply, smul_eq_mul, hnA4, hnB4, mul_zero] at h4
  exact hg1 h4

end D0ReducedN12

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel.d0_factor_of_nondead
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel.d0_n12_g2_unit_of_nondead
