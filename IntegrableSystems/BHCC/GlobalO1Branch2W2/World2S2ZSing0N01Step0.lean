/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapHeight
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapComponents
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Theorem N01, Step 0: Full Support `(F1)`, `Δ₀₁`, and Lemma 0 (`F = F(b, s₀, w₀₁, l₀)`)

Establishes the algebraic foundations for Theorem N01:
1. Full-support nonvanishing `(F1)` for both the forward rule `τ = -B₁₅ / A₁₅` and every
   single-slot reverse root `Λ_p(X'; t)` of an irreducible multiaffine full-support `Q`.
2. The 19-variable symmetric locus `Δ₀₁` (`Delta01Ring`, `Delta01Frac`, `delta01InitHom`),
   factoring through `deltaMap 0`.
3. **Lemma 0:** under `VAN(01)` (`deltaMap 0 N = 0 ∧ deltaMap 0 D = 0`) and a layered point `x`
   with `A(x) ≠ 0`, `F := τ|_{Σ₀₁}` depends only on the four coordinates `(b, s₀, w₀₁, l₀)`:
   it admits a globally reduced 4-variable fraction `RF / SF` with `SF` nonzero at the layered
   point and, when `g₀ + g₁ ≠ 0`, `fracDeriv 3 (RF / SF) ≠ 0` (`F_{l₀} ≠ 0`).
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open UnitLinks Bootstrap
open Function hiding eval

variable {K : Type*} [Field K]

/-! ## Section 1: Raw 15-variable `(A₁₅, B₁₅)`, `(F1)` Full Support, and Single-Slot Inverses -/

/-- Raw 15-variable slope polynomial `A₁₅(X) = (∂_{top} Q)(X, 0)`. -/
def n01A15 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 15) K :=
  regPsi (0 : Vertex 4 → K) (pderiv top4V Q)

/-- Raw 15-variable constant polynomial `B₁₅(X) = Q(X, 0)`. -/
def n01B15 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 15) K :=
  regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)

/-- Raw 15-variable rational rule `τ = -B₁₅ / A₁₅` in `FractionRing (MvPolynomial (Fin 15) K)`. -/
def n01Tau (Q : MvPolynomial (Vertex 4) K) : FractionRing (MvPolynomial (Fin 15) K) :=
  algebraMap (MvPolynomial (Fin 15) K) _ (-n01B15 Q) /
    algebraMap (MvPolynomial (Fin 15) K) _ (n01A15 Q)

theorem eval_n01A15 (Q : MvPolynomial (Vertex 4) K) (u : Fin 15 → K) :
    eval u (n01A15 Q) = eval (embedV4 u) (pderiv top4V Q) := by
  rw [n01A15, eval_regPsi, add_zero]

theorem eval_n01B15 (Q : MvPolynomial (Vertex 4) K) (u : Fin 15 → K) :
    eval u (n01B15 Q) = eval (embedV4 u) (killVarBT top4V Q) := by
  rw [n01B15, eval_regPsi, add_zero]

private theorem eval_eq_of_deg0 {σ : Type*} [DecidableEq σ] {v : σ} {P : MvPolynomial σ K}
    (h : P.degreeOf v = 0) {f g : σ → K} (hfg : ∀ w, w ≠ v → f w = g w) :
    eval f P = eval g P := by
  simpa only [eval₂_id] using eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) h hfg

private theorem pderiv_rename_of_inj_top {α σ : Type*} [DecidableEq α] [DecidableEq σ]
    (f : α → σ) (hf : Function.Injective f) (a : α) (P : MvPolynomial α K) :
    pderiv (f a) (rename f P) = rename f (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b ih =>
    simp only [map_mul, rename_X, pderiv_mul, ih, pderiv_X]
    by_cases hba : b = a
    · subst hba; simp
    · simp [Pi.single_eq_of_ne hba, Pi.single_eq_of_ne (hf.ne hba)]

private theorem fracDeriv_X_n01 {σ : Type*} [Fintype σ] [DecidableEq σ] (u v : σ) :
    fracDeriv u (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X v)) =
      if u = v then 1 else 0 := by
  rw [fracDeriv_algebraMap, pderiv_X]
  by_cases h : u = v <;> simp [h]

theorem pderiv_regPsi_zero (P : MvPolynomial (Vertex 4) K) (r : Fin 15) :
    pderiv r (regPsi (0 : Vertex 4 → K) P) = regPsi (0 : Vertex 4 → K) (pderiv (v4Low r) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [regPsi]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [regPsi, map_mul, aeval_X, pderiv_mul, pderiv_X, regG15,
      Pi.zero_apply, map_zero, add_zero] at ih ⊢
    rw [ih]
    by_cases hv : v = top4V
    · subst hv; simp [v4LowIdx_top4V, Pi.single_eq_of_ne (v4Low_ne_top r).symm]
    · obtain ⟨r', rfl⟩ := v4Low_of_ne_top v hv
      simp only [v4LowIdx_v4Low, Option.elim_some, pderiv_X]
      by_cases hrr : r' = r
      · subst hrr; simp [v4LowIdx_v4Low]
      · have hne : v4Low r' ≠ v4Low r := fun h ↦ hrr (v4Low_injective h)
        simp [v4LowIdx_v4Low, Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne hne]

theorem pderiv_n01A15 (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) :
    pderiv r (n01A15 Q) = regPsi (0 : Vertex 4 → K) (pderiv (v4Low r) (pderiv top4V Q)) :=
  pderiv_regPsi_zero (pderiv top4V Q) r

theorem pderiv_n01B15 (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) :
    pderiv r (n01B15 Q) = regPsi (0 : Vertex 4 → K) (pderiv (v4Low r) (killVarBT top4V Q)) :=
  pderiv_regPsi_zero (killVarBT top4V Q) r

theorem n01A15_eq_zero_iff [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    n01A15 Q = 0 ↔ pderiv top4V Q = 0 := by
  constructor
  · intro h0
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Vertex 4) K) ≠ 0) fun u _ ↦ ?_
    have hdeg : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have he := congrArg (eval (fun r : Fin 15 ↦ u (v4Low r))) h0
    rw [map_zero, eval_n01A15] at he
    rw [← he]
    refine eval_eq_of_deg0 hdeg fun v hv ↦ ?_
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp [embedV4, v4LowIdx_v4Low]
  · intro h0; rw [n01A15, h0, map_zero]

theorem regPsi_zero_eq_zero_of_degTop0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hdeg : P.degreeOf top4V = 0) (h0 : regPsi (0 : Vertex 4 → K) P = 0) : P = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Vertex 4) K) ≠ 0) fun u _ ↦ ?_
  have he := congrArg (eval (fun r : Fin 15 ↦ u (v4Low r))) h0
  rw [map_zero, eval_regPsi, add_zero] at he
  rw [← he]
  refine eval_eq_of_deg0 hdeg fun v hv ↦ ?_
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
  simp [embedV4, v4LowIdx_v4Low]

theorem n01A15_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (ht : top4V ∈ Q.vars) : n01A15 Q ≠ 0 := by
  intro hz
  have hp0 : pderiv top4V Q = 0 := (n01A15_eq_zero_iff hMA).mp hz
  have he := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
  rw [hp0, mul_zero, add_zero] at he
  exact mem_vars_iff_degreeOf_ne_zero.mp ht (he ▸ degreeOf_killVarBT_self top4V Q)

theorem isRelPrime_n01A15_n01B15 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (ht : top4V ∈ Q.vars) :
    IsRelPrime (n01A15 Q) (n01B15 Q) := by
  have hA4 : pderiv top4V Q ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA ht ((n01A15_eq_zero_iff hMA).mpr h0)
  have hcop4 := isRelPrime_pderiv_killVarBT (hMA top4V) hI hA4
  have hren (F : MvPolynomial (Fin 15) K) :
      regPsi (0 : Vertex 4 → K) (rename v4Low F) = F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [regPsi]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p r ih =>
      rw [map_mul, rename_X, map_mul, ih]
      simp [regPsi, regG15, v4LowIdx_v4Low]
  have hback (P : MvPolynomial (Vertex 4) K) (hdeg : P.degreeOf top4V = 0) :
      rename v4Low (regPsi (0 : Vertex 4 → K) P) = P := by
    apply sub_eq_zero.mp
    apply regPsi_zero_eq_zero_of_degTop0
    · refine Nat.le_zero.mp ((degreeOf_sub_le top4V _ _).trans (max_le ?_ hdeg.le))
      have hnot : top4V ∉ (rename v4Low (regPsi (0 : Vertex 4 → K) P)).vars := by
        intro hm
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (vars_rename v4Low _ hm)
        exact v4Low_ne_top r hr
      exact Nat.le_zero.mpr (by rwa [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero])
    · rw [map_sub, hren, sub_self]
  intro d hdA hdB
  have hdA4 : rename v4Low d ∣ pderiv top4V Q := by
    obtain ⟨u, hu⟩ := hdA
    refine ⟨rename v4Low u, ?_⟩
    rw [← map_mul, ← hu, n01A15, hback _ (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))]
  have hdB4 : rename v4Low d ∣ killVarBT top4V Q := by
    obtain ⟨u, hu⟩ := hdB
    refine ⟨rename v4Low u, ?_⟩
    rw [← map_mul, ← hu, n01B15, hback _ (degreeOf_killVarBT_self top4V Q)]
  have hu4 : IsUnit (rename v4Low d) := hcop4 hdA4 hdB4
  have hu15 := hu4.map (regPsi (0 : Vertex 4 → K))
  rwa [hren] at hu15

theorem regPsi_zero_degreeOf_le (P : MvPolynomial (Vertex 4) K) (r : Fin 15) :
    (regPsi (0 : Vertex 4 → K) P).degreeOf r ≤ P.degreeOf (v4Low r) := by
  classical
  rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le r _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hmon : regPsi (0 : Vertex 4 → K) (monomial d (P.coeff d)) =
      if d top4V = 0 then monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d (v4Low i)) (P.coeff d) else 0 := by
    rw [regPsi, aeval_monomial, MvPolynomial.algebraMap_eq]
    simp only [Pi.zero_apply, map_zero, add_zero]
    by_cases ht : d top4V = 0
    · simp only [ht, ↓reduceIte, Finsupp.prod]
      have hprod : (∏ x ∈ d.support, (regG15 x : MvPolynomial (Fin 15) K) ^ d x) =
          monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d (v4Low i)) (1 : K) := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_bij (fun (v : Vertex 4) (_ : v ∈ d.support) ↦ (v4LowIdx v).getD 0) ?_ ?_ ?_ ?_
        · intro v hv
          have hne : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht)
          obtain ⟨i, rfl⟩ := v4Low_of_ne_top v hne
          simp [v4LowIdx_v4Low, Finsupp.mem_support_iff.mp hv]
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : v₁ ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv₁ (h ▸ ht)
          have h2 : v₂ ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv₂ (h ▸ ht)
          obtain ⟨i₁, rfl⟩ := v4Low_of_ne_top v₁ h1
          obtain ⟨i₂, rfl⟩ := v4Low_of_ne_top v₂ h2
          simp only [v4LowIdx_v4Low, Option.getD_some] at heq
          rw [heq]
        · intro i hi
          have hdi : d (v4Low i) ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hi
          refine ⟨v4Low i, Finsupp.mem_support_iff.mpr hdi, by simp [v4LowIdx_v4Low]⟩
        · intro v hv
          have hne : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht)
          obtain ⟨i, rfl⟩ := v4Low_of_ne_top v hne
          simp [regG15, v4LowIdx_v4Low]
      rw [hprod, C_mul_monomial, mul_one]
    · simp only [ht, ↓reduceIte, Finsupp.prod]
      have hmem : top4V ∈ d.support := Finsupp.mem_support_iff.mpr ht
      have h0 : (regG15 top4V : MvPolynomial (Fin 15) K) ^ d top4V = 0 := by
        rw [show (regG15 top4V : MvPolynomial (Fin 15) K) = 0 by simp [regG15, v4LowIdx_top4V],
          zero_pow ht]
      rw [Finset.prod_eq_zero hmem h0, mul_zero]
  rw [hmon]
  split_ifs with ht
  · by_cases hc : P.coeff d = 0
    · simp [hc]
    · rw [degreeOf_monomial_eq _ _ hc]
      simpa using monomial_le_degreeOf (v4Low r) hd
  · simp

theorem n01A15_degreeOf_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (r : Fin 15) : (n01A15 Q).degreeOf r ≤ 1 :=
  (regPsi_zero_degreeOf_le (pderiv top4V Q) r).trans
    ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _))

theorem n01B15_degreeOf_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (r : Fin 15) : (n01B15 Q).degreeOf r ≤ 1 :=
  (regPsi_zero_degreeOf_le (killVarBT top4V Q) r).trans
    ((GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _))

/-- **Full Support `(F1)` for `τ = -B₁₅ / A₁₅`:** every coordinate partial derivative of `τ`
is a nonzero rational function. -/
theorem fracDeriv_n01Tau_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (r : Fin 15) :
    fracDeriv r (n01Tau Q) ≠ 0 := by
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  have hA0 : n01A15 Q ≠ 0 := n01A15_ne_zero hMA ht
  have hcop : IsRelPrime (-n01B15 Q) (n01A15 Q) :=
    (isRelPrime_n01A15_n01B15 hMA hI ht).symm.neg_left
  intro hz
  rw [n01Tau, fracDeriv_div r (-n01B15 Q) (n01A15 Q) hA0] at hz
  have hmapA : algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
      (n01A15 Q) ≠ 0 := fun h0 ↦
    hA0 (IsFractionRing.injective (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
      (by simpa only [map_zero] using h0))
  have hnum : pderiv r (-n01B15 Q) * n01A15 Q - (-n01B15 Q) * pderiv r (n01A15 Q) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K)) (by
      simpa only [map_sub, map_mul, map_zero] using
        (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hmapA))
  obtain ⟨hB0, hA0'⟩ := reduced_fraction_derivatives_zero hcop hnum
  rw [map_neg, neg_eq_zero, pderiv_n01B15] at hB0
  rw [pderiv_n01A15] at hA0'
  have hB4 : pderiv (v4Low r) (killVarBT top4V Q) = 0 :=
    regPsi_zero_eq_zero_of_degTop0
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans (degreeOf_killVarBT_self top4V Q).le))
      hB0
  have hA4 : pderiv (v4Low r) (pderiv top4V Q) = 0 :=
    regPsi_zero_eq_zero_of_degTop0
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
        (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le))
      hA0'
  have hQ0 : pderiv (v4Low r) Q = 0 := by
    have he := congrArg (pderiv (v4Low r)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (v4Low_ne_top r).symm,
      hB4, hA4] at he
    simpa using he
  have hdeg0 : Q.degreeOf (v4Low r) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hQ0
  rw [hFull (v4Low r)] at hdeg0
  exact one_ne_zero hdeg0

/-- Single-slot reverse-root numerator: for slot `p : Fin 15`, viewing `X p` as the top variable
`t` in `Q(X', X_p, t) = (a t + b) X_p + (c t + d)`, `revRootNum Q p = -(c t + d)`. -/
def revRootNum (Q : MvPolynomial (Vertex 4) K) (p : Fin 15) : MvPolynomial (Fin 15) K :=
  -(killVarBT p (n01A15 Q) * X p + killVarBT p (n01B15 Q))

/-- Single-slot reverse-root denominator: `revRootDen Q p = a t + b`. -/
def revRootDen (Q : MvPolynomial (Vertex 4) K) (p : Fin 15) : MvPolynomial (Fin 15) K :=
  pderiv p (n01A15 Q) * X p + pderiv p (n01B15 Q)

/-- Single-slot reverse root `Λ_p(X'; t) = -(c t + d) / (a t + b)` in `FractionRing (MvPolynomial (Fin 15) K)`,
where coordinate `p` carries the top value `t`. -/
def revRootFrac (Q : MvPolynomial (Vertex 4) K) (p : Fin 15) :
    FractionRing (MvPolynomial (Fin 15) K) :=
  algebraMap (MvPolynomial (Fin 15) K) _ (revRootNum Q p) /
    algebraMap (MvPolynomial (Fin 15) K) _ (revRootDen Q p)

theorem revRootDen_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (p : Fin 15) :
    revRootDen Q p ≠ 0 := by
  intro hz
  have hdegA : (pderiv p (n01A15 Q)).degreeOf p = 0 :=
    degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA p)
  have hdegB : (pderiv p (n01B15 Q)).degreeOf p = 0 :=
    degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA p)
  have hpd := congrArg (pderiv p) hz
  have hpdA0 : pderiv p (pderiv p (n01A15 Q)) = 0 :=
    pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact hdegA)
  have hpdB0 : pderiv p (pderiv p (n01B15 Q)) = 0 :=
    pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact hdegB)
  rw [map_zero, revRootDen, map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, hpdA0, hpdB0] at hpd
  simp only [mul_one, zero_mul, add_zero, zero_add] at hpd
  rw [revRootDen, hpd, zero_mul, zero_add] at hz
  rw [pderiv_n01A15] at hpd
  rw [pderiv_n01B15] at hz
  have hA4 : pderiv (v4Low p) (pderiv top4V Q) = 0 :=
    regPsi_zero_eq_zero_of_degTop0
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
        (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le)) hpd
  have hB4 : pderiv (v4Low p) (killVarBT top4V Q) = 0 :=
    regPsi_zero_eq_zero_of_degTop0
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
        (degreeOf_killVarBT_self top4V Q).le)) hz
  have hQ0 : pderiv (v4Low p) Q = 0 := by
    have he := congrArg (pderiv (v4Low p)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (v4Low_ne_top p).symm, hA4, hB4] at he
    simpa using he
  have hdeg0 : Q.degreeOf (v4Low p) = 0 := by
    have hv : v4Low p ∉ Q.vars := by
      intro hm
      have h1 : Q.degreeOf (v4Low p) = 1 := hFull (v4Low p)
      have he := eq_killVarBT_add_X_mul_pderiv (v := v4Low p) (hMA (v4Low p))
      rw [hQ0, mul_zero, add_zero] at he
      have hd0 : Q.degreeOf (v4Low p) = 0 := by rw [he]; exact degreeOf_killVarBT_self (v4Low p) Q
      omega
    exact not_ne_iff.mp (mem_vars_iff_degreeOf_ne_zero.not.mp hv)
  rw [hFull (v4Low p)] at hdeg0
  exact one_ne_zero hdeg0

private theorem swap_top_A15_B15 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (p : Fin 15) :
    let sw : Vertex 4 → Vertex 4 := Equiv.swap (v4Low p) top4V
    n01A15 (rename sw Q) = revRootDen Q p ∧ -n01B15 (rename sw Q) = revRootNum Q p := by
  intro sw
  have hsw_inv : Function.Involutive sw := fun v ↦ Equiv.swap_apply_self _ _ v
  let Q' : MvPolynomial (Vertex 4) K := rename sw Q
  constructor
  · apply sub_eq_zero.mp
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (Fin 15) K) ≠ 0) fun u _ ↦ ?_
    rw [map_sub, eval_n01A15]
    have hpd : pderiv top4V Q' = rename sw (pderiv (v4Low p) Q) := by
      have hp := pderiv_rename_of_inj_top sw hsw_inv.injective (v4Low p) Q
      have hswp : sw (v4Low p) = top4V := Equiv.swap_apply_left _ _
      simpa only [Q', hswp] using hp
    rw [hpd, eval_rename]
    have hexp := congrArg (pderiv (v4Low p))
      (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (v4Low_ne_top p).symm,
      zero_mul, zero_add] at hexp
    rw [hexp, map_add, map_mul, eval_X]
    have htop : (embedV4 u ∘ sw) top4V = u p := by simp [sw, embedV4, v4LowIdx_v4Low]
    rw [htop, revRootDen, map_add, map_mul, eval_X, pderiv_n01A15, pderiv_n01B15,
      eval_regPsi, eval_regPsi]
    simp only [add_zero]
    have hcongr (R : MvPolynomial (Vertex 4) K) (hnt : R.degreeOf top4V = 0)
        (hnp : R.degreeOf (v4Low p) = 0) :
        eval (embedV4 u ∘ sw) R = eval (embedV4 u) R := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun m hm ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwm : w ∈ R.vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, hw⟩
      have hwt : w ≠ top4V := fun e ↦ mem_vars_iff_degreeOf_ne_zero.mp (e ▸ hwm) hnt
      have hwp : w ≠ v4Low p := fun e ↦ mem_vars_iff_degreeOf_ne_zero.mp (e ▸ hwm) hnp
      simp [sw, Equiv.swap_apply_of_ne_of_ne hwp hwt]
    rw [hcongr (pderiv (v4Low p) (killVarBT top4V Q))
        (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans (degreeOf_killVarBT_self top4V Q).le))
        (degreeOf_pderiv_self_eq_zero_bt ((GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _))),
      hcongr (pderiv (v4Low p) (pderiv top4V Q))
        (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le))
        (degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)))]
    ring
  · apply sub_eq_zero.mp
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (Fin 15) K) ≠ 0) fun u _ ↦ ?_
    rw [map_sub, map_neg, eval_n01B15, eval_killVarBT]
    change -(eval (update (embedV4 u) top4V 0) (rename sw Q)) - eval u (revRootNum Q p) = 0
    rw [eval_rename]
    have harg : update (embedV4 u) top4V 0 ∘ sw = update (embedV4 u ∘ sw) (v4Low p) 0 := by
      funext w
      by_cases hwp : w = v4Low p
      · subst hwp; simp [sw]
      · by_cases hwt : w = top4V
        · subst hwt; simp [sw, v4Low_ne_top p, (v4Low_ne_top p).symm]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hwp hwt, update_of_ne hwt, update_of_ne hwp]
    rw [harg]
    conv_lhs =>
      arg 1; arg 1; arg 2
      rw [eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)]
    rw [map_add, map_mul, eval_X]
    have htop : update (embedV4 u ∘ sw) (v4Low p) 0 top4V = u p := by
      rw [update_of_ne (v4Low_ne_top p).symm]; simp [sw, embedV4, v4LowIdx_v4Low]
    rw [htop, revRootNum, map_neg, map_add, map_mul, eval_X, eval_killVarBT, eval_killVarBT,
      eval_killVarBT, eval_n01A15, eval_n01B15]
    rw [eval_killVarBT]
    have hcongr (R : MvPolynomial (Vertex 4) K) (hnt : R.degreeOf top4V = 0) :
        eval (update (embedV4 u ∘ sw) (v4Low p) 0) R = eval (embedV4 (update u p 0)) R := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun m hm ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwm : w ∈ R.vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, hw⟩
      have hwt : w ≠ top4V := fun e ↦ mem_vars_iff_degreeOf_ne_zero.mp (e ▸ hwm) hnt
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top w hwt
      by_cases hrp : r = p
      · subst hrp; simp [embedV4, v4LowIdx_v4Low]
      · have hne : v4Low r ≠ v4Low p := fun h ↦ hrp (v4Low_injective h)
        simp [sw, Equiv.swap_apply_of_ne_of_ne hne hwt, update_of_ne hne,
          embedV4, v4LowIdx_v4Low, update_of_ne hrp]
    have hcongr0 : eval (update (update (embedV4 u ∘ sw) (v4Low p) 0) top4V 0) Q =
        eval (update (embedV4 (update u p 0)) top4V 0) Q := by
      conv_lhs => rw [← eval_killVarBT]
      conv_rhs => rw [← eval_killVarBT]
      exact hcongr (killVarBT top4V Q) (degreeOf_killVarBT_self top4V Q)
    rw [hcongr0, hcongr (pderiv top4V Q) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))]
    ring

theorem isRelPrime_revRootNum_revRootDen [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (p : Fin 15) :
    IsRelPrime (revRootNum Q p) (revRootDen Q p) := by
  let sw : Vertex 4 → Vertex 4 := Equiv.swap (v4Low p) top4V
  have hsw_inv : Function.Involutive sw := fun v ↦ Equiv.swap_apply_self _ _ v
  let Q' : MvPolynomial (Vertex 4) K := rename sw Q
  have hMA' : IsMultiAffine Q' := fun v ↦ by
    have h1 := degreeOf_rename_of_injective (R := K) (p := Q) hsw_inv.injective (sw v)
    rw [hsw_inv v] at h1
    exact h1 ▸ hMA (sw v)
  have hI' : Irreducible Q' :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (Equiv.swap (v4Low p) top4V)).toMulEquiv).mpr hI
  have ht' : top4V ∈ Q'.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have h1 := degreeOf_rename_of_injective (R := K) (p := Q) hsw_inv.injective (v4Low p)
    have hswp : sw (v4Low p) = top4V := Equiv.swap_apply_left _ _
    rw [hswp] at h1; rw [h1, hFull (v4Low p)]; exact one_ne_zero
  obtain ⟨hA', hB'⟩ := swap_top_A15_B15 hMA p
  have hcop' := (isRelPrime_n01A15_n01B15 hMA' hI' ht').symm.neg_left
  rwa [hA', hB'] at hcop'

/-- **Full Support `(F1)` for every single-slot reverse root `Λ_p(X'; t)`:**
every partial derivative of `revRootFrac Q p` (including in the top slot `p`, i.e., `∂_t Λ_p`,
and in every other slot `v ≠ p`) is nonzero! -/
theorem fracDeriv_revRootFrac_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (p v : Fin 15) :
    fracDeriv v (revRootFrac Q p) ≠ 0 := by
  let sw : Vertex 4 → Vertex 4 := Equiv.swap (v4Low p) top4V
  have hsw_inv : Function.Involutive sw := fun v ↦ Equiv.swap_apply_self _ _ v
  let Q' : MvPolynomial (Vertex 4) K := rename sw Q
  have hMA' : IsMultiAffine Q' := fun w ↦ by
    have h1 := degreeOf_rename_of_injective (R := K) (p := Q) hsw_inv.injective (sw w)
    rw [hsw_inv w] at h1; exact h1 ▸ hMA (sw w)
  have hI' : Irreducible Q' :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (Equiv.swap (v4Low p) top4V)).toMulEquiv).mpr hI
  have hFull' : ∀ w : Vertex 4, Q'.degreeOf w = 1 := fun w ↦ by
    have h1 := degreeOf_rename_of_injective (R := K) (p := Q) hsw_inv.injective (sw w)
    rw [hsw_inv w] at h1; exact h1.trans (hFull (sw w))
  obtain ⟨hA', hB'⟩ := swap_top_A15_B15 hMA p
  have htau_eq : revRootFrac Q p = n01Tau Q' := by
    rw [revRootFrac, n01Tau, hA', hB']
  rw [htau_eq]
  exact fracDeriv_n01Tau_ne_zero hMA' hI' hFull' v

/-! ## Section 2: General `fracDeriv` Helpers for Injective Coordinate Renames -/

/-- `pderiv` commutes with injective `rename` on its image. -/
theorem pderiv_rename_of_inj {α σ : Type*} [DecidableEq α] [DecidableEq σ]
    (f : α → σ) (hf : Function.Injective f) (a : α) (P : MvPolynomial α K) :
    pderiv (f a) (rename f P) = rename f (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b ih =>
    simp only [map_mul, rename_X, pderiv_mul, ih, pderiv_X]
    by_cases hba : b = a
    · subst hba; simp
    · simp [Pi.single_eq_of_ne hba, Pi.single_eq_of_ne (hf.ne hba)]

/-- `pderiv` kills `rename f P` outside `Set.range f`. -/
theorem pderiv_rename_eq_zero_of_notMem {α σ : Type*} [DecidableEq σ]
    (f : α → σ) (t : σ) (ht : ∀ a : α, f a ≠ t) (P : MvPolynomial α K) :
    pderiv t (rename f P) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename f P hm)
  exact ht a ha

/-- Injective coordinate pullback preserves vanishing of `fracDeriv` on a fraction! -/
theorem fracDeriv_rename_frac_eq_zero_iff {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (f : α → σ) (hf : Function.Injective f)
    {P D : MvPolynomial α K} (hD : D ≠ 0) (a : α) :
    fracDeriv (f a)
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename f P) /
       algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename f D)) = 0 ↔
    fracDeriv a
      (algebraMap (MvPolynomial α K) (FractionRing (MvPolynomial α K)) P /
       algebraMap (MvPolynomial α K) (FractionRing (MvPolynomial α K)) D) = 0 := by
  have hDf : rename f D ≠ 0 := fun h0 ↦ hD (rename_injective f hf (h0.trans (map_zero _).symm))
  have hmD : algebraMap (MvPolynomial α K) (FractionRing (MvPolynomial α K)) D ≠ 0 :=
    fun h0 ↦ hD (IsFractionRing.injective (MvPolynomial α K) (FractionRing (MvPolynomial α K))
      (by simpa only [map_zero] using h0))
  have hmDf : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename f D) ≠ 0 :=
    fun h0 ↦ hDf (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
      (by simpa only [map_zero] using h0))
  rw [fracDeriv_div (f a) (rename f P) (rename f D) hDf, fracDeriv_div a P D hD]
  rw [div_eq_zero_iff, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hmDf),
    or_iff_left (pow_ne_zero 2 hmD)]
  rw [pderiv_rename_of_inj f hf a P, pderiv_rename_of_inj f hf a D,
    ← map_mul, ← map_mul, ← map_sub]
  constructor
  · intro h0
    have h1 := IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
      (h0.trans (map_zero _).symm)
    have h2 := rename_injective f hf (h1.trans (map_zero _).symm)
    rw [h2, map_zero]
  · intro h0
    have h1 := IsFractionRing.injective (MvPolynomial α K) (FractionRing (MvPolynomial α K))
      (h0.trans (map_zero _).symm)
    rw [h1, map_zero, map_zero]

/-- `fracDeriv` of a renamed fraction vanishes outside `Set.range f`. -/
theorem fracDeriv_rename_frac_eq_zero_of_notMem {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : α → σ) {P D : MvPolynomial α K} (hDf : rename f D ≠ 0) (t : σ) (ht : ∀ a : α, f a ≠ t) :
    fracDeriv t
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename f P) /
       algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename f D)) = 0 := by
  rw [fracDeriv_div t (rename f P) (rename f D) hDf,
    pderiv_rename_eq_zero_of_notMem f t ht P, pderiv_rename_eq_zero_of_notMem f t ht D]
  simp

/-! ## Section 3: 19-Variable Coordinate Ring of `Δ₀₁` -/

/-- 19-variable polynomial ring of `Δ₀₁`. -/
abbrev Delta01Ring (K : Type*) [Field K] := MvPolynomial (Fin 19) K

/-- 19-variable rational function field of `Δ₀₁`. -/
abbrev Delta01Frac (K : Type*) [Field K] := FractionRing (Delta01Ring K)

/-- Canonical representatives in `Fin 26` of the 19 `Δ₀₁` orbits (swap of directions `0, 1`). -/
def delta01Rep : Fin 19 → Fin 26 :=
  ![0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25]

/-- Orbit index in `Fin 19` of each of the 26 initial coordinates under swap `(0, 1)`. -/
def delta01Index : Fin 26 → Fin 19 :=
  ![0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 15, 16, 17, 18]

theorem delta01Index_rep : ∀ j : Fin 19, delta01Index (delta01Rep j) = j := by decide

theorem weight_delta01Rep_index : ∀ col : Fin 26,
    weight (v5Init (delta01Rep (delta01Index col))) = weight (v5Init col) := by decide

/-- 19-variable projection of `InitRing K` onto `Δ₀₁`. -/
def delta01InitHom : InitRing K →ₐ[K] Delta01Ring K :=
  rename fun M : InitialVertex 4 ↦ delta01Index ((v5InitIdx M.val).getD 0)

theorem delta01InitHom_comp_deltaMap :
    (delta01InitHom (K := K)).comp (deltaMap 0) = delta01InitHom := by
  apply MvPolynomial.algHom_ext
  intro M
  simp only [AlgHom.comp_apply, deltaMap, delta01InitHom, rename_X]
  congr 1
  have h : ∀ M : InitialVertex 4,
      delta01Index ((v5InitIdx (deltaRep 0 M).val).getD 0) =
        delta01Index ((v5InitIdx M.val).getD 0) := by decide
  exact h M

/-- Layered point restricted to the 19 `Δ₀₁` orbit coordinates. -/
def baseDelta01 (x : Fin 4 → K) : Fin 19 → K :=
  fun j ↦ baseInit x (initialColumn (delta01Rep j))

theorem eval_baseDelta01_delta01InitHom (x : Fin 4 → K) (P : InitRing K) :
    eval (baseDelta01 x) (delta01InitHom P) = eval (baseInit x) P := by
  rw [delta01InitHom, eval_rename]
  apply congrArg (fun y : InitialData 4 K ↦ eval y P)
  funext M
  have hM : ∃ col : Fin 26, initialColumn col = M :=
    (show ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M by decide) M
  obtain ⟨col, rfl⟩ := hM
  simp [Function.comp_apply, baseDelta01, baseInit, layB, w3PerturbInit, initialColumn,
    v5InitIdx_v5Init, weight_delta01Rep_index]

/-- The 15 low-slot `Δ₀₁` variables of lower face `m`. -/
def lowDelta01Col (m : Fin 5) (r : Fin 15) : Fin 19 :=
  delta01Index ((v5InitIdx (Fin.insertNth m false (v4Low r))).getD 0)

private theorem weight_insertNth_false_top4V_n01 :
    ∀ m : Fin 5, weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by decide

private theorem weight_insertNth_false_v4Low_n01 :
    ∀ (m : Fin 5) (r : Fin 15), weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by decide

theorem delta01InitHom_lowerA4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    delta01InitHom (lowerA4 (polyFn Q) m) = rename (lowDelta01Col m) (n01A15 Q) := by
  rw [lowerA4_eq_aeval hMA]
  change delta01InitHom (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have hreg : rename (lowDelta01Col m) (n01A15 Q) =
      (aeval (R := K)) (fun v : Vertex 4 ↦
        (v4LowIdx v).elim (0 : Delta01Ring K) (fun r ↦ X (lowDelta01Col m r))) (pderiv top4V Q) := by
    rw [n01A15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
    funext v; simp only [Pi.zero_apply, map_zero, add_zero, regG15]
    cases v4LowIdx v <;> simp
  rw [hreg]
  change (aeval (R := K)) _ (pderiv top4V Q) = _
  apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
  funext v; rw [lowerVec4_zero_code]
  cases hv : v4LowIdx v with
  | none =>
    have htop : v = top4V := by
      by_contra hne; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne; simp [v4LowIdx_v4Low] at hv
    subst htop
    have hnone : v5InitIdx (Fin.insertNth m false top4V) = none :=
      v5InitIdx_of_wt_ge4 _ (by rw [weight_insertNth_false_top4V_n01])
    simp [hnone]
  | some r =>
    have hvr : v = v4Low r := by
      by_cases htop : v = top4V
      · subst htop; simp [v4LowIdx_top4V] at hv
      · obtain ⟨r', rfl⟩ := v4Low_of_ne_top v htop; rw [v4LowIdx_v4Low] at hv
        exact congrArg v4Low (Option.some.inj hv)
    subst hvr
    obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ (weight_insertNth_false_v4Low_n01 m r)
    have hi : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by
      rw [← hcol, v5InitIdx_v5Init]
    simp [hi, delta01InitHom, initialColumn, lowDelta01Col, v5InitIdx_v5Init]

theorem delta01InitHom_lowerB4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    delta01InitHom (lowerB4 (polyFn Q) m) = rename (lowDelta01Col m) (n01B15 Q) := by
  rw [lowerB4_eq_aeval hMA]
  change delta01InitHom (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have hreg : rename (lowDelta01Col m) (n01B15 Q) =
      (aeval (R := K)) (fun v : Vertex 4 ↦
        (v4LowIdx v).elim (0 : Delta01Ring K) (fun r ↦ X (lowDelta01Col m r))) (killVarBT top4V Q) := by
    rw [n01B15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
    funext v; simp only [Pi.zero_apply, map_zero, add_zero, regG15]
    cases v4LowIdx v <;> simp
  rw [hreg]
  change (aeval (R := K)) _ (killVarBT top4V Q) = _
  apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
  funext v; rw [lowerVec4_zero_code]
  cases hv : v4LowIdx v with
  | none =>
    have htop : v = top4V := by
      by_contra hne; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne; simp [v4LowIdx_v4Low] at hv
    subst htop
    have hnone : v5InitIdx (Fin.insertNth m false top4V) = none :=
      v5InitIdx_of_wt_ge4 _ (by rw [weight_insertNth_false_top4V_n01])
    simp [hnone]
  | some r =>
    have hvr : v = v4Low r := by
      by_cases htop : v = top4V
      · subst htop; simp [v4LowIdx_top4V] at hv
      · obtain ⟨r', rfl⟩ := v4Low_of_ne_top v htop; rw [v4LowIdx_v4Low] at hv
        exact congrArg v4Low (Option.some.inj hv)
    subst hvr
    obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ (weight_insertNth_false_v4Low_n01 m r)
    have hi : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by
      rw [← hcol, v5InitIdx_v5Init]
    simp [hi, delta01InitHom, initialColumn, lowDelta01Col, v5InitIdx_v5Init]

theorem delta01InitHom_lowerA4_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (m : Fin 5) :
    delta01InitHom (lowerA4 (polyFn Q) m) ≠ 0 := by
  intro hz
  have he := congrArg (eval (baseDelta01 x)) hz
  rw [eval_baseDelta01_delta01InitHom, eval_lowerA4_derivative hMA,
    (eval_layB_A_B hMA x m).1, map_zero] at he
  exact hA he

/-- Lower-face rational lag `z_m = -B_m / A_m` on `Δ₀₁`. -/
def delta01Lag (Q : MvPolynomial (Vertex 4) K) (m : Fin 5) : Delta01Frac K :=
  algebraMap (Delta01Ring K) (Delta01Frac K) (-delta01InitHom (lowerB4 (polyFn Q) m)) /
    algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (lowerA4 (polyFn Q) m))

/-- Direct `Δ₀₁` coordinate of upper face `f` in slot `r : Fin 11`. -/
def upperDelta01Direct (f : Fin 5) (r : Fin 11) : Fin 19 :=
  delta01Index ((v5InitIdx (Fin.insertNth f true (v4Low ⟨r.1, by omega⟩))).getD 0)

/-- The 15 rational coordinates of upper face `f` on `Δ₀₁`. -/
def psi01DeltaCoord (Q : MvPolynomial (Vertex 4) K) (f : Fin 5) (r : Fin 15) : Delta01Frac K :=
  if hr : r.val < 11 then
    algebraMap (Delta01Ring K) (Delta01Frac K) (X (upperDelta01Direct f ⟨r.val, hr⟩))
  else
    delta01Lag Q (f.succAbove ⟨r.val - 11, by omega⟩)

/-- Upper face `f` algebra hom on `Δ₀₁`: `MvPolynomial (Fin 15) K →ₐ[K] Delta01Frac K`. -/
def psi01Delta (Q : MvPolynomial (Vertex 4) K) (f : Fin 5) :
    MvPolynomial (Fin 15) K →ₐ[K] Delta01Frac K :=
  aeval (psi01DeltaCoord Q f)

private theorem weight_insertNth_true_v4Low_lt4 :
    ∀ (f : Fin 5) (r : Fin 11),
      weight (Fin.insertNth f true (v4Low ⟨r.1, by omega⟩) : Vertex 5) < 4 := by decide

private theorem weight_insertNth_true_lagW3_eq4 :
    ∀ (f : Fin 5) (q : Fin 4),
      weight (Fin.insertNth f true (lagW3 q) : Vertex 5) = 4 := by decide

private theorem missCoord_insertNth_true_lagW3 :
    ∀ (f : Fin 5) (q : Fin 4),
      missCoord (Fin.insertNth f true (lagW3 q)) = f.succAbove q := by decide

private theorem v4Low_eq_lagW3 :
    ∀ (r : Fin 15) (hr : ¬ r.val < 11),
      v4Low r = lagW3 ⟨r.val - 11, by omega⟩ := by decide

/-- On `Δ₀₁`, the cleared upper polynomials `hatA Q f`, `hatB Q f` equal
`(∏ m ≠ f, A_m) * A₁₅(Ψ_f)` and `(∏ m ≠ f, A_m) * B₁₅(Ψ_f)`! -/
theorem delta01_upper_clearing [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (f : Fin 5) :
    algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (hatA Q f)) =
      (∏ m ∈ Finset.univ.erase f,
        algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (lowerA4 (polyFn Q) m))) *
        psi01Delta Q f (n01A15 Q) ∧
    algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (hatB Q f)) =
      (∏ m ∈ Finset.univ.erase f,
        algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (lowerA4 (polyFn Q) m))) *
        psi01Delta Q f (n01B15 Q) := by
  let φ : InitRing K →ₐ[K] Delta01Frac K :=
    (IsScalarTower.toAlgHom K (Delta01Ring K) (Delta01Frac K)).comp delta01InitHom
  let V : Vertex 4 → Delta01Frac K := fun v ↦
    (v4LowIdx v).elim 0 (psi01DeltaCoord Q f)
  have hVtop : V top4V = 0 := by simp [V, v4LowIdx_top4V]
  have hscale : ∀ v : Vertex 4,
      φ (upperN4 (polyFn Q) (0 : InitRing K) f v) =
        φ (upperD4 (polyFn Q) (1 : InitRing K) f v) * V v := by
    intro v
    by_cases hv : v = top4V
    · subst hv
      rw [hVtop, mul_zero]
      have hwt : weight (Fin.insertNth f true top4V : Vertex 5) = 5 :=
        (show ∀ f' : Fin 5, weight (Fin.insertNth f' true top4V : Vertex 5) = 5 by decide) f
      simp [upperN4, hwt]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      by_cases hr : r.val < 11
      · have hw := weight_insertNth_true_v4Low_lt4 f ⟨r.val, hr⟩
        have hvw : v4Low ⟨(⟨r.val, hr⟩ : Fin 11).1, by omega⟩ = v4Low r := rfl
        rw [hvw] at hw
        obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
        have hidx : v5InitIdx (Fin.insertNth f true (v4Low r)) = some col := by
          rw [← hcol, v5InitIdx_v5Init]
        simp [upperN4, upperD4, hw, V, v4LowIdx_v4Low, psi01DeltaCoord, hr, φ,
          delta01InitHom, upperDelta01Direct, hidx]
      · have hq : r.val - 11 < 4 := by omega
        have hrv : v4Low r = lagW3 ⟨r.val - 11, hq⟩ := v4Low_eq_lagW3 r hr
        have hw4 := weight_insertNth_true_lagW3_eq4 f ⟨r.val - 11, hq⟩
        have hnotlt : ¬ weight (Fin.insertNth f true (v4Low r) : Vertex 5) < 4 := by
          rw [hrv, hw4]; omega
        have hm := missCoord_insertNth_true_lagW3 f ⟨r.val - 11, hq⟩
        have hAm : algebraMap (Delta01Ring K) (Delta01Frac K)
            (delta01InitHom (lowerA4 (polyFn Q) (f.succAbove ⟨r.val - 11, hq⟩))) ≠ 0 := by
          intro h0
          exact delta01InitHom_lowerA4_ne_zero hMA hA _
            (IsFractionRing.injective (Delta01Ring K) (Delta01Frac K)
              (by simpa only [map_zero] using h0))
        have hnotlt4 : ¬ (4 < 4) := by omega
        have hVr : V (v4Low r) = psi01DeltaCoord Q f r := by simp [V, v4LowIdx_v4Low]
        rw [hVr]
        simp only [upperN4, upperD4, hrv, hw4, hnotlt4, ↓reduceDIte, ↓reduceIte, hm,
          psi01DeltaCoord, hr, delta01Lag, φ, AlgHom.comp_apply, map_neg,
          IsScalarTower.coe_toAlgHom']
        rw [mul_div_cancel₀ _ hAm]
  have hcl := regular_upper_clearing hMA φ f V hVtop hscale
  have hAeq : aeval V (pderiv top4V Q) = psi01Delta Q f (n01A15 Q) := by
    rw [psi01Delta, n01A15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun g ↦ (aeval (R := K)) g (pderiv top4V Q))
    funext v; simp only [V, regG15, Pi.zero_apply, map_zero, add_zero]
    cases v4LowIdx v <;> simp
  have hBeq : aeval V (killVarBT top4V Q) = psi01Delta Q f (n01B15 Q) := by
    rw [psi01Delta, n01B15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun g ↦ (aeval (R := K)) g (killVarBT top4V Q))
    funext v; simp only [V, regG15, Pi.zero_apply, map_zero, add_zero]
    cases v4LowIdx v <;> simp
  simpa only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hAeq, hBeq] using hcl

/-- Under `VAN(01)` (`deltaMap 0 N = 0 ∧ deltaMap 0 D = 0`), every upper face `Ψ_f` on `Δ₀₁`
annihilates both `A₁₅` and `B₁₅`! -/
theorem psi01Delta_vanish_AB [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0) (f : Fin 5) :
    psi01Delta Q f (n01A15 Q) = 0 ∧ psi01Delta Q f (n01B15 Q) = 0 := by
  obtain ⟨hclA, hclB⟩ := delta01_upper_clearing hMA hA f
  have hμ : (∏ m ∈ Finset.univ.erase f,
      algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (lowerA4 (polyFn Q) m))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ ?_
    exact delta01InitHom_lowerA4_ne_zero hMA hA m
      (IsFractionRing.injective (Delta01Ring K) (Delta01Frac K)
        (by simpa only [map_zero] using h0))
  have hhatA0 : delta01InitHom (hatA Q f) = 0 := by
    have h1 := congrArg (fun g : InitRing K →ₐ[K] Delta01Ring K ↦ g (hatA Q f))
      (delta01InitHom_comp_deltaMap (K := K))
    rw [AlgHom.comp_apply, hfacA f, map_mul, hvan.2, mul_zero, map_zero] at h1
    rw [hfacA f]; exact h1.symm
  have hhatB0 : delta01InitHom (hatB Q f) = 0 := by
    have h1 := congrArg (fun g : InitRing K →ₐ[K] Delta01Ring K ↦ g (hatB Q f))
      (delta01InitHom_comp_deltaMap (K := K))
    rw [AlgHom.comp_apply, hfacB f, map_mul, hvan.1, mul_zero, map_zero] at h1
    rw [hfacB f]; exact h1.symm
  rw [hhatA0, map_zero] at hclA
  rw [hhatB0, map_zero] at hclB
  exact ⟨(mul_eq_zero.mp hclA.symm).resolve_left hμ,
    (mul_eq_zero.mp hclB.symm).resolve_left hμ⟩

/-! ## Section 4: `Σ₀₁` Restriction `F11` and Lemma 0 (`F = F(b, s₀, w₀₁, l₀)`) -/

/-- The 11-variable `Σ₀₁` restriction of `A₁₅`. -/
def sigma01A (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 11) K :=
  rename (sigmaProject 0) (n01A15 Q)

/-- The 11-variable `Σ₀₁` restriction of `B₁₅`. -/
def sigma01B (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 11) K :=
  rename (sigmaProject 0) (n01B15 Q)

/-- The 11-variable rational rule `F₁₁ = τ|_{Σ₀₁}` in `FractionRing (MvPolynomial (Fin 11) K)`. -/
def sigma01F (Q : MvPolynomial (Vertex 4) K) : FractionRing (MvPolynomial (Fin 11) K) :=
  algebraMap (MvPolynomial (Fin 11) K) _ (-sigma01B Q) /
    algebraMap (MvPolynomial (Fin 11) K) _ (sigma01A Q)

/-- Embedding of the 11 `Σ₀₁` coordinates into `Δ₀₁` for lower faces `m = 2, 3, 4`. -/
def lowSigma01Col (m : Fin 5) (r : Fin 11) : Fin 19 :=
  lowDelta01Col m (sigmaRows 0 r)

theorem lowDelta01Col_eq_sigma01 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (r : Fin 15) :
    lowDelta01Col m r = lowSigma01Col m (sigmaProject 0 r) := by
  rcases hm with rfl | rfl | rfl <;> (revert r; decide)

theorem lowSigma01Col_injective (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
    Function.Injective (lowSigma01Col m) := by
  rcases hm with rfl | rfl | rfl <;> decide

theorem lowDelta01Col_injective (m : Fin 5) (hm : m = 0 ∨ m = 1) :
    Function.Injective (lowDelta01Col m) := by
  rcases hm with rfl | rfl <;> decide

theorem sigma01A_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) : sigma01A Q ≠ 0 := by
  intro hz
  have h2 := delta01InitHom_lowerA4_ne_zero hMA hA 2
  rw [delta01InitHom_lowerA4 hMA 2] at h2
  have hcomp : lowDelta01Col 2 = lowSigma01Col 2 ∘ sigmaProject 0 :=
    funext fun r ↦ lowDelta01Col_eq_sigma01 2 (Or.inl rfl) r
  rw [hcomp, ← rename_rename] at h2
  exact h2 (by rw [show rename (sigmaProject 0) (n01A15 Q) = sigma01A Q from rfl, hz, map_zero])

theorem delta01Lag_eq_rename_sigma01 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
    delta01Lag Q m =
      algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowSigma01Col m) (-sigma01B Q)) /
        algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowSigma01Col m) (sigma01A Q)) := by
  have hcomp : lowDelta01Col m = lowSigma01Col m ∘ sigmaProject 0 :=
    funext fun r ↦ lowDelta01Col_eq_sigma01 m hm r
  rw [delta01Lag, delta01InitHom_lowerA4 hMA m, delta01InitHom_lowerB4 hMA m,
    hcomp, ← rename_rename, ← rename_rename, map_neg, map_neg, map_neg]
  rfl

theorem delta01Lag_eq_rename_full [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    delta01Lag Q m =
      algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowDelta01Col m) (-n01B15 Q)) /
        algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowDelta01Col m) (n01A15 Q)) := by
  simp [delta01Lag, delta01InitHom_lowerA4 hMA m, delta01InitHom_lowerB4 hMA m]

/-- The 4 retained `Σ₀₁` indices: `0 = b`, `1 = s₀`, `7 = w₀₁`, `8 = l₀`. -/
def sigma4To11 : Fin 4 → Fin 11 := ![0, 1, 7, 8]

theorem sigma4To11_injective : Function.Injective sigma4To11 := by decide

/-- Clean version of `face0_kill_pair` with `hq12 : q1 ≠ q2`. -/
private theorem face0_kill_pair_clean [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (hvan0 : psi01Delta Q 0 (n01A15 Q) = 0 ∧ psi01Delta Q 0 (n01B15 Q) = 0)
    (q1 q2 : Fin 4) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq12 : q1 ≠ q2)
    (c1 c2 : Fin 19)
    (_hc1_not_m2 : ∀ r : Fin 15, lowDelta01Col ((0 : Fin 5).succAbove q2) r ≠ c1)
    (hc2_not_m1 : ∀ r : Fin 15, lowDelta01Col ((0 : Fin 5).succAbove q1) r ≠ c2)
    (h18_not_m1 : ∀ r : Fin 15, lowDelta01Col ((0 : Fin 5).succAbove q1) r ≠ 18)
    (h18_not_m2 : ∀ r : Fin 15, lowDelta01Col ((0 : Fin 5).succAbove q2) r ≠ 18)
    (hc_disj : c1 ≠ c2 ∧ c1 ≠ 18 ∧ c2 ≠ 18 ∧
      (∀ r : Fin 11, upperDelta01Direct 0 r ≠ c1) ∧
      (∀ r : Fin 11, upperDelta01Direct 0 r ≠ c2) ∧
      (∀ r : Fin 11, upperDelta01Direct 0 r ≠ 18)) :
    fracDeriv c1 (delta01Lag Q ((0 : Fin 5).succAbove q1)) *
      fracDeriv c2 (delta01Lag Q ((0 : Fin 5).succAbove q2)) = 0 := by
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  let p : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (psi01Delta Q 0).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hp2 : 2 ≤ p.height :=
    two_le_height_of_coprime_mem (n01A15_ne_zero hMA ht) (isRelPrime_n01A15_n01B15 hMA hI ht) p
      hvan0.1 hvan0.2
  let rows14 : Fin 14 → Fin 15 := fun i ↦
    if hi : i.1 < 11 then ⟨i.1, by omega⟩
    else if i.1 = 11 then ⟨q1.1 + 11, by omega⟩
    else if i.1 = 12 then ⟨q2.1 + 11, by omega⟩
    else 11
  have hrows_inj : Function.Injective rows14 := by
    intro a b hab
    by_cases ha : a.1 < 11 <;> by_cases hb : b.1 < 11
    · simp only [rows14, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) hab)
    · exfalso; simp only [rows14, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab <;> (have h1 := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at h1; omega)
    · exfalso; simp only [rows14, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab <;> (have h1 := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at h1; omega)
    · have ha' : a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
      have hb' : b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
      rcases ha' with ha11 | ha12 | ha13 <;> rcases hb' with hb11 | hb12 | hb13
      · exact Fin.ext (by omega)
      · exfalso; simp only [rows14, ha11, hb12] at hab
        exact hq12 (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exfalso; simp only [rows14, ha11, hb13] at hab
        exact hq1 (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exfalso; simp only [rows14, ha12, hb11] at hab
        exact hq12.symm (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exact Fin.ext (by omega)
      · exfalso; simp only [rows14, ha12, hb13] at hab
        exact hq2 (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exfalso; simp only [rows14, ha13, hb11] at hab
        exact hq1 (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exfalso; simp only [rows14, ha13, hb12] at hab
        exact hq2 (Fin.ext (by have := congrArg (Fin.val : Fin 15 → ℕ) hab; simp at this; omega))
      · exact Fin.ext (by omega)
  let S : Finset (Fin 15) := Finset.univ.image rows14
  have hScard : S.card = 14 := by
    rw [Finset.card_image_of_injective _ hrows_inj, Finset.card_fin]
  have hlt : ((Fintype.card (Fin 15) - S.card : ℕ) : ℕ∞) < p.height := by
    rw [Fintype.card_fin, hScard]; exact lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨F, hF0, hFp⟩ := exists_nonzero_dep_of_height_ge S p hlt
  -- Pull `F` back along `rows14 : Fin 14 ≃ S` to get a nonzero dependence on `z := psi01DeltaCoord Q 0 ∘ rows14`!
  let eS : Fin 14 ≃ S := Equiv.ofBijective (fun i ↦ ⟨rows14 i, Finset.mem_image_of_mem rows14 (Finset.mem_univ i)⟩)
    ⟨fun a b h ↦ hrows_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
  let F14 : MvPolynomial (Fin 14) K := rename eS.symm F
  have hF14_ne : F14 ≠ 0 := fun h0 ↦ hF0 (rename_injective eS.symm eS.symm.injective (h0.trans (map_zero _).symm))
  have hF14_zero : aeval (fun i : Fin 14 ↦ psi01DeltaCoord Q 0 (rows14 i)) F14 = 0 := by
    have hcomp : Subtype.val ∘ eS = rows14 := rfl
    have heq : rename Subtype.val F = rename rows14 F14 := by
      dsimp only [F14]; rw [rename_rename, ← hcomp, Function.comp_assoc, Equiv.self_comp_symm]; simp
    have h0 : psi01Delta Q 0 (rename rows14 F14) = 0 := by rw [← heq]; exact hFp
    rw [psi01Delta, aeval_rename] at h0; exact h0
  let cols14 : Fin 14 → Fin 19 := fun j ↦
    if hj : j.1 < 11 then upperDelta01Direct 0 ⟨j.1, hj⟩
    else if j.1 = 11 then c1
    else if j.1 = 12 then c2
    else 18
  have hdir_inj : Function.Injective (upperDelta01Direct 0) := by decide
  have hcols_inj : Function.Injective cols14 := by
    intro a b hab
    by_cases ha : a.1 < 11 <;> by_cases hb : b.1 < 11
    · simp only [cols14, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) (hdir_inj hab))
    · exfalso; simp only [cols14, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact hc_disj.2.2.2.1 _ hab
      · exact hc_disj.2.2.2.2.1 _ hab
      · exact hc_disj.2.2.2.2.2 _ hab
    · exfalso; simp only [cols14, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact hc_disj.2.2.2.1 _ hab.symm
      · exact hc_disj.2.2.2.2.1 _ hab.symm
      · exact hc_disj.2.2.2.2.2 _ hab.symm
    · have ha' : a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
      have hb' : b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
      rcases ha' with ha11 | ha12 | ha13 <;> rcases hb' with hb11 | hb12 | hb13
      · exact Fin.ext (by omega)
      · simp only [cols14, ha11, hb12] at hab; exact (hc_disj.1 hab).elim
      · simp only [cols14, ha11, hb13] at hab; exact (hc_disj.2.1 hab).elim
      · simp only [cols14, ha12, hb11] at hab; exact (hc_disj.1 hab.symm).elim
      · exact Fin.ext (by omega)
      · simp only [cols14, ha12, hb13] at hab; exact (hc_disj.2.2.1 hab).elim
      · simp only [cols14, ha13, hb11] at hab; exact (hc_disj.2.1 hab.symm).elim
      · simp only [cols14, ha13, hb12] at hab; exact (hc_disj.2.2.1 hab.symm).elim
      · exact Fin.ext (by omega)
  let J : Matrix (Fin 14) (Fin 14) (Delta01Frac K) :=
    Matrix.of fun i j ↦ fracDeriv (cols14 j) (psi01DeltaCoord Q 0 (rows14 i))
  have hdet0 : J.det = 0 :=
    jacobian_det_eq_zero_of_algDep _ ⟨F14, hF14_ne, hF14_zero⟩ cols14
  have hrow11 : psi01DeltaCoord Q 0 (rows14 11) = delta01Lag Q ((0 : Fin 5).succAbove q1) := by
    have hnot : ¬ (q1.1 + 11 < 11) := by omega
    have h11 : (11 : Fin 14).1 = 11 := rfl
    simp only [rows14, psi01DeltaCoord, h11, show ¬ (11 < 11) by omega, ↓reduceDIte,
      ↓reduceIte, hnot, Nat.add_sub_cancel, Fin.eta]
  have hrow12 : psi01DeltaCoord Q 0 (rows14 12) = delta01Lag Q ((0 : Fin 5).succAbove q2) := by
    have hnot : ¬ (q2.1 + 11 < 11) := by omega
    have h12 : (12 : Fin 14).1 = 12 := rfl
    simp only [rows14, psi01DeltaCoord, h12, show ¬ (12 < 11) by omega, ↓reduceDIte,
      show (12 : ℕ) ≠ 11 by omega, ↓reduceIte, hnot, Nat.add_sub_cancel, Fin.eta]
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt' : i < j := hij
    by_cases hi : i.1 < 11
    · have hrow : psi01DeltaCoord Q 0 (rows14 i) =
          algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols14 i)) := by
        simp [rows14, cols14, psi01DeltaCoord, hi]
      simp only [J, Matrix.of_apply, hrow, fracDeriv_X_n01]
      simp [hcols_inj.ne (ne_of_gt hlt')]
    · have hic : i = 11 ∨ i = 12 := by have := j.isLt; omega
      rcases hic with rfl | rfl
      · have hjc : j = 12 ∨ j = 13 := by have := j.isLt; omega
        rcases hjc with rfl | rfl
        · simp only [J, Matrix.of_apply, hrow11, cols14]
          rw [delta01Lag_eq_rename_full hMA]
          exact fracDeriv_rename_frac_eq_zero_of_notMem _
            (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
            c2 hc2_not_m1
        · simp only [J, Matrix.of_apply, hrow11, cols14]
          rw [delta01Lag_eq_rename_full hMA]
          exact fracDeriv_rename_frac_eq_zero_of_notMem _
            (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
            18 h18_not_m1
      · have hj13 : j = 13 := by ext; have := j.isLt; omega
        subst hj13
        simp only [J, Matrix.of_apply, hrow12, cols14]
        rw [delta01Lag_eq_rename_full hMA]
        exact fracDeriv_rename_frac_eq_zero_of_notMem _
          (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
          18 h18_not_m2
  have hprod0 : (∏ i : Fin 14, J i i) = 0 := by
    rw [← Matrix.det_of_isLowerTriangular J htri]; exact hdet0
  have hdiag_lt11 (i : Fin 14) (hi : i.1 < 11) : J i i = 1 := by
    have hrow : psi01DeltaCoord Q 0 (rows14 i) =
        algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols14 i)) := by
      simp [rows14, cols14, psi01DeltaCoord, hi]
    simp [J, hrow, fracDeriv_X_n01]
  have hdiag13 : J 13 13 ≠ 0 := by
    have hrow : psi01DeltaCoord Q 0 (rows14 13) = delta01Lag Q 1 := by
      simp [rows14, psi01DeltaCoord]
    have h18 : (18 : Fin 19) = lowDelta01Col 1 11 := by decide
    have hcol : cols14 13 = lowDelta01Col 1 11 := by simp [cols14, h18]
    simp only [J, Matrix.of_apply, hrow, hcol]
    rw [delta01Lag_eq_rename_full hMA 1]
    intro hz
    have h0 := (fracDeriv_rename_frac_eq_zero_iff (lowDelta01Col 1)
      (lowDelta01Col_injective 1 (Or.inr rfl)) (n01A15_ne_zero hMA ht) 11).mp hz
    exact fracDeriv_n01Tau_ne_zero hMA hI hFull 11 h0
  obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  by_cases hi : i.1 < 11
  · exact absurd ((hdiag_lt11 i hi).symm.trans hi0) one_ne_zero
  · have hic : i = 11 ∨ i = 12 ∨ i = 13 := by omega
    rcases hic with rfl | rfl | rfl
    · have h1 : J 11 11 = fracDeriv c1 (delta01Lag Q ((0 : Fin 5).succAbove q1)) := by
        have h11 : (11 : Fin 14).1 = 11 := rfl
        simp only [J, Matrix.of_apply, hrow11, cols14, h11, show ¬ (11 < 11) by omega,
          ↓reduceDIte, ↓reduceIte]
      rw [← h1, hi0, zero_mul]
    · have h2 : J 12 12 = fracDeriv c2 (delta01Lag Q ((0 : Fin 5).succAbove q2)) := by
        have h12 : (12 : Fin 14).1 = 12 := rfl
        simp only [J, Matrix.of_apply, hrow12, cols14, h12, show ¬ (12 < 11) by omega,
          ↓reduceDIte, show (12 : ℕ) ≠ 11 by omega, ↓reduceIte]
      rw [← h2, hi0, mul_zero]
    · exact (hdiag13 hi0).elim

private theorem sigmaRows0_lt11 : ∀ r : Fin 8, (sigmaRows 0 ⟨r.1, by omega⟩).1 < 11 := by decide

private theorem helper_sigma_lt11 :
    ∀ (r : Fin 15) (_ : r.1 < 11), (sigmaRows 0 (sigmaProject 0 r)).1 < 11 := by decide

private theorem helper_direct_sigma :
    ∀ (f : Fin 5), (f = 2 ∨ f = 4) → ∀ (r : Fin 15) (hr : r.1 < 11),
      upperDelta01Direct f ⟨r.1, hr⟩ =
        upperDelta01Direct f ⟨(sigmaRows 0 (sigmaProject 0 r)).1, helper_sigma_lt11 r hr⟩ := by decide

private def helperDir8 (f : Fin 5) (r : Fin 8) : Fin 19 :=
  upperDelta01Direct f ⟨(sigmaRows 0 ⟨r.1, by omega⟩).1, sigmaRows0_lt11 r⟩

/-- Helper: vanishing of an `11 × 11` lower-triangular helper-face (`f = 2` or `f = 4`) minor on
`Δ₀₁` (landing in `Σ₀₁`) kills a pair of derivatives of `z_{m1}, z_{m2}`! -/
private theorem helper_kill_pair [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (f : Fin 5) (hf : f = 2 ∨ f = 4)
    (hvanf : psi01Delta Q f (n01A15 Q) = 0)
    (q1 q2 : Fin 4) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq12 : q1 ≠ q2)
    (hq1_ne1 : q1 ≠ 1) (hq2_ne1 : q2 ≠ 1)
    (c1 c2 c0 : Fin 19) (r0 : Fin 15) (hr0 : lowDelta01Col 0 r0 = c0)
    (hc1_not_m2 : ∀ r : Fin 15, lowDelta01Col (f.succAbove q2) r ≠ c1)
    (hc2_not_m1 : ∀ r : Fin 15, lowDelta01Col (f.succAbove q1) r ≠ c2)
    (hc0_not_m1 : ∀ r : Fin 15, lowDelta01Col (f.succAbove q1) r ≠ c0)
    (hc0_not_m2 : ∀ r : Fin 15, lowDelta01Col (f.succAbove q2) r ≠ c0)
    (hc_disj : c1 ≠ c2 ∧ c1 ≠ c0 ∧ c2 ≠ c0 ∧
      (∀ r : Fin 8, helperDir8 f r ≠ c1) ∧
      (∀ r : Fin 8, helperDir8 f r ≠ c2) ∧
      (∀ r : Fin 8, helperDir8 f r ≠ c0)) :
    fracDeriv c1 (delta01Lag Q (f.succAbove q1)) *
      fracDeriv c2 (delta01Lag Q (f.succAbove q2)) = 0 := by
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  -- `psi01Delta Q f` factors through `sigmaProject 0 : Fin 15 → Fin 11` on `Δ₀₁`!
  have hlag01 : delta01Lag Q 0 = delta01Lag Q 1 := by
    rw [delta01Lag_eq_rename_full hMA 0, delta01Lag_eq_rename_full hMA 1]
    have hlow01 : lowDelta01Col 0 = lowDelta01Col 1 := by funext r; revert r; decide
    rw [hlow01]
  have hfac_coord (r : Fin 15) :
      psi01DeltaCoord Q f r = psi01DeltaCoord Q f (sigmaRows 0 (sigmaProject 0 r)) := by
    by_cases hr : r.1 < 11
    · have hr' := helper_sigma_lt11 r hr
      simp only [psi01DeltaCoord, hr, hr', ↓reduceDIte, helper_direct_sigma f hf r hr]
    · have hrc : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
      rcases hrc with rfl | rfl | rfl | rfl
      · rfl
      · have hs : sigmaRows 0 (sigmaProject 0 12) = 11 := by decide
        rw [hs]
        have hf0 : f.succAbove 0 = 0 := by rcases hf with rfl | rfl <;> decide
        have hf1 : f.succAbove 1 = 1 := by rcases hf with rfl | rfl <;> decide
        simp only [psi01DeltaCoord, show ¬ ((12 : Fin 15).1 < 11) by omega,
          show ¬ ((11 : Fin 15).1 < 11) by omega, ↓reduceDIte]
        change delta01Lag Q (f.succAbove 1) = delta01Lag Q (f.succAbove 0)
        rw [hf1, hf0]; exact hlag01.symm
      · rfl
      · rfl
  let psi11 : MvPolynomial (Fin 11) K →ₐ[K] Delta01Frac K :=
    aeval (fun s : Fin 11 ↦ psi01DeltaCoord Q f (sigmaRows 0 s))
  have hpsi11_A : psi11 (sigma01A Q) = 0 := by
    rw [sigma01A, aeval_rename]
    have hfun : (fun s ↦ psi01DeltaCoord Q f (sigmaRows 0 s)) ∘ sigmaProject 0 =
        psi01DeltaCoord Q f := funext fun r ↦ (hfac_coord r).symm
    rw [hfun]
    exact hvanf
  -- Hence the 11 outputs of `psi11` are algebraically dependent (`sigma01A Q ≠ 0`)!
  -- Permute `Fin 11` so rows are `[0..7, q1-slot, q2-slot, 8 (z_0)]`!
  let s1 : Fin 11 := sigmaProject 0 ⟨q1.1 + 11, by omega⟩
  let s2 : Fin 11 := sigmaProject 0 ⟨q2.1 + 11, by omega⟩
  have hs1 : s1 = 9 ∨ s1 = 10 := by
    fin_cases q1 <;> first | exact (hq1 rfl).elim | exact (hq1_ne1 rfl).elim | (left; rfl) | (right; rfl)
  have hs2 : s2 = 9 ∨ s2 = 10 := by
    fin_cases q2 <;> first | exact (hq2 rfl).elim | exact (hq2_ne1 rfl).elim | (left; rfl) | (right; rfl)
  have hs12 : s1 ≠ s2 := by
    fin_cases q1 <;> fin_cases q2 <;>
      first | exact (hq1 rfl).elim | exact (hq2 rfl).elim | exact (hq1_ne1 rfl).elim |
        exact (hq2_ne1 rfl).elim | exact (hq12 rfl).elim |
        (change (9 : Fin 11) ≠ 10; decide) | (change (10 : Fin 11) ≠ 9; decide)
  let perm11 : Fin 11 → Fin 11 := fun i ↦
    if hi : i.1 < 8 then ⟨i.1, by omega⟩
    else if i.1 = 8 then s1
    else if i.1 = 9 then s2
    else 8
  have hperm_inj : Function.Injective perm11 := by
    intro a b hab
    by_cases ha : a.1 < 8 <;> by_cases hb : b.1 < 8
    · simp only [perm11, ha, hb, ↓reduceDIte] at hab; exact Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) hab)
    · exfalso; simp only [perm11, ha, hb, ↓reduceDIte] at hab
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
        (split_ifs at hab <;> (have := congrArg (Fin.val : Fin 11 → ℕ) hab; simp [h1, h2] at this; omega))
    · exfalso; simp only [perm11, ha, hb, ↓reduceDIte] at hab
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
        (split_ifs at hab <;> (have := congrArg (Fin.val : Fin 11 → ℕ) hab; simp [h1, h2] at this; omega))
    · have ha' : a.1 = 8 ∨ a.1 = 9 ∨ a.1 = 10 := by omega
      have hb' : b.1 = 8 ∨ b.1 = 9 ∨ b.1 = 10 := by omega
      rcases ha' with ha8 | ha9 | ha10 <;> rcases hb' with hb8 | hb9 | hb10
      · exact Fin.ext (by omega)
      · simp only [perm11, ha8, hb9] at hab; exact (hs12 hab).elim
      · simp only [perm11, ha8, hb10] at hab
        rcases hs1 with h1 | h1 <;> simp [h1] at hab
      · simp only [perm11, ha9, hb8] at hab; exact (hs12 hab.symm).elim
      · exact Fin.ext (by omega)
      · simp only [perm11, ha9, hb10] at hab
        rcases hs2 with h2 | h2 <;> simp [h2] at hab
      · simp only [perm11, ha10, hb8] at hab
        rcases hs1 with h1 | h1 <;> simp [h1] at hab
      · simp only [perm11, ha10, hb9] at hab
        rcases hs2 with h2 | h2 <;> simp [h2] at hab
      · exact Fin.ext (by omega)
  let e11 : Fin 11 ≃ Fin 11 := Equiv.ofBijective perm11 (Finite.injective_iff_bijective.mp hperm_inj)
  let F11 : MvPolynomial (Fin 11) K := rename e11.symm (sigma01A Q)
  have hF11_ne : F11 ≠ 0 := fun h0 ↦
    sigma01A_ne_zero hMA hA (rename_injective e11.symm e11.symm.injective (h0.trans (map_zero _).symm))
  have hF11_zero : aeval (fun i : Fin 11 ↦ psi01DeltaCoord Q f (sigmaRows 0 (perm11 i))) F11 = 0 := by
    dsimp only [F11]; rw [aeval_rename]
    have hcomp : (fun i ↦ psi01DeltaCoord Q f (sigmaRows 0 (perm11 i))) ∘ e11.symm =
        fun s ↦ psi01DeltaCoord Q f (sigmaRows 0 s) := by
      funext s; simp only [Function.comp_apply]
      exact congrArg (fun t ↦ psi01DeltaCoord Q f (sigmaRows 0 t)) (e11.apply_symm_apply s)
    rw [hcomp]; exact hpsi11_A
  have hdir8_inj : Function.Injective (helperDir8 f) := by
    rcases hf with rfl | rfl <;> decide
  let cols11 : Fin 11 → Fin 19 := fun j ↦
    if hj : j.1 < 8 then helperDir8 f ⟨j.1, hj⟩
    else if j.1 = 8 then c1
    else if j.1 = 9 then c2
    else c0
  have hcols_inj : Function.Injective cols11 := by
    intro a b hab
    by_cases ha : a.1 < 8 <;> by_cases hb : b.1 < 8
    · simp only [cols11, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) (hdir8_inj hab))
    · exfalso; simp only [cols11, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact hc_disj.2.2.2.1 _ hab
      · exact hc_disj.2.2.2.2.1 _ hab
      · exact hc_disj.2.2.2.2.2 _ hab
    · exfalso; simp only [cols11, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact hc_disj.2.2.2.1 _ hab.symm
      · exact hc_disj.2.2.2.2.1 _ hab.symm
      · exact hc_disj.2.2.2.2.2 _ hab.symm
    · have ha' : a.1 = 8 ∨ a.1 = 9 ∨ a.1 = 10 := by omega
      have hb' : b.1 = 8 ∨ b.1 = 9 ∨ b.1 = 10 := by omega
      rcases ha' with ha8 | ha9 | ha10 <;> rcases hb' with hb8 | hb9 | hb10
      · exact Fin.ext (by omega)
      · simp only [cols11, ha8, hb9] at hab; exact (hc_disj.1 hab).elim
      · simp only [cols11, ha8, hb10] at hab; exact (hc_disj.2.1 hab).elim
      · simp only [cols11, ha9, hb8] at hab; exact (hc_disj.1 hab.symm).elim
      · exact Fin.ext (by omega)
      · simp only [cols11, ha9, hb10] at hab; exact (hc_disj.2.2.1 hab).elim
      · simp only [cols11, ha10, hb8] at hab; exact (hc_disj.2.1 hab.symm).elim
      · simp only [cols11, ha10, hb9] at hab; exact (hc_disj.2.2.1 hab.symm).elim
      · exact Fin.ext (by omega)
  let J : Matrix (Fin 11) (Fin 11) (Delta01Frac K) :=
    Matrix.of fun i j ↦ fracDeriv (cols11 j) (psi01DeltaCoord Q f (sigmaRows 0 (perm11 i)))
  have hdet0 : J.det = 0 :=
    jacobian_det_eq_zero_of_algDep _ ⟨F11, hF11_ne, hF11_zero⟩ cols11
  have hrow_s (q : Fin 4) (hq0 : q ≠ 0) (hq1' : q ≠ 1) :
      psi01DeltaCoord Q f (sigmaRows 0 (sigmaProject 0 ⟨q.1 + 11, by omega⟩)) =
        delta01Lag Q (f.succAbove q) := by
    rw [← hfac_coord ⟨q.1 + 11, by omega⟩]
    simp [psi01DeltaCoord]
  have hrow10 : psi01DeltaCoord Q f (sigmaRows 0 (perm11 10)) = delta01Lag Q 0 := by
    have h0 : f.succAbove 0 = 0 := by rcases hf with rfl | rfl <;> decide
    simp [perm11, sigmaRows, psi01DeltaCoord, h0]
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt' : i < j := hij
    by_cases hi : i.1 < 8
    · have hrow : psi01DeltaCoord Q f (sigmaRows 0 (perm11 i)) =
          algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols11 i)) := by
        have hlt11 : (sigmaRows 0 ⟨i.1, by omega⟩).1 < 11 := sigmaRows0_lt11 ⟨i.1, hi⟩
        simp [perm11, cols11, helperDir8, psi01DeltaCoord, hi, hlt11]
      simp only [J, Matrix.of_apply, hrow, fracDeriv_X_n01]
      simp [hcols_inj.ne (ne_of_gt hlt')]
    · have hic : i = 8 ∨ i = 9 := by have := j.isLt; omega
      rcases hic with rfl | rfl
      · have hrow : psi01DeltaCoord Q f (sigmaRows 0 (perm11 8)) = delta01Lag Q (f.succAbove q1) := by
          simpa [perm11] using hrow_s q1 hq1 hq1_ne1
        have hjc : j = 9 ∨ j = 10 := by have := j.isLt; omega
        rcases hjc with rfl | rfl
        · simp only [J, Matrix.of_apply, hrow, cols11]
          rw [delta01Lag_eq_rename_full hMA]
          exact fracDeriv_rename_frac_eq_zero_of_notMem _
            (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
            c2 hc2_not_m1
        · simp only [J, Matrix.of_apply, hrow, cols11]
          rw [delta01Lag_eq_rename_full hMA]
          exact fracDeriv_rename_frac_eq_zero_of_notMem _
            (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
            c0 hc0_not_m1
      · have hj10 : j = 10 := by ext; have := j.isLt; omega
        subst hj10
        have hrow : psi01DeltaCoord Q f (sigmaRows 0 (perm11 9)) = delta01Lag Q (f.succAbove q2) := by
          simpa [perm11] using hrow_s q2 hq2 hq2_ne1
        simp only [J, Matrix.of_apply, hrow, cols11]
        rw [delta01Lag_eq_rename_full hMA]
        exact fracDeriv_rename_frac_eq_zero_of_notMem _
          (by rw [← delta01InitHom_lowerA4 hMA]; exact delta01InitHom_lowerA4_ne_zero hMA hA _)
          c0 hc0_not_m2
  have hprod0 : (∏ i : Fin 11, J i i) = 0 := by
    rw [← Matrix.det_of_isLowerTriangular J htri]; exact hdet0
  have hdiag_lt8 (i : Fin 11) (hi : i.1 < 8) : J i i = 1 := by
    have hlt11 : (sigmaRows 0 ⟨i.1, by omega⟩).1 < 11 := sigmaRows0_lt11 ⟨i.1, hi⟩
    have hrow : psi01DeltaCoord Q f (sigmaRows 0 (perm11 i)) =
        algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols11 i)) := by
      simp [perm11, cols11, helperDir8, psi01DeltaCoord, hi, hlt11]
    simp [J, hrow, fracDeriv_X_n01]
  have hdiag10 : J 10 10 ≠ 0 := by
    have hcol : cols11 10 = lowDelta01Col 0 r0 := by simp [cols11, hr0]
    simp only [J, Matrix.of_apply, hrow10, hcol]
    rw [delta01Lag_eq_rename_full hMA 0]
    intro hz
    have h0 := (fracDeriv_rename_frac_eq_zero_iff (lowDelta01Col 0)
      (lowDelta01Col_injective 0 (Or.inl rfl)) (n01A15_ne_zero hMA ht) r0).mp hz
    exact fracDeriv_n01Tau_ne_zero hMA hI hFull r0 h0
  obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  by_cases hi : i.1 < 8
  · exact absurd ((hdiag_lt8 i hi).symm.trans hi0) one_ne_zero
  · have hic : i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hic with rfl | rfl | rfl
    · have h1 : J 8 8 = fracDeriv c1 (delta01Lag Q (f.succAbove q1)) := by
        simpa [J, perm11, cols11] using congrArg (fracDeriv c1) (hrow_s q1 hq1 hq1_ne1)
      rw [← h1, hi0, zero_mul]
    · have h2 : J 9 9 = fracDeriv c2 (delta01Lag Q (f.succAbove q2)) := by
        simpa [J, perm11, cols11] using congrArg (fracDeriv c2) (hrow_s q2 hq2 hq2_ne1)
      rw [← h2, hi0, mul_zero]
    · exact (hdiag10 hi0).elim

private def sigmaRows0Wt : Fin 11 → Fin 4 := ![0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3]

/-- **Lemma 0 (Fable §2, Astra §3.1):**
Under `VAN(01)` and a layered point `x` with `A(x) ≠ 0`, `F = τ|_{Σ₀₁}` depends only on the
4 coordinates `(b, s₀, w₀₁, l₀)`: there exist coprime `RF, SF : MvPolynomial (Fin 4) K` such that:
1. `(-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q` in `MvPolynomial (Fin 11) K`;
2. `eval x SF ≠ 0`;
3. if `normG Q x 0 + normG Q x 1 ≠ 0`, then `fracDeriv 3 (RF / SF) ≠ 0` (`F_{l₀} ≠ 0`). -/
theorem lemma0_sigma01_four_vars [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg01 : normG Q x 0 + normG Q x 1 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0) :
    ∃ RF SF : MvPolynomial (Fin 4) K, SF ≠ 0 ∧
      IsRelPrime (rename sigma4To11 RF) (rename sigma4To11 SF) ∧
      (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q ∧
      eval x SF ≠ 0 ∧
      fracDeriv 3
        (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
         algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0 := by
  have hvan0 := psi01Delta_vanish_AB hMA hA hfacA hfacB hvan 0
  have hvan2 := psi01Delta_vanish_AB hMA hA hfacA hfacB hvan 2
  have hvan4 := psi01Delta_vanish_AB hMA hA hfacA hfacB hvan 4
  have hSA_ne : sigma01A Q ≠ 0 := sigma01A_ne_zero hMA hA
  have hkill_of_prod (s : Fin 11) (m1 m2 : Fin 5) (hm1 : m1 = 2 ∨ m1 = 3 ∨ m1 = 4)
      (hm2 : m2 = 2 ∨ m2 = 3 ∨ m2 = 4) (c1 c2 : Fin 19)
      (h1 : lowSigma01Col m1 s = c1) (h2 : lowSigma01Col m2 s = c2)
      (hp : fracDeriv c1 (delta01Lag Q m1) * fracDeriv c2 (delta01Lag Q m2) = 0) :
      fracDeriv s (sigma01F Q) = 0 := by
    rcases mul_eq_zero.mp hp with hz | hz
    · rw [delta01Lag_eq_rename_sigma01 hMA m1 hm1, ← h1] at hz
      exact (fracDeriv_rename_frac_eq_zero_iff (lowSigma01Col m1)
        (lowSigma01Col_injective m1 hm1) hSA_ne s).mp hz
    · rw [delta01Lag_eq_rename_sigma01 hMA m2 hm2, ← h2] at hz
      exact (fracDeriv_rename_frac_eq_zero_iff (lowSigma01Col m2)
        (lowSigma01Col_injective m2 hm2) hSA_ne s).mp hz
  -- 1. Face 0 kills `w23 (4)`, `s2 (2)`, `s3 (3)`:
  have hd4 : fracDeriv 4 (sigma01F Q) = 0 :=
    hkill_of_prod 4 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 11 10 (by decide) (by decide)
      (face0_kill_pair_clean hMA hI hFull hA hvan0 1 2 (by decide) (by decide) (by decide)
        11 10 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hd2 : fracDeriv 2 (sigma01F Q) = 0 :=
    hkill_of_prod 2 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 3 2 (by decide) (by decide)
      (face0_kill_pair_clean hMA hI hFull hA hvan0 1 2 (by decide) (by decide) (by decide)
        3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hd3 : fracDeriv 3 (sigma01F Q) = 0 :=
    hkill_of_prod 3 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 4 3 (by decide) (by decide)
      (face0_kill_pair_clean hMA hI hFull hA hvan0 2 3 (by decide) (by decide) (by decide)
        4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  -- 2. Face 2 kills `w03 (5)`, `l2 (9)`:
  have hd5 : fracDeriv 5 (sigma01F Q) = 0 :=
    hkill_of_prod 5 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 8 7 (by decide) (by decide)
      (helper_kill_pair hMA hI hFull hA 2 (Or.inl rfl) hvan2.1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide)
        8 7 17 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hd9 : fracDeriv 9 (sigma01F Q) = 0 :=
    hkill_of_prod 9 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 14 13 (by decide) (by decide)
      (helper_kill_pair hMA hI hFull hA 2 (Or.inl rfl) hvan2.1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide)
        14 13 17 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  -- 3. Face 4 kills `w02 (6)`, `l3 (10)`:
  have hd6 : fracDeriv 6 (sigma01F Q) = 0 :=
    hkill_of_prod 6 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 7 6 (by decide) (by decide)
      (helper_kill_pair hMA hI hFull hA 4 (Or.inr rfl) hvan4.1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide)
        7 6 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hd10 : fracDeriv 10 (sigma01F Q) = 0 :=
    hkill_of_prod 10 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 13 12 (by decide) (by decide)
      (helper_kill_pair hMA hI hFull hA 4 (Or.inr rfl) hvan4.1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide)
        13 12 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  -- Extract globally coprime 4-variable fraction `RF / SF`:
  have hout : ∀ s : Fin 11, s ∉ Set.range sigma4To11 → fracDeriv s (sigma01F Q) = 0 := by
    intro s hs
    fin_cases s
    · exact (hs ⟨0, rfl⟩).elim
    · exact (hs ⟨1, rfl⟩).elim
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · exact hd6
    · exact (hs ⟨2, rfl⟩).elim
    · exact (hs ⟨3, rfl⟩).elim
    · exact hd9
    · exact hd10
  obtain ⟨RF, SF, hSF0, hrel, hfrac⟩ :=
    exists_rename_reduced_fraction_of_fracDeriv_eq_zero sigma4To11 sigma4To11_injective
      (sigma01F Q) hout
  have hmapA : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
      (sigma01A Q) ≠ 0 := fun h0 ↦
    hSA_ne (IsFractionRing.injective (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
      (by simpa only [map_zero] using h0))
  have hmapS : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
      (rename sigma4To11 SF) ≠ 0 := fun h0 ↦
    hSF0 (rename_injective sigma4To11 sigma4To11_injective
      ((IsFractionRing.injective (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
        (by simpa only [map_zero] using h0)).trans (map_zero _).symm))
  have hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q := by
    have he := hfrac
    rw [sigma01F] at he
    have hmul : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (-sigma01B Q) *
        algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (rename sigma4To11 SF) =
        algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (rename sigma4To11 RF) *
        algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (sigma01A Q) := by
      field_simp [hmapA, hmapS] at he; linear_combination he
    exact IsFractionRing.injective (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
      (by simpa only [map_mul] using hmul)
  -- Layered evaluation `eval s11 (sigma01A Q) = eval x (allDegA Q) ≠ 0` gives `eval x SF ≠ 0`!
  let s11 : Fin 11 → K := fun s ↦ x (sigmaRows0Wt s)
  have hs11_comp : s11 ∘ sigma4To11 = x := by
    funext i; fin_cases i <;> rfl
  have hs11_A : eval s11 (sigma01A Q) = eval x (allDegA Q) := by
    rw [sigma01A, eval_rename, eval_n01A15]
    have h1 : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [embedV4, v4LowIdx_top4V]
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [update_of_ne hv, splitProfX_eq_weightFin5]
        simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
        fin_cases r <;> rfl
    rw [h1]
    have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    rw [eval_eq_of_deg0 hnt (fun v hv ↦ update_of_ne hv _ _)]
    have h1' : eval (splitProfX Q x) (pderiv top4V Q) =
        eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
      refine eval_eq_of_deg0 hnt fun v hv ↦ ?_
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      rw [splitProfX_eq_weightFin5]
      unfold topProfile
      fin_cases r <;> rfl
    have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [h1', ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
  have hs11_B : eval s11 (-sigma01B Q) = x4Val Q x * eval x (allDegA Q) := by
    have hroot := eval_splitProfX_eq_zero hMA hΔ hα
    have hexp := congrArg (eval (splitProfX Q x)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
    rw [hroot, map_add, map_mul, eval_X] at hexp
    have htopx : splitProfX Q x top4V = x4Val Q x := by
      rw [splitProfX_eq_weightFin5]; rfl
    rw [htopx] at hexp
    have hA_eq : eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
      have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h1' : eval (splitProfX Q x) (pderiv top4V Q) =
          eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
        refine eval_eq_of_deg0 hnt fun v hv ↦ ?_
        obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
      have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      rw [h1', ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
    have hB_eq : eval s11 (sigma01B Q) = eval (splitProfX Q x) (killVarBT top4V Q) := by
      rw [sigma01B, eval_rename, eval_n01B15]
      have h1 : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [embedV4, v4LowIdx_top4V]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [update_of_ne hv, splitProfX_eq_weightFin5]
          simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
          fin_cases r <;> rfl
      rw [h1]
      exact eval_eq_of_deg0 (degreeOf_killVarBT_self top4V Q)
        (fun v hv ↦ update_of_ne hv _ _)
    rw [map_neg, hB_eq]; linear_combination hexp + x4Val Q x * hA_eq
  have hSF_eval : eval x SF ≠ 0 := by
    have hdvd : rename sigma4To11 SF ∣ sigma01A Q :=
      hrel.symm.dvd_of_dvd_mul_left ⟨-sigma01B Q, by linear_combination -hcross⟩
    obtain ⟨U, hU⟩ := hdvd
    intro hz
    have he := congrArg (eval s11) hU
    rw [hs11_A, map_mul, eval_rename, hs11_comp, hz, zero_mul] at he
    exact hA he
  -- Finally prove `fracDeriv 3 (RF / SF) ≠ 0` using `hg01 : normG Q x 0 + normG Q x 1 ≠ 0`!
  have hF_l0_ne : fracDeriv 3
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0 := by
    intro hz
    rw [← fracDeriv_rename_frac_eq_zero_iff sigma4To11 sigma4To11_injective hSF0 3,
      show sigma4To11 3 = 8 from rfl, ← hfrac, sigma01F,
      fracDeriv_div 8 (-sigma01B Q) (sigma01A Q) hSA_ne] at hz
    have hnum0 : pderiv 8 (-sigma01B Q) * sigma01A Q - (-sigma01B Q) * pderiv 8 (sigma01A Q) = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (by
        simpa only [map_sub, map_mul, map_zero] using
          (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hmapA))
    have hev := congrArg (eval s11) hnum0
    rw [map_zero, map_sub, map_mul, map_mul, hs11_A, hs11_B] at hev
    -- Evaluate `pderiv 8 (sigma01A Q)` and `pderiv 8 (sigma01B Q)` via `pderiv_rename_sum`!
    have hpd_sum (P : MvPolynomial (Fin 15) K) :
        eval s11 (pderiv 8 (rename (sigmaProject 0) P)) =
          eval (s11 ∘ sigmaProject 0) (pderiv 11 P) + eval (s11 ∘ sigmaProject 0) (pderiv 12 P) := by
      rw [pderiv_rename_sum, map_sum]
      have hfib : (∑ i : Fin 15, eval s11 (if sigmaProject 0 i = 8 then rename (sigmaProject 0) (pderiv i P) else 0)) =
          eval s11 (rename (sigmaProject 0) (pderiv 11 P)) + eval s11 (rename (sigmaProject 0) (pderiv 12 P)) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sigmaProject, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Fin.isValue]
        norm_num
      rw [hfib, eval_rename, eval_rename]
    have hpdA : eval s11 (pderiv 8 (sigma01A Q)) =
        eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv top4V Q)) +
        eval (splitProfX Q x) (pderiv (lagW3 1) (pderiv top4V Q)) := by
      rw [sigma01A, hpd_sum, pderiv_n01A15, pderiv_n01A15, eval_regPsi, eval_regPsi]
      have harg : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [embedV4, v4LowIdx_top4V]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [update_of_ne hv, splitProfX_eq_weightFin5]
          simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
          fin_cases r <;> rfl
      rw [harg, show v4Low 11 = lagW3 0 by decide, show v4Low 12 = lagW3 1 by decide]
      simp only [add_zero]
      congr 1
      · exact eval_eq_of_deg0
          (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
            (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le))
          (fun v hv ↦ update_of_ne hv _ _)
      · exact eval_eq_of_deg0
          (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
            (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le))
          (fun v hv ↦ update_of_ne hv _ _)
    have hpdB : eval s11 (pderiv 8 (sigma01B Q)) =
        eval (splitProfX Q x) (pderiv (lagW3 0) (killVarBT top4V Q)) +
        eval (splitProfX Q x) (pderiv (lagW3 1) (killVarBT top4V Q)) := by
      rw [sigma01B, hpd_sum, pderiv_n01B15, pderiv_n01B15, eval_regPsi, eval_regPsi]
      have harg : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [embedV4, v4LowIdx_top4V]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [update_of_ne hv, splitProfX_eq_weightFin5]
          simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
          fin_cases r <;> rfl
      rw [harg, show v4Low 11 = lagW3 0 by decide, show v4Low 12 = lagW3 1 by decide]
      simp only [add_zero]
      congr 1
      · exact eval_eq_of_deg0
          (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
            (degreeOf_killVarBT_self top4V Q).le))
          (fun v hv ↦ update_of_ne hv _ _)
      · exact eval_eq_of_deg0
          (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
            (degreeOf_killVarBT_self top4V Q).le))
          (fun v hv ↦ update_of_ne hv _ _)
    have hpdQ (q : Fin 4) :
        eval (splitProfX Q x) (pderiv (lagW3 q) Q) =
          eval (splitProfX Q x) (pderiv (lagW3 q) (killVarBT top4V Q)) +
          x4Val Q x * eval (splitProfX Q x) (pderiv (lagW3 q) (pderiv top4V Q)) := by
      have he := congrArg (eval (splitProfX Q x))
        (congrArg (pderiv (lagW3 q)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)))
      have hne : top4V ≠ lagW3 q := (show ∀ q' : Fin 4, top4V ≠ lagW3 q' by decide) q
      have htop : splitProfX Q x top4V = x4Val Q x := by rw [splitProfX_eq_weightFin5]; rfl
      rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne hne, zero_mul, zero_add,
        map_add, map_mul, eval_X, htop] at he
      exact he
    rw [map_neg, map_neg, hpdA, hpdB] at hev
    have hsumQ : eval (splitProfX Q x) (pderiv (lagW3 0) Q) +
        eval (splitProfX Q x) (pderiv (lagW3 1) Q) = 0 := by
      apply mul_right_cancel₀ hA
      linear_combination -hev + eval x (allDegA Q) * (hpdQ 0 + hpdQ 1)
    apply hg01
    unfold normG
    field_simp [hA]
    linear_combination -hsumQ
  exact ⟨RF, SF, hSF0, hrel, hcross, hSF_eval, hF_l0_ne⟩

#print axioms fracDeriv_n01Tau_ne_zero
#print axioms fracDeriv_revRootFrac_ne_zero
#print axioms psi01Delta_vanish_AB
#print axioms lemma0_sigma01_four_vars

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01
