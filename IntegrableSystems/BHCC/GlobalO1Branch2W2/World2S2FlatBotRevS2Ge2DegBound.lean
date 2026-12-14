/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2Rigidity

/-!
# World II, Subcase S2 (`r ≥ 2`): Universal $\mathfrak{sl}_2$ Degree Bound & Pure-Layer Vanishing

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
formalization of:

1. **Section 1 — Universal $\mathfrak{sl}_2$ Layer-Sum Down-Operator Injectivity:**
   - For any finite set of variables `S : Finset σ` and per-variable degree bound `M : ℕ`, define
     the layer-sum down operator `sl2Down S P = ∑ v ∈ S, pderiv v P` and raising operator
     `sl2Up S M P = ∑ v ∈ S, (C (M : K) * X v * P - X v * X v * pderiv v P)`.
   - Exact commutator on `S`-homogeneous polynomials of `S`-degree `d`:
     `sl2Down S (sl2Up S M P) - sl2Up S M (sl2Down S P) = C (((S.card * M : ℕ) : K) - 2 * (d : K)) * P`.
   - `eq_zero_of_sl2Down_eq_zero`: over `[CharZero K]`, if `P` is `S`-homogeneous of `S`-degree `d`
     with `∀ v ∈ S, P.degreeOf v ≤ M`, `sl2Down S P = 0`, and `S.card * M < 2 * d`, then `P = 0`.
2. **Section 2 — Tri-Degree Decomposition on `Vertex 4` & Universal Finite Degree Bounds:**
   - `support_layer_sums_le_of_sl2Down_eq_zero`: over `[CharZero K]`, any `D : MvPolynomial (Vertex 4) K`
     with `∀ v, D.degreeOf v ≤ M` and `∀ j : Fin 3, sl2Down (layerSet j) D = 0` has every support
     monomial `m` satisfying `∑_{W₁} m ≤ 2 * M`, `∑_{W₂} m ≤ 3 * M`, `∑_{W₃} m ≤ 2 * M`.
   - **`globalMinOrderBT_le_fourteen`** (100% unconditional for EVERY `AllDegCandidate P` with
     `allDegAlpha P ≠ 0`, `allDegDisc P = 0` over `[CharZero K]`): `globalMinOrderBT h ≤ 14`
     (via `M = 2`, killing the entire infinite tower `r ≥ 15`).
   - **`globalMinOrderBT_le_seven_of_degreeOf_le_one`** (when `D_r` is multiaffine, `M = 1`):
     `globalMinOrderBT h ≤ 7`.
   - **`layerRestrict_two_eq_zero_of_sl2Down_eq_zero`**: pure-$W_2$ vanishing whenever `3 * M < r`
     (in particular, `7 ≤ r` unconditionally, and `4 ≤ r` whenever `D_r` is multiaffine).
3. **Section 3 — Unconditional Pure-$W_3$ & Pure-$W_1$ Vanishing for ALL Orders `d : ℕ`:**
   - Directly from `hvanR` (`topA = 0 ∧ topB = 0` on generic pole triples), on the pure-weight-3
     subspace around any `midProf m`, `C₀₁ = -x₀ C₁₁` and `C₀₀ = -x₀ C₁₀`, so
     `botTopDisc R = C₁₁ C₀₀ - C₁₀ C₀₁ ≡ 0` identically to ALL orders!
   - **`pureW3_shiftPolyBT_botTopDisc_eq_zero`** & **`pureW3_homogPartBT_eq_zero`**:
     for EVERY `m : Fin 3 → K` and EVERY `d : ℕ`,
     `layerRestrict 3 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0`.
   - **`pureW1_shiftPolyBT_botTopDisc_eq_zero`** & **`pureW1_homogPartBT_eq_zero`**:
     by `complementPoly` self-duality (`hvanQ`), for EVERY `m : Fin 3 → K` and EVERY `d : ℕ`,
     `layerRestrict 1 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Universal $\mathfrak{sl}_2$ Layer-Sum Down-Operator Injectivity -/

/-- `S`-homogeneity of degree `d`: every monomial in the support of `P` has total degree `d`
on the variable subset `S`. -/
def IsLayerHomog {σ : Type*} (S : Finset σ) (d : ℕ) (P : MvPolynomial σ K) : Prop :=
  ∀ m ∈ P.support, ∑ v ∈ S, m v = d

/-- Layer-sum lowering operator `f_S(P) = ∑_{v ∈ S} ∂_v P`. -/
def sl2Down {σ : Type*} (S : Finset σ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ v ∈ S, pderiv v P

/-- Single-variable $\mathfrak{sl}_2$ raising term `e_{v, M}(P) = M x_v P - x_v² ∂_v P`. -/
def sl2UpTerm {σ : Type*} (M : ℕ) (v : σ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  C (M : K) * X v * P - X v * X v * pderiv v P

/-- Layer-sum $\mathfrak{sl}_2$ raising operator `e_{S, M}(P) = ∑_{v ∈ S} (M x_v P - x_v² ∂_v P)`. -/
def sl2Up {σ : Type*} (S : Finset σ) (M : ℕ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ v ∈ S, sl2UpTerm M v P

private theorem mem_support_finset_sum_db {σ ι : Type*} {T : Finset ι}
    {f : ι → MvPolynomial σ K} {m : σ →₀ ℕ} (hm : m ∈ (∑ i ∈ T, f i).support) :
    ∃ i ∈ T, m ∈ (f i).support := by
  have hne : (∑ i ∈ T, f i).coeff m ≠ 0 := mem_support_iff.mp hm
  by_contra hnot
  push Not at hnot
  apply hne
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi ↦
    Classical.not_not.mp (by simpa [mem_support_iff] using hnot i hi)

private theorem pderiv_comm_sl2 {σ : Type*} [DecidableEq σ] (u v : σ) (P : MvPolynomial σ K) :
    pderiv u (pderiv v P) = pderiv v (pderiv u P) := by
  by_cases huv : u = v
  · subst huv; rfl
  · ext m
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
    have hadd : m + Finsupp.single v 1 + Finsupp.single u 1 =
        m + Finsupp.single u 1 + Finsupp.single v 1 := by
      rw [add_assoc, add_comm (Finsupp.single v 1), ← add_assoc]
    have hu : (m + Finsupp.single v 1 : σ →₀ ℕ) u = m u := by
      simp [Finsupp.add_apply, Finsupp.single_apply, huv, Ne.symm huv]
    have hv : (m + Finsupp.single u 1 : σ →₀ ℕ) v = m v := by
      simp [Finsupp.add_apply, Finsupp.single_apply, huv, Ne.symm huv]
    rw [hadd, hu, hv]
    ring

private theorem coeff_X_mul_pderiv_db {σ : Type*} [DecidableEq σ] (v : σ)
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (X v * pderiv v P).coeff m = (m v : K) * P.coeff m := by
  rw [mul_comm, coeff_mul_X']
  by_cases hv : v ∈ m.support
  · rw [ite_eq_left hv, coeff_pderiv]
    have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext w
      by_cases hw : w = v
      · subst hw
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw,
          Nat.sub_zero, add_zero]
    have hsubv : (((m - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : K) + 1 = (m v : K) := by
      have hnat : (m - Finsupp.single v 1 : σ →₀ ℕ) v + 1 = m v := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [← Nat.cast_add_one, hnat]
    rw [hadd, hsubv, mul_comm]
  · rw [ite_eq_right hv]
    have hm0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
    simp [hm0]

private theorem euler_sum_eq_C_mul_of_isLayerHomog {σ : Type*} [DecidableEq σ]
    {S : Finset σ} {d : ℕ} {P : MvPolynomial σ K} (hH : IsLayerHomog S d P) :
    ∑ v ∈ S, X v * pderiv v P = C (d : K) * P := by
  ext m
  rw [MvPolynomial.coeff_sum, coeff_C_mul]
  simp_rw [coeff_X_mul_pderiv_db]
  rw [← Finset.sum_mul]
  by_cases hm : m ∈ P.support
  · have hdeg : ∑ v ∈ S, m v = d := hH m hm
    have hcast : (∑ v ∈ S, (m v : K)) = (d : K) := by
      rw [← Nat.cast_sum, hdeg]
    rw [hcast]
  · have hc0 : P.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hm)
    simp [hc0]

private theorem sl2UpTerm_C_mul {σ : Type*} (M : ℕ) (v : σ) (c : K) (P : MvPolynomial σ K) :
    sl2UpTerm M v (C c * P) = C c * sl2UpTerm M v P := by
  unfold sl2UpTerm
  have hpd : pderiv v (C c * P) = C c * pderiv v P := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  rw [hpd]
  ring

private theorem sl2Up_C_mul {σ : Type*} (S : Finset σ) (M : ℕ) (c : K) (P : MvPolynomial σ K) :
    sl2Up S M (C c * P) = C c * sl2Up S M P := by
  unfold sl2Up
  simp_rw [sl2UpTerm_C_mul]
  rw [← Finset.mul_sum]

private theorem sl2UpTerm_add {σ : Type*} (M : ℕ) (v : σ) (P Q : MvPolynomial σ K) :
    sl2UpTerm M v (P + Q) = sl2UpTerm M v P + sl2UpTerm M v Q := by
  unfold sl2UpTerm
  rw [map_add]
  ring

private theorem sl2UpTerm_zero {σ : Type*} (M : ℕ) (v : σ) :
    sl2UpTerm M v (0 : MvPolynomial σ K) = 0 := by
  simp [sl2UpTerm]

private theorem sl2Up_zero {σ : Type*} (S : Finset σ) (M : ℕ) :
    sl2Up S M (0 : MvPolynomial σ K) = 0 := by
  simp [sl2Up, sl2UpTerm_zero]

private theorem sl2Down_zero {σ : Type*} (S : Finset σ) :
    sl2Down S (0 : MvPolynomial σ K) = 0 := by
  simp [sl2Down]

private theorem sl2UpTerm_finset_sum {σ ι : Type*} (M : ℕ) (v : σ) (T : Finset ι)
    (f : ι → MvPolynomial σ K) :
    sl2UpTerm M v (∑ i ∈ T, f i) = ∑ i ∈ T, sl2UpTerm M v (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [sl2UpTerm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sl2UpTerm_add, ih]

private theorem pderiv_sl2UpTerm_self {σ : Type*} [DecidableEq σ] (M : ℕ) (v : σ)
    (P : MvPolynomial σ K) :
    pderiv v (sl2UpTerm M v P) =
      C (M : K) * P - C (2 : K) * (X v * pderiv v P) + sl2UpTerm M v (pderiv v P) := by
  unfold sl2UpTerm
  have h1 : pderiv v (C (M : K) * X v * P) =
      C (M : K) * P + C (M : K) * X v * pderiv v P := by
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_X_self]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    ring
  have h2 : pderiv v (X v * X v * pderiv v P) =
      C (2 : K) * (X v * pderiv v P) + X v * X v * pderiv v (pderiv v P) := by
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_X_self]
    simp only [smul_eq_mul, mul_one, map_ofNat]
    ring
  rw [map_sub, h1, h2]
  ring

private theorem pderiv_sl2UpTerm_of_ne {σ : Type*} [DecidableEq σ] (M : ℕ) {u v : σ}
    (huv : u ≠ v) (P : MvPolynomial σ K) :
    pderiv u (sl2UpTerm M v P) = sl2UpTerm M v (pderiv u P) := by
  unfold sl2UpTerm
  have hXv : pderiv u (X v : MvPolynomial σ K) = 0 := by
    rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm huv)]
  have h1 : pderiv u (C (M : K) * X v * P) = C (M : K) * X v * pderiv u P := by
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, hXv]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  have h2 : pderiv u (X v * X v * pderiv v P) = X v * X v * pderiv v (pderiv u P) := by
    rw [Derivation.leibniz, Derivation.leibniz, hXv, pderiv_comm_sl2 u v P]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  rw [map_sub, h1, h2]

/-- Exact $\mathfrak{sl}_2$ commutator identity on `S`-homogeneous polynomials of `S`-degree `d`. -/
theorem sl2_commutator {σ : Type*} [DecidableEq σ] (S : Finset σ) (M d : ℕ)
    {P : MvPolynomial σ K} (hH : IsLayerHomog S d P) :
    sl2Down S (sl2Up S M P) - sl2Up S M (sl2Down S P) =
      C (((S.card * M : ℕ) : K) - 2 * (d : K)) * P := by
  unfold sl2Down sl2Up
  have hlhs :
      ∑ u ∈ S, pderiv u (∑ v ∈ S, sl2UpTerm M v P) =
        ∑ v ∈ S, ∑ u ∈ S, pderiv u (sl2UpTerm M v P) := by
    simp_rw [map_sum]
    exact Finset.sum_comm
  have hrhs :
      ∑ v ∈ S, sl2UpTerm M v (∑ u ∈ S, pderiv u P) =
        ∑ v ∈ S, ∑ u ∈ S, sl2UpTerm M v (pderiv u P) := by
    refine Finset.sum_congr rfl fun v _ ↦ sl2UpTerm_finset_sum M v S (fun u ↦ pderiv u P)
  rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
  have hinner (v : σ) (hv : v ∈ S) :
      (∑ u ∈ S, pderiv u (sl2UpTerm M v P)) - (∑ u ∈ S, sl2UpTerm M v (pderiv u P)) =
        C (M : K) * P - C (2 : K) * (X v * pderiv v P) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single v]
    · rw [pderiv_sl2UpTerm_self]; ring
    · intro u _ huv
      rw [pderiv_sl2UpTerm_of_ne M huv, sub_self]
    · intro hnot; exact absurd hv hnot
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, euler_sum_eq_C_mul_of_isLayerHomog hH]
  rw [show (S.card : MvPolynomial σ K) * (C (M : K) * P) = C ((S.card * M : ℕ) : K) * P by
    rw [← map_natCast C S.card, ← mul_assoc, ← C_mul, Nat.cast_mul]]
  rw [← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]

/-- Exact monomial coefficient formula for `sl2UpTerm M v P`. -/
theorem coeff_sl2UpTerm {σ : Type*} [DecidableEq σ] (M : ℕ) (v : σ)
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (sl2UpTerm M v P).coeff m =
      if v ∈ m.support then
        ((M : K) - ((m v - 1 : ℕ) : K)) * P.coeff (m - Finsupp.single v 1)
      else 0 := by
  unfold sl2UpTerm
  rw [MvPolynomial.coeff_sub]
  have h1 : (C (M : K) * X v * P).coeff m =
      if v ∈ m.support then (M : K) * P.coeff (m - Finsupp.single v 1) else 0 := by
    rw [show C (M : K) * X v * P = C (M : K) * (P * X v) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs <;> simp
  have h2 : (X v * X v * pderiv v P).coeff m =
      if v ∈ m.support then ((m v - 1 : ℕ) : K) * P.coeff (m - Finsupp.single v 1) else 0 := by
    rw [show X v * X v * pderiv v P = (pderiv v P * X v) * X v by ring, coeff_mul_X']
    by_cases hv : v ∈ m.support
    · rw [ite_eq_left hv, ite_eq_left hv, coeff_mul_X']
      have hm1 : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      by_cases hv2 : v ∈ (m - Finsupp.single v 1).support
      · rw [ite_eq_left hv2, coeff_pderiv]
        have hm2 : 2 ≤ m v := by
          have hpos : 0 < (m - Finsupp.single v 1 : σ →₀ ℕ) v :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv2)
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hpos
          omega
        have hadd : m - Finsupp.single v 1 - Finsupp.single v 1 + Finsupp.single v 1 =
            m - Finsupp.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw,
              Nat.sub_zero, add_zero]
        have hcast : (((m - Finsupp.single v 1 - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : K) + 1 =
            ((m v - 1 : ℕ) : K) := by
          have hnat : (m - Finsupp.single v 1 - Finsupp.single v 1 : σ →₀ ℕ) v + 1 = m v - 1 := by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          rw [← Nat.cast_add_one, hnat]
        rw [hadd, hcast, mul_comm]
      · rw [ite_eq_right hv2]
        have hm1_eq : (m - Finsupp.single v 1 : σ →₀ ℕ) v = 0 := Finsupp.notMem_support_iff.mp hv2
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hm1_eq
        simp [hm1_eq]
    · rw [ite_eq_right hv, ite_eq_right hv]
  rw [h1, h2]
  split_ifs
  · ring
  · simp

/-- `sl2Up S M` increases `S`-degree by `1`. -/
theorem isLayerHomog_sl2Up {σ : Type*} [DecidableEq σ] (S : Finset σ) (M d : ℕ)
    {P : MvPolynomial σ K} (hH : IsLayerHomog S d P) :
    IsLayerHomog S (d + 1) (sl2Up S M P) := by
  intro m hm
  obtain ⟨v, hvS, hmv⟩ := mem_support_finset_sum_db hm
  have hne : (sl2UpTerm M v P).coeff m ≠ 0 := mem_support_iff.mp hmv
  rw [coeff_sl2UpTerm] at hne
  by_cases hvm : v ∈ m.support
  · rw [ite_eq_left hvm] at hne
    have hPne : P.coeff (m - Finsupp.single v 1) ≠ 0 := right_ne_zero_of_mul hne
    have hdeg := hH (m - Finsupp.single v 1) (mem_support_iff.mpr hPne)
    have hm1 : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
    have hsum_eq : (∑ w ∈ S, (m - Finsupp.single v 1 : σ →₀ ℕ) w) + 1 = ∑ w ∈ S, m w := by
      rw [← Finset.add_sum_erase S _ hvS, ← Finset.add_sum_erase S _ hvS]
      have hrest :
          ∑ w ∈ S.erase v, (m - Finsupp.single v 1 : σ →₀ ℕ) w = ∑ w ∈ S.erase v, m w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne_wv : w ≠ v := (Finset.mem_erase.mp hw).1
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne_wv]
      rw [hrest]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    omega
  · rw [ite_eq_right hvm] at hne
    exact absurd rfl hne

/-- `sl2Up S M` preserves the per-variable degree bound `degreeOf w ≤ M` for every variable `w`. -/
theorem degreeOf_sl2Up_le {σ : Type*} [DecidableEq σ] (S : Finset σ) (M : ℕ)
    {P : MvPolynomial σ K} (hdeg : ∀ w : σ, P.degreeOf w ≤ M) (w : σ) :
    (sl2Up S M P).degreeOf w ≤ M := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  obtain ⟨v, _, hmv⟩ := mem_support_finset_sum_db hm
  have hne : (sl2UpTerm M v P).coeff m ≠ 0 := mem_support_iff.mp hmv
  rw [coeff_sl2UpTerm] at hne
  by_cases hvm : v ∈ m.support
  · rw [ite_eq_left hvm] at hne
    have hcoeff_ne : ((M : K) - ((m v - 1 : ℕ) : K)) ≠ 0 := left_ne_zero_of_mul hne
    have hPne : P.coeff (m - Finsupp.single v 1) ≠ 0 := right_ne_zero_of_mul hne
    have hle : (m - Finsupp.single v 1 : σ →₀ ℕ) w ≤ M :=
      (monomial_le_degreeOf w (mem_support_iff.mpr hPne)).trans (hdeg w)
    by_cases hwv : w = v
    · subst hwv
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hle
      have hne_M : m w - 1 ≠ M := by
        intro heq
        apply hcoeff_ne
        rw [heq, sub_self]
      omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hwv, Nat.sub_zero] at hle
      exact hle
  · rw [ite_eq_right hvm] at hne
    exact absurd rfl hne

private theorem isLayerHomog_iter_sl2Up {σ : Type*} [DecidableEq σ] (S : Finset σ) (M d : ℕ)
    {P : MvPolynomial σ K} (hH : IsLayerHomog S d P) :
    ∀ k : ℕ, IsLayerHomog S (d + k) ((sl2Up S M)^[k] P) := by
  intro k
  induction k with
  | zero => simpa using hH
  | succ k ih =>
    rw [Function.iterate_succ_apply', show d + (k + 1) = (d + k) + 1 by omega]
    exact isLayerHomog_sl2Up S M (d + k) ih

private theorem degreeOf_iter_sl2Up_le {σ : Type*} [DecidableEq σ] (S : Finset σ) (M : ℕ)
    {P : MvPolynomial σ K} (hdeg : ∀ w : σ, P.degreeOf w ≤ M) :
    ∀ k : ℕ, ∀ w : σ, ((sl2Up S M)^[k] P).degreeOf w ≤ M := by
  intro k
  induction k with
  | zero => simpa using hdeg
  | succ k ih =>
    intro w
    rw [Function.iterate_succ_apply']
    exact degreeOf_sl2Up_le S M ih w

private theorem sl2Down_iter_sl2Up {σ : Type*} [DecidableEq σ] (S : Finset σ) (M d : ℕ)
    {P : MvPolynomial σ K} (hH : IsLayerHomog S d P) (hdown : sl2Down S P = 0) :
    ∀ k : ℕ,
      sl2Down S ((sl2Up S M)^[k + 1] P) =
        C (((k + 1 : ℕ) : K) * (((S.card * M : ℕ) : K) - 2 * (d : K) - (k : K))) *
          ((sl2Up S M)^[k] P) := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero,
      sub_zero, Nat.cast_one, one_mul]
    have hc := sl2_commutator S M d hH
    rw [hdown, sl2Up_zero, sub_zero] at hc
    exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply' (sl2Up S M) (k + 1)]
    have hc := sl2_commutator S M (d + (k + 1)) (isLayerHomog_iter_sl2Up S M d hH (k + 1))
    have hstep : sl2Down S (sl2Up S M ((sl2Up S M)^[k + 1] P)) =
        sl2Up S M (sl2Down S ((sl2Up S M)^[k + 1] P)) +
          C (((S.card * M : ℕ) : K) - 2 * ((d + (k + 1) : ℕ) : K)) *
            ((sl2Up S M)^[k + 1] P) :=
      (eq_add_of_sub_eq hc).trans (add_comm _ _)
    rw [hstep, ih, sl2Up_C_mul, ← Function.iterate_succ_apply' (sl2Up S M) k, ← add_mul, ← C_add]
    refine congrArg (fun c : K ↦ C c * ((sl2Up S M)^[k + 1] P)) ?_
    push_cast
    ring

private theorem eq_zero_of_isLayerHomog_of_gt {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (M e : ℕ) {Q : MvPolynomial σ K} (hH : IsLayerHomog S e Q)
    (hdeg : ∀ w : σ, Q.degreeOf w ≤ M) (hgt : S.card * M < e) : Q = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
  have hsum : ∑ v ∈ S, m v = e := hH m hm
  have hle : ∑ v ∈ S, m v ≤ S.card * M := by
    calc ∑ v ∈ S, m v
        ≤ ∑ _v ∈ S, M := Finset.sum_le_sum fun v _ ↦ (monomial_le_degreeOf v hm).trans (hdeg v)
      _ = S.card * M := by simp
  omega

/-- **Universal $\mathfrak{sl}_2$ Layer-Sum Down-Operator Injectivity Theorem:**
over a field of characteristic zero, if `P` is `S`-homogeneous of `S`-degree `d`, satisfies
`∀ w, P.degreeOf w ≤ M` and `sl2Down S P = 0`, and `S.card * M < 2 * d`, then `P = 0`. -/
theorem eq_zero_of_sl2Down_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    (S : Finset σ) (M d : ℕ) {P : MvPolynomial σ K}
    (hH : IsLayerHomog S d P) (hdeg : ∀ w : σ, P.degreeOf w ≤ M)
    (hdown : sl2Down S P = 0) (hgt : S.card * M < 2 * d) :
    P = 0 := by
  have hdesc : ∀ n k : ℕ, S.card * M + 1 ≤ d + k + n → (sl2Up S M)^[k] P = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      exact eq_zero_of_isLayerHomog_of_gt S M (d + k)
        (isLayerHomog_iter_sl2Up S M d hH k) (degreeOf_iter_sl2Up_le S M hdeg k) (by omega)
    | succ n ih =>
      intro k hk
      have hnext : (sl2Up S M)^[k + 1] P = 0 := ih (k + 1) (by omega)
      have h0 : sl2Down S ((sl2Up S M)^[k + 1] P) = 0 := by rw [hnext, sl2Down_zero]
      rw [sl2Down_iter_sl2Up S M d hH hdown k] at h0
      set c : K := ((k + 1 : ℕ) : K) * (((S.card * M : ℕ) : K) - 2 * (d : K) - (k : K))
      have hc1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hc2 : (((S.card * M : ℕ) : K) - 2 * (d : K) - (k : K)) ≠ 0 := by
        rw [show ((S.card * M : ℕ) : K) - 2 * (d : K) - (k : K) =
            ((S.card * M : ℕ) : K) - ((2 * d + k : ℕ) : K) by push_cast; ring]
        exact sub_ne_zero.mpr (by exact_mod_cast (by omega : S.card * M ≠ 2 * d + k))
      have hc : c ≠ 0 := mul_ne_zero hc1 hc2
      have hmul := congrArg (fun q : MvPolynomial σ K ↦ C c⁻¹ * q) h0
      simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at hmul
      exact hmul
  simpa using hdesc (S.card * M + 1) 0 (by omega)

/-! ### Section 2: Tri-Degree Decomposition on `Vertex 4` & Universal Finite Degree Bounds -/

/-- The `j`-th middle layer of the 4-cube (`j = 0, 1, 2` corresponds to weight `1, 2, 3`). -/
def layerSet (j : Fin 3) : Finset (Vertex 4) :=
  Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1)

theorem layerSet_card_0 : (layerSet 0).card = 4 := by decide
theorem layerSet_card_1 : (layerSet 1).card = 6 := by decide
theorem layerSet_card_2 : (layerSet 2).card = 4 := by decide

private theorem layerSet_disjoint_db {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (layerSet i) (layerSet j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hij (Fin.ext (by omega))

private theorem sum_layerSets_eq_total_db (m : Vertex 4 →₀ ℕ)
    (hb : m bot4V = 0) (ht : m top4V = 0) :
    (∑ v ∈ layerSet 0, m v) + (∑ v ∈ layerSet 1, m v) + (∑ v ∈ layerSet 2, m v) =
      m.sum (fun _ e ↦ e) := by
  have hd01 : Disjoint (layerSet 0) (layerSet 1) := layerSet_disjoint_db (by decide)
  have hd012 : Disjoint (layerSet 0 ∪ layerSet 1) (layerSet 2) :=
    Finset.disjoint_union_left.mpr
      ⟨layerSet_disjoint_db (by decide), layerSet_disjoint_db (by decide)⟩
  rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hsub : layerSet 0 ∪ layerSet 1 ∪ layerSet 2 ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  intro v _ hv
  have hcases : v = bot4V ∨ v = top4V := by
    revert v hv; decide
  rcases hcases with rfl | rfl
  · exact hb
  · exact ht

/-- Tri-homogeneous component of `D : MvPolynomial (Vertex 4) K` with layer degrees `(d₁, d₂, d₃)`. -/
def triHomogPart (d₁ d₂ d₃ : ℕ) (D : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ m ∈ D.support.filter (fun m ↦
      ∑ v ∈ layerSet 0, m v = d₁ ∧
      ∑ v ∈ layerSet 1, m v = d₂ ∧
      ∑ v ∈ layerSet 2, m v = d₃),
    monomial m (D.coeff m)

theorem coeff_triHomogPart (d₁ d₂ d₃ : ℕ) (D : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    (triHomogPart d₁ d₂ d₃ D).coeff m =
      if ∑ v ∈ layerSet 0, m v = d₁ ∧ ∑ v ∈ layerSet 1, m v = d₂ ∧ ∑ v ∈ layerSet 2, m v = d₃
      then D.coeff m else 0 := by
  classical
  unfold triHomogPart
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hcond :
      ∑ v ∈ layerSet 0, m v = d₁ ∧ ∑ v ∈ layerSet 1, m v = d₂ ∧ ∑ v ∈ layerSet 2, m v = d₃
  · rw [ite_eq_left hcond]
    by_cases hm : m ∈ D.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, hcond⟩) hnot
    · have hc0 : D.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hm)
      rw [hc0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ m := fun h ↦ hm (h ▸ (Finset.mem_filter.mp hs).1)
      exact ite_eq_right hne
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ m := fun h ↦ hcond (h ▸ (Finset.mem_filter.mp hs).2)
    exact ite_eq_right hne

private theorem degreeOf_triHomogPart_le (d₁ d₂ d₃ : ℕ) (D : MvPolynomial (Vertex 4) K)
    (v : Vertex 4) : (triHomogPart d₁ d₂ d₃ D).degreeOf v ≤ D.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (triHomogPart d₁ d₂ d₃ D).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_triHomogPart] at hne
  split_ifs at hne with hcond
  · exact monomial_le_degreeOf v (mem_support_iff.mpr hne)
  · exact absurd rfl hne

private theorem isLayerHomog_triHomogPart (d₁ d₂ d₃ : ℕ) (D : MvPolynomial (Vertex 4) K) :
    IsLayerHomog (layerSet 0) d₁ (triHomogPart d₁ d₂ d₃ D) ∧
    IsLayerHomog (layerSet 1) d₂ (triHomogPart d₁ d₂ d₃ D) ∧
    IsLayerHomog (layerSet 2) d₃ (triHomogPart d₁ d₂ d₃ D) := by
  have hmem (m : Vertex 4 →₀ ℕ) (hm : m ∈ (triHomogPart d₁ d₂ d₃ D).support) :
      ∑ v ∈ layerSet 0, m v = d₁ ∧ ∑ v ∈ layerSet 1, m v = d₂ ∧ ∑ v ∈ layerSet 2, m v = d₃ := by
    have hne : (triHomogPart d₁ d₂ d₃ D).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_triHomogPart] at hne
    by_contra hnot
    rw [ite_eq_right hnot] at hne
    exact hne rfl
  exact ⟨fun m hm ↦ (hmem m hm).1, fun m hm ↦ (hmem m hm).2.1, fun m hm ↦ (hmem m hm).2.2⟩

private theorem sum_layerSet_add_single_db (i j : Fin 3) {v : Vertex 4} (hv : v ∈ layerSet j)
    (m : Vertex 4 →₀ ℕ) :
    ∑ w ∈ layerSet i, (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w =
      (∑ w ∈ layerSet i, m w) + if i = j then 1 else 0 := by
  simp_rw [Finsupp.add_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single v]
    · simp
    · intro w _ hne; exact Finsupp.single_eq_of_ne hne
    · intro hnot; exact absurd hv hnot
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : w ≠ v := fun h ↦
      Finset.disjoint_left.mp (layerSet_disjoint_db hij) hw (h ▸ hv)
    exact Finsupp.single_eq_of_ne hne

private theorem sl2Down_triHomogPart_eq_zero (d₁ d₂ d₃ : ℕ) {D : MvPolynomial (Vertex 4) K}
    (j : Fin 3) (hdown : sl2Down (layerSet j) D = 0) :
    sl2Down (layerSet j) (triHomogPart d₁ d₂ d₃ D) = 0 := by
  ext m
  have hD : (sl2Down (layerSet j) D).coeff m = 0 := by rw [hdown]; simp
  unfold sl2Down at hD ⊢
  rw [MvPolynomial.coeff_sum] at hD ⊢
  simp_rw [coeff_pderiv] at hD ⊢
  rw [AddMonoidAlgebra.coeff_zero]
  set Pj : Prop :=
    (∑ w ∈ layerSet 0, m w) + (if (0 : Fin 3) = j then 1 else 0) = d₁ ∧
    (∑ w ∈ layerSet 1, m w) + (if (1 : Fin 3) = j then 1 else 0) = d₂ ∧
    (∑ w ∈ layerSet 2, m w) + (if (2 : Fin 3) = j then 1 else 0) = d₃
  have hterm (v : Vertex 4) (hv : v ∈ layerSet j) :
      (triHomogPart d₁ d₂ d₃ D).coeff (m + Finsupp.single v 1) * ((m v : K) + 1) =
        if Pj then D.coeff (m + Finsupp.single v 1) * ((m v : K) + 1) else 0 := by
    rw [coeff_triHomogPart,
      sum_layerSet_add_single_db 0 j hv m,
      sum_layerSet_add_single_db 1 j hv m,
      sum_layerSet_add_single_db 2 j hv m]
    by_cases hPj : Pj
    · rw [ite_eq_left hPj, ite_eq_left hPj]
    · rw [ite_eq_right hPj, ite_eq_right hPj, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hPj : Pj
  · simp_rw [ite_eq_left hPj]
    exact hD
  · simp_rw [ite_eq_right hPj]
    simp

/-- **Universal Tri-Degree Support Bound:** over `[CharZero K]`, if `∀ v, D.degreeOf v ≤ M` and
all three layer-sum derivatives `sl2Down (layerSet j) D` vanish, then every support monomial `m`
of `D` satisfies `∑_{W₁} m ≤ 2 M`, `∑_{W₂} m ≤ 3 M`, `∑_{W₃} m ≤ 2 M`. -/
theorem support_layer_sums_le_of_sl2Down_eq_zero [CharZero K] (M : ℕ)
    {D : MvPolynomial (Vertex 4) K} (hdeg : ∀ v : Vertex 4, D.degreeOf v ≤ M)
    (hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0)
    {m : Vertex 4 →₀ ℕ} (hm : m ∈ D.support) :
    ∑ v ∈ layerSet 0, m v ≤ 2 * M ∧
    ∑ v ∈ layerSet 1, m v ≤ 3 * M ∧
    ∑ v ∈ layerSet 2, m v ≤ 2 * M := by
  set d₁ := ∑ v ∈ layerSet 0, m v
  set d₂ := ∑ v ∈ layerSet 1, m v
  set d₃ := ∑ v ∈ layerSet 2, m v
  have hTne : triHomogPart d₁ d₂ d₃ D ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff m) h0
    rw [coeff_triHomogPart, ite_eq_left ⟨rfl, rfl, rfl⟩, AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hm hc
  have hTdeg : ∀ v : Vertex 4, (triHomogPart d₁ d₂ d₃ D).degreeOf v ≤ M := fun v ↦
    (degreeOf_triHomogPart_le d₁ d₂ d₃ D v).trans (hdeg v)
  have hTH := isLayerHomog_triHomogPart d₁ d₂ d₃ D
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    exact hTne (eq_zero_of_sl2Down_eq_zero (layerSet 0) M d₁ hTH.1 hTdeg
      (sl2Down_triHomogPart_eq_zero d₁ d₂ d₃ 0 (hdown 0))
      (by rw [layerSet_card_0]; omega))
  · by_contra hgt
    exact hTne (eq_zero_of_sl2Down_eq_zero (layerSet 1) M d₂ hTH.2.1 hTdeg
      (sl2Down_triHomogPart_eq_zero d₁ d₂ d₃ 1 (hdown 1))
      (by rw [layerSet_card_1]; omega))
  · by_contra hgt
    exact hTne (eq_zero_of_sl2Down_eq_zero (layerSet 2) M d₃ hTH.2.2 hTdeg
      (sl2Down_triHomogPart_eq_zero d₁ d₂ d₃ 2 (hdown 2))
      (by rw [layerSet_card_2]; omega))

/-- **Universal Homogeneous Total-Degree Bound:** any nonzero homogeneous polynomial `D` of degree
`r` independent of `bot4V, top4V` with `∀ v, D.degreeOf v ≤ M` and vanishing layer-sum derivatives
must satisfy `r ≤ 7 * M`. -/
theorem total_deg_le_seven_mul_of_sl2Down_eq_zero [CharZero K] (M r : ℕ)
    {D : MvPolynomial (Vertex 4) K} (hDne : D ≠ 0)
    (hhom : ∀ m ∈ D.support, m.sum (fun _ e ↦ e) = r)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    (hdeg : ∀ v : Vertex 4, D.degreeOf v ≤ M)
    (hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0) :
    r ≤ 7 * M := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hDne
  have hlayers := support_layer_sums_le_of_sl2Down_eq_zero M hdeg hdown hm
  have hmb : m bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hm).trans_eq hbot)
  have hmt : m top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hm).trans_eq htop)
  have htot := sum_layerSets_eq_total_db m hmb hmt
  have hmr := hhom m hm
  omega

private theorem degreeOf_homogPartBT_le_db {σ : Type*} [DecidableEq σ] (d : ℕ)
    (P : MvPolynomial σ K) (v : σ) :
    (homogPartBT d P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (homogPartBT d P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_homogPartBT] at hne
  split_ifs at hne with hmd
  · exact monomial_le_degreeOf v (mem_support_iff.mpr hne)
  · exact absurd rfl hne

private theorem degreeOf_botTopDisc_le_two_db {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v : Vertex 4) : (botTopDisc P).degreeOf v ≤ 2 := by
  have h1 (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (pderiv u Q).degreeOf v ≤ 1 := (pderiv_degreeOf_le_bt u v Q).trans hQ
  have h2 (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (killVarBT u Q).degreeOf v ≤ 1 := (degreeOf_killVarBT_le u v Q).trans hQ
  have hP := hMA v
  have c11 : (botTopC11 P).degreeOf v ≤ 1 := h1 _ (h1 _ hP _) _
  have c10 : (botTopC10 P).degreeOf v ≤ 1 := h1 _ (h2 _ hP _) _
  have c01 : (botTopC01 P).degreeOf v ≤ 1 := h2 _ (h1 _ hP _) _
  have c00 : (botTopC00 P).degreeOf v ≤ 1 := h2 _ (h2 _ hP _) _
  unfold botTopDisc
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by omega)
  · exact (degreeOf_mul_le v _ _).trans (by omega)

private theorem homogPartBT_support_total_deg_db {σ : Type*} [DecidableEq σ] (d : ℕ)
    (P : MvPolynomial σ K) {m : σ →₀ ℕ} (hm : m ∈ (homogPartBT d P).support) :
    m.sum (fun _ e ↦ e) = d := by
  have hne : (homogPartBT d P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_homogPartBT] at hne
  by_contra hnot
  rw [ite_eq_right hnot] at hne
  exact hne rfl

/-- **Unconditional Universal Finite Degree Bound (`r ≤ 14`):**
for EVERY `AllDegCandidate P` over a field of characteristic zero with `allDegAlpha P ≠ 0` and
`allDegDisc P = 0`, the global minimal vanishing order satisfies `globalMinOrderBT h ≤ 14`.
This unconditionally kills the entire infinite tower `r ≥ 15`. -/
theorem globalMinOrderBT_le_fourteen [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) :
    globalMinOrderBT h ≤ 14 := by
  obtain ⟨m, hm⟩ := globalMinOrderBT_spec h
  set r := globalMinOrderBT h
  set D := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))
  have hbt := botTopDisc_deg_bot_top h.multiAffine
  have hbot : D.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le_db r _ bot4V).trans
      ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
  have htop : D.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le_db r _ top4V).trans
      ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
  have hdeg : ∀ v : Vertex 4, D.degreeOf v ≤ 2 := fun v ↦
    (degreeOf_homogPartBT_le_db r _ v).trans
      ((degreeOf_shiftPolyBT_le _ v _).trans (degreeOf_botTopDisc_le_two_db h.multiAffine v))
  have hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0 := fun j ↦
    homogPartBT_globalMinOrder_layer_deriv_zero h hα hΔ j m
  exact total_deg_le_seven_mul_of_sl2Down_eq_zero 2 r hm
    (fun _ hs ↦ homogPartBT_support_total_deg_db r _ hs) hbot htop hdeg hdown

/-- **Sharp Multiaffine Finite Degree Bound (`r ≤ 7`):**
whenever the leading homogeneous discriminant `D_r` at some witness `m : Fin 3 → K` is nonzero and
multiaffine (`∀ v, D_r.degreeOf v ≤ 1`), the global minimal vanishing order satisfies
`globalMinOrderBT h ≤ 7`. -/
theorem globalMinOrderBT_le_seven_of_degreeOf_le_one [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (m : Fin 3 → K)
    (hne : homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0)
    (hMA_D : ∀ v : Vertex 4,
      (homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v ≤ 1) :
    globalMinOrderBT h ≤ 7 := by
  set r := globalMinOrderBT h
  set D := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))
  have hbt := botTopDisc_deg_bot_top h.multiAffine
  have hbot : D.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le_db r _ bot4V).trans
      ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
  have htop : D.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le_db r _ top4V).trans
      ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
  have hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0 := fun j ↦
    homogPartBT_globalMinOrder_layer_deriv_zero h hα hΔ j m
  exact total_deg_le_seven_mul_of_sl2Down_eq_zero 1 r hne
    (fun _ hs ↦ homogPartBT_support_total_deg_db r _ hs) hbot htop hMA_D hdown

/-! ### Section 3: Pure-Layer Restrictions & Unconditional ALL-Order Pure-$W_3$/$W_1$ Vanishing -/

/-- Restriction of a 4-cube polynomial to the vertices of Hamming weight `w` (setting all other
variables to `0`). -/
def layerRestrict (w : ℕ) (D : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v : Vertex 4 ↦ if Cube.weight v = w then X v else 0) D

theorem eval_layerRestrict (w : ℕ) (u : Vertex 4 → K) (D : MvPolynomial (Vertex 4) K) :
    eval u (layerRestrict w D) = eval (fun v ↦ if Cube.weight v = w then u v else 0) D := by
  unfold layerRestrict
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih]
    split_ifs <;> simp

theorem coeff_layerRestrict (w : ℕ) (D : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    (layerRestrict w D).coeff m =
      if ∀ v ∈ m.support, Cube.weight v = w then D.coeff m else 0 := by
  classical
  have hmon (s : Vertex 4 →₀ ℕ) (c : K) :
      layerRestrict w (monomial s c) =
        if ∀ v ∈ s.support, Cube.weight v = w then monomial s c else 0 := by
    unfold layerRestrict
    rw [aeval_monomial]
    by_cases hs : ∀ v ∈ s.support, Cube.weight v = w
    · rw [ite_eq_left hs]
      have hprod : s.prod (fun v k ↦ (if Cube.weight v = w then (X v : MvPolynomial (Vertex 4) K) else 0) ^ k) =
          s.prod (fun v k ↦ (X v : MvPolynomial (Vertex 4) K) ^ k) := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        dsimp only
        rw [ite_eq_left (hs v hv)]
      rw [hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
    · rw [ite_eq_right hs]
      push Not at hs
      rcases hs with ⟨v, hv, hne⟩
      have hpos : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hzero :
          s.prod (fun u k ↦ (if Cube.weight u = w then (X u : MvPolynomial (Vertex 4) K) else 0) ^ k) = 0 := by
        rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv, ite_eq_right hne, zero_pow hpos, zero_mul]
      rw [hzero, mul_zero]
  have hsum_lr : layerRestrict w D = ∑ s ∈ D.support, layerRestrict w (monomial s (D.coeff s)) := by
    conv_lhs => rw [D.as_sum]
    unfold layerRestrict
    rw [map_sum]
  rw [hsum_lr, MvPolynomial.coeff_sum]
  simp_rw [hmon]
  by_cases hm : ∀ v ∈ m.support, Cube.weight v = w
  · rw [ite_eq_left hm]
    by_cases hmem : m ∈ D.support
    · rw [Finset.sum_eq_single m]
      · rw [ite_eq_left hm, coeff_monomial, ite_eq_left rfl]
      · intro s _ hne
        split_ifs
        · rw [coeff_monomial, ite_eq_right hne]
        · simp
      · intro hnot; exact absurd hmem hnot
    · have hc0 : D.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hmem)
      rw [hc0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ m := fun h ↦ hmem (h ▸ hs)
      split_ifs
      · rw [coeff_monomial, ite_eq_right hne]
      · simp
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · have hne : s ≠ m := fun h ↦ hm (h ▸ hs)
      rw [coeff_monomial, ite_eq_right hne]
    · simp

theorem layerRestrict_homogPartBT (w d : ℕ) (F : MvPolynomial (Vertex 4) K) :
    layerRestrict w (homogPartBT d F) = homogPartBT d (layerRestrict w F) := by
  ext m
  rw [coeff_layerRestrict, coeff_homogPartBT, coeff_homogPartBT, coeff_layerRestrict]
  split_ifs <;> rfl

/-- Pure-$W_2$ vanishing from $\mathfrak{sl}_2$ whenever `3 * M < r` (in particular, unconditionally
for `7 ≤ r`, and for `4 ≤ r` whenever `D` is multiaffine). -/
theorem layerRestrict_two_eq_zero_of_sl2Down_eq_zero [CharZero K] (M r : ℕ)
    {D : MvPolynomial (Vertex 4) K}
    (hhom : ∀ m ∈ D.support, m.sum (fun _ e ↦ e) = r)
    (hdeg : ∀ v : Vertex 4, D.degreeOf v ≤ M)
    (hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0)
    (hgt : 3 * M < r) :
    layerRestrict 2 D = 0 := by
  ext m
  rw [coeff_layerRestrict, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm2
  · by_contra hne
    have hm : m ∈ D.support := mem_support_iff.mpr hne
    have hlayers := support_layer_sums_le_of_sl2Down_eq_zero M hdeg hdown hm
    have hsum_eq : ∑ v ∈ layerSet 1, m v = m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (layerSet 1))]
      intro v _ hv
      by_contra hmv
      have hmem : v ∈ m.support := Finsupp.mem_support_iff.mpr hmv
      have hw2 : Cube.weight v = 2 := hm2 v hmem
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw2⟩)
    have hmr := hhom m hm
    omega
  · rfl

private theorem weight_vertexComplement_db (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

theorem layerRestrict_rename_vertexComplement {w : ℕ} (hw : w ≤ 4)
    (D : MvPolynomial (Vertex 4) K) :
    layerRestrict w (rename vertexComplement D) =
      rename vertexComplement (layerRestrict (4 - w) D) := by
  unfold layerRestrict
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, rename_X, aeval_X, ih]
    congr 1
    have hwv : Cube.weight (vertexComplement v) = 4 - Cube.weight v := weight_vertexComplement_db v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    by_cases h : Cube.weight v = 4 - w
    · have h' : Cube.weight (vertexComplement v) = w := by omega
      simp [h, h']
    · have h' : Cube.weight (vertexComplement v) ≠ w := by omega
      simp [h, h']

private theorem eval_shiftPolyBT_db {σ : Type*} [DecidableEq σ] (base y : σ → K)
    (F : MvPolynomial σ K) :
    eval y (shiftPolyBT base F) = eval (fun v ↦ y v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]

omit [Field K] in
private theorem topProfile_bot4V_db (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    topProfile x₀ x₁ x₂ y z bot4V = x₀ := by
  have hw : Cube.weight bot4V = 0 := by decide
  simp [topProfile, hw]

/-- **Core 3-Line Pure-$W_3$ Discriminant Vanishing at a Generic Pole Triple:**
if `R` is multiaffine and satisfies `hvanR` (`topA = 0 ∧ topB = 0` on generic pole triples), then
for every `m : Fin 3 → K` with `eval m (allDegAlpha R) ≠ 0` and every `u : Vertex 4 → K`,
`botTopDisc R` vanishes identically along the pure-weight-3 affine slice through `midProf m`. -/
theorem eval_pureW3_midProf_botTopDisc_eq_zero_of_alpha_ne {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ →
      topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0)
    {m : Fin 3 → K} (hαR : eval m (allDegAlpha R) ≠ 0) (u : Vertex 4 → K) :
    eval (fun v ↦ (if Cube.weight v = 3 then u v else 0) + midProf m v) (botTopDisc R) = 0 := by
  set x₀ : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀ (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hαR, ?_⟩
    rw [hm']; dsimp only [x₀]; field_simp [hαR]; ring
  obtain ⟨hA0, hB0⟩ := hvanR x₀ (m 0) (m 1) hgen
  set y : Fin 4 → K := fun q ↦ u (lagW3 q) + m 2
  set prof : Vertex 4 → K := topProfile x₀ (m 0) (m 1) y 0
  set f : Vertex 4 → K := fun v ↦ (if Cube.weight v = 3 then u v else 0) + midProf m v
  have hagree : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → f v = prof v := by
    intro v hvb hvt
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦
      hvb ((by decide : ∀ w : Vertex 4, Cube.weight w = 0 → w = bot4V) v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦
      hvt ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
    have hcases : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · have hw5 : weightFin5 v = 1 := Fin.ext h1
      simp [f, prof, topProfile, midProf, hw5, h1]
    · have hw5 : weightFin5 v = 2 := Fin.ext h2
      simp [f, prof, topProfile, midProf, hw5, h2]
    · have hw5 : weightFin5 v = 3 := Fin.ext h3
      have hl : lagW3 (lagW3Idx v) = v := lagW3_lagW3Idx h3
      simp [f, prof, topProfile, midProf, hw5, h3, y, hl]
  have hdeg := botTopDisc_deg_bot_top hMAR
  have heq : eval f (botTopDisc R) = eval prof (botTopDisc R) := by
    have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.1
      (f := f) (g := update f bot4V (prof bot4V)) (fun v hv ↦ by rw [update_of_ne hv])
    have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg.2
      (f := update f bot4V (prof bot4V)) (g := prof)
      (fun v hv ↦ by
        by_cases hvb : v = bot4V
        · subst hvb; simp
        · rw [update_of_ne hvb, hagree v hvb hv])
    exact h1.trans h2
  rw [heq]
  have hpb : prof bot4V = x₀ := topProfile_bot4V_db x₀ (m 0) (m 1) y 0
  have hpt : prof top4V = 0 := topProfile_top4V x₀ (m 0) (m 1) y 0
  have hA' : eval prof (botTopC01 R) + x₀ * eval prof (botTopC11 R) = 0 := by
    have h1 : eval prof (pderiv top4V R) = 0 := by
      rw [← eval_topA R x₀ (m 0) (m 1) y, hA0, map_zero]
    rw [pderiv_top4V_eq_botTop hMAR, map_add, map_mul, eval_X, hpb] at h1
    exact h1
  have hB' : eval prof (botTopC00 R) + x₀ * eval prof (botTopC10 R) = 0 := by
    have h1 : eval prof R = 0 := by
      rw [← eval_topB R x₀ (m 0) (m 1) y, hB0, map_zero]
    have hsplit : R = killVarBT top4V R + X top4V * pderiv top4V R :=
      eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
    rw [hsplit, map_add, map_mul, eval_X, hpt, zero_mul, add_zero,
      killVarBT_top4V_eq_botTop hMAR, map_add, map_mul, eval_X, hpb] at h1
    exact h1
  unfold botTopDisc
  rw [map_sub, map_mul, map_mul]
  linear_combination eval prof (botTopC11 R) * hB' - eval prof (botTopC10 R) * hA'

/-- **Unconditional ALL-`m` Pure-$W_3$ Vanishing of `shiftPolyBT (midProf m) (botTopDisc R)`:**
under `allDegAlpha R ≠ 0`, `IsMultiAffine R`, and `hvanR`, `layerRestrict 3` annihilates
`shiftPolyBT (midProf m) (botTopDisc R)` identically for EVERY `m : Fin 3 → K`. -/
theorem layerRestrict_three_shiftPolyBT_botTopDisc_eq_zero [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hαR : allDegAlpha R ≠ 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ →
      topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0)
    (m : Fin 3 → K) :
    layerRestrict 3 (shiftPolyBT (midProf m) (botTopDisc R)) = 0 := by
  refine MvPolynomial.funext fun u ↦ ?_
  rw [eval_layerRestrict, eval_shiftPolyBT_db, map_zero]
  let poly3 : MvPolynomial (Fin 3) K :=
    aeval (fun v : Vertex 4 ↦
      C (if Cube.weight v = 3 then u v else 0) +
        (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
      (botTopDisc R)
  have hpoly_eval (m' : Fin 3 → K) :
      eval m' poly3 =
        eval (fun v ↦ (if Cube.weight v = 3 then u v else 0) + midProf m' v) (botTopDisc R) := by
    dsimp only [poly3]
    induction botTopDisc R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, map_add, eval_C, ih]
      congr 2; unfold midProf
      generalize weightFin5 v = k
      fin_cases k <;> simp
  have hpoly0 : poly3 = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hαR fun m' hm' ↦ by
      rw [hpoly_eval]
      exact eval_pureW3_midProf_botTopDisc_eq_zero_of_alpha_ne hMAR hvanR hm' u
  rw [← hpoly_eval m, hpoly0, map_zero]

/-- **Unconditional ALL-Order Pure-$W_3$ Vanishing for `DoublePoleVanishData`:**
for EVERY `m : Fin 3 → K` and EVERY degree `d : ℕ` (including `d = 2` and all `d ≥ 3`),
`layerRestrict 3 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0`. -/
theorem pureW3_homogPartBT_eq_zero_of_doublePoleVanishData [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (d : ℕ) :
    layerRestrict 3 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0 := by
  have hMAR : IsMultiAffine (complementPoly Q) :=
    isMultiAffine_complementPoly (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := by
    intro h0
    rw [allDegAlpha_complementPoly] at h0
    exact h.hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  rw [layerRestrict_homogPartBT,
    layerRestrict_three_shiftPolyBT_botTopDisc_eq_zero hMAR hαR h.hvanR m, homogPartBT_zero_rig]

/-- **Unconditional ALL-Order Pure-$W_1$ Vanishing for `DoublePoleVanishData`:**
by `complementPoly` duality (`hvanQ`), for EVERY `m : Fin 3 → K` and EVERY degree `d : ℕ`
(including `d = 2` and all `d ≥ 3`),
`layerRestrict 1 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0`. -/
theorem pureW1_homogPartBT_eq_zero_of_doublePoleVanishData [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (d : ℕ) :
    layerRestrict 1 (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0 := by
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hrev : (m ∘ Fin.rev) ∘ Fin.rev = m := by funext i; fin_cases i <;> rfl
  have h0 : layerRestrict 3 (shiftPolyBT (midProf (m ∘ Fin.rev)) (botTopDisc Q)) = 0 :=
    layerRestrict_three_shiftPolyBT_botTopDisc_eq_zero hMAQ h.hα h.hvanQ (m ∘ Fin.rev)
  rw [layerRestrict_homogPartBT, botTopDisc_complementPoly, ← hrev,
    shiftPolyBT_vertexComplement, layerRestrict_rename_vertexComplement (by omega : 1 ≤ 4)]
  change homogPartBT d (rename vertexComplement (layerRestrict 3 (shiftPolyBT (midProf (m ∘ Fin.rev)) (botTopDisc Q)))) = 0
  rw [h0, map_zero, homogPartBT_zero_rig]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
