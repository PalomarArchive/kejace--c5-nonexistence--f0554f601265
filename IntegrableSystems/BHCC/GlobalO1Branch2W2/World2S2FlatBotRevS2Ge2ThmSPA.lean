/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2DegBound

/-!
# World II, Subcase S2 (`r ≥ 3`): Zero-Equation Theorem SPA, Gen 1B & Theorem SPA-2

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
formalization of the zero-equation single-pole and size-2 pole-class annihilation theorems
from `docs/conjectures/o1-s2-dpv-rge3-complete.md` §2:

1. **Section 1 — Cleared-Denominator Polynomial Evaluation (`clearedEvalPow`) & Universal
   Taylor-Order Theorem (`clearedEvalPow_taylor_coeff`):**
   - Pure-algebraic cleared evaluation `clearedEvalPow M F N D` over any commutative `K`-algebra
     `A`, avoiding all `LaurentSeries`, `PowerSeries`, and `RatFunc` denominators.
   - Exact shift (`clearedEvalPow_shift`), product (`clearedEvalPow_mul`), single-variable affine
     splitting (`clearedEvalPow_split_var`), Wronskian (`clearedEvalPow_wronskian`), and exact
     leading `ε`-Taylor order theorem (`clearedEvalPow_taylor_coeff`) over `Polynomial R`.
2. **Section 2 — Slot Wronskian Nonvanishing & Vanishing-Order Helpers:**
   - `wronskianSlot_ne_zero`: for any multiaffine irreducible full-support `R : K[Vertex 4]` and
     any `v₀ ≠ top4V`, the slot Wronskian `Δ_{v₀}(R) = B₀ a₁ - A₀ b₁` is nonzero.
   - `minOrderAt`, `homogPartBT_shiftPolyBT_pderiv`: exact vanishing orders at `layU`.
3. **Section 3 — Zero-Equation 5-Cube Curve in `(K[T])[ε]` & Exact Cleared-Cross Identities:**
   - Exact cleared lower-face splitting `c₁₁ B̃ - c₁₀ Ã = ε^(r-1) d̃` in `(K[T])[ε]`.
   - Direct bridge from `Consistent5 (polyFn R)` (`crossPoly4 = 0`) to `B_full i * A_full j = B_full j * A_full i`
     in `(K[T])[ε]`.
4. **Section 4 — Theorem SPA & Gen 1B (ALL `r ≥ 3`, ZERO `D_r`/`H_eq`/`Ψ_r` Caveats!):**
   - `thm_SPA_pointwise`: single-point contradiction via exact polynomial identity `G * W = H` in
     `(K[T])[ε]` comparing the multiplicity of `(T - poleC_{m₀}(u))` (`1` vs `0`).
   - **`thm_SPA_of_surj` (Theorem SPA):** singleton `poleC`-class `m₀` with `rank(J_{m₀}) = 15`
     and any `j ≠ m₀` with `rank(J_j) = 15` forces **`False`** at ALL `r ≥ 3`.
   - **`thm_SPA_gen1B` (Gen 1B):** relaxes surjectivity on `m₀` to `A_{k_A} ∘ J_{m₀} ≠ 0`.
5. **Section 5 — Theorem SPA-2 (Size-2 `poleC`-Class Coordinate Kill & `r = 7` Annihilation):**
   - `thm_SPA2_pointwise` & `thm_SPA2_poly_identity`: exact multiplicity comparison (`2` vs `1`
     of `(T - poleC_p(u))`) yields `(A_{k_A} ∘ J_p)² (Δ_p ∘ J_{p+1}) L_p(D_r) = (A_{k_A} ∘ J_{p+1})² (Δ_p ∘ J_p) L_{p+1}(D_r)`.
   - `offPoleGrad_singV_eq_zero_of_hvanQ`: `hvanQ` kills all weight-1 off-pole gradients of `R`.
   - `degreeOf_singV_eq_zero_of_SPA2_identity`: 5-line zero-UFD differentiation theorem forcing
     `D_r.degreeOf (singV p) = 0`.
   - **`thm_SPA2_degreeOf_singV_eq_zero`**, **`thm_SPA2_globalMinOrderBT_le_thirteen`** (unconditional),
     and **`thm_SPA2_globalMinOrderBT_le_six_of_multiaffine`** (kills 100% of `r = 7`!).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Cleared-Denominator Evaluation `clearedEvalPow` & Universal Taylor Lemma -/

/-- Cleared-denominator evaluation of `F : MvPolynomial (Vertex 4) K` (with per-variable degree
`≤ M`) at fractions `N v / D v` in any commutative `K`-algebra `A`. -/
def clearedEvalPow {A : Type*} [CommRing A] [Algebra K A] (M : ℕ)
    (F : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → A) : A :=
  ∑ s ∈ F.support, algebraMap K A (F.coeff s) *
    (∏ v : Vertex 4, N v ^ (s v) * D v ^ (M - s v))

theorem clearedEvalPow_sum_subset {A : Type*} [CommRing A] [Algebra K A] (M : ℕ)
    (F : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → A)
    {T : Finset (Vertex 4 →₀ ℕ)} (hT : F.support ⊆ T) :
    clearedEvalPow M F N D =
      ∑ s ∈ T, algebraMap K A (F.coeff s) *
        (∏ v : Vertex 4, N v ^ (s v) * D v ^ (M - s v)) := by
  unfold clearedEvalPow
  refine Finset.sum_subset hT fun s _ hs ↦ ?_
  have hc0 : F.coeff s = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hs)
  simp [hc0]

theorem clearedEvalPow_zero {A : Type*} [CommRing A] [Algebra K A] (M : ℕ)
    (N D : Vertex 4 → A) : clearedEvalPow M (0 : MvPolynomial (Vertex 4) K) N D = 0 := by
  simp [clearedEvalPow]

theorem clearedEvalPow_add {A : Type*} [CommRing A] [Algebra K A] (M : ℕ)
    (F G : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → A) :
    clearedEvalPow M (F + G) N D = clearedEvalPow M F N D + clearedEvalPow M G N D := by
  classical
  let T := F.support ∪ G.support
  have hFG : (F + G).support ⊆ T := support_add
  rw [clearedEvalPow_sum_subset M (F + G) N D hFG,
    clearedEvalPow_sum_subset M F N D Finset.subset_union_left,
    clearedEvalPow_sum_subset M G N D Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.coeff_add, map_add, add_mul]

theorem clearedEvalPow_sub {A : Type*} [CommRing A] [Algebra K A] (M : ℕ)
    (F G : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → A) :
    clearedEvalPow M (F - G) N D = clearedEvalPow M F N D - clearedEvalPow M G N D := by
  have h := clearedEvalPow_add M (F - G) G N D
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem clearedEvalPow_map {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (M : ℕ) (F : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → A) :
    φ (clearedEvalPow M F N D) = clearedEvalPow M F (fun v ↦ φ (N v)) (fun v ↦ φ (D v)) := by
  unfold clearedEvalPow
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, AlgHom.commutes, map_prod]
  refine congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
  rw [map_mul, map_pow, map_pow]

theorem clearedEvalPow_eval (M : ℕ) {F : MvPolynomial (Vertex 4) K}
    (hdeg : ∀ v : Vertex 4, F.degreeOf v ≤ M) {N D : Vertex 4 → K}
    (hD : ∀ v : Vertex 4, D v ≠ 0) :
    clearedEvalPow M F N D = (∏ v : Vertex 4, D v ^ M) * eval (fun v ↦ N v / D v) F := by
  unfold clearedEvalPow
  rw [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hprod :
      ∏ v : Vertex 4, N v ^ s v * D v ^ (M - s v) =
        (∏ v : Vertex 4, D v ^ M) * ∏ v : Vertex 4, (N v / D v) ^ s v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hle : s v ≤ M := (monomial_le_degreeOf v hs).trans (hdeg v)
    have hDv : D v ≠ 0 := hD v
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero (s v) hDv)]
    calc N v ^ s v * D v ^ (M - s v) * D v ^ s v
        = N v ^ s v * (D v ^ (M - s v) * D v ^ s v) := by ring
      _ = N v ^ s v * D v ^ (M - s v + s v) := by rw [pow_add]
      _ = D v ^ M * N v ^ s v := by rw [Nat.sub_add_cancel hle, mul_comm]
  rw [hprod]
  ring

private theorem eq_of_clearedEvalPow_universal [Infinite K]
    (P₁ P₂ : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)
    (heq : ∀ x : Vertex 4 ⊕ Vertex 4 → K,
      (∀ v : Vertex 4, x (Sum.inr v) ≠ 0) → eval x P₁ = eval x P₂) :
    P₁ = P₂ := by
  let prodD : MvPolynomial (Vertex 4 ⊕ Vertex 4) K := ∏ v : Vertex 4, X (Sum.inr v)
  have hprod_ne : prodD ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (fun _ : Vertex 4 ⊕ Vertex 4 ↦ (1 : K))) h0
    simp [prodD] at h1
  have hmul0 : prodD * (P₁ - P₂) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_mul, map_sub, map_zero]
    by_cases hD : ∀ v : Vertex 4, x (Sum.inr v) ≠ 0
    · rw [heq x hD, sub_self, mul_zero]
    · push Not at hD
      rcases hD with ⟨v, hv⟩
      have hp0 : eval x prodD = 0 := by
        dsimp only [prodD]
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
      rw [hp0, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hprod_ne)

theorem clearedEvalPow_mul [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (M₁ M₂ : ℕ) {F G : MvPolynomial (Vertex 4) K}
    (hF : ∀ v : Vertex 4, F.degreeOf v ≤ M₁) (hG : ∀ v : Vertex 4, G.degreeOf v ≤ M₂)
    (N D : Vertex 4 → A) :
    clearedEvalPow (M₁ + M₂) (F * G) N D =
      clearedEvalPow M₁ F N D * clearedEvalPow M₂ G N D := by
  let φ : MvPolynomial (Vertex 4 ⊕ Vertex 4) K →ₐ[K] A :=
    aeval (Sum.elim N D)
  let XN : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K := fun v ↦ X (Sum.inl v)
  let XD : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K := fun v ↦ X (Sum.inr v)
  have huniv :
      clearedEvalPow (M₁ + M₂) (F * G) XN XD =
        clearedEvalPow M₁ F XN XD * clearedEvalPow M₂ G XN XD := by
    refine eq_of_clearedEvalPow_universal _ _ fun x hx ↦ ?_
    have hFG : ∀ v : Vertex 4, (F * G).degreeOf v ≤ M₁ + M₂ := fun v ↦
      (degreeOf_mul_le v F G).trans (Nat.add_le_add (hF v) (hG v))
    have hφx : ∀ M (P : MvPolynomial (Vertex 4) K),
        eval x (clearedEvalPow M P XN XD) =
          clearedEvalPow M P (fun v ↦ x (Sum.inl v)) (fun v ↦ x (Sum.inr v)) := fun M P ↦ by
      have := clearedEvalPow_map (aeval x : MvPolynomial (Vertex 4 ⊕ Vertex 4) K →ₐ[K] K) M P XN XD
      simpa [XN, XD, aeval_eq_eval] using this
    rw [map_mul, hφx, hφx, hφx,
      clearedEvalPow_eval (M₁ + M₂) hFG hx,
      clearedEvalPow_eval M₁ hF hx,
      clearedEvalPow_eval M₂ hG hx, map_mul]
    have hpow : (∏ v : Vertex 4, x (Sum.inr v) ^ (M₁ + M₂)) =
        (∏ v : Vertex 4, x (Sum.inr v) ^ M₁) * (∏ v : Vertex 4, x (Sum.inr v) ^ M₂) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ pow_add _ _ _
    rw [hpow]
    ring
  have hres := congrArg φ huniv
  rw [map_mul, clearedEvalPow_map, clearedEvalPow_map, clearedEvalPow_map] at hres
  simpa [φ, XN, XD] using hres

private theorem eval_shiftPolyBT_spa {σ : Type*} [DecidableEq σ] (base y : σ → K)
    (F : MvPolynomial σ K) :
    eval y (shiftPolyBT base F) = eval (fun v ↦ y v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]

theorem clearedEvalPow_shift [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (M : ℕ) (base : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K}
    (hF : ∀ v : Vertex 4, F.degreeOf v ≤ M) (N D : Vertex 4 → A) :
    clearedEvalPow M F N D =
      clearedEvalPow M (shiftPolyBT base F)
        (fun v ↦ N v - algebraMap K A (base v) * D v) D := by
  let H : Vertex 4 → A := fun v ↦ N v - algebraMap K A (base v) * D v
  let φ : MvPolynomial (Vertex 4 ⊕ Vertex 4) K →ₐ[K] A := aeval (Sum.elim H D)
  let XH : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K := fun v ↦ X (Sum.inl v)
  let XD : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K := fun v ↦ X (Sum.inr v)
  let XN : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K :=
    fun v ↦ X (Sum.inl v) + C (base v) * X (Sum.inr v)
  have huniv :
      clearedEvalPow M F XN XD = clearedEvalPow M (shiftPolyBT base F) XH XD := by
    refine eq_of_clearedEvalPow_universal _ _ fun x hx ↦ ?_
    have hFs : ∀ v : Vertex 4, (shiftPolyBT base F).degreeOf v ≤ M := fun v ↦
      (degreeOf_shiftPolyBT_le base v F).trans (hF v)
    have h1 := clearedEvalPow_map (aeval x : MvPolynomial (Vertex 4 ⊕ Vertex 4) K →ₐ[K] K) M F XN XD
    have h2 := clearedEvalPow_map (aeval x : MvPolynomial (Vertex 4 ⊕ Vertex 4) K →ₐ[K] K) M
      (shiftPolyBT base F) XH XD
    simp only [aeval_eq_eval, XN, XH, XD, map_add, map_mul, eval_X, eval_C] at h1 h2
    rw [h1, h2, clearedEvalPow_eval M hF hx, clearedEvalPow_eval M hFs hx, eval_shiftPolyBT_spa]
    congr 1
    refine congrArg (fun g ↦ eval g F) (funext fun v ↦ ?_)
    have hDv : x (Sum.inr v) ≠ 0 := hx v
    field_simp [hDv]
  have hres := congrArg φ huniv
  rw [clearedEvalPow_map, clearedEvalPow_map] at hres
  have hφN : (fun v ↦ φ (XN v)) = N := by
    funext v
    simp only [φ, XN, map_add, map_mul, aeval_X, aeval_C, Sum.elim_inl, Sum.elim_inr, H]
    ring
  have hφH : (fun v ↦ φ (XH v)) = H := by funext v; simp [φ, XH]
  have hφD : (fun v ↦ φ (XD v)) = D := by funext v; simp [φ, XD]
  rw [hφN, hφH, hφD] at hres
  exact hres

theorem clearedEvalPow_one_of_deg0 {A : Type*} [CommRing A] [Algebra K A]
    {G : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4} (hG : G.degreeOf v₀ = 0)
    (N D : Vertex 4 → A) :
    clearedEvalPow 1 G N D =
      D v₀ * clearedEvalPow 1 G (update N v₀ 0) (update D v₀ 1) := by
  unfold clearedEvalPow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s v₀ = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v₀ hs).trans_eq hG)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hrest :
      ∏ v ∈ Finset.univ.erase v₀, N v ^ s v * D v ^ (1 - s v) =
        ∏ v ∈ Finset.univ.erase v₀,
          update N v₀ 0 v ^ s v * update D v₀ 1 v ^ (1 - s v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    rw [update_of_ne hne, update_of_ne hne]
  rw [hrest, hs0]
  simp only [pow_zero, Nat.sub_zero, pow_one, one_mul, update_self]
  ring

theorem clearedEvalPow_one_X_mul_of_deg0 {A : Type*} [CommRing A] [Algebra K A]
    {G : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4} (hG : G.degreeOf v₀ = 0)
    (N D : Vertex 4 → A) :
    clearedEvalPow 1 (X v₀ * G) N D =
      N v₀ * clearedEvalPow 1 G (update N v₀ 0) (update D v₀ 1) := by
  classical
  have hsupp : (X v₀ * G).support = G.support.image (fun s : Vertex 4 →₀ ℕ ↦ s + Finsupp.single v₀ 1) := by
    ext m
    simp only [mem_support_iff, Finset.mem_image, mul_comm (X v₀) G, coeff_mul_X']
    constructor
    · intro hne
      by_cases hv : v₀ ∈ m.support
      · rw [ite_eq_left hv] at hne
        refine ⟨m - Finsupp.single v₀ 1, hne, ?_⟩
        ext w
        by_cases hw : w = v₀
        · subst hw
          have hpos : 1 ≤ m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw]
      · rw [ite_eq_right hv] at hne; exact absurd rfl hne
    · rintro ⟨s, hs, rfl⟩
      have hv : v₀ ∈ (s + Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      rw [ite_eq_left hv, add_tsub_cancel_right]
      exact hs
  unfold clearedEvalPow
  rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s v₀ = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v₀ hs).trans_eq hG)
  have hcoeff : (X v₀ * G).coeff (s + Finsupp.single v₀ 1) = G.coeff s := by
    rw [mul_comm, coeff_mul_X']
    have hv : v₀ ∈ (s + Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    rw [ite_eq_left hv, add_tsub_cancel_right]
  rw [hcoeff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hrest :
      ∏ v ∈ Finset.univ.erase v₀,
          N v ^ (s + Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ) v *
            D v ^ (1 - (s + Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ) v) =
        ∏ v ∈ Finset.univ.erase v₀,
          update N v₀ 0 v ^ s v * update D v₀ 1 v ^ (1 - s v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    rw [update_of_ne hne, update_of_ne hne, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  have hv1 : (s + Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ) v₀ = 1 := by
    simp [Finsupp.add_apply, hs0]
  rw [hrest, hv1, hs0]
  simp only [pow_zero, Nat.sub_self, Nat.sub_zero, pow_one, mul_one, one_mul, update_self]
  ring

theorem clearedEvalPow_one_eq_kill_add_pderiv {A : Type*} [CommRing A] [Algebra K A]
    {F : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4} (hF : F.degreeOf v₀ ≤ 1)
    (N D : Vertex 4 → A) :
    clearedEvalPow 1 F N D =
      D v₀ * clearedEvalPow 1 (killVarBT v₀ F) (update N v₀ 0) (update D v₀ 1) +
      N v₀ * clearedEvalPow 1 (pderiv v₀ F) (update N v₀ 0) (update D v₀ 1) := by
  conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv hF]
  rw [clearedEvalPow_add,
    clearedEvalPow_one_of_deg0 (degreeOf_killVarBT_self v₀ F),
    clearedEvalPow_one_X_mul_of_deg0 (degreeOf_pderiv_self_eq_zero_bt hF)]

theorem clearedEvalPow_split_var {A : Type*} [CommRing A] [Algebra K A]
    {F : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4} (hF : F.degreeOf v₀ ≤ 1)
    (N D : Vertex 4 → A) (U V N₀ D₀ : A)
    (hN : N v₀ = U * N₀ + V) (hD : D v₀ = U * D₀) :
    clearedEvalPow 1 F N D =
      U * clearedEvalPow 1 F (update N v₀ N₀) (update D v₀ D₀) +
      V * clearedEvalPow 1 (pderiv v₀ F) (update N v₀ 0) (update D v₀ 1) := by
  rw [clearedEvalPow_one_eq_kill_add_pderiv hF N D,
    clearedEvalPow_one_eq_kill_add_pderiv hF (update N v₀ N₀) (update D v₀ D₀),
    update_self, update_self, update_idem, update_idem, hN, hD]
  ring

theorem clearedEvalPow_wronskian [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P_A P_B : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4}
    (hA : IsMultiAffine P_A) (hB : IsMultiAffine P_B) (N₀ D₀ : Vertex 4 → A) :
    clearedEvalPow 1 P_B N₀ D₀ *
        clearedEvalPow 1 (pderiv v₀ P_A) (update N₀ v₀ 0) (update D₀ v₀ 1) -
      clearedEvalPow 1 (pderiv v₀ P_B) (update N₀ v₀ 0) (update D₀ v₀ 1) *
        clearedEvalPow 1 P_A N₀ D₀ =
      D₀ v₀ * clearedEvalPow 2
        (killVarBT v₀ P_B * pderiv v₀ P_A - killVarBT v₀ P_A * pderiv v₀ P_B)
        (update N₀ v₀ 0) (update D₀ v₀ 1) := by
  have hkB : ∀ v, (killVarBT v₀ P_B).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_killVarBT_le v₀ v P_B).trans (hB v)
  have hkA : ∀ v, (killVarBT v₀ P_A).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_killVarBT_le v₀ v P_A).trans (hA v)
  have hpB : ∀ v, (pderiv v₀ P_B).degreeOf v ≤ 1 := fun v ↦
    (pderiv_degreeOf_le_bt v₀ v P_B).trans (hB v)
  have hpA : ∀ v, (pderiv v₀ P_A).degreeOf v ≤ 1 := fun v ↦
    (pderiv_degreeOf_le_bt v₀ v P_A).trans (hA v)
  rw [clearedEvalPow_one_eq_kill_add_pderiv (hB v₀) N₀ D₀,
    clearedEvalPow_one_eq_kill_add_pderiv (hA v₀) N₀ D₀,
    clearedEvalPow_sub, clearedEvalPow_mul 1 1 hkB hpA, clearedEvalPow_mul 1 1 hkA hpB]
  ring

private theorem poly_coeff_zero_prod {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]

private theorem poly_coeff_zero_pow {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (p ^ n).coeff 0 = (p.coeff 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.mul_coeff_zero, ih]

/-- **Universal Cleared-Taylor Order Lemma:** over any commutative `K`-algebra `R`, if `F` has
per-variable degree `≤ M` and `shiftPolyBT base F` vanishes to order `< k`, and `(N, D)` satisfy
`(D v).coeff 0 = d₀ v`, `(N v - base v * D v).coeff 0 = 0`, and
`(N v - base v * D v).coeff 1 = d₀ v * J v`, then `clearedEvalPow M F N D ∈ Polynomial R`
vanishes for all `ε`-degrees `< k` and its `ε^k` coefficient equals
`(∏ v, d₀ v ^ M) * eval J (homogPartBT k (shiftPolyBT base F))`. -/
theorem clearedEvalPow_taylor_coeff [Infinite K] {R : Type*} [CommRing R] [Algebra K R]
    (M k : ℕ) (base J : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K}
    (hF : ∀ v : Vertex 4, F.degreeOf v ≤ M)
    (hvan : ∀ j < k, homogPartBT j (shiftPolyBT base F) = 0)
    (N D : Vertex 4 → Polynomial R) (d₀ : Vertex 4 → R)
    (hD0 : ∀ v : Vertex 4, (D v).coeff 0 = d₀ v)
    (hH0 : ∀ v : Vertex 4, (N v - Polynomial.C (algebraMap K R (base v)) * D v).coeff 0 = 0)
    (hH1 : ∀ v : Vertex 4,
      (N v - Polynomial.C (algebraMap K R (base v)) * D v).coeff 1 =
        d₀ v * algebraMap K R (J v)) :
    (∀ n < k, (clearedEvalPow M F N D).coeff n = 0) ∧
    (clearedEvalPow M F N D).coeff k =
      (∏ v : Vertex 4, d₀ v ^ M) *
        algebraMap K R (eval J (homogPartBT k (shiftPolyBT base F))) := by
  let G := shiftPolyBT base F
  have hGdeg : ∀ v : Vertex 4, G.degreeOf v ≤ M := fun v ↦
    (degreeOf_shiftPolyBT_le base v F).trans (hF v)
  let H : Vertex 4 → Polynomial R :=
    fun v ↦ N v - Polynomial.C (algebraMap K R (base v)) * D v
  have hshift : clearedEvalPow M F N D = clearedEvalPow M G H D := by
    simpa [G, H, Polynomial.algebraMap_eq] using clearedEvalPow_shift M base hF N D
  have hH_divX (v : Vertex 4) : H v = Polynomial.X * (H v).divX := by
    have h1 := Polynomial.X_mul_divX_add (H v)
    rw [hH0 v, map_zero, add_zero] at h1
    exact h1.symm
  have hH'_0 (v : Vertex 4) : ((H v).divX).coeff 0 = d₀ v * algebraMap K R (J v) := by
    rw [Polynomial.coeff_divX, zero_add]
    exact hH1 v
  have hterm_eq (s : Vertex 4 →₀ ℕ) :
      ∏ v : Vertex 4, H v ^ s v * D v ^ (M - s v) =
        Polynomial.X ^ (s.sum fun _ e ↦ e) *
          ∏ v : Vertex 4, ((H v).divX) ^ s v * D v ^ (M - s v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    conv_lhs => rw [hH_divX v]
    rw [mul_pow, mul_assoc]
  have hdeg_ge (s : Vertex 4 →₀ ℕ) (hs : s ∈ G.support) : k ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s)
      (hvan (s.sum fun _ e ↦ e) (by omega))
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0
    exact mem_support_iff.mp hs h0
  rw [hshift]
  constructor
  · intro n hn
    unfold clearedEvalPow
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hterm_eq s, IsScalarTower.algebraMap_apply K R (Polynomial R), Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_right (by have := hdeg_ge s hs; omega), mul_zero]
  · unfold clearedEvalPow
    rw [Polynomial.finsetSum_coeff]
    have hterm_k (s : Vertex 4 →₀ ℕ) (hs : s ∈ G.support) :
        (algebraMap K (Polynomial R) (G.coeff s) *
          ∏ v : Vertex 4, H v ^ s v * D v ^ (M - s v)).coeff k =
        if s.sum (fun _ e ↦ e) = k then
          (∏ v : Vertex 4, d₀ v ^ M) *
            algebraMap K R (G.coeff s * ∏ v : Vertex 4, J v ^ s v)
        else 0 := by
      rw [hterm_eq s, IsScalarTower.algebraMap_apply K R (Polynomial R), Polynomial.algebraMap_eq,
        Polynomial.coeff_C_mul]
      have hge := hdeg_ge s hs
      by_cases hsk : s.sum (fun _ e ↦ e) = k
      · rw [ite_eq_left hsk, hsk]
        have hmul_k : (Polynomial.X ^ k * ∏ v : Vertex 4, (H v).divX ^ s v * D v ^ (M - s v)).coeff k =
            (∏ v : Vertex 4, (H v).divX ^ s v * D v ^ (M - s v)).coeff 0 := by
          simpa [zero_add] using Polynomial.coeff_X_pow_mul (∏ v : Vertex 4, (H v).divX ^ s v * D v ^ (M - s v)) k 0
        rw [hmul_k, poly_coeff_zero_prod]
        have hprod0 :
            ∏ v : Vertex 4, (((H v).divX) ^ s v * D v ^ (M - s v)).coeff 0 =
              (∏ v : Vertex 4, d₀ v ^ M) * algebraMap K R (∏ v : Vertex 4, J v ^ s v) := by
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [Polynomial.mul_coeff_zero, poly_coeff_zero_pow, poly_coeff_zero_pow,
            hH'_0 v, hD0 v, mul_pow, map_pow]
          have hle : s v ≤ M := (monomial_le_degreeOf v hs).trans (hGdeg v)
          calc (d₀ v ^ s v * algebraMap K R (J v) ^ s v) * d₀ v ^ (M - s v)
              = (d₀ v ^ s v * d₀ v ^ (M - s v)) * algebraMap K R (J v) ^ s v := by ring
            _ = d₀ v ^ (s v + (M - s v)) * algebraMap K R (J v) ^ s v := by rw [pow_add]
            _ = d₀ v ^ M * algebraMap K R (J v) ^ s v := by rw [Nat.add_sub_cancel' hle]
        rw [hprod0, map_mul]
        ring
      · rw [ite_eq_right hsk, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
    rw [Finset.sum_congr rfl hterm_k]
    rw [eval_eq', map_sum, Finset.mul_sum]
    have hsupp_sub : (homogPartBT k G).support ⊆ G.support := by
      intro s hs
      have hne := mem_support_iff.mp hs
      rw [coeff_homogPartBT] at hne
      split_ifs at hne with hsk
      · exact mem_support_iff.mpr hne
      · exact absurd rfl hne
    rw [← Finset.sum_subset hsupp_sub (fun s hs hnot ↦ by
      by_cases hsk : s.sum (fun _ e ↦ e) = k
      · exfalso; apply hnot
        rw [mem_support_iff, coeff_homogPartBT, ite_eq_left hsk]
        exact mem_support_iff.mp hs
      · rw [ite_eq_right hsk])]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s.sum (fun _ e ↦ e) = k := by
      have hne := mem_support_iff.mp hs
      rw [coeff_homogPartBT] at hne
      by_contra hnot
      rw [ite_eq_right hnot] at hne; exact hne rfl
    rw [ite_eq_left hsk, coeff_homogPartBT, ite_eq_left hsk]

/-! ### Section 2: Slot Wronskian Nonvanishing & Vanishing-Order Helpers -/

/-- The slot-`v₀` Wronskian `Δ_{v₀}(R) = B₀ a₁ - A₀ b₁` of the top-solve pair `(∂_{top} R, R|_{top=0})`. -/
def wronskianSlot (R : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4) : MvPolynomial (Vertex 4) K :=
  killVarBT v₀ (killVarBT top4V R) * pderiv v₀ (pderiv top4V R) -
    killVarBT v₀ (pderiv top4V R) * pderiv v₀ (killVarBT top4V R)

theorem wronskianSlot_deg_le_two {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (v₀ v : Vertex 4) : (wronskianSlot R v₀).degreeOf v ≤ 2 := by
  have hk (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (killVarBT u Q).degreeOf v ≤ 1 := (degreeOf_killVarBT_le u v Q).trans hQ
  have hp (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (pderiv u Q).degreeOf v ≤ 1 := (pderiv_degreeOf_le_bt u v Q).trans hQ
  unfold wronskianSlot
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add (hk _ (hk _ (hMA v) _) _) (hp _ (hp _ (hMA v) _) _))
  · exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add (hk _ (hp _ (hMA v) _) _) (hp _ (hk _ (hMA v) _) _))

theorem wronskianSlot_deg_v0_top {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (v₀ : Vertex 4) :
    (wronskianSlot R v₀).degreeOf v₀ = 0 ∧ (wronskianSlot R v₀).degreeOf top4V = 0 := by
  have hk_top : (killVarBT top4V R).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V R
  have hp_top : (pderiv top4V R).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hk_v0_1 : (killVarBT v₀ (killVarBT top4V R)).degreeOf v₀ = 0 := degreeOf_killVarBT_self v₀ _
  have hk_v0_2 : (killVarBT v₀ (pderiv top4V R)).degreeOf v₀ = 0 := degreeOf_killVarBT_self v₀ _
  have hp_v0_1 : (pderiv v₀ (pderiv top4V R)).degreeOf v₀ = 0 :=
    degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V v₀ R).trans (hMA v₀))
  have hp_v0_2 : (pderiv v₀ (killVarBT top4V R)).degreeOf v₀ = 0 :=
    degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V v₀ R).trans (hMA v₀))
  constructor
  · unfold wronskianSlot
    exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le v₀ _ _).trans (max_le
      ((degreeOf_mul_le v₀ _ _).trans (by omega))
      ((degreeOf_mul_le v₀ _ _).trans (by omega))))
  · unfold wronskianSlot
    have h1 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le v₀ top4V _).trans_eq hk_top)
    have h2 := Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v₀ top4V _).trans_eq hp_top)
    have h3 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le v₀ top4V _).trans_eq hp_top)
    have h4 := Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v₀ top4V _).trans_eq hk_top)
    exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le
      ((degreeOf_mul_le top4V _ _).trans (by omega))
      ((degreeOf_mul_le top4V _ _).trans (by omega))))

theorem pderiv_ne_zero_of_fullSupport {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hFS : FullSupport R) (v : Vertex 4) : pderiv v R ≠ 0 := by
  intro h0
  have hne : R.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (hFS v)
  have hsplit := eq_killVarBT_add_X_mul_pderiv (hMA v)
  rw [h0, mul_zero, add_zero] at hsplit
  rw [hsplit, degreeOf_killVarBT_self] at hne
  exact hne rfl

private theorem degreeOf_le_of_dvd_clean [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P Q : MvPolynomial σ K} (hQ : Q ≠ 0) (hdvd : P ∣ Q) (v : σ) :
    P.degreeOf v ≤ Q.degreeOf v := by
  classical
  rcases hdvd with ⟨C, rfl⟩
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have hC : C ≠ 0 := right_ne_zero_of_mul hQ
  let dP := P.degreeOf v
  let lcP : MvPolynomial σ K :=
    ∑ s ∈ P.support.filter (fun s ↦ s v = dP), monomial (s - Finsupp.single v dP) (P.coeff s)
  let dC := C.degreeOf v
  let lcC : MvPolynomial σ K :=
    ∑ s ∈ C.support.filter (fun s ↦ s v = dC), monomial (s - Finsupp.single v dC) (C.coeff s)
  have hlcP_ne : lcP ≠ 0 := by
    have hne_s : ∃ s ∈ P.support, s v = dP := by
      have hnon : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
      obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image P.support (fun s ↦ s v) hnon
      refine ⟨s, hs, le_antisymm (monomial_le_degreeOf v hs) ?_⟩
      rw [show dP = P.degreeOf v from rfl, degreeOf_eq_sup]
      exact Finset.sup_le fun t ht ↦ hmax t ht
    rcases hne_s with ⟨s₀, hs₀, hsv₀⟩
    intro h0
    have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff (s₀ - Finsupp.single v dP)) h0
    dsimp only [lcP] at hc
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    simp_rw [coeff_monomial] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · rw [ite_eq_left rfl] at hc; exact mem_support_iff.mp hs₀ hc
    · intro s hs hne
      have hsv : s v = dP := (Finset.mem_filter.mp hs).2
      apply ite_eq_right
      intro heq
      apply hne
      ext w
      by_cases hw : w = v
      · subst hw; omega
      · have := congrArg (fun f : σ →₀ ℕ ↦ f w) heq
        simpa [Finsupp.tsub_apply, Finsupp.single_apply, hw, Ne.symm hw] using this
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hsv₀⟩) hnot
  have hlcC_ne : lcC ≠ 0 := by
    have hne_s : ∃ s ∈ C.support, s v = dC := by
      have hnon : C.support.Nonempty := MvPolynomial.support_nonempty.mpr hC
      obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image C.support (fun s ↦ s v) hnon
      refine ⟨s, hs, le_antisymm (monomial_le_degreeOf v hs) ?_⟩
      rw [show dC = C.degreeOf v from rfl, degreeOf_eq_sup]
      exact Finset.sup_le fun t ht ↦ hmax t ht
    rcases hne_s with ⟨s₀, hs₀, hsv₀⟩
    intro h0
    have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff (s₀ - Finsupp.single v dC)) h0
    dsimp only [lcC] at hc
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    simp_rw [coeff_monomial] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · rw [ite_eq_left rfl] at hc; exact mem_support_iff.mp hs₀ hc
    · intro s hs hne
      have hsv : s v = dC := (Finset.mem_filter.mp hs).2
      apply ite_eq_right
      intro heq
      apply hne
      ext w
      by_cases hw : w = v
      · subst hw; omega
      · have := congrArg (fun f : σ →₀ ℕ ↦ f w) heq
        simpa [Finsupp.tsub_apply, Finsupp.single_apply, hw, Ne.symm hw] using this
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hsv₀⟩) hnot
  have hprod_ne : lcP * lcC ≠ 0 := mul_ne_zero hlcP_ne hlcC_ne
  have hex : ∃ a : σ → K, eval a (lcP * lcC) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod_ne (MvPolynomial.funext fun a ↦ by rw [map_zero]; exact hall a)
  rcases hex with ⟨a, ha⟩
  rw [map_mul] at ha
  have haP : eval a lcP ≠ 0 := left_ne_zero_of_mul ha
  have haC : eval a lcC ≠ 0 := right_ne_zero_of_mul ha
  let ev (F : MvPolynomial σ K) : Polynomial K :=
    aeval (fun w : σ ↦ if w = v then Polynomial.X else Polynomial.C (a w)) F
  have hev_coeff (F : MvPolynomial σ K) (n : ℕ) :
      (ev F).coeff n =
        eval a (∑ s ∈ F.support.filter (fun s ↦ s v = n),
          monomial (s - Finsupp.single v n) (F.coeff s)) := by
    dsimp only [ev]
    conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [map_sum]
    have hterm (s : σ →₀ ℕ) :
        (aeval (fun w : σ ↦ if w = v then (Polynomial.X : Polynomial K) else Polynomial.C (a w))
            (monomial s (F.coeff s))).coeff n =
          if s v = n then
            eval a (monomial (s - Finsupp.single v n) (F.coeff s))
          else 0 := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
      have hprod_eq :
          s.prod (fun w k ↦ (if w = v then (Polynomial.X : Polynomial K) else Polynomial.C (a w)) ^ k) =
            Polynomial.C (∏ w ∈ s.support.erase v, a w ^ s w) * Polynomial.X ^ s v := by
        rw [Finsupp.prod]
        by_cases hv : v ∈ s.support
        · rw [← Finset.mul_prod_erase s.support _ hv, ite_eq_left rfl, mul_comm]
          congr 1
          rw [map_prod]
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hne : w ≠ v := (Finset.mem_erase.mp hw).1
          rw [ite_eq_right hne, map_pow]
        · have hv0 : s v = 0 := Finsupp.notMem_support_iff.mp hv
          rw [hv0, pow_zero, mul_one, Finset.erase_eq_of_notMem hv, map_prod]
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
          rw [ite_eq_right hne, map_pow]
      rw [hprod_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsn : s v = n
      · rw [ite_eq_left hsn.symm, ite_eq_left hsn, mul_one, eval_monomial]
        congr 1
        rw [Finsupp.prod]
        have hsupp_sub : (s - Finsupp.single v n : σ →₀ ℕ).support = s.support.erase v := by
          ext w
          simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
          by_cases hw : w = v
          · subst hw; simp [hsn]
          · simp [hw, Finsupp.single_apply, Ne.symm hw]
        rw [hsupp_sub]
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hne : w ≠ v := (Finset.mem_erase.mp hw).1
        simp [Finsupp.tsub_apply, Finsupp.single_apply, hne, Ne.symm hne]
      · rw [ite_eq_right (Ne.symm hsn), ite_eq_right hsn, mul_zero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
  have hdeg_le (F : MvPolynomial σ K) : (ev F).natDegree ≤ F.degreeOf v := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [hev_coeff]
    have hempty : F.support.filter (fun s ↦ s v = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hsn
      have hle := monomial_le_degreeOf v hs
      omega
    rw [hempty, Finset.sum_empty, map_zero]
  have hdegP : (ev P).natDegree = dP := by
    apply le_antisymm (hdeg_le P)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hev_coeff]; exact haP
  have hdegC : (ev C).natDegree = dC := by
    apply le_antisymm (hdeg_le C)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hev_coeff]; exact haC
  have hevP_ne : ev P ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff dP) h0
    rw [hev_coeff, Polynomial.coeff_zero] at this; exact haP this
  have hevC_ne : ev C ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff dC) h0
    rw [hev_coeff, Polynomial.coeff_zero] at this; exact haC this
  have hmul_deg : (ev (P * C)).natDegree = dP + dC := by
    rw [show ev (P * C) = ev P * ev C from map_mul _ P C,
      Polynomial.natDegree_mul hevP_ne hevC_ne, hdegP, hdegC]
  have hle_PC := hdeg_le (P * C)
  omega

/-- **Slot Wronskian Nonvanishing:** for any multiaffine irreducible full-support `R : K[Vertex 4]`
over an infinite field `K` and any `v₀ ≠ top4V`, `wronskianSlot R v₀ ≠ 0`. -/
theorem wronskianSlot_ne_zero [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hIrr : Irreducible R) (hFS : FullSupport R)
    {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V) :
    wronskianSlot R v₀ ≠ 0 := by
  intro h0
  let A_up := pderiv top4V R
  let B_up := killVarBT top4V R
  let a₁ := pderiv v₀ A_up
  let a₀ := killVarBT v₀ A_up
  let b₁ := pderiv v₀ B_up
  let b₀ := killVarBT v₀ B_up
  have hW : b₀ * a₁ = a₀ * b₁ := sub_eq_zero.mp h0
  have hA_ne : A_up ≠ 0 := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  have hpv₀_ne : pderiv v₀ R ≠ 0 := pderiv_ne_zero_of_fullSupport hMA hFS v₀
  have hA_split : A_up = a₀ + X v₀ * a₁ :=
    eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt top4V v₀ R).trans (hMA v₀))
  have hB_split : B_up = b₀ + X v₀ * b₁ :=
    eq_killVarBT_add_X_mul_pderiv ((degreeOf_killVarBT_le top4V v₀ R).trans (hMA v₀))
  have hR_split : R = B_up + X top4V * A_up := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hpv₀_split : pderiv v₀ R = b₁ + X top4V * a₁ := by
    conv_lhs => rw [hR_split]
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (Ne.symm hv₀),
      smul_zero, add_zero, smul_eq_mul]
  by_cases ha₁ : a₁ = 0
  · have hb₁_ne : b₁ ≠ 0 := by
      intro hb₁
      rw [ha₁, hb₁, mul_zero, add_zero] at hpv₀_split
      exact hpv₀_ne hpv₀_split
    rw [ha₁, mul_zero] at hW
    have ha₀ : a₀ = 0 := (mul_eq_zero.mp hW.symm).resolve_right hb₁_ne
    rw [ha₀, ha₁, mul_zero, add_zero] at hA_split
    exact hA_ne hA_split
  · have hfac : a₁ * R = A_up * pderiv v₀ R := by
      rw [hpv₀_split, hR_split, hA_split, hB_split]
      linear_combination hW
    have hprime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
    have hdvd : R ∣ A_up * pderiv v₀ R := ⟨a₁, by rw [← hfac, mul_comm]⟩
    rcases hprime.dvd_or_dvd hdvd with hR_A | hR_pv
    · have hle := degreeOf_le_of_dvd_clean hA_ne hR_A top4V
      have htop0 : A_up.degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have hne0 : R.degreeOf top4V ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V)
      omega
    · have hle := degreeOf_le_of_dvd_clean hpv₀_ne hR_pv v₀
      have hv0 : (pderiv v₀ R).degreeOf v₀ = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA v₀)
      have hne0 : R.degreeOf v₀ ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (hFS v₀)
      omega

/-- Minimal homogeneous vanishing order of `F ≠ 0` at `base : Vertex 4 → K`. -/
def minOrderAt (base : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K} (hF : F ≠ 0) : ℕ :=
  open Classical in Nat.find (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero base hF))

theorem minOrderAt_spec (base : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K} (hF : F ≠ 0) :
    homogPartBT (minOrderAt base hF) (shiftPolyBT base F) ≠ 0 := by
  classical exact Nat.find_spec (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero base hF))

theorem homogPartBT_lt_minOrderAt_eq_zero (base : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : F ≠ 0) {j : ℕ} (hj : j < minOrderAt base hF) :
    homogPartBT j (shiftPolyBT base F) = 0 := by
  classical exact Classical.not_not.mp (Nat.find_min (exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero base hF)) hj)

theorem shiftPolyBT_pderiv {σ : Type*} [DecidableEq σ] (base : σ → K) (v : σ)
    (F : MvPolynomial σ K) :
    shiftPolyBT base (pderiv v F) = pderiv v (shiftPolyBT base F) := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
      map_add, map_mul, pderiv_C, add_zero, ih]
    by_cases hw : w = v
    · subst hw; simp [pderiv_X_self]
    · simp [pderiv_X, hw, Ne.symm hw]

theorem homogPartBT_pderiv_eq {σ : Type*} [DecidableEq σ] (d : ℕ) (v : σ)
    (G : MvPolynomial σ K) :
    homogPartBT d (pderiv v G) = pderiv v (homogPartBT (d + 1) G) := by
  ext m
  rw [coeff_homogPartBT, coeff_pderiv, coeff_pderiv, coeff_homogPartBT]
  have hsum : (m + Finsupp.single v 1 : σ →₀ ℕ).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  rw [hsum]
  by_cases hmd : m.sum (fun _ e ↦ e) = d
  · rw [ite_eq_left hmd, ite_eq_left (by omega)]
  · rw [ite_eq_right hmd, ite_eq_right (by omega), zero_mul]

theorem homogPartBT_shiftPolyBT_pderiv_lt_zero (base : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : F ≠ 0) (v : Vertex 4)
    {j : ℕ} (hj : j + 1 < minOrderAt base hF) :
    homogPartBT j (shiftPolyBT base (pderiv v F)) = 0 := by
  rw [shiftPolyBT_pderiv, homogPartBT_pderiv_eq,
    homogPartBT_lt_minOrderAt_eq_zero base hF hj, map_zero]

/-! ### Section 3: Zero-Equation 5-Cube Curve in `(K[T])[ε]` & Exact Cleared-Cross Identities -/

private theorem eval_layerPoly_embedMid_spa (R : MvPolynomial (Vertex 4) K)
    (m₀ : Fin 3 → K) (a b : K) :
    eval m₀ (eval₂ C (embedMid a b) (layerPoly R)) =
      eval (fun v : Vertex 4 ↦ (![a, m₀ 0, m₀ 1, m₀ 2, b] : Fin 5 → K) (weightFin5 v)) R := by
  unfold layerPoly
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, rename_X, eval₂_mul, eval₂_X, eval_X, ih]
    congr 1
    generalize weightFin5 v = k
    fin_cases k <;> simp [embedMid]

private theorem eval_midProf_botTop_all {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (m₀ : Fin 3 → K) :
    eval (midProf m₀) (botTopC11 R) = eval m₀ (allDegAlpha R) ∧
    eval (midProf m₀) (botTopC10 R) = eval m₀ (allDegBeta R) ∧
    eval (midProf m₀) (botTopC01 R) = eval m₀ (allDegGamma R) ∧
    eval (midProf m₀) (botTopC00 R) = eval m₀ (allDegDelta R) := by
  have hR_exp : R = botTopC00 R + X bot4V * botTopC10 R +
      X top4V * (botTopC01 R + X bot4V * botTopC11 R) := by
    conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (hMA top4V)]
    rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA]
  have hev_ab (a b : K) :
      eval (fun v : Vertex 4 ↦ (![a, m₀ 0, m₀ 1, m₀ 2, b] : Fin 5 → K) (weightFin5 v)) R =
        eval (midProf m₀) (botTopC00 R) + a * eval (midProf m₀) (botTopC10 R) +
        b * (eval (midProf m₀) (botTopC01 R) + a * eval (midProf m₀) (botTopC11 R)) := by
    let f : Vertex 4 → K := fun v ↦ (![a, m₀ 0, m₀ 1, m₀ 2, b] : Fin 5 → K) (weightFin5 v)
    have hdeg_eq (Q : MvPolynomial (Vertex 4) K) (hb : Q.degreeOf bot4V = 0)
        (ht : Q.degreeOf top4V = 0) : eval f Q = eval (midProf m₀) Q := by
      have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
        (f := f) (g := update f bot4V (midProf m₀ bot4V)) (fun v hv ↦ by rw [update_of_ne hv])
      have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
        (f := update f bot4V (midProf m₀ bot4V)) (g := midProf m₀)
        (fun v hv ↦ by
          by_cases hvb : v = bot4V
          · subst hvb; simp
          · rw [update_of_ne hvb]
            dsimp only [f, midProf]
            have hle := Cube.CountingCompletion.weight_le v
            have hw0 : Cube.weight v ≠ 0 := fun h0 ↦
              hvb ((by decide : ∀ w : Vertex 4, Cube.weight w = 0 → w = bot4V) v h0)
            have hw4 : Cube.weight v ≠ 4 := fun h4 ↦
              hv ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
            have hc : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
            rcases hc with h | h | h
            · have hw5 : weightFin5 v = 1 := Fin.ext h; simp [hw5]
            · have hw5 : weightFin5 v = 2 := Fin.ext h; simp [hw5]
            · have hw5 : weightFin5 v = 3 := Fin.ext h; simp [hw5])
      exact h1.trans h2
    have h11 := botTopC11_deg_bot_top hMA
    have h10 := botTopC10_deg_bot_top hMA
    have h01 := botTopC01_deg_bot_top hMA
    have h00 := botTopC00_deg_bot_top R
    have hfb : f bot4V = a := by
      have : weightFin5 bot4V = 0 := by decide
      simp [f, this]
    have hft : f top4V = b := by
      have : weightFin5 top4V = 4 := by decide
      simp [f, this]
    change eval f R = _
    conv_lhs => rw [hR_exp]
    simp only [map_add, map_mul, eval_X, hfb, hft,
      hdeg_eq _ h11.1 h11.2, hdeg_eq _ h10.1 h10.2,
      hdeg_eq _ h01.1 h01.2, hdeg_eq _ h00.1 h00.2]
  have h00 : eval m₀ (allDegDelta R) = eval (midProf m₀) (botTopC00 R) := by
    rw [allDegDelta, eval_layerPoly_embedMid_spa, hev_ab]; ring
  have h10 : eval m₀ (allDegBeta R) = eval (midProf m₀) (botTopC10 R) := by
    rw [allDegBeta, map_sub, eval_layerPoly_embedMid_spa, hev_ab, h00]; ring
  have h01 : eval m₀ (allDegGamma R) = eval (midProf m₀) (botTopC01 R) := by
    rw [allDegGamma, map_sub, eval_layerPoly_embedMid_spa, hev_ab, h00]; ring
  have h11 : eval m₀ (allDegAlpha R) = eval (midProf m₀) (botTopC11 R) := by
    rw [allDegAlpha, map_add, map_sub, map_sub, eval_layerPoly_embedMid_spa,
      eval_layerPoly_embedMid_spa, eval_layerPoly_embedMid_spa,
      hev_ab, hev_ab, hev_ab, h00]; ring
  exact ⟨h11.symm, h10.symm, h01.symm, h00.symm⟩

/-- Restriction of a 5-cube direction `u : Vertex 5 → K` to the middle 14 vertices of lower face `m`. -/
def lowVec (m : Fin 5) (u : Vertex 5 → K) (v : Vertex 4) : K :=
  if v = bot4V ∨ v = top4V then 0 else u (Fin.insertNth m false v)

/-- Univariate Taylor polynomial `F(base + ε y) ∈ K[ε]`. -/
def shiftEvalPoly (base y : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) : Polynomial K :=
  aeval (fun v : Vertex 4 ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) F

theorem eval_shiftEvalPoly (base y : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) (ε : K) :
    (shiftEvalPoly base y F).eval ε = eval (fun v ↦ ε * y v + base v) F := by
  unfold shiftEvalPoly
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, ih]
    ring

theorem shiftEvalPoly_eq_shift (base y : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    shiftEvalPoly base y F =
      aeval (fun v : Vertex 4 ↦ Polynomial.C (y v) * Polynomial.X) (shiftPolyBT base F) := by
  unfold shiftEvalPoly shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, eval₂_mul, eval₂_X, map_add, aeval_X, aeval_C, Polynomial.algebraMap_eq, ih]
    rw [add_comm (Polynomial.C (base v))]

theorem coeff_shiftEvalPoly (base y : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) (d : ℕ) :
    (shiftEvalPoly base y F).coeff d = eval y (homogPartBT d (shiftPolyBT base F)) := by
  classical
  rw [shiftEvalPoly_eq_shift]
  set G := shiftPolyBT base F
  conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hterm (s : Vertex 4 →₀ ℕ) :
      (aeval (fun v : Vertex 4 ↦ Polynomial.C (y v) * Polynomial.X) (monomial s (G.coeff s))).coeff d =
        if s.sum (fun _ e ↦ e) = d then G.coeff s * s.prod (fun v k ↦ y v ^ k) else 0 := by
    rw [aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    have hprod :
        s.prod (fun v k ↦ (Polynomial.C (y v) * Polynomial.X) ^ k) =
          Polynomial.C (s.prod fun v k ↦ y v ^ k) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
      simp only [Finsupp.prod, Finsupp.sum]
      rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ by rw [mul_pow, map_pow]
    rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hsd : s.sum (fun _ e ↦ e) = d
    · rw [ite_eq_left hsd.symm, ite_eq_left hsd, mul_one]
    · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [eval_eq']
  have hsub : (homogPartBT d G).support ⊆ G.support := by
    intro s hs
    have hne := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hne
    split_ifs at hne with hsd
    · exact mem_support_iff.mpr hne
    · exact absurd rfl hne
  rw [← Finset.sum_subset hsub (fun s hs hnot ↦ by
    by_cases hsd : s.sum (fun _ e ↦ e) = d
    · exfalso; apply hnot
      rw [mem_support_iff, coeff_homogPartBT, ite_eq_left hsd]
      exact mem_support_iff.mp hs
    · rw [ite_eq_right hsd])]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := by
    have hne := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hne
    by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
  rw [ite_eq_left hsd, coeff_homogPartBT, ite_eq_left hsd,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Pole linear form on the middle 14 vertices of a 4-cube around `midProf m₀`. -/
def poleForm (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) : MvPolynomial (Vertex 4) K :=
  let α₀ := eval m₀ (allDegAlpha R)
  let x₀ := -eval m₀ (allDegGamma R) / α₀
  C (-α₀⁻¹) * homogPartBT 1 (shiftPolyBT (midProf m₀) (botTopC01 R + C x₀ * botTopC11 R))

/-- Lower-face pole linear functional `poleC R m₀ m u` on lower face `m : Fin 5`. -/
def poleC (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (m : Fin 5) (u : Vertex 5 → K) : K :=
  eval (lowVec m u) (poleForm R m₀)

/-- Off-pole lower-face gradient `∇(-c₁₀/c₁₁)` at `midProf m₀` (`0` at `bot4V, top4V`). -/
def offPoleGrad (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (v : Vertex 4) : K :=
  if v = bot4V ∨ v = top4V then 0
  else
    (-(eval (midProf m₀) (pderiv v (botTopC10 R)) * eval m₀ (allDegAlpha R) -
        eval m₀ (allDegBeta R) * eval (midProf m₀) (pderiv v (botTopC11 R)))) /
      (eval m₀ (allDegAlpha R)) ^ 2

/-- Off-pole upper-face linear tangent map `J_k(u) : Vertex 4 → K` (`k : Fin 5`, `0` at `top4V`). -/
def offPoleMap (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (k : Fin 5)
    (u : Vertex 5 → K) (v : Vertex 4) : K :=
  if Cube.weight v < 3 then u (Fin.insertNth k true v)
  else if Cube.weight v = 3 then
    ∑ w : Vertex 4, offPoleGrad R m₀ w * lowVec (k.succAbove (lagW3Idx v)) u w
  else 0

/-- Polynomial pullback of `P : K[Vertex 4]` along the linear map `offPoleMap R m₀ k`. -/
def offPolePoly (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (k : Fin 5)
    (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
  aeval (fun v : Vertex 4 ↦
    if Cube.weight v < 3 then X (Fin.insertNth k true v)
    else if Cube.weight v = 3 then
      ∑ w : Vertex 4,
        if w = bot4V ∨ w = top4V then 0
        else C (offPoleGrad R m₀ w) * X (Fin.insertNth (k.succAbove (lagW3Idx v)) false w)
    else 0) P

theorem eval_offPolePoly (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (k : Fin 5)
    (P : MvPolynomial (Vertex 4) K) (u : Vertex 5 → K) :
    eval u (offPolePoly R m₀ k P) = eval (offPoleMap R m₀ k u) P := by
  unfold offPolePoly
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih]
    congr 1
    unfold offPoleMap
    split_ifs with h1 h2
    · simp
    · rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold lowVec
      split_ifs <;> simp
    · simp

/-- Polynomial pullback of `poleC R m₀ m` into `MvPolynomial (Vertex 5) K`. -/
def poleCPoly (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (m : Fin 5) :
    MvPolynomial (Vertex 5) K :=
  aeval (fun v : Vertex 4 ↦ if v = bot4V ∨ v = top4V then 0 else X (Fin.insertNth m false v))
    (poleForm R m₀)

theorem eval_poleCPoly (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (m : Fin 5)
    (u : Vertex 5 → K) : eval u (poleCPoly R m₀ m) = poleC R m₀ m u := by
  unfold poleCPoly poleC
  induction poleForm R m₀ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih]
    congr 1
    unfold lowVec
    split_ifs <;> simp

/-- Upper-face layered base profile `layU = (m₀ 0, m₀ 1, m₀ 2, τ₀, 0)` where `τ₀ = -β₀/α₀`. -/
def layUProf (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (v : Vertex 4) : K :=
  let τ₀ := -eval m₀ (allDegBeta R) / eval m₀ (allDegAlpha R)
  (![m₀ 0, m₀ 1, m₀ 2, τ₀, 0] : Fin 5 → K) (weightFin5 v)

private theorem coeff_one_shiftEvalPoly_eq_sum_pderiv (base y : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    (shiftEvalPoly base y F).coeff 1 = ∑ v : Vertex 4, eval base (pderiv v F) * y v := by
  unfold shiftEvalPoly
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      show _ * (Polynomial.C (y v) * Polynomial.X) =
        (_ * Polynomial.C (y v)) * Polynomial.X by ring,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih]
    have hp0 : (aeval (fun w : Vertex 4 ↦ Polynomial.C (base w) + Polynomial.C (y w) * Polynomial.X) p).coeff 0 =
        eval base p := by
      have h := eval_shiftEvalPoly base y p 0
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      simpa [shiftEvalPoly] using h
    rw [hp0]
    have hsum_single :
        ∑ w : Vertex 4, (eval base p * (if v = w then (1 : K) else 0)) * y w =
          eval base p * y v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    rw [Finset.sum_mul, ← hsum_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_add, map_mul, map_mul, eval_X]
    by_cases hvw : v = w
    · subst hvw; simp [Pi.single_eq_same]; ring
    · simp [hvw, Pi.single_eq_of_ne hvw]; ring

/-- Lift a `T`-independent polynomial in `ε` (`Polynomial K`) to `(K[T])[ε]` (`Polynomial (Polynomial K)`). -/
def liftEps (p : Polynomial K) : Polynomial (Polynomial K) :=
  p.map Polynomial.C

private theorem coeff_liftEps (p : Polynomial K) (n : ℕ) :
    (liftEps p).coeff n = Polynomial.C (p.coeff n) :=
  Polynomial.coeff_map Polynomial.C n

private theorem eval_map_evalRingHom_liftEps (p : Polynomial K) (t ε : K) :
    ((liftEps p).map (Polynomial.evalRingHom t)).eval ε = p.eval ε := by
  unfold liftEps
  rw [Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext x; simp
  rw [hcomp, Polynomial.map_id]

/-- Helper: exact `divX^[r]` of `p : Polynomial K` when `∀ j < r, p.coeff j = 0`. -/
def divXPow (r : ℕ) (p : Polynomial K) : Polynomial K :=
  (Polynomial.divX)^[r] p

private theorem X_pow_mul_divXPow (r : ℕ) (p : Polynomial K)
    (hvan : ∀ j < r, p.coeff j = 0) :
    Polynomial.X ^ r * divXPow r p = p := by
  induction r generalizing p with
  | zero => simp [divXPow]
  | succ r ih =>
    have hstep : Polynomial.X ^ (r + 1) * divXPow (r + 1) p =
        Polynomial.X * (Polynomial.X ^ r * divXPow r p.divX) := by
      unfold divXPow; rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    rw [hstep]
    have hvan' : ∀ j < r, p.divX.coeff j = 0 := fun j hj ↦ by
      rw [Polynomial.coeff_divX]; exact hvan (j + 1) (by omega)
    rw [ih p.divX hvan']
    have h0 := Polynomial.X_mul_divX_add p
    rw [hvan 0 (Nat.zero_lt_succ r), map_zero, add_zero] at h0
    exact h0

private theorem coeff_zero_divXPow (r : ℕ) (p : Polynomial K) :
    (divXPow r p).coeff 0 = p.coeff r := by
  induction r generalizing p with
  | zero => simp [divXPow]
  | succ r ih =>
    unfold divXPow
    rw [Function.iterate_succ_apply]
    change (divXPow r p.divX).coeff 0 = p.coeff (r + 1)
    rw [ih p.divX, Polynomial.coeff_divX, add_comm]

/-- Bundle of the zero-equation 5-cube polynomials in `(K[T])[ε]` for fixed `(R, m₀, r, u)`. -/
structure SPACurveData (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) where
  c11P : Fin 5 → Polynomial K
  c10P : Fin 5 → Polynomial K
  c01P : Fin 5 → Polynomial K
  c00P : Fin 5 → Polynomial K
  dTildeP : Fin 5 → Polynomial K
  ATilde : Fin 5 → Polynomial (Polynomial K)
  BTilde : Fin 5 → Polynomial (Polynomial K)

/-- Canonical construction of `SPACurveData R m₀ r u`. -/
def mkSPACurve (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) : SPACurveData R m₀ r u :=
  let α₀ := eval m₀ (allDegAlpha R)
  let x₀ := -eval m₀ (allDegGamma R) / α₀
  let c11 := fun m : Fin 5 ↦ shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC11 R)
  let c10 := fun m : Fin 5 ↦ shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC10 R)
  let c01 := fun m : Fin 5 ↦ shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC01 R)
  let c00 := fun m : Fin 5 ↦ shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC00 R)
  let dP  := fun m : Fin 5 ↦ shiftEvalPoly (midProf m₀) (lowVec m u) (botTopDisc R)
  let gP  := fun m : Fin 5 ↦ (c01 m + Polynomial.C x₀ * c11 m).divX
  let hP  := fun m : Fin 5 ↦ (c00 m + Polynomial.C x₀ * c10 m).divX
  { c11P := c11
    c10P := c10
    c01P := c01
    c00P := c00
    dTildeP := fun m ↦ divXPow r (dP m)
    ATilde := fun m ↦ liftEps (gP m) + Polynomial.C Polynomial.X * liftEps (c11 m)
    BTilde := fun m ↦ liftEps (hP m) + Polynomial.C Polynomial.X * liftEps (c10 m) }

/-- Upper-face full numerator/denominator arrays in `(K[T])[ε]` for upper face `k : Fin 5`. -/
def spaNFull (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) (k : Fin 5) (v : Vertex 4) : Polynomial (Polynomial K) :=
  let S := mkSPACurve R m₀ r u
  if Cube.weight v < 3 then
    Polynomial.C (Polynomial.C (layUProf R m₀ v)) +
      Polynomial.C (Polynomial.C (u (Fin.insertNth k true v))) * Polynomial.X
  else if Cube.weight v = 3 then
    let m := k.succAbove (lagW3Idx v)
    liftEps (S.c11P m) * (-S.BTilde m)
  else 0

def spaDFull (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) (k : Fin 5) (v : Vertex 4) : Polynomial (Polynomial K) :=
  let S := mkSPACurve R m₀ r u
  if Cube.weight v < 3 then 1
  else if Cube.weight v = 3 then
    let m := k.succAbove (lagW3Idx v)
    liftEps (S.c11P m) * S.ATilde m
  else 1

/-- Cleared full upper-face slope `A_full^(k)` and constant term `B_full^(k)` in `(K[T])[ε]`. -/
def spaAFull (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) (k : Fin 5) : Polynomial (Polynomial K) :=
  clearedEvalPow 1 (pderiv top4V R) (spaNFull R m₀ r u k) (spaDFull R m₀ r u k)

def spaBFull (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (r : ℕ)
    (u : Vertex 5 → K) (k : Fin 5) : Polynomial (Polynomial K) :=
  clearedEvalPow 1 (killVarBT top4V R) (spaNFull R m₀ r u k) (spaDFull R m₀ r u k)

private theorem mkSPACurve_props {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hΔ : allDegDisc R = 0) {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (u : Vertex 5 → K) (m : Fin 5) :
    let S := mkSPACurve R m₀ r u
    let α₀ := eval m₀ (allDegAlpha R)
    let x₀ := -eval m₀ (allDegGamma R) / α₀
    (S.c11P m).coeff 0 = α₀ ∧
    (S.c10P m).coeff 0 = eval m₀ (allDegBeta R) ∧
    (S.ATilde m).coeff 0 = Polynomial.C α₀ * (Polynomial.X - Polynomial.C (poleC R m₀ m u)) ∧
    (S.dTildeP m).coeff 0 = eval (lowVec m u) (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))) ∧
    Polynomial.X * S.ATilde m =
      liftEps (S.c01P m) + (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c11P m) ∧
    Polynomial.X * S.BTilde m =
      liftEps (S.c00P m) + (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c10P m) ∧
    liftEps (S.c11P m) * (-S.BTilde m) =
      S.ATilde m * liftEps (-S.c10P m) + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) := by
  dsimp only
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set β₀ := eval m₀ (allDegBeta R)
  set γ₀ := eval m₀ (allDegGamma R)
  set δ₀ := eval m₀ (allDegDelta R)
  set x₀ := -γ₀ / α₀
  have hmid := eval_midProf_botTop_all hMA m₀
  have hc0 (F : MvPolynomial (Vertex 4) K) :
      (shiftEvalPoly (midProf m₀) (lowVec m u) F).coeff 0 = eval (midProf m₀) F := by
    have h := eval_shiftEvalPoly (midProf m₀) (lowVec m u) F 0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa using h
  have hc11_0 : (S.c11P m).coeff 0 = α₀ := by dsimp [S, mkSPACurve]; rw [hc0, hmid.1]
  have hc10_0 : (S.c10P m).coeff 0 = β₀ := by dsimp [S, mkSPACurve]; rw [hc0, hmid.2.1]
  have hc01_0 : (S.c01P m).coeff 0 = γ₀ := by dsimp [S, mkSPACurve]; rw [hc0, hmid.2.2.1]
  have hc00_0 : (S.c00P m).coeff 0 = δ₀ := by dsimp [S, mkSPACurve]; rw [hc0, hmid.2.2.2]
  have hA0_zero : (S.c01P m + Polynomial.C x₀ * S.c11P m).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hc01_0, hc11_0]
    dsimp only [x₀]; field_simp [hα₀]; ring
  have hB0_zero : (S.c00P m + Polynomial.C x₀ * S.c10P m).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hc00_0, hc10_0]
    have hdisc : α₀ * δ₀ - β₀ * γ₀ = 0 := by
      have h := congrArg (eval m₀) hΔ
      simpa [allDegDisc, α₀, β₀, γ₀, δ₀] using h
    dsimp only [x₀]; field_simp [hα₀]; linear_combination hdisc
  have hg_mul : Polynomial.X * (S.c01P m + Polynomial.C x₀ * S.c11P m).divX =
      S.c01P m + Polynomial.C x₀ * S.c11P m := by
    have h := Polynomial.X_mul_divX_add (S.c01P m + Polynomial.C x₀ * S.c11P m)
    rw [hA0_zero, map_zero, add_zero] at h
    exact h
  have hh_mul : Polynomial.X * (S.c00P m + Polynomial.C x₀ * S.c10P m).divX =
      S.c00P m + Polynomial.C x₀ * S.c10P m := by
    have h := Polynomial.X_mul_divX_add (S.c00P m + Polynomial.C x₀ * S.c10P m)
    rw [hB0_zero, map_zero, add_zero] at h
    exact h
  have hX_ATilde : Polynomial.X * S.ATilde m =
      liftEps (S.c01P m) + (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c11P m) := by
    have hmap := congrArg liftEps hg_mul
    dsimp only [S, mkSPACurve] at hmap ⊢
    unfold liftEps at hmap ⊢
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_C] at hmap ⊢
    linear_combination hmap
  have hX_BTilde : Polynomial.X * S.BTilde m =
      liftEps (S.c00P m) + (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c10P m) := by
    have hmap := congrArg liftEps hh_mul
    dsimp only [S, mkSPACurve] at hmap ⊢
    unfold liftEps at hmap ⊢
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_C] at hmap ⊢
    linear_combination hmap
  have hATilde_0 : (S.ATilde m).coeff 0 = Polynomial.C α₀ * (Polynomial.X - Polynomial.C (poleC R m₀ m u)) := by
    dsimp only [S, mkSPACurve]
    rw [Polynomial.coeff_add, coeff_liftEps, Polynomial.coeff_C_mul, coeff_liftEps,
      Polynomial.coeff_divX, zero_add]
    have hc11_0' : (shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC11 R)).coeff 0 = α₀ := hc11_0
    rw [hc11_0']
    have hlin : (shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC01 R) +
        Polynomial.C x₀ * shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC11 R)).coeff 1 =
        -α₀ * poleC R m₀ m u := by
      have hcomb : shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC01 R) +
          Polynomial.C x₀ * shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC11 R) =
          shiftEvalPoly (midProf m₀) (lowVec m u) (botTopC01 R + C x₀ * botTopC11 R) := by
        unfold shiftEvalPoly; simp [Polynomial.algebraMap_eq]
      rw [hcomb, coeff_shiftEvalPoly]
      unfold poleC poleForm
      rw [map_mul, eval_C]
      have hx0_eq : -eval m₀ (allDegGamma R) / eval m₀ (allDegAlpha R) = x₀ := rfl
      rw [hx0_eq]
      set E := eval (lowVec m u)
        (homogPartBT 1 (shiftPolyBT (midProf m₀) (botTopC01 R + C x₀ * botTopC11 R)))
      change E = -α₀ * (-α₀⁻¹ * E)
      have hα0' : α₀ ≠ 0 := hα₀
      field_simp [hα0']
    rw [hlin]
    rw [Polynomial.C_mul, Polynomial.C_neg]
    ring
  have hd_eq : shiftEvalPoly (midProf m₀) (lowVec m u) (botTopDisc R) =
      S.c11P m * S.c00P m - S.c10P m * S.c01P m := by
    dsimp only [S, mkSPACurve]; unfold botTopDisc shiftEvalPoly; simp
  have hd_van : ∀ j < r, (shiftEvalPoly (midProf m₀) (lowVec m u) (botTopDisc R)).coeff j = 0 := by
    intro j hj
    rw [coeff_shiftEvalPoly, hD_lt j hj, map_zero]
  have hd_mul : Polynomial.X ^ r * S.dTildeP m = S.c11P m * S.c00P m - S.c10P m * S.c01P m := by
    rw [← hd_eq]
    exact X_pow_mul_divXPow r _ hd_van
  have hd_0 : (S.dTildeP m).coeff 0 =
      eval (lowVec m u) (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))) := by
    dsimp only [S, mkSPACurve]
    rw [coeff_zero_divXPow, coeff_shiftEvalPoly]
  have hsplit_star :
      liftEps (S.c11P m) * (-S.BTilde m) =
        S.ATilde m * liftEps (-S.c10P m) + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) := by
    have hX_ne : (Polynomial.X : Polynomial (Polynomial K)) ≠ 0 := Polynomial.X_ne_zero
    apply mul_left_cancel₀ hX_ne
    have hdm : Polynomial.X ^ r * liftEps (S.dTildeP m) =
        liftEps (S.c11P m) * liftEps (S.c00P m) - liftEps (S.c10P m) * liftEps (S.c01P m) := by
      have h := congrArg liftEps hd_mul
      simpa [liftEps, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub] using h
    have hneg1 : liftEps (-S.c10P m) = -liftEps (S.c10P m) := by simp [liftEps]
    have hneg2 : liftEps (-S.dTildeP m) = -liftEps (S.dTildeP m) := by simp [liftEps]
    have hpow : (Polynomial.X : Polynomial (Polynomial K)) * Polynomial.X ^ (r - 1) =
        Polynomial.X ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [hneg1, hneg2]
    calc Polynomial.X * (liftEps (S.c11P m) * -S.BTilde m)
        = -(liftEps (S.c11P m) * (Polynomial.X * S.BTilde m)) := by ring
      _ = -(liftEps (S.c11P m) * (liftEps (S.c00P m) +
            (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c10P m))) := by
          rw [hX_BTilde]
      _ = -(liftEps (S.c10P m) * (liftEps (S.c01P m) +
            (Polynomial.C (Polynomial.C x₀) + Polynomial.X * Polynomial.C Polynomial.X) * liftEps (S.c11P m))) -
            (liftEps (S.c11P m) * liftEps (S.c00P m) - liftEps (S.c10P m) * liftEps (S.c01P m)) := by ring
      _ = -(liftEps (S.c10P m) * (Polynomial.X * S.ATilde m)) -
            Polynomial.X ^ r * liftEps (S.dTildeP m) := by
          rw [← hX_ATilde, ← hdm]
      _ = Polynomial.X * (S.ATilde m * -liftEps (S.c10P m) +
            Polynomial.X ^ (r - 1) * -liftEps (S.dTildeP m)) := by
          rw [← hpow]; ring
  exact ⟨hc11_0, hc10_0, hATilde_0, hd_0, hX_ATilde, hX_BTilde, hsplit_star⟩

/-- Helper: a polynomial in `(K[T])[ε]` vanishing at cofinitely many `t` and cofinitely many `ε`
is identically zero over an infinite field `K`. -/
private theorem poly_poly_eq_zero_of_cofinite_eval [Infinite K]
    (P : Polynomial (Polynomial K)) (badT : Finset K)
    (hvan : ∀ t : K, t ∉ badT → ∃ badE : Finset K,
      ∀ ε : K, ε ∉ badE → (P.map (Polynomial.evalRingHom t)).eval ε = 0) :
    P = 0 := by
  classical
  have hqt0 (t : K) (ht : t ∉ badT) : P.map (Polynomial.evalRingHom t) = 0 := by
    obtain ⟨badE, hE⟩ := hvan t ht
    by_contra hne
    set q := P.map (Polynomial.evalRingHom t)
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (badE ∪ q.roots.toFinset)
    have hε1 : ε ∉ badE := fun h ↦ hε (Finset.mem_union_left _ h)
    have hε2 : ε ∉ q.roots.toFinset := fun h ↦ hε (Finset.mem_union_right _ h)
    have hroot : q.eval ε = 0 := hE ε hε1
    exact hε2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
  refine Polynomial.ext fun n ↦ ?_
  rw [Polynomial.coeff_zero]
  by_contra hne
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (badT ∪ (P.coeff n).roots.toFinset)
  have ht1 : t ∉ badT := fun h ↦ ht (Finset.mem_union_left _ h)
  have ht2 : t ∉ (P.coeff n).roots.toFinset := fun h ↦ ht (Finset.mem_union_right _ h)
  have hroot : (P.coeff n).eval t = 0 := by
    have h0 := congrArg (fun q : Polynomial K ↦ q.coeff n) (hqt0 t ht1)
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
    exact h0
  exact ht2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))

private theorem weight_insertNth_false_spa : ∀ (m : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by decide

private theorem weight_insertNth_true_spa : ∀ (k : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem weight_lagW3_spa : ∀ q : Fin 4, Cube.weight (lagW3 q) = 3 := by decide

private theorem lagW3Idx_lagW3_spa : ∀ q : Fin 4, lagW3Idx (lagW3 q) = q := by decide

private theorem lagW3_injective_spa : Function.Injective lagW3 := fun a b h ↦ by
  have := congrArg lagW3Idx h
  rwa [lagW3Idx_lagW3_spa a, lagW3Idx_lagW3_spa b] at this

/-- **Exact Cleared-Cross Identity in `(K[T])[ε]`:** from `Consistent5 (polyFn R)`,
`spaBFull i * spaAFull j - spaBFull j * spaAFull i = 0` identically in `Polynomial (Polynomial K)`. -/
theorem spa_cross_eq_zero [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R)) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (u : Vertex 5 → K) (i j : Fin 5) :
    spaBFull R m₀ r u i * spaAFull R m₀ r u j -
      spaBFull R m₀ r u j * spaAFull R m₀ r u i = 0 := by
  classical
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set x₀ := -eval m₀ (allDegGamma R) / α₀
  have hQMA : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMA
  have hcross := crossPoly4_eq_zero_of_consistent5 hQMA hcons i j
  let badT : Finset K := Finset.univ.image (fun m : Fin 5 ↦ poleC R m₀ m u)
  refine poly_poly_eq_zero_of_cofinite_eval _ badT fun t ht ↦ ?_
  have ht_ne : ∀ m : Fin 5, t ≠ poleC R m₀ m u := fun m heq ↦
    ht (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, heq.symm⟩)
  let evT : Polynomial (Polynomial K) →ₐ[K] Polynomial K :=
    Polynomial.mapAlgHom (Polynomial.aeval t)
  have hAT_ne (m : Fin 5) : (S.ATilde m).map (Polynomial.evalRingHom t) ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero,
      (mkSPACurve_props hMA hΔ hα₀ hr hD_lt u m).2.2.1] at hc0
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hc0
    exact mul_ne_zero hα₀ (sub_ne_zero.mpr (ht_ne m)) hc0
  have hc11_ne (m : Fin 5) : S.c11P m ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) h0
    rw [(mkSPACurve_props hMA hΔ hα₀ hr hD_lt u m).1, Polynomial.coeff_zero] at hc0
    exact hα₀ hc0
  let badE : Finset K :=
    {0} ∪ Finset.univ.biUnion (fun m : Fin 5 ↦
      (S.c11P m).roots.toFinset ∪ ((S.ATilde m).map (Polynomial.evalRingHom t)).roots.toFinset)
  refine ⟨badE, fun ε hε ↦ ?_⟩
  have hε0 : ε ≠ 0 := fun h ↦ hε (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
  have hc11_ev (m : Fin 5) : (S.c11P m).eval ε ≠ 0 := fun h ↦
    hε (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
      Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hc11_ne m)).mpr h))⟩))
  have hAT_ev (m : Fin 5) : ((S.ATilde m).map (Polynomial.evalRingHom t)).eval ε ≠ 0 := fun h ↦
    hε (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hAT_ne m)).mpr h))⟩))
  -- Construct the 5-cube initial data `a' : InitialData 4 K` at `(t, ε)`!
  let a' : Cube.InitialData 4 K := fun w ↦
    if Cube.weight w.1 = 0 then x₀ + ε * t
    else if Cube.weight w.1 = 1 then m₀ 0 + ε * u w.1
    else if Cube.weight w.1 = 2 then m₀ 1 + ε * u w.1
    else m₀ 2 + ε * u w.1
  have hlow_eq (m : Fin 5) (v : Vertex 4) (hvt : v ≠ top4V) :
      lower4 a' m v =
        if v = bot4V then x₀ + ε * t else ε * lowVec m u v + midProf m₀ v := by
    have hlt4 : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
      have hwt := weight_insertNth_false_spa m v
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦
        hvt ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
      omega
    have hwt_ins := weight_insertNth_false_spa m v
    have hlow_def : lower4 a' m v = a' ⟨Fin.insertNth m false v, hlt4⟩ := by
      unfold lower4 ext0
      rw [dif_pos hlt4]
    rw [hlow_def]
    dsimp only [a']
    rw [hwt_ins]
    by_cases hvb : v = bot4V
    · subst hvb
      have hw0 : Cube.weight bot4V = 0 := by decide
      simp only [hw0, ↓reduceIte]
    · rw [ite_eq_right hvb]
      have hle := Cube.CountingCompletion.weight_le v
      have hw0 : Cube.weight v ≠ 0 := fun h0 ↦
        hvb ((by decide : ∀ w : Vertex 4, Cube.weight w = 0 → w = bot4V) v h0)
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦
        hvt ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
      have hc : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h | h | h
      · have hw5 : weightFin5 v = 1 := Fin.ext h
        simp [h, midProf, hw5, lowVec, hvb, hvt]; ring
      · have hw5 : weightFin5 v = 2 := Fin.ext h
        simp [h, midProf, hw5, lowVec, hvb, hvt]; ring
      · have hw5 : weightFin5 v = 3 := Fin.ext h
        simp [h, midProf, hw5, lowVec, hvb, hvt]; ring
  have hlow_slope_val (m : Fin 5) :
      slope4 (polyFn R) (lower4 a' m) = ε * ((S.ATilde m).map (Polynomial.evalRingHom t)).eval ε ∧
      eval (update (lower4 a' m) top4V 0) R = ε * ((S.BTilde m).map (Polynomial.evalRingHom t)).eval ε := by
    have hprops := mkSPACurve_props hMA hΔ hα₀ hr hD_lt u m
    have hev_mid (Q : MvPolynomial (Vertex 4) K) (hb : Q.degreeOf bot4V = 0)
        (ht : Q.degreeOf top4V = 0) :
        eval (lower4 a' m) Q = (shiftEvalPoly (midProf m₀) (lowVec m u) Q).eval ε := by
      rw [eval_shiftEvalPoly]
      have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
        (f := lower4 a' m) (g := update (lower4 a' m) bot4V (ε * lowVec m u bot4V + midProf m₀ bot4V))
        (fun v hv ↦ by rw [update_of_ne hv])
      have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
        (f := update (lower4 a' m) bot4V (ε * lowVec m u bot4V + midProf m₀ bot4V))
        (g := fun v ↦ ε * lowVec m u v + midProf m₀ v)
        (fun v hv ↦ by
          by_cases hvb : v = bot4V
          · subst hvb; simp
          · rw [update_of_ne hvb, hlow_eq m v hv, ite_eq_right hvb])
      exact h1.trans h2
    have hbot_val : lower4 a' m bot4V = x₀ + ε * t := by
      rw [hlow_eq m bot4V (by decide), ite_eq_left rfl]
    have hA_eq : slope4 (polyFn R) (lower4 a' m) =
        (S.c01P m).eval ε + (x₀ + ε * t) * (S.c11P m).eval ε := by
      have hs1 : slope4 (polyFn R) (lower4 a' m) = eval (lower4 a' m) (pderiv top4V R) := by
        unfold slope4 polyFn
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a' m) 1
        linear_combination h1
      rw [hs1, pderiv_top4V_eq_botTop hMA, map_add, map_mul, eval_X, hbot_val,
        hev_mid _ (botTopC01_deg_bot_top hMA).1 (botTopC01_deg_bot_top hMA).2,
        hev_mid _ (botTopC11_deg_bot_top hMA).1 (botTopC11_deg_bot_top hMA).2]
      rfl
    have hB_eq : eval (update (lower4 a' m) top4V 0) R =
        (S.c00P m).eval ε + (x₀ + ε * t) * (S.c10P m).eval ε := by
      have hb1 : eval (update (lower4 a' m) top4V 0) R = eval (lower4 a' m) (killVarBT top4V R) := by
        rw [eval_killVarBT]
      rw [hb1, killVarBT_top4V_eq_botTop hMA, map_add, map_mul, eval_X, hbot_val,
        hev_mid _ (botTopC00_deg_bot_top R).1 (botTopC00_deg_bot_top R).2,
        hev_mid _ (botTopC10_deg_bot_top hMA).1 (botTopC10_deg_bot_top hMA).2]
      rfl
    have hXA := congrArg (fun p : Polynomial (Polynomial K) ↦
      (p.map (Polynomial.evalRingHom t)).eval ε) hprops.2.2.2.2.1
    have hXB := congrArg (fun p : Polynomial (Polynomial K) ↦
      (p.map (Polynomial.evalRingHom t)).eval ε) hprops.2.2.2.2.2.1
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.coe_evalRingHom, eval_map_evalRingHom_liftEps] at hXA hXB
    constructor
    · rw [hA_eq]; exact hXA.symm
    · rw [hB_eq]; exact hXB.symm
  have hlow_ne : ∀ m : Fin 5, slope4 (polyFn R) (lower4 a' m) ≠ 0 := fun m ↦ by
    rw [(hlow_slope_val m).1]
    exact mul_ne_zero hε0 (hAT_ev m)
  -- Evaluate `clearedEvalPow` on upper face `k ∈ {i, j}` at `(t, ε)`!
  let evTE : Polynomial (Polynomial K) →ₐ[K] K :=
    (Polynomial.aeval ε).comp (Polynomial.mapAlgHom (Polynomial.aeval t))
  have hevTE_apply (p : Polynomial (Polynomial K)) :
      evTE p = (p.map (Polynomial.evalRingHom t)).eval ε := rfl
  have hface_ev (k : Fin 5) :
      ∃ sc : K, sc ≠ 0 ∧
        evTE (spaAFull R m₀ r u k) = sc * slope4 (polyFn R) (upper4 (polyFn R) a' k) ∧
        evTE (spaBFull R m₀ r u k) = sc * polyFn R (upper4 (polyFn R) a' k) := by
    let Nk : Vertex 4 → K := fun v ↦ evTE (spaNFull R m₀ r u k v)
    let Dk : Vertex 4 → K := fun v ↦ evTE (spaDFull R m₀ r u k v)
    have hDk_ne : ∀ v : Vertex 4, Dk v ≠ 0 := fun v ↦ by
      dsimp only [Dk, spaDFull]
      split_ifs
      · simp [evTE]
      · rw [hevTE_apply, Polynomial.map_mul, Polynomial.eval_mul, eval_map_evalRingHom_liftEps]
        exact mul_ne_zero (hc11_ev _) (hAT_ev _)
      · simp [evTE]
    have hfrac : ∀ v : Vertex 4, v ≠ top4V → Nk v / Dk v = upper4 (polyFn R) a' k v := by
      intro v hvt
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦
        hvt ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
      have hwt_ins := weight_insertNth_true_spa k v
      by_cases hlt3 : Cube.weight v < 3
      · have hN_val : Nk v = layUProf R m₀ v + u (Fin.insertNth k true v) * ε := by
          dsimp only [Nk, spaNFull]; rw [ite_eq_left hlt3]
          simp [evTE]
        have hD_val : Dk v = 1 := by
          dsimp only [Dk, spaDFull]; rw [ite_eq_left hlt3]; simp [evTE]
        rw [hN_val, hD_val, div_one]
        have hlt4 : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
        have hup : upper4 (polyFn R) a' k v = a' ⟨Fin.insertNth k true v, hlt4⟩ := by
          unfold upper4 ext1
          rw [dif_pos hlt4]
        rw [hup]
        dsimp only [a']
        rw [hwt_ins]
        have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hc with h | h | h
        · have hw5 : weightFin5 v = 0 := Fin.ext h
          simp [layUProf, hw5, h]; ring
        · have hw5 : weightFin5 v = 1 := Fin.ext h
          simp [layUProf, hw5, h]; ring
        · have hw5 : weightFin5 v = 2 := Fin.ext h
          simp [layUProf, hw5, h]; ring
      · have hw3 : Cube.weight v = 3 := by omega
        let q := lagW3Idx v
        let m := k.succAbove q
        have hN_val : Nk v = (S.c11P m).eval ε * -((S.BTilde m).map (Polynomial.evalRingHom t)).eval ε := by
          dsimp only [Nk, spaNFull]; rw [ite_eq_right hlt3, ite_eq_left hw3]
          rw [hevTE_apply, Polynomial.map_mul, Polynomial.map_neg, Polynomial.eval_mul,
            Polynomial.eval_neg, eval_map_evalRingHom_liftEps]
        have hD_val : Dk v = (S.c11P m).eval ε * ((S.ATilde m).map (Polynomial.evalRingHom t)).eval ε := by
          dsimp only [Dk, spaDFull]; rw [ite_eq_right hlt3, ite_eq_left hw3]
          rw [hevTE_apply, Polynomial.map_mul, Polynomial.eval_mul, eval_map_evalRingHom_liftEps]
        have hmiss : missCoord (Fin.insertNth k true v : Vertex 5) = m := by
          have hvq : v = lagW3 q := (lagW3_lagW3Idx hw3).symm
          rw [hvq]
          exact (by decide : ∀ (k' : Fin 5) (q' : Fin 4),
            missCoord (Fin.insertNth k' true (lagW3 q') : Vertex 5) = k'.succAbove q') k q
        have hup : upper4 (polyFn R) a' k v =
            -eval (update (lower4 a' m) top4V 0) R / slope4 (polyFn R) (lower4 a' m) := by
          unfold upper4 ext1
          rw [dif_neg (by omega), ite_eq_left (by omega), hmiss]
          unfold lowerVal4 solve4
          simp [polyFn]
        rw [hN_val, hD_val, hup, (hlow_slope_val m).1, (hlow_slope_val m).2]
        have hc11m := hc11_ev m
        have hATm := hAT_ev m
        field_simp [hc11m, hATm, hε0]
    refine ⟨∏ v : Vertex 4, Dk v ^ 1, Finset.prod_ne_zero_iff.mpr fun v _ ↦ by simp [hDk_ne v], ?_, ?_⟩
    · unfold spaAFull
      rw [clearedEvalPow_map, clearedEvalPow_eval 1
        (fun v ↦ (pderiv_degreeOf_le_bt top4V v R).trans (hMA v)) hDk_ne]
      congr 1
      have hdeg0 : (pderiv top4V R).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have heq_ev : eval (fun v ↦ Nk v / Dk v) (pderiv top4V R) =
          eval (upper4 (polyFn R) a' k) (pderiv top4V R) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg0 hfrac
      change eval (fun v ↦ Nk v / Dk v) (pderiv top4V R) = _
      rw [heq_ev]
      unfold slope4 polyFn
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (fun f ↦ eval f R) a' k) 1
      linear_combination -h1
    · unfold spaBFull
      rw [clearedEvalPow_map, clearedEvalPow_eval 1
        (fun v ↦ (degreeOf_killVarBT_le top4V v R).trans (hMA v)) hDk_ne]
      congr 1
      have hdeg0 : (killVarBT top4V R).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V R
      have heq_ev : eval (fun v ↦ Nk v / Dk v) (killVarBT top4V R) =
          eval (upper4 (polyFn R) a' k) (killVarBT top4V R) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg0 hfrac
      change eval (fun v ↦ Nk v / Dk v) (killVarBT top4V R) = _
      rw [heq_ev, eval_killVarBT]
      unfold polyFn
      have htop0 : upper4 (fun f ↦ eval f R) a' k top4V = 0 := by
        unfold upper4 ext1
        have hw5 : Cube.weight (Fin.insertNth k true top4V) = 5 :=
          (by decide : ∀ k : Fin 5, Cube.weight (Fin.insertNth k true top4V) = 5) k
        simp [hw5]
      refine congrArg (fun g ↦ eval g R) ?_
      funext v; by_cases hv : v = top4V <;> simp [hv, htop0]
  obtain ⟨sci, hsci, hAi, hBi⟩ := hface_ev i
  obtain ⟨scj, hscj, hAj, hBj⟩ := hface_ev j
  have hcr := congrArg (eval a') hcross
  rw [crossPoly4, map_sub, map_mul, map_mul, map_zero,
    eval_upperB4 hQMA a' hlow_ne i, eval_upperA4 hQMA a' hlow_ne j,
    eval_upperB4 hQMA a' hlow_ne j, eval_upperA4 hQMA a' hlow_ne i] at hcr
  have hcr' : polyFn R (upper4 (polyFn R) a' i) * slope4 (polyFn R) (upper4 (polyFn R) a' j) -
      polyFn R (upper4 (polyFn R) a' j) * slope4 (polyFn R) (upper4 (polyFn R) a' i) = 0 := by
    have hsc_ne := mul_ne_zero (upperScale4_ne_zero hQMA a' hlow_ne i)
      (upperScale4_ne_zero hQMA a' hlow_ne j)
    apply (mul_eq_zero.mp _).resolve_left hsc_ne
    linear_combination hcr
  change evTE (spaBFull R m₀ r u i * spaAFull R m₀ r u j -
    spaBFull R m₀ r u j * spaAFull R m₀ r u i) = 0
  rw [map_sub, map_mul, map_mul, hBi, hAj, hBj, hAi]
  linear_combination (sci * scj) * hcr'

/-- Exact `ε`-Taylor hypotheses verified for `spaNFull / spaDFull` when `r ≥ 3`. -/
private theorem spaFull_taylor_hyp {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (u : Vertex 5 → K) (k : Fin 5) :
    let α₀ := eval m₀ (allDegAlpha R)
    let d₀ : Vertex 4 → Polynomial K := fun v ↦
      if Cube.weight v = 3 then
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (k.succAbove (lagW3Idx v)) u))
      else 1
    (∀ v : Vertex 4, (spaDFull R m₀ r u k v).coeff 0 = d₀ v) ∧
    (∀ v : Vertex 4,
      (spaNFull R m₀ r u k v -
        Polynomial.C (Polynomial.C (layUProf R m₀ v)) * spaDFull R m₀ r u k v).coeff 0 = 0) ∧
    (∀ v : Vertex 4,
      (spaNFull R m₀ r u k v -
        Polynomial.C (Polynomial.C (layUProf R m₀ v)) * spaDFull R m₀ r u k v).coeff 1 =
        d₀ v * Polynomial.C (offPoleMap R m₀ k u v)) := by
  dsimp only
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set β₀ := eval m₀ (allDegBeta R)
  set τ₀ := -β₀ / α₀
  let d₀ : Vertex 4 → Polynomial K := fun v ↦
    if Cube.weight v = 3 then
      Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (k.succAbove (lagW3Idx v)) u))
    else 1
  have hmid := eval_midProf_botTop_all hMA m₀
  have hlin_off (m : Fin 5) :
      (-S.c10P m - Polynomial.C τ₀ * S.c11P m).coeff 0 = 0 ∧
      (-S.c10P m - Polynomial.C τ₀ * S.c11P m).coeff 1 =
        α₀ * ∑ w : Vertex 4, offPoleGrad R m₀ w * lowVec m u w := by
    have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m
    constructor
    · rw [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul, hp.1, hp.2.1]
      dsimp only [τ₀]; field_simp [hα₀]; ring
    · rw [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      dsimp only [S, mkSPACurve]
      rw [coeff_one_shiftEvalPoly_eq_sum_pderiv, coeff_one_shiftEvalPoly_eq_sum_pderiv,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold offPoleGrad lowVec
      by_cases hbt : w = bot4V ∨ w = top4V
      · simp [hbt]
      · simp only [hbt, ↓reduceIte, α₀, β₀, τ₀]
        have hα0' : eval m₀ (allDegAlpha R) ≠ 0 := hα₀
        field_simp [hα0']
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro v
    unfold spaDFull
    by_cases hlt3 : Cube.weight v < 3
    · rw [ite_eq_left hlt3, ite_eq_right (by omega)]; simp
    · by_cases hw3 : Cube.weight v = 3
      · rw [ite_eq_right hlt3, ite_eq_left hw3, ite_eq_left hw3]
        set m := k.succAbove (lagW3Idx v)
        have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m
        rw [Polynomial.mul_coeff_zero, coeff_liftEps, hp.1, hp.2.2.1, ← mul_assoc, ← Polynomial.C_mul, sq]
      · rw [ite_eq_right hlt3, ite_eq_right hw3, ite_eq_right hw3]; simp
  · intro v
    unfold spaNFull spaDFull
    by_cases hlt3 : Cube.weight v < 3
    · rw [ite_eq_left hlt3, ite_eq_left hlt3]
      simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    · by_cases hw3 : Cube.weight v = 3
      · rw [ite_eq_right hlt3, ite_eq_left hw3, ite_eq_right hlt3, ite_eq_left hw3]
        set m := k.succAbove (lagW3Idx v)
        have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m
        have hlay : layUProf R m₀ v = τ₀ := by
          have hw5 : weightFin5 v = 3 := Fin.ext hw3
          simp [layUProf, hw5, τ₀, α₀, β₀]
        rw [hlay, hp.2.2.2.2.2.2]
        have hrew : S.ATilde m * liftEps (-S.c10P m) +
            Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) -
            Polynomial.C (Polynomial.C τ₀) * (liftEps (S.c11P m) * S.ATilde m) =
            S.ATilde m * liftEps (-S.c10P m - Polynomial.C τ₀ * S.c11P m) +
              Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) := by
          simp only [liftEps, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul,
            Polynomial.map_C]
          ring
        rw [hrew, Polynomial.coeff_add, Polynomial.mul_coeff_zero, coeff_liftEps,
          (hlin_off m).1, Polynomial.C_0, mul_zero, zero_add,
          Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
      · rw [ite_eq_right hlt3, ite_eq_right hw3, ite_eq_right hlt3, ite_eq_right hw3]
        have hle := Cube.CountingCompletion.weight_le v
        have hw4 : Cube.weight v = 4 := by omega
        have hw5 : weightFin5 v = 4 := Fin.ext hw4
        have hlay : layUProf R m₀ v = 0 := by simp [layUProf, hw5]
        rw [hlay]; simp
  · intro v
    unfold spaNFull spaDFull offPoleMap
    by_cases hlt3 : Cube.weight v < 3
    · rw [ite_eq_left hlt3, ite_eq_left hlt3, ite_eq_left hlt3, ite_eq_right (by omega)]
      simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    · by_cases hw3 : Cube.weight v = 3
      · rw [ite_eq_right hlt3, ite_eq_left hw3, ite_eq_right hlt3, ite_eq_left hw3,
          ite_eq_right hlt3, ite_eq_left hw3, ite_eq_left hw3]
        set m := k.succAbove (lagW3Idx v)
        have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m
        have hlay : layUProf R m₀ v = τ₀ := by
          have hw5 : weightFin5 v = 3 := Fin.ext hw3
          simp [layUProf, hw5, τ₀, α₀, β₀]
        rw [hlay, hp.2.2.2.2.2.2]
        have hrew : S.ATilde m * liftEps (-S.c10P m) +
            Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) -
            Polynomial.C (Polynomial.C τ₀) * (liftEps (S.c11P m) * S.ATilde m) =
            S.ATilde m * liftEps (-S.c10P m - Polynomial.C τ₀ * S.c11P m) +
              Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m) := by
          simp only [liftEps, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul,
            Polynomial.map_C]
          ring
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega),
          add_zero, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rw [coeff_liftEps, coeff_liftEps, (hlin_off m).1, Polynomial.C_0, mul_zero, add_zero,
          hp.2.2.1, (hlin_off m).2, Polynomial.C_mul, sq, Polynomial.C_mul]
        ring
      · rw [ite_eq_right hlt3, ite_eq_right hw3, ite_eq_right hlt3, ite_eq_right hw3,
          ite_eq_right hlt3, ite_eq_right hw3, ite_eq_right hw3]
        have hle := Cube.CountingCompletion.weight_le v
        have hw4 : Cube.weight v = 4 := by omega
        have hw5 : weightFin5 v = 4 := Fin.ext hw4
        have hlay : layUProf R m₀ v = 0 := by simp [layUProf, hw5]
        rw [hlay]; simp

/-! ### Section 4: Theorem SPA (5-Line Knockout!) & Gen 1B -/

private theorem minDeg_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {G W H : Polynomial R} {g₀ h₀ : ℕ}
    (hG_lt : ∀ n < g₀, G.coeff n = 0) (hG_ne : G.coeff g₀ ≠ 0)
    (hH_lt : ∀ n < h₀, H.coeff n = 0) (hH_ne : H.coeff h₀ ≠ 0)
    (heq : G * W = H) :
    ∃ w₀ : ℕ, g₀ + w₀ = h₀ ∧ G.coeff g₀ * W.coeff w₀ = H.coeff h₀ := by
  classical
  have hW_ne : W ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq
    exact hH_ne (by rw [← heq, Polynomial.coeff_zero])
  have hexW : ∃ n : ℕ, W.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hW_ne (by ext n; exact hall n)
  let w₀ := Nat.find hexW
  have hw₀_ne : W.coeff w₀ ≠ 0 := Nat.find_spec hexW
  have hw₀_lt : ∀ n < w₀, W.coeff n = 0 := fun n hn ↦
    Classical.not_not.mp (Nat.find_min hexW hn)
  have hcoeff_gw : (G * W).coeff (g₀ + w₀) = G.coeff g₀ * W.coeff w₀ := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (g₀, w₀)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = g₀ + w₀ := Finset.mem_antidiagonal.mp hab
      rcases lt_trichotomy ab.1 g₀ with h1 | h1 | h1
      · rw [hG_lt ab.1 h1, zero_mul]
      · exfalso; apply hne; exact Prod.ext h1 (by omega)
      · rw [hw₀_lt ab.2 (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : g₀ + w₀ = g₀ + w₀)) hnot
  have hcoeff_lt : ∀ m < g₀ + w₀, (G * W).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < g₀
    · rw [hG_lt ab.1 h1, zero_mul]
    · rw [hw₀_lt ab.2 (by omega), mul_zero]
  have hgw_ne : H.coeff (g₀ + w₀) ≠ 0 := by
    rw [← heq, hcoeff_gw]; exact mul_ne_zero hG_ne hw₀_ne
  have hle1 : h₀ ≤ g₀ + w₀ := by
    by_contra hlt; exact hgw_ne (hH_lt _ (by omega))
  have hle2 : g₀ + w₀ ≤ h₀ := by
    by_contra hlt; exact hH_ne (by rw [← heq]; exact hcoeff_lt _ (by omega))
  have hdeg_eq : g₀ + w₀ = h₀ := le_antisymm hle2 hle1
  refine ⟨w₀, hdeg_eq, ?_⟩
  rw [← hdeg_eq, ← heq, hcoeff_gw]

/-- Exact product of `d₀` over `Vertex 4` for upper face `k`. -/
private theorem prod_d0_face (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K)
    (u : Vertex 5 → K) (k : Fin 5) (M : ℕ) :
    (∏ v : Vertex 4,
      (if Cube.weight v = 3 then
        Polynomial.C (eval m₀ (allDegAlpha R) ^ 2) *
          (Polynomial.X - Polynomial.C (poleC R m₀ (k.succAbove (lagW3Idx v)) u))
      else (1 : Polynomial K)) ^ M) =
      ∏ q : Fin 4,
        (Polynomial.C (eval m₀ (allDegAlpha R) ^ 2) *
          (Polynomial.X - Polynomial.C (poleC R m₀ (k.succAbove q) u))) ^ M := by
  let S3 : Finset (Vertex 4) := Finset.univ.image lagW3
  rw [← Finset.prod_subset (Finset.subset_univ S3) (fun v _ hv ↦ by
    have hne3 : Cube.weight v ≠ 3 := fun h3 ↦ hv (Finset.mem_image.mpr
      ⟨lagW3Idx v, Finset.mem_univ _, lagW3_lagW3Idx h3⟩)
    simp [hne3])]
  rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective_spa h)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  simp [weight_lagW3_spa q, lagW3Idx_lagW3_spa q]

/-- Helper: exact splitting of `spaAFull / spaBFull` on upper face `j` at slot `q₀` (`j.succAbove q₀ = m₀_face`). -/
private theorem spa_face_split_slot [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (u : Vertex 5 → K) (j_face : Fin 5) (q₀ : Fin 4) :
    let m₀_face := j_face.succAbove q₀
    let v₀ := lagW3 q₀
    let S := mkSPACurve R m₀ r u
    let N0 := update (spaNFull R m₀ r u j_face) v₀ (liftEps (-S.c10P m₀_face))
    let D0 := update (spaDFull R m₀ r u j_face) v₀ (liftEps (S.c11P m₀_face))
    let N' := update (spaNFull R m₀ r u j_face) v₀ 0
    let D' := update (spaDFull R m₀ r u j_face) v₀ 1
    let A0 := clearedEvalPow 1 (pderiv top4V R) N0 D0
    let B0 := clearedEvalPow 1 (killVarBT top4V R) N0 D0
    let a1 := clearedEvalPow 1 (pderiv v₀ (pderiv top4V R)) N' D'
    let b1 := clearedEvalPow 1 (pderiv v₀ (killVarBT top4V R)) N' D'
    spaAFull R m₀ r u j_face = S.ATilde m₀_face * A0 +
        Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * a1 ∧
    spaBFull R m₀ r u j_face = S.ATilde m₀_face * B0 +
        Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * b1 ∧
    B0 * a1 - b1 * A0 = liftEps (S.c11P m₀_face) *
        clearedEvalPow 2 (wronskianSlot R v₀) N' D' := by
  dsimp only
  set m₀_face := j_face.succAbove q₀
  set v₀ := lagW3 q₀
  set S := mkSPACurve R m₀ r u
  have hw3 : Cube.weight v₀ = 3 := weight_lagW3_spa q₀
  have hidx : lagW3Idx v₀ = q₀ := lagW3Idx_lagW3_spa q₀
  have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m₀_face
  have hNv₀ : spaNFull R m₀ r u j_face v₀ =
      S.ATilde m₀_face * liftEps (-S.c10P m₀_face) +
        Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) := by
    unfold spaNFull
    rw [ite_eq_right (by omega), ite_eq_left hw3, hidx]
    exact hp.2.2.2.2.2.2
  have hDv₀ : spaDFull R m₀ r u j_face v₀ = S.ATilde m₀_face * liftEps (S.c11P m₀_face) := by
    unfold spaDFull
    rw [ite_eq_right (by omega), ite_eq_left hw3, hidx, mul_comm]
  have hA_MA : IsMultiAffine (pderiv top4V R) := fun v ↦
    (pderiv_degreeOf_le_bt top4V v R).trans (hMA v)
  have hB_MA : IsMultiAffine (killVarBT top4V R) := fun v ↦
    (degreeOf_killVarBT_le top4V v R).trans (hMA v)
  refine ⟨?_, ?_, ?_⟩
  · exact clearedEvalPow_split_var (hA_MA v₀) _ _ _ _ _ _ hNv₀ hDv₀
  · exact clearedEvalPow_split_var (hB_MA v₀) _ _ _ _ _ _ hNv₀ hDv₀
  · have hW := @clearedEvalPow_wronskian K _ _ (Polynomial (Polynomial K)) _ _
      (pderiv top4V R) (killVarBT top4V R) v₀ hA_MA hB_MA
      (update (spaNFull R m₀ r u j_face) v₀ (liftEps (-S.c10P m₀_face)))
      (update (spaDFull R m₀ r u j_face) v₀ (liftEps (S.c11P m₀_face)))
    rw [update_idem, update_idem, update_self] at hW
    exact hW

/-- Exact Taylor orders of `A0`, `a1`, and `Δ_poly` on face `j` at slot `q₀` (`j.succAbove q₀ = m₀_face`). -/
private theorem spa_split_taylor_orders [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hIrr : Irreducible R) (hFS : FullSupport R)
    (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (u : Vertex 5 → K) (j_face : Fin 5) (q₀ : Fin 4) :
    let m₀_face := j_face.succAbove q₀
    let v₀ := lagW3 q₀
    let S := mkSPACurve R m₀ r u
    let N0 := update (spaNFull R m₀ r u j_face) v₀ (liftEps (-S.c10P m₀_face))
    let D0 := update (spaDFull R m₀ r u j_face) v₀ (liftEps (S.c11P m₀_face))
    let N' := update (spaNFull R m₀ r u j_face) v₀ 0
    let D' := update (spaDFull R m₀ r u j_face) v₀ 1
    let A0 := clearedEvalPow 1 (pderiv top4V R) N0 D0
    let a1 := clearedEvalPow 1 (pderiv v₀ (pderiv top4V R)) N' D'
    let ΔP := liftEps (S.c11P m₀_face) * clearedEvalPow 2 (wronskianSlot R v₀) N' D'
    let hA_ne : pderiv top4V R ≠ 0 := pderiv_ne_zero_of_fullSupport hMA hFS top4V
    let hΔ_ne : wronskianSlot R v₀ ≠ 0 :=
      wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q₀)
    let kA := minOrderAt (layUProf R m₀) hA_ne
    let kΔ := minOrderAt (layUProf R m₀) hΔ_ne
    let α₀ := eval m₀ (allDegAlpha R)
    let prodRest : Polynomial K := ∏ q ∈ Finset.univ.erase q₀,
      Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j_face.succAbove q) u))
    (∀ n < kA, A0.coeff n = 0) ∧
    A0.coeff kA = Polynomial.C α₀ * prodRest *
      Polynomial.C (eval (offPoleMap R m₀ j_face u)
        (homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R)))) ∧
    (∀ n ≤ kA, (Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * a1).coeff n = 0) ∧
    (∀ n < kΔ, ΔP.coeff n = 0) ∧
    ΔP.coeff kΔ = Polynomial.C α₀ * prodRest ^ 2 *
      Polynomial.C (eval (offPoleMap R m₀ j_face u)
        (homogPartBT kΔ (shiftPolyBT (layUProf R m₀) (wronskianSlot R v₀)))) := by
  dsimp only
  set m₀_face := j_face.succAbove q₀
  set v₀ := lagW3 q₀
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set β₀ := eval m₀ (allDegBeta R)
  set τ₀ := -β₀ / α₀
  set hA_ne : pderiv top4V R ≠ 0 := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set hΔ_ne : wronskianSlot R v₀ ≠ 0 :=
    wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q₀)
  set kA := minOrderAt (layUProf R m₀) hA_ne
  set kΔ := minOrderAt (layUProf R m₀) hΔ_ne
  have hw3 : Cube.weight v₀ = 3 := weight_lagW3_spa q₀
  have hidx : lagW3Idx v₀ = q₀ := lagW3Idx_lagW3_spa q₀
  have hfull := spaFull_taylor_hyp hMA hΔ hα₀ hr hD_lt u j_face
  have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m₀_face
  have hlay_v₀ : layUProf R m₀ v₀ = τ₀ := by
    have hw5 : weightFin5 v₀ = 3 := Fin.ext hw3
    simp [layUProf, hw5, τ₀, α₀, β₀]
  -- Off-pole linear term for `v₀` in `(N0, D0)`:
  have hlin0 :
      (-S.c10P m₀_face - Polynomial.C τ₀ * S.c11P m₀_face).coeff 0 = 0 ∧
      (-S.c10P m₀_face - Polynomial.C τ₀ * S.c11P m₀_face).coeff 1 =
        α₀ * offPoleMap R m₀ j_face u v₀ := by
    have hmid := eval_midProf_botTop_all hMA m₀
    constructor
    · rw [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul, hp.1, hp.2.1]
      dsimp only [τ₀]; field_simp [hα₀]; ring
    · rw [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      dsimp only [S, mkSPACurve]
      rw [coeff_one_shiftEvalPoly_eq_sum_pderiv, coeff_one_shiftEvalPoly_eq_sum_pderiv]
      unfold offPoleMap
      rw [ite_eq_right (by omega), ite_eq_left hw3, hidx, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold offPoleGrad lowVec
      by_cases hbt : w = bot4V ∨ w = top4V
      · simp [hbt]
      · simp only [hbt, ↓reduceIte, α₀, β₀, τ₀, m₀_face]
        have hα0' : eval m₀ (allDegAlpha R) ≠ 0 := hα₀
        field_simp [hα0']; ring
  -- 1. Taylor order of `A0`:
  let d₀_0 : Vertex 4 → Polynomial K := fun v ↦
    if v = v₀ then Polynomial.C α₀
    else if Cube.weight v = 3 then
      Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j_face.succAbove (lagW3Idx v)) u))
    else 1
  have hA0_t := clearedEvalPow_taylor_coeff 1 kA (layUProf R m₀) (offPoleMap R m₀ j_face u)
    (fun v ↦ (pderiv_degreeOf_le_bt top4V v R).trans (hMA v))
    (fun j hj ↦ homogPartBT_lt_minOrderAt_eq_zero _ hA_ne hj)
    (update (spaNFull R m₀ r u j_face) v₀ (liftEps (-S.c10P m₀_face)))
    (update (spaDFull R m₀ r u j_face) v₀ (liftEps (S.c11P m₀_face)))
    d₀_0
    (fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simp only [update_self, d₀_0, ite_eq_left rfl, coeff_liftEps]
        exact congrArg Polynomial.C hp.1
      · simp only [update_of_ne hv, d₀_0, ite_eq_right hv]; exact hfull.1 v)
    (fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simp only [update_self, hlay_v₀, Polynomial.algebraMap_eq]
        have : liftEps (-S.c10P m₀_face) - Polynomial.C (Polynomial.C τ₀) * liftEps (S.c11P m₀_face) =
            liftEps (-S.c10P m₀_face - Polynomial.C τ₀ * S.c11P m₀_face) := by
          simp [liftEps, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C]
        rw [this, coeff_liftEps, hlin0.1, Polynomial.C_0]
      · simp only [update_of_ne hv, Polynomial.algebraMap_eq]; exact hfull.2.1 v)
    (fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simp only [update_self, hlay_v₀, d₀_0, ite_eq_left rfl, Polynomial.algebraMap_eq]
        have : liftEps (-S.c10P m₀_face) - Polynomial.C (Polynomial.C τ₀) * liftEps (S.c11P m₀_face) =
            liftEps (-S.c10P m₀_face - Polynomial.C τ₀ * S.c11P m₀_face) := by
          simp [liftEps, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C]
        rw [this, coeff_liftEps, hlin0.2, Polynomial.C_mul]
      · simp only [update_of_ne hv, d₀_0, ite_eq_right hv, Polynomial.algebraMap_eq]; exact hfull.2.2 v)
  have hprod_d₀_0 : (∏ v : Vertex 4, d₀_0 v ^ 1) =
      Polynomial.C α₀ * ∏ q ∈ Finset.univ.erase q₀,
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j_face.succAbove q) u)) := by
    let S3 : Finset (Vertex 4) := Finset.univ.image lagW3
    rw [← Finset.prod_subset (Finset.subset_univ S3) (fun v _ hv ↦ by
      have hne3 : Cube.weight v ≠ 3 := fun h3 ↦ hv (Finset.mem_image.mpr
        ⟨lagW3Idx v, Finset.mem_univ _, lagW3_lagW3Idx h3⟩)
      have hnev : v ≠ v₀ := fun h ↦ hne3 (h ▸ hw3)
      simp [d₀_0, hne3, hnev])]
    rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective_spa h)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
    congr 1
    · simp [d₀_0, v₀]
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      have hnev : lagW3 q ≠ v₀ := fun h ↦ hne (lagW3_injective_spa h)
      simp [d₀_0, hnev, weight_lagW3_spa q, lagW3Idx_lagW3_spa q]
  -- 2. Taylor orders of `a1` and `ΔP`: use `N'' = update N' v₀ (C (C (layU v₀)))`!
  let N'' := update (spaNFull R m₀ r u j_face) v₀ (Polynomial.C (Polynomial.C (layUProf R m₀ v₀)))
  let D' := update (spaDFull R m₀ r u j_face) v₀ 1
  have hcle_deg0 (M : ℕ) (G : MvPolynomial (Vertex 4) K) (hG0 : G.degreeOf v₀ = 0) :
      clearedEvalPow M G (update (spaNFull R m₀ r u j_face) v₀ 0) D' =
        clearedEvalPow M G N'' D' := by
    unfold clearedEvalPow
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    refine congrArg (algebraMap K _ (G.coeff s) * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
    by_cases hv : v = v₀
    · subst hv
      have hs0 : s v₀ = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v₀ hs).trans_eq hG0)
      rw [hs0, pow_zero, pow_zero]
    · dsimp only [N'']; rw [update_of_ne hv, update_of_ne hv]
  let d₀' : Vertex 4 → Polynomial K := fun v ↦
    if v = v₀ then 1
    else if Cube.weight v = 3 then
      Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j_face.succAbove (lagW3Idx v)) u))
    else 1
  let J' : Vertex 4 → K := update (offPoleMap R m₀ j_face u) v₀ 0
  have hJ'_eq (G : MvPolynomial (Vertex 4) K) (hG0 : G.degreeOf v₀ = 0) (d : ℕ) :
      eval J' (homogPartBT d (shiftPolyBT (layUProf R m₀) G)) =
        eval (offPoleMap R m₀ j_face u) (homogPartBT d (shiftPolyBT (layUProf R m₀) G)) := by
    have hd0 : (homogPartBT d (shiftPolyBT (layUProf R m₀) G)).degreeOf v₀ = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le_db_spa d _ v₀).trans
        ((degreeOf_shiftPolyBT_le _ v₀ _).trans_eq hG0))
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd0 (fun v hv ↦ by simp [J', update_of_ne hv])
  have hD'_0 : ∀ v : Vertex 4, (D' v).coeff 0 = d₀' v := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; dsimp only [D', d₀']; rw [update_self, ite_eq_left rfl]; simp
    · dsimp only [D', d₀']; rw [update_of_ne hv, ite_eq_right hv]; exact hfull.1 v
  have hH'_0 : ∀ v : Vertex 4,
      (N'' v - Polynomial.C (Polynomial.C (layUProf R m₀ v)) * D' v).coeff 0 = 0 := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; dsimp only [N'', D']; rw [update_self, update_self]; simp
    · dsimp only [N'', D']; rw [update_of_ne hv, update_of_ne hv]; exact hfull.2.1 v
  have hH'_1 : ∀ v : Vertex 4,
      (N'' v - Polynomial.C (Polynomial.C (layUProf R m₀ v)) * D' v).coeff 1 =
        d₀' v * Polynomial.C (J' v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; dsimp only [N'', D', J']; rw [update_self, update_self, update_self]; simp
    · dsimp only [N'', D', d₀', J']
      rw [update_of_ne hv, update_of_ne hv, update_of_ne hv, ite_eq_right hv]
      exact hfull.2.2 v
  have ha1_van : ∀ n ≤ kA,
      (Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) *
        clearedEvalPow 1 (pderiv v₀ (pderiv top4V R))
          (update (spaNFull R m₀ r u j_face) v₀ 0) D').coeff n = 0 := by
    intro n hn
    rw [hcle_deg0 1 _ (degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V v₀ R).trans (hMA v₀)))]
    have ha1_lt : ∀ m < kA - 1, (clearedEvalPow 1 (pderiv v₀ (pderiv top4V R)) N'' D').coeff m = 0 := by
      exact (clearedEvalPow_taylor_coeff 1 (kA - 1) (layUProf R m₀) J'
        (fun v ↦ (pderiv_degreeOf_le_bt v₀ v _).trans ((pderiv_degreeOf_le_bt top4V v R).trans (hMA v)))
        (fun j hj ↦ homogPartBT_shiftPolyBT_pderiv_lt_zero _ hA_ne v₀ (by omega))
        N'' D' d₀' hD'_0
        (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hH'_0 v)
        (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hH'_1 v)).1
    rw [mul_assoc, Polynomial.coeff_X_pow_mul']
    split_ifs with hge
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n - (r - 1) := Finset.mem_antidiagonal.mp hab
      rw [ha1_lt ab.2 (by omega), mul_zero]
    · rfl
  have hΔ_t := clearedEvalPow_taylor_coeff 2 kΔ (layUProf R m₀) J'
    (wronskianSlot_deg_le_two hMA v₀)
    (fun j hj ↦ homogPartBT_lt_minOrderAt_eq_zero _ hΔ_ne hj)
    N'' D' d₀' hD'_0
    (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hH'_0 v)
    (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hH'_1 v)
  have hprod_d₀' : (∏ v : Vertex 4, d₀' v ^ 2) =
      (∏ q ∈ Finset.univ.erase q₀,
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j_face.succAbove q) u))) ^ 2 := by
    let S3 : Finset (Vertex 4) := Finset.univ.image lagW3
    rw [← Finset.prod_subset (Finset.subset_univ S3) (fun v _ hv ↦ by
      have hne3 : Cube.weight v ≠ 3 := fun h3 ↦ hv (Finset.mem_image.mpr
        ⟨lagW3Idx v, Finset.mem_univ _, lagW3_lagW3Idx h3⟩)
      have hnev : v ≠ v₀ := fun h ↦ hne3 (h ▸ hw3)
      simp [d₀', hne3, hnev])]
    rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective_spa h)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
      show d₀' (lagW3 q₀) ^ 2 = 1 by simp [d₀', v₀], one_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
    have hnev : lagW3 q ≠ v₀ := fun h ↦ hne (lagW3_injective_spa h)
    simp [d₀', hnev, weight_lagW3_spa q, lagW3Idx_lagW3_spa q]
  refine ⟨hA0_t.1, ?_, ha1_van, ?_, ?_⟩
  · rw [hA0_t.2, hprod_d₀_0]; rfl
  · intro n hn
    rw [hcle_deg0 2 _ (wronskianSlot_deg_v0_top hMA v₀).1, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
    rw [hΔ_t.1 ab.2 (by omega), mul_zero]
  · rw [hcle_deg0 2 _ (wronskianSlot_deg_v0_top hMA v₀).1, Polynomial.coeff_mul,
      Finset.sum_eq_single (0, kΔ)]
    · rw [coeff_liftEps, hp.1, hΔ_t.2, hprod_d₀',
        hJ'_eq _ (wronskianSlot_deg_v0_top hMA v₀).1 kΔ, Polynomial.algebraMap_eq]
      ring
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = kΔ := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < kΔ := by
        rcases ab with ⟨a, b⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne
        omega
      rw [hΔ_t.1 ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add kΔ)) hnot
where
  degreeOf_homogPartBT_le_db_spa (d : ℕ) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
      (homogPartBT d P).degreeOf v ≤ P.degreeOf v := by
    classical
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : (homogPartBT d P).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_homogPartBT] at hne
    split_ifs at hne with hmd
    · exact monomial_le_degreeOf v (mem_support_iff.mpr hne)
    · exact absurd rfl hne

/-- **Master Pointwise Theorem SPA (`r ≥ 3`):**
if at a single 5-cube vector `u : Vertex 5 → K`, face `m₀_face` has a distinct pole from all other
4 faces, `D_r(L_{m₀_face} u) ≠ 0`, `A_{k_A}(J_{m₀_face} u) ≠ 0`, `A_{k_A}(J_j u) ≠ 0`, and
`(Δ_{q₀})_{k_Δ}(J_j u) ≠ 0` (where `j.succAbove q₀ = m₀_face`), then **`False`**. -/
theorem thm_SPA_pointwise [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hIrr : Irreducible R) (hFS : FullSupport R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (j_face : Fin 5) (q₀ : Fin 4) (u : Vertex 5 → K)
    (hsep : ∀ m : Fin 5, m ≠ j_face.succAbove q₀ →
      poleC R m₀ m u ≠ poleC R m₀ (j_face.succAbove q₀) u)
    (hDr_ne : eval (lowVec (j_face.succAbove q₀) u)
      (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))) ≠ 0)
    (hAm0_ne : eval (offPoleMap R m₀ (j_face.succAbove q₀) u)
      (homogPartBT (minOrderAt (layUProf R m₀) (pderiv_ne_zero_of_fullSupport hMA hFS top4V))
        (shiftPolyBT (layUProf R m₀) (pderiv top4V R))) ≠ 0)
    (hAj_ne : eval (offPoleMap R m₀ j_face u)
      (homogPartBT (minOrderAt (layUProf R m₀) (pderiv_ne_zero_of_fullSupport hMA hFS top4V))
        (shiftPolyBT (layUProf R m₀) (pderiv top4V R))) ≠ 0)
    (hΔj_ne : eval (offPoleMap R m₀ j_face u)
      (homogPartBT (minOrderAt (layUProf R m₀)
        (wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q₀)))
        (shiftPolyBT (layUProf R m₀) (wronskianSlot R (lagW3 q₀)))) ≠ 0) :
    False := by
  set m₀_face := j_face.succAbove q₀
  set v₀ := lagW3 q₀
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set t₀ := poleC R m₀ m₀_face u
  set hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q₀)
  set kA := minOrderAt (layUProf R m₀) hA_ne
  set kΔ := minOrderAt (layUProf R m₀) hΔ_ne
  have hcross := spa_cross_eq_zero hMA hcons hΔ hα₀ (by omega) hD_lt u m₀_face j_face
  have hsp := spa_face_split_slot hMA hΔ hα₀ hr hD_lt u j_face q₀
  set N0 := update (spaNFull R m₀ r u j_face) v₀ (liftEps (-S.c10P m₀_face))
  set D0 := update (spaDFull R m₀ r u j_face) v₀ (liftEps (S.c11P m₀_face))
  set N' := update (spaNFull R m₀ r u j_face) v₀ 0
  set D' := update (spaDFull R m₀ r u j_face) v₀ 1
  set A0 := clearedEvalPow 1 (pderiv top4V R) N0 D0
  set B0 := clearedEvalPow 1 (killVarBT top4V R) N0 D0
  set a1 := clearedEvalPow 1 (pderiv v₀ (pderiv top4V R)) N' D'
  set b1 := clearedEvalPow 1 (pderiv v₀ (killVarBT top4V R)) N' D'
  set ΔP := liftEps (S.c11P m₀_face) * clearedEvalPow 2 (wronskianSlot R v₀) N' D'
  set Am0 := spaAFull R m₀ r u m₀_face
  set Bm0 := spaBFull R m₀ r u m₀_face
  set W := Bm0 * A0 - B0 * Am0
  set G := S.ATilde m₀_face * A0 + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * a1
  set H := -(Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * Am0 * ΔP)
  -- Exact 1-line `ring` identity (★): `G * W = H`!
  have hGW : G * W = H := by
    have hA_eq : spaAFull R m₀ r u j_face = G := hsp.1
    have hB_eq : spaBFull R m₀ r u j_face =
        S.ATilde m₀_face * B0 + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * b1 := hsp.2.1
    have hW_eq : B0 * a1 - b1 * A0 = ΔP := hsp.2.2
    rw [hA_eq, hB_eq] at hcross
    dsimp only [W, G, H]
    linear_combination A0 * hcross - (Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP m₀_face) * Am0) * hW_eq
  -- Taylor orders of `Am0`, `G`, and `H`!
  have hfull_m0 := spaFull_taylor_hyp hMA hΔ hα₀ hr hD_lt u m₀_face
  have hAm0_t := clearedEvalPow_taylor_coeff 1 kA (layUProf R m₀) (offPoleMap R m₀ m₀_face u)
    (fun v ↦ (pderiv_degreeOf_le_bt top4V v R).trans (hMA v))
    (fun j hj ↦ homogPartBT_lt_minOrderAt_eq_zero _ hA_ne hj)
    (spaNFull R m₀ r u m₀_face) (spaDFull R m₀ r u m₀_face) _
    hfull_m0.1
    (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hfull_m0.2.1 v)
    (fun v ↦ by rw [Polynomial.algebraMap_eq]; exact hfull_m0.2.2 v)
  have hAm0_lt : ∀ n < kA, Am0.coeff n = 0 := hAm0_t.1
  have hAm0_kA : Am0.coeff kA =
      (∏ v : Vertex 4, (if Cube.weight v = 3 then
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (m₀_face.succAbove (lagW3Idx v)) u))
      else 1) ^ 1) * Polynomial.C (eval (offPoleMap R m₀ m₀_face u)
        (homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R)))) := by
    rw [Polynomial.algebraMap_eq] at hAm0_t
    exact hAm0_t.2
  have hst := spa_split_taylor_orders hMA hIrr hFS hΔ hα₀ hr hD_lt u j_face q₀
  have hp := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u m₀_face
  -- Helper: `(∏ q, ...).eval t₀ ≠ 0` whenever every factor's face ≠ `m₀_face`!
  have hprod_eval_ne (S_q : Finset (Fin 4)) (k' : Fin 5)
      (hdisj : ∀ q ∈ S_q, k'.succAbove q ≠ m₀_face) :
      (∏ q ∈ S_q, (Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (k'.succAbove q) u)))).eval t₀ ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero 2 hα₀) (sub_ne_zero.mpr (Ne.symm (hsep _ (hdisj q hq))))
  -- Order of `G`: vanishes `< kA`, and `G.coeff kA = (ATilde m₀_face).coeff 0 * A0.coeff kA ≠ 0`!
  have hG_lt : ∀ n < kA, G.coeff n = 0 := by
    intro n hn
    dsimp only [G]
    rw [Polynomial.coeff_add, hst.2.2.1 n (by omega), add_zero, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
    rw [hst.1 ab.2 (by omega), mul_zero]
  have hG_kA : G.coeff kA =
      Polynomial.C α₀ * (Polynomial.X - Polynomial.C t₀) * A0.coeff kA := by
    dsimp only [G]
    rw [Polynomial.coeff_add, hst.2.2.1 kA le_rfl, add_zero, Polynomial.coeff_mul,
      Finset.sum_eq_single (0, kA)]
    · rw [hp.2.2.1]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = kA := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < kA := by
        rcases ab with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
      rw [hst.1 ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add kA)) hnot
  have hA0_ne : A0.coeff kA ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval t₀) h0
    rw [hst.2.1, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_zero] at hev
    have hne := mul_ne_zero (mul_ne_zero hα₀ (hprod_eval_ne (Finset.univ.erase q₀) j_face (fun q hq heq ↦
      (Finset.mem_erase.mp hq).1 (j_face.succAbove_right_injective heq)))) hAj_ne
    exact hne hev
  have hG_ne : G.coeff kA ≠ 0 := by
    rw [hG_kA]
    refine mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hα₀) ?_) hA0_ne
    exact Polynomial.X_sub_C_ne_zero t₀
  -- Order of `H`: vanishes `< (r - 1) + kA + kΔ`, and `H.coeff ((r - 1) + kA + kΔ)` evaluates to `≠ 0` at `t₀`!
  set h₀ := (r - 1) + (kA + kΔ)
  have hH_lt : ∀ n < h₀, H.coeff n = 0 := by
    intro n hn
    dsimp only [H]
    rw [Polynomial.coeff_neg, mul_assoc, mul_assoc, Polynomial.coeff_X_pow_mul']
    split_ifs with hge
    · rw [neg_eq_zero, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n - (r - 1) := Finset.mem_antidiagonal.mp hab
      have h0 : (Am0 * ΔP).coeff ab.2 = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun cd hcd ↦ ?_
        have hsum2 : cd.1 + cd.2 = ab.2 := Finset.mem_antidiagonal.mp hcd
        by_cases h1 : cd.1 < kA
        · rw [hAm0_lt cd.1 h1, zero_mul]
        · rw [hst.2.2.2.1 cd.2 (by omega), mul_zero]
      rw [h0, mul_zero]
    · simp
  have hH_h0 : H.coeff h₀ =
      Polynomial.C (eval (lowVec m₀_face u) (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R)))) *
        (Am0.coeff kA * ΔP.coeff kΔ) := by
    dsimp only [H, h₀]
    rw [Polynomial.coeff_neg, mul_assoc, mul_assoc, add_comm (r - 1), Polynomial.coeff_X_pow_mul]
    have hAmΔ_lt : ∀ m < kA + kΔ, (Am0 * ΔP).coeff m = 0 := fun m hm ↦ by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      have hsum2 : cd.1 + cd.2 = m := Finset.mem_antidiagonal.mp hcd
      by_cases h1 : cd.1 < kA
      · rw [hAm0_lt cd.1 h1, zero_mul]
      · rw [hst.2.2.2.1 cd.2 (by omega), mul_zero]
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, kA + kΔ)]
    · rw [coeff_liftEps, Polynomial.coeff_neg, hp.2.2.2.1, map_neg, neg_mul, neg_neg]
      congr 1
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (kA, kΔ)]
      · intro cd hcd hne
        have hsum2 : cd.1 + cd.2 = kA + kΔ := Finset.mem_antidiagonal.mp hcd
        rcases lt_trichotomy cd.1 kA with h1 | h1 | h1
        · rw [hAm0_lt cd.1 h1, zero_mul]
        · exfalso; apply hne; exact Prod.ext h1 (by omega)
        · rw [hst.2.2.2.1 cd.2 (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : kA + kΔ = kA + kΔ)) hnot
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = kA + kΔ := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < kA + kΔ := by
        rcases ab with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
      rw [hAmΔ_lt ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hnot
  have hH_eval_ne : (H.coeff h₀).eval t₀ ≠ 0 := by
    rw [hH_h0, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hAm0_kA, prod_d0_face, hst.2.2.2.2]
    simp only [pow_one, Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
    have hp1 := hprod_eval_ne Finset.univ m₀_face (fun q _ heq ↦ m₀_face.succAbove_ne q heq)
    have hp2 := hprod_eval_ne (Finset.univ.erase q₀) j_face (fun q hq heq ↦
      (Finset.mem_erase.mp hq).1 (j_face.succAbove_right_injective heq))
    exact mul_ne_zero hDr_ne
      (mul_ne_zero (mul_ne_zero hp1 hAm0_ne) (mul_ne_zero (mul_ne_zero hα₀ (pow_ne_zero 2 hp2)) hΔj_ne))
  have hH_ne : H.coeff h₀ ≠ 0 := fun h0' ↦ hH_eval_ne (by rw [h0', Polynomial.eval_zero])
  obtain ⟨w₀, _, hlead⟩ := minDeg_mul_eq hG_lt hG_ne hH_lt hH_ne hGW
  have hev := congrArg (Polynomial.eval t₀) hlead
  rw [hG_kA, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
    sub_self, mul_zero, zero_mul, zero_mul] at hev
  exact hH_eval_ne hev.symm

/-- **Theorem SPA — Gen 1B (Zero-Equation Single-Pole Annihilation, ALL `r ≥ 3`):**
if `m₀_face` is a singleton `poleC`-class, `offPoleMap R m₀ j_face` is surjective onto all non-top
vectors (`rank = 15`), `A_{k_A} ∘ offPoleMap R m₀ m₀_face` does not vanish identically, and
`D_r ≠ 0`, then **`False`**. -/
theorem thm_SPA_gen1B [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hIrr : Irreducible R) (hFS : FullSupport R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R)) ≠ 0)
    (j_face : Fin 5) (q₀ : Fin 4)
    (hsep : ∀ m : Fin 5, m ≠ j_face.succAbove q₀ →
      ∃ u : Vertex 5 → K, poleC R m₀ m u ≠ poleC R m₀ (j_face.succAbove q₀) u)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ j_face u v = y v)
    (hAm0 : ∃ u : Vertex 5 → K,
      eval (offPoleMap R m₀ (j_face.succAbove q₀) u)
        (homogPartBT (minOrderAt (layUProf R m₀) (pderiv_ne_zero_of_fullSupport hMA hFS top4V))
          (shiftPolyBT (layUProf R m₀) (pderiv top4V R))) ≠ 0) :
    False := by
  classical
  set m₀_face := j_face.succAbove q₀
  set v₀ := lagW3 q₀
  set hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q₀)
  set kA := minOrderAt (layUProf R m₀) hA_ne
  set kΔ := minOrderAt (layUProf R m₀) hΔ_ne
  set A_lead := homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
  set Δ_lead := homogPartBT kΔ (shiftPolyBT (layUProf R m₀) (wronskianSlot R v₀))
  set D_r := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
  -- Build the 5 nonzero polynomials in `MvPolynomial (Vertex 5) K`!
  let pSep : MvPolynomial (Vertex 5) K :=
    ∏ m ∈ Finset.univ.erase m₀_face, (poleCPoly R m₀ m - poleCPoly R m₀ m₀_face)
  let pDr : MvPolynomial (Vertex 5) K :=
    aeval (fun v : Vertex 4 ↦ if v = bot4V ∨ v = top4V then 0 else X (Fin.insertNth m₀_face false v)) D_r
  let pAm0 : MvPolynomial (Vertex 5) K := offPolePoly R m₀ m₀_face A_lead
  let pAj : MvPolynomial (Vertex 5) K := offPolePoly R m₀ j_face A_lead
  let pΔj : MvPolynomial (Vertex 5) K := offPolePoly R m₀ j_face Δ_lead
  have hpSep_ne : pSep ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
    obtain ⟨u, hu⟩ := hsep m (Finset.mem_erase.mp hm).1
    have h := congrArg (eval u) h0
    rw [map_sub, eval_poleCPoly, eval_poleCPoly, map_zero] at h
    exact hu (sub_eq_zero.mp h)
  have hpDr_ev (u : Vertex 5 → K) : eval u pDr = eval (lowVec m₀_face u) D_r := by
    dsimp only [pDr]
    induction D_r using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, ih]; congr 1
      unfold lowVec; split_ifs <;> simp
  have hpDr_ne : pDr ≠ 0 := by
    have hex : ∃ y : Vertex 4 → K, eval y D_r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hDr_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    rcases hex with ⟨y, hy⟩
    let u : Vertex 5 → K := fun w ↦ if w m₀_face = false then y (Fin.removeNth m₀_face w) else 0
    intro h0
    have hev := congrArg (eval u) h0
    rw [hpDr_ev, map_zero] at hev
    have hbt := botTopDisc_deg_bot_top hMA
    have hbot0 : D_r.degreeOf bot4V = 0 := by
      have : (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))).degreeOf bot4V ≤
          (shiftPolyBT (midProf m₀) (botTopDisc R)).degreeOf bot4V := by
        classical
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
        split_ifs at hne with hmr
        · exact monomial_le_degreeOf bot4V (mem_support_iff.mpr hne)
        · exact absurd rfl hne
      exact Nat.eq_zero_of_le_zero (this.trans ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
    have htop0 : D_r.degreeOf top4V = 0 := by
      have : (homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))).degreeOf top4V ≤
          (shiftPolyBT (midProf m₀) (botTopDisc R)).degreeOf top4V := by
        classical
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
        split_ifs at hne with hmr
        · exact monomial_le_degreeOf top4V (mem_support_iff.mpr hne)
        · exact absurd rfl hne
      exact Nat.eq_zero_of_le_zero (this.trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
    have heq_ev : eval (lowVec m₀_face u) D_r = eval y D_r := by
      have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hbot0
        (f := lowVec m₀_face u) (g := update (lowVec m₀_face u) bot4V (y bot4V))
        (fun v hv ↦ by rw [update_of_ne hv])
      have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop0
        (f := update (lowVec m₀_face u) bot4V (y bot4V)) (g := y)
        (fun v hv ↦ by
          by_cases hvb : v = bot4V
          · subst hvb; simp
          · rw [update_of_ne hvb]
            simp [lowVec, hvb, hv, u])
      exact h1.trans h2
    exact hy (heq_ev.symm.trans hev)
  have hpAm0_ne : pAm0 ≠ 0 := by
    obtain ⟨u, hu⟩ := hAm0
    intro h0
    have h := congrArg (eval u) h0
    rw [eval_offPolePoly, map_zero] at h
    exact hu h
  have hsurj_pull_ne (G : MvPolynomial (Vertex 4) K) (hGne : G ≠ 0) (hGtop : G.degreeOf top4V = 0) :
      offPolePoly R m₀ j_face G ≠ 0 := by
    have hex : ∃ y : Vertex 4 → K, eval y G ≠ 0 := by
      by_contra hall; push Not at hall
      exact hGne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    rcases hex with ⟨y, hy⟩
    obtain ⟨u, hu⟩ := hsurj_j y
    intro h0
    have h := congrArg (eval u) h0
    rw [eval_offPolePoly, map_zero] at h
    have heq := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hGtop hu
    exact hy (heq.symm.trans h)
  have hA_lead_top : A_lead.degreeOf top4V = 0 := by
    have h1 : (homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R))).degreeOf top4V ≤
        (shiftPolyBT (layUProf R m₀) (pderiv top4V R)).degreeOf top4V := by
      classical
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
      split_ifs at hne with hmd
      · exact monomial_le_degreeOf top4V (mem_support_iff.mpr hne)
      · exact absurd rfl hne
    exact Nat.eq_zero_of_le_zero (h1.trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  have hΔ_lead_top : Δ_lead.degreeOf top4V = 0 := by
    have h1 : (homogPartBT kΔ (shiftPolyBT (layUProf R m₀) (wronskianSlot R v₀))).degreeOf top4V ≤
        (shiftPolyBT (layUProf R m₀) (wronskianSlot R v₀)).degreeOf top4V := by
      classical
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
      split_ifs at hne with hmd
      · exact monomial_le_degreeOf top4V (mem_support_iff.mpr hne)
      · exact absurd rfl hne
    exact Nat.eq_zero_of_le_zero (h1.trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq
      (wronskianSlot_deg_v0_top hMA v₀).2))
  have hpAj_ne : pAj ≠ 0 := hsurj_pull_ne A_lead (minOrderAt_spec _ hA_ne) hA_lead_top
  have hpΔj_ne : pΔj ≠ 0 := hsurj_pull_ne Δ_lead (minOrderAt_spec _ hΔ_ne) hΔ_lead_top
  have hall_ne : pSep * pDr * pAm0 * pAj * pΔj ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpSep_ne hpDr_ne) hpAm0_ne) hpAj_ne) hpΔj_ne
  have hex_u : ∃ u : Vertex 5 → K, eval u (pSep * pDr * pAm0 * pAj * pΔj) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hall_ne (MvPolynomial.funext fun u ↦ by rw [map_zero]; exact hall u)
  rcases hex_u with ⟨u, hu⟩
  simp only [map_mul] at hu
  have hu5 := right_ne_zero_of_mul hu
  have hu14 := left_ne_zero_of_mul hu
  have hu4 := right_ne_zero_of_mul hu14
  have hu13 := left_ne_zero_of_mul hu14
  have hu3 := right_ne_zero_of_mul hu13
  have hu12 := left_ne_zero_of_mul hu13
  have hu2 := right_ne_zero_of_mul hu12
  have hu1 := left_ne_zero_of_mul hu12
  rw [hpDr_ev] at hu2
  rw [eval_offPolePoly] at hu3 hu4 hu5
  have hsep_u : ∀ m : Fin 5, m ≠ m₀_face → poleC R m₀ m u ≠ poleC R m₀ m₀_face u := by
    intro m hm
    dsimp only [pSep] at hu1
    rw [map_prod] at hu1
    have hfac := (Finset.prod_ne_zero_iff.mp hu1) m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    rw [map_sub, eval_poleCPoly, eval_poleCPoly] at hfac
    exact sub_ne_zero.mp hfac
  exact thm_SPA_pointwise hMA hcons hIrr hFS hΔ hα₀ hr hD_lt j_face q₀ u hsep_u hu2 hu3 hu4 hu5

/-- **Theorem SPA (Zero-Equation Single-Pole Annihilation, ALL `r ≥ 3`, 100% Unconditional):**
if `m₀_face = j_face.succAbove q₀` is a singleton `poleC`-class and BOTH `offPoleMap R m₀ m₀_face`
and `offPoleMap R m₀ j_face` are surjective onto non-top `Vertex 4 → K` (`rank = 15`), and
`D_r ≠ 0`, then **`False`**. -/
theorem thm_SPA_of_surj [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hIrr : Irreducible R) (hFS : FullSupport R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R)) ≠ 0)
    (j_face : Fin 5) (q₀ : Fin 4)
    (hsep : ∀ m : Fin 5, m ≠ j_face.succAbove q₀ →
      ∃ u : Vertex 5 → K, poleC R m₀ m u ≠ poleC R m₀ (j_face.succAbove q₀) u)
    (hsurj_m0 : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ (j_face.succAbove q₀) u v = y v)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ j_face u v = y v) :
    False := by
  set hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set kA := minOrderAt (layUProf R m₀) hA_ne
  set A_lead := homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
  have hA_lead_ne : A_lead ≠ 0 := minOrderAt_spec _ hA_ne
  have hA_lead_top : A_lead.degreeOf top4V = 0 := by
    have h1 : A_lead.degreeOf top4V ≤ (shiftPolyBT (layUProf R m₀) (pderiv top4V R)).degreeOf top4V := by
      classical
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
      split_ifs at hne with hmd
      · exact monomial_le_degreeOf top4V (mem_support_iff.mpr hne)
      · exact absurd rfl hne
    exact Nat.eq_zero_of_le_zero (h1.trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  have hAm0 : ∃ u : Vertex 5 → K, eval (offPoleMap R m₀ (j_face.succAbove q₀) u) A_lead ≠ 0 := by
    have hex : ∃ y : Vertex 4 → K, eval y A_lead ≠ 0 := by
      by_contra hall; push Not at hall
      exact hA_lead_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    rcases hex with ⟨y, hy⟩
    obtain ⟨u, hu⟩ := hsurj_m0 y
    refine ⟨u, ?_⟩
    change eval₂ (RingHom.id K) (offPoleMap R m₀ (j_face.succAbove q₀) u) A_lead ≠ 0
    rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hA_lead_top hu]
    exact hy
  exact thm_SPA_gen1B hMA hcons hIrr hFS hΔ hα₀ hr hD_lt hDr_ne j_face q₀ hsep hsurj_j hAm0

/-! ### Section 5: Theorem SPA-2 (Size-2 `poleC`-Class Coordinate Kill & `r = 7` Annihilation) -/

private theorem eval_eq_zero_of_sq_mul_eq_lin {G W H : Polynomial (Polynomial K)}
    {g₀ h₀ : ℕ} {t₀ : K} {G0 S0 : Polynomial K}
    (hG_lt : ∀ n < g₀, G.coeff n = 0)
    (hG_eq : G.coeff g₀ = (Polynomial.X - Polynomial.C t₀) ^ 2 * G0)
    (hG_ne : G.coeff g₀ ≠ 0)
    (hH_lt : ∀ n < h₀, H.coeff n = 0)
    (hH_eq : H.coeff h₀ = (Polynomial.X - Polynomial.C t₀) * S0)
    (heq : G * W = H) :
    S0.eval t₀ = 0 := by
  by_cases hH0 : H.coeff h₀ = 0
  · rw [hH0] at hH_eq
    have hS0 : S0 = 0 := (mul_eq_zero.mp hH_eq.symm).resolve_left (Polynomial.X_sub_C_ne_zero t₀)
    rw [hS0, Polynomial.eval_zero]
  · obtain ⟨w₀, _, hlead⟩ := minDeg_mul_eq hG_lt hG_ne hH_lt hH0 heq
    rw [hG_eq, hH_eq, sq, mul_assoc, mul_assoc] at hlead
    have hcancel : (Polynomial.X - Polynomial.C t₀) * (G0 * W.coeff w₀) = S0 :=
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero t₀) hlead
    rw [← hcancel, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul]

/-- **Pointwise Theorem SPA-2 (`r ≥ 3`):**
on a size-2 `poleC`-class `{p.castSucc, p.succ}` where `poleC_i(u) = poleC_j(u) ≠ poleC_m(u)`
for all `m ∉ {i, j}` and `A_{k_A}(J_i u) ≠ 0`, `A_{k_A}(J_j u) ≠ 0`, the exact rational residue
identity `(SPA-2)` holds at `u`! -/
theorem thm_SPA2_pointwise [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hIrr : Irreducible R) (hFS : FullSupport R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (p : Fin 4) (u : Vertex 5 → K)
    (heq_p : poleC R m₀ p.castSucc u = poleC R m₀ p.succ u)
    (hsep : ∀ m : Fin 5, m ≠ p.castSucc → m ≠ p.succ →
      poleC R m₀ m u ≠ poleC R m₀ p.castSucc u)
    (hAi_ne : eval (offPoleMap R m₀ p.castSucc u)
      (homogPartBT (minOrderAt (layUProf R m₀) (pderiv_ne_zero_of_fullSupport hMA hFS top4V))
        (shiftPolyBT (layUProf R m₀) (pderiv top4V R))) ≠ 0)
    (hAj_ne : eval (offPoleMap R m₀ p.succ u)
      (homogPartBT (minOrderAt (layUProf R m₀) (pderiv_ne_zero_of_fullSupport hMA hFS top4V))
        (shiftPolyBT (layUProf R m₀) (pderiv top4V R))) ≠ 0) :
    let hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
    let hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) p)
    let A_lead := homogPartBT (minOrderAt (layUProf R m₀) hA_ne)
      (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
    let Δ_lead := homogPartBT (minOrderAt (layUProf R m₀) hΔ_ne)
      (shiftPolyBT (layUProf R m₀) (wronskianSlot R (lagW3 p)))
    let D_r := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
    (eval (offPoleMap R m₀ p.castSucc u) A_lead) ^ 2 *
      eval (offPoleMap R m₀ p.succ u) Δ_lead * eval (lowVec p.castSucc u) D_r =
    (eval (offPoleMap R m₀ p.succ u) A_lead) ^ 2 *
      eval (offPoleMap R m₀ p.castSucc u) Δ_lead * eval (lowVec p.succ u) D_r := by
  dsimp only
  set i : Fin 5 := p.castSucc
  set j : Fin 5 := p.succ
  have hij_slot : i.succAbove p = j := (by decide : ∀ p : Fin 4, p.castSucc.succAbove p = p.succ) p
  have hji_slot : j.succAbove p = i := (by decide : ∀ p : Fin 4, p.succ.succAbove p = p.castSucc) p
  set v₀ := lagW3 p
  set S := mkSPACurve R m₀ r u
  set α₀ := eval m₀ (allDegAlpha R)
  set t₀ := poleC R m₀ i u
  set hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) p)
  set kA := minOrderAt (layUProf R m₀) hA_ne
  set kΔ := minOrderAt (layUProf R m₀) hΔ_ne
  set A_lead := homogPartBT kA (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
  set Δ_lead := homogPartBT kΔ (shiftPolyBT (layUProf R m₀) (wronskianSlot R v₀))
  set D_r := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
  have hcross := spa_cross_eq_zero hMA hcons hΔ hα₀ (by omega) hD_lt u i j
  have hspi := spa_face_split_slot hMA hΔ hα₀ hr hD_lt u i p
  have hspj := spa_face_split_slot hMA hΔ hα₀ hr hD_lt u j p
  rw [hij_slot] at hspi
  rw [hji_slot] at hspj
  set A0i := clearedEvalPow 1 (pderiv top4V R)
    (update (spaNFull R m₀ r u i) v₀ (liftEps (-S.c10P j)))
    (update (spaDFull R m₀ r u i) v₀ (liftEps (S.c11P j)))
  set B0i := clearedEvalPow 1 (killVarBT top4V R)
    (update (spaNFull R m₀ r u i) v₀ (liftEps (-S.c10P j)))
    (update (spaDFull R m₀ r u i) v₀ (liftEps (S.c11P j)))
  set a1i := clearedEvalPow 1 (pderiv v₀ (pderiv top4V R))
    (update (spaNFull R m₀ r u i) v₀ 0) (update (spaDFull R m₀ r u i) v₀ 1)
  set b1i := clearedEvalPow 1 (pderiv v₀ (killVarBT top4V R))
    (update (spaNFull R m₀ r u i) v₀ 0) (update (spaDFull R m₀ r u i) v₀ 1)
  set ΔPi := liftEps (S.c11P j) * clearedEvalPow 2 (wronskianSlot R v₀)
    (update (spaNFull R m₀ r u i) v₀ 0) (update (spaDFull R m₀ r u i) v₀ 1)
  set A0j := clearedEvalPow 1 (pderiv top4V R)
    (update (spaNFull R m₀ r u j) v₀ (liftEps (-S.c10P i)))
    (update (spaDFull R m₀ r u j) v₀ (liftEps (S.c11P i)))
  set B0j := clearedEvalPow 1 (killVarBT top4V R)
    (update (spaNFull R m₀ r u j) v₀ (liftEps (-S.c10P i)))
    (update (spaDFull R m₀ r u j) v₀ (liftEps (S.c11P i)))
  set a1j := clearedEvalPow 1 (pderiv v₀ (pderiv top4V R))
    (update (spaNFull R m₀ r u j) v₀ 0) (update (spaDFull R m₀ r u j) v₀ 1)
  set b1j := clearedEvalPow 1 (pderiv v₀ (killVarBT top4V R))
    (update (spaNFull R m₀ r u j) v₀ 0) (update (spaDFull R m₀ r u j) v₀ 1)
  set ΔPj := liftEps (S.c11P i) * clearedEvalPow 2 (wronskianSlot R v₀)
    (update (spaNFull R m₀ r u j) v₀ 0) (update (spaDFull R m₀ r u j) v₀ 1)
  set Ai := spaAFull R m₀ r u i
  set Aj := spaAFull R m₀ r u j
  set W00 := B0i * A0j - B0j * A0i
  set G := Ai * Aj
  set H := Polynomial.X ^ (r - 1) *
    (Ai * A0i * liftEps (S.dTildeP i) * ΔPj - Aj * A0j * liftEps (S.dTildeP j) * ΔPi)
  -- Exact 1-line `ring` identity (★★): `G * W00 = H`!
  have hGW : G * W00 = H := by
    have hAi : Ai = S.ATilde j * A0i + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP j) * a1i := hspi.1
    have hBi : spaBFull R m₀ r u i = S.ATilde j * B0i + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP j) * b1i := hspi.2.1
    have hAj : Aj = S.ATilde i * A0j + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP i) * a1j := hspj.1
    have hBj : spaBFull R m₀ r u j = S.ATilde i * B0j + Polynomial.X ^ (r - 1) * liftEps (-S.dTildeP i) * b1j := hspj.2.1
    have hneg_i : liftEps (-S.dTildeP i) = -liftEps (S.dTildeP i) := by simp [liftEps]
    have hneg_j : liftEps (-S.dTildeP j) = -liftEps (S.dTildeP j) := by simp [liftEps]
    rw [hneg_j] at hAi hBi
    rw [hneg_i] at hAj hBj
    dsimp only [G, W00, H, ΔPi, ΔPj]
    rw [hAi, hBi, hAj, hBj] at hcross
    rw [hAi, hAj, ← hspi.2.2, ← hspj.2.2]
    linear_combination A0i * A0j * hcross
  -- Collect Taylor orders on faces `i` and `j`!
  have hsti := spa_split_taylor_orders hMA hIrr hFS hΔ hα₀ hr hD_lt u i p
  have hstj := spa_split_taylor_orders hMA hIrr hFS hΔ hα₀ hr hD_lt u j p
  rw [hij_slot] at hsti
  rw [hji_slot] at hstj
  have hpi := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u i
  have hpj := mkSPACurve_props hMA hΔ hα₀ (by omega) hD_lt u j
  have hprod_same :
      (∏ q ∈ Finset.univ.erase p,
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (i.succAbove q) u))) =
      ∏ q ∈ Finset.univ.erase p,
        Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (j.succAbove q) u)) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hsame : i.succAbove q = j.succAbove q :=
      (by decide : ∀ (p q : Fin 4), q ≠ p → p.castSucc.succAbove q = p.succ.succAbove q) p q hne
    rw [hsame]
  set prodRest : Polynomial K :=
    ∏ q ∈ Finset.univ.erase p,
      Polynomial.C (α₀ ^ 2) * (Polynomial.X - Polynomial.C (poleC R m₀ (i.succAbove q) u))
  have hprod_ne : prodRest.eval t₀ ≠ 0 := by
    dsimp only [prodRest]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have hne_i : i.succAbove q ≠ i := i.succAbove_ne q
      have hne_j : i.succAbove q ≠ j := fun h ↦
        (Finset.mem_erase.mp hq).1 (i.succAbove_right_injective (h.trans hij_slot.symm))
      exact mul_ne_zero (pow_ne_zero 2 hα₀) (sub_ne_zero.mpr (Ne.symm (hsep _ hne_i hne_j)))
  -- Leading terms of `Ai` and `Aj` at degree `kA`:
  have hAi_lt : ∀ n < kA, Ai.coeff n = 0 := fun n hn ↦ by
    rw [hspi.1, Polynomial.coeff_add, hsti.2.2.1 n (by omega), add_zero, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [hsti.1 ab.2 (by omega), mul_zero]
  have hAj_lt : ∀ n < kA, Aj.coeff n = 0 := fun n hn ↦ by
    rw [hspj.1, Polynomial.coeff_add, hstj.2.2.1 n (by omega), add_zero, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [hstj.1 ab.2 (by omega), mul_zero]
  have hAi_kA : Ai.coeff kA = Polynomial.C α₀ * (Polynomial.X - Polynomial.C t₀) * A0i.coeff kA := by
    rw [hspi.1, Polynomial.coeff_add, hsti.2.2.1 kA le_rfl, add_zero, Polynomial.coeff_mul,
      Finset.sum_eq_single (0, kA)]
    · rw [hpj.2.2.1, ← heq_p]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < kA := by
        rcases ab with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
      rw [hsti.1 ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add kA)) hnot
  have hAj_kA : Aj.coeff kA = Polynomial.C α₀ * (Polynomial.X - Polynomial.C t₀) * A0j.coeff kA := by
    rw [hspj.1, Polynomial.coeff_add, hstj.2.2.1 kA le_rfl, add_zero, Polynomial.coeff_mul,
      Finset.sum_eq_single (0, kA)]
    · rw [hpi.2.2.1]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < kA := by
        rcases ab with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
      rw [hstj.1 ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add kA)) hnot
  -- Order of `G = Ai * Aj` at `2 * kA`:
  have hG_lt : ∀ n < kA + kA, G.coeff n = 0 := fun n hn ↦ by
    dsimp only [G]; rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < kA
    · rw [hAi_lt ab.1 h1, zero_mul]
    · rw [hAj_lt ab.2 (by omega), mul_zero]
  have hG_lead : G.coeff (kA + kA) =
      (Polynomial.X - Polynomial.C t₀) ^ 2 *
        (Polynomial.C (α₀ ^ 2) * A0i.coeff kA * A0j.coeff kA) := by
    dsimp only [G]; rw [Polynomial.coeff_mul, Finset.sum_eq_single (kA, kA)]
    · rw [hAi_kA, hAj_kA, sq, Polynomial.C_pow]; ring
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      rcases lt_trichotomy ab.1 kA with h1 | h1 | h1
      · rw [hAi_lt ab.1 h1, zero_mul]
      · exfalso; apply hne; exact Prod.ext h1 (by omega)
      · rw [hAj_lt ab.2 (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : kA + kA = kA + kA)) hnot
  have hA0i_ev : (A0i.coeff kA).eval t₀ ≠ 0 := by
    rw [hsti.2.1, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    exact mul_ne_zero (mul_ne_zero hα₀ hprod_ne) hAi_ne
  have hA0j_ev : (A0j.coeff kA).eval t₀ ≠ 0 := by
    rw [hstj.2.1, ← hprod_same, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C]
    exact mul_ne_zero (mul_ne_zero hα₀ hprod_ne) hAj_ne
  have hG_ne : G.coeff (kA + kA) ≠ 0 := by
    rw [hG_lead]
    refine mul_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero t₀)) ?_
    intro h0
    have hev := congrArg (Polynomial.eval t₀) h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα₀) hA0i_ev) hA0j_ev hev
  -- Order of `H` at `(r - 1) + (kA + kA + kΔ)`:
  set h₀ := (r - 1) + (kA + kA + kΔ)
  have hterm_lt (P₁ P₂ P₃ P₄ : Polynomial (Polynomial K))
      (h1 : ∀ n < kA, P₁.coeff n = 0) (h2 : ∀ n < kA, P₂.coeff n = 0)
      (h4 : ∀ n < kΔ, P₄.coeff n = 0) :
      (∀ m < kA + kA + kΔ, (P₁ * P₂ * P₃ * P₄).coeff m = 0) ∧
      (P₁ * P₂ * P₃ * P₄).coeff (kA + kA + kΔ) =
        P₁.coeff kA * P₂.coeff kA * P₃.coeff 0 * P₄.coeff kΔ := by
    have h12_lt : ∀ m < kA + kA, (P₁ * P₂).coeff m = 0 := fun m hm ↦ by
      rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h : ab.1 < kA
      · rw [h1 ab.1 h, zero_mul]
      · rw [h2 ab.2 (by omega), mul_zero]
    have h12_eq : (P₁ * P₂).coeff (kA + kA) = P₁.coeff kA * P₂.coeff kA := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (kA, kA)]
      · intro ab hab hne; have hsum := Finset.mem_antidiagonal.mp hab
        rcases lt_trichotomy ab.1 kA with h | h | h
        · rw [h1 ab.1 h, zero_mul]
        · exfalso; apply hne; exact Prod.ext h (by omega)
        · rw [h2 ab.2 (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : kA + kA = kA + kA)) hnot
    have h123_lt : ∀ m < kA + kA, (P₁ * P₂ * P₃).coeff m = 0 := fun m hm ↦ by
      rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      rw [h12_lt ab.1 (by omega), zero_mul]
    have h123_eq : (P₁ * P₂ * P₃).coeff (kA + kA) = P₁.coeff kA * P₂.coeff kA * P₃.coeff 0 := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (kA + kA, 0)]
      · rw [h12_eq]
      · intro ab hab hne; have hsum := Finset.mem_antidiagonal.mp hab
        have hlt : ab.1 < kA + kA := by
          rcases ab with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
        rw [h12_lt ab.1 hlt, zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) hnot
    constructor
    · intro m hm; rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h : ab.1 < kA + kA
      · rw [h123_lt ab.1 h, zero_mul]
      · rw [h4 ab.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul, Finset.sum_eq_single (kA + kA, kΔ)]
      · rw [h123_eq]
      · intro ab hab hne; have hsum := Finset.mem_antidiagonal.mp hab
        rcases lt_trichotomy ab.1 (kA + kA) with h | h | h
        · rw [h123_lt ab.1 h, zero_mul]
        · exfalso; apply hne; exact Prod.ext h (by omega)
        · rw [h4 ab.2 (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (kA + kA) + kΔ = kA + kA + kΔ)) hnot
  have ht1 := hterm_lt Ai A0i (liftEps (S.dTildeP i)) ΔPj hAi_lt hsti.1 hstj.2.2.2.1
  have ht2 := hterm_lt Aj A0j (liftEps (S.dTildeP j)) ΔPi hAj_lt hstj.1 hsti.2.2.2.1
  have hH_lt : ∀ n < h₀, H.coeff n = 0 := fun n hn ↦ by
    dsimp only [H, h₀]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hge
    · rw [Polynomial.coeff_sub, ht1.1 _ (by omega), ht2.1 _ (by omega), sub_self]
    · rfl
  let S0 : Polynomial K :=
    Polynomial.C α₀ * ((A0i.coeff kA) ^ 2 * Polynomial.C (eval (lowVec i u) D_r) * ΔPj.coeff kΔ -
      (A0j.coeff kA) ^ 2 * Polynomial.C (eval (lowVec j u) D_r) * ΔPi.coeff kΔ)
  have hH_eq : H.coeff h₀ = (Polynomial.X - Polynomial.C t₀) * S0 := by
    dsimp only [H, h₀, S0]
    rw [add_comm (r - 1), Polynomial.coeff_X_pow_mul, Polynomial.coeff_sub, ht1.2, ht2.2,
      hAi_kA, hAj_kA, coeff_liftEps, coeff_liftEps, hpi.2.2.2.1, hpj.2.2.2.1]
    ring
  have hS0_zero : S0.eval t₀ = 0 :=
    eval_eq_zero_of_sq_mul_eq_lin hG_lt hG_lead hG_ne hH_lt hH_eq hGW
  dsimp only [S0] at hS0_zero
  rw [hsti.2.1, hstj.2.1, hsti.2.2.2.2, hstj.2.2.2.2, ← hprod_same] at hS0_zero
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] at hS0_zero
  have hfac_ne : α₀ ^ 4 * (prodRest.eval t₀) ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hα₀) (pow_ne_zero 4 hprod_ne)
  have hdiff0 :
      (eval (offPoleMap R m₀ i u) A_lead) ^ 2 * eval (offPoleMap R m₀ j u) Δ_lead *
        eval (lowVec i u) D_r -
      (eval (offPoleMap R m₀ j u) A_lead) ^ 2 * eval (offPoleMap R m₀ i u) Δ_lead *
        eval (lowVec j u) D_r = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hfac_ne
    linear_combination hS0_zero
  exact sub_eq_zero.mp hdiff0

/-- **Polynomial Identity `(SPA-2)` in `MvPolynomial (Vertex 5) K`:**
on a size-2 `poleC`-class `{p.castSucc, p.succ}` where both `offPoleMap`s are surjective,
`(A_{k_A} ∘ J_p)² (Δ_p ∘ J_{p+1}) L_p(D_r) = (A_{k_A} ∘ J_{p+1})² (Δ_p ∘ J_p) L_{p+1}(D_r)`
as an exact identity in `MvPolynomial (Vertex 5) K`, with nonzero left/right prefactors! -/
theorem thm_SPA2_poly_identity [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hIrr : Irreducible R) (hFS : FullSupport R) (hΔ : allDegDisc R = 0)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha R) ≠ 0)
    {r : ℕ} (hr : 3 ≤ r)
    (hD_lt : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m₀) (botTopDisc R)) = 0)
    (p : Fin 4)
    (heq_p : ∀ u : Vertex 5 → K, poleC R m₀ p.castSucc u = poleC R m₀ p.succ u)
    (hsep : ∀ m : Fin 5, m ≠ p.castSucc → m ≠ p.succ →
      ∃ u : Vertex 5 → K, poleC R m₀ m u ≠ poleC R m₀ p.castSucc u)
    (hsurj_i : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ p.castSucc u v = y v)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ p.succ u v = y v) :
    let hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
    let hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) p)
    let A_lead := homogPartBT (minOrderAt (layUProf R m₀) hA_ne)
      (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
    let Δ_lead := homogPartBT (minOrderAt (layUProf R m₀) hΔ_ne)
      (shiftPolyBT (layUProf R m₀) (wronskianSlot R (lagW3 p)))
    let D_r := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
    let PR := (offPolePoly R m₀ p.castSucc A_lead) ^ 2 * offPolePoly R m₀ p.succ Δ_lead
    let QR := (offPolePoly R m₀ p.succ A_lead) ^ 2 * offPolePoly R m₀ p.castSucc Δ_lead
    PR ≠ 0 ∧ PR * lowFaceEmbed p.castSucc D_r = QR * lowFaceEmbed p.succ D_r := by
  classical
  dsimp only
  set i : Fin 5 := p.castSucc
  set j : Fin 5 := p.succ
  set hA_ne := pderiv_ne_zero_of_fullSupport hMA hFS top4V
  set hΔ_ne := wronskianSlot_ne_zero hMA hIrr hFS ((by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) p)
  set A_lead := homogPartBT (minOrderAt (layUProf R m₀) hA_ne)
    (shiftPolyBT (layUProf R m₀) (pderiv top4V R))
  set Δ_lead := homogPartBT (minOrderAt (layUProf R m₀) hΔ_ne)
    (shiftPolyBT (layUProf R m₀) (wronskianSlot R (lagW3 p)))
  set D_r := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
  set PR := (offPolePoly R m₀ i A_lead) ^ 2 * offPolePoly R m₀ j Δ_lead
  set QR := (offPolePoly R m₀ j A_lead) ^ 2 * offPolePoly R m₀ i Δ_lead
  have hdeg_homog (d : ℕ) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
      (homogPartBT d P).degreeOf v ≤ P.degreeOf v := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne := mem_support_iff.mp hm; rw [coeff_homogPartBT] at hne
    split_ifs at hne with hmd
    · exact monomial_le_degreeOf v (mem_support_iff.mpr hne)
    · exact absurd rfl hne
  have hA_top : A_lead.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_homog _ _ top4V).trans
      ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  have hΔ_top : Δ_lead.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_homog _ _ top4V).trans
      ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq (wronskianSlot_deg_v0_top hMA (lagW3 p)).2))
  have hsurj_pull_ne (k : Fin 5)
      (hsurj : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
        ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ k u v = y v)
      (G : MvPolynomial (Vertex 4) K) (hGne : G ≠ 0) (hGtop : G.degreeOf top4V = 0) :
      offPolePoly R m₀ k G ≠ 0 := by
    have hex : ∃ y : Vertex 4 → K, eval y G ≠ 0 := by
      by_contra hall; push Not at hall
      exact hGne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    rcases hex with ⟨y, hy⟩
    obtain ⟨u, hu⟩ := hsurj y
    intro h0
    have h := congrArg (eval u) h0
    rw [eval_offPolePoly, map_zero] at h
    exact hy ((eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hGtop hu).symm.trans h)
  have hpAi_ne : offPolePoly R m₀ i A_lead ≠ 0 :=
    hsurj_pull_ne i hsurj_i A_lead (minOrderAt_spec _ hA_ne) hA_top
  have hpAj_ne : offPolePoly R m₀ j A_lead ≠ 0 :=
    hsurj_pull_ne j hsurj_j A_lead (minOrderAt_spec _ hA_ne) hA_top
  have hpΔj_ne : offPolePoly R m₀ j Δ_lead ≠ 0 :=
    hsurj_pull_ne j hsurj_j Δ_lead (minOrderAt_spec _ hΔ_ne) hΔ_top
  have hPR_ne : PR ≠ 0 := mul_ne_zero (pow_ne_zero 2 hpAi_ne) hpΔj_ne
  refine ⟨hPR_ne, ?_⟩
  let S_other : Finset (Fin 5) := (Finset.univ.erase i).erase j
  let pSep : MvPolynomial (Vertex 5) K :=
    ∏ m ∈ S_other, (poleCPoly R m₀ m - poleCPoly R m₀ i)
  have hpSep_ne : pSep ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    obtain ⟨u, hu⟩ := hsep m hmi hmj
    have h := congrArg (eval u) h0
    rw [map_sub, eval_poleCPoly, eval_poleCPoly, map_zero] at h
    exact hu (sub_eq_zero.mp h)
  let guard : MvPolynomial (Vertex 5) K :=
    pSep * offPolePoly R m₀ i A_lead * offPolePoly R m₀ j A_lead
  have hguard_ne : guard ≠ 0 := mul_ne_zero (mul_ne_zero hpSep_ne hpAi_ne) hpAj_ne
  have hbt := botTopDisc_deg_bot_top hMA
  have hDr_bot : D_r.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_homog _ _ bot4V).trans
      ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
  have hDr_top : D_r.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_homog _ _ top4V).trans
      ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
  have hev_low (k : Fin 5) (u : Vertex 5 → K) :
      eval u (lowFaceEmbed k D_r) = eval (lowVec k u) D_r := by
    unfold lowFaceEmbed
    rw [eval_rename]
    have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hDr_bot
      (f := u ∘ fun v : Vertex 4 ↦ (Fin.insertNth k false v : Vertex 5))
      (g := update (u ∘ fun v : Vertex 4 ↦ (Fin.insertNth k false v : Vertex 5)) bot4V 0)
      (fun v hv ↦ by rw [update_of_ne hv])
    have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hDr_top
      (f := update (u ∘ fun v : Vertex 4 ↦ (Fin.insertNth k false v : Vertex 5)) bot4V 0)
      (g := lowVec k u)
      (fun v hv ↦ by
        by_cases hvb : v = bot4V
        · subst hvb; simp [lowVec]
        · rw [update_of_ne hvb]; simp [lowVec, hvb, hv])
    exact h1.trans h2
  have hmul0 : guard * (PR * lowFaceEmbed i D_r - QR * lowFaceEmbed j D_r) = 0 := by
    refine MvPolynomial.funext fun u ↦ ?_
    rw [map_mul, map_zero]
    by_cases hg : eval u guard = 0
    · rw [hg, zero_mul]
    · dsimp only [guard] at hg
      simp only [map_mul] at hg
      have hu_j := right_ne_zero_of_mul hg
      have hg1 := left_ne_zero_of_mul hg
      have hu_i := right_ne_zero_of_mul hg1
      have hu_sep := left_ne_zero_of_mul hg1
      rw [eval_offPolePoly] at hu_i hu_j
      have hsep_u : ∀ m : Fin 5, m ≠ i → m ≠ j → poleC R m₀ m u ≠ poleC R m₀ i u := by
        intro m hmi hmj
        dsimp only [pSep] at hu_sep
        rw [map_prod] at hu_sep
        have hmem : m ∈ S_other := Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩⟩
        have hfac := (Finset.prod_ne_zero_iff.mp hu_sep) m hmem
        rw [map_sub, eval_poleCPoly, eval_poleCPoly] at hfac
        exact sub_ne_zero.mp hfac
      have hpt := thm_SPA2_pointwise hMA hcons hIrr hFS hΔ hα₀ hr hD_lt p u (heq_p u) hsep_u hu_i hu_j
      simp only [map_sub, map_mul, map_pow, PR, QR, hev_low, eval_offPolePoly]
      rw [hpt, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hguard_ne)

/-- **Zero Weight-1 Off-Pole Gradient from `hvanQ`:**
for `R = complementPoly Q` with `DoublePoleVanishData Q`, every weight-1 off-pole gradient
`offPoleGrad R m₀ (singV q)` vanishes identically! -/
theorem offPoleGrad_singV_eq_zero_of_hvanQ [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha (complementPoly Q)) ≠ 0) (q : Fin 4) :
    offPoleGrad (complementPoly Q) m₀ (singV q) = 0 := by
  set R := complementPoly Q
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMAQ
  have hne_bt : ¬ (singV q = bot4V ∨ singV q = top4V) :=
    (by decide : ∀ q : Fin 4, ¬ (singV q = bot4V ∨ singV q = top4V)) q
  unfold offPoleGrad
  rw [ite_eq_right hne_bt]
  -- Dualize to `Q` at `m' = m₀ ∘ Fin.rev`: `botTopC11 R = rename vertexComplement (botTopC11 Q)`
  -- and `botTopC10 R = rename vertexComplement (botTopC01 Q)`!
  set m' : Fin 3 → K := m₀ ∘ Fin.rev
  have hαQ' : eval m' (allDegAlpha Q) ≠ 0 := by
    have h1 := congrArg (eval m₀) (allDegAlpha_complementPoly Q)
    rw [eval_rename] at h1
    rwa [← h1]
  set x₀' : K := -eval m' (allDegGamma Q) / eval m' (allDegAlpha Q)
  have hm'eq : ![m' 0, m' 1, m' 2] = m' := by funext i; fin_cases i <;> rfl
  have hgenQ : GenericPoleTriple Q x₀' (m' 0) (m' 1) := by
    refine ⟨m' 2, by rw [hm'eq]; exact hαQ', ?_⟩
    rw [hm'eq]; dsimp only [x₀']; field_simp [hαQ']; ring
  have hA0Q : topA Q x₀' (m' 0) (m' 1) = 0 := (h.hvanQ x₀' (m' 0) (m' 1) hgenQ).1
  -- Differentiate `topA Q x₀' (m' 0) (m' 1) = 0` at `y = fun _ ↦ m' 2` in direction `q`!
  -- That says: `eval (midProf m') (pderiv (lagW3 q) (botTopC01 Q)) + x₀' * eval (midProf m') (pderiv (lagW3 q) (botTopC11 Q)) = 0`!
  have hlinQ (t : K) :
      eval (update (midProf m') (lagW3 q) (m' 2 + t)) (botTopC01 Q) +
        x₀' * eval (update (midProf m') (lagW3 q) (m' 2 + t)) (botTopC11 Q) = 0 := by
    let y : Fin 4 → K := update (fun _ : Fin 4 ↦ m' 2) q (m' 2 + t)
    let prof : Vertex 4 → K := topProfile x₀' (m' 0) (m' 1) y 0
    have h1 : eval prof (pderiv top4V Q) = 0 := by
      rw [← eval_topA Q x₀' (m' 0) (m' 1) y, hA0Q, map_zero]
    have hpb : prof bot4V = x₀' := by
      have hw : Cube.weight bot4V = 0 := by decide
      simp [prof, topProfile, hw]
    rw [pderiv_top4V_eq_botTop hMAQ, map_add, map_mul, eval_X, hpb] at h1
    have hagree : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V →
        prof v = update (midProf m') (lagW3 q) (m' 2 + t) v := by
      intro v hvb hvt
      have hle := Cube.CountingCompletion.weight_le v
      have hw0 : Cube.weight v ≠ 0 := fun h0 ↦
        hvb ((by decide : ∀ w : Vertex 4, Cube.weight w = 0 → w = bot4V) v h0)
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦
        hvt ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
      have hc : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h1' | h2' | h3'
      · have hw5 : weightFin5 v = 1 := Fin.ext h1'
        have hneq : v ≠ lagW3 q := fun heq ↦ by
          have : Cube.weight (lagW3 q) = 3 := weight_lagW3_spa q
          rw [heq] at h1'; omega
        simp [prof, topProfile, midProf, hw5, h1', update_of_ne hneq]
      · have hw5 : weightFin5 v = 2 := Fin.ext h2'
        have hneq : v ≠ lagW3 q := fun heq ↦ by
          have : Cube.weight (lagW3 q) = 3 := weight_lagW3_spa q
          rw [heq] at h2'; omega
        simp [prof, topProfile, midProf, hw5, h2', update_of_ne hneq]
      · have hw5 : weightFin5 v = 3 := Fin.ext h3'
        by_cases hvq : v = lagW3 q
        · subst hvq
          have hidx : lagW3Idx (lagW3 q) = q := lagW3Idx_lagW3_spa q
          simp [prof, topProfile, y, h3', hidx]
        · have hidx_ne : lagW3Idx v ≠ q := fun heq ↦
            hvq ((lagW3_lagW3Idx h3').symm.trans (congrArg lagW3 heq))
          simp [prof, topProfile, midProf, hw5, y, h3', update_of_ne hvq, update_of_ne hidx_ne]
    have heq_bt (G : MvPolynomial (Vertex 4) K) (hb : G.degreeOf bot4V = 0)
        (ht : G.degreeOf top4V = 0) :
        eval prof G = eval (update (midProf m') (lagW3 q) (m' 2 + t)) G := by
      have ha := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
        (f := prof) (g := update prof bot4V (update (midProf m') (lagW3 q) (m' 2 + t) bot4V))
        (fun v hv ↦ by rw [update_of_ne hv])
      have hb' := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
        (f := update prof bot4V (update (midProf m') (lagW3 q) (m' 2 + t) bot4V))
        (g := update (midProf m') (lagW3 q) (m' 2 + t))
        (fun v hv ↦ by
          by_cases hvb : v = bot4V
          · subst hvb; simp
          · rw [update_of_ne hvb, hagree v hvb hv])
      exact ha.trans hb'
    rw [heq_bt _ (botTopC01_deg_bot_top hMAQ).1 (botTopC01_deg_bot_top hMAQ).2,
      heq_bt _ (botTopC11_deg_bot_top hMAQ).1 (botTopC11_deg_bot_top hMAQ).2] at h1
    exact h1
  have hmid_lag : midProf m' (lagW3 q) = m' 2 := by
    have hw5 : weightFin5 (lagW3 q) = 3 := Fin.ext (weight_lagW3_spa q)
    simp [midProf, hw5]
  have hdiff0 : eval (midProf m') (pderiv (lagW3 q) (botTopC01 Q)) +
      x₀' * eval (midProf m') (pderiv (lagW3 q) (botTopC11 Q)) = 0 := by
    have h0 := hlinQ 0
    have h1 := hlinQ 1
    have haff (G : MvPolynomial (Vertex 4) K) (hG : G.degreeOf (lagW3 q) ≤ 1) (t : K) :
        eval (update (midProf m') (lagW3 q) (m' 2 + t)) G =
          eval (midProf m') G + t * eval (midProf m') (pderiv (lagW3 q) G) := by
      have he1 := eval_update_of_degreeOf_le_one hG (midProf m') (m' 2 + t)
      have he0 := eval_update_of_degreeOf_le_one hG (midProf m') (m' 2)
      have hupd0 : update (midProf m') (lagW3 q) (m' 2) = midProf m' := by
        rw [← hmid_lag, update_eq_self]
      rw [hupd0] at he0
      linear_combination he1 - he0
    unfold botTopC01 botTopC11 at h0 h1 ⊢
    rw [haff _ ((degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMAQ _))) 0,
      haff _ ((pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMAQ _))) 0] at h0
    rw [haff _ ((degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMAQ _))) 1,
      haff _ ((pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMAQ _))) 1] at h1
    linear_combination h1 - h0
  -- Transport `pderiv (singV q) (botTopC10 R)` and `pderiv (singV q) (botTopC11 R)` to `Q`!
  have hvc_sing : vertexComplement (singV q) = lagW3 q :=
    (by decide : ∀ q : Fin 4, vertexComplement (singV q) = lagW3 q) q
  have hvc_mid : midProf m₀ ∘ vertexComplement = midProf m' := by
    funext v
    have hwt : Cube.weight (vertexComplement v) = 4 - Cube.weight v :=
      (by decide : ∀ v : Vertex 4, Cube.weight (vertexComplement v) = 4 - Cube.weight v) v
    have hle := Cube.CountingCompletion.weight_le v
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hc with h0 | h1 | h2 | h3 | h4
    · have ha : weightFin5 (vertexComplement v) = 4 := Fin.ext (by simp [weightFin5, hwt, h0])
      have hb : weightFin5 v = 0 := Fin.ext h0
      simp [midProf, ha, hb]
    · have ha : weightFin5 (vertexComplement v) = 3 := Fin.ext (by simp [weightFin5, hwt, h1])
      have hb : weightFin5 v = 1 := Fin.ext h1
      simp [midProf, ha, hb, m']
    · have ha : weightFin5 (vertexComplement v) = 2 := Fin.ext (by simp [weightFin5, hwt, h2])
      have hb : weightFin5 v = 2 := Fin.ext h2
      simp [midProf, ha, hb, m']
    · have ha : weightFin5 (vertexComplement v) = 1 := Fin.ext (by simp [weightFin5, hwt, h3])
      have hb : weightFin5 v = 3 := Fin.ext h3
      simp [midProf, ha, hb, m']
    · have ha : weightFin5 (vertexComplement v) = 0 := Fin.ext (by simp [weightFin5, hwt, h4])
      have hb : weightFin5 v = 4 := Fin.ext h4
      simp [midProf, ha, hb]
  have hpderiv_ren (v : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
      pderiv v (rename vertexComplement F) = rename vertexComplement (pderiv (vertexComplement v) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add,
        Pi.single_apply]
      have hinv : ∀ u : Vertex 4, vertexComplement (vertexComplement u) = u := by decide
      by_cases hw : w = vertexComplement v
      · subst hw; rw [hinv]; simp
      · have hne : vertexComplement w ≠ v := fun heq ↦ hw (by rw [← hinv w, heq])
        simp [hw, hne]
  have hkill_ren (v : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
      killVarBT v (rename vertexComplement F) = rename vertexComplement (killVarBT (vertexComplement v) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [killVarBT]
    | add p q hp hq => simp only [map_add, killVarBT, eval₂_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, killVarBT, eval₂_mul, eval₂_X] at ih ⊢
      rw [ih]; congr 1
      have hinv : ∀ u : Vertex 4, vertexComplement (vertexComplement u) = u := by decide
      by_cases hw : w = vertexComplement v
      · subst hw; rw [hinv]; simp
      · have hne : vertexComplement w ≠ v := fun heq ↦ hw (by rw [← hinv w, heq])
        simp [hw, hne]
  have hC11_R : botTopC11 R = rename vertexComplement (botTopC11 Q) := by
    unfold botTopC11 R complementPoly
    rw [hpderiv_ren, hpderiv_ren,
      show vertexComplement top4V = bot4V by decide,
      show vertexComplement bot4V = top4V by decide, pderiv_comm_bt]
  have hC10_R : botTopC10 R = rename vertexComplement (botTopC01 Q) := by
    unfold botTopC10 botTopC01 R complementPoly
    rw [hkill_ren, hpderiv_ren,
      show vertexComplement top4V = bot4V by decide,
      show vertexComplement bot4V = top4V by decide]
    congr 1
    ext s
    rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    have hne : (bot4V : Vertex 4) ≠ top4V := by decide
    have hv : (s + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) bot4V = s bot4V := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
    rw [hv]; split_ifs <;> simp
  have hβ_eq : eval m₀ (allDegBeta R) = eval m' (allDegGamma Q) := by
    have h1 := congrArg (eval m₀) (allDegBeta_complementPoly Q)
    rw [eval_rename] at h1; exact h1
  have hα_eq : eval m₀ (allDegAlpha R) = eval m' (allDegAlpha Q) := by
    have h1 := congrArg (eval m₀) (allDegAlpha_complementPoly Q)
    rw [eval_rename] at h1; exact h1
  rw [hC10_R, hC11_R, hpderiv_ren, hpderiv_ren, hvc_sing, eval_rename, eval_rename, hvc_mid,
    hβ_eq, hα_eq]
  have hnum0 : eval (midProf m') (pderiv (lagW3 q) (botTopC01 Q)) * eval m' (allDegAlpha Q) -
      eval m' (allDegGamma Q) * eval (midProf m') (pderiv (lagW3 q) (botTopC11 Q)) = 0 := by
    dsimp only [x₀'] at hdiff0
    have := congrArg (eval m' (allDegAlpha Q) * ·) hdiff0
    rw [mul_zero] at this
    field_simp [hαQ'] at this
    linear_combination this
  rw [hnum0, neg_zero, zero_div]

/-- Canonical weight-1 vertex of the 5-cube (`e_k`). -/
def singV5 (k : Fin 5) : Vertex 5 := fun i ↦ decide (i = k)

/-- **5-Line Zero-UFD Differentiation Theorem (`SPA-2` Coordinate Kill):**
over `[CharZero K]`, if `PR * lowFaceEmbed p.castSucc D = QR * lowFaceEmbed p.succ D` with
`PR ≠ 0`, `PR` and `QR` independent of the 3 weight-1 vertices `singV5 k` (`k ∉ {p.castSucc, p.succ}`),
and `sl2Down (layerSet 0) D = 0`, then **`D.degreeOf (singV p) = 0`**! -/
theorem degreeOf_singV_eq_zero_of_SPA2_identity [CharZero K] (p : Fin 4)
    {D : MvPolynomial (Vertex 4) K} {PR QR : MvPolynomial (Vertex 5) K}
    (hPR_ne : PR ≠ 0)
    (heq : PR * lowFaceEmbed p.castSucc D = QR * lowFaceEmbed p.succ D)
    (hdegP : ∀ k : Fin 5, k ≠ p.castSucc → k ≠ p.succ → PR.degreeOf (singV5 k) = 0)
    (hdegQ : ∀ k : Fin 5, k ≠ p.castSucc → k ≠ p.succ → QR.degreeOf (singV5 k) = 0)
    (hdown0 : sl2Down (layerSet 0) D = 0) :
    D.degreeOf (singV p) = 0 := by
  classical
  set i : Fin 5 := p.castSucc
  set j : Fin 5 := p.succ
  set F1 : MvPolynomial (Vertex 5) K := lowFaceEmbed i D
  set F2 : MvPolynomial (Vertex 5) K := lowFaceEmbed j D
  have hpd_zero (P : MvPolynomial (Vertex 5) K) (v : Vertex 5) (h0 : P.degreeOf v = 0) :
      pderiv v P = 0 := by
    ext m; rw [coeff_pderiv]
    have hcoeff0 : P.coeff (m + Finsupp.single v 1) = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    simp [hcoeff0]
  -- For each `k ∉ {i, j}`, differentiating `PR * F1 = QR * F2` gives `F2 * ∂_{e_k} F1 = F1 * ∂_{e_k} F2`!
  have hwr_k (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) :
      F2 * pderiv (singV5 k) F1 = F1 * pderiv (singV5 k) F2 := by
    have hd := congrArg (pderiv (singV5 k)) heq
    rw [Derivation.leibniz, Derivation.leibniz,
      hpd_zero PR _ (hdegP k hki hkj), hpd_zero QR _ (hdegQ k hki hkj)] at hd
    simp only [smul_zero, add_zero, smul_eq_mul] at hd
    have hmul : PR * (F2 * pderiv (singV5 k) F1 - F1 * pderiv (singV5 k) F2) = 0 := by
      linear_combination F2 * hd - pderiv (singV5 k) F2 * heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hPR_ne)
  -- Sum over the 3 vertices `k ∈ S_other := (univ.erase i).erase j`!
  let S_other : Finset (Fin 5) := (Finset.univ.erase i).erase j
  have hsum_wr :
      F2 * (∑ k ∈ S_other, pderiv (singV5 k) F1) =
        F1 * (∑ k ∈ S_other, pderiv (singV5 k) F2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact hwr_k k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  -- Connect `∑_{k ∈ S_other} pderiv (singV5 k) (lowFaceEmbed m D)` with `sl2Down (layerSet 0) D = 0`!
  have hpderiv_lowFace (m : Fin 5) (q : Fin 4) :
      pderiv (Fin.insertNth m false (singV q)) (lowFaceEmbed m D) =
        lowFaceEmbed m (pderiv (singV q) D) := by
    have hgen (P : MvPolynomial (Vertex 4) K) :
        pderiv (Fin.insertNth m false (singV q)) (rename (Fin.insertNth (α := fun _ ↦ Bool) m false) P) =
          rename (Fin.insertNth (α := fun _ ↦ Bool) m false) (pderiv (singV q) P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a w ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add,
          Pi.single_apply]
        by_cases hw : w = singV q
        · subst hw; simp
        · have hne : (Fin.insertNth m false w : Vertex 5) ≠ Fin.insertNth m false (singV q) :=
            fun h ↦ hw (ins_false_injective_rig m h)
          simp [hw, hne]
    exact hgen D
  have hsum_layer0 : ∑ q : Fin 4, pderiv (singV q) D = 0 := by
    have hset : layerSet 0 = Finset.univ.image singV := by decide
    rw [sl2Down, hset, Finset.sum_image (fun a _ b _ h ↦
      (by decide : ∀ a b : Fin 4, singV a = singV b → a = b) a b h)] at hdown0
    exact hdown0
  have hS_i : ∑ k ∈ S_other, pderiv (singV5 k) F1 = -pderiv (singV5 j) F1 := by
    have hmap_i : ∀ q : Fin 4,
        (Fin.insertNth i false (singV q) : Vertex 5) = singV5 (i.succAbove q) :=
      (by decide : ∀ (p q : Fin 4),
        (Fin.insertNth p.castSucc false (singV q) : Vertex 5) = singV5 (p.castSucc.succAbove q)) p
    have htot : ∑ q : Fin 4, pderiv (singV5 (i.succAbove q)) F1 = 0 := by
      have h1 := congrArg (lowFaceEmbed i) hsum_layer0
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hmap_i q, hpderiv_lowFace i q]
    have hij : i.succAbove p = j := (by decide : ∀ p : Fin 4, p.castSucc.succAbove p = p.succ) p
    have hsum_split : ∑ q : Fin 4, pderiv (singV5 (i.succAbove q)) F1 =
        pderiv (singV5 j) F1 + ∑ k ∈ S_other, pderiv (singV5 k) F1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hij]
      congr 1
      have himg : (Finset.univ.erase p).image i.succAbove = S_other :=
        (by decide : ∀ p : Fin 4, (Finset.univ.erase p).image p.castSucc.succAbove =
          (Finset.univ.erase p.castSucc).erase p.succ) p
      rw [← himg, Finset.sum_image (fun a _ b _ h ↦ i.succAbove_right_injective h)]
    linear_combination htot - hsum_split
  have hS_j : ∑ k ∈ S_other, pderiv (singV5 k) F2 = -pderiv (singV5 i) F2 := by
    have hmap_j : ∀ q : Fin 4,
        (Fin.insertNth j false (singV q) : Vertex 5) = singV5 (j.succAbove q) :=
      (by decide : ∀ (p q : Fin 4),
        (Fin.insertNth p.succ false (singV q) : Vertex 5) = singV5 (p.succ.succAbove q)) p
    have htot : ∑ q : Fin 4, pderiv (singV5 (j.succAbove q)) F2 = 0 := by
      have h1 := congrArg (lowFaceEmbed j) hsum_layer0
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hmap_j q, hpderiv_lowFace j q]
    have hji : j.succAbove p = i := (by decide : ∀ p : Fin 4, p.succ.succAbove p = p.castSucc) p
    have hsum_split : ∑ q : Fin 4, pderiv (singV5 (j.succAbove q)) F2 =
        pderiv (singV5 i) F2 + ∑ k ∈ S_other, pderiv (singV5 k) F2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hji]
      congr 1
      have himg : (Finset.univ.erase p).image j.succAbove = S_other :=
        (by decide : ∀ p : Fin 4, (Finset.univ.erase p).image p.succ.succAbove =
          (Finset.univ.erase p.castSucc).erase p.succ) p
      rw [← himg, Finset.sum_image (fun a _ b _ h ↦ j.succAbove_right_injective h)]
    linear_combination htot - hsum_split
  rw [hS_i, hS_j] at hsum_wr
  have hkey : F2 * pderiv (singV5 j) F1 = F1 * pderiv (singV5 i) F2 := by
    linear_combination -hsum_wr
  -- Now compare `degreeOf (singV5 i)` on both sides!
  by_contra hpos
  set d := D.degreeOf (singV p)
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hpos
  -- 1. `F1` does NOT contain `singV5 i` (`F1.degreeOf (singV5 i) = 0`):
  have hF1_i0 : F1.degreeOf (singV5 i) = 0 := by
    have hnot_im : ∀ v : Vertex 4, (Fin.insertNth i false v : Vertex 5) ≠ singV5 i :=
      (by decide : ∀ (p : Fin 4) (v : Vertex 4),
        (Fin.insertNth p.castSucc false v : Vertex 5) ≠ singV5 p.castSucc) p
    have hgen (P : MvPolynomial (Vertex 4) K) : (lowFaceEmbed i P).degreeOf (singV5 i) = 0 := by
      unfold lowFaceEmbed
      induction P using MvPolynomial.induction_on with
      | C a => simp [degreeOf_C]
      | add a b ha hb =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
      | mul_X a w ih =>
        rw [map_mul, rename_X]
        have hX0 : (X (Fin.insertNth i false w : Vertex 5) : MvPolynomial (Vertex 5) K).degreeOf (singV5 i) = 0 := by
          rw [degreeOf_X, ite_eq_right (Ne.symm (hnot_im w))]
        exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by omega))
    exact hgen D
  -- 2. `lowFaceEmbed m D` preserves `degreeOf` at `Fin.insertNth m false v`:
  have hdeg_low (m : Fin 5) (v : Vertex 4) :
      (lowFaceEmbed m D).degreeOf (Fin.insertNth m false v) = D.degreeOf v := by
    apply le_antisymm
    · have hle (P : MvPolynomial (Vertex 4) K) :
          (lowFaceEmbed m P).degreeOf (Fin.insertNth m false v) ≤ P.degreeOf v := by
        classical
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun s hs ↦ ?_
        have hne : (lowFaceEmbed m P).coeff s ≠ 0 := mem_support_iff.mp hs
        -- Express `coeff s` via `P.as_sum`!
        have hsum_c : (lowFaceEmbed m P).coeff s =
            ∑ t ∈ P.support, if t.mapDomain (Fin.insertNth m false) = s then P.coeff t else 0 := by
          unfold lowFaceEmbed
          conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [rename_monomial, coeff_monomial]
        rw [hsum_c] at hne
        have hex : ∃ t ∈ P.support, t.mapDomain (Fin.insertNth m false) = s := by
          by_contra hnot; push Not at hnot
          apply hne
          exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (hnot t ht)
        rcases hex with ⟨t, ht, rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective (ins_false_injective_rig m)]
        exact monomial_le_degreeOf v ht
      exact hle D
    · by_cases hD0 : D = 0
      · subst hD0; simp [lowFaceEmbed]
      · have hnon : D.support.Nonempty := MvPolynomial.support_nonempty.mpr hD0
        obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image D.support (fun t ↦ t v) hnon
        have ht_eq : t v = D.degreeOf v := le_antisymm (monomial_le_degreeOf v ht)
          (by rw [degreeOf_eq_sup]; exact Finset.sup_le fun s hs ↦ hmax s hs)
        have hcoeff_img : (lowFaceEmbed m D).coeff (t.mapDomain (Fin.insertNth m false)) = D.coeff t := by
          unfold lowFaceEmbed
          conv_lhs => rw [D.as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single t]
          · rw [rename_monomial, coeff_monomial, ite_eq_left rfl]
          · intro s _ hne
            rw [rename_monomial, coeff_monomial, ite_eq_right (fun heq ↦ hne
              (Finsupp.mapDomain_injective (ins_false_injective_rig m) heq))]
          · intro hnot; exact absurd ht hnot
        have hmem_img : t.mapDomain (Fin.insertNth m false) ∈ (lowFaceEmbed m D).support := by
          rw [mem_support_iff, hcoeff_img]; exact mem_support_iff.mp ht
        have hle := monomial_le_degreeOf (Fin.insertNth m false v) hmem_img
        rw [Finsupp.mapDomain_apply_of_injective (ins_false_injective_rig m), ht_eq] at hle
        exact hle
  have hmap_ip : (Fin.insertNth i false (singV p) : Vertex 5) = singV5 j :=
    (by decide : ∀ p : Fin 4, (Fin.insertNth p.castSucc false (singV p) : Vertex 5) = singV5 p.succ) p
  have hmap_jp : (Fin.insertNth j false (singV p) : Vertex 5) = singV5 i :=
    (by decide : ∀ p : Fin 4, (Fin.insertNth p.succ false (singV p) : Vertex 5) = singV5 p.castSucc) p
  have hF1_j_deg : F1.degreeOf (singV5 j) = d := by rw [← hmap_ip]; exact hdeg_low i (singV p)
  have hF2_i_deg : F2.degreeOf (singV5 i) = d := by rw [← hmap_jp]; exact hdeg_low j (singV p)
  -- 3. `pderiv (singV5 j) F1 ≠ 0` and `F2 ≠ 0`!
  have hF1_ne : F1 ≠ 0 := by
    intro h0; rw [h0, degreeOf_zero] at hF1_j_deg; omega
  have hF2_ne : F2 ≠ 0 := by
    intro h0; rw [h0, degreeOf_zero] at hF2_i_deg; omega
  have hpF1_ne : pderiv (singV5 j) F1 ≠ 0 := by
    have hnon : F1.support.Nonempty := MvPolynomial.support_nonempty.mpr hF1_ne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F1.support (fun m ↦ m (singV5 j)) hnon
    have hm_eq : m (singV5 j) = d := le_antisymm
      ((monomial_le_degreeOf (singV5 j) hm).trans_eq hF1_j_deg)
      (by rw [← hF1_j_deg, degreeOf_eq_sup]; exact Finset.sup_le fun s hs ↦ hmax s hs)
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Vertex 5) K ↦ f.coeff (m - Finsupp.single (singV5 j) 1)) h0
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
    have hadd : m - Finsupp.single (singV5 j) 1 + Finsupp.single (singV5 j) 1 = m := by
      ext w
      by_cases hw : w = singV5 j
      · subst hw; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw]
    have hnat : ((m - Finsupp.single (singV5 j) 1 : Vertex 5 →₀ ℕ) (singV5 j) : K) + 1 ≠ 0 := by
      have h1 : (m - Finsupp.single (singV5 j) 1 : Vertex 5 →₀ ℕ) (singV5 j) + 1 = d := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [← Nat.cast_add_one, h1]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hadd] at hc
    exact mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hnat)
  -- 4. Degree comparison in `singV5 i`: LHS has degree ≥ `d`, RHS has degree ≤ `d - 1`!
  have hLHS_ge : d ≤ (F2 * pderiv (singV5 j) F1).degreeOf (singV5 i) := by
    rw [← hF2_i_deg]
    exact degreeOf_le_of_dvd_clean (mul_ne_zero hF2_ne hpF1_ne) ⟨pderiv (singV5 j) F1, rfl⟩ (singV5 i)
  have hpF2_le : (pderiv (singV5 i) F2).degreeOf (singV5 i) ≤ d - 1 := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : (pderiv (singV5 i) F2).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hF2c : F2.coeff (m + Finsupp.single (singV5 i) 1) ≠ 0 := left_ne_zero_of_mul hne
    have hle := (monomial_le_degreeOf (singV5 i) (mem_support_iff.mpr hF2c)).trans_eq hF2_i_deg
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  have hRHS_le : (F1 * pderiv (singV5 i) F2).degreeOf (singV5 i) ≤ d - 1 := by
    refine (degreeOf_mul_le (singV5 i) F1 (pderiv (singV5 i) F2)).trans ?_
    omega
  rw [hkey] at hLHS_ge
  omega

/-- Helper: `offPolePoly R m₀ face P` is independent of `singV5 k` (`k ≠ face`) whenever all
weight-1 off-pole gradients vanish (`∀ q, offPoleGrad R m₀ (singV q) = 0`). -/
private theorem degreeOf_offPolePoly_singV5_eq_zero {R : MvPolynomial (Vertex 4) K}
    {m₀ : Fin 3 → K} (hgrad0 : ∀ q : Fin 4, offPoleGrad R m₀ (singV q) = 0)
    (face k : Fin 5) (hk : k ≠ face) (P : MvPolynomial (Vertex 4) K) :
    (offPolePoly R m₀ face P).degreeOf (singV5 k) = 0 := by
  unfold offPolePoly
  induction P using MvPolynomial.induction_on with
  | C a => simp [degreeOf_C]
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
  | mul_X a v ih =>
    rw [map_mul, aeval_X]
    have hgen0 : (if Cube.weight v < 3 then (X (Fin.insertNth face true v) : MvPolynomial (Vertex 5) K)
        else if Cube.weight v = 3 then
          ∑ w : Vertex 4,
            if w = bot4V ∨ w = top4V then 0
            else C (offPoleGrad R m₀ w) * X (Fin.insertNth (face.succAbove (lagW3Idx v)) false w)
        else 0).degreeOf (singV5 k) = 0 := by
      split_ifs with hlt3 hw3
      · have hne : (Fin.insertNth face true v : Vertex 5) ≠ singV5 k := by
          intro heq
          have h1 := congrFun heq face
          have h2 : (Fin.insertNth face true v : Vertex 5) face = true := by simp
          have h3 : singV5 k face = false := by simp [singV5, hk.symm]
          rw [h2, h3] at h1; exact Bool.noConfusion h1
        rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
      · apply Nat.eq_zero_of_le_zero
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hne_c : (∑ w : Vertex 4,
            if w = bot4V ∨ w = top4V then (0 : MvPolynomial (Vertex 5) K)
            else C (offPoleGrad R m₀ w) * X (Fin.insertNth (face.succAbove (lagW3Idx v)) false w)).coeff m ≠ 0 :=
          mem_support_iff.mp hm
        -- Every nonzero summand has `Cube.weight w ≠ 1`, hence `Fin.insertNth _ false w ≠ singV5 k`!
        have hex : ∃ w : Vertex 4, ¬ (w = bot4V ∨ w = top4V) ∧ offPoleGrad R m₀ w ≠ 0 ∧
            (C (offPoleGrad R m₀ w) * X (Fin.insertNth (face.succAbove (lagW3Idx v)) false w)).coeff m ≠ 0 := by
          by_contra hall; push Not at hall
          apply hne_c; rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          split_ifs with hbt
          · simp
          · by_cases hg : offPoleGrad R m₀ w = 0
            · simp [hg]
            · exact hall w (not_or.mp hbt) hg
        rcases hex with ⟨w, _, hgw, hcm⟩
        have hwt_ne1 : Cube.weight w ≠ 1 := by
          intro hw1
          have hexq : ∃ q : Fin 4, w = singV q :=
            (by decide : ∀ w : Vertex 4, Cube.weight w = 1 → ∃ q : Fin 4, w = singV q) w hw1
          rcases hexq with ⟨q, rfl⟩
          exact hgw (hgrad0 q)
        have hne_v : (Fin.insertNth (face.succAbove (lagW3Idx v)) false w : Vertex 5) ≠ singV5 k := by
          intro heq
          have hwt := congrArg Cube.weight heq
          have h1 : Cube.weight (Fin.insertNth (face.succAbove (lagW3Idx v)) false w : Vertex 5) = Cube.weight w :=
            (by decide : ∀ (m' : Fin 5) (w : Vertex 4),
              Cube.weight (Fin.insertNth m' false w) = Cube.weight w) _ w
          have h2 : Cube.weight (singV5 k) = 1 :=
            (by decide : ∀ k : Fin 5, Cube.weight (singV5 k) = 1) k
          omega
        have hdeg_term : (C (offPoleGrad R m₀ w) * X (Fin.insertNth (face.succAbove (lagW3Idx v)) false w)).degreeOf (singV5 k) = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
          rw [degreeOf_C, degreeOf_X, ite_eq_right (Ne.symm hne_v)]
        exact (monomial_le_degreeOf (singV5 k) (mem_support_iff.mpr hcm)).trans_eq hdeg_term
      · simp [degreeOf_zero]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by omega))

/-- **Theorem SPA-2 (Unconditional `deg_{singV p}(D_r) = 0` on Size-2 `poleC`-Classes, ALL `r ≥ 3`):**
for `Q` satisfying `DoublePoleVanishData Q` (`R := complementPoly Q`), `m₀ : Fin 3 → K` with
`eval m₀ (allDegAlpha R) ≠ 0`, `r = globalMinOrderBT hR ≥ 3`, and a size-2 `poleC`-class
`{p.castSucc, p.succ}` where BOTH `offPoleMap R m₀ p.castSucc` and `offPoleMap R m₀ p.succ` are
surjective onto non-top `Vertex 4 → K` (`rank = 15`), the leading discriminant `D_r` is completely
independent of `singV p` (`D_r.degreeOf (singV p) = 0`)! -/
theorem thm_SPA2_degreeOf_singV_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hR : AllDegCandidate (complementPoly Q))
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha (complementPoly Q)) ≠ 0)
    (hr : 3 ≤ globalMinOrderBT hR)
    (p : Fin 4)
    (heq_p : ∀ u : Vertex 5 → K, poleC (complementPoly Q) m₀ p.castSucc u =
      poleC (complementPoly Q) m₀ p.succ u)
    (hsep : ∀ m : Fin 5, m ≠ p.castSucc → m ≠ p.succ →
      ∃ u : Vertex 5 → K, poleC (complementPoly Q) m₀ m u ≠
        poleC (complementPoly Q) m₀ p.castSucc u)
    (hsurj_i : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.castSucc u v = y v)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.succ u v = y v) :
    (homogPartBT (globalMinOrderBT hR)
      (shiftPolyBT (midProf m₀) (botTopDisc (complementPoly Q)))).degreeOf (singV p) = 0 := by
  set R := complementPoly Q
  have hαR : allDegAlpha R ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact h.hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hΔR : allDegDisc R = 0 := by
    unfold allDegDisc
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
      have := h.hΔ; unfold allDegDisc at this; linear_combination this
    rw [hc, map_zero]
  have hid := thm_SPA2_poly_identity hR.multiAffine hR.consistent hR.irreducible hR.fullSupport
    hΔR hα₀ hr (fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hR hk m₀)
    p heq_p hsep hsurj_i hsurj_j
  dsimp only at hid
  have hgrad0 : ∀ q : Fin 4, offPoleGrad R m₀ (singV q) = 0 :=
    offPoleGrad_singV_eq_zero_of_hvanQ h hα₀
  have hdeg_pow (P : MvPolynomial (Vertex 5) K) (v : Vertex 5) (h0 : P.degreeOf v = 0) :
      (P ^ 2).degreeOf v = 0 := by
    rw [sq]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v P P).trans (by omega))
  have hdeg_prod (P₁ P₂ : MvPolynomial (Vertex 4) K) (a b : Fin 5) (k : Fin 5)
      (hka : k ≠ a) (hkb : k ≠ b) :
      ((offPolePoly R m₀ a P₁) ^ 2 * offPolePoly R m₀ b P₂).degreeOf (singV5 k) = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (singV5 k) _ _).trans ?_)
    rw [hdeg_pow _ _ (degreeOf_offPolePoly_singV5_eq_zero hgrad0 a k hka P₁),
      degreeOf_offPolePoly_singV5_eq_zero hgrad0 b k hkb P₂]
  have hdown0 : sl2Down (layerSet 0)
      (homogPartBT (globalMinOrderBT hR) (shiftPolyBT (midProf m₀) (botTopDisc R))) = 0 :=
    homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR 0 m₀
  exact degreeOf_singV_eq_zero_of_SPA2_identity p hid.1 hid.2
    (fun k hki hkj ↦ hdeg_prod _ _ p.castSucc p.succ k hki hkj)
    (fun k hki hkj ↦ hdeg_prod _ _ p.succ p.castSucc k hkj hki)
    hdown0

/-- **Tightened $\mathfrak{sl}_2$ Bound when `D.degreeOf (singV p) = 0`:**
dropping `singV p` shrinks `layerSet 0` from size `4` to size `3`, so `2 * d₁ ≤ 3 * M`!
Consequently `r ≤ 6` for multiaffine `D_r` (`M = 1`, killing 100% of `r = 7`!) and
`r ≤ 13` unconditionally (`M = 2`)! -/
theorem total_deg_le_of_degreeOf_singV_eq_zero [CharZero K] (M r : ℕ) (p : Fin 4)
    {D : MvPolynomial (Vertex 4) K} (hDne : D ≠ 0)
    (hhom : ∀ m ∈ D.support, m.sum (fun _ e ↦ e) = r)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    (hdeg : ∀ v : Vertex 4, D.degreeOf v ≤ M)
    (hsing0 : D.degreeOf (singV p) = 0)
    (hdown : ∀ j : Fin 3, sl2Down (layerSet j) D = 0) :
    r ≤ (3 * M) / 2 + 3 * M + 2 * M := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hDne
  have hlayers := support_layer_sums_le_of_sl2Down_eq_zero M hdeg hdown hm
  set d₁ := ∑ v ∈ layerSet 0, m v
  set d₂ := ∑ v ∈ layerSet 1, m v
  set d₃ := ∑ v ∈ layerSet 2, m v
  let S0' : Finset (Vertex 4) := (layerSet 0).erase (singV p)
  have hcard : S0'.card = 3 :=
    (by decide : ∀ p : Fin 4, ((layerSet 0).erase (singV p)).card = 3) p
  have hmem_sp : singV p ∈ layerSet 0 :=
    (by decide : ∀ p : Fin 4, singV p ∈ layerSet 0) p
  have hTne : triHomogPart d₁ d₂ d₃ D ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Vertex 4) K ↦ f.coeff m) h0
    rw [coeff_triHomogPart, ite_eq_left ⟨rfl, rfl, rfl⟩, AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hm hc
  have hTdeg : ∀ v : Vertex 4, (triHomogPart d₁ d₂ d₃ D).degreeOf v ≤ M := fun v ↦ by
    classical
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne := mem_support_iff.mp hs; rw [coeff_triHomogPart] at hne
    split_ifs at hne with hc
    · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hdeg v)
    · exact absurd rfl hne
  have hT_sp0 : (triHomogPart d₁ d₂ d₃ D).degreeOf (singV p) = 0 := by
    classical
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne := mem_support_iff.mp hs; rw [coeff_triHomogPart] at hne
    split_ifs at hne with hc
    · exact (monomial_le_degreeOf (singV p) (mem_support_iff.mpr hne)).trans_eq hsing0
    · exact absurd rfl hne
  have hT_hom : IsLayerHomog S0' d₁ (triHomogPart d₁ d₂ d₃ D) := by
    intro s hs
    have hne := mem_support_iff.mp hs; rw [coeff_triHomogPart] at hne
    have hcond : ∑ v ∈ layerSet 0, s v = d₁ := by
      by_contra hnot
      have hnot3 : ¬ (∑ v ∈ layerSet 0, s v = d₁ ∧ ∑ v ∈ layerSet 1, s v = d₂ ∧ ∑ v ∈ layerSet 2, s v = d₃) :=
        fun h ↦ hnot h.1
      rw [ite_eq_right hnot3] at hne; exact hne rfl
    have hsp0 : s (singV p) = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (singV p) hs).trans_eq hT_sp0)
    rw [← Finset.add_sum_erase (layerSet 0) _ hmem_sp, hsp0, zero_add] at hcond
    exact hcond
  have hT_down0 : sl2Down S0' (triHomogPart d₁ d₂ d₃ D) = 0 := by
    have hpd0 : pderiv (singV p) (triHomogPart d₁ d₂ d₃ D) = 0 := by
      ext s; rw [coeff_pderiv]
      have hc0 : (triHomogPart d₁ d₂ d₃ D).coeff (s + Finsupp.single (singV p) 1) = 0 := by
        by_contra hne
        have hle := (monomial_le_degreeOf (singV p) (mem_support_iff.mpr hne)).trans_eq hT_sp0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      simp [hc0]
    have hfull0 : sl2Down (layerSet 0) (triHomogPart d₁ d₂ d₃ D) = 0 := by
      ext s
      have hD0 : (sl2Down (layerSet 0) D).coeff s = 0 := by rw [hdown 0]; simp
      unfold sl2Down at hD0 ⊢
      rw [MvPolynomial.coeff_sum] at hD0 ⊢
      simp_rw [coeff_pderiv] at hD0 ⊢
      rw [AddMonoidAlgebra.coeff_zero]
      set P0 : Prop :=
        (∑ w ∈ layerSet 0, s w) + 1 = d₁ ∧
        (∑ w ∈ layerSet 1, s w) = d₂ ∧
        (∑ w ∈ layerSet 2, s w) = d₃
      have hterm (v : Vertex 4) (hv : v ∈ layerSet 0) :
          (triHomogPart d₁ d₂ d₃ D).coeff (s + Finsupp.single v 1) * ((s v : K) + 1) =
            if P0 then D.coeff (s + Finsupp.single v 1) * ((s v : K) + 1) else 0 := by
        have hs0 : ∑ w ∈ layerSet 0, (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w =
            (∑ w ∈ layerSet 0, s w) + 1 := by
          simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hne; exact Finsupp.single_eq_of_ne hne
          · intro hnot; exact absurd hv hnot
        have hs1 : ∑ w ∈ layerSet 1, (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w =
            ∑ w ∈ layerSet 1, s w := by
          simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib, add_eq_left]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hne : v ≠ w := fun h ↦ by
            subst h; simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw; omega
          exact Finsupp.single_eq_of_ne (Ne.symm hne)
        have hs2 : ∑ w ∈ layerSet 2, (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w =
            ∑ w ∈ layerSet 2, s w := by
          simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib, add_eq_left]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hne : v ≠ w := fun h ↦ by
            subst h; simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw; omega
          exact Finsupp.single_eq_of_ne (Ne.symm hne)
        rw [coeff_triHomogPart, hs0, hs1, hs2]
        by_cases hP0 : P0
        · rw [ite_eq_left hP0, ite_eq_left hP0]
        · rw [ite_eq_right hP0, ite_eq_right hP0, zero_mul]
      rw [Finset.sum_congr rfl hterm]
      by_cases hP0 : P0
      · simp_rw [ite_eq_left hP0]; exact hD0
      · simp_rw [ite_eq_right hP0]; simp
    unfold sl2Down at hfull0 ⊢
    rw [← Finset.add_sum_erase (layerSet 0) _ hmem_sp, hpd0, zero_add] at hfull0
    exact hfull0
  have hd1_le : 2 * d₁ ≤ 3 * M := by
    by_contra hgt
    exact hTne (eq_zero_of_sl2Down_eq_zero S0' M d₁ hT_hom hTdeg hT_down0 (by rw [hcard]; omega))
  have hmb : m bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hm).trans_eq hbot)
  have hmt : m top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hm).trans_eq htop)
  have htot : d₁ + d₂ + d₃ = m.sum (fun _ e ↦ e) := by
    have hd01 : Disjoint (layerSet 0) (layerSet 1) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd012 : Disjoint (layerSet 0 ∪ layerSet 1) (layerSet 2) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_union, layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    dsimp only [d₁, d₂, d₃]
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd012, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv
    have hcases : v = bot4V ∨ v = top4V :=
      (by decide : ∀ v : Vertex 4, v ∉ (layerSet 0 ∪ layerSet 1) ∪ layerSet 2 → v = bot4V ∨ v = top4V) v hv
    rcases hcases with rfl | rfl
    · exact hmb
    · exact hmt
  have hmr := hhom m hm
  omega

/-- **Theorem SPA-2 Corollary (`r ≤ 6` for Multiaffine `D_r`, Killing 100% of `r = 7`!):** -/
theorem thm_SPA2_globalMinOrderBT_le_six_of_multiaffine [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hR : AllDegCandidate (complementPoly Q))
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha (complementPoly Q)) ≠ 0)
    (hne : homogPartBT (globalMinOrderBT hR)
      (shiftPolyBT (midProf m₀) (botTopDisc (complementPoly Q))) ≠ 0)
    (hMA_D : ∀ v : Vertex 4,
      (homogPartBT (globalMinOrderBT hR)
        (shiftPolyBT (midProf m₀) (botTopDisc (complementPoly Q)))).degreeOf v ≤ 1)
    (p : Fin 4)
    (heq_p : ∀ u : Vertex 5 → K, poleC (complementPoly Q) m₀ p.castSucc u =
      poleC (complementPoly Q) m₀ p.succ u)
    (hsep : ∀ m : Fin 5, m ≠ p.castSucc → m ≠ p.succ →
      ∃ u : Vertex 5 → K, poleC (complementPoly Q) m₀ m u ≠
        poleC (complementPoly Q) m₀ p.castSucc u)
    (hsurj_i : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.castSucc u v = y v)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.succ u v = y v) :
    globalMinOrderBT hR ≤ 6 := by
  by_cases hr3 : 3 ≤ globalMinOrderBT hR
  · set R := complementPoly Q
    have hsing0 := thm_SPA2_degreeOf_singV_eq_zero h hR hα₀ hr3 p heq_p hsep hsurj_i hsurj_j
    have hαR : allDegAlpha R ≠ 0 := by
      intro h0; rw [allDegAlpha_complementPoly] at h0
      exact h.hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
    have hΔR : allDegDisc R = 0 := by
      unfold allDegDisc
      rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
        allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
      have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
        have := h.hΔ; unfold allDegDisc at this; linear_combination this
      rw [hc, map_zero]
    set r := globalMinOrderBT hR
    set D := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
    have hbt := botTopDisc_deg_bot_top hR.multiAffine
    have hdeg_h (v : Vertex 4) : D.degreeOf v ≤ (shiftPolyBT (midProf m₀) (botTopDisc R)).degreeOf v := by
      classical
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun s hs ↦ ?_
      have hne' := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hne'
      split_ifs at hne' with hsr
      · exact monomial_le_degreeOf v (mem_support_iff.mpr hne')
      · exact absurd rfl hne'
    have hbot : D.degreeOf bot4V = 0 :=
      Nat.eq_zero_of_le_zero ((hdeg_h bot4V).trans ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
    have htop : D.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((hdeg_h top4V).trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
    have hhom : ∀ s ∈ D.support, s.sum (fun _ e ↦ e) = r := fun s hs ↦ by
      have hne' := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hne'
      by_contra hnot; rw [ite_eq_right hnot] at hne'; exact hne' rfl
    have hle := total_deg_le_of_degreeOf_singV_eq_zero 1 r p hne hhom hbot htop hMA_D hsing0
      (fun j ↦ homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR j m₀)
    omega
  · omega

/-- **Theorem SPA-2 Corollary (`r ≤ 13` Unconditional on Size-2 `poleC`-Classes):** -/
theorem thm_SPA2_globalMinOrderBT_le_thirteen [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hR : AllDegCandidate (complementPoly Q))
    {m₀ : Fin 3 → K} (hα₀ : eval m₀ (allDegAlpha (complementPoly Q)) ≠ 0)
    (hne : homogPartBT (globalMinOrderBT hR)
      (shiftPolyBT (midProf m₀) (botTopDisc (complementPoly Q))) ≠ 0)
    (p : Fin 4)
    (heq_p : ∀ u : Vertex 5 → K, poleC (complementPoly Q) m₀ p.castSucc u =
      poleC (complementPoly Q) m₀ p.succ u)
    (hsep : ∀ m : Fin 5, m ≠ p.castSucc → m ≠ p.succ →
      ∃ u : Vertex 5 → K, poleC (complementPoly Q) m₀ m u ≠
        poleC (complementPoly Q) m₀ p.castSucc u)
    (hsurj_i : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.castSucc u v = y v)
    (hsurj_j : ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap (complementPoly Q) m₀ p.succ u v = y v) :
    globalMinOrderBT hR ≤ 13 := by
  by_cases hr3 : 3 ≤ globalMinOrderBT hR
  · set R := complementPoly Q
    have hsing0 := thm_SPA2_degreeOf_singV_eq_zero h hR hα₀ hr3 p heq_p hsep hsurj_i hsurj_j
    have hαR : allDegAlpha R ≠ 0 := by
      intro h0; rw [allDegAlpha_complementPoly] at h0
      exact h.hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
    have hΔR : allDegDisc R = 0 := by
      unfold allDegDisc
      rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
        allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
      have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
        have := h.hΔ; unfold allDegDisc at this; linear_combination this
      rw [hc, map_zero]
    set r := globalMinOrderBT hR
    set D := homogPartBT r (shiftPolyBT (midProf m₀) (botTopDisc R))
    have hbt := botTopDisc_deg_bot_top hR.multiAffine
    have hdeg_h (v : Vertex 4) : D.degreeOf v ≤ (shiftPolyBT (midProf m₀) (botTopDisc R)).degreeOf v := by
      classical
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun s hs ↦ ?_
      have hne' := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hne'
      split_ifs at hne' with hsr
      · exact monomial_le_degreeOf v (mem_support_iff.mpr hne')
      · exact absurd rfl hne'
    have hbot : D.degreeOf bot4V = 0 :=
      Nat.eq_zero_of_le_zero ((hdeg_h bot4V).trans ((degreeOf_shiftPolyBT_le _ bot4V _).trans_eq hbt.1))
    have htop : D.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((hdeg_h top4V).trans ((degreeOf_shiftPolyBT_le _ top4V _).trans_eq hbt.2))
    have hdeg2 : ∀ v : Vertex 4, D.degreeOf v ≤ 2 := fun v ↦ by
      have hbt2 : (botTopDisc R).degreeOf v ≤ 2 := by
        have h1 (P : MvPolynomial (Vertex 4) K) (hP : P.degreeOf v ≤ 1) (u : Vertex 4) :
            (pderiv u P).degreeOf v ≤ 1 := (pderiv_degreeOf_le_bt u v P).trans hP
        have h2 (P : MvPolynomial (Vertex 4) K) (hP : P.degreeOf v ≤ 1) (u : Vertex 4) :
            (killVarBT u P).degreeOf v ≤ 1 := (degreeOf_killVarBT_le u v P).trans hP
        unfold botTopDisc
        refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le v _ _).trans
            (Nat.add_le_add (h1 _ (h1 _ (hR.multiAffine v) _) _) (h2 _ (h2 _ (hR.multiAffine v) _) _))
        · exact (degreeOf_mul_le v _ _).trans
            (Nat.add_le_add (h1 _ (h2 _ (hR.multiAffine v) _) _) (h2 _ (h1 _ (hR.multiAffine v) _) _))
      exact (hdeg_h v).trans ((degreeOf_shiftPolyBT_le _ v _).trans hbt2)
    have hhom : ∀ s ∈ D.support, s.sum (fun _ e ↦ e) = r := fun s hs ↦ by
      have hne' := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hne'
      by_contra hnot; rw [ite_eq_right hnot] at hne'; exact hne' rfl
    have hle := total_deg_le_of_degreeOf_singV_eq_zero 2 r p hne hhom hbot htop hdeg2 hsing0
      (fun j ↦ homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR j m₀)
    omega
  · omega

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
