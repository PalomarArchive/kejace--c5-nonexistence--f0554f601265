module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaClose

/-!
# Pure-Kernel `Ω₆` Triple-Pole Cancellation & Free-`W₁` Leaf `(α)` Wronskian (`d ≤ 16`)

This module proves three completely elementary, characteristic-free pure-kernel theorems over
**ANY infinite field `K`** (no `CharZero`, no Jacobians!) that form the engine of the final
Leaf `(α)` closure:

1. **`eq_lin_comb_p0_p1_of_four_vanish`:**
   Any multiaffine `B : MvPolynomial (Fin 6) K` vanishing on the four codimension-2 subspaces
   `{a0 = a1 = a3}`, `{a0 = a2 ∧ a3 = a5}`, `{a0 = a1 ∧ a4 = a5}`, and `{a0 = a2 = a4}`
   lies in the exact 2-dimensional space `K · p₀ + K · p₁`, where
   `p₀ = (X 5 - X 3)*(X 4 - X 2)*(X 1 - X 0)`, `p₁ = (X 5 - X 4)*(X 3 - X 1)*(X 2 - X 0)`,
   and `p₀ - p₁ = omega6Poly`!
   (Proved by 62 pure unit-propagation steps from `block_coeff_sum_eq_zero` and `pair2_coeff_sum_eq_zero`.)
2. **`omega6_triple_homog_kill`:**
   For ANY three multiaffine polynomials `B₂, B₃, B₄ : MvPolynomial (Fin 6) K` with `¬ omega6Poly ∣ B₄`,
   nonzero scalars `α₂, α₃, α₄ : K`, and ANY homogeneous polynomial `F : MvPolynomial (Fin 3) K`
   (with coefficients depending on the 4 `upper 1` weight-1 variables `w01, w12, w13, w14`):
   if `F` vanishes identically on
   `(-B₂(w_{-2}) / (α₂ Ω₆(w_{-2})), -B₃(w_{-3}) / (α₃ Ω₆(w_{-3})), -B₄(w_{-4}) / (α₄ Ω₆(w_{-4})))`
   along `V(Ω₆(w_{-0}))`, then **`F = 0`**!
3. **`leafAlpha_freeW1_wronskian_on_V_omega6`:**
   From `LeafAlphaPoleStep.omega6_dvd_M0_of_leafAlpha` and `leafAlphaBezoutPair_identity`,
   on `w1DiagLowerSub j₀` (keeping `e_{j₀}` **completely free**!), whenever `Ω₆(lowerW2 a j₀) = 0`
   and `lowerA4 k ≠ 0` (`k ≠ j₀`), BOTH
   `A(up j₀) * W_{Y_{dIdx i j₀}}(P)(up i) = 0` AND `B(up j₀) * W_{Y_{dIdx i j₀}}(P)(up i) = 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section Omega6Characterization

variable {K : Type*} [Field K]

/-- First 3-factor cubic `p₀ = (X 5 - X 3)*(X 4 - X 2)*(X 1 - X 0)`. -/
def om6P0 : MvPolynomial (Fin 6) K :=
  (X 5 - X 3) * (X 4 - X 2) * (X 1 - X 0)

/-- Second 3-factor cubic `p₁ = (X 5 - X 4)*(X 3 - X 1)*(X 2 - X 0)`. -/
def om6P1 : MvPolynomial (Fin 6) K :=
  (X 5 - X 4) * (X 3 - X 1) * (X 2 - X 0)

theorem om6P0_sub_om6P1 : (om6P0 (K := K)) - om6P1 = omega6Poly := by
  dsimp only [om6P0, om6P1, omega6Poly]; ring

theorem eval_om6P0 (w : Fin 6 → K) :
    eval w (om6P0 (K := K)) = (w 5 - w 3) * (w 4 - w 2) * (w 1 - w 0) := by
  simp [om6P0]

theorem eval_om6P1 (w : Fin 6 → K) :
    eval w (om6P1 (K := K)) = (w 5 - w 4) * (w 3 - w 1) * (w 2 - w 0) := by
  simp [om6P1]

theorem degreeOf_om6P0_le_one (i : Fin 6) : (om6P0 (K := K)).degreeOf i ≤ 1 := by
  have hd (a b : Fin 6) : (X a - X b : MvPolynomial (Fin 6) K).degreeOf i ≤ (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    refine (degreeOf_sub_le i (X a) (X b)).trans ?_
    by_cases ha : i = a <;> by_cases hb : i = b
    · subst ha; subst hb; simp [MvPolynomial.degreeOf_X]
    · subst ha; simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X_of_ne hb]
    · subst hb; simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X_of_ne ha]
    · simp [MvPolynomial.degreeOf_X_of_ne ha, MvPolynomial.degreeOf_X_of_ne hb]
  dsimp only [om6P0]
  refine (degreeOf_mul_le i _ _).trans ?_
  refine (Nat.add_le_add (degreeOf_mul_le i _ _) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (hd 5 3) (hd 4 2)) (hd 1 0)).trans ?_
  fin_cases i <;> decide

theorem degreeOf_om6P1_le_one (i : Fin 6) : (om6P1 (K := K)).degreeOf i ≤ 1 := by
  have hd (a b : Fin 6) : (X a - X b : MvPolynomial (Fin 6) K).degreeOf i ≤ (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    refine (degreeOf_sub_le i (X a) (X b)).trans ?_
    by_cases ha : i = a <;> by_cases hb : i = b
    · subst ha; subst hb; simp [MvPolynomial.degreeOf_X]
    · subst ha; simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X_of_ne hb]
    · subst hb; simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X_of_ne ha]
    · simp [MvPolynomial.degreeOf_X_of_ne ha, MvPolynomial.degreeOf_X_of_ne hb]
  dsimp only [om6P1]
  refine (degreeOf_mul_le i _ _).trans ?_
  refine (Nat.add_le_add (degreeOf_mul_le i _ _) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (hd 5 4) (hd 3 1)) (hd 2 0)).trans ?_
  fin_cases i <;> decide

/-- Exact 2-pair coefficient-sum vanishing lemma over ANY infinite field `K`:
if a multiaffine polynomial `G : MvPolynomial (Fin 6) K` vanishes whenever `w` is constant on
disjoint pairs `P₁ = {a, b}` and `P₂ = {c, d}`, then for every `k₁, k₂ : ℕ` and `U` disjoint
from `P₁ ∪ P₂`, `∑_{R₁ ⊆ P₁, |R₁|=k₁} ∑_{R₂ ⊆ P₂, |R₂|=k₂} G.coeff (sqExp6 (R₁ ∪ R₂ ∪ U)) = 0`! -/
theorem pair2_coeff_sum_eq_zero [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (P₁ P₂ : Finset (Fin 6)) (hdisj12 : Disjoint P₁ P₂)
    (hvan : ∀ (t₁ t₂ : K) (w : Fin 6 → K),
      eval (fun i ↦ if i ∈ P₁ then t₁ else if i ∈ P₂ then t₂ else w i) G = 0)
    (k₁ k₂ : ℕ) (U : Finset (Fin 6)) (hdisj1 : Disjoint P₁ U) (hdisj2 : Disjoint P₂ U) :
    ∑ R₁ ∈ P₁.powerset.filter (fun R ↦ R.card = k₁),
      ∑ R₂ ∈ P₂.powerset.filter (fun R ↦ R.card = k₂),
        G.coeff (sqExp6 (R₁ ∪ R₂ ∪ U)) = 0 := by
  classical
  let φ : Fin 6 → Fin 2 ⊕ Fin 6 := fun i ↦
    if i ∈ P₁ then Sum.inl 0 else if i ∈ P₂ then Sum.inl 1 else Sum.inr i
  have hren0 : rename φ G = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 2 ⊕ Fin 6) K)) one_ne_zero fun a _ ↦ ?_
    rw [eval_rename]
    have hfn : a ∘ φ = fun i ↦ if i ∈ P₁ then a (Sum.inl 0) else if i ∈ P₂ then a (Sum.inl 1) else a (Sum.inr i) := by
      funext i; dsimp [φ]; split_ifs <;> rfl
    rw [hfn]
    exact hvan (a (Sum.inl 0)) (a (Sum.inl 1)) (fun i ↦ a (Sum.inr i))
  let target : (Fin 2 ⊕ Fin 6) →₀ ℕ :=
    Finsupp.single (Sum.inl 0) k₁ + Finsupp.single (Sum.inl 1) k₂ +
    ∑ i ∈ U, Finsupp.single (Sum.inr i) 1
  have hcoeff : ((rename φ) G).coeff target = 0 := by
    rw [hren0, AddMonoidAlgebra.coeff_zero]; rfl
  conv_lhs at hcoeff => rw [eq_sum_sqExp6_of_multiaffine hMA]
  rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
  have hterm (S : Finset (Fin 6)) :
      (rename φ (C (G.coeff (sqExp6 S)) * ∏ i ∈ S, (X i : MvPolynomial (Fin 6) K))).coeff target =
        if (S ∩ P₁).card = k₁ ∧ (S ∩ P₂).card = k₂ ∧ (S \ (P₁ ∪ P₂)) = U then G.coeff (sqExp6 S) else 0 := by
    rw [map_mul, rename_C, map_prod]
    have hprod_eq : (∏ i ∈ S, rename φ (X i : MvPolynomial (Fin 6) K)) =
        monomial (Finsupp.single (Sum.inl 0) (S ∩ P₁).card +
                  Finsupp.single (Sum.inl 1) (S ∩ P₂).card +
                  ∑ i ∈ S \ (P₁ ∪ P₂), Finsupp.single (Sum.inr i) 1) 1 := by
      have hsplit : S = (S ∩ P₁) ∪ ((S ∩ P₂) ∪ (S \ (P₁ ∪ P₂))) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hd1 : Disjoint (S ∩ P₁) ((S ∩ P₂) ∪ (S \ (P₁ ∪ P₂))) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases Finset.mem_union.mp hx2 with h2 | h3
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp h2).2
        · exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_left P₂ (Finset.mem_inter.mp hx1).2)
      have hd2 : Disjoint (S ∩ P₂) (S \ (P₁ ∪ P₂)) := by
        refine Finset.disjoint_left.mpr fun x hx2 hx3 ↦ ?_
        exact (Finset.mem_sdiff.mp hx3).2 (Finset.mem_union_right P₁ (Finset.mem_inter.mp hx2).2)
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hd1, Finset.prod_union hd2]
      have h1 : (∏ i ∈ S ∩ P₁, rename φ (X i : MvPolynomial (Fin 6) K)) =
          monomial (Finsupp.single (Sum.inl 0) (S ∩ P₁).card) 1 := by
        have ha : ∀ i ∈ S ∩ P₁, rename φ (X i : MvPolynomial (Fin 6) K) = X (Sum.inl 0) := fun i hi ↦ by
          rw [rename_X]; simp [φ, (Finset.mem_inter.mp hi).2]
        rw [Finset.prod_congr rfl ha, Finset.prod_const, X_pow_eq_monomial]
      have h2 : (∏ i ∈ S ∩ P₂, rename φ (X i : MvPolynomial (Fin 6) K)) =
          monomial (Finsupp.single (Sum.inl 1) (S ∩ P₂).card) 1 := by
        have ha : ∀ i ∈ S ∩ P₂, rename φ (X i : MvPolynomial (Fin 6) K) = X (Sum.inl 1) := fun i hi ↦ by
          rw [rename_X]
          have hP2 := (Finset.mem_inter.mp hi).2
          have hnP1 : i ∉ P₁ := Finset.disjoint_right.mp hdisj12 hP2
          simp [φ, hnP1, hP2]
        rw [Finset.prod_congr rfl ha, Finset.prod_const, X_pow_eq_monomial]
      have h3 : (∏ i ∈ S \ (P₁ ∪ P₂), rename φ (X i : MvPolynomial (Fin 6) K)) =
          monomial (∑ i ∈ S \ (P₁ ∪ P₂), Finsupp.single (Sum.inr i) 1) 1 := by
        have hb : ∀ i ∈ S \ (P₁ ∪ P₂), rename φ (X i : MvPolynomial (Fin 6) K) = X (Sum.inr i) := fun i hi ↦ by
          rw [rename_X]
          have hnot := (Finset.mem_sdiff.mp hi).2
          have hn1 : i ∉ P₁ := fun h ↦ hnot (Finset.mem_union_left P₂ h)
          have hn2 : i ∉ P₂ := fun h ↦ hnot (Finset.mem_union_right P₁ h)
          simp [φ, hn1, hn2]
        rw [Finset.prod_congr rfl hb, monomial_eq, map_one, one_mul, Finsupp.prod]
        have hsupp : (∑ i ∈ S \ (P₁ ∪ P₂), Finsupp.single (Sum.inr i : Fin 2 ⊕ Fin 6) 1).support =
            (S \ (P₁ ∪ P₂)).image Sum.inr := by
          ext x
          simp only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.mem_image]
          cases x with
          | inl r => simp
          | inr j =>
            simp only [Sum.inr.injEq, Finset.sum_ite_eq']
            by_cases hj : j ∈ S \ (P₁ ∪ P₂) <;> simp [hj]
        rw [hsupp, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hj]
      rw [h1, h2, h3, monomial_mul, monomial_mul, one_mul, one_mul, add_assoc]
    rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial]
    have hiff : (Finsupp.single (Sum.inl 0) (S ∩ P₁).card + Finsupp.single (Sum.inl 1) (S ∩ P₂).card +
          ∑ i ∈ S \ (P₁ ∪ P₂), Finsupp.single (Sum.inr i) 1 = target) ↔
        ((S ∩ P₁).card = k₁ ∧ (S ∩ P₂).card = k₂ ∧ S \ (P₁ ∪ P₂) = U) := by
      constructor
      · intro heq
        have hsum0 (r : Fin 2) (T : Finset (Fin 6)) :
            ∑ i ∈ T, (Finsupp.single (Sum.inr i : Fin 2 ⊕ Fin 6) 1) (Sum.inl r) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp
        refine ⟨?_, ?_, ?_⟩
        · have h0 := congrArg (fun f : (Fin 2 ⊕ Fin 6) →₀ ℕ ↦ f (Sum.inl 0)) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply,
            Sum.inl.injEq, Fin.reduceEq, Sum.inr_ne_inl, ↓reduceIte, Finset.sum_const_zero, add_zero] at h0
          exact h0
        · have h1 := congrArg (fun f : (Fin 2 ⊕ Fin 6) →₀ ℕ ↦ f (Sum.inl 1)) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply,
            Sum.inl.injEq, Fin.reduceEq, Sum.inr_ne_inl, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] at h1
          exact h1
        · ext j
          have hj := congrArg (fun f : (Fin 2 ⊕ Fin 6) →₀ ℕ ↦ f (Sum.inr j)) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply,
            reduceCtorEq, ↓reduceIte, zero_add, Sum.inr.injEq, Finset.sum_ite_eq'] at hj
          by_cases h1 : j ∈ S \ (P₁ ∪ P₂) <;> by_cases h2 : j ∈ U <;> simp_all
      · rintro ⟨hc1, hc2, hsd⟩; rw [hc1, hc2, hsd]
    by_cases hcond : (S ∩ P₁).card = k₁ ∧ (S ∩ P₂).card = k₂ ∧ S \ (P₁ ∪ P₂) = U
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
  simp_rw [hterm] at hcoeff
  rw [← Finset.sum_filter] at hcoeff
  rw [← hcoeff, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2 ∪ U) ?_ ?_ ?_ ?_
  · rintro ⟨R₁, R₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hR1 := Finset.mem_filter.mp h1
    have hR2 := Finset.mem_filter.mp h2
    have h1sub : R₁ ⊆ P₁ := Finset.mem_powerset.mp hR1.1
    have h2sub : R₂ ⊆ P₂ := Finset.mem_powerset.mp hR2.1
    have hi1 : (R₁ ∪ R₂ ∪ U) ∩ P₁ = R₁ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hx1 | hx2) | hxU, hP1⟩
        · exact hx1
        · exact False.elim (Finset.disjoint_left.mp hdisj12 hP1 (h2sub hx2))
        · exact False.elim (Finset.disjoint_left.mp hdisj1 hP1 hxU)
      · intro hx1; exact ⟨Or.inl (Or.inl hx1), h1sub hx1⟩
    have hi2 : (R₁ ∪ R₂ ∪ U) ∩ P₂ = R₂ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hx1 | hx2) | hxU, hP2⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj12 (h1sub hx1) hP2)
        · exact hx2
        · exact False.elim (Finset.disjoint_left.mp hdisj2 hP2 hxU)
      · intro hx2; exact ⟨Or.inl (Or.inr hx2), h2sub hx2⟩
    have hsd : (R₁ ∪ R₂ ∪ U) \ (P₁ ∪ P₂) = U := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hx1 | hx2) | hxU, hn⟩
        · exact False.elim (hn (Or.inl (h1sub hx1)))
        · exact False.elim (hn (Or.inr (h2sub hx2)))
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, fun h ↦ h.elim (fun h1 ↦ Finset.disjoint_left.mp hdisj1 h1 hxU)
          (fun h2 ↦ Finset.disjoint_left.mp hdisj2 h2 hxU)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi1, hi2, hsd]; exact ⟨hR1.2, hR2.2, rfl⟩⟩
  · rintro ⟨R₁, R₂⟩ hp ⟨R₁', R₂'⟩ hp' heq
    have hsub (A B : Finset (Fin 6)) (hA : A ⊆ P₁) (hB : B ⊆ P₂) :
        (A ∪ B ∪ U) ∩ P₁ = A ∧ (A ∪ B ∪ U) ∩ P₂ = B := by
      constructor <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
      · constructor
        · rintro ⟨(hx1 | hx2) | hxU, hP1⟩
          · exact hx1
          · exact False.elim (Finset.disjoint_left.mp hdisj12 hP1 (hB hx2))
          · exact False.elim (Finset.disjoint_left.mp hdisj1 hP1 hxU)
        · intro hx; exact ⟨Or.inl (Or.inl hx), hA hx⟩
      · constructor
        · rintro ⟨(hx1 | hx2) | hxU, hP2⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj12 (hA hx1) hP2)
          · exact hx2
          · exact False.elim (Finset.disjoint_left.mp hdisj2 hP2 hxU)
        · intro hx; exact ⟨Or.inl (Or.inr hx), hB hx⟩
    have h1 := hsub R₁ R₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1)
    have h2 := hsub R₁' R₂' (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp').1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp').2).1)
    ext1
    · rw [← h1.1, ← h2.1, heq]
    · rw [← h1.2, ← h2.2, heq]
  · intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hc1, hc2, hsd⟩
    refine ⟨(S ∩ P₁, S ∩ P₂), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hc1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hc2⟩⟩, ?_⟩
    rw [← hsd]; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · intro _ _; rfl

private def finsetOf6 (b0 b1 b2 b3 b4 b5 : Bool) : Finset (Fin 6) :=
  (if b0 then insert 0 else id) ((if b1 then insert 1 else id) ((if b2 then insert 2 else id)
  ((if b3 then insert 3 else id) ((if b4 then insert 4 else id) (if b5 then {5} else ∅)))))

private theorem finset_eq_finsetOf6 (S : Finset (Fin 6)) :
    S = finsetOf6 (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S))
      (decide (3 ∈ S)) (decide (4 ∈ S)) (decide (5 ∈ S)) := by
  ext i
  fin_cases i <;> by_cases h0 : (0 : Fin 6) ∈ S <;> by_cases h1 : (1 : Fin 6) ∈ S <;>
    by_cases h2 : (2 : Fin 6) ∈ S <;> by_cases h3 : (3 : Fin 6) ∈ S <;>
    by_cases h4 : (4 : Fin 6) ∈ S <;> by_cases h5 : (5 : Fin 6) ∈ S <;>
    simp [finsetOf6, h0, h1, h2, h3, h4, h5]

private theorem finset_fin6_eq_zero_of_all64 {K : Type*} [Zero K] (cf : Finset (Fin 6) → K)
    (hc0 : cf ∅ = 0) (hc1 : cf {0} = 0) (hc2 : cf {1} = 0) (hc3 : cf {0, 1} = 0)
    (hc4 : cf {2} = 0) (hc5 : cf {0, 2} = 0) (hc6 : cf {1, 2} = 0) (hc7 : cf {0, 1, 2} = 0)
    (hc8 : cf {3} = 0) (hc9 : cf {0, 3} = 0) (hc10 : cf {1, 3} = 0) (hc11 : cf {0, 1, 3} = 0)
    (hc12 : cf {2, 3} = 0) (hc13 : cf {0, 2, 3} = 0) (hc14 : cf {1, 2, 3} = 0) (hc15 : cf {0, 1, 2, 3} = 0)
    (hc16 : cf {4} = 0) (hc17 : cf {0, 4} = 0) (hc18 : cf {1, 4} = 0) (hc19 : cf {0, 1, 4} = 0)
    (hc20 : cf {2, 4} = 0) (hc21 : cf {0, 2, 4} = 0) (hc22 : cf {1, 2, 4} = 0) (hc23 : cf {0, 1, 2, 4} = 0)
    (hc24 : cf {3, 4} = 0) (hc25 : cf {0, 3, 4} = 0) (hc26 : cf {1, 3, 4} = 0) (hc27 : cf {0, 1, 3, 4} = 0)
    (hc28 : cf {2, 3, 4} = 0) (hc29 : cf {0, 2, 3, 4} = 0) (hc30 : cf {1, 2, 3, 4} = 0) (hc31 : cf {0, 1, 2, 3, 4} = 0)
    (hc32 : cf {5} = 0) (hc33 : cf {0, 5} = 0) (hc34 : cf {1, 5} = 0) (hc35 : cf {0, 1, 5} = 0)
    (hc36 : cf {2, 5} = 0) (hc37 : cf {0, 2, 5} = 0) (hc38 : cf {1, 2, 5} = 0) (hc39 : cf {0, 1, 2, 5} = 0)
    (hc40 : cf {3, 5} = 0) (hc41 : cf {0, 3, 5} = 0) (hc42 : cf {1, 3, 5} = 0) (hc43 : cf {0, 1, 3, 5} = 0)
    (hc44 : cf {2, 3, 5} = 0) (hc45 : cf {0, 2, 3, 5} = 0) (hc46 : cf {1, 2, 3, 5} = 0) (hc47 : cf {0, 1, 2, 3, 5} = 0)
    (hc48 : cf {4, 5} = 0) (hc49 : cf {0, 4, 5} = 0) (hc50 : cf {1, 4, 5} = 0) (hc51 : cf {0, 1, 4, 5} = 0)
    (hc52 : cf {2, 4, 5} = 0) (hc53 : cf {0, 2, 4, 5} = 0) (hc54 : cf {1, 2, 4, 5} = 0) (hc55 : cf {0, 1, 2, 4, 5} = 0)
    (hc56 : cf {3, 4, 5} = 0) (hc57 : cf {0, 3, 4, 5} = 0) (hc58 : cf {1, 3, 4, 5} = 0) (hc59 : cf {0, 1, 3, 4, 5} = 0)
    (hc60 : cf {2, 3, 4, 5} = 0) (hc61 : cf {0, 2, 3, 4, 5} = 0) (hc62 : cf {1, 2, 3, 4, 5} = 0) (hc63 : cf {0, 1, 2, 3, 4, 5} = 0)
    (S : Finset (Fin 6)) : cf S = 0 := by
  rw [finset_eq_finsetOf6 S]
  cases decide ((0 : Fin 6) ∈ S) <;> cases decide ((1 : Fin 6) ∈ S) <;>
    cases decide ((2 : Fin 6) ∈ S) <;> cases decide ((3 : Fin 6) ∈ S) <;>
    cases decide ((4 : Fin 6) ∈ S) <;> cases decide ((5 : Fin 6) ∈ S) <;>
    dsimp only [finsetOf6, Bool.false_eq_true, ↓reduceIte, id_eq] <;> assumption

/-- **Exact 2D Characterization (`eq_lin_comb_p0_p1_of_four_vanish`):**
Over ANY infinite field `K`, any multiaffine `B : MvPolynomial (Fin 6) K` vanishing on the four
codimension-2 subspaces `{w 0 = w 1 = w 3}`, `{w 0 = w 2 ∧ w 3 = w 5}`, `{w 0 = w 1 ∧ w 4 = w 5}`,
and `{w 0 = w 2 = w 4}` equals `C c₀ * om6P0 + C c₁ * om6P1`! -/
theorem eq_lin_comb_p0_p1_of_four_vanish [Infinite K] {B : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, B.degreeOf i ≤ 1)
    (h1 : ∀ (t w2 w4 w5 : K), eval ![t, t, w2, t, w4, w5] B = 0)
    (h2 : ∀ (t₁ t₂ w1 w4 : K), eval ![t₁, w1, t₁, t₂, w4, t₂] B = 0)
    (h3 : ∀ (t₁ t₂ w2 w3 : K), eval ![t₁, t₁, w2, w3, t₂, t₂] B = 0)
    (h4 : ∀ (t w1 w3 w5 : K), eval ![t, w1, t, w3, t, w5] B = 0) :
    ∃ c₀ c₁ : K, B = C c₀ * om6P0 + C c₁ * om6P1 := by
  classical
  let c₀ : K := B.coeff (sqExp6 {1, 4, 5})
  let c₁ : K := B.coeff (sqExp6 {2, 3, 5})
  let G : MvPolynomial (Fin 6) K := B - C c₀ * om6P0 - C c₁ * om6P1
  have hGMA : ∀ i : Fin 6, G.degreeOf i ≤ 1 := fun i ↦ by
    dsimp only [G]
    refine (degreeOf_sub_le i _ _).trans (max_le ((degreeOf_sub_le i _ _).trans (max_le (hMA i) ?_)) ?_)
    · exact (degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_om6P0_le_one i)
    · exact (degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_om6P1_le_one i)
  have hG1 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({0, 1, 3} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hfn : (fun i : Fin 6 ↦ if i ∈ ({0, 1, 3} : Finset (Fin 6)) then t else w i) = ![t, t, w 2, t, w 4, w 5] := by
      funext i; fin_cases i <;> rfl
    rw [hfn]; dsimp only [G]
    rw [map_sub, map_sub, map_mul, map_mul, eval_C, eval_C, eval_om6P0, eval_om6P1, h1]
    simp
  have hG4 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({0, 2, 4} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hfn : (fun i : Fin 6 ↦ if i ∈ ({0, 2, 4} : Finset (Fin 6)) then t else w i) = ![t, w 1, t, w 3, t, w 5] := by
      funext i; fin_cases i <;> rfl
    rw [hfn]; dsimp only [G]
    rw [map_sub, map_sub, map_mul, map_mul, eval_C, eval_C, eval_om6P0, eval_om6P1, h4]
    simp
  have hG2 : ∀ (t₁ t₂ : K) (w : Fin 6 → K),
      eval (fun i ↦ if i ∈ ({0, 2} : Finset (Fin 6)) then t₁ else if i ∈ ({3, 5} : Finset (Fin 6)) then t₂ else w i) G = 0 := by
    intro t₁ t₂ w
    have hfn : (fun i : Fin 6 ↦ if i ∈ ({0, 2} : Finset (Fin 6)) then t₁ else
        if i ∈ ({3, 5} : Finset (Fin 6)) then t₂ else w i) = ![t₁, w 1, t₁, t₂, w 4, t₂] := by
      funext i; fin_cases i <;> rfl
    rw [hfn]; dsimp only [G]
    rw [map_sub, map_sub, map_mul, map_mul, eval_C, eval_C, eval_om6P0, eval_om6P1, h2]
    simp
  have hG3 : ∀ (t₁ t₂ : K) (w : Fin 6 → K),
      eval (fun i ↦ if i ∈ ({0, 1} : Finset (Fin 6)) then t₁ else if i ∈ ({4, 5} : Finset (Fin 6)) then t₂ else w i) G = 0 := by
    intro t₁ t₂ w
    have hfn : (fun i : Fin 6 ↦ if i ∈ ({0, 1} : Finset (Fin 6)) then t₁ else
        if i ∈ ({4, 5} : Finset (Fin 6)) then t₂ else w i) = ![t₁, t₁, w 2, w 3, t₂, t₂] := by
      funext i; fin_cases i <;> rfl
    rw [hfn]; dsimp only [G]
    rw [map_sub, map_sub, map_mul, map_mul, eval_C, eval_C, eval_om6P0, eval_om6P1, h3]
    simp
  have hsq_inj : Function.Injective sqExp6 := by
    intro S T h; ext i
    have hi := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) h
    simp only [sqExp6, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hi
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp only [h1, h2, ↓reduceIte] at hi; exact absurd hi one_ne_zero
    · simp only [h1, h2, ↓reduceIte] at hi; exact absurd hi.symm one_ne_zero
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  have hm_ne (S T : Finset (Fin 6)) (hS : S ≠ T) :
      (∏ i ∈ S, (X i : MvPolynomial (Fin 6) K)).coeff (sqExp6 T) = 0 := by
    rw [prod_X_eq_monomial_sqExp6, coeff_monomial]
    exact if_neg (fun heq ↦ hS (hsq_inj heq))
  have hm_eq (T : Finset (Fin 6)) :
      (∏ i ∈ T, (X i : MvPolynomial (Fin 6) K)).coeff (sqExp6 T) = 1 := by
    rw [prod_X_eq_monomial_sqExp6, coeff_monomial]; simp
  have hp0_145 : (om6P0 (K := K)).coeff (sqExp6 {1, 4, 5}) = 1 := by
    have h : om6P0 (K := K) =
        (∏ i ∈ ({1, 4, 5} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 4, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 2, 5} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 2, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 3, 4} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 3, 4} : Finset (Fin 6)), X i) +
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 2, 3} : Finset (Fin 6)), X i) := by
      dsimp only [om6P0]; simp [Finset.prod_insert]; ring
    rw [h]
    simp only [coeff_sub, MvPolynomial.coeff_add, hm_eq,
      hm_ne {0, 4, 5} {1, 4, 5} (by decide), hm_ne {1, 2, 5} {1, 4, 5} (by decide),
      hm_ne {0, 2, 5} {1, 4, 5} (by decide), hm_ne {1, 3, 4} {1, 4, 5} (by decide),
      hm_ne {0, 3, 4} {1, 4, 5} (by decide), hm_ne {1, 2, 3} {1, 4, 5} (by decide),
      hm_ne {0, 2, 3} {1, 4, 5} (by decide)]
    ring
  have hp1_145 : (om6P1 (K := K)).coeff (sqExp6 {1, 4, 5}) = 0 := by
    have h : om6P1 (K := K) =
        (∏ i ∈ ({2, 3, 5} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 3, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 2, 5} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 1, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({2, 3, 4} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 3, 4} : Finset (Fin 6)), X i) +
        (∏ i ∈ ({1, 2, 4} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 1, 4} : Finset (Fin 6)), X i) := by
      dsimp only [om6P1]; simp [Finset.prod_insert]; ring
    rw [h]
    simp only [coeff_sub, MvPolynomial.coeff_add,
      hm_ne {2, 3, 5} {1, 4, 5} (by decide), hm_ne {0, 3, 5} {1, 4, 5} (by decide),
      hm_ne {1, 2, 5} {1, 4, 5} (by decide), hm_ne {0, 1, 5} {1, 4, 5} (by decide),
      hm_ne {2, 3, 4} {1, 4, 5} (by decide), hm_ne {0, 3, 4} {1, 4, 5} (by decide),
      hm_ne {1, 2, 4} {1, 4, 5} (by decide), hm_ne {0, 1, 4} {1, 4, 5} (by decide)]
    ring
  have hp0_235 : (om6P0 (K := K)).coeff (sqExp6 {2, 3, 5}) = 0 := by
    have h : om6P0 (K := K) =
        (∏ i ∈ ({1, 4, 5} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 4, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 2, 5} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 2, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 3, 4} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 3, 4} : Finset (Fin 6)), X i) +
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 2, 3} : Finset (Fin 6)), X i) := by
      dsimp only [om6P0]; simp [Finset.prod_insert]; ring
    rw [h]
    simp only [coeff_sub, MvPolynomial.coeff_add,
      hm_ne {1, 4, 5} {2, 3, 5} (by decide), hm_ne {0, 4, 5} {2, 3, 5} (by decide),
      hm_ne {1, 2, 5} {2, 3, 5} (by decide), hm_ne {0, 2, 5} {2, 3, 5} (by decide),
      hm_ne {1, 3, 4} {2, 3, 5} (by decide), hm_ne {0, 3, 4} {2, 3, 5} (by decide),
      hm_ne {1, 2, 3} {2, 3, 5} (by decide), hm_ne {0, 2, 3} {2, 3, 5} (by decide)]
    ring
  have hp1_235 : (om6P1 (K := K)).coeff (sqExp6 {2, 3, 5}) = 1 := by
    have h : om6P1 (K := K) =
        (∏ i ∈ ({2, 3, 5} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 3, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({1, 2, 5} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 1, 5} : Finset (Fin 6)), X i) -
        (∏ i ∈ ({2, 3, 4} : Finset (Fin 6)), X i) + (∏ i ∈ ({0, 3, 4} : Finset (Fin 6)), X i) +
        (∏ i ∈ ({1, 2, 4} : Finset (Fin 6)), X i) - (∏ i ∈ ({0, 1, 4} : Finset (Fin 6)), X i) := by
      dsimp only [om6P1]; simp [Finset.prod_insert]; ring
    rw [h]
    simp only [coeff_sub, MvPolynomial.coeff_add, hm_eq,
      hm_ne {0, 3, 5} {2, 3, 5} (by decide), hm_ne {1, 2, 5} {2, 3, 5} (by decide),
      hm_ne {0, 1, 5} {2, 3, 5} (by decide), hm_ne {2, 3, 4} {2, 3, 5} (by decide),
      hm_ne {0, 3, 4} {2, 3, 5} (by decide), hm_ne {1, 2, 4} {2, 3, 5} (by decide),
      hm_ne {0, 1, 4} {2, 3, 5} (by decide)]
    ring
  let cf (S : Finset (Fin 6)) : K := G.coeff (sqExp6 S)
  have hc50 : cf {1, 4, 5} = 0 := by
    dsimp only [cf, G]; rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, hp0_145, hp1_145]; dsimp only [c₀]; ring
  have hc44 : cf {2, 3, 5} = 0 := by
    dsimp only [cf, G]; rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, hp0_235, hp1_235]; dsimp only [c₁]; ring
  -- Helper wrappers for the 4 equation families:
  have b1 (k : ℕ) (U : Finset (Fin 6)) (hd : Disjoint ({0, 1, 3} : Finset (Fin 6)) U) :
      ∑ R ∈ ({0, 1, 3} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k), cf (R ∪ U) = 0 :=
    block_coeff_sum_eq_zero hGMA {0, 1, 3} hG1 k U hd
  have b4 (k : ℕ) (U : Finset (Fin 6)) (hd : Disjoint ({0, 2, 4} : Finset (Fin 6)) U) :
      ∑ R ∈ ({0, 2, 4} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k), cf (R ∪ U) = 0 :=
    block_coeff_sum_eq_zero hGMA {0, 2, 4} hG4 k U hd
  have p2 (k₁ k₂ : ℕ) (U : Finset (Fin 6))
      (hd1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (hd2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      ∑ R₁ ∈ ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k₁),
        ∑ R₂ ∈ ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k₂),
          cf (R₁ ∪ R₂ ∪ U) = 0 :=
    pair2_coeff_sum_eq_zero hGMA {0, 2} {3, 5} (by decide) hG2 k₁ k₂ U hd1 hd2
  have p3 (k₁ k₂ : ℕ) (U : Finset (Fin 6))
      (hd1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (hd2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      ∑ R₁ ∈ ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k₁),
        ∑ R₂ ∈ ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = k₂),
          cf (R₁ ∪ R₂ ∪ U) = 0 :=
    pair2_coeff_sum_eq_zero hGMA {0, 1} {4, 5} (by decide) hG3 k₁ k₂ U hd1 hd2
  -- 1-term families from B1 (k=0, 3), B4 (k=0, 3), P2 (k1,k2 ∈ {0,2}), P3 (k1,k2 ∈ {0,2}):
  have hb1_0 (U : Finset (Fin 6)) (hd : Disjoint ({0, 1, 3} : Finset (Fin 6)) U) : cf U = 0 := by
    have h := b1 0 U hd
    have hf : ({0, 1, 3} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [hf, Finset.sum_singleton, Finset.empty_union] at h; exact h
  have hb1_3 (U : Finset (Fin 6)) (hd : Disjoint ({0, 1, 3} : Finset (Fin 6)) U) : cf ({0, 1, 3} ∪ U) = 0 := by
    have h := b1 3 U hd
    have hf : ({0, 1, 3} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 3) = {{0, 1, 3}} := by decide
    rw [hf, Finset.sum_singleton] at h; exact h
  have hb4_0 (U : Finset (Fin 6)) (hd : Disjoint ({0, 2, 4} : Finset (Fin 6)) U) : cf U = 0 := by
    have h := b4 0 U hd
    have hf : ({0, 2, 4} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [hf, Finset.sum_singleton, Finset.empty_union] at h; exact h
  have hb4_3 (U : Finset (Fin 6)) (hd : Disjoint ({0, 2, 4} : Finset (Fin 6)) U) : cf ({0, 2, 4} ∪ U) = 0 := by
    have h := b4 3 U hd
    have hf : ({0, 2, 4} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 3) = {{0, 2, 4}} := by decide
    rw [hf, Finset.sum_singleton] at h; exact h
  have hp2_00 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf U = 0 := by
    have h := p2 0 0 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp2_02 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({3, 5} ∪ U) = 0 := by
    have h := p2 0 2 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{3, 5}} := by decide
    rw [f1, f2] at h; simpa using h
  have hp2_20 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({0, 2} ∪ U) = 0 := by
    have h := p2 2 0 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 2}} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp2_22 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({0, 2, 3, 5} ∪ U) = 0 := by
    have h := p2 2 2 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 2}} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{3, 5}} := by decide
    rw [f1, f2, Finset.sum_singleton, Finset.sum_singleton] at h
    have hu : ({0, 2} : Finset (Fin 6)) ∪ {3, 5} = {0, 2, 3, 5} := by decide
    rwa [hu] at h
  have hp3_00 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf U = 0 := by
    have h := p3 0 0 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp3_02 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({4, 5} ∪ U) = 0 := by
    have h := p3 0 2 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{4, 5}} := by decide
    rw [f1, f2] at h; simpa using h
  have hp3_20 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({0, 1} ∪ U) = 0 := by
    have h := p3 2 0 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 1}} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp3_22 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({0, 1, 4, 5} ∪ U) = 0 := by
    have h := p3 2 2 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 1}} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{4, 5}} := by decide
    rw [f1, f2, Finset.sum_singleton, Finset.sum_singleton] at h
    have hu : ({0, 1} : Finset (Fin 6)) ∪ {4, 5} = {0, 1, 4, 5} := by decide
    rwa [hu] at h
  -- 2-term & 3-term sum wrappers:
  have hp2_01 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({3} ∪ U) + cf ({5} ∪ U) = 0 := by
    have h := p2 0 1 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{3}, {5}} := by decide
    rw [f1, f2] at h; simpa using h
  have hp2_10 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({0} ∪ U) + cf ({2} ∪ U) = 0 := by
    have h := p2 1 0 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {2}} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp2_12 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({0, 3, 5} ∪ U) + cf ({2, 3, 5} ∪ U) = 0 := by
    have h := p2 1 2 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {2}} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{3, 5}} := by decide
    rw [f1, f2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton] at h
    have u1 : ({0} : Finset (Fin 6)) ∪ {3, 5} = {0, 3, 5} := by decide
    have u2 : ({2} : Finset (Fin 6)) ∪ {3, 5} = {2, 3, 5} := by decide
    rwa [u1, u2] at h
  have hp2_21 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 2} : Finset (Fin 6)) U) (h2 : Disjoint ({3, 5} : Finset (Fin 6)) U) :
      cf ({0, 2, 3} ∪ U) + cf ({0, 2, 5} ∪ U) = 0 := by
    have h := p2 2 1 U h1 h2
    have f1 : ({0, 2} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 2}} := by decide
    have f2 : ({3, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{3}, {5}} := by decide
    rw [f1, f2, Finset.sum_singleton, Finset.sum_pair (by decide)] at h
    have u1 : ({0, 2} : Finset (Fin 6)) ∪ {3} = {0, 2, 3} := by decide
    have u2 : ({0, 2} : Finset (Fin 6)) ∪ {5} = {0, 2, 5} := by decide
    rwa [u1, u2] at h
  have hp3_01 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({4} ∪ U) + cf ({5} ∪ U) = 0 := by
    have h := p3 0 1 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{4}, {5}} := by decide
    rw [f1, f2] at h; simpa using h
  have hp3_10 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({0} ∪ U) + cf ({1} ∪ U) = 0 := by
    have h := p3 1 0 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {1}} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 0) = {∅} := by decide
    rw [f1, f2] at h; simpa using h
  have hp3_12 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({0, 4, 5} ∪ U) + cf ({1, 4, 5} ∪ U) = 0 := by
    have h := p3 1 2 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {1}} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{4, 5}} := by decide
    rw [f1, f2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton] at h
    have u1 : ({0} : Finset (Fin 6)) ∪ {4, 5} = {0, 4, 5} := by decide
    have u2 : ({1} : Finset (Fin 6)) ∪ {4, 5} = {1, 4, 5} := by decide
    rwa [u1, u2] at h
  have hp3_21 (U : Finset (Fin 6)) (h1 : Disjoint ({0, 1} : Finset (Fin 6)) U) (h2 : Disjoint ({4, 5} : Finset (Fin 6)) U) :
      cf ({0, 1, 4} ∪ U) + cf ({0, 1, 5} ∪ U) = 0 := by
    have h := p3 2 1 U h1 h2
    have f1 : ({0, 1} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 1}} := by decide
    have f2 : ({4, 5} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{4}, {5}} := by decide
    rw [f1, f2, Finset.sum_singleton, Finset.sum_pair (by decide)] at h
    have u1 : ({0, 1} : Finset (Fin 6)) ∪ {4} = {0, 1, 4} := by decide
    have u2 : ({0, 1} : Finset (Fin 6)) ∪ {5} = {0, 1, 5} := by decide
    rwa [u1, u2] at h
  have hb1_1 (U : Finset (Fin 6)) (hd : Disjoint ({0, 1, 3} : Finset (Fin 6)) U) :
      cf ({0} ∪ U) + cf ({1} ∪ U) + cf ({3} ∪ U) = 0 := by
    have h := b1 1 U hd
    have hf : ({0, 1, 3} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {1}, {3}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
    linear_combination h
  have hb1_2 (U : Finset (Fin 6)) (hd : Disjoint ({0, 1, 3} : Finset (Fin 6)) U) :
      cf ({0, 1} ∪ U) + cf ({0, 3} ∪ U) + cf ({1, 3} ∪ U) = 0 := by
    have h := b1 2 U hd
    have hf : ({0, 1, 3} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) = {{0, 1}, {0, 3}, {1, 3}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
    linear_combination h
  have hb4_1 (U : Finset (Fin 6)) (hd : Disjoint ({0, 2, 4} : Finset (Fin 6)) U) :
      cf ({0} ∪ U) + cf ({2} ∪ U) + cf ({4} ∪ U) = 0 := by
    have h := b4 1 U hd
    have hf : ({0, 2, 4} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{0}, {2}, {4}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
    linear_combination h
  -- Now run all 62 unit-propagation steps directly!
  have hc0  : cf ∅ = 0 := hb1_0 ∅ (by decide)
  have hc4  : cf {2} = 0 := hb1_0 {2} (by decide)
  have hc16 : cf {4} = 0 := hb1_0 {4} (by decide)
  have hc32 : cf {5} = 0 := hb1_0 {5} (by decide)
  have hc20 : cf {2, 4} = 0 := hb1_0 {2, 4} (by decide)
  have hc36 : cf {2, 5} = 0 := hb1_0 {2, 5} (by decide)
  have hc48 : cf {4, 5} = 0 := hb1_0 {4, 5} (by decide)
  have hc52 : cf {2, 4, 5} = 0 := hb1_0 {2, 4, 5} (by decide)
  have hc11 : cf {0, 1, 3} = 0 := by simpa using hb1_3 ∅ (by decide)
  have hc15 : cf {0, 1, 2, 3} = 0 := by
    convert hb1_3 {2} (by decide) using 2; decide
  have hc27 : cf {0, 1, 3, 4} = 0 := by
    convert hb1_3 {4} (by decide) using 2; decide
  have hc43 : cf {0, 1, 3, 5} = 0 := by
    convert hb1_3 {5} (by decide) using 2; decide
  have hc31 : cf {0, 1, 2, 3, 4} = 0 := by
    convert hb1_3 {2, 4} (by decide) using 2; decide
  have hc47 : cf {0, 1, 2, 3, 5} = 0 := by
    convert hb1_3 {2, 5} (by decide) using 2; decide
  have hc59 : cf {0, 1, 3, 4, 5} = 0 := by
    convert hb1_3 {4, 5} (by decide) using 2; decide
  have hc63 : cf {0, 1, 2, 3, 4, 5} = 0 := by
    convert hb1_3 {2, 4, 5} (by decide) using 2; decide
  have hc2  : cf {1} = 0 := hb4_0 {1} (by decide)
  have hc8  : cf {3} = 0 := hb4_0 {3} (by decide)
  have hc10 : cf {1, 3} = 0 := hb4_0 {1, 3} (by decide)
  have hc34 : cf {1, 5} = 0 := hb4_0 {1, 5} (by decide)
  have hc40 : cf {3, 5} = 0 := hb4_0 {3, 5} (by decide)
  have hc42 : cf {1, 3, 5} = 0 := hb4_0 {1, 3, 5} (by decide)
  have hc21 : cf {0, 2, 4} = 0 := by simpa using hb4_3 ∅ (by decide)
  have hc23 : cf {0, 1, 2, 4} = 0 := by convert hb4_3 {1} (by decide) using 2; decide
  have hc29 : cf {0, 2, 3, 4} = 0 := by convert hb4_3 {3} (by decide) using 2; decide
  have hc53 : cf {0, 2, 4, 5} = 0 := by convert hb4_3 {5} (by decide) using 2; decide
  have hc55 : cf {0, 1, 2, 4, 5} = 0 := by convert hb4_3 {1, 5} (by decide) using 2; decide
  have hc61 : cf {0, 2, 3, 4, 5} = 0 := by convert hb4_3 {3, 5} (by decide) using 2; decide
  have hc18 : cf {1, 4} = 0 := hp2_00 {1, 4} (by decide) (by decide)
  have hc56 : cf {3, 4, 5} = 0 := by convert hp2_02 {4} (by decide) (by decide) using 2; decide
  have hc58 : cf {1, 3, 4, 5} = 0 := by convert hp2_02 {1, 4} (by decide) (by decide) using 2; decide
  have hc5  : cf {0, 2} = 0 := by simpa using hp2_20 ∅ (by decide) (by decide)
  have hc7  : cf {0, 1, 2} = 0 := by convert hp2_20 {1} (by decide) (by decide) using 2; decide
  have hc45 : cf {0, 2, 3, 5} = 0 := by simpa using hp2_22 ∅ (by decide) (by decide)
  have hc12 : cf {2, 3} = 0 := hp3_00 {2, 3} (by decide) (by decide)
  have hc60 : cf {2, 3, 4, 5} = 0 := by convert hp3_02 {2, 3} (by decide) (by decide) using 2; decide
  have hc3  : cf {0, 1} = 0 := by simpa using hp3_20 ∅ (by decide) (by decide)
  have hc51 : cf {0, 1, 4, 5} = 0 := by simpa using hp3_22 ∅ (by decide) (by decide)
  -- 2-term & 3-term steps (39..62):
  have hc24 : cf {3, 4} = 0 := by
    have h := hp2_01 {4} (by decide) (by decide)
    rw [show ({3} : Finset (Fin 6)) ∪ {4} = {3, 4} by decide,
        show ({5} : Finset (Fin 6)) ∪ {4} = {4, 5} by decide, hc48] at h; linear_combination h
  have hc26 : cf {1, 3, 4} = 0 := by
    have h := hp2_01 {1, 4} (by decide) (by decide)
    rw [show ({3} : Finset (Fin 6)) ∪ {1, 4} = {1, 3, 4} by decide,
        show ({5} : Finset (Fin 6)) ∪ {1, 4} = {1, 4, 5} by decide, hc50] at h; linear_combination h
  have hc1  : cf {0} = 0 := by
    have h := hp2_10 ∅ (by decide) (by decide)
    simp only [Finset.union_empty, hc4] at h; linear_combination h
  have hc6  : cf {1, 2} = 0 := by
    have h := hp2_10 {1} (by decide) (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {1} = {0, 1} by decide,
        show ({2} : Finset (Fin 6)) ∪ {1} = {1, 2} by decide, hc3] at h; linear_combination h
  have hc17 : cf {0, 4} = 0 := by
    have h := hp2_10 {4} (by decide) (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {4} = {0, 4} by decide,
        show ({2} : Finset (Fin 6)) ∪ {4} = {2, 4} by decide, hc20] at h; linear_combination h
  have hc41 : cf {0, 3, 5} = 0 := by
    have h := hp2_12 ∅ (by decide) (by decide)
    simp only [Finset.union_empty, hc44] at h; linear_combination h
  have hc46 : cf {1, 2, 3, 5} = 0 := by
    have h := hp2_12 {1} (by decide) (by decide)
    rw [show ({0, 3, 5} : Finset (Fin 6)) ∪ {1} = {0, 1, 3, 5} by decide,
        show ({2, 3, 5} : Finset (Fin 6)) ∪ {1} = {1, 2, 3, 5} by decide, hc43] at h; linear_combination h
  have hc57 : cf {0, 3, 4, 5} = 0 := by
    have h := hp2_12 {4} (by decide) (by decide)
    rw [show ({0, 3, 5} : Finset (Fin 6)) ∪ {4} = {0, 3, 4, 5} by decide,
        show ({2, 3, 5} : Finset (Fin 6)) ∪ {4} = {2, 3, 4, 5} by decide, hc60] at h; linear_combination h
  have hc62 : cf {1, 2, 3, 4, 5} = 0 := by
    have h := hp2_12 {1, 4} (by decide) (by decide)
    rw [show ({0, 3, 5} : Finset (Fin 6)) ∪ {1, 4} = {0, 1, 3, 4, 5} by decide,
        show ({2, 3, 5} : Finset (Fin 6)) ∪ {1, 4} = {1, 2, 3, 4, 5} by decide, hc59] at h; linear_combination h
  have hc39 : cf {0, 1, 2, 5} = 0 := by
    have h := hp2_21 {1} (by decide) (by decide)
    rw [show ({0, 2, 3} : Finset (Fin 6)) ∪ {1} = {0, 1, 2, 3} by decide,
        show ({0, 2, 5} : Finset (Fin 6)) ∪ {1} = {0, 1, 2, 5} by decide, hc15] at h; linear_combination h
  have hc28 : cf {2, 3, 4} = 0 := by
    have h := hp3_01 {2, 3} (by decide) (by decide)
    rw [show ({4} : Finset (Fin 6)) ∪ {2, 3} = {2, 3, 4} by decide,
        show ({5} : Finset (Fin 6)) ∪ {2, 3} = {2, 3, 5} by decide, hc44] at h; linear_combination h
  have hc9  : cf {0, 3} = 0 := by
    have h := hp3_10 {3} (by decide) (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {3} = {0, 3} by decide,
        show ({1} : Finset (Fin 6)) ∪ {3} = {1, 3} by decide, hc10] at h; linear_combination h
  have hc49 : cf {0, 4, 5} = 0 := by
    have h := hp3_12 ∅ (by decide) (by decide)
    simp only [Finset.union_empty, hc50] at h; linear_combination h
  have hc54 : cf {1, 2, 4, 5} = 0 := by
    have h := hp3_12 {2} (by decide) (by decide)
    rw [show ({0, 4, 5} : Finset (Fin 6)) ∪ {2} = {0, 2, 4, 5} by decide,
        show ({1, 4, 5} : Finset (Fin 6)) ∪ {2} = {1, 2, 4, 5} by decide, hc53] at h; linear_combination h
  have hc33 : cf {0, 5} = 0 := by
    have h := hb1_1 {5} (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {5} = {0, 5} by decide,
        show ({1} : Finset (Fin 6)) ∪ {5} = {1, 5} by decide,
        show ({3} : Finset (Fin 6)) ∪ {5} = {3, 5} by decide, hc34, hc40] at h; linear_combination h
  have hc22 : cf {1, 2, 4} = 0 := by
    have h := hb1_1 {2, 4} (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {2, 4} = {0, 2, 4} by decide,
        show ({1} : Finset (Fin 6)) ∪ {2, 4} = {1, 2, 4} by decide,
        show ({3} : Finset (Fin 6)) ∪ {2, 4} = {2, 3, 4} by decide, hc21, hc28] at h; linear_combination h
  have hc19 : cf {0, 1, 4} = 0 := by
    have h := hp2_10 {1, 4} (by decide) (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {1, 4} = {0, 1, 4} by decide,
        show ({2} : Finset (Fin 6)) ∪ {1, 4} = {1, 2, 4} by decide, hc22] at h; linear_combination h
  have hc35 : cf {0, 1, 5} = 0 := by
    have h := hp3_21 ∅ (by decide) (by decide)
    simp only [Finset.union_empty, hc19] at h; linear_combination h
  have hc25 : cf {0, 3, 4} = 0 := by
    have h := hb1_2 {4} (by decide)
    rw [show ({0, 1} : Finset (Fin 6)) ∪ {4} = {0, 1, 4} by decide,
        show ({0, 3} : Finset (Fin 6)) ∪ {4} = {0, 3, 4} by decide,
        show ({1, 3} : Finset (Fin 6)) ∪ {4} = {1, 3, 4} by decide, hc19, hc26] at h; linear_combination h
  have hc30 : cf {1, 2, 3, 4} = 0 := by
    have h := hb1_2 {2, 4} (by decide)
    rw [show ({0, 1} : Finset (Fin 6)) ∪ {2, 4} = {0, 1, 2, 4} by decide,
        show ({0, 3} : Finset (Fin 6)) ∪ {2, 4} = {0, 2, 3, 4} by decide,
        show ({1, 3} : Finset (Fin 6)) ∪ {2, 4} = {1, 2, 3, 4} by decide, hc23, hc29] at h; linear_combination h
  have hc14 : cf {1, 2, 3} = 0 := by
    have h := hb4_1 {1, 3} (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {1, 3} = {0, 1, 3} by decide,
        show ({2} : Finset (Fin 6)) ∪ {1, 3} = {1, 2, 3} by decide,
        show ({4} : Finset (Fin 6)) ∪ {1, 3} = {1, 3, 4} by decide, hc11, hc26] at h; linear_combination h
  have hc13 : cf {0, 2, 3} = 0 := by
    have h := hp3_10 {2, 3} (by decide) (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {2, 3} = {0, 2, 3} by decide,
        show ({1} : Finset (Fin 6)) ∪ {2, 3} = {1, 2, 3} by decide, hc14] at h; linear_combination h
  have hc37 : cf {0, 2, 5} = 0 := by
    have h := hp2_21 ∅ (by decide) (by decide)
    simp only [Finset.union_empty, hc13] at h; linear_combination h
  have hc38 : cf {1, 2, 5} = 0 := by
    have h := hb1_1 {2, 5} (by decide)
    rw [show ({0} : Finset (Fin 6)) ∪ {2, 5} = {0, 2, 5} by decide,
        show ({1} : Finset (Fin 6)) ∪ {2, 5} = {1, 2, 5} by decide,
        show ({3} : Finset (Fin 6)) ∪ {2, 5} = {2, 3, 5} by decide, hc37, hc44] at h; linear_combination h
  -- Therefore ALL 64 coefficients of `G` are 0, so `G = 0`!
  have hG0 : G = 0 := by
    rw [eq_sum_sqExp6_of_multiaffine hGMA]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hcfS : cf S = 0 := finset_fin6_eq_zero_of_all64 cf
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15
      hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23 hc24 hc25 hc26 hc27 hc28 hc29 hc30 hc31
      hc32 hc33 hc34 hc35 hc36 hc37 hc38 hc39 hc40 hc41 hc42 hc43 hc44 hc45 hc46 hc47
      hc48 hc49 hc50 hc51 hc52 hc53 hc54 hc55 hc56 hc57 hc58 hc59 hc60 hc61 hc62 hc63 S
    change C (cf S) * _ = 0
    rw [hcfS, map_zero, zero_mul]
  exact ⟨c₀, c₁, by linear_combination hG0⟩

end Omega6Characterization

/-! ## 2. Exact `Ω₆` Triple-Pole Kill on `V(Ω₆(w_{-0}))` -/

section Omega6TripleKill

variable {K : Type*} [Field K]

/-- Evaluation of `omega6Poly` on the 4 lower faces `j = 0, 2, 3, 4` in `Fin 10 → K`
(`w01, w02, w03, w04, w12, w13, w14, w23, w24, w34`). -/
def wLow0 (w : Fin 10 → K) : Fin 6 → K := ![w 9, w 8, w 7, w 6, w 5, w 4]
def wLow2 (w : Fin 10 → K) : Fin 6 → K := ![w 9, w 6, w 5, w 3, w 2, w 0]
def wLow3 (w : Fin 10 → K) : Fin 6 → K := ![w 8, w 6, w 4, w 3, w 1, w 0]
def wLow4 (w : Fin 10 → K) : Fin 6 → K := ![w 7, w 5, w 4, w 2, w 1, w 0]

/-- Rational solution `w23 = P0 / D0` of `Ω₆(wLow0 w) = 0`. -/
def om0Den (w01 w12 w13 w14 w24 w34 : K) : K :=
  w12 * w14 - w12 * w34 - w13 * w14 + w13 * w24 - w14 * w24 + w14 * w34

def om0Num (w01 w12 w13 w14 w24 w34 : K) : K :=
  w12 * w13 * w24 - w12 * w13 * w34 + w12 * w14 * w34 - w12 * w24 * w34 -
  w13 * w14 * w24 + w13 * w24 * w34

/-- Rational solution `w04 = P2 / N2` of `Ω₆(wLow2 w) = 0`. -/
def om2Den (w01 w03 w13 w14 w34 : K) : K :=
  w01 * w13 - w01 * w34 - w03 * w13 + w03 * w14 - w13 * w14 + w13 * w34

def om2Num (w01 w03 w13 w14 w34 : K) : K :=
  w01 * w03 * w14 - w01 * w03 * w34 + w01 * w13 * w34 - w01 * w14 * w34 -
  w03 * w13 * w14 + w03 * w14 * w34

/-- Rational solution `w02 = P3 / N3` of `Ω₆(wLow3 w) = 0`. -/
def om3Den (w01 w04 w12 w14 w24 : K) : K :=
  w01 * w14 - w01 * w24 + w04 * w12 - w04 * w14 - w12 * w14 + w14 * w24

def om3Num (w01 w04 w12 w14 w24 : K) : K :=
  w01 * w04 * w12 - w01 * w04 * w24 - w01 * w12 * w24 + w01 * w14 * w24 -
  w04 * w12 * w14 + w04 * w12 * w24

private theorem eval_om0_eq_zero_of_div (w01 w02 w03 w04 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0) :
    eval (wLow0 ![w01, w02, w03, w04, w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34])
      omega6Poly = 0 := by
  let d0 := om0Den w01 w12 w13 w14 w24 w34
  let n0 := om0Num w01 w12 w13 w14 w24 w34
  let v := n0 / d0
  have hv : d0 * v = n0 := mul_div_cancel₀ n0 hD
  rw [← om6P0_sub_om6P1, map_sub, eval_om6P0, eval_om6P1]
  change (w12 - w14) * (w13 - v) * (w24 - w34) - (w12 - w13) * (w14 - w24) * (v - w34) = 0
  refine (mul_eq_zero.mp ?_).resolve_left hD
  have h1 : d0 * ((w12 - w14) * (w13 - v) * (w24 - w34) - (w12 - w13) * (w14 - w24) * (v - w34)) =
      (w12 - w14) * (d0 * w13 - d0 * v) * (w24 - w34) - (w12 - w13) * (w14 - w24) * (d0 * v - d0 * w34) := by ring
  rw [h1, hv]; dsimp only [d0, n0, om0Den, om0Num]; ring

private theorem eval_om2_eq_zero_of_div (w01 w02 w03 w12 w13 w14 w23 w24 w34 : K)
    (hN : om2Den w01 w03 w13 w14 w34 ≠ 0) :
    eval (wLow2 ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w12, w13, w14, w23, w24, w34])
      omega6Poly = 0 := by
  let d2 := om2Den w01 w03 w13 w14 w34
  let n2 := om2Num w01 w03 w13 w14 w34
  let v := n2 / d2
  have hv : d2 * v = n2 := mul_div_cancel₀ n2 hN
  rw [← om6P0_sub_om6P1, map_sub, eval_om6P0, eval_om6P1]
  change (w01 - v) * (w03 - w13) * (w14 - w34) - (w01 - w03) * (v - w14) * (w13 - w34) = 0
  refine (mul_eq_zero.mp ?_).resolve_left hN
  have h1 : d2 * ((w01 - v) * (w03 - w13) * (w14 - w34) - (w01 - w03) * (v - w14) * (w13 - w34)) =
      (d2 * w01 - d2 * v) * (w03 - w13) * (w14 - w34) - (w01 - w03) * (d2 * v - d2 * w14) * (w13 - w34) := by ring
  rw [h1, hv]; dsimp only [d2, n2, om2Den, om2Num]; ring

private theorem eval_om3_eq_zero_of_div (w01 w03 w04 w12 w13 w14 w23 w24 w34 : K)
    (hN : om3Den w01 w04 w12 w14 w24 ≠ 0) :
    eval (wLow3 ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04, w12, w13, w14, w23, w24, w34])
      omega6Poly = 0 := by
  let d3 := om3Den w01 w04 w12 w14 w24
  let n3 := om3Num w01 w04 w12 w14 w24
  let v := n3 / d3
  have hv : d3 * v = n3 := mul_div_cancel₀ n3 hN
  rw [← om6P0_sub_om6P1, map_sub, eval_om6P0, eval_om6P1]
  change (w01 - w04) * (v - w12) * (w14 - w24) - (w01 - v) * (w04 - w14) * (w12 - w24) = 0
  refine (mul_eq_zero.mp ?_).resolve_left hN
  have h1 : d3 * ((w01 - w04) * (v - w12) * (w14 - w24) - (w01 - v) * (w04 - w14) * (w12 - w24)) =
      (w01 - w04) * (d3 * v - d3 * w12) * (w14 - w24) - (d3 * w01 - d3 * v) * (w04 - w14) * (w12 - w24) := by ring
  rw [h1, hv]; dsimp only [d3, n3, om3Den, om3Num]; ring

/-- Exact identity for `om3 / om4` on `V(om0) ∩ V(om2)`. -/
private theorem om3_div_om4_on_om0_om2 (w01 w02 w03 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
    (hN : om2Den w01 w03 w13 w14 w34 ≠ 0) :
    let w : Fin 10 → K :=
      ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
    eval (wLow3 w) omega6Poly * ((w12 - w13) * om2Den w01 w03 w13 w14 w34) =
    eval (wLow4 w) omega6Poly * ((w01 - w14) * om0Den w01 w12 w13 w14 w24 w34) := by
  intro w
  let d0 := om0Den w01 w12 w13 w14 w24 w34; let n0 := om0Num w01 w12 w13 w14 w24 w34
  let d2 := om2Den w01 w03 w13 w14 w34; let n2 := om2Num w01 w03 w13 w14 w34
  let v04 := n2 / d2; let v23 := n0 / d0
  have hv04 : d2 * v04 = n2 := mul_div_cancel₀ n2 hN
  have hv23 : d0 * v23 = n0 := mul_div_cancel₀ n0 hD
  rw [← om6P0_sub_om6P1, map_sub, map_sub, eval_om6P0, eval_om6P1, eval_om6P0, eval_om6P1]
  change ((w01 - v04) * (w02 - w12) * (w14 - w24) - (w01 - w02) * (v04 - w14) * (w12 - w24)) *
      ((w12 - w13) * d2) =
    ((w01 - w03) * (w02 - w12) * (w13 - v23) - (w01 - w02) * (w03 - w13) * (w12 - v23)) *
      ((w01 - w14) * d0)
  have h1 : ((w01 - v04) * (w02 - w12) * (w14 - w24) - (w01 - w02) * (v04 - w14) * (w12 - w24)) * ((w12 - w13) * d2) =
      ((d2 * w01 - d2 * v04) * (w02 - w12) * (w14 - w24) - (w01 - w02) * (d2 * v04 - d2 * w14) * (w12 - w24)) * (w12 - w13) := by ring
  have h2 : ((w01 - w03) * (w02 - w12) * (w13 - v23) - (w01 - w02) * (w03 - w13) * (w12 - v23)) * ((w01 - w14) * d0) =
      ((w01 - w03) * (w02 - w12) * (d0 * w13 - d0 * v23) - (w01 - w02) * (w03 - w13) * (d0 * w12 - d0 * v23)) * (w01 - w14) := by ring
  rw [h1, h2, hv04, hv23]; dsimp only [d0, n0, d2, n2, om0Den, om0Num, om2Den, om2Num]; ring

/-- Exact identity for `om4` on `V(om0) ∩ V(om3)`. -/
private theorem om4_on_om0_om3 (w01 w03 w04 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
    (hN : om3Den w01 w04 w12 w14 w24 ≠ 0) :
    let w : Fin 10 → K :=
      ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
    eval (wLow4 w) omega6Poly * (om3Den w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34) =
    -(w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) * eval (wLow2 w) omega6Poly := by
  intro w
  let d0 := om0Den w01 w12 w13 w14 w24 w34; let n0 := om0Num w01 w12 w13 w14 w24 w34
  let d3 := om3Den w01 w04 w12 w14 w24; let n3 := om3Num w01 w04 w12 w14 w24
  let v02 := n3 / d3; let v23 := n0 / d0
  have hv02 : d3 * v02 = n3 := mul_div_cancel₀ n3 hN
  have hv23 : d0 * v23 = n0 := mul_div_cancel₀ n0 hD
  rw [← om6P0_sub_om6P1, map_sub, map_sub, eval_om6P0, eval_om6P1, eval_om6P0, eval_om6P1]
  change ((w01 - w03) * (v02 - w12) * (w13 - v23) - (w01 - v02) * (w03 - w13) * (w12 - v23)) * (d3 * d0) =
    -(w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
      ((w01 - w04) * (w03 - w13) * (w14 - w34) - (w01 - w03) * (w04 - w14) * (w13 - w34))
  have h1 : ((w01 - w03) * (v02 - w12) * (w13 - v23) - (w01 - v02) * (w03 - w13) * (w12 - v23)) * (d3 * d0) =
      (w01 - w03) * (d3 * v02 - d3 * w12) * (d0 * w13 - d0 * v23) -
      (d3 * w01 - d3 * v02) * (w03 - w13) * (d0 * w12 - d0 * v23) := by ring
  rw [h1, hv02, hv23]; dsimp only [d0, n0, d3, n3, om0Den, om0Num, om3Den, om3Num]; ring

/-- Exact multiplicative identity `p₀(low 2) * p₀(low 4) * p₁(low 3) = p₁(low 2) * p₁(low 4) * p₀(low 3)`
on `V(Ω₆(wLow0))`! -/
private theorem p0_p1_mult_identity_on_om0 (w01 w02 w03 w04 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0) :
    let w : Fin 10 → K :=
      ![w01, w02, w03, w04, w12, w13, w14,
        om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
    eval (wLow2 w) om6P0 * eval (wLow4 w) om6P0 * eval (wLow3 w) om6P1 =
    eval (wLow2 w) om6P1 * eval (wLow4 w) om6P1 * eval (wLow3 w) om6P0 := by
  intro w
  let d0 := om0Den w01 w12 w13 w14 w24 w34; let n0 := om0Num w01 w12 w13 w14 w24 w34
  let v23 := n0 / d0
  have hv23 : d0 * v23 = n0 := mul_div_cancel₀ n0 hD
  rw [eval_om6P0, eval_om6P0, eval_om6P1, eval_om6P1, eval_om6P1, eval_om6P0]
  change ((w01 - w04) * (w03 - w13) * (w14 - w34)) * ((w01 - w03) * (w02 - w12) * (w13 - v23)) *
      ((w01 - w02) * (w04 - w14) * (w12 - w24)) =
    ((w01 - w03) * (w04 - w14) * (w13 - w34)) * ((w01 - w02) * (w03 - w13) * (w12 - v23)) *
      ((w01 - w04) * (w02 - w12) * (w14 - w24))
  refine mul_left_cancel₀ hD ?_
  have h1 : d0 * (((w01 - w04) * (w03 - w13) * (w14 - w34)) * ((w01 - w03) * (w02 - w12) * (w13 - v23)) *
      ((w01 - w02) * (w04 - w14) * (w12 - w24))) =
      ((w01 - w04) * (w03 - w13) * (w14 - w34)) * ((w01 - w03) * (w02 - w12) * (d0 * w13 - d0 * v23)) *
      ((w01 - w02) * (w04 - w14) * (w12 - w24)) := by ring
  have h2 : d0 * (((w01 - w03) * (w04 - w14) * (w13 - w34)) * ((w01 - w02) * (w03 - w13) * (w12 - v23)) *
      ((w01 - w04) * (w02 - w12) * (w14 - w24))) =
      ((w01 - w03) * (w04 - w14) * (w13 - w34)) * ((w01 - w02) * (w03 - w13) * (d0 * w12 - d0 * v23)) *
      ((w01 - w04) * (w02 - w12) * (w14 - w24)) := by ring
  rw [h1, h2, hv23]; dsimp only [d0, n0, om0Den, om0Num]; ring

/-- Exact transformation of `c₀ p₀ + c₁ p₁` under `om2 / om4` on `V(om0) ∩ V(om3)`:
swaps `(c₀, c₁) ↦ -(c₁, c₀)`! -/
private theorem p0p1_ratio_on_om0_om3 (c₀ c₁ w01 w03 w04 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
    (hN : om3Den w01 w04 w12 w14 w24 ≠ 0) :
    let w : Fin 10 → K :=
      ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
    (c₀ * eval (wLow4 w) om6P0 + c₁ * eval (wLow4 w) om6P1) *
      (om3Den w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34) =
    (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
      (c₁ * eval (wLow2 w) om6P0 + c₀ * eval (wLow2 w) om6P1) := by
  intro w
  let d0 := om0Den w01 w12 w13 w14 w24 w34; let n0 := om0Num w01 w12 w13 w14 w24 w34
  let d3 := om3Den w01 w04 w12 w14 w24; let n3 := om3Num w01 w04 w12 w14 w24
  let v02 := n3 / d3; let v23 := n0 / d0
  have hv02 : d3 * v02 = n3 := mul_div_cancel₀ n3 hN
  have hv23 : d0 * v23 = n0 := mul_div_cancel₀ n0 hD
  rw [eval_om6P0, eval_om6P1, eval_om6P0, eval_om6P1]
  change (c₀ * ((w01 - w03) * (v02 - w12) * (w13 - v23)) + c₁ * ((w01 - v02) * (w03 - w13) * (w12 - v23))) *
      (d3 * d0) =
    (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
      (c₁ * ((w01 - w04) * (w03 - w13) * (w14 - w34)) + c₀ * ((w01 - w03) * (w04 - w14) * (w13 - w34)))
  have h1 : (c₀ * ((w01 - w03) * (v02 - w12) * (w13 - v23)) + c₁ * ((w01 - v02) * (w03 - w13) * (w12 - v23))) * (d3 * d0) =
      c₀ * ((w01 - w03) * (d3 * v02 - d3 * w12) * (d0 * w13 - d0 * v23)) +
      c₁ * ((d3 * w01 - d3 * v02) * (w03 - w13) * (d0 * w12 - d0 * v23)) := by ring
  rw [h1, hv02, hv23]; dsimp only [d0, n0, d3, n3, om0Den, om0Num, om3Den, om3Num]; ring

/-- Exact transformation of `c₀ p₀ + c₁ p₁` under `om3 / om4` on `V(om0) ∩ V(om2)`:
preserves `(c₀, c₁)`! -/
private theorem p0p1_ratio_on_om0_om2 (c₀ c₁ w01 w02 w03 w12 w13 w14 w24 w34 : K)
    (hD : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
    (hN : om2Den w01 w03 w13 w14 w34 ≠ 0) :
    let w : Fin 10 → K :=
      ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
    (c₀ * eval (wLow4 w) om6P0 + c₁ * eval (wLow4 w) om6P1) *
      ((w01 - w14) * om0Den w01 w12 w13 w14 w24 w34) =
    (c₀ * eval (wLow3 w) om6P0 + c₁ * eval (wLow3 w) om6P1) *
      ((w12 - w13) * om2Den w01 w03 w13 w14 w34) := by
  intro w
  let d0 := om0Den w01 w12 w13 w14 w24 w34; let n0 := om0Num w01 w12 w13 w14 w24 w34
  let d2 := om2Den w01 w03 w13 w14 w34; let n2 := om2Num w01 w03 w13 w14 w34
  let v04 := n2 / d2; let v23 := n0 / d0
  have hv04 : d2 * v04 = n2 := mul_div_cancel₀ n2 hN
  have hv23 : d0 * v23 = n0 := mul_div_cancel₀ n0 hD
  rw [eval_om6P0, eval_om6P1, eval_om6P0, eval_om6P1]
  change (c₀ * ((w01 - w03) * (w02 - w12) * (w13 - v23)) + c₁ * ((w01 - w02) * (w03 - w13) * (w12 - v23))) *
      ((w01 - w14) * d0) =
    (c₀ * ((w01 - v04) * (w02 - w12) * (w14 - w24)) + c₁ * ((w01 - w02) * (v04 - w14) * (w12 - w24))) *
      ((w12 - w13) * d2)
  have h1 : (c₀ * ((w01 - w03) * (w02 - w12) * (w13 - v23)) + c₁ * ((w01 - w02) * (w03 - w13) * (w12 - v23))) * ((w01 - w14) * d0) =
      (c₀ * ((w01 - w03) * (w02 - w12) * (d0 * w13 - d0 * v23)) + c₁ * ((w01 - w02) * (w03 - w13) * (d0 * w12 - d0 * v23))) * (w01 - w14) := by ring
  have h2 : (c₀ * ((w01 - v04) * (w02 - w12) * (w14 - w24)) + c₁ * ((w01 - w02) * (v04 - w14) * (w12 - w24))) * ((w12 - w13) * d2) =
      (c₀ * ((d2 * w01 - d2 * v04) * (w02 - w12) * (w14 - w24)) + c₁ * ((w01 - w02) * (d2 * v04 - d2 * w14) * (w12 - w24))) * (w12 - w13) := by ring
  rw [h1, h2, hv04, hv23]; dsimp only [d0, n0, d2, n2, om0Den, om0Num, om2Den, om2Num]; ring

/-- **Non-Homogeneous Quadric Kill:** If `F : MvPolynomial (Fin 3) K` is homogeneous of degree `d`,
`c₀ + c₁ ≠ 0`, `l₂, l₃, l₄ ≠ 0`, and `F` vanishes at
`![l₂ * (c₁ r₂ + c₀)/(r₂ - 1), l₃ * (c₀ r₂ r₄ + c₁)/(r₂ r₄ - 1), l₄ * (c₀ r₄ + c₁)/(r₄ - 1)]`
for all `r₂, r₄ ∈ K` with `r₂ ≠ 1`, `r₄ ≠ 1`, `r₂ * r₄ ≠ 1`, `r₂ ≠ b₂`, `r₄ ≠ b₄`,
then **`F = 0`**! -/
theorem homog_eq_zero_of_p0p1_quadric [Infinite K] {d : ℕ} {F : MvPolynomial (Fin 3) K}
    (hH : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    {c₀ c₁ l₂ l₃ l₄ b₂ b₄ : K} (hc : c₀ + c₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hl₃ : l₃ ≠ 0) (hl₄ : l₄ ≠ 0)
    (hvan : ∀ r₂ r₄ : K, r₂ ≠ 1 → r₄ ≠ 1 → r₂ * r₄ ≠ 1 → r₂ ≠ b₂ → r₄ ≠ b₄ →
      eval ![l₂ * ((c₁ * r₂ + c₀) / (r₂ - 1)),
             l₃ * ((c₀ * (r₂ * r₄) + c₁) / (r₂ * r₄ - 1)),
             l₄ * ((c₀ * r₄ + c₁) / (r₄ - 1))] F = 0) :
    F = 0 := by
  classical
  -- Step 1: Change coordinates `r₂ = (u + c₀)/(u - c₁)`, `r₄ = (v + c₁)/(v - c₀)`!
  have hvan_uv (u v : K) (hu : u ≠ c₁) (hv : v ≠ c₀) (huv : u + v ≠ 0)
      (hb2 : u + c₀ ≠ b₂ * (u - c₁)) (hb4 : v + c₁ ≠ b₄ * (v - c₀)) :
      eval ![l₂ * u, l₃ * ((u * v + (c₀ - c₁) * v + c₀ * c₁) / (u + v)), l₄ * v] F = 0 := by
    let r₂ := (u + c₀) / (u - c₁)
    let r₄ := (v + c₁) / (v - c₀)
    have hu' : u - c₁ ≠ 0 := sub_ne_zero.mpr hu
    have hv' : v - c₀ ≠ 0 := sub_ne_zero.mpr hv
    have hr2 : r₂ ≠ 1 := by
      intro h1; apply hc
      have h2 : u + c₀ = u - c₁ := by dsimp only [r₂] at h1; rwa [div_eq_one_iff_eq hu'] at h1
      linear_combination h2
    have hr4 : r₄ ≠ 1 := by
      intro h1; apply hc
      have h2 : v + c₁ = v - c₀ := by dsimp only [r₄] at h1; rwa [div_eq_one_iff_eq hv'] at h1
      linear_combination h2
    have hr24 : r₂ * r₄ ≠ 1 := by
      intro h1
      have h2 : (u + c₀) * (v + c₁) = (u - c₁) * (v - c₀) := by
        dsimp only [r₂, r₄] at h1
        rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hu' hv')] at h1
        exact h1
      have h3 : (c₀ + c₁) * (u + v) = 0 := by linear_combination h2
      exact mul_ne_zero hc huv h3
    have hrb2 : r₂ ≠ b₂ := fun h1 ↦ hb2 (by dsimp only [r₂] at h1; rwa [div_eq_iff hu'] at h1)
    have hrb4 : r₄ ≠ b₄ := fun h1 ↦ hb4 (by dsimp only [r₄] at h1; rwa [div_eq_iff hv'] at h1)
    have h1 := hvan r₂ r₄ hr2 hr4 hr24 hrb2 hrb4
    have heq2 : (c₁ * r₂ + c₀) / (r₂ - 1) = u := by
      refine (div_eq_iff (sub_ne_zero.mpr hr2)).mpr ?_
      have hr2' : (u - c₁) * r₂ = u + c₀ := mul_div_cancel₀ _ hu'
      refine mul_left_cancel₀ hu' ?_
      calc (u - c₁) * (c₁ * r₂ + c₀) = c₁ * ((u - c₁) * r₂) + (u - c₁) * c₀ := by ring
        _ = c₁ * (u + c₀) + (u - c₁) * c₀ := by rw [hr2']
        _ = u * ((u + c₀) - (u - c₁)) := by ring
        _ = u * ((u - c₁) * r₂ - (u - c₁)) := by rw [hr2']
        _ = (u - c₁) * (u * (r₂ - 1)) := by ring
    have heq4 : (c₀ * r₄ + c₁) / (r₄ - 1) = v := by
      refine (div_eq_iff (sub_ne_zero.mpr hr4)).mpr ?_
      have hr4' : (v - c₀) * r₄ = v + c₁ := mul_div_cancel₀ _ hv'
      refine mul_left_cancel₀ hv' ?_
      calc (v - c₀) * (c₀ * r₄ + c₁) = c₀ * ((v - c₀) * r₄) + (v - c₀) * c₁ := by ring
        _ = c₀ * (v + c₁) + (v - c₀) * c₁ := by rw [hr4']
        _ = v * ((v + c₁) - (v - c₀)) := by ring
        _ = v * ((v - c₀) * r₄ - (v - c₀)) := by rw [hr4']
        _ = (v - c₀) * (v * (r₄ - 1)) := by ring
    have heq3 : (c₀ * (r₂ * r₄) + c₁) / (r₂ * r₄ - 1) = (u * v + (c₀ - c₁) * v + c₀ * c₁) / (u + v) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hr24) huv]
      have hr2' : (u - c₁) * r₂ = u + c₀ := mul_div_cancel₀ _ hu'
      have hr4' : (v - c₀) * r₄ = v + c₁ := mul_div_cancel₀ _ hv'
      refine mul_left_cancel₀ (mul_ne_zero hu' hv') ?_
      have hmul : (u - c₁) * (v - c₀) * (r₂ * r₄) = (u + c₀) * (v + c₁) := by
        calc (u - c₁) * (v - c₀) * (r₂ * r₄) = ((u - c₁) * r₂) * ((v - c₀) * r₄) := by ring
          _ = (u + c₀) * (v + c₁) := by rw [hr2', hr4']
      calc (u - c₁) * (v - c₀) * ((c₀ * (r₂ * r₄) + c₁) * (u + v))
          = (c₀ * ((u - c₁) * (v - c₀) * (r₂ * r₄)) + c₁ * ((u - c₁) * (v - c₀))) * (u + v) := by ring
        _ = (c₀ * ((u + c₀) * (v + c₁)) + c₁ * ((u - c₁) * (v - c₀))) * (u + v) := by rw [hmul]
        _ = (u * v + (c₀ - c₁) * v + c₀ * c₁) * ((u + c₀) * (v + c₁) - (u - c₁) * (v - c₀)) := by ring
        _ = (u * v + (c₀ - c₁) * v + c₀ * c₁) * ((u - c₁) * (v - c₀) * (r₂ * r₄) - (u - c₁) * (v - c₀)) := by rw [hmul]
        _ = (u - c₁) * (v - c₀) * ((u * v + (c₀ - c₁) * v + c₀ * c₁) * (r₂ * r₄ - 1)) := by ring
    rwa [heq2, heq3, heq4] at h1
  -- Step 2: Homogeneity of `F`!
  have hhom (s : K) (a b c : K) : eval ![s * a, s * b, s * c] F = s ^ d * eval ![a, b, c] F := by
    conv_lhs => rw [F.as_sum, map_sum]
    conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomial_eq, map_mul, map_mul, eval_C, eval_C, Finsupp.prod, map_prod, map_prod]
    simp_rw [map_pow, eval_X]
    have hprod (x : Fin 3 → K) : ∏ i ∈ m.support, x i ^ m i = x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 := by
      have hsub : m.support ⊆ (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
      rw [Finset.prod_subset hsub (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
      simp [Fin.prod_univ_three, mul_assoc]
    rw [hprod, hprod]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    have hdeg := hH m hm
    rw [mul_pow, mul_pow, mul_pow]
    calc F.coeff m * (s ^ m 0 * a ^ m 0 * (s ^ m 1 * b ^ m 1) * (s ^ m 2 * c ^ m 2))
        = (s ^ m 0 * s ^ m 1 * s ^ m 2) * (F.coeff m * (a ^ m 0 * b ^ m 1 * c ^ m 2)) := by ring
      _ = s ^ (m 0 + m 1 + m 2) * (F.coeff m * (a ^ m 0 * b ^ m 1 * c ^ m 2)) := by
          rw [pow_add, pow_add]
      _ = s ^ d * (F.coeff m * (a ^ m 0 * b ^ m 1 * c ^ m 2)) := by rw [hdeg]
  -- Step 3: For any `(u, z, v)` with `u ≠ 0`, `v ≠ 0`, `u + v ≠ 0`, scaling `(u, v) ↦ (s*u, s*v)`
  -- makes `q(t)/(u+v)` nonconstant in `t = s⁻¹`, forcing `eval ![l₂*u, l₃*z, l₄*v] F = 0`!
  have hvan_all (u z v : K) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
      eval ![l₂ * u, l₃ * z, l₄ * v] F = 0 := by
    let p : Polynomial K :=
      aeval (fun i : Fin 3 ↦
        if i = 0 then Polynomial.C (l₂ * u)
        else if i = 1 then Polynomial.C l₃ * Polynomial.X
        else Polynomial.C (l₄ * v)) F
    have hp_ev (t : K) : p.eval t = eval ![l₂ * u, l₃ * t, l₄ * v] F := by
      dsimp only [p]
      have hgen (Q : MvPolynomial (Fin 3) K) :
          (aeval (fun i : Fin 3 ↦
            if i = 0 then Polynomial.C (l₂ * u)
            else if i = 1 then Polynomial.C l₃ * Polynomial.X
            else Polynomial.C (l₄ * v)) Q).eval t = eval ![l₂ * u, l₃ * t, l₄ * v] Q := by
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add f g ihf ihg => rw [map_add, Polynomial.eval_add, ihf, ihg, map_add]
        | mul_X f i ih =>
          rw [map_mul, Polynomial.eval_mul, aeval_X, ih]
          conv_rhs => rw [map_mul, eval_X]
          fin_cases i <;> simp
      exact hgen F
    suffices hp0 : p = 0 by
      have := congrArg (Polynomial.eval z) hp0
      rwa [hp_ev z, Polynomial.eval_zero] at this
    by_contra hpne
    have hq_nonconst : c₀ - c₁ ≠ 0 ∨ c₀ * c₁ ≠ 0 := by
      by_contra hboth; push Not at hboth
      have heq : c₀ = c₁ := sub_eq_zero.mp hboth.1
      rw [heq] at hboth
      have hc10 : c₁ = 0 := mul_self_eq_zero.mp hboth.2
      rw [heq, hc10, add_zero] at hc; exact hc rfl
    let badT : Set K := {t : K | t = 0 ∨ u = c₁ * t ∨ v = c₀ * t ∨
      u + c₀ * t = b₂ * (u - c₁ * t) ∨ v + c₁ * t = b₄ * (v - c₀ * t) ∨
      ∃ r ∈ p.roots.toFinset, u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2 = r * (u + v)}
    have hlin_fin (a b : K) (hne : a ≠ 0 ∨ b ≠ 0) : ({t : K | a * t + b = 0}).Finite := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := hne.resolve_left (not_not.mpr ha)
        exact Set.Finite.subset Set.finite_empty fun t ht ↦ by simp [ha, hb] at ht
      · exact (Set.finite_singleton (-b / a)).subset fun t ht ↦ by
          simp only [Set.mem_setOf_eq] at ht
          simp only [Set.mem_singleton_iff]
          have h1 : a * t = -b := by linear_combination ht
          exact (eq_div_iff ha).mpr (by linear_combination h1)
    have hbad_fin : badT.Finite := by
      have hf0 : ({t : K | t = 0}).Finite := Set.finite_singleton 0
      have hf1 : ({t : K | u = c₁ * t}).Finite := by
        have h := hlin_fin c₁ (-u) (Or.inr (neg_ne_zero.mpr hu))
        refine h.subset fun t ht ↦ ?_; simp only [Set.mem_setOf_eq] at ht ⊢; linear_combination -ht
      have hf2 : ({t : K | v = c₀ * t}).Finite := by
        have h := hlin_fin c₀ (-v) (Or.inr (neg_ne_zero.mpr hv))
        refine h.subset fun t ht ↦ ?_; simp only [Set.mem_setOf_eq] at ht ⊢; linear_combination -ht
      have hf3 : ({t : K | u + c₀ * t = b₂ * (u - c₁ * t)}).Finite := by
        have hne : c₀ + b₂ * c₁ ≠ 0 ∨ (1 - b₂) * u ≠ 0 := by
          by_cases hb : b₂ = 1
          · left; rw [hb, one_mul]; exact hc
          · right; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) hu
        have h := hlin_fin (c₀ + b₂ * c₁) ((1 - b₂) * u) hne
        refine h.subset fun t ht ↦ ?_; simp only [Set.mem_setOf_eq] at ht ⊢; linear_combination ht
      have hf4 : ({t : K | v + c₁ * t = b₄ * (v - c₀ * t)}).Finite := by
        have hne : c₁ + b₄ * c₀ ≠ 0 ∨ (1 - b₄) * v ≠ 0 := by
          by_cases hb : b₄ = 1
          · left; rw [hb, one_mul, add_comm]; exact hc
          · right; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) hv
        have h := hlin_fin (c₁ + b₄ * c₀) ((1 - b₄) * v) hne
        refine h.subset fun t ht ↦ ?_; simp only [Set.mem_setOf_eq] at ht ⊢; linear_combination ht
      have hf5 : ({t : K | ∃ r ∈ p.roots.toFinset,
          u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2 = r * (u + v)}).Finite := by
        have hEq : {t : K | ∃ r ∈ p.roots.toFinset,
            u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2 = r * (u + v)} =
            ⋃ r ∈ p.roots.toFinset,
              {t : K | u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2 = r * (u + v)} := by
          ext t; simp
        rw [hEq]
        refine p.roots.toFinset.finite_toSet.biUnion fun r _ ↦ ?_
        let q : Polynomial K :=
          Polynomial.C (c₀ * c₁) * Polynomial.X ^ 2 +
          Polynomial.C ((c₀ - c₁) * v) * Polynomial.X +
          Polynomial.C (u * v - r * (u + v))
        have hq_ne : q ≠ 0 := by
          intro hq0
          rcases hq_nonconst with hd | hm
          · have h1 := congrArg (fun g : Polynomial K ↦ g.coeff 1) hq0
            simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
            norm_num at h1
            exact h1.elim hd hv
          · have h2 := congrArg (fun g : Polynomial K ↦ g.coeff 2) hq0
            simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2
            norm_num at h2
            exact hm (mul_eq_zero.mpr h2)
        refine q.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
        simp only [Set.mem_setOf_eq] at ht
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination ht
      have hunion : badT = {t : K | t = 0} ∪ {t : K | u = c₁ * t} ∪ {t : K | v = c₀ * t} ∪
          {t : K | u + c₀ * t = b₂ * (u - c₁ * t)} ∪ {t : K | v + c₁ * t = b₄ * (v - c₀ * t)} ∪
          {t : K | ∃ r ∈ p.roots.toFinset,
            u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2 = r * (u + v)} := by
        ext t; simp [badT, or_assoc]
      rw [hunion]
      exact ((((hf0.union hf1).union hf2).union hf3).union hf4).union hf5
    obtain ⟨t, ht⟩ := hbad_fin.exists_notMem
    simp only [badT, Set.mem_setOf_eq, not_or, not_exists, not_and] at ht
    obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩ := ht
    let s : K := t⁻¹
    have hs0 : s ≠ 0 := inv_ne_zero ht0
    have hsu : s * u ≠ c₁ := fun h ↦ ht1 (by
      have := congrArg (· * t) h; dsimp only [s] at this
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at this; exact this)
    have hsv : s * v ≠ c₀ := fun h ↦ ht2 (by
      have := congrArg (· * t) h; dsimp only [s] at this
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at this; exact this)
    have hsuv : s * u + s * v ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hs0 huv
    have hsb2 : s * u + c₀ ≠ b₂ * (s * u - c₁) := fun h ↦ ht3 (by
      have h1 := congrArg (· * t) h; dsimp only [s] at h1
      have hst : t⁻¹ * u * t = u := by rw [mul_comm (t⁻¹ * u) t, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      linear_combination h1 - hst + b₂ * hst)
    have hsb4 : s * v + c₁ ≠ b₄ * (s * v - c₀) := fun h ↦ ht4 (by
      have h1 := congrArg (· * t) h; dsimp only [s] at h1
      have hst : t⁻¹ * v * t = v := by rw [mul_comm (t⁻¹ * v) t, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      linear_combination h1 - hst + b₄ * hst)
    have hvan_s := hvan_uv (s * u) (s * v) hsu hsv hsuv hsb2 hsb4
    let z_s : K := (u * v + (c₀ - c₁) * v * t + c₀ * c₁ * t ^ 2) / (u + v)
    have hz_eq : ((s * u) * (s * v) + (c₀ - c₁) * (s * v) + c₀ * c₁) / (s * u + s * v) = s * z_s := by
      dsimp only [z_s, s]
      field_simp [ht0, huv]
    rw [hz_eq] at hvan_s
    have hrew : ![l₂ * (s * u), l₃ * (s * z_s), l₄ * (s * v)] =
        ![s * (l₂ * u), s * (l₃ * z_s), s * (l₄ * v)] := by
      ext i; fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [hrew, hhom s] at hvan_s
    have hpz : p.eval z_s = 0 := by
      rw [hp_ev]
      exact (mul_eq_zero.mp hvan_s).resolve_left (pow_ne_zero d hs0)
    have hmem : z_s ∈ p.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hpz)
    exact ht5 z_s hmem (by dsimp only [z_s]; rw [div_mul_cancel₀ _ huv])
  -- Step 4: `F` vanishes on the nonempty Zariski-open set `{X 0 * X 2 * (l₄ X 0 + l₂ X 2) ≠ 0}`!
  let G : MvPolynomial (Fin 3) K := X 0 * X 2 * (C l₄ * X 0 + C l₂ * X 2)
  have hG_ne : G ≠ 0 := by
    intro h0
    have hcoef := congrArg (fun g : MvPolynomial (Fin 3) K ↦ g.coeff (Finsupp.single 0 2 + Finsupp.single 2 1)) h0
    have hG_exp : G = C l₄ * (X 0 ^ 2 * X 2) + C l₂ * (X 0 * X 2 ^ 2) := by dsimp only [G]; ring
    rw [hG_exp, MvPolynomial.coeff_zero] at hcoef
    have hm1 : (X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 0 2 + Finsupp.single 2 1) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, mul_one]
    have hm2 : (X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 0 1 + Finsupp.single 2 2) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, mul_one]
    have hne_exp : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 2 ≠
        Finsupp.single (0 : Fin 3) 2 + Finsupp.single 2 1 := by
      intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq; simp at this
    rw [hm1, hm2, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_monomial, coeff_monomial] at hcoef
    simp only [↓reduceIte, hne_exp, mul_one, mul_zero, add_zero] at hcoef
    exact hl₄ hcoef
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
  simp only [G, map_mul, map_add, eval_X, eval_C] at ha
  have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (by simp [h0])
  have ha2 : a 2 ≠ 0 := fun h0 ↦ ha (by simp [h0])
  have ha02 : l₄ * a 0 + l₂ * a 2 ≠ 0 := fun h0 ↦ ha (by simp [h0])
  have hu : a 0 / l₂ ≠ 0 := div_ne_zero ha0 hl₂
  have hv : a 2 / l₄ ≠ 0 := div_ne_zero ha2 hl₄
  have huv : a 0 / l₂ + a 2 / l₄ ≠ 0 := by
    rw [div_add_div _ _ hl₂ hl₄]
    refine div_ne_zero ?_ (mul_ne_zero hl₂ hl₄)
    have heq : a 0 * l₄ + l₂ * a 2 = l₄ * a 0 + l₂ * a 2 := by ring
    rwa [heq]
  have h1 := hvan_all (a 0 / l₂) (a 1 / l₃) (a 2 / l₄) hu hv huv
  have hvec : ![l₂ * (a 0 / l₂), l₃ * (a 1 / l₃), l₄ * (a 2 / l₄)] = a := by
    ext i; fin_cases i
    · simp [mul_div_cancel₀ _ hl₂]
    · simp [mul_div_cancel₀ _ hl₃]
    · simp [mul_div_cancel₀ _ hl₄]
  rwa [hvec] at h1

/-! ### Elementary Rational-Function Constancy from Algebraic Relation -/

/-- Over ANY field `K`, if two univariate polynomials `N, D ∈ Polynomial K` (`D ≠ 0`) satisfy a
nontrivial homogeneous algebraic relation `∑ k ∈ range (m+1), C (a k) * N^k * D^(m-k) = 0`
(with some `a k ≠ 0`), then `N` is a scalar multiple of `D`! -/
theorem poly_eq_C_mul_of_homog_rel {N D : Polynomial K} (hD : D ≠ 0)
    {m : ℕ} {a : ℕ → K} (ha : ∃ k ≤ m, a k ≠ 0)
    (hrel : ∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * N ^ k * D ^ (m - k) = 0) :
    ∃ c : K, N = Polynomial.C c * D := by
  classical
  -- Reduce to coprime `N', D'` by dividing by `g = gcd N D`!
  let g := EuclideanDomain.gcd N D
  have hg_ne : g ≠ 0 := fun h0 ↦ hD (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨N', hN'⟩ := EuclideanDomain.gcd_dvd_left N D
  obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right N D
  have hD'_ne : D' ≠ 0 := fun h0 ↦ hD (by rw [hD', h0, mul_zero])
  have hcop : IsCoprime N' D' := by
    refine ⟨EuclideanDomain.gcdA N D, EuclideanDomain.gcdB N D, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab N D
    have hmul : g * (EuclideanDomain.gcdA N D * N' + EuclideanDomain.gcdB N D * D') = g * 1 := by
      calc g * (EuclideanDomain.gcdA N D * N' + EuclideanDomain.gcdB N D * D')
          = (g * N') * EuclideanDomain.gcdA N D + (g * D') * EuclideanDomain.gcdB N D := by ring
        _ = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D := by rw [← hN', ← hD']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  -- Cancel `g^m` from `hrel`:
  have hrel' : ∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * N' ^ k * D' ^ (m - k) = 0 := by
    have hfac : g ^ m * (∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * N' ^ k * D' ^ (m - k)) = 0 := by
      rw [Finset.mul_sum, ← hrel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hgm : g ^ m = g ^ k * g ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
      calc g ^ m * (Polynomial.C (a k) * N' ^ k * D' ^ (m - k))
          = Polynomial.C (a k) * (g ^ k * N' ^ k) * (g ^ (m - k) * D' ^ (m - k)) := by rw [hgm]; ring
        _ = Polynomial.C (a k) * (g * N') ^ k * (g * D') ^ (m - k) := by rw [mul_pow, mul_pow]
        _ = Polynomial.C (a k) * N ^ k * D ^ (m - k) := by rw [← hN', ← hD']
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero m hg_ne)
  -- Take the highest `k_hi` and lowest `k_lo` with `a k ≠ 0`:
  let S := (Finset.range (m + 1)).filter fun k ↦ a k ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hkm, hak⟩ := ha
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hak⟩⟩
  let k_hi := S.max' hSne
  let k_lo := S.min' hSne
  have khi_mem : k_hi ∈ S := Finset.max'_mem S hSne
  have klo_mem : k_lo ∈ S := Finset.min'_mem S hSne
  have khi_le : k_hi ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp khi_mem).1)
  have klo_le : k_lo ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp klo_mem).1)
  have hakhi : a k_hi ≠ 0 := (Finset.mem_filter.mp khi_mem).2
  have haklo : a k_lo ≠ 0 := (Finset.mem_filter.mp klo_mem).2
  have hS_sum : ∑ k ∈ S, Polynomial.C (a k) * N' ^ k * D' ^ (m - k) = 0 := by
    rw [← hrel']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    have ha0 : a k = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hk, hne⟩)
    simp [ha0]
  -- If `N' = 0`, then `N = 0 = C 0 * D`!
  by_cases hN'0 : N' = 0
  · exact ⟨0, by rw [hN', hN'0, mul_zero, map_zero, zero_mul]⟩
  -- Otherwise `D' ∣ C (a k_hi) * N'^k_hi` ⇒ `D'` is a unit (`natDegree = 0`),
  -- and `N' ∣ C (a k_lo) * D'^(m - k_lo)` ⇒ `N'` is a unit (`natDegree = 0`)!
  have hD'_dvd : D' ∣ Polynomial.C (a k_hi) * N' ^ k_hi := by
    have hsplit := Finset.add_sum_erase S (fun k ↦ Polynomial.C (a k) * N' ^ k * D' ^ (m - k)) khi_mem
    rw [hS_sum] at hsplit
    have hdiv_rest : D' ^ (m - k_hi + 1) ∣
        ∑ k ∈ S.erase k_hi, Polynomial.C (a k) * N' ^ k * D' ^ (m - k) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      have hlt : k < k_hi := lt_of_le_of_ne (Finset.le_max' S k hkS) (Finset.ne_of_mem_erase hk)
      have hge : m - k_hi + 1 ≤ m - k := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow D' hge) _
    obtain ⟨q, hq⟩ := hdiv_rest
    have h1 : D' ^ (m - k_hi) * (Polynomial.C (a k_hi) * N' ^ k_hi + D' * q) = 0 := by
      calc D' ^ (m - k_hi) * (Polynomial.C (a k_hi) * N' ^ k_hi + D' * q)
          = Polynomial.C (a k_hi) * N' ^ k_hi * D' ^ (m - k_hi) + D' ^ (m - k_hi + 1) * q := by
              rw [pow_succ]; ring
        _ = 0 := by rw [← hq, hsplit]
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero (m - k_hi) hD'_ne)
    exact ⟨-q, by linear_combination h2⟩
  have hN'_dvd : N' ∣ Polynomial.C (a k_lo) * D' ^ (m - k_lo) := by
    have hsplit := Finset.add_sum_erase S (fun k ↦ Polynomial.C (a k) * N' ^ k * D' ^ (m - k)) klo_mem
    rw [hS_sum] at hsplit
    have hdiv_rest : N' ^ (k_lo + 1) ∣
        ∑ k ∈ S.erase k_lo, Polynomial.C (a k) * N' ^ k * D' ^ (m - k) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      have hgt : k_lo < k := lt_of_le_of_ne (Finset.min'_le S k hkS) (Ne.symm (Finset.ne_of_mem_erase hk))
      have hge : k_lo + 1 ≤ k := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow N' hge) _) _
    obtain ⟨q, hq⟩ := hdiv_rest
    have h1 : N' ^ k_lo * (Polynomial.C (a k_lo) * D' ^ (m - k_lo) + N' * q) = 0 := by
      calc N' ^ k_lo * (Polynomial.C (a k_lo) * D' ^ (m - k_lo) + N' * q)
          = Polynomial.C (a k_lo) * N' ^ k_lo * D' ^ (m - k_lo) + N' ^ (k_lo + 1) * q := by
              rw [pow_succ]; ring
        _ = 0 := by rw [← hq, hsplit]
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k_lo hN'0)
    exact ⟨-q, by linear_combination h2⟩
  have hD'_unit : D' ∣ Polynomial.C (a k_hi) :=
    (hcop.symm.pow_right (n := k_hi)).dvd_of_dvd_mul_right hD'_dvd
  have hN'_unit : N' ∣ Polynomial.C (a k_lo) :=
    (hcop.pow_right (n := m - k_lo)).dvd_of_dvd_mul_right hN'_dvd
  have hD'_deg : D'.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hD'_unit (Polynomial.C_ne_zero.mpr hakhi)
    simp only [Polynomial.natDegree_C] at hle; omega
  have hN'_deg : N'.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hN'_unit (Polynomial.C_ne_zero.mpr haklo)
    simp only [Polynomial.natDegree_C] at hle; omega
  have hD'_eq : D' = Polynomial.C (D'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hD'_deg
  have hN'_eq : N' = Polynomial.C (N'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hN'_deg
  have hD'0 : D'.coeff 0 ≠ 0 := fun h0 ↦ hD'_ne (by rw [hD'_eq, h0, map_zero])
  refine ⟨N'.coeff 0 / D'.coeff 0, ?_⟩
  have hC : Polynomial.C (N'.coeff 0 / D'.coeff 0) * Polynomial.C (D'.coeff 0) = Polynomial.C (N'.coeff 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hD'0]
  calc N = g * N' := hN'
    _ = g * Polynomial.C (N'.coeff 0) := congrArg (g * ·) hN'_eq
    _ = g * (Polynomial.C (N'.coeff 0 / D'.coeff 0) * Polynomial.C (D'.coeff 0)) := by rw [hC]
    _ = Polynomial.C (N'.coeff 0 / D'.coeff 0) * (g * Polynomial.C (D'.coeff 0)) := by ring
    _ = Polynomial.C (N'.coeff 0 / D'.coeff 0) * (g * D') := by rw [← hD'_eq]
    _ = Polynomial.C (N'.coeff 0 / D'.coeff 0) * D := by rw [← hD']

/-- Multivariate version: over ANY infinite field `K`, if `N, D : MvPolynomial (Fin n) K` (`D ≠ 0`)
satisfy `∑ k ∈ range (m+1), C (a k) * N^k * D^(m-k) = 0` with some `a k ≠ 0`, then
`∃ c : K, N = C c * D`! -/
theorem mvPoly_eq_C_mul_of_homog_rel [Infinite K] {n : ℕ} {N D : MvPolynomial (Fin n) K}
    (hD : D ≠ 0) {m : ℕ} {a : ℕ → K} (ha : ∃ k ≤ m, a k ≠ 0)
    (hrel : ∑ k ∈ Finset.range (m + 1), C (a k) * N ^ k * D ^ (m - k) = 0) :
    ∃ c : K, N = C c * D := by
  -- Pick a point `x₀ : Fin n → K` where `eval x₀ D ≠ 0`, set `c = eval x₀ N / eval x₀ D`,
  -- and test along every line `t ↦ x₀ + t • (x - x₀)` using `poly_eq_C_mul_of_homog_rel`!
  have hex : ∃ x₀ : Fin n → K, eval x₀ D ≠ 0 := by
    by_contra hall; push Not at hall
    exact hD (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin n) K) ≠ 0)
      fun x _ ↦ hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  let c : K := eval x₀ N / eval x₀ D
  refine ⟨c, sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial (Fin n) K) ≠ 0) fun x _ ↦ ?_)⟩
  -- Restrict `N, D` to the affine line `L(t) = x₀ + t * (x - x₀)`:
  let lineHom : MvPolynomial (Fin n) K →ₐ[K] Polynomial K :=
    aeval fun i ↦ Polynomial.C (x₀ i) + Polynomial.C (x i - x₀ i) * Polynomial.X
  have hline_ev (P : MvPolynomial (Fin n) K) (t : K) :
      (lineHom P).eval t = eval (fun i ↦ x₀ i + (x i - x₀ i) * t) P := by
    dsimp only [lineHom]
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q ihp ihq => rw [map_add, map_add, Polynomial.eval_add, ihp, ihq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, ih]
  have hD_line_ne : lineHom D ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    rw [hline_ev D 0, Polynomial.eval_zero] at this
    have hpt : (fun i ↦ x₀ i + (x i - x₀ i) * 0) = x₀ := by ext i; ring
    rw [hpt] at this; exact hx₀ this
  have hrel_line : ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * (lineHom N) ^ k * (lineHom D) ^ (m - k) = 0 := by
    have h := congrArg lineHom hrel
    rw [map_sum, map_zero] at h
    refine h.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_) |>.symm
    simp [map_mul, map_pow, lineHom]
  obtain ⟨c', hc'⟩ := poly_eq_C_mul_of_homog_rel hD_line_ne ha hrel_line
  have hc'_eq : c' = c := by
    have h0 := congrArg (Polynomial.eval 0) hc'
    rw [hline_ev N 0, Polynomial.eval_mul, Polynomial.eval_C, hline_ev D 0] at h0
    have hpt : (fun i ↦ x₀ i + (x i - x₀ i) * 0) = x₀ := by ext i; ring
    rw [hpt] at h0
    dsimp only [c]; exact (eq_div_iff hx₀).mpr h0.symm
  have h1 := congrArg (Polynomial.eval 1) hc'
  rw [hline_ev N 1, Polynomial.eval_mul, Polynomial.eval_C, hline_ev D 1, hc'_eq] at h1
  have hpt1 : (fun i ↦ x₀ i + (x i - x₀ i) * 1) = x := by ext i; ring
  rw [hpt1] at h1
  rw [map_sub, map_mul, eval_C]; linear_combination h1

/-! ### Nonvanishing of `B` on `V(Ω₆)` when `¬ Ω₆ ∣ B` -/

/-- If `B : MvPolynomial (Fin 6) K` is multiaffine and `¬ omega6Poly ∣ B`, then `B` cannot vanish
identically on the rational parametrization `w04 = om2Num / om2Den` of `V(Ω₆(wLow2))`! -/
private theorem exists_eval_ne_zero_on_om2 [Infinite K] {B : MvPolynomial (Fin 6) K}
    (hBMA : ∀ i : Fin 6, B.degreeOf i ≤ 1) (hndvd : ¬ omega6Poly ∣ B) :
    let P_om2 : MvPolynomial (Fin 5) K :=
      let w01 : MvPolynomial (Fin 5) K := X 0
      let w03 : MvPolynomial (Fin 5) K := X 1
      let w13 : MvPolynomial (Fin 5) K := X 2
      let w14 : MvPolynomial (Fin 5) K := X 3
      let w34 : MvPolynomial (Fin 5) K := X 4
      let num := w01 * w03 * w14 - w01 * w03 * w34 + w01 * w13 * w34 - w01 * w14 * w34 -
        w03 * w13 * w14 + w03 * w14 * w34
      let den := w01 * w13 - w01 * w34 - w03 * w13 + w03 * w14 - w13 * w14 + w13 * w34
      num * aeval ![w34, w14, w13, 0, w03, w01] (pderiv 3 B) +
      den * aeval ![w34, w14, w13, 0, w03, w01] (evalZeroVar 3 B)
    P_om2 ≠ 0 := by
  intro P_om2 hP0
  let den6 : MvPolynomial (Fin 6) K :=
    X 5 * X 2 - X 5 * X 0 - X 4 * X 2 + X 4 * X 1 - X 2 * X 1 + X 2 * X 0
  let num6 : MvPolynomial (Fin 6) K :=
    X 5 * X 4 * X 1 - X 5 * X 4 * X 0 + X 5 * X 2 * X 0 - X 5 * X 1 * X 0 -
    X 4 * X 2 * X 1 + X 4 * X 1 * X 0
  have hom6 : den6 * X 3 - num6 = -omega6Poly := by
    rw [← om6P0_sub_om6P1]; dsimp only [den6, num6, om6P0, om6P1]; ring
  have hB_exp : B = X 3 * pderiv 3 B + evalZeroVar 3 B := eq_X_mul_pderiv_add_evalZeroVar (hBMA 3)
  have hvan : num6 * pderiv 3 B + den6 * evalZeroVar 3 B = 0 := by
    let φ : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 6) K :=
      aeval ![X 5, X 4, X 2, X 1, X 0]
    have hφ0 := congrArg φ hP0
    rw [map_zero] at hφ0
    have hcomp (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
        φ (aeval ![X 4, X 3, X 2, 0, X 1, X 0] Q) = Q := by
      have h1 : φ (aeval ![X 4, X 3, X 2, 0, X 1, X 0] Q) =
          aeval (fun i : Fin 6 ↦ if i = 3 then 0 else X i) Q := by
        rw [← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) Q
        fin_cases i <;> simp [φ]
      rw [h1]
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 6) K) ≠ 0) fun a _ ↦ ?_)
      rw [map_sub, eval_aeval_eq]
      refine sub_eq_zero.mpr (eval_congr_vars fun i hi ↦ ?_)
      have hne : i ≠ 3 := fun h ↦ hnot (h ▸ hi)
      simp [hne]
    have hnum_eq : φ (X 0 * X 1 * X 3 - X 0 * X 1 * X 4 + X 0 * X 2 * X 4 - X 0 * X 3 * X 4 -
        X 1 * X 2 * X 3 + X 1 * X 3 * X 4) = num6 := by
      simp [φ, num6]
    have hden_eq : φ (X 0 * X 2 - X 0 * X 4 - X 1 * X 2 + X 1 * X 3 - X 2 * X 3 + X 2 * X 4) = den6 := by
      simp [φ, den6]
    dsimp only [P_om2] at hφ0
    rw [map_add, map_mul, map_mul, hnum_eq, hden_eq,
      hcomp _ (notMem_vars_pderiv_of_degreeOf_le_one (hBMA 3)),
      hcomp _ (notMem_vars_evalZeroVar 3 B)] at hφ0
    exact hφ0
  have hdvd : omega6Poly ∣ den6 * B := by
    refine ⟨-pderiv 3 B, ?_⟩
    calc den6 * B = den6 * (X 3 * pderiv 3 B + evalZeroVar 3 B) := by conv_lhs => rw [hB_exp]
      _ = (den6 * X 3 - num6) * pderiv 3 B + (num6 * pderiv 3 B + den6 * evalZeroVar 3 B) := by ring
      _ = (-omega6Poly) * pderiv 3 B + 0 := by rw [hom6, hvan]
      _ = omega6Poly * -pderiv 3 B := by ring
  have hprime : Prime (omega6Poly (K := K)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_omega6Poly
  rcases hprime.dvd_or_dvd hdvd with h1 | h2
  · obtain ⟨q, hq⟩ := h1
    have hden_ne : den6 ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0, 1]) h0
      simp [den6] at this
    have hq_ne : q ≠ 0 := fun h0 ↦ hden_ne (by rw [hq, h0, mul_zero])
    have hd_den : den6.degreeOf 3 = 0 := by
      have hm (a b : Fin 6) (ha : (3 : Fin 6) ≠ a) (hb : (3 : Fin 6) ≠ b) :
          (X a * X b : MvPolynomial (Fin 6) K).degreeOf 3 = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 3 (X a) (X b)).trans (by
          rw [MvPolynomial.degreeOf_X_of_ne ha, MvPolynomial.degreeOf_X_of_ne hb]))
      have hle : den6.degreeOf 3 ≤ 0 := by
        dsimp only [den6]
        refine (degreeOf_add_le 3 _ _).trans (max_le ?_ (le_of_eq (hm 2 0 (by decide) (by decide))))
        refine (degreeOf_sub_le 3 _ _).trans (max_le ?_ (le_of_eq (hm 2 1 (by decide) (by decide))))
        refine (degreeOf_add_le 3 _ _).trans (max_le ?_ (le_of_eq (hm 4 1 (by decide) (by decide))))
        refine (degreeOf_sub_le 3 _ _).trans (max_le ?_ (le_of_eq (hm 4 2 (by decide) (by decide))))
        exact (degreeOf_sub_le 3 _ _).trans (max_le (le_of_eq (hm 5 2 (by decide) (by decide)))
          (le_of_eq (hm 5 0 (by decide) (by decide))))
      omega
    have hd_om : 0 < (omega6Poly (K := K)).degreeOf 3 := by
      by_contra hle; have h0 : (omega6Poly (K := K)).degreeOf 3 = 0 := by omega
      have hnot : (3 : Fin 6) ∉ (omega6Poly (K := K)).vars := fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) h0
      have heq := eval_update_of_notMem_vars hnot ![0, 0, 1, 0, 0, 1] 1
      have hupd : update ![0, 0, 1, 0, 0, 1] (3 : Fin 6) (1 : K) = ![0, 0, 1, 1, 0, 1] := by
        ext i; fin_cases i <;> simp
      rw [hupd, eval_omega6Poly, eval_omega6Poly] at heq; simp at heq
    have hmul := degreeOf_mul_eq hprime.ne_zero hq_ne (n := 3)
    rw [← hq, hd_den] at hmul; omega
  · exact hndvd h2

/-- Identical nonvanishing on the rational parametrization `w02 = om3Num / om3Den` of `V(Ω₆(wLow3))`! -/
private theorem exists_eval_ne_zero_on_om3 [Infinite K] {B : MvPolynomial (Fin 6) K}
    (hBMA : ∀ i : Fin 6, B.degreeOf i ≤ 1) (hndvd : ¬ omega6Poly ∣ B) :
    let P_om3 : MvPolynomial (Fin 5) K :=
      let w01 : MvPolynomial (Fin 5) K := X 0
      let w04 : MvPolynomial (Fin 5) K := X 1
      let w12 : MvPolynomial (Fin 5) K := X 2
      let w14 : MvPolynomial (Fin 5) K := X 3
      let w24 : MvPolynomial (Fin 5) K := X 4
      let num := w01 * w04 * w12 - w01 * w04 * w24 - w01 * w12 * w24 + w01 * w14 * w24 -
        w04 * w12 * w14 + w04 * w12 * w24
      let den := w01 * w14 - w01 * w24 + w04 * w12 - w04 * w14 - w12 * w14 + w14 * w24
      num * aeval ![w24, w14, w12, w04, 0, w01] (pderiv 4 B) +
      den * aeval ![w24, w14, w12, w04, 0, w01] (evalZeroVar 4 B)
    P_om3 ≠ 0 := by
  intro P_om3 hP0
  let den6 : MvPolynomial (Fin 6) K :=
    X 5 * X 1 - X 5 * X 0 + X 3 * X 2 - X 3 * X 1 - X 2 * X 1 + X 1 * X 0
  let num6 : MvPolynomial (Fin 6) K :=
    X 5 * X 3 * X 2 - X 5 * X 3 * X 0 - X 5 * X 2 * X 0 + X 5 * X 1 * X 0 -
    X 3 * X 2 * X 1 + X 3 * X 2 * X 0
  have hom6 : den6 * X 4 - num6 = omega6Poly := by
    rw [← om6P0_sub_om6P1]; dsimp only [den6, num6, om6P0, om6P1]; ring
  have hB_exp : B = X 4 * pderiv 4 B + evalZeroVar 4 B := eq_X_mul_pderiv_add_evalZeroVar (hBMA 4)
  have hvan : num6 * pderiv 4 B + den6 * evalZeroVar 4 B = 0 := by
    let φ : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 6) K :=
      aeval ![X 5, X 3, X 2, X 1, X 0]
    have hφ0 := congrArg φ hP0
    rw [map_zero] at hφ0
    have hcomp (Q : MvPolynomial (Fin 6) K) (hnot : (4 : Fin 6) ∉ Q.vars) :
        φ (aeval ![X 4, X 3, X 2, X 1, 0, X 0] Q) = Q := by
      have h1 : φ (aeval ![X 4, X 3, X 2, X 1, 0, X 0] Q) =
          aeval (fun i : Fin 6 ↦ if i = 4 then 0 else X i) Q := by
        rw [← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) Q
        fin_cases i <;> simp [φ]
      rw [h1]
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 6) K) ≠ 0) fun a _ ↦ ?_)
      rw [map_sub, eval_aeval_eq]
      refine sub_eq_zero.mpr (eval_congr_vars fun i hi ↦ ?_)
      have hne : i ≠ 4 := fun h ↦ hnot (h ▸ hi)
      simp [hne]
    have hnum_eq : φ (X 0 * X 1 * X 2 - X 0 * X 1 * X 4 - X 0 * X 2 * X 4 + X 0 * X 3 * X 4 -
        X 1 * X 2 * X 3 + X 1 * X 2 * X 4) = num6 := by
      simp [φ, num6]
    have hden_eq : φ (X 0 * X 3 - X 0 * X 4 + X 1 * X 2 - X 1 * X 3 - X 2 * X 3 + X 3 * X 4) = den6 := by
      simp [φ, den6]
    dsimp only [P_om3] at hφ0
    rw [map_add, map_mul, map_mul, hnum_eq, hden_eq,
      hcomp _ (notMem_vars_pderiv_of_degreeOf_le_one (hBMA 4)),
      hcomp _ (notMem_vars_evalZeroVar 4 B)] at hφ0
    exact hφ0
  have hdvd : omega6Poly ∣ den6 * B := by
    refine ⟨pderiv 4 B, ?_⟩
    calc den6 * B = den6 * (X 4 * pderiv 4 B + evalZeroVar 4 B) := by conv_lhs => rw [hB_exp]
      _ = (den6 * X 4 - num6) * pderiv 4 B + (num6 * pderiv 4 B + den6 * evalZeroVar 4 B) := by ring
      _ = omega6Poly * pderiv 4 B + 0 := by rw [hom6, hvan]
      _ = omega6Poly * pderiv 4 B := by ring
  have hprime : Prime (omega6Poly (K := K)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_omega6Poly
  rcases hprime.dvd_or_dvd hdvd with h1 | h2
  · obtain ⟨q, hq⟩ := h1
    have hden_ne : den6 ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 1]) h0
      simp [den6] at this
    have hq_ne : q ≠ 0 := fun h0 ↦ hden_ne (by rw [hq, h0, mul_zero])
    have hd_den : den6.degreeOf 4 = 0 := by
      have hm (a b : Fin 6) (ha : (4 : Fin 6) ≠ a) (hb : (4 : Fin 6) ≠ b) :
          (X a * X b : MvPolynomial (Fin 6) K).degreeOf 4 = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le 4 (X a) (X b)).trans (by
          rw [MvPolynomial.degreeOf_X_of_ne ha, MvPolynomial.degreeOf_X_of_ne hb]))
      have hle : den6.degreeOf 4 ≤ 0 := by
        dsimp only [den6]
        refine (degreeOf_add_le 4 _ _).trans (max_le ?_ (le_of_eq (hm 1 0 (by decide) (by decide))))
        refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ (le_of_eq (hm 2 1 (by decide) (by decide))))
        refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ (le_of_eq (hm 3 1 (by decide) (by decide))))
        refine (degreeOf_add_le 4 _ _).trans (max_le ?_ (le_of_eq (hm 3 2 (by decide) (by decide))))
        exact (degreeOf_sub_le 4 _ _).trans (max_le (le_of_eq (hm 5 1 (by decide) (by decide)))
          (le_of_eq (hm 5 0 (by decide) (by decide))))
      omega
    have hd_om : 0 < (omega6Poly (K := K)).degreeOf 4 := by
      by_contra hle; have h0 : (omega6Poly (K := K)).degreeOf 4 = 0 := by omega
      have hnot : (4 : Fin 6) ∉ (omega6Poly (K := K)).vars := fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) h0
      have heq := eval_update_of_notMem_vars hnot ![0, 1, 0, 0, 0, 1] 1
      have hupd : update ![0, 1, 0, 0, 0, 1] (4 : Fin 6) (1 : K) = ![0, 1, 0, 0, 1, 1] := by
        ext i; fin_cases i <;> simp
      rw [hupd, eval_omega6Poly, eval_omega6Poly] at heq; simp at heq
    have hmul := degreeOf_mul_eq hprime.ne_zero hq_ne (n := 4)
    rw [← hq, hd_den] at hmul; omega
  · exact hndvd h2

set_option maxHeartbeats 800000 in
private theorem om2_const_of_triple_vanish [Infinite K] {d : ℕ}
    {F0 : MvPolynomial (Fin 3) K} (hF0_ne : F0 ≠ 0)
    (hF0_hom : ∀ m ∈ F0.support, m 0 + m 1 + m 2 = d)
    {B₂ B₃ B₄ : MvPolynomial (Fin 6) K}
    (hB₂MA : ∀ i : Fin 6, B₂.degreeOf i ≤ 1)
    (hB₃MA : ∀ i : Fin 6, B₃.degreeOf i ≤ 1)
    (hB₄MA : ∀ i : Fin 6, B₄.degreeOf i ≤ 1)
    {α₂ α₃ α₄ : K} (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0) (hα₄ : α₄ ≠ 0)
    (w01 w12 w13 w14 : K)
    (h1213 : w12 ≠ w13) (h0114 : w01 ≠ w14) (h1314 : w13 ≠ w14)
    (hB2_ne : ∃ w03 w34 : K, om2Den w01 w03 w13 w14 w34 ≠ 0 ∧
      eval ![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] B₂ ≠ 0)
    (hB3_ne : ∃ w02 w03 w24 w34 : K, om2Den w01 w03 w13 w14 w34 ≠ 0 ∧
      eval ![w24, w14, w12, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01] B₃ ≠ 0)
    (hvan : ∀ w : Fin 10 → K, w 0 = w01 → w 4 = w12 → w 5 = w13 → w 6 = w14 →
      eval (wLow0 w) omega6Poly = 0 →
      eval (wLow2 w) omega6Poly ≠ 0 →
      eval (wLow3 w) omega6Poly ≠ 0 →
      eval (wLow4 w) omega6Poly ≠ 0 →
      eval ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
             -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
             -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)] F0 = 0) :
    ∃ c₃₄ : K, ∀ w02 w03 w24 w34 : K,
      let om0d := om0Den w01 w12 w13 w14 w24 w34
      let om0n := om0Num w01 w12 w13 w14 w24 w34
      let om2d := om2Den w01 w03 w13 w14 w34
      let om2n := om2Num w01 w03 w13 w14 w34
      (w01 - w14) * (om0n * eval ![0, w13, w12, w03, w02, w01] (pderiv 0 B₄) +
                     om0d * eval ![0, w13, w12, w03, w02, w01] (evalZeroVar 0 B₄)) =
      c₃₄ * (w12 - w13) * (om2n * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
                           om2d * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃)) := by
  classical
  let k₂ := F0.degreeOf 0
  -- Write `F0` as `∑ k ≤ k₂, X 0 ^ k * C_k(X 1, X 2)` and extract leading coefficient `C_lead(X 1, X 2)`:
  let C_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ F0.support.filter (fun m ↦ m 0 = k₂),
      monomial (Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)) (F0.coeff m)
  have hC_ne : C_lead ≠ 0 := by
    -- Since `F0 ≠ 0`, `degreeOf 0 F0 = k₂` is attained by some `m₀ ∈ F0.support`!
    have hex_m : ∃ m₀ ∈ F0.support, m₀ 0 = k₂ := by
      have hdeg : F0.degreeOf 0 = (F0.support.sup fun m ↦ m 0) := degreeOf_eq_sup 0 F0
      obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup F0.support (MvPolynomial.support_nonempty.mpr hF0_ne) (fun m ↦ m 0)
      exact ⟨m₀, hm₀, by rw [← hmax, ← hdeg]⟩
    obtain ⟨m₀, hm₀, hm₀k⟩ := hex_m
    let m' : Fin 3 →₀ ℕ := Finsupp.single 1 (m₀ 1) + Finsupp.single 2 (m₀ 2)
    intro h0
    have hc0 := congrArg (fun g : MvPolynomial (Fin 3) K ↦ g.coeff m') h0
    rw [MvPolynomial.coeff_zero, coeff_sum] at hc0
    rw [Finset.sum_eq_single_of_mem m₀ (Finset.mem_filter.mpr ⟨hm₀, hm₀k⟩)] at hc0
    · rw [coeff_monomial, if_pos rfl] at hc0
      exact Finsupp.mem_support_iff.mp hm₀ hc0
    · intro m hm hne
      rw [coeff_monomial, if_neg]
      intro heq; apply hne
      ext i; fin_cases i
      · exact (Finset.mem_filter.mp hm).2.trans hm₀k.symm
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq; simpa [m'] using this
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa [m'] using this
  -- Show `eval ![0, g₃, g₄] C_lead = 0` for all `(w02, w03, w24, w34)` with `om0Den ≠ 0, om2Den ≠ 0, om3 ≠ 0, om4 ≠ 0, B₂(wLow2) ≠ 0`!
  have hC_van (w02 w03 w24 w34 : K)
      (hD0 : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
      (hN2 : om2Den w01 w03 w13 w14 w34 ≠ 0)
      (hB2v : eval ![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] B₂ ≠ 0)
      (hom3v : eval (wLow3 ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]) omega6Poly ≠ 0)
      (hom4v : eval (wLow4 ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]) omega6Poly ≠ 0) :
      let wStar : Fin 10 → K :=
        ![w01, w02, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
          w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
      eval ![0,
        -eval (wLow3 wStar) B₃ / (α₃ * eval (wLow3 wStar) omega6Poly),
        -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)] C_lead = 0 := by
    intro wStar
    let w23 := om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34
    let w04Star := om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34
    -- Build the cleared univariate polynomial `H(t)` in `t = w04`:
    let p_om2 : Polynomial K :=
      aeval ![Polynomial.C w34, Polynomial.C w14, Polynomial.C w13, Polynomial.X, Polynomial.C w03, Polynomial.C w01] (omega6Poly (K := K))
    let p_om3 : Polynomial K :=
      aeval ![Polynomial.C w24, Polynomial.C w14, Polynomial.C w12, Polynomial.X, Polynomial.C w02, Polynomial.C w01] (omega6Poly (K := K))
    let p_B2 : Polynomial K :=
      aeval ![Polynomial.C w34, Polynomial.C w14, Polynomial.C w13, Polynomial.X, Polynomial.C w03, Polynomial.C w01] B₂
    let p_B3 : Polynomial K :=
      aeval ![Polynomial.C w24, Polynomial.C w14, Polynomial.C w12, Polynomial.X, Polynomial.C w02, Polynomial.C w01] B₃
    let c_g4 : K := -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)
    let H : Polynomial K :=
      ∑ m ∈ F0.support,
        Polynomial.C (F0.coeff m * c_g4 ^ m 2) *
          ((-p_B2) ^ m 0 * (Polynomial.C α₂ * p_om2) ^ (k₂ - m 0)) *
          ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (d - m 1))
    have hev_p (Q : MvPolynomial (Fin 6) K) (v : Fin 6 → Polynomial K) (t : K) :
        (aeval v Q).eval t = eval (fun i ↦ (v i).eval t) Q := by
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih => simp [map_mul, Polynomial.eval_mul, ih]
    have hp_om2_ev (t : K) : p_om2.eval t = eval (wLow2 ![w01, w02, w03, t, w12, w13, w14, w23, w24, w34]) omega6Poly := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2]
    have hp_om3_ev (t : K) : p_om3.eval t = eval (wLow3 ![w01, w02, w03, t, w12, w13, w14, w23, w24, w34]) omega6Poly := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3]
    have hp_B2_ev (t : K) : p_B2.eval t = eval (wLow2 ![w01, w02, w03, t, w12, w13, w14, w23, w24, w34]) B₂ := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2]
    have hp_B3_ev (t : K) : p_B3.eval t = eval (wLow3 ![w01, w02, w03, t, w12, w13, w14, w23, w24, w34]) B₃ := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3]
    have hp_om2_ne : p_om2 ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval (w04Star + 1)) h0
      rw [Polynomial.eval_zero, hp_om2_ev, eval_omega6Poly] at h1
      have h2 := eval_om2_eq_zero_of_div w01 w02 w03 w12 w13 w14 w23 w24 w34 hN2
      rw [eval_omega6Poly] at h2
      dsimp only [wLow2, w04Star] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h1 h2
      have hdiff : -om2Den w01 w03 w13 w14 w34 = 0 := by
        dsimp only [om2Den]; linear_combination h1 - h2
      exact hN2 (neg_eq_zero.mp hdiff)
    have hp_om3_ne : p_om3 ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval w04Star) h0
      rw [Polynomial.eval_zero, hp_om3_ev] at h1; exact hom3v h1
    -- `H` vanishes for all `t` with `p_om2.eval t ≠ 0` and `p_om3.eval t ≠ 0`, so `H = 0`!
    have hH0 : H = 0 := by
      by_contra hHne
      let bad := H.roots.toFinset ∪ p_om2.roots.toFinset ∪ p_om3.roots.toFinset
      obtain ⟨t, ht⟩ := bad.finite_toSet.exists_notMem
      simp only [bad, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset,
        Polynomial.mem_roots hHne, Polynomial.mem_roots hp_om2_ne, Polynomial.mem_roots hp_om3_ne,
        Polynomial.IsRoot, not_or] at ht
      obtain ⟨⟨hHt, h2t⟩, h3t⟩ := ht
      rw [hp_om2_ev] at h2t; rw [hp_om3_ev] at h3t
      let wt : Fin 10 → K := ![w01, w02, w03, t, w12, w13, w14, w23, w24, w34]
      have hom0_wt : eval (wLow0 wt) omega6Poly = 0 := eval_om0_eq_zero_of_div w01 w02 w03 t w12 w13 w14 w24 w34 hD0
      have hwLow4_eq : wLow4 wt = wLow4 wStar := by ext i; fin_cases i <;> rfl
      have hvan_t := hvan wt rfl rfl rfl rfl hom0_wt h2t h3t (hwLow4_eq ▸ hom4v)
      have hF0_t : eval ![-eval (wLow2 wt) B₂ / (α₂ * eval (wLow2 wt) omega6Poly),
          -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly), c_g4] F0 = 0 := by
        have hv : ![-eval (wLow2 wt) B₂ / (α₂ * eval (wLow2 wt) omega6Poly),
            -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly), c_g4] =
            ![-eval (wLow2 wt) B₂ / (α₂ * eval (wLow2 wt) omega6Poly),
              -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly),
              -eval (wLow4 wt) B₄ / (α₄ * eval (wLow4 wt) omega6Poly)] := by
          ext j; fin_cases j <;> simp [c_g4, hwLow4_eq]
        rw [hv]; exact hvan_t
      have hHt0 : H.eval t = 0 := by
        have ha2 : α₂ * eval (wLow2 wt) omega6Poly ≠ 0 := mul_ne_zero hα₂ h2t
        have ha3 : α₃ * eval (wLow3 wt) omega6Poly ≠ 0 := mul_ne_zero hα₃ h3t
        have hmul : H.eval t = (α₂ * eval (wLow2 wt) omega6Poly) ^ k₂ *
            (α₃ * eval (wLow3 wt) omega6Poly) ^ d *
            eval ![-eval (wLow2 wt) B₂ / (α₂ * eval (wLow2 wt) omega6Poly),
              -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly), c_g4] F0 := by
          dsimp only [H]
          rw [Polynomial.eval_finsetSum]
          conv_rhs => rw [F0.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0_le : m 0 ≤ k₂ := monomial_le_degreeOf 0 hm
          have hm1_le : m 1 ≤ d := by have := hF0_hom m hm; omega
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
            Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_neg,
            Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
            hp_B2_ev, hp_om2_ev, hp_B3_ev, hp_om3_ev]
          rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
          rw [Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one])]
          simp only [Fin.prod_univ_three, map_pow, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [div_pow, div_pow]
          have hpow2 : (α₂ * eval (wLow2 wt) omega6Poly) ^ k₂ =
              (α₂ * eval (wLow2 wt) omega6Poly) ^ m 0 * (α₂ * eval (wLow2 wt) omega6Poly) ^ (k₂ - m 0) := by
            rw [← pow_add, Nat.add_sub_cancel' hm0_le]
          have hpow3 : (α₃ * eval (wLow3 wt) omega6Poly) ^ d =
              (α₃ * eval (wLow3 wt) omega6Poly) ^ m 1 * (α₃ * eval (wLow3 wt) omega6Poly) ^ (d - m 1) := by
            rw [← pow_add, Nat.add_sub_cancel' hm1_le]
          rw [hpow2, hpow3]
          have hc2 := mul_div_cancel₀ ((-eval (wLow2 wt) B₂) ^ m 0) (pow_ne_zero (m 0) ha2)
          have hc3 := mul_div_cancel₀ ((-eval (wLow3 wt) B₃) ^ m 1) (pow_ne_zero (m 1) ha3)
          calc _ = F0.coeff m * c_g4 ^ m 2 *
                ((α₂ * eval (wLow2 wt) omega6Poly) ^ m 0 * ((-eval (wLow2 wt) B₂) ^ m 0 / (α₂ * eval (wLow2 wt) omega6Poly) ^ m 0)) *
                ((α₃ * eval (wLow3 wt) omega6Poly) ^ m 1 * ((-eval (wLow3 wt) B₃) ^ m 1 / (α₃ * eval (wLow3 wt) omega6Poly) ^ m 1)) *
                (α₂ * eval (wLow2 wt) omega6Poly) ^ (k₂ - m 0) * (α₃ * eval (wLow3 wt) omega6Poly) ^ (d - m 1) := by
                rw [hc2, hc3]; ring
            _ = _ := by ring
        rw [hmul, hF0_t, mul_zero]
      exact hHt hHt0
    -- Evaluate `H = 0` at `t = w04Star` (where `p_om2.eval w04Star = 0`)!
    have hHstar := congrArg (Polynomial.eval w04Star) hH0
    rw [Polynomial.eval_zero] at hHstar
    have hom2_star : p_om2.eval w04Star = 0 := by
      rw [hp_om2_ev]; exact eval_om2_eq_zero_of_div w01 w02 w03 w12 w13 w14 w23 w24 w34 hN2
    have hB2_star : p_B2.eval w04Star = eval (wLow2 wStar) B₂ := hp_B2_ev w04Star
    have hB3_star : p_B3.eval w04Star = eval (wLow3 wStar) B₃ := hp_B3_ev w04Star
    have hom3_star : p_om3.eval w04Star = eval (wLow3 wStar) omega6Poly := hp_om3_ev w04Star
    have ha3 : α₃ * eval (wLow3 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₃ hom3v
    have hHstar_eq : H.eval w04Star =
        (-eval (wLow2 wStar) B₂) ^ k₂ * (α₃ * eval (wLow3 wStar) omega6Poly) ^ d *
        eval ![0, -eval (wLow3 wStar) B₃ / (α₃ * eval (wLow3 wStar) omega6Poly), c_g4] C_lead := by
      dsimp only [H, C_lead]
      rw [Polynomial.eval_finsetSum, map_sum, Finset.mul_sum]
      have hsplit := (Finset.sum_filter_add_sum_filter_not F0.support (fun m ↦ m 0 = k₂)
        (fun m ↦ (Polynomial.C (F0.coeff m * c_g4 ^ m 2) *
          ((-p_B2) ^ m 0 * (Polynomial.C α₂ * p_om2) ^ (k₂ - m 0)) *
          ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (d - m 1))).eval w04Star)).symm
      rw [hsplit]
      have hnot_zero : ∑ m ∈ F0.support.filter (fun m ↦ ¬ m 0 = k₂),
          (Polynomial.C (F0.coeff m * c_g4 ^ m 2) *
            ((-p_B2) ^ m 0 * (Polynomial.C α₂ * p_om2) ^ (k₂ - m 0)) *
            ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (d - m 1))).eval w04Star = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmS := (Finset.mem_filter.mp hm).1
        have hne := (Finset.mem_filter.mp hm).2
        have hle : m 0 ≤ k₂ := monomial_le_degreeOf 0 hmS
        have hpos : k₂ - m 0 ≠ 0 := by omega
        simp [hom2_star, zero_pow hpos]
      rw [hnot_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmS := (Finset.mem_filter.mp hm).1
      have hmk : m 0 = k₂ := (Finset.mem_filter.mp hm).2
      have hm1_le : m 1 ≤ d := by have := hF0_hom m hmS; omega
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        hB2_star, hB3_star, hom3_star, hmk, Nat.sub_self, pow_zero, mul_one]
      rw [eval_monomial, Finsupp.prod]
      rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
      simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      norm_num
      rw [div_pow]
      have hpow3 : (α₃ * eval (wLow3 wStar) omega6Poly) ^ d =
          (α₃ * eval (wLow3 wStar) omega6Poly) ^ m 1 * (α₃ * eval (wLow3 wStar) omega6Poly) ^ (d - m 1) := by
        rw [← pow_add, Nat.add_sub_cancel' hm1_le]
      rw [hpow3]
      have hc3 := mul_div_cancel₀ ((-eval (wLow3 wStar) B₃) ^ m 1) (pow_ne_zero (m 1) ha3)
      calc _ = F0.coeff m * c_g4 ^ m 2 * (-eval (wLow2 wStar) B₂) ^ k₂ *
            ((α₃ * eval (wLow3 wStar) omega6Poly) ^ m 1 * ((-eval (wLow3 wStar) B₃) ^ m 1 / (α₃ * eval (wLow3 wStar) omega6Poly) ^ m 1)) *
            (α₃ * eval (wLow3 wStar) omega6Poly) ^ (d - m 1) := by rw [hc3]; ring
        _ = _ := by ring
    rw [hHstar_eq] at hHstar
    have hB2_pow : (-eval (wLow2 wStar) B₂) ^ k₂ ≠ 0 :=
      pow_ne_zero k₂ (neg_ne_zero.mpr hB2v)
    exact (mul_eq_zero.mp hHstar).resolve_left (mul_ne_zero hB2_pow (pow_ne_zero d ha3))
  -- Now `C_lead` is homogeneous of degree `d' = d - k₂` in `(X 1, X 2)` and nonzero!
  -- Apply `mvPoly_eq_C_mul_of_homog_rel` to `(N, D)` in `MvPolynomial (Fin 4) K` (`w02, w03, w24, w34`)!
  let d' : ℕ := d - k₂
  let aC : ℕ → K := fun r ↦ C_lead.coeff (Finsupp.single 1 (d' - r) + Finsupp.single 2 r)
  have haC_ne : ∃ r ≤ d', aC r ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hC_ne
    have hm_mem : ∃ m₀ ∈ F0.support, m₀ 0 = k₂ ∧ m = Finsupp.single 1 (m₀ 1) + Finsupp.single 2 (m₀ 2) := by
      have hc := Finsupp.mem_support_iff.mp hm
      dsimp only [C_lead] at hc; rw [coeff_sum] at hc
      obtain ⟨m₀, hm₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [coeff_monomial] at hne
      have heq : Finsupp.single (1 : Fin 3) (m₀ 1) + Finsupp.single 2 (m₀ 2) = m := by
        by_contra h; simp [h] at hne
      exact ⟨m₀, (Finset.mem_filter.mp hm₀).1, (Finset.mem_filter.mp hm₀).2, heq.symm⟩
    obtain ⟨m₀, hm₀, hm₀k, rfl⟩ := hm_mem
    have hdeg := hF0_hom m₀ hm₀
    have hle : m₀ 2 ≤ d' := by omega
    have heq1 : d' - m₀ 2 = m₀ 1 := by omega
    refine ⟨m₀ 2, hle, ?_⟩
    dsimp only [aC]; rw [heq1]
    exact Finsupp.mem_support_iff.mp hm
  -- Build the 4-variable polynomials `N, D ∈ MvPolynomial (Fin 4) K` (`X 0=w02, X 1=w03, X 2=w24, X 3=w34`)
  -- representing `g₄` and `g₃` cleared on `V(om0) ∩ V(om2)`!
  let pOm0d : MvPolynomial (Fin 4) K :=
    C (w12 * w14) - C w12 * X 3 - C (w13 * w14) + C w13 * X 2 - C w14 * X 2 + C w14 * X 3
  let pOm0n : MvPolynomial (Fin 4) K :=
    C (w12 * w13) * X 2 - C (w12 * w13) * X 3 + C (w12 * w14) * X 3 - C w12 * X 2 * X 3 -
    C (w13 * w14) * X 2 + C w13 * X 2 * X 3
  let pOm2d : MvPolynomial (Fin 4) K :=
    C (w01 * w13) - C w01 * X 3 - C w13 * X 1 + C w14 * X 1 - C (w13 * w14) + C w13 * X 3
  let pOm2n : MvPolynomial (Fin 4) K :=
    C (w01 * w14) * X 1 - C w01 * X 1 * X 3 + C (w01 * w13) * X 3 - C (w01 * w14) * X 3 -
    C (w13 * w14) * X 1 + C w14 * X 1 * X 3
  let N4 : MvPolynomial (Fin 4) K :=
    C (-α₃ * (w01 - w14)) *
      (pOm0n * aeval ![0, C w13, C w12, X 1, X 0, C w01] (pderiv 0 B₄) +
       pOm0d * aeval ![0, C w13, C w12, X 1, X 0, C w01] (evalZeroVar 0 B₄))
  let D4 : MvPolynomial (Fin 4) K :=
    C (-α₄ * (w12 - w13)) *
      (pOm2n * aeval ![X 2, C w14, C w12, 0, X 0, C w01] (pderiv 3 B₃) +
       pOm2d * aeval ![X 2, C w14, C w12, 0, X 0, C w01] (evalZeroVar 3 B₃))
  have hev_pOm0d (x : Fin 4 → K) : eval x pOm0d = om0Den w01 w12 w13 w14 (x 2) (x 3) := by
    simp [pOm0d, om0Den]
  have hev_pOm0n (x : Fin 4 → K) : eval x pOm0n = om0Num w01 w12 w13 w14 (x 2) (x 3) := by
    simp [pOm0n, om0Num]
  have hev_pOm2d (x : Fin 4 → K) : eval x pOm2d = om2Den w01 (x 1) w13 w14 (x 3) := by
    simp [pOm2d, om2Den]; ring
  have hev_pOm2n (x : Fin 4 → K) : eval x pOm2n = om2Num w01 (x 1) w13 w14 (x 3) := by
    simp [pOm2n, om2Num]; ring
  have hev_N4 (x : Fin 4 → K) : eval x N4 =
      -α₃ * (w01 - w14) *
        (om0Num w01 w12 w13 w14 (x 2) (x 3) * eval ![0, w13, w12, x 1, x 0, w01] (pderiv 0 B₄) +
         om0Den w01 w12 w13 w14 (x 2) (x 3) * eval ![0, w13, w12, x 1, x 0, w01] (evalZeroVar 0 B₄)) := by
    dsimp only [N4]
    rw [map_mul, eval_C, map_add, map_mul, map_mul, hev_pOm0n, hev_pOm0d, eval_aeval_eq, eval_aeval_eq]
    congr 1; congr 1
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hev_D4 (x : Fin 4 → K) : eval x D4 =
      -α₄ * (w12 - w13) *
        (om2Num w01 (x 1) w13 w14 (x 3) * eval ![x 2, w14, w12, 0, x 0, w01] (pderiv 3 B₃) +
         om2Den w01 (x 1) w13 w14 (x 3) * eval ![x 2, w14, w12, 0, x 0, w01] (evalZeroVar 3 B₃)) := by
    dsimp only [D4]
    rw [map_mul, eval_C, map_add, map_mul, map_mul, hev_pOm2n, hev_pOm2d, eval_aeval_eq, eval_aeval_eq]
    congr 1; congr 1
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  -- Prove `D4 ≠ 0` directly from `hB3_ne`!
  have hD4_ne : D4 ≠ 0 := by
    intro h0
    obtain ⟨w02, w03, w24, w34, hN2, hB3v⟩ := hB3_ne
    have h1 := congrArg (MvPolynomial.eval ![w02, w03, w24, w34]) h0
    rw [map_zero, hev_D4] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h1
    have hbe := congrArg (MvPolynomial.eval ![w24, w14, w12,
      om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01])
      (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 3))
    rw [map_add, map_mul, eval_X] at hbe
    have hp_eq (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
        eval ![w24, w14, w12, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01] Q =
        eval ![w24, w14, w12, 0, w02, w01] Q :=
      eval_congr_vars fun i hi ↦ by fin_cases i <;> simp_all
    rw [hp_eq _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 3)),
      hp_eq _ (notMem_vars_evalZeroVar 3 B₃)] at hbe
    have hclr : om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
        om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃) =
        om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12,
          om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01] B₃ := by
      have h3 : (![w24, w14, w12, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01] : Fin 6 → K) 3 =
          om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34 := rfl
      rw [h3] at hbe; rw [hbe]; field_simp [hN2]
    change -α₄ * (w12 - w13) * (om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
        om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃)) = 0 at h1
    rw [hclr] at h1
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα₄) (sub_ne_zero.mpr h1213))
      (mul_ne_zero hN2 hB3v) (by linear_combination h1)
  -- Now prove `∑ r ≤ d', C (aC r) * N4 ^ r * D4 ^ (d' - r) = 0` via Zariski-open evaluation!
  · let pB2_4 : MvPolynomial (Fin 4) K :=
      pOm2n * aeval ![X 3, C w14, C w13, 0, X 1, C w01] (pderiv 3 B₂) +
      pOm2d * aeval ![X 3, C w14, C w13, 0, X 1, C w01] (evalZeroVar 3 B₂)
    let pOm3_4 : MvPolynomial (Fin 4) K :=
      pOm2n * aeval ![X 2, C w14, C w12, 0, X 0, C w01] (pderiv 3 (omega6Poly (K := K))) +
      pOm2d * aeval ![X 2, C w14, C w12, 0, X 0, C w01] (evalZeroVar 3 (omega6Poly (K := K)))
    let pOm4_4 : MvPolynomial (Fin 4) K :=
      pOm0n * aeval ![0, C w13, C w12, X 1, X 0, C w01] (pderiv 0 (omega6Poly (K := K))) +
      pOm0d * aeval ![0, C w13, C w12, X 1, X 0, C w01] (evalZeroVar 0 (omega6Poly (K := K)))
    let G4 : MvPolynomial (Fin 4) K := pOm0d * pOm2d * pB2_4 * pOm3_4 * pOm4_4
    have hG4_ne : G4 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · intro h0
        have := congrArg (MvPolynomial.eval ![0, 0, w14 + 1, w14]) h0
        rw [map_zero, hev_pOm0d] at this
        change om0Den w01 w12 w13 w14 (w14 + 1) w14 = 0 at this
        dsimp only [om0Den] at this
        have hfac : (w13 - w14) * ((w14 + 1) - w14) = 0 := by linear_combination this
        exact h1314 (sub_eq_zero.mp (by linear_combination hfac))
      · obtain ⟨w03, w34, hN2, _⟩ := hB2_ne
        intro h0
        have := congrArg (MvPolynomial.eval ![0, w03, 0, w34]) h0
        rw [map_zero, hev_pOm2d] at this; exact hN2 this
      · obtain ⟨w03, w34, hN2, hB2v⟩ := hB2_ne
        intro h0
        have := congrArg (MvPolynomial.eval ![0, w03, 0, w34]) h0
        rw [map_zero] at this
        have hB2_eq : eval ![0, w03, 0, w34] pB2_4 =
            om2Den w01 w03 w13 w14 w34 *
            eval ![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] B₂ := by
          have hbe := congrArg (MvPolynomial.eval ![w34, w14, w13,
            om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01])
            (eq_X_mul_pderiv_add_evalZeroVar (hB₂MA 3))
          rw [map_add, map_mul, eval_X] at hbe
          have hp_eq (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
              eval ![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] Q =
              eval ![w34, w14, w13, 0, w03, w01] Q :=
            eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
          rw [hp_eq _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂MA 3)),
            hp_eq _ (notMem_vars_evalZeroVar 3 B₂)] at hbe
          have h3 : (![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] : Fin 6 → K) 3 =
              om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34 := rfl
          rw [h3] at hbe
          rw [hbe]; dsimp only [pB2_4]
          rw [map_add, map_mul, map_mul, hev_pOm2n, hev_pOm2d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval ![0, w03, 0, w34] (![X 3, C w14, C w13, 0, X 1, C w01] i)) (pderiv 3 B₂) =
              eval ![w34, w14, w13, 0, w03, w01] (pderiv 3 B₂) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval ![0, w03, 0, w34] (![X 3, C w14, C w13, 0, X 1, C w01] i)) (evalZeroVar 3 B₂) =
              eval ![w34, w14, w13, 0, w03, w01] (evalZeroVar 3 B₂) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2]
          change om2Num w01 w03 w13 w14 w34 * _ + om2Den w01 w03 w13 w14 w34 * _ = _
          have hmul := mul_div_cancel₀ (om2Num w01 w03 w13 w14 w34) hN2
          calc _ = (om2Den w01 w03 w13 w14 w34 * (om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34)) *
                eval ![w34, w14, w13, 0, w03, w01] (pderiv 3 B₂) +
                om2Den w01 w03 w13 w14 w34 * eval ![w34, w14, w13, 0, w03, w01] (evalZeroVar 3 B₂) := by rw [hmul]
            _ = _ := by ring
        rw [hB2_eq] at this; exact mul_ne_zero hN2 hB2v this
      · intro h0
        have h1 := congrArg (MvPolynomial.eval ![w12 + 1, w01 + 1, w14 + 1, w14]) h0
        rw [map_zero] at h1
        have hN2 : om2Den w01 (w01 + 1) w13 w14 w14 ≠ 0 := by
          dsimp only [om2Den]; intro hz; apply h1314; linear_combination -hz
        have hw04 : om2Num w01 (w01 + 1) w13 w14 w14 = w14 * om2Den w01 (w01 + 1) w13 w14 w14 := by
          dsimp only [om2Num, om2Den]; ring
        have heq : eval ![w12 + 1, w01 + 1, w14 + 1, w14] pOm3_4 =
            om2Den w01 (w01 + 1) w13 w14 w14 *
            eval ![w14 + 1, w14, w12, w14, w12 + 1, w01] omega6Poly := by
          have hbe := congrArg (MvPolynomial.eval ![w14 + 1, w14, w12, w14, w12 + 1, w01])
            (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_omega6Poly_le_one 3))
          rw [map_add, map_mul, eval_X] at hbe
          have hp_eq (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
              eval ![w14 + 1, w14, w12, w14, w12 + 1, w01] Q = eval ![w14 + 1, w14, w12, 0, w12 + 1, w01] Q :=
            eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
          rw [hp_eq _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_omega6Poly_le_one 3)),
            hp_eq _ (notMem_vars_evalZeroVar 3 _)] at hbe
          have h3 : (![w14 + 1, w14, w12, w14, w12 + 1, w01] : Fin 6 → K) 3 = w14 := rfl
          rw [h3] at hbe
          rw [hbe]; dsimp only [pOm3_4]
          rw [map_add, map_mul, map_mul, hev_pOm2n, hev_pOm2d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval ![w12 + 1, w01 + 1, w14 + 1, w14] (![X 2, C w14, C w12, 0, X 0, C w01] i)) (pderiv 3 omega6Poly) =
              eval ![w14 + 1, w14, w12, 0, w12 + 1, w01] (pderiv 3 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval ![w12 + 1, w01 + 1, w14 + 1, w14] (![X 2, C w14, C w12, 0, X 0, C w01] i)) (evalZeroVar 3 omega6Poly) =
              eval ![w14 + 1, w14, w12, 0, w12 + 1, w01] (evalZeroVar 3 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2]
          change om2Num w01 (w01 + 1) w13 w14 w14 * _ + om2Den w01 (w01 + 1) w13 w14 w14 * _ = _
          rw [hw04]; ring
        rw [heq, eval_omega6Poly] at h1
        have hv : eval ![w14 + 1, w14, w12, w14, w12 + 1, w01] omega6Poly = -(w01 - w14) := by
          rw [eval_omega6Poly]; simp; ring
        rw [← eval_omega6Poly, hv] at h1
        exact mul_ne_zero hN2 (neg_ne_zero.mpr (sub_ne_zero.mpr h0114)) h1
      · intro h0
        have h1 := congrArg (MvPolynomial.eval ![w12 + 1, w01 + 1, w14 + 1, w14]) h0
        rw [map_zero] at h1
        have hD0 : om0Den w01 w12 w13 w14 (w14 + 1) w14 ≠ 0 := by
          dsimp only [om0Den]; intro hz; apply h1314; linear_combination hz
        have hw23 : om0Num w01 w12 w13 w14 (w14 + 1) w14 = w12 * om0Den w01 w12 w13 w14 (w14 + 1) w14 := by
          dsimp only [om0Num, om0Den]; ring
        have heq : eval ![w12 + 1, w01 + 1, w14 + 1, w14] pOm4_4 =
            om0Den w01 w12 w13 w14 (w14 + 1) w14 *
            eval ![w12, w13, w12, w01 + 1, w12 + 1, w01] omega6Poly := by
          have hbe := congrArg (MvPolynomial.eval ![w12, w13, w12, w01 + 1, w12 + 1, w01])
            (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_omega6Poly_le_one 0))
          rw [map_add, map_mul, eval_X] at hbe
          have hp_eq (Q : MvPolynomial (Fin 6) K) (hnot : (0 : Fin 6) ∉ Q.vars) :
              eval ![w12, w13, w12, w01 + 1, w12 + 1, w01] Q = eval ![0, w13, w12, w01 + 1, w12 + 1, w01] Q :=
            eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
          rw [hp_eq _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_omega6Poly_le_one 0)),
            hp_eq _ (notMem_vars_evalZeroVar 0 _)] at hbe
          have h0v : (![w12, w13, w12, w01 + 1, w12 + 1, w01] : Fin 6 → K) 0 = w12 := rfl
          rw [h0v] at hbe
          rw [hbe]; dsimp only [pOm4_4]
          rw [map_add, map_mul, map_mul, hev_pOm0n, hev_pOm0d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval ![w12 + 1, w01 + 1, w14 + 1, w14] (![0, C w13, C w12, X 1, X 0, C w01] i)) (pderiv 0 omega6Poly) =
              eval ![0, w13, w12, w01 + 1, w12 + 1, w01] (pderiv 0 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval ![w12 + 1, w01 + 1, w14 + 1, w14] (![0, C w13, C w12, X 1, X 0, C w01] i)) (evalZeroVar 0 omega6Poly) =
              eval ![0, w13, w12, w01 + 1, w12 + 1, w01] (evalZeroVar 0 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2]
          change om0Num w01 w12 w13 w14 (w14 + 1) w14 * _ + om0Den w01 w12 w13 w14 (w14 + 1) w14 * _ = _
          rw [hw23]; ring
        rw [heq] at h1
        have hv : eval ![w12, w13, w12, w01 + 1, w12 + 1, w01] omega6Poly = w12 - w13 := by
          rw [eval_omega6Poly]; simp; ring
        rw [hv] at h1
        exact mul_ne_zero hD0 (sub_ne_zero.mpr h1213) h1
    have hrel4 : ∑ r ∈ Finset.range (d' + 1), C (aC r) * N4 ^ r * D4 ^ (d' - r) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG4_ne fun x hx ↦ ?_
      simp only [G4, map_mul] at hx
      have hD0 : om0Den w01 w12 w13 w14 (x 2) (x 3) ≠ 0 := by
        rw [← hev_pOm0d x]; intro h0; exact hx (by simp [h0])
      have hN2 : om2Den w01 (x 1) w13 w14 (x 3) ≠ 0 := by
        rw [← hev_pOm2d x]; intro h0; exact hx (by simp [h0])
      let wStar : Fin 10 → K :=
        ![w01, x 0, x 1, om2Num w01 (x 1) w13 w14 (x 3) / om2Den w01 (x 1) w13 w14 (x 3),
          w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3),
          x 2, x 3]
      -- Helper: cleared multiaffine evaluation for slot 0 (`w23`) and slot 3 (`w04`):
      have hclear0 (Q : MvPolynomial (Fin 6) K) (hQ : Q.degreeOf 0 ≤ 1) :
          om0Num w01 w12 w13 w14 (x 2) (x 3) * eval ![0, w13, w12, x 1, x 0, w01] (pderiv 0 Q) +
          om0Den w01 w12 w13 w14 (x 2) (x 3) * eval ![0, w13, w12, x 1, x 0, w01] (evalZeroVar 0 Q) =
          om0Den w01 w12 w13 w14 (x 2) (x 3) * eval (wLow4 wStar) Q := by
        have hbe := congrArg (MvPolynomial.eval (wLow4 wStar)) (eq_X_mul_pderiv_add_evalZeroVar hQ)
        rw [map_add, map_mul, eval_X] at hbe
        have hp (R : MvPolynomial (Fin 6) K) (hnot : (0 : Fin 6) ∉ R.vars) :
            eval (wLow4 wStar) R = eval ![0, w13, w12, x 1, x 0, w01] R :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one hQ), hp _ (notMem_vars_evalZeroVar 0 Q)] at hbe
        have hw0 : wLow4 wStar 0 = om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3) := rfl
        rw [hw0] at hbe; rw [hbe]
        have hc := mul_div_cancel₀ (om0Num w01 w12 w13 w14 (x 2) (x 3)) hD0
        calc _ = (om0Den w01 w12 w13 w14 (x 2) (x 3) * (om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3))) *
              eval ![0, w13, w12, x 1, x 0, w01] (pderiv 0 Q) +
              om0Den w01 w12 w13 w14 (x 2) (x 3) * eval ![0, w13, w12, x 1, x 0, w01] (evalZeroVar 0 Q) := by rw [hc]
          _ = _ := by ring
      have hclear3_w3 (Q : MvPolynomial (Fin 6) K) (hQ : Q.degreeOf 3 ≤ 1) :
          om2Num w01 (x 1) w13 w14 (x 3) * eval ![x 2, w14, w12, 0, x 0, w01] (pderiv 3 Q) +
          om2Den w01 (x 1) w13 w14 (x 3) * eval ![x 2, w14, w12, 0, x 0, w01] (evalZeroVar 3 Q) =
          om2Den w01 (x 1) w13 w14 (x 3) * eval (wLow3 wStar) Q := by
        have hbe := congrArg (MvPolynomial.eval (wLow3 wStar)) (eq_X_mul_pderiv_add_evalZeroVar hQ)
        rw [map_add, map_mul, eval_X] at hbe
        have hp (R : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ R.vars) :
            eval (wLow3 wStar) R = eval ![x 2, w14, w12, 0, x 0, w01] R :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one hQ), hp _ (notMem_vars_evalZeroVar 3 Q)] at hbe
        have hw3 : wLow3 wStar 3 = om2Num w01 (x 1) w13 w14 (x 3) / om2Den w01 (x 1) w13 w14 (x 3) := rfl
        rw [hw3] at hbe; rw [hbe]
        have hc := mul_div_cancel₀ (om2Num w01 (x 1) w13 w14 (x 3)) hN2
        calc _ = (om2Den w01 (x 1) w13 w14 (x 3) * (om2Num w01 (x 1) w13 w14 (x 3) / om2Den w01 (x 1) w13 w14 (x 3))) *
              eval ![x 2, w14, w12, 0, x 0, w01] (pderiv 3 Q) +
              om2Den w01 (x 1) w13 w14 (x 3) * eval ![x 2, w14, w12, 0, x 0, w01] (evalZeroVar 3 Q) := by rw [hc]
          _ = _ := by ring
      have hclear3_w2 (Q : MvPolynomial (Fin 6) K) (hQ : Q.degreeOf 3 ≤ 1) :
          om2Num w01 (x 1) w13 w14 (x 3) * eval ![x 3, w14, w13, 0, x 1, w01] (pderiv 3 Q) +
          om2Den w01 (x 1) w13 w14 (x 3) * eval ![x 3, w14, w13, 0, x 1, w01] (evalZeroVar 3 Q) =
          om2Den w01 (x 1) w13 w14 (x 3) * eval (wLow2 wStar) Q := by
        have hbe := congrArg (MvPolynomial.eval (wLow2 wStar)) (eq_X_mul_pderiv_add_evalZeroVar hQ)
        rw [map_add, map_mul, eval_X] at hbe
        have hp (R : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ R.vars) :
            eval (wLow2 wStar) R = eval ![x 3, w14, w13, 0, x 1, w01] R :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one hQ), hp _ (notMem_vars_evalZeroVar 3 Q)] at hbe
        have hw3 : wLow2 wStar 3 = om2Num w01 (x 1) w13 w14 (x 3) / om2Den w01 (x 1) w13 w14 (x 3) := rfl
        rw [hw3] at hbe; rw [hbe]
        have hc := mul_div_cancel₀ (om2Num w01 (x 1) w13 w14 (x 3)) hN2
        calc _ = (om2Den w01 (x 1) w13 w14 (x 3) * (om2Num w01 (x 1) w13 w14 (x 3) / om2Den w01 (x 1) w13 w14 (x 3))) *
              eval ![x 3, w14, w13, 0, x 1, w01] (pderiv 3 Q) +
              om2Den w01 (x 1) w13 w14 (x 3) * eval ![x 3, w14, w13, 0, x 1, w01] (evalZeroVar 3 Q) := by rw [hc]
          _ = _ := by ring
      have hB2v : eval (wLow2 wStar) B₂ ≠ 0 := by
        intro h0; apply hx
        have hp2 : eval x pB2_4 = 0 := by
          dsimp only [pB2_4]
          rw [map_add, map_mul, map_mul, hev_pOm2n, hev_pOm2d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval x (![X 3, C w14, C w13, 0, X 1, C w01] i)) (pderiv 3 B₂) =
              eval ![x 3, w14, w13, 0, x 1, w01] (pderiv 3 B₂) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval x (![X 3, C w14, C w13, 0, X 1, C w01] i)) (evalZeroVar 3 B₂) =
              eval ![x 3, w14, w13, 0, x 1, w01] (evalZeroVar 3 B₂) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2, hclear3_w2 B₂ (hB₂MA 3), h0, mul_zero]
        simp [hp2]
      have hom3v : eval (wLow3 wStar) omega6Poly ≠ 0 := by
        intro h0; apply hx
        have hp3 : eval x pOm3_4 = 0 := by
          dsimp only [pOm3_4]
          rw [map_add, map_mul, map_mul, hev_pOm2n, hev_pOm2d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval x (![X 2, C w14, C w12, 0, X 0, C w01] i)) (pderiv 3 omega6Poly) =
              eval ![x 2, w14, w12, 0, x 0, w01] (pderiv 3 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval x (![X 2, C w14, C w12, 0, X 0, C w01] i)) (evalZeroVar 3 omega6Poly) =
              eval ![x 2, w14, w12, 0, x 0, w01] (evalZeroVar 3 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2, hclear3_w3 omega6Poly (degreeOf_omega6Poly_le_one 3), h0, mul_zero]
        simp [hp3]
      have hom4v : eval (wLow4 wStar) omega6Poly ≠ 0 := by
        intro h0; apply hx
        have hp4 : eval x pOm4_4 = 0 := by
          dsimp only [pOm4_4]
          rw [map_add, map_mul, map_mul, hev_pOm0n, hev_pOm0d, eval_aeval_eq, eval_aeval_eq]
          have hc1 : eval (fun i ↦ eval x (![0, C w13, C w12, X 1, X 0, C w01] i)) (pderiv 0 omega6Poly) =
              eval ![0, w13, w12, x 1, x 0, w01] (pderiv 0 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          have hc2 : eval (fun i ↦ eval x (![0, C w13, C w12, X 1, X 0, C w01] i)) (evalZeroVar 0 omega6Poly) =
              eval ![0, w13, w12, x 1, x 0, w01] (evalZeroVar 0 omega6Poly) :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc1, hc2, hclear0 omega6Poly (degreeOf_omega6Poly_le_one 0), h0, mul_zero]
        simp [hp4]
      have hC0 := hC_van (x 0) (x 1) (x 2) (x 3) hD0 hN2 hB2v hom3v hom4v
      -- Relate `eval x N4`, `eval x D4` to `g₄`, `g₃` via `om3_div_om4_on_om0_om2`!
      let g₃ := -eval (wLow3 wStar) B₃ / (α₃ * eval (wLow3 wStar) omega6Poly)
      let g₄ := -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)
      let sfac := α₃ * α₄ * eval (wLow3 wStar) omega6Poly * (w12 - w13) * om2Den w01 (x 1) w13 w14 (x 3)
      have hN4_eq : eval x N4 = sfac * g₄ := by
        rw [hev_N4, hclear0 B₄ (hB₄MA 0)]
        have hom_rel := om3_div_om4_on_om0_om2 w01 (x 0) (x 1) w12 w13 w14 (x 2) (x 3) hD0 hN2
        dsimp only at hom_rel
        dsimp only [sfac, g₄]
        have ha4 : α₄ * eval (wLow4 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₄ hom4v
        refine mul_left_cancel₀ ha4 ?_
        have hc := mul_div_cancel₀ (-eval (wLow4 wStar) B₄) ha4
        calc _ = -α₃ * α₄ * eval (wLow4 wStar) B₄ * (eval (wLow4 wStar) omega6Poly * ((w01 - w14) * om0Den w01 w12 w13 w14 (x 2) (x 3))) := by ring
          _ = -α₃ * α₄ * eval (wLow4 wStar) B₄ * (eval (wLow3 wStar) omega6Poly * ((w12 - w13) * om2Den w01 (x 1) w13 w14 (x 3))) := by rw [hom_rel]
          _ = α₃ * α₄ * eval (wLow3 wStar) omega6Poly * (w12 - w13) * om2Den w01 (x 1) w13 w14 (x 3) *
              ((α₄ * eval (wLow4 wStar) omega6Poly) * (-eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly))) := by rw [hc]; ring
          _ = _ := by ring
      have hD4_eq : eval x D4 = sfac * g₃ := by
        rw [hev_D4, hclear3_w3 B₃ (hB₃MA 3)]
        dsimp only [sfac, g₃]
        have ha3 : α₃ * eval (wLow3 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₃ hom3v
        have hc := mul_div_cancel₀ (-eval (wLow3 wStar) B₃) ha3
        calc _ = α₄ * (w12 - w13) * om2Den w01 (x 1) w13 w14 (x 3) *
              ((α₃ * eval (wLow3 wStar) omega6Poly) * (-eval (wLow3 wStar) B₃ / (α₃ * eval (wLow3 wStar) omega6Poly))) := by rw [hc]; ring
          _ = _ := by ring
      rw [map_sum]
      have hsum_eq : ∑ r ∈ Finset.range (d' + 1), MvPolynomial.eval x (C (aC r) * N4 ^ r * D4 ^ (d' - r)) =
          sfac ^ d' * eval ![0, g₃, g₄] C_lead := by
        have hC_sum : eval ![0, g₃, g₄] C_lead =
            ∑ r ∈ Finset.range (d' + 1), aC r * g₄ ^ r * g₃ ^ (d' - r) := by
          -- Group terms of `C_lead` by `r = m 2`!
          rw [C_lead.as_sum, map_sum]
          have hsub : C_lead.support ⊆ Finset.image (fun r ↦ Finsupp.single (1 : Fin 3) (d' - r) + Finsupp.single 2 r)
              (Finset.range (d' + 1)) := by
            intro m hm
            have hc := Finsupp.mem_support_iff.mp hm
            dsimp only [C_lead] at hc; rw [coeff_sum] at hc
            obtain ⟨m₀, hm₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
            rw [coeff_monomial] at hne
            have heq : Finsupp.single (1 : Fin 3) (m₀ 1) + Finsupp.single 2 (m₀ 2) = m := by
              by_contra h; simp [h] at hne
            have hm₀S := (Finset.mem_filter.mp hm₀).1
            have hm₀k := (Finset.mem_filter.mp hm₀).2
            have hdeg := hF0_hom m₀ hm₀S
            have hle : m₀ 2 ≤ d' := by omega
            have heq1 : d' - m₀ 2 = m₀ 1 := by omega
            exact Finset.mem_image.mpr ⟨m₀ 2, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by rw [heq1, heq]⟩
          rw [Finset.sum_subset hsub (fun m _ hnot ↦ by
            rw [Finsupp.notMem_support_iff.mp hnot, map_zero, map_zero]),
            Finset.sum_image (fun r₁ _ r₂ _ heq ↦ by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa using this)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
          simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, aC]
          norm_num; ring
        rw [hC_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hle : r ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [map_mul, map_mul, map_pow, map_pow, eval_C, hN4_eq, hD4_eq, mul_pow sfac g₄, mul_pow sfac g₃]
        calc aC r * (sfac ^ r * g₄ ^ r) * (sfac ^ (d' - r) * g₃ ^ (d' - r))
            = (sfac ^ r * sfac ^ (d' - r)) * (aC r * g₄ ^ r * g₃ ^ (d' - r)) := by ring
          _ = sfac ^ d' * (aC r * g₄ ^ r * g₃ ^ (d' - r)) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsum_eq, hC0, mul_zero]
    obtain ⟨c, hc⟩ := mvPoly_eq_C_mul_of_homog_rel hD4_ne haC_ne hrel4
    refine ⟨c * α₄ / α₃, fun w02 w03 w24 w34 ↦ ?_⟩
    have h1 := congrArg (MvPolynomial.eval ![w02, w03, w24, w34]) hc
    rw [hev_N4, map_mul, eval_C, hev_D4] at h1
    have h2 : (-α₃) * ((w01 - w14) *
        (om0Num w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (pderiv 0 B₄) +
         om0Den w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (evalZeroVar 0 B₄)) -
        (c * α₄ / α₃) * (w12 - w13) *
        (om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
         om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃))) = 0 := by
      have hmul : (-α₃) * (c * α₄ / α₃) = -(c * α₄) := by field_simp [hα₃]
      calc _ = (-α₃ * (w01 - w14) *
            (om0Num w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (pderiv 0 B₄) +
             om0Den w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (evalZeroVar 0 B₄))) -
            c * (-α₄ * (w12 - w13) *
            (om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
             om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃))) := by
              have : (-α₃) * (c * α₄ / α₃) = -(c * α₄) := hmul
              linear_combination -(this * ((w12 - w13) *
                (om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
                 om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃))))
        _ = 0 := sub_eq_zero.mpr h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hα₃))

set_option maxHeartbeats 1200000 in
private theorem om3_const_of_triple_vanish [Infinite K] {d : ℕ}
    {F0 : MvPolynomial (Fin 3) K} (hF0_ne : F0 ≠ 0)
    (hF0_hom : ∀ m ∈ F0.support, m 0 + m 1 + m 2 = d)
    {B₂ B₃ B₄ : MvPolynomial (Fin 6) K}
    (hB₃MA : ∀ i : Fin 6, B₃.degreeOf i ≤ 1)
    (hB₄MA : ∀ i : Fin 6, B₄.degreeOf i ≤ 1)
    {α₂ α₃ α₄ : K} (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0) (hα₄ : α₄ ≠ 0)
    (w01 w12 w13 w14 : K)
    (h0112 : w01 ≠ w12) (h1213 : w12 ≠ w13) (h1214 : w12 ≠ w14) (h1314 : w13 ≠ w14)
    (hB3_ne : ∃ w04 w24 : K, om3Den w01 w04 w12 w14 w24 ≠ 0 ∧
      eval ![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] B₃ ≠ 0)
    (hB2_ne : ∃ w03 w04 w34 : K, eval ![w34, w14, w13, w04, w03, w01] B₂ ≠ 0)
    (hvan : ∀ w : Fin 10 → K, w 0 = w01 → w 4 = w12 → w 5 = w13 → w 6 = w14 →
      eval (wLow0 w) omega6Poly = 0 →
      eval (wLow2 w) omega6Poly ≠ 0 →
      eval (wLow3 w) omega6Poly ≠ 0 →
      eval (wLow4 w) omega6Poly ≠ 0 →
      eval ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
             -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
             -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)] F0 = 0) :
    ∃ c₂₄ : K, ∀ w03 w04 w24 w34 : K,
      let om0d := om0Den w01 w12 w13 w14 w24 w34
      let om0n := om0Num w01 w12 w13 w14 w24 w34
      let om3d := om3Den w01 w04 w12 w14 w24
      let om3n := om3Num w01 w04 w12 w14 w24
      om3n * om0n * eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
      om3d * om0n * eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
      om3n * om0d * eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
      om3d * om0d * eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄)) =
      c₂₄ * (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
        eval ![w34, w14, w13, w04, w03, w01] B₂ := by
  classical
  let k₃ := F0.degreeOf 1
  let C_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ F0.support.filter (fun m ↦ m 1 = k₃),
      monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) (F0.coeff m)
  have hC_ne : C_lead ≠ 0 := by
    have hex_m : ∃ m₀ ∈ F0.support, m₀ 1 = k₃ := by
      have hdeg : F0.degreeOf 1 = (F0.support.sup fun m ↦ m 1) := degreeOf_eq_sup 1 F0
      obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup F0.support (MvPolynomial.support_nonempty.mpr hF0_ne) (fun m ↦ m 1)
      exact ⟨m₀, hm₀, by rw [← hmax, ← hdeg]⟩
    obtain ⟨m₀, hm₀, hm₀k⟩ := hex_m
    let m' : Fin 3 →₀ ℕ := Finsupp.single 0 (m₀ 0) + Finsupp.single 2 (m₀ 2)
    intro h0
    have hc0 := congrArg (fun g : MvPolynomial (Fin 3) K ↦ g.coeff m') h0
    rw [MvPolynomial.coeff_zero, coeff_sum] at hc0
    rw [Finset.sum_eq_single_of_mem m₀ (Finset.mem_filter.mpr ⟨hm₀, hm₀k⟩)] at hc0
    · rw [coeff_monomial, if_pos rfl] at hc0
      exact Finsupp.mem_support_iff.mp hm₀ hc0
    · intro m hm hne
      rw [coeff_monomial, if_neg]
      intro heq; apply hne
      ext i; fin_cases i
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq; simpa [m'] using this
      · exact (Finset.mem_filter.mp hm).2.trans hm₀k.symm
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa [m'] using this
  -- Show `eval ![g₂, 0, g₄] C_lead = 0` on `V(om0) ∩ V(om3)`:
  have hC_van (w03 w04 w24 w34 : K)
      (hD0 : om0Den w01 w12 w13 w14 w24 w34 ≠ 0)
      (hN3 : om3Den w01 w04 w12 w14 w24 ≠ 0)
      (hB3v : eval ![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] B₃ ≠ 0)
      (hom2v : eval (wLow2 ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]) omega6Poly ≠ 0)
      (hom4v : eval (wLow4 ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04,
        w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]) omega6Poly ≠ 0) :
      let wStar : Fin 10 → K :=
        ![w01, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w03, w04,
          w12, w13, w14, om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34]
      eval ![-eval (wLow2 wStar) B₂ / (α₂ * eval (wLow2 wStar) omega6Poly),
        0,
        -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)] C_lead = 0 := by
    intro wStar
    let w23 := om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34
    let w02Star := om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24
    let p_om3 : Polynomial K :=
      aeval ![Polynomial.C w24, Polynomial.C w14, Polynomial.C w12, Polynomial.C w04, Polynomial.X, Polynomial.C w01] (omega6Poly (K := K))
    let p_om4 : Polynomial K :=
      aeval ![Polynomial.C w23, Polynomial.C w13, Polynomial.C w12, Polynomial.C w03, Polynomial.X, Polynomial.C w01] (omega6Poly (K := K))
    let p_B3 : Polynomial K :=
      aeval ![Polynomial.C w24, Polynomial.C w14, Polynomial.C w12, Polynomial.C w04, Polynomial.X, Polynomial.C w01] B₃
    let p_B4 : Polynomial K :=
      aeval ![Polynomial.C w23, Polynomial.C w13, Polynomial.C w12, Polynomial.C w03, Polynomial.X, Polynomial.C w01] B₄
    let c_g2 : K := -eval (wLow2 wStar) B₂ / (α₂ * eval (wLow2 wStar) omega6Poly)
    let H : Polynomial K :=
      ∑ m ∈ F0.support,
        Polynomial.C (F0.coeff m * c_g2 ^ m 0) *
          ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (k₃ - m 1)) *
          ((-p_B4) ^ m 2 * (Polynomial.C α₄ * p_om4) ^ (d - m 2))
    have hev_p (Q : MvPolynomial (Fin 6) K) (v : Fin 6 → Polynomial K) (t : K) :
        (aeval v Q).eval t = eval (fun i ↦ (v i).eval t) Q := by
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih => simp [map_mul, Polynomial.eval_mul, ih]
    have hp_om3_ev (t : K) : p_om3.eval t = eval (wLow3 ![w01, t, w03, w04, w12, w13, w14, w23, w24, w34]) omega6Poly := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3]
    have hp_om4_ev (t : K) : p_om4.eval t = eval (wLow4 ![w01, t, w03, w04, w12, w13, w14, w23, w24, w34]) omega6Poly := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4]
    have hp_B3_ev (t : K) : p_B3.eval t = eval (wLow3 ![w01, t, w03, w04, w12, w13, w14, w23, w24, w34]) B₃ := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3]
    have hp_B4_ev (t : K) : p_B4.eval t = eval (wLow4 ![w01, t, w03, w04, w12, w13, w14, w23, w24, w34]) B₄ := by
      rw [hev_p]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4]
    have hp_om3_ne : p_om3 ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval (w02Star + 1)) h0
      rw [Polynomial.eval_zero, hp_om3_ev, eval_omega6Poly] at h1
      have h2 := eval_om3_eq_zero_of_div w01 w03 w04 w12 w13 w14 w23 w24 w34 hN3
      rw [eval_omega6Poly] at h2
      dsimp only [wLow3, w02Star] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h1 h2
      have hdiff : om3Den w01 w04 w12 w14 w24 = 0 := by
        dsimp only [om3Den]; linear_combination h1 - h2
      exact hN3 hdiff
    have hp_om4_ne : p_om4 ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval w02Star) h0
      rw [Polynomial.eval_zero, hp_om4_ev] at h1; exact hom4v h1
    have hH0 : H = 0 := by
      by_contra hHne
      let bad := H.roots.toFinset ∪ p_om3.roots.toFinset ∪ p_om4.roots.toFinset
      obtain ⟨t, ht⟩ := bad.finite_toSet.exists_notMem
      simp only [bad, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset,
        Polynomial.mem_roots hHne, Polynomial.mem_roots hp_om3_ne, Polynomial.mem_roots hp_om4_ne,
        Polynomial.IsRoot, not_or] at ht
      obtain ⟨⟨hHt, h3t⟩, h4t⟩ := ht
      rw [hp_om3_ev] at h3t; rw [hp_om4_ev] at h4t
      let wt : Fin 10 → K := ![w01, t, w03, w04, w12, w13, w14, w23, w24, w34]
      have hom0_wt : eval (wLow0 wt) omega6Poly = 0 := eval_om0_eq_zero_of_div w01 t w03 w04 w12 w13 w14 w24 w34 hD0
      have hwLow2_eq : wLow2 wt = wLow2 wStar := by ext i; fin_cases i <;> rfl
      have hvan_t := hvan wt rfl rfl rfl rfl hom0_wt (hwLow2_eq ▸ hom2v) h3t h4t
      have hF0_t : eval ![c_g2,
          -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly),
          -eval (wLow4 wt) B₄ / (α₄ * eval (wLow4 wt) omega6Poly)] F0 = 0 := by
        have hv : ![c_g2,
            -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly),
            -eval (wLow4 wt) B₄ / (α₄ * eval (wLow4 wt) omega6Poly)] =
            ![-eval (wLow2 wt) B₂ / (α₂ * eval (wLow2 wt) omega6Poly),
              -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly),
              -eval (wLow4 wt) B₄ / (α₄ * eval (wLow4 wt) omega6Poly)] := by
          ext j; fin_cases j <;> simp [c_g2, hwLow2_eq]
        rw [hv]; exact hvan_t
      have hHt0 : H.eval t = 0 := by
        have ha3 : α₃ * eval (wLow3 wt) omega6Poly ≠ 0 := mul_ne_zero hα₃ h3t
        have ha4 : α₄ * eval (wLow4 wt) omega6Poly ≠ 0 := mul_ne_zero hα₄ h4t
        have hmul : H.eval t = (α₃ * eval (wLow3 wt) omega6Poly) ^ k₃ *
            (α₄ * eval (wLow4 wt) omega6Poly) ^ d *
            eval ![c_g2,
              -eval (wLow3 wt) B₃ / (α₃ * eval (wLow3 wt) omega6Poly),
              -eval (wLow4 wt) B₄ / (α₄ * eval (wLow4 wt) omega6Poly)] F0 := by
          dsimp only [H]
          rw [Polynomial.eval_finsetSum]
          conv_rhs => rw [F0.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1_le : m 1 ≤ k₃ := monomial_le_degreeOf 1 hm
          have hm2_le : m 2 ≤ d := by have := hF0_hom m hm; omega
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
            Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_neg,
            Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
            hp_B3_ev, hp_om3_ev, hp_B4_ev, hp_om4_ev]
          rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
          rw [Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one])]
          simp only [Fin.prod_univ_three, map_pow, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [div_pow, div_pow]
          have hpow3 : (α₃ * eval (wLow3 wt) omega6Poly) ^ k₃ =
              (α₃ * eval (wLow3 wt) omega6Poly) ^ m 1 * (α₃ * eval (wLow3 wt) omega6Poly) ^ (k₃ - m 1) := by
            rw [← pow_add, Nat.add_sub_cancel' hm1_le]
          have hpow4 : (α₄ * eval (wLow4 wt) omega6Poly) ^ d =
              (α₄ * eval (wLow4 wt) omega6Poly) ^ m 2 * (α₄ * eval (wLow4 wt) omega6Poly) ^ (d - m 2) := by
            rw [← pow_add, Nat.add_sub_cancel' hm2_le]
          rw [hpow3, hpow4]
          have hc3 := mul_div_cancel₀ ((-eval (wLow3 wt) B₃) ^ m 1) (pow_ne_zero (m 1) ha3)
          have hc4 := mul_div_cancel₀ ((-eval (wLow4 wt) B₄) ^ m 2) (pow_ne_zero (m 2) ha4)
          calc _ = F0.coeff m * c_g2 ^ m 0 *
                ((α₃ * eval (wLow3 wt) omega6Poly) ^ m 1 * ((-eval (wLow3 wt) B₃) ^ m 1 / (α₃ * eval (wLow3 wt) omega6Poly) ^ m 1)) *
                ((α₄ * eval (wLow4 wt) omega6Poly) ^ m 2 * ((-eval (wLow4 wt) B₄) ^ m 2 / (α₄ * eval (wLow4 wt) omega6Poly) ^ m 2)) *
                (α₃ * eval (wLow3 wt) omega6Poly) ^ (k₃ - m 1) * (α₄ * eval (wLow4 wt) omega6Poly) ^ (d - m 2) := by
                rw [hc3, hc4]; ring
            _ = _ := by ring
        rw [hmul, hF0_t, mul_zero]
      exact hHt hHt0
    have hHstar := congrArg (Polynomial.eval w02Star) hH0
    rw [Polynomial.eval_zero] at hHstar
    have hom3_star : p_om3.eval w02Star = 0 := by
      rw [hp_om3_ev]; exact eval_om3_eq_zero_of_div w01 w03 w04 w12 w13 w14 w23 w24 w34 hN3
    have hB3_star : p_B3.eval w02Star = eval (wLow3 wStar) B₃ := hp_B3_ev w02Star
    have hB4_star : p_B4.eval w02Star = eval (wLow4 wStar) B₄ := hp_B4_ev w02Star
    have hom4_star : p_om4.eval w02Star = eval (wLow4 wStar) omega6Poly := hp_om4_ev w02Star
    have ha4 : α₄ * eval (wLow4 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₄ hom4v
    have hHstar_eq : H.eval w02Star =
        (-eval (wLow3 wStar) B₃) ^ k₃ * (α₄ * eval (wLow4 wStar) omega6Poly) ^ d *
        eval ![c_g2, 0, -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)] C_lead := by
      dsimp only [H, C_lead]
      rw [Polynomial.eval_finsetSum, map_sum, Finset.mul_sum]
      have hsplit := (Finset.sum_filter_add_sum_filter_not F0.support (fun m ↦ m 1 = k₃)
        (fun m ↦ (Polynomial.C (F0.coeff m * c_g2 ^ m 0) *
          ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (k₃ - m 1)) *
          ((-p_B4) ^ m 2 * (Polynomial.C α₄ * p_om4) ^ (d - m 2))).eval w02Star)).symm
      rw [hsplit]
      have hnot_zero : ∑ m ∈ F0.support.filter (fun m ↦ ¬ m 1 = k₃),
          (Polynomial.C (F0.coeff m * c_g2 ^ m 0) *
            ((-p_B3) ^ m 1 * (Polynomial.C α₃ * p_om3) ^ (k₃ - m 1)) *
            ((-p_B4) ^ m 2 * (Polynomial.C α₄ * p_om4) ^ (d - m 2))).eval w02Star = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmS := (Finset.mem_filter.mp hm).1
        have hne := (Finset.mem_filter.mp hm).2
        have hle : m 1 ≤ k₃ := monomial_le_degreeOf 1 hmS
        have hpos : k₃ - m 1 ≠ 0 := by omega
        simp [hom3_star, zero_pow hpos]
      rw [hnot_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmS := (Finset.mem_filter.mp hm).1
      have hmk : m 1 = k₃ := (Finset.mem_filter.mp hm).2
      have hm2_le : m 2 ≤ d := by have := hF0_hom m hmS; omega
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        hB3_star, hB4_star, hom4_star, hmk, Nat.sub_self, pow_zero, mul_one]
      rw [eval_monomial, Finsupp.prod]
      rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
      simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      norm_num
      rw [div_pow]
      have hpow4 : (α₄ * eval (wLow4 wStar) omega6Poly) ^ d =
          (α₄ * eval (wLow4 wStar) omega6Poly) ^ m 2 * (α₄ * eval (wLow4 wStar) omega6Poly) ^ (d - m 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hm2_le]
      rw [hpow4]
      have hc4 := mul_div_cancel₀ ((-eval (wLow4 wStar) B₄) ^ m 2) (pow_ne_zero (m 2) ha4)
      calc _ = F0.coeff m * c_g2 ^ m 0 * (-eval (wLow3 wStar) B₃) ^ k₃ *
            ((α₄ * eval (wLow4 wStar) omega6Poly) ^ m 2 * ((-eval (wLow4 wStar) B₄) ^ m 2 / (α₄ * eval (wLow4 wStar) omega6Poly) ^ m 2)) *
            (α₄ * eval (wLow4 wStar) omega6Poly) ^ (d - m 2) := by rw [hc4]; ring
        _ = _ := by ring
    rw [hHstar_eq] at hHstar
    have hB3_pow : (-eval (wLow3 wStar) B₃) ^ k₃ ≠ 0 :=
      pow_ne_zero k₃ (neg_ne_zero.mpr hB3v)
    exact (mul_eq_zero.mp hHstar).resolve_left (mul_ne_zero hB3_pow (pow_ne_zero d ha4))
  -- Apply `mvPoly_eq_C_mul_of_homog_rel` in `(w03, w04, w24, w34)` (`X 0..X 3`)!
  let d' : ℕ := d - k₃
  let aC : ℕ → K := fun r ↦ C_lead.coeff (Finsupp.single 0 (d' - r) + Finsupp.single 2 r)
  have haC_ne : ∃ r ≤ d', aC r ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hC_ne
    have hm_mem : ∃ m₀ ∈ F0.support, m₀ 1 = k₃ ∧ m = Finsupp.single 0 (m₀ 0) + Finsupp.single 2 (m₀ 2) := by
      have hc := Finsupp.mem_support_iff.mp hm
      dsimp only [C_lead] at hc; rw [coeff_sum] at hc
      obtain ⟨m₀, hm₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [coeff_monomial] at hne
      have heq : Finsupp.single (0 : Fin 3) (m₀ 0) + Finsupp.single 2 (m₀ 2) = m := by
        by_contra h; simp [h] at hne
      exact ⟨m₀, (Finset.mem_filter.mp hm₀).1, (Finset.mem_filter.mp hm₀).2, heq.symm⟩
    obtain ⟨m₀, hm₀, hm₀k, rfl⟩ := hm_mem
    have hdeg := hF0_hom m₀ hm₀
    have hle : m₀ 2 ≤ d' := by omega
    have heq0 : d' - m₀ 2 = m₀ 0 := by omega
    refine ⟨m₀ 2, hle, ?_⟩
    dsimp only [aC]; rw [heq0]
    exact Finsupp.mem_support_iff.mp hm
  let pOm0d : MvPolynomial (Fin 4) K :=
    C (w12 * w14) - C w12 * X 3 - C (w13 * w14) + C w13 * X 2 - C w14 * X 2 + C w14 * X 3
  let pOm0n : MvPolynomial (Fin 4) K :=
    C (w12 * w13) * X 2 - C (w12 * w13) * X 3 + C (w12 * w14) * X 3 - C w12 * X 2 * X 3 -
    C (w13 * w14) * X 2 + C w13 * X 2 * X 3
  let pOm3d : MvPolynomial (Fin 4) K :=
    C (w01 * w14) - C w01 * X 2 + C w12 * X 1 - C w14 * X 1 - C (w12 * w14) + C w14 * X 2
  let pOm3n : MvPolynomial (Fin 4) K :=
    C (w01 * w12) * X 1 - C w01 * X 1 * X 2 - C (w01 * w12) * X 2 + C (w01 * w14) * X 2 -
    C (w12 * w14) * X 1 + C w12 * X 1 * X 2
  let N4 : MvPolynomial (Fin 4) K :=
    C (-α₂) *
      (pOm3n * pOm0n * aeval ![0, C w13, C w12, X 0, 0, C w01] (pderiv 4 (pderiv 0 B₄)) +
       pOm3d * pOm0n * aeval ![0, C w13, C w12, X 0, 0, C w01] (evalZeroVar 4 (pderiv 0 B₄)) +
       pOm3n * pOm0d * aeval ![0, C w13, C w12, X 0, 0, C w01] (pderiv 4 (evalZeroVar 0 B₄)) +
       pOm3d * pOm0d * aeval ![0, C w13, C w12, X 0, 0, C w01] (evalZeroVar 4 (evalZeroVar 0 B₄)))
  let D4 : MvPolynomial (Fin 4) K :=
    C (α₄ * (w01 - w12) * (w12 - w13)) * (C w12 - X 2) * (C w14 - X 2) *
      aeval ![X 3, C w14, C w13, X 1, X 0, C w01] B₂
  have hev_pOm0d (x : Fin 4 → K) : eval x pOm0d = om0Den w01 w12 w13 w14 (x 2) (x 3) := by
    simp [pOm0d, om0Den]
  have hev_pOm0n (x : Fin 4 → K) : eval x pOm0n = om0Num w01 w12 w13 w14 (x 2) (x 3) := by
    simp [pOm0n, om0Num]
  have hev_pOm3d (x : Fin 4 → K) : eval x pOm3d = om3Den w01 (x 1) w12 w14 (x 2) := by
    simp [pOm3d, om3Den]; ring
  have hev_pOm3n (x : Fin 4 → K) : eval x pOm3n = om3Num w01 (x 1) w12 w14 (x 2) := by
    simp [pOm3n, om3Num]; ring
  have hev_N4 (x : Fin 4 → K) : eval x N4 =
      -α₂ * (om3Num w01 (x 1) w12 w14 (x 2) * om0Num w01 w12 w13 w14 (x 2) (x 3) *
               eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
             om3Den w01 (x 1) w12 w14 (x 2) * om0Num w01 w12 w13 w14 (x 2) (x 3) *
               eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
             om3Num w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
               eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
             om3Den w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
               eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄))) := by
    dsimp only [N4]
    simp only [map_mul, map_add, eval_C, hev_pOm3n, hev_pOm3d, hev_pOm0n, hev_pOm0d, eval_aeval_eq]
    congr 1; congr 1
    · congr 1
      · congr 1
        · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
        · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
      · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hev_D4 (x : Fin 4 → K) : eval x D4 =
      α₄ * (w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) *
        eval ![x 3, w14, w13, x 1, x 0, w01] B₂ := by
    dsimp only [D4]
    rw [map_mul, map_mul, map_mul, map_sub, map_sub, eval_C, eval_C, eval_C, eval_X, eval_aeval_eq]
    congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hD4_ne : D4 ≠ 0 := by
    intro h0
    obtain ⟨w03, w04, w34, hB2v⟩ := hB2_ne
    -- Pick `w24 ∉ {w12, w14}`:
    obtain ⟨w24, hw24⟩ := (({w12, w14} : Finset K).finite_toSet).exists_notMem
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hw24
    have h1 := congrArg (MvPolynomial.eval ![w03, w04, w24, w34]) h0
    rw [map_zero, hev_D4] at h1
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα₄ (sub_ne_zero.mpr h0112))
        (sub_ne_zero.mpr h1213)) (sub_ne_zero.mpr (Ne.symm hw24.1)))
        (sub_ne_zero.mpr (Ne.symm hw24.2))) hB2v h1
  -- Helper: double-cleared evaluation of multiaffine `Q` in slots `(0, 4)`:
  have hclear04 (Q : MvPolynomial (Fin 6) K) (hQ0 : Q.degreeOf 0 ≤ 1) (hQ4 : Q.degreeOf 4 ≤ 1)
      (x : Fin 4 → K) (hD0 : om0Den w01 w12 w13 w14 (x 2) (x 3) ≠ 0)
      (hN3 : om3Den w01 (x 1) w12 w14 (x 2) ≠ 0) :
      let wStar : Fin 10 → K :=
        ![w01, om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2), x 0, x 1,
          w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3),
          x 2, x 3]
      om3Num w01 (x 1) w12 w14 (x 2) * om0Num w01 w12 w13 w14 (x 2) (x 3) *
        eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (pderiv 0 Q)) +
      om3Den w01 (x 1) w12 w14 (x 2) * om0Num w01 w12 w13 w14 (x 2) (x 3) *
        eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (pderiv 0 Q)) +
      om3Num w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
        eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (evalZeroVar 0 Q)) +
      om3Den w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
        eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (evalZeroVar 0 Q)) =
      om3Den w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
        eval (wLow4 wStar) Q := by
    intro wStar
    have h0 := eq_X_mul_pderiv_add_evalZeroVar hQ0
    have hpd0_4 : (pderiv 0 Q).degreeOf 4 ≤ 1 := (degreeOf_pderiv_le' 0 4 Q).trans hQ4
    have hev0_4 : (evalZeroVar 0 Q).degreeOf 4 ≤ 1 := by
      have hs : evalZeroVar 0 Q = Q - X 0 * pderiv 0 Q := by linear_combination -h0
      rw [hs, sub_eq_add_neg]
      refine (degreeOf_add_le 4 _ _).trans (max_le hQ4 ?_)
      rw [degreeOf_neg]
      refine (degreeOf_mul_le 4 _ _).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne (by decide), zero_add]; exact hpd0_4
    have h4a := eq_X_mul_pderiv_add_evalZeroVar hpd0_4
    have h4b := eq_X_mul_pderiv_add_evalZeroVar hev0_4
    have hexp : Q = X 0 * (X 4 * pderiv 4 (pderiv 0 Q) + evalZeroVar 4 (pderiv 0 Q)) +
        (X 4 * pderiv 4 (evalZeroVar 0 Q) + evalZeroVar 4 (evalZeroVar 0 Q)) := by
      conv_lhs => rw [h0, h4a, h4b]
    have hbe := congrArg (MvPolynomial.eval (wLow4 wStar)) hexp
    simp only [map_add, map_mul, eval_X] at hbe
    have hnot04 (R : MvPolynomial (Fin 6) K) (h0n : (0 : Fin 6) ∉ R.vars) (h4n : (4 : Fin 6) ∉ R.vars) :
        eval (wLow4 wStar) R = eval ![0, w13, w12, x 0, 0, w01] R :=
      eval_congr_vars fun i hi ↦ by
        fin_cases i
        · exact absurd hi h0n
        · rfl
        · rfl
        · rfl
        · exact absurd hi h4n
        · rfl
    have hnot0_pd4 (R : MvPolynomial (Fin 6) K) (h0n : (0 : Fin 6) ∉ R.vars) : (0 : Fin 6) ∉ (pderiv 4 R).vars := by
      intro hm
      have hd0 : R.degreeOf 0 = 0 := Classical.byContradiction fun hne ↦ h0n (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hm
      have h2 := degreeOf_pderiv_le' (4 : Fin 6) 0 R
      omega
    have hnot0_ev4 (R : MvPolynomial (Fin 6) K) (hR4 : R.degreeOf 4 ≤ 1) (h0n : (0 : Fin 6) ∉ R.vars) :
        (0 : Fin 6) ∉ (evalZeroVar 4 R).vars := by
      intro hm
      have hd0 : R.degreeOf 0 = 0 := Classical.byContradiction fun hne ↦ h0n (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have hsub : evalZeroVar 4 R = R - X 4 * pderiv 4 R := by
        linear_combination -(eq_X_mul_pderiv_add_evalZeroVar hR4)
      have hle : (evalZeroVar 4 R).degreeOf 0 ≤ 0 := by
        rw [hsub, sub_eq_add_neg]
        refine (degreeOf_add_le 0 _ _).trans (max_le (le_of_eq hd0) ?_)
        rw [degreeOf_neg]
        refine (degreeOf_mul_le 0 _ _).trans ?_
        rw [MvPolynomial.degreeOf_X_of_ne (by decide), zero_add]
        exact (degreeOf_pderiv_le' 4 0 R).trans (le_of_eq hd0)
      exact mem_vars_iff_degreeOf_ne_zero.mp hm (by omega)
    rw [hnot04 _ (hnot0_pd4 _ (notMem_vars_pderiv_of_degreeOf_le_one hQ0)) (notMem_vars_pderiv_of_degreeOf_le_one hpd0_4),
      hnot04 _ (hnot0_ev4 _ hpd0_4 (notMem_vars_pderiv_of_degreeOf_le_one hQ0)) (notMem_vars_evalZeroVar 4 _),
      hnot04 _ (hnot0_pd4 _ (notMem_vars_evalZeroVar 0 Q)) (notMem_vars_pderiv_of_degreeOf_le_one hev0_4),
      hnot04 _ (hnot0_ev4 _ hev0_4 (notMem_vars_evalZeroVar 0 Q)) (notMem_vars_evalZeroVar 4 _)] at hbe
    have hw0 : wLow4 wStar 0 = om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3) := rfl
    have hw4 : wLow4 wStar 4 = om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2) := rfl
    rw [hw0, hw4] at hbe; rw [hbe]
    set d3 := om3Den w01 (x 1) w12 w14 (x 2)
    set n3 := om3Num w01 (x 1) w12 w14 (x 2)
    set d0 := om0Den w01 w12 w13 w14 (x 2) (x 3)
    set n0 := om0Num w01 w12 w13 w14 (x 2) (x 3)
    have h3c : d3 * (n3 / d3) = n3 := mul_div_cancel₀ n3 hN3
    have h0c : d0 * (n0 / d0) = n0 := mul_div_cancel₀ n0 hD0
    calc _ = (d3 * (n3 / d3)) * (d0 * (n0 / d0)) * eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (pderiv 0 Q)) +
          d3 * (d0 * (n0 / d0)) * eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (pderiv 0 Q)) +
          (d3 * (n3 / d3)) * d0 * eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (evalZeroVar 0 Q)) +
          d3 * d0 * eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (evalZeroVar 0 Q)) := by rw [h3c, h0c]
      _ = _ := by ring
  let pB3_4 : MvPolynomial (Fin 4) K :=
    pOm3n * aeval ![X 2, C w14, C w12, X 1, 0, C w01] (pderiv 4 B₃) +
    pOm3d * aeval ![X 2, C w14, C w12, X 1, 0, C w01] (evalZeroVar 4 B₃)
  let pOm2_4 : MvPolynomial (Fin 4) K :=
    aeval ![X 3, C w14, C w13, X 1, X 0, C w01] (omega6Poly (K := K))
  let pOm4_4 : MvPolynomial (Fin 4) K :=
    pOm3n * pOm0n * aeval ![0, C w13, C w12, X 0, 0, C w01] (pderiv 4 (pderiv 0 (omega6Poly (K := K)))) +
    pOm3d * pOm0n * aeval ![0, C w13, C w12, X 0, 0, C w01] (evalZeroVar 4 (pderiv 0 (omega6Poly (K := K)))) +
    pOm3n * pOm0d * aeval ![0, C w13, C w12, X 0, 0, C w01] (pderiv 4 (evalZeroVar 0 (omega6Poly (K := K)))) +
    pOm3d * pOm0d * aeval ![0, C w13, C w12, X 0, 0, C w01] (evalZeroVar 4 (evalZeroVar 0 (omega6Poly (K := K))))
  let G4 : MvPolynomial (Fin 4) K := pOm0d * pOm3d * pB3_4 * pOm2_4 * pOm4_4
  have hG4_ne : G4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · intro h0
      have := congrArg (MvPolynomial.eval ![0, 0, w12, w13 + 1]) h0
      rw [map_zero, hev_pOm0d] at this
      change om0Den w01 w12 w13 w14 w12 (w13 + 1) = 0 at this
      dsimp only [om0Den] at this
      have hfac : (w12 - w14) * (w13 - (w13 + 1)) = 0 := by linear_combination this
      exact h1214 (sub_eq_zero.mp (by linear_combination -hfac))
    · obtain ⟨w04, w24, hN3, _⟩ := hB3_ne
      intro h0
      have := congrArg (MvPolynomial.eval ![0, w04, w24, 0]) h0
      rw [map_zero, hev_pOm3d] at this; exact hN3 this
    · obtain ⟨w04, w24, hN3, hB3v⟩ := hB3_ne
      intro h0
      have := congrArg (MvPolynomial.eval ![0, w04, w24, 0]) h0
      rw [map_zero] at this
      have hB3_eq : eval ![0, w04, w24, 0] pB3_4 =
          om3Den w01 w04 w12 w14 w24 *
          eval ![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] B₃ := by
        have hbe := congrArg (MvPolynomial.eval ![w24, w14, w12, w04,
          om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01])
          (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 4))
        rw [map_add, map_mul, eval_X] at hbe
        have hp_eq (Q : MvPolynomial (Fin 6) K) (hnot : (4 : Fin 6) ∉ Q.vars) :
            eval ![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] Q =
            eval ![w24, w14, w12, w04, 0, w01] Q :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp_eq _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 4)),
          hp_eq _ (notMem_vars_evalZeroVar 4 B₃)] at hbe
        have h4 : (![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] : Fin 6 → K) 4 =
            om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24 := rfl
        rw [h4] at hbe
        rw [hbe]; dsimp only [pB3_4]
        rw [map_add, map_mul, map_mul, hev_pOm3n, hev_pOm3d, eval_aeval_eq, eval_aeval_eq]
        have hc1 : eval (fun i ↦ eval ![0, w04, w24, 0] (![X 2, C w14, C w12, X 1, 0, C w01] i)) (pderiv 4 B₃) =
            eval ![w24, w14, w12, w04, 0, w01] (pderiv 4 B₃) :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        have hc2 : eval (fun i ↦ eval ![0, w04, w24, 0] (![X 2, C w14, C w12, X 1, 0, C w01] i)) (evalZeroVar 4 B₃) =
            eval ![w24, w14, w12, w04, 0, w01] (evalZeroVar 4 B₃) :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [hc1, hc2]
        change om3Num w01 w04 w12 w14 w24 * _ + om3Den w01 w04 w12 w14 w24 * _ = _
        have hmul := mul_div_cancel₀ (om3Num w01 w04 w12 w14 w24) hN3
        calc _ = (om3Den w01 w04 w12 w14 w24 * (om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24)) *
              eval ![w24, w14, w12, w04, 0, w01] (pderiv 4 B₃) +
              om3Den w01 w04 w12 w14 w24 * eval ![w24, w14, w12, w04, 0, w01] (evalZeroVar 4 B₃) := by rw [hmul]
          _ = _ := by ring
      rw [hB3_eq] at this; exact mul_ne_zero hN3 hB3v this
    · -- `pOm2_4 ≠ 0`: evaluate at `w03 = w01 + 1, w04 = w14 + 1, w24 = 0, w34 = w14` ⇒ `w14 - w13 ≠ 0`!
      intro h0
      have h1 := congrArg (MvPolynomial.eval ![w01 + 1, w14 + 1, 0, w14]) h0
      rw [map_zero] at h1
      dsimp only [pOm2_4] at h1
      rw [eval_aeval_eq] at h1
      have heq : eval (fun i ↦ eval ![w01 + 1, w14 + 1, 0, w14] (![X 3, C w14, C w13, X 1, X 0, C w01] i)) omega6Poly =
          eval ![w14, w14, w13, w14 + 1, w01 + 1, w01] omega6Poly :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
      rw [heq, eval_omega6Poly] at h1
      have hv : eval ![w14, w14, w13, w14 + 1, w01 + 1, w01] omega6Poly = w13 - w14 := by
        rw [eval_omega6Poly]; simp; ring
      rw [← eval_omega6Poly, hv] at h1
      exact sub_ne_zero.mpr h1314 h1
    · -- `pOm4_4 ≠ 0`: pick `w03 = w01 + 1, w04 = w14 + 1, w24 = w14 + 1`? Wait: we need `w24 ∉ {w12, w14}` and `om0Den ≠ 0, om3Den ≠ 0`!
      -- Even simpler: pick `x` where `om0Den ≠ 0, om3Den ≠ 0, pOm2_4 ≠ 0, w24 ≠ w12, w24 ≠ w14` via Zariski-openness,
      -- then use `om4_on_om0_om3`!
      let Q4 : MvPolynomial (Fin 4) K := pOm0d * pOm3d * pOm2_4 * (C w12 - X 2) * (C w14 - X 2)
      have hQ4_ne : Q4 ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
        · intro h0
          have := congrArg (MvPolynomial.eval ![0, 0, w12, w13 + 1]) h0
          rw [map_zero, hev_pOm0d] at this
          change om0Den w01 w12 w13 w14 w12 (w13 + 1) = 0 at this
          dsimp only [om0Den] at this
          exact h1214 (sub_eq_zero.mp (by linear_combination -this))
        · obtain ⟨w04, w24, hN3, _⟩ := hB3_ne
          intro h0
          have := congrArg (MvPolynomial.eval ![0, w04, w24, 0]) h0
          rw [map_zero, hev_pOm3d] at this; exact hN3 this
        · intro h0
          have h1 := congrArg (MvPolynomial.eval ![w01 + 1, w14 + 1, 0, w14]) h0
          rw [map_zero] at h1; dsimp only [pOm2_4] at h1; rw [eval_aeval_eq] at h1
          have heq : eval (fun i ↦ eval ![w01 + 1, w14 + 1, 0, w14] (![X 3, C w14, C w13, X 1, X 0, C w01] i)) omega6Poly =
              eval ![w14, w14, w13, w14 + 1, w01 + 1, w01] omega6Poly :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [heq] at h1
          have hv : eval ![w14, w14, w13, w14 + 1, w01 + 1, w01] omega6Poly = w13 - w14 := by
            rw [eval_omega6Poly]; simp; ring
          rw [hv] at h1; exact sub_ne_zero.mpr h1314 h1
        · intro h0
          have := congrArg (MvPolynomial.eval ![0, 0, w12 + 1, 0]) h0
          simp at this
        · intro h0
          have := congrArg (MvPolynomial.eval ![0, 0, w14 + 1, 0]) h0
          simp at this
      have hexQ : ∃ x : Fin 4 → K, eval x Q4 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hQ4_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0)
          fun x _ ↦ hall x)
      obtain ⟨x, hx⟩ := hexQ
      simp only [Q4, map_mul, map_sub, eval_C, eval_X] at hx
      have hD0 : om0Den w01 w12 w13 w14 (x 2) (x 3) ≠ 0 := by
        rw [← hev_pOm0d x]; intro h0; exact hx (by simp [h0])
      have hN3 : om3Den w01 (x 1) w12 w14 (x 2) ≠ 0 := by
        rw [← hev_pOm3d x]; intro h0; exact hx (by simp [h0])
      have hom2v : eval ![x 3, w14, w13, x 1, x 0, w01] omega6Poly ≠ 0 := by
        intro h0; apply hx
        have hp2 : eval x pOm2_4 = 0 := by
          dsimp only [pOm2_4]; rw [eval_aeval_eq]
          have hc : eval (fun i ↦ eval x (![X 3, C w14, C w13, X 1, X 0, C w01] i)) omega6Poly =
              eval ![x 3, w14, w13, x 1, x 0, w01] omega6Poly :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rwa [hc]
        simp [hp2]
      have hx12 : w12 - x 2 ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have hx14 : w14 - x 2 ≠ 0 := fun h0 ↦ hx (by simp [h0])
      intro h0
      have h1 := congrArg (MvPolynomial.eval x) h0
      rw [map_zero] at h1
      have hp4_eq : eval x pOm4_4 =
          om3Den w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3) *
          eval (wLow4 ![w01, om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2), x 0, x 1,
            w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3),
            x 2, x 3]) omega6Poly := by
        rw [← hclear04 omega6Poly (degreeOf_omega6Poly_le_one 0) (degreeOf_omega6Poly_le_one 4) x hD0 hN3]
        dsimp only [pOm4_4]
        simp only [map_add, map_mul, hev_pOm3n, hev_pOm3d, hev_pOm0n, hev_pOm0d, eval_aeval_eq]
        congr 1; congr 1
        · congr 1
          · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
          · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
        · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
        · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
      rw [hp4_eq] at h1
      have hom4_id := om4_on_om0_om3 w01 (x 0) (x 1) w12 w13 w14 (x 2) (x 3) hD0 hN3
      dsimp only at hom4_id
      have hw2e : wLow2 ![w01, om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2), x 0, x 1,
          w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3), x 2, x 3] =
          ![x 3, w14, w13, x 1, x 0, w01] := by ext i; fin_cases i <;> rfl
      rw [hw2e] at hom4_id
      have h2 : -(w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) *
          eval ![x 3, w14, w13, x 1, x 0, w01] omega6Poly = 0 := by
        linear_combination -hom4_id + h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (sub_ne_zero.mpr h0112)) (sub_ne_zero.mpr h1213)) hx12) hx14) hom2v h2
  have hrel4 : ∑ r ∈ Finset.range (d' + 1), C (aC r) * N4 ^ r * D4 ^ (d' - r) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG4_ne fun x hx ↦ ?_
    simp only [G4, map_mul] at hx
    have hD0 : om0Den w01 w12 w13 w14 (x 2) (x 3) ≠ 0 := by
      rw [← hev_pOm0d x]; intro h0; exact hx (by simp [h0])
    have hN3 : om3Den w01 (x 1) w12 w14 (x 2) ≠ 0 := by
      rw [← hev_pOm3d x]; intro h0; exact hx (by simp [h0])
    let wStar : Fin 10 → K :=
      ![w01, om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2), x 0, x 1,
        w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) (x 3) / om0Den w01 w12 w13 w14 (x 2) (x 3),
        x 2, x 3]
    have hB3v : eval (wLow3 wStar) B₃ ≠ 0 := by
      intro h0; apply hx
      have hp3 : eval x pB3_4 = 0 := by
        have hbe := congrArg (MvPolynomial.eval (wLow3 wStar)) (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 4))
        rw [map_add, map_mul, eval_X] at hbe
        have hp (R : MvPolynomial (Fin 6) K) (hnot : (4 : Fin 6) ∉ R.vars) :
            eval (wLow3 wStar) R = eval ![x 2, w14, w12, x 1, 0, w01] R :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 4)), hp _ (notMem_vars_evalZeroVar 4 B₃)] at hbe
        have hw4 : wLow3 wStar 4 = om3Num w01 (x 1) w12 w14 (x 2) / om3Den w01 (x 1) w12 w14 (x 2) := rfl
        rw [hw4, h0] at hbe
        dsimp only [pB3_4]
        rw [map_add, map_mul, map_mul, hev_pOm3n, hev_pOm3d, eval_aeval_eq, eval_aeval_eq]
        have hc1 : eval (fun i ↦ eval x (![X 2, C w14, C w12, X 1, 0, C w01] i)) (pderiv 4 B₃) =
            eval ![x 2, w14, w12, x 1, 0, w01] (pderiv 4 B₃) :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        have hc2 : eval (fun i ↦ eval x (![X 2, C w14, C w12, X 1, 0, C w01] i)) (evalZeroVar 4 B₃) =
            eval ![x 2, w14, w12, x 1, 0, w01] (evalZeroVar 4 B₃) :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [hc1, hc2]
        have hm := congrArg (om3Den w01 (x 1) w12 w14 (x 2) * ·) hbe
        rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hN3] at hm
        exact hm.symm
      simp [hp3]
    have hom2v : eval (wLow2 wStar) omega6Poly ≠ 0 := by
      intro h0; apply hx
      have hp2 : eval x pOm2_4 = 0 := by
        dsimp only [pOm2_4]; rw [eval_aeval_eq]
        have hc : eval (fun i ↦ eval x (![X 3, C w14, C w13, X 1, X 0, C w01] i)) omega6Poly =
            eval (wLow2 wStar) omega6Poly :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [wLow2, wStar]
        rwa [hc]
      simp [hp2]
    have hom4v : eval (wLow4 wStar) omega6Poly ≠ 0 := by
      intro h0; apply hx
      have hp4 : eval x pOm4_4 = 0 := by
        have hc := hclear04 omega6Poly (degreeOf_omega6Poly_le_one 0) (degreeOf_omega6Poly_le_one 4) x hD0 hN3
        dsimp only [pOm4_4]
        simp only [map_add, map_mul, hev_pOm3n, hev_pOm3d, hev_pOm0n, hev_pOm0d, eval_aeval_eq]
        have he (Q : MvPolynomial (Fin 6) K) :
            eval (fun i ↦ eval x (![0, C w13, C w12, X 0, 0, C w01] i)) Q =
            eval ![0, w13, w12, x 0, 0, w01] Q :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [he, he, he, he, hc, h0, mul_zero]
      simp [hp4]
    have hC0 := hC_van (x 0) (x 1) (x 2) (x 3) hD0 hN3 hB3v hom2v hom4v
    let g₂ := -eval (wLow2 wStar) B₂ / (α₂ * eval (wLow2 wStar) omega6Poly)
    let g₄ := -eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly)
    let sfac := -α₂ * α₄ * eval (wLow2 wStar) omega6Poly *
      (w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2)
    have hN4_eq : eval x N4 = sfac * g₄ := by
      rw [hev_N4, hclear04 B₄ (hB₄MA 0) (hB₄MA 4) x hD0 hN3]
      have hom_rel := om4_on_om0_om3 w01 (x 0) (x 1) w12 w13 w14 (x 2) (x 3) hD0 hN3
      dsimp only at hom_rel
      dsimp only [sfac, g₄]
      have ha4 : α₄ * eval (wLow4 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₄ hom4v
      refine mul_left_cancel₀ ha4 ?_
      have hc := mul_div_cancel₀ (-eval (wLow4 wStar) B₄) ha4
      calc _ = -α₂ * α₄ * eval (wLow4 wStar) B₄ *
            (eval (wLow4 wStar) omega6Poly * (om3Den w01 (x 1) w12 w14 (x 2) * om0Den w01 w12 w13 w14 (x 2) (x 3))) := by ring
        _ = -α₂ * α₄ * eval (wLow4 wStar) B₄ *
            (-(w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) * eval (wLow2 wStar) omega6Poly) := by rw [hom_rel]
        _ = -α₂ * α₄ * eval (wLow2 wStar) omega6Poly * (w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) *
            ((α₄ * eval (wLow4 wStar) omega6Poly) * (-eval (wLow4 wStar) B₄ / (α₄ * eval (wLow4 wStar) omega6Poly))) := by rw [hc]; ring
        _ = _ := by ring
    have hD4_eq : eval x D4 = sfac * g₂ := by
      rw [hev_D4]
      dsimp only [sfac, g₂]
      have ha2 : α₂ * eval (wLow2 wStar) omega6Poly ≠ 0 := mul_ne_zero hα₂ hom2v
      have hw2eq : wLow2 wStar = ![x 3, w14, w13, x 1, x 0, w01] := by ext i; fin_cases i <;> rfl
      have hc := mul_div_cancel₀ (-eval (wLow2 wStar) B₂) ha2
      calc _ = -α₄ * (w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) * (-eval (wLow2 wStar) B₂) := by rw [hw2eq]; ring
        _ = -α₄ * (w01 - w12) * (w12 - w13) * (w12 - x 2) * (w14 - x 2) *
            ((α₂ * eval (wLow2 wStar) omega6Poly) * (-eval (wLow2 wStar) B₂ / (α₂ * eval (wLow2 wStar) omega6Poly))) := by rw [hc]
        _ = _ := by ring
    rw [map_sum]
    have hsum_eq : ∑ r ∈ Finset.range (d' + 1), MvPolynomial.eval x (C (aC r) * N4 ^ r * D4 ^ (d' - r)) =
        sfac ^ d' * eval ![g₂, 0, g₄] C_lead := by
      have hC_sum : eval ![g₂, 0, g₄] C_lead =
          ∑ r ∈ Finset.range (d' + 1), aC r * g₄ ^ r * g₂ ^ (d' - r) := by
        rw [C_lead.as_sum, map_sum]
        have hsub : C_lead.support ⊆ Finset.image (fun r ↦ Finsupp.single (0 : Fin 3) (d' - r) + Finsupp.single 2 r)
            (Finset.range (d' + 1)) := by
          intro m hm
          have hc := Finsupp.mem_support_iff.mp hm
          dsimp only [C_lead] at hc; rw [coeff_sum] at hc
          obtain ⟨m₀, hm₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
          rw [coeff_monomial] at hne
          have heq : Finsupp.single (0 : Fin 3) (m₀ 0) + Finsupp.single 2 (m₀ 2) = m := by
            by_contra h; simp [h] at hne
          have hm₀S := (Finset.mem_filter.mp hm₀).1
          have hm₀k := (Finset.mem_filter.mp hm₀).2
          have hdeg := hF0_hom m₀ hm₀S
          have hle : m₀ 2 ≤ d' := by omega
          have heq0 : d' - m₀ 2 = m₀ 0 := by omega
          exact Finset.mem_image.mpr ⟨m₀ 2, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by rw [heq0, heq]⟩
        rw [Finset.sum_subset hsub (fun m _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, map_zero, map_zero]),
          Finset.sum_image (fun r₁ _ r₂ _ heq ↦ by
            have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa using this)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
        simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, aC]
        norm_num; ring
      rw [hC_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [map_mul, map_mul, map_pow, map_pow, eval_C, hN4_eq, hD4_eq, mul_pow sfac g₄, mul_pow sfac g₂]
      calc aC r * (sfac ^ r * g₄ ^ r) * (sfac ^ (d' - r) * g₂ ^ (d' - r))
          = (sfac ^ r * sfac ^ (d' - r)) * (aC r * g₄ ^ r * g₂ ^ (d' - r)) := by ring
        _ = sfac ^ d' * (aC r * g₄ ^ r * g₂ ^ (d' - r)) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsum_eq, hC0, mul_zero]
  obtain ⟨c, hc⟩ := mvPoly_eq_C_mul_of_homog_rel hD4_ne haC_ne hrel4
  refine ⟨-c * α₄ / α₂, fun w03 w04 w24 w34 ↦ ?_⟩
  have h1 := congrArg (MvPolynomial.eval ![w03, w04, w24, w34]) hc
  rw [hev_N4, map_mul, eval_C, hev_D4] at h1
  have h2 : (-α₂) * ((om3Num w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
      eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
    om3Den w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
      eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
    om3Num w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
      eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
    om3Den w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
      eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄))) -
    (-c * α₄ / α₂) * (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
      eval ![w34, w14, w13, w04, w03, w01] B₂) = 0 := by
    have hmul : (-α₂) * (-c * α₄ / α₂) = c * α₄ := by field_simp [hα₂]
    calc _ = (-α₂ * (om3Num w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
            eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
          om3Den w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
            eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
          om3Num w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
            eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
          om3Den w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
            eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄)))) -
          c * (α₄ * (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
            eval ![w34, w14, w13, w04, w03, w01] B₂) := by
            linear_combination -(hmul * ((w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
              eval ![w34, w14, w13, w04, w03, w01] B₂))
      _ = 0 := sub_eq_zero.mpr h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hα₂))

/-! ### Master `Ω₆` Triple-Pole Cancellation Theorem -/

set_option maxHeartbeats 800000 in
/-- **Master `Ω₆` Triple-Pole Cancellation Theorem (`omega6_triple_homog_kill`):**
Let `F : MvPolynomial (Fin 4 ⊕ Fin 3) K` be homogeneous of degree `d` in `Sum.inr` (`Z₂, Z₃, Z₄`)
with coefficients in `Sum.inl` (`w01, w12, w13, w14`). Let `B₂, B₃, B₄ : MvPolynomial (Fin 6) K`
be multiaffine polynomials NOT divisible by `omega6Poly`, and `α₂, α₃, α₄ : K` nonzero scalars.
If `F(w01, w12, w13, w14; -B₂(wLow2)/(α₂ om2), -B₃(wLow3)/(α₃ om3), -B₄(wLow4)/(α₄ om4)) = 0`
for all `w : Fin 10 → K` with `om0 = 0`, `om2 ≠ 0`, `om3 ≠ 0`, `om4 ≠ 0`, then **`F = 0`**! -/
theorem omega6_triple_homog_kill [Infinite K] {d : ℕ}
    {F : MvPolynomial (Fin 4 ⊕ Fin 3) K}
    (hH : ∀ m ∈ F.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = d)
    {B₂ B₃ B₄ : MvPolynomial (Fin 6) K}
    (hB₂MA : ∀ i : Fin 6, B₂.degreeOf i ≤ 1)
    (hB₃MA : ∀ i : Fin 6, B₃.degreeOf i ≤ 1)
    (hB₄MA : ∀ i : Fin 6, B₄.degreeOf i ≤ 1)
    (hB₂ : ¬ omega6Poly ∣ B₂) (hB₃ : ¬ omega6Poly ∣ B₃) (hB₄ : ¬ omega6Poly ∣ B₄)
    {α₂ α₃ α₄ : K} (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0) (hα₄ : α₄ ≠ 0)
    (hvan : ∀ w : Fin 10 → K,
      eval (wLow0 w) omega6Poly = 0 →
      eval (wLow2 w) omega6Poly ≠ 0 →
      eval (wLow3 w) omega6Poly ≠ 0 →
      eval (wLow4 w) omega6Poly ≠ 0 →
      eval (Sum.elim ![w 0, w 4, w 5, w 6]
        ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
          -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
          -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)]) F = 0) :
    F = 0 := by
  classical
  by_contra hFne
  -- Helper: specialize `F` at `u = ![w01, w12, w13, w14]` to get a `Fin 3` homogeneous polynomial `F_u`.
  let specF (u : Fin 4 → K) : MvPolynomial (Fin 3) K :=
    aeval (Sum.elim (fun i ↦ C (u i)) X) F
  have hspecF_eval (u : Fin 4 → K) (z : Fin 3 → K) :
      eval z (specF u) = eval (Sum.elim u z) F := by
    dsimp only [specF]
    rw [eval_aeval_eq]
    refine eval_congr_vars fun s _ ↦ ?_
    cases s with | inl i => simp | inr j => simp
  have hspecF_hom (u : Fin 4 → K) : ∀ m ∈ (specF u).support, m 0 + m 1 + m 2 = d := by
    intro m hm
    have hcoeff : (specF u).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    -- Express `specF u` as a sum over `F.support`:
    have hsum : specF u = ∑ m' ∈ F.support,
        monomial (Finsupp.single 0 (m' (Sum.inr 0)) + Finsupp.single 1 (m' (Sum.inr 1)) +
          Finsupp.single 2 (m' (Sum.inr 2)))
          (F.coeff m' * ∏ i : Fin 4, u i ^ m' (Sum.inl i)) := by
      dsimp only [specF]
      conv_lhs => rw [F.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
      have hsub : m'.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub (fun s _ hs ↦ by
        rw [Finsupp.notMem_support_iff.mp hs, pow_zero, map_one])]
      have hsplit : (Finset.univ : Finset (Fin 4 ⊕ Fin 3)) =
          Finset.image Sum.inl Finset.univ ∪ Finset.image Sum.inr Finset.univ := by
        ext s; cases s <;> simp
      have hdisj : Disjoint (Finset.image (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 3) Finset.univ)
          (Finset.image Sum.inr Finset.univ) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h2; exact Sum.inr_ne_inl h3
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      have hl : (∏ x : Fin 4, (aeval (Sum.elim (fun i ↦ (C (u i) : MvPolynomial (Fin 3) K)) X))
          ((X (Sum.inl x) : MvPolynomial (Fin 4 ⊕ Fin 3) K) ^ m' (Sum.inl x))) =
          C (∏ x : Fin 4, u x ^ m' (Sum.inl x)) := by
        conv_rhs => rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, aeval_X, Sum.elim_inl, map_pow]
      have hr : (∏ x : Fin 3, (aeval (Sum.elim (fun i ↦ (C (u i) : MvPolynomial (Fin 3) K)) X))
          ((X (Sum.inr x) : MvPolynomial (Fin 4 ⊕ Fin 3) K) ^ m' (Sum.inr x))) =
          monomial (Finsupp.single 0 (m' (Sum.inr 0)) + Finsupp.single 1 (m' (Sum.inr 1)) +
            Finsupp.single 2 (m' (Sum.inr 2))) 1 := by
        rw [Fin.prod_univ_three]
        simp only [map_pow, aeval_X, Sum.elim_inr]
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, mul_one, mul_one,
          add_assoc]
      rw [hl, hr, ← mul_assoc, algebraMap_eq, ← C_mul, C_mul_monomial, mul_one]
    rw [hsum, coeff_sum] at hcoeff
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [coeff_monomial] at hne
    have hmeq : Finsupp.single (0 : Fin 3) (m' (Sum.inr 0)) + Finsupp.single 1 (m' (Sum.inr 1)) +
        Finsupp.single 2 (m' (Sum.inr 2)) = m := by
      by_contra hneq; simp [hneq] at hne
    rw [← hmeq]; simp only [Finsupp.add_apply, Finsupp.single_apply]
    simpa using hH m' hm'
  -- Helper: extract nonzero coefficient polynomial `coefF m : MvPolynomial (Fin 4) K` for any `m : Fin 3 →₀ ℕ`!
  have hex_coef : ∃ m : Fin 3 →₀ ℕ,
      (aeval (fun s : Fin 4 ⊕ Fin 3 ↦ match s with | Sum.inl i => C (X i) | Sum.inr j => X j) F :
        MvPolynomial (Fin 3) (MvPolynomial (Fin 4) K)).coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    let φ : MvPolynomial (Fin 4 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 3) (MvPolynomial (Fin 4) K) :=
      aeval (fun s ↦ match s with | Sum.inl i => C (X i) | Sum.inr j => X j)
    have hφ0 : φ F = 0 := MvPolynomial.ext _ _ fun m ↦ by rw [MvPolynomial.coeff_zero]; exact hall m
    let ψ : MvPolynomial (Fin 3) (MvPolynomial (Fin 4) K) →ₐ[K] MvPolynomial (Fin 4 ⊕ Fin 3) K :=
      { toRingHom := MvPolynomial.eval₂Hom (rename (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 3)).toRingHom
          (fun j ↦ X (Sum.inr j))
        commutes' := fun c ↦ by
          change MvPolynomial.eval₂Hom (rename (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 3)).toRingHom
            (fun j ↦ X (Sum.inr j)) (C (C c)) = C c
          simp }
    have hψφ : ψ (φ F) = F := by
      change (ψ.comp φ) F = AlgHom.id K _ F
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) F
      cases s with
      | inl i => simp [φ, ψ]
      | inr j => simp [φ, ψ]
    rw [hφ0, map_zero] at hψφ; exact hFne hψφ.symm
  -- Better: define the `Fin 4` polynomial `P_specNe : MvPolynomial (Fin 4) K` whose nonvanishing guarantees `specF u ≠ 0`!
  let Φlift : MvPolynomial (Fin 4 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 3) (MvPolynomial (Fin 4) K) :=
    aeval (fun s ↦ match s with | Sum.inl i => C (X i) | Sum.inr j => X j)
  have hΦ_eval (u : Fin 4 → K) (m : Fin 3 →₀ ℕ) :
      eval u ((Φlift F).coeff m) = (specF u).coeff m := by
    have hmap : MvPolynomial.map (eval u) (Φlift F) = specF u := by
      let evHom : MvPolynomial (Fin 3) (MvPolynomial (Fin 4) K) →ₐ[K] MvPolynomial (Fin 3) K :=
        { toRingHom := MvPolynomial.map (eval u)
          commutes' := fun c ↦ by change MvPolynomial.map (eval u) (C (C c)) = C c; simp }
      change (evHom.comp Φlift) F = specF u
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) F
      cases s with
      | inl i => simp [evHom, Φlift]
      | inr j => simp [evHom, Φlift]
    rw [← hmap, coeff_map]
  obtain ⟨m_wit, hm_wit⟩ := hex_coef
  let cF_wit : MvPolynomial (Fin 4) K := (Φlift F).coeff m_wit
  have hspecF_ne_of_wit {u : Fin 4 → K} (hu : eval u cF_wit ≠ 0) : specF u ≠ 0 := by
    intro h0; apply hu
    change eval u ((Φlift F).coeff m_wit) = 0
    rw [hΦ_eval, h0]; simp
  -- =================================================================================
  -- STEP C: Construct Zariski-open locus `G_open` on `(w01, w12, w13, w14)` where BOTH
  -- `h_om2_const` and `h_om3_const` apply, deduce `B₄ = c₀ p₀ + c₁ p₁`, and kill `specF`!
  -- =================================================================================
  -- Helper 1: Extract nonzero witness `(w03*, w34*)` for `B₂` on `V(om2)`:
  have hB2_om2_poly : ∃ w03_0 w34_0 : K,
      let pD : MvPolynomial (Fin 4) K :=
        X 0 * X 2 - X 0 * C w34_0 - C w03_0 * X 2 + C w03_0 * X 3 - X 2 * X 3 + X 2 * C w34_0
      let pN : MvPolynomial (Fin 4) K :=
        X 0 * C w03_0 * X 3 - X 0 * C w03_0 * C w34_0 + X 0 * X 2 * C w34_0 - X 0 * X 3 * C w34_0 -
        C w03_0 * X 2 * X 3 + C w03_0 * X 3 * C w34_0
      let pB : MvPolynomial (Fin 4) K :=
        pN * aeval ![C w34_0, X 3, X 2, 0, C w03_0, X 0] (pderiv 3 B₂) +
        pD * aeval ![C w34_0, X 3, X 2, 0, C w03_0, X 0] (evalZeroVar 3 B₂)
      pD * pB ≠ 0 := by
    have hPne := exists_eval_ne_zero_on_om2 hB₂MA hB₂
    dsimp only at hPne
    let den5 : MvPolynomial (Fin 5) K :=
      X 0 * X 2 - X 0 * X 4 - X 1 * X 2 + X 1 * X 3 - X 2 * X 3 + X 2 * X 4
    have hden5_ne : den5 ≠ 0 := by
      intro h0; have := congrArg (MvPolynomial.eval ![1, 0, 1, 0, 0]) h0; simp [den5] at this
    have hex : ∃ a : Fin 5 → K, eval a (den5 *
        ((X 0 * X 1 * X 3 - X 0 * X 1 * X 4 + X 0 * X 2 * X 4 - X 0 * X 3 * X 4 -
          X 1 * X 2 * X 3 + X 1 * X 3 * X 4) * aeval ![X 4, X 3, X 2, 0, X 1, X 0] (pderiv 3 B₂) +
         den5 * aeval ![X 4, X 3, X 2, 0, X 1, X 0] (evalZeroVar 3 B₂))) ≠ 0 := by
      by_contra hall; push Not at hall
      exact mul_ne_zero hden5_ne hPne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 5) K) ≠ 0) fun a _ ↦ hall a)
    obtain ⟨a, ha⟩ := hex
    refine ⟨a 1, a 4, ?_⟩
    dsimp only; intro h0
    have h1 := congrArg (MvPolynomial.eval ![a 0, 0, a 2, a 3]) h0
    rw [map_zero] at h1; apply ha
    convert h1 using 1
    simp only [den5, map_mul, map_add, map_sub, eval_X, eval_C, eval_aeval_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; congr 1
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  -- Helper 2: Extract nonzero witness `(w02*, w03*, w24*, w34*)` for `B₃` on `V(om2)`:
  have hB3_om2_poly : ∃ w02_0 w03_0 w24_0 w34_0 : K,
      let pD : MvPolynomial (Fin 4) K :=
        X 0 * X 2 - X 0 * C w34_0 - C w03_0 * X 2 + C w03_0 * X 3 - X 2 * X 3 + X 2 * C w34_0
      let pN : MvPolynomial (Fin 4) K :=
        X 0 * C w03_0 * X 3 - X 0 * C w03_0 * C w34_0 + X 0 * X 2 * C w34_0 - X 0 * X 3 * C w34_0 -
        C w03_0 * X 2 * X 3 + C w03_0 * X 3 * C w34_0
      let pB : MvPolynomial (Fin 4) K :=
        pN * aeval ![C w24_0, X 3, X 1, 0, C w02_0, X 0] (pderiv 3 B₃) +
        pD * aeval ![C w24_0, X 3, X 1, 0, C w02_0, X 0] (evalZeroVar 3 B₃)
      pD * pB ≠ 0 := by
    have hB3_ne : B₃ ≠ 0 := fun h0 ↦ hB₃ (h0 ▸ dvd_zero _)
    have hprod_ne : B₃ * (X 3 - X 5) * (X 3 - X 1) * (X 5 - X 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hB3_ne (fun h0 ↦ by
        have := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) h0; simp at this))
        (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) h0; simp at this))
        (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 1]) h0; simp at this)
    have hex : ∃ a : Fin 6 → K, eval a (B₃ * (X 3 - X 5) * (X 3 - X 1) * (X 5 - X 1)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 6) K) ≠ 0)
        fun a _ ↦ hall a)
    obtain ⟨a, ha⟩ := hex
    simp only [map_mul, map_sub, eval_X] at ha
    have haB : eval a B₃ ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have ha35 : a 3 - a 5 ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have ha31 : a 3 - a 1 ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have ha51 : a 5 - a 1 ≠ 0 := fun h0 ↦ ha (by simp [h0])
    -- Pick `w34 = a 1 + 1` and `w13` outside `{a 5, a 1 + 1, a 1 + 1 + (a 5 - a 3) / (a 3 - a 1)}`:
    let w34_0 : K := a 1 + 1
    let bad13 : Finset K := {a 5, w34_0, w34_0 + (a 5 - a 3) / (a 3 - a 1)}
    obtain ⟨w13_0, hw13⟩ := bad13.finite_toSet.exists_notMem
    simp only [bad13, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hw13
    obtain ⟨hw13_a5, hw13_w34, hw13_den⟩ := hw13
    let den : K := -(a 5 - a 3) + (a 3 - a 1) * (w13_0 - w34_0)
    have hden_ne : den ≠ 0 := by
      intro h0; apply hw13_den
      have h1 : (a 3 - a 1) * (w13_0 - w34_0) = a 5 - a 3 := by dsimp only [den] at h0; linear_combination h0
      have h2 : w13_0 - w34_0 = (a 5 - a 3) / (a 3 - a 1) := (eq_div_iff ha31).mpr (by linear_combination h1)
      linear_combination h2
    let w03_0 : K := (-(a 5 - a 3) * w13_0 + a 5 * (a 3 - a 1) * (w13_0 - w34_0)) / den
    have hw03_mul : den * w03_0 = -(a 5 - a 3) * w13_0 + a 5 * (a 3 - a 1) * (w13_0 - w34_0) :=
      mul_div_cancel₀ _ hden_ne
    have hD_ne : om2Den (a 5) w03_0 w13_0 (a 1) w34_0 ≠ 0 := by
      have hfac : den * om2Den (a 5) w03_0 w13_0 (a 1) w34_0 =
          -(a 5 - a 1) * (a 5 - w13_0) * (w13_0 - w34_0) := by
        have h1 : den * om2Den (a 5) w03_0 w13_0 (a 1) w34_0 =
            den * (a 5 * w13_0 - a 5 * w34_0 - w13_0 * a 1 + w13_0 * w34_0) +
            (den * w03_0) * (a 1 - w13_0) := by dsimp only [om2Den]; ring
        rw [h1, hw03_mul]; dsimp only [den, w34_0]; ring
      intro h0; rw [h0, mul_zero] at hfac
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha51) (sub_ne_zero.mpr (Ne.symm hw13_a5)))
        (sub_ne_zero.mpr hw13_w34) hfac.symm
    have hN_eq : om2Num (a 5) w03_0 w13_0 (a 1) w34_0 = a 3 * om2Den (a 5) w03_0 w13_0 (a 1) w34_0 := by
      refine mul_left_cancel₀ hden_ne ?_
      have h1 : den * om2Num (a 5) w03_0 w13_0 (a 1) w34_0 =
          (den * w03_0) * (a 5 * a 1 - a 5 * w34_0 - w13_0 * a 1 + a 1 * w34_0) +
          den * (a 5 * w13_0 * w34_0 - a 5 * a 1 * w34_0) := by dsimp only [om2Num]; ring
      have h2 : den * (a 3 * om2Den (a 5) w03_0 w13_0 (a 1) w34_0) =
          a 3 * (den * (a 5 * w13_0 - a 5 * w34_0 - w13_0 * a 1 + w13_0 * w34_0) +
          (den * w03_0) * (a 1 - w13_0)) := by dsimp only [om2Den]; ring
      rw [h1, h2, hw03_mul]; dsimp only [den, w34_0]; ring
    refine ⟨a 4, w03_0, a 0, w34_0, ?_⟩
    dsimp only; intro h0
    have h1 := congrArg (MvPolynomial.eval ![a 5, a 2, w13_0, a 1]) h0
    rw [map_zero] at h1
    have hB_eq : eval ![a 5, a 2, w13_0, a 1]
        ((X 0 * C w03_0 * X 3 - X 0 * C w03_0 * C w34_0 + X 0 * X 2 * C w34_0 - X 0 * X 3 * C w34_0 -
          C w03_0 * X 2 * X 3 + C w03_0 * X 3 * C w34_0) * aeval ![C (a 0), X 3, X 1, 0, C (a 4), X 0] (pderiv 3 B₃) +
         (X 0 * X 2 - X 0 * C w34_0 - C w03_0 * X 2 + C w03_0 * X 3 - X 2 * X 3 + X 2 * C w34_0) *
          aeval ![C (a 0), X 3, X 1, 0, C (a 4), X 0] (evalZeroVar 3 B₃)) =
        om2Den (a 5) w03_0 w13_0 (a 1) w34_0 * eval a B₃ := by
      have hbe := congrArg (MvPolynomial.eval a) (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 3))
      rw [map_add, map_mul, eval_X] at hbe
      have hp (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
          eval a Q = eval ![a 0, a 1, a 2, 0, a 4, a 5] Q :=
        eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
      rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 3)), hp _ (notMem_vars_evalZeroVar 3 B₃)] at hbe
      simp only [map_add, map_mul, map_sub, eval_X, eval_C, eval_aeval_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hc1 : eval (fun i ↦ eval ![a 5, a 2, w13_0, a 1] (![C (a 0), X 3, X 1, 0, C (a 4), X 0] i)) (pderiv 3 B₃) =
          eval ![a 0, a 1, a 2, 0, a 4, a 5] (pderiv 3 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
      have hc2 : eval (fun i ↦ eval ![a 5, a 2, w13_0, a 1] (![C (a 0), X 3, X 1, 0, C (a 4), X 0] i)) (evalZeroVar 3 B₃) =
          eval ![a 0, a 1, a 2, 0, a 4, a 5] (evalZeroVar 3 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
      rw [hc1, hc2, hbe]
      change om2Num (a 5) w03_0 w13_0 (a 1) w34_0 * _ + om2Den (a 5) w03_0 w13_0 (a 1) w34_0 * _ = _
      rw [hN_eq]; ring
    rw [map_mul, hB_eq] at h1
    have hd_ev : eval ![a 5, a 2, w13_0, a 1]
        (X 0 * X 2 - X 0 * C w34_0 - C w03_0 * X 2 + C w03_0 * X 3 - X 2 * X 3 + X 2 * C w34_0) =
        om2Den (a 5) w03_0 w13_0 (a 1) w34_0 := by
      simp [om2Den]
    rw [hd_ev] at h1
    exact mul_ne_zero hD_ne (mul_ne_zero hD_ne haB) h1
  -- Helper 3: Extract nonzero witness `(w04*, w24*)` for `B₃` on `V(om3)`:
  have hB3_om3_poly : ∃ w04_0 w24_0 : K,
      let pD : MvPolynomial (Fin 4) K :=
        X 0 * X 3 - X 0 * C w24_0 + C w04_0 * X 1 - C w04_0 * X 3 - X 1 * X 3 + X 3 * C w24_0
      let pN : MvPolynomial (Fin 4) K :=
        X 0 * C w04_0 * X 1 - X 0 * C w04_0 * C w24_0 - X 0 * X 1 * C w24_0 + X 0 * X 3 * C w24_0 -
        C w04_0 * X 1 * X 3 + C w04_0 * X 1 * C w24_0
      let pB : MvPolynomial (Fin 4) K :=
        pN * aeval ![C w24_0, X 3, X 1, C w04_0, 0, X 0] (pderiv 4 B₃) +
        pD * aeval ![C w24_0, X 3, X 1, C w04_0, 0, X 0] (evalZeroVar 4 B₃)
      pD * pB ≠ 0 := by
    have hPne := exists_eval_ne_zero_on_om3 hB₃MA hB₃
    dsimp only at hPne
    let den5 : MvPolynomial (Fin 5) K :=
      X 0 * X 3 - X 0 * X 4 + X 1 * X 2 - X 1 * X 3 - X 2 * X 3 + X 3 * X 4
    have hden5_ne : den5 ≠ 0 := by
      intro h0; have := congrArg (MvPolynomial.eval ![1, 0, 0, 1, 0]) h0; simp [den5] at this
    have hex : ∃ a : Fin 5 → K, eval a (den5 *
        ((X 0 * X 1 * X 2 - X 0 * X 1 * X 4 - X 0 * X 2 * X 4 + X 0 * X 3 * X 4 -
          X 1 * X 2 * X 3 + X 1 * X 2 * X 4) * aeval ![X 4, X 3, X 2, X 1, 0, X 0] (pderiv 4 B₃) +
         den5 * aeval ![X 4, X 3, X 2, X 1, 0, X 0] (evalZeroVar 4 B₃))) ≠ 0 := by
      by_contra hall; push Not at hall
      exact mul_ne_zero hden5_ne hPne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 5) K) ≠ 0) fun a _ ↦ hall a)
    obtain ⟨a, ha⟩ := hex
    refine ⟨a 1, a 4, ?_⟩
    dsimp only; intro h0
    have h1 := congrArg (MvPolynomial.eval ![a 0, a 2, 0, a 3]) h0
    rw [map_zero] at h1; apply ha
    convert h1 using 1
    simp only [den5, map_mul, map_add, map_sub, eval_X, eval_C, eval_aeval_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; congr 1
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    · congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  -- Helper 4: Extract nonzero witness `(w03*, w04*, w34*)` for `B₂`:
  have hB2_poly : ∃ w03_0 w04_0 w34_0 : K,
      aeval ![C w34_0, X 3, X 2, C w04_0, C w03_0, X 0] B₂ ≠ (0 : MvPolynomial (Fin 4) K) := by
    have hB2_ne : B₂ ≠ 0 := fun h0 ↦ hB₂ (h0 ▸ dvd_zero _)
    have hex : ∃ a : Fin 6 → K, eval a B₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hB2_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 6) K) ≠ 0)
        fun a _ ↦ hall a)
    obtain ⟨a, ha⟩ := hex
    refine ⟨a 4, a 3, a 0, fun h0 ↦ ha ?_⟩
    have h1 := congrArg (MvPolynomial.eval ![a 5, 0, a 2, a 1]) h0
    rw [map_zero, eval_aeval_eq] at h1
    convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  obtain ⟨w03_a, w34_a, hP_a⟩ := hB2_om2_poly
  obtain ⟨w02_b, w03_b, w24_b, w34_b, hP_b⟩ := hB3_om2_poly
  obtain ⟨w04_c, w24_c, hP_c⟩ := hB3_om3_poly
  obtain ⟨w03_d, w04_d, w34_d, hP_d⟩ := hB2_poly
  -- Assemble the single Zariski-open witness polynomial `G_open : MvPolynomial (Fin 4) K`!
  let pDa : MvPolynomial (Fin 4) K :=
    X 0 * X 2 - X 0 * C w34_a - C w03_a * X 2 + C w03_a * X 3 - X 2 * X 3 + X 2 * C w34_a
  let pNa : MvPolynomial (Fin 4) K :=
    X 0 * C w03_a * X 3 - X 0 * C w03_a * C w34_a + X 0 * X 2 * C w34_a - X 0 * X 3 * C w34_a -
    C w03_a * X 2 * X 3 + C w03_a * X 3 * C w34_a
  let pBa : MvPolynomial (Fin 4) K :=
    pNa * aeval ![C w34_a, X 3, X 2, 0, C w03_a, X 0] (pderiv 3 B₂) +
    pDa * aeval ![C w34_a, X 3, X 2, 0, C w03_a, X 0] (evalZeroVar 3 B₂)
  let pDb : MvPolynomial (Fin 4) K :=
    X 0 * X 2 - X 0 * C w34_b - C w03_b * X 2 + C w03_b * X 3 - X 2 * X 3 + X 2 * C w34_b
  let pNb : MvPolynomial (Fin 4) K :=
    X 0 * C w03_b * X 3 - X 0 * C w03_b * C w34_b + X 0 * X 2 * C w34_b - X 0 * X 3 * C w34_b -
    C w03_b * X 2 * X 3 + C w03_b * X 3 * C w34_b
  let pBb : MvPolynomial (Fin 4) K :=
    pNb * aeval ![C w24_b, X 3, X 1, 0, C w02_b, X 0] (pderiv 3 B₃) +
    pDb * aeval ![C w24_b, X 3, X 1, 0, C w02_b, X 0] (evalZeroVar 3 B₃)
  let pDc : MvPolynomial (Fin 4) K :=
    X 0 * X 3 - X 0 * C w24_c + C w04_c * X 1 - C w04_c * X 3 - X 1 * X 3 + X 3 * C w24_c
  let pNc : MvPolynomial (Fin 4) K :=
    X 0 * C w04_c * X 1 - X 0 * C w04_c * C w24_c - X 0 * X 1 * C w24_c + X 0 * X 3 * C w24_c -
    C w04_c * X 1 * X 3 + C w04_c * X 1 * C w24_c
  let pBc : MvPolynomial (Fin 4) K :=
    pNc * aeval ![C w24_c, X 3, X 1, C w04_c, 0, X 0] (pderiv 4 B₃) +
    pDc * aeval ![C w24_c, X 3, X 1, C w04_c, 0, X 0] (evalZeroVar 4 B₃)
  let pBd : MvPolynomial (Fin 4) K := aeval ![C w34_d, X 3, X 2, C w04_d, C w03_d, X 0] B₂
  let pDiff : MvPolynomial (Fin 4) K :=
    (X 0 - X 1) * (X 0 - X 2) * (X 0 - X 3) * (X 1 - X 2) * (X 1 - X 3) * (X 2 - X 3)
  let G_open : MvPolynomial (Fin 4) K := cF_wit * pDiff * (pDa * pBa) * (pDb * pBb) * (pDc * pBc) * pBd
  have hpDiff_ne : pDiff ≠ 0 := by
    have hne (i j : Fin 4) (hij : i ≠ j) : (X i - X j : MvPolynomial (Fin 4) K) ≠ 0 := fun h0 ↦ by
      have := congrArg (MvPolynomial.eval (fun k : Fin 4 ↦ if k = i then (1 : K) else 0)) h0
      simp [hij.symm] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hne 0 1 (by decide)) (hne 0 2 (by decide))) (hne 0 3 (by decide)))
      (hne 1 2 (by decide))) (hne 1 3 (by decide))) (hne 2 3 (by decide))
  have hGopen_ne : G_open ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_wit hpDiff_ne) hP_a) hP_b) hP_c) hP_d
  -- Extract BOTH `h_om2_const` and `h_om3_const` at ANY `(w01, w12, w13, w14)` with `eval G_open ≠ 0`!
  have hBoth (w01 w12 w13 w14 : K) (hG : eval ![w01, w12, w13, w14] G_open ≠ 0) :
      (specF ![w01, w12, w13, w14] ≠ 0) ∧
      (w01 ≠ w12 ∧ w01 ≠ w13 ∧ w01 ≠ w14 ∧ w12 ≠ w13 ∧ w12 ≠ w14 ∧ w13 ≠ w14) ∧
      (∃ c₃₄ : K, ∀ w02 w03 w24 w34 : K,
        (w01 - w14) * (om0Num w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (pderiv 0 B₄) +
                       om0Den w01 w12 w13 w14 w24 w34 * eval ![0, w13, w12, w03, w02, w01] (evalZeroVar 0 B₄)) =
        c₃₄ * (w12 - w13) * (om2Num w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (pderiv 3 B₃) +
                             om2Den w01 w03 w13 w14 w34 * eval ![w24, w14, w12, 0, w02, w01] (evalZeroVar 3 B₃))) ∧
      (∃ c₂₄ : K, ∀ w03 w04 w24 w34 : K,
        om3Num w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
          eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
        om3Den w01 w04 w12 w14 w24 * om0Num w01 w12 w13 w14 w24 w34 *
          eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
        om3Num w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
          eval ![0, w13, w12, w03, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
        om3Den w01 w04 w12 w14 w24 * om0Den w01 w12 w13 w14 w24 w34 *
          eval ![0, w13, w12, w03, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄)) =
        c₂₄ * (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
          eval ![w34, w14, w13, w04, w03, w01] B₂) := by
    let u : Fin 4 → K := ![w01, w12, w13, w14]
    simp only [G_open, map_mul] at hG
    have hFu : specF u ≠ 0 := hspecF_ne_of_wit (fun h0 ↦ hG (by simp [u, h0]))
    have hDiff : eval u pDiff ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
    simp only [pDiff, map_mul, map_sub, eval_X, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hDiff
    have h0112 : w01 ≠ w12 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have h0113 : w01 ≠ w13 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have h0114 : w01 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have h1213 : w12 ≠ w13 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have h1214 : w12 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have h1314 : w13 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hDiff (by simp [h0]))
    have hB2_om2 : ∃ w03 w34 : K, om2Den w01 w03 w13 w14 w34 ≠ 0 ∧
        eval ![w34, w14, w13, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w03, w01] B₂ ≠ 0 := by
      have hDa : eval u pDa ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hBa : eval u pBa ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hDa_eq : eval u pDa = om2Den w01 w03_a w13 w14 w34_a := by simp [pDa, u, om2Den]
      have hNa_eq : eval u pNa = om2Num w01 w03_a w13 w14 w34_a := by simp [pNa, u, om2Num]
      rw [hDa_eq] at hDa
      refine ⟨w03_a, w34_a, hDa, fun h0 ↦ hBa ?_⟩
      have hbe := congrArg (MvPolynomial.eval ![w34_a, w14, w13,
        om2Num w01 w03_a w13 w14 w34_a / om2Den w01 w03_a w13 w14 w34_a, w03_a, w01])
        (eq_X_mul_pderiv_add_evalZeroVar (hB₂MA 3))
      rw [map_add, map_mul, eval_X, h0] at hbe
      have hp (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
          eval ![w34_a, w14, w13, om2Num w01 w03_a w13 w14 w34_a / om2Den w01 w03_a w13 w14 w34_a, w03_a, w01] Q =
          eval ![w34_a, w14, w13, 0, w03_a, w01] Q :=
        eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
      rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂MA 3)), hp _ (notMem_vars_evalZeroVar 3 B₂)] at hbe
      dsimp only [pBa]; rw [map_add, map_mul, map_mul, hNa_eq, hDa_eq, eval_aeval_eq, eval_aeval_eq]
      have hc1 : eval (fun i ↦ eval u (![C w34_a, X 3, X 2, 0, C w03_a, X 0] i)) (pderiv 3 B₂) =
          eval ![w34_a, w14, w13, 0, w03_a, w01] (pderiv 3 B₂) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      have hc2 : eval (fun i ↦ eval u (![C w34_a, X 3, X 2, 0, C w03_a, X 0] i)) (evalZeroVar 3 B₂) =
          eval ![w34_a, w14, w13, 0, w03_a, w01] (evalZeroVar 3 B₂) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      rw [hc1, hc2]
      have h3 : (![w34_a, w14, w13, om2Num w01 w03_a w13 w14 w34_a / om2Den w01 w03_a w13 w14 w34_a, w03_a, w01] : Fin 6 → K) 3 =
          om2Num w01 w03_a w13 w14 w34_a / om2Den w01 w03_a w13 w14 w34_a := rfl
      rw [h3] at hbe
      have hm := congrArg (om2Den w01 w03_a w13 w14 w34_a * ·) hbe
      rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hDa] at hm
      exact hm.symm
    have hB3_om2 : ∃ w02 w03 w24 w34 : K, om2Den w01 w03 w13 w14 w34 ≠ 0 ∧
        eval ![w24, w14, w12, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34, w02, w01] B₃ ≠ 0 := by
      have hDb : eval u pDb ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hBb : eval u pBb ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hDb_eq : eval u pDb = om2Den w01 w03_b w13 w14 w34_b := by simp [pDb, u, om2Den]
      have hNb_eq : eval u pNb = om2Num w01 w03_b w13 w14 w34_b := by simp [pNb, u, om2Num]
      rw [hDb_eq] at hDb
      refine ⟨w02_b, w03_b, w24_b, w34_b, hDb, fun h0 ↦ hBb ?_⟩
      have hbe := congrArg (MvPolynomial.eval ![w24_b, w14, w12,
        om2Num w01 w03_b w13 w14 w34_b / om2Den w01 w03_b w13 w14 w34_b, w02_b, w01])
        (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 3))
      rw [map_add, map_mul, eval_X, h0] at hbe
      have hp (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
          eval ![w24_b, w14, w12, om2Num w01 w03_b w13 w14 w34_b / om2Den w01 w03_b w13 w14 w34_b, w02_b, w01] Q =
          eval ![w24_b, w14, w12, 0, w02_b, w01] Q :=
        eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
      rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 3)), hp _ (notMem_vars_evalZeroVar 3 B₃)] at hbe
      dsimp only [pBb]; rw [map_add, map_mul, map_mul, hNb_eq, hDb_eq, eval_aeval_eq, eval_aeval_eq]
      have hc1 : eval (fun i ↦ eval u (![C w24_b, X 3, X 1, 0, C w02_b, X 0] i)) (pderiv 3 B₃) =
          eval ![w24_b, w14, w12, 0, w02_b, w01] (pderiv 3 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      have hc2 : eval (fun i ↦ eval u (![C w24_b, X 3, X 1, 0, C w02_b, X 0] i)) (evalZeroVar 3 B₃) =
          eval ![w24_b, w14, w12, 0, w02_b, w01] (evalZeroVar 3 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      rw [hc1, hc2]
      have h3 : (![w24_b, w14, w12, om2Num w01 w03_b w13 w14 w34_b / om2Den w01 w03_b w13 w14 w34_b, w02_b, w01] : Fin 6 → K) 3 =
          om2Num w01 w03_b w13 w14 w34_b / om2Den w01 w03_b w13 w14 w34_b := rfl
      rw [h3] at hbe
      have hm := congrArg (om2Den w01 w03_b w13 w14 w34_b * ·) hbe
      rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hDb] at hm
      exact hm.symm
    have hB3_om3 : ∃ w04 w24 : K, om3Den w01 w04 w12 w14 w24 ≠ 0 ∧
        eval ![w24, w14, w12, w04, om3Num w01 w04 w12 w14 w24 / om3Den w01 w04 w12 w14 w24, w01] B₃ ≠ 0 := by
      have hDc : eval u pDc ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hBc : eval u pBc ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      have hDc_eq : eval u pDc = om3Den w01 w04_c w12 w14 w24_c := by simp [pDc, u, om3Den]
      have hNc_eq : eval u pNc = om3Num w01 w04_c w12 w14 w24_c := by simp [pNc, u, om3Num]
      rw [hDc_eq] at hDc
      refine ⟨w04_c, w24_c, hDc, fun h0 ↦ hBc ?_⟩
      have hbe := congrArg (MvPolynomial.eval ![w24_c, w14, w12, w04_c,
        om3Num w01 w04_c w12 w14 w24_c / om3Den w01 w04_c w12 w14 w24_c, w01])
        (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 4))
      rw [map_add, map_mul, eval_X, h0] at hbe
      have hp (Q : MvPolynomial (Fin 6) K) (hnot : (4 : Fin 6) ∉ Q.vars) :
          eval ![w24_c, w14, w12, w04_c, om3Num w01 w04_c w12 w14 w24_c / om3Den w01 w04_c w12 w14 w24_c, w01] Q =
          eval ![w24_c, w14, w12, w04_c, 0, w01] Q :=
        eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
      rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 4)), hp _ (notMem_vars_evalZeroVar 4 B₃)] at hbe
      dsimp only [pBc]; rw [map_add, map_mul, map_mul, hNc_eq, hDc_eq, eval_aeval_eq, eval_aeval_eq]
      have hc1 : eval (fun i ↦ eval u (![C w24_c, X 3, X 1, C w04_c, 0, X 0] i)) (pderiv 4 B₃) =
          eval ![w24_c, w14, w12, w04_c, 0, w01] (pderiv 4 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      have hc2 : eval (fun i ↦ eval u (![C w24_c, X 3, X 1, C w04_c, 0, X 0] i)) (evalZeroVar 4 B₃) =
          eval ![w24_c, w14, w12, w04_c, 0, w01] (evalZeroVar 4 B₃) :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp [u]
      rw [hc1, hc2]
      have h4 : (![w24_c, w14, w12, w04_c, om3Num w01 w04_c w12 w14 w24_c / om3Den w01 w04_c w12 w14 w24_c, w01] : Fin 6 → K) 4 =
          om3Num w01 w04_c w12 w14 w24_c / om3Den w01 w04_c w12 w14 w24_c := rfl
      rw [h4] at hbe
      have hm := congrArg (om3Den w01 w04_c w12 w14 w24_c * ·) hbe
      rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hDc] at hm
      exact hm.symm
    have hB2_u : ∃ w03 w04 w34 : K, eval ![w34, w14, w13, w04, w03, w01] B₂ ≠ 0 := by
      have hBd : eval u pBd ≠ 0 := fun h0 ↦ hG (by simp [u, h0])
      refine ⟨w03_d, w04_d, w34_d, fun h0 ↦ hBd ?_⟩
      dsimp only [pBd]; rw [eval_aeval_eq]
      convert h0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [u]
    have hvan_u : ∀ w : Fin 10 → K, w 0 = w01 → w 4 = w12 → w 5 = w13 → w 6 = w14 →
        eval (wLow0 w) omega6Poly = 0 → eval (wLow2 w) omega6Poly ≠ 0 →
        eval (wLow3 w) omega6Poly ≠ 0 → eval (wLow4 w) omega6Poly ≠ 0 →
        eval ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
               -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
               -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)] (specF ![w01, w12, w13, w14]) = 0 := by
      intro w h0 h4 h5 h6 hm0 hm2 hm3 hm4
      rw [hspecF_eval]
      have hw4 : ![w 0, w 4, w 5, w 6] = ![w01, w12, w13, w14] := by ext i; fin_cases i <;> simp [h0, h4, h5, h6]
      rw [← hw4]; exact hvan w hm0 hm2 hm3 hm4
    exact ⟨hFu, ⟨h0112, h0113, h0114, h1213, h1214, h1314⟩,
      om2_const_of_triple_vanish hFu (hspecF_hom _) hB₂MA hB₃MA hB₄MA hα₂ hα₃ hα₄
        w01 w12 w13 w14 h1213 h0114 h1314 hB2_om2 hB3_om2 hvan_u,
      om3_const_of_triple_vanish hFu (hspecF_hom _) hB₃MA hB₄MA hα₂ hα₃ hα₄
        w01 w12 w13 w14 h0112 h1213 h1214 h1314 hB3_om3 hB2_u hvan_u⟩
  -- Helper: evaluate `B₄` from its slot-0 or slot-(0,4) cleared expression!
  have hB4_slot0 (a0 a1 a2 a3 a4 a5 : K) :
      a0 * eval ![0, a1, a2, a3, a4, a5] (pderiv 0 B₄) +
      eval ![0, a1, a2, a3, a4, a5] (evalZeroVar 0 B₄) = eval ![a0, a1, a2, a3, a4, a5] B₄ := by
    have hbe := congrArg (MvPolynomial.eval ![a0, a1, a2, a3, a4, a5]) (eq_X_mul_pderiv_add_evalZeroVar (hB₄MA 0))
    rw [map_add, map_mul, eval_X] at hbe
    have hp (Q : MvPolynomial (Fin 6) K) (hnot : (0 : Fin 6) ∉ Q.vars) :
        eval ![a0, a1, a2, a3, a4, a5] Q = eval ![0, a1, a2, a3, a4, a5] Q :=
      eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
    rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₄MA 0)), hp _ (notMem_vars_evalZeroVar 0 B₄)] at hbe
    exact hbe.symm
  have hB4_slot04 (a0 a1 a2 a3 a4 a5 : K) :
      a4 * a0 * eval ![0, a1, a2, a3, 0, a5] (pderiv 4 (pderiv 0 B₄)) +
      a0 * eval ![0, a1, a2, a3, 0, a5] (evalZeroVar 4 (pderiv 0 B₄)) +
      a4 * eval ![0, a1, a2, a3, 0, a5] (pderiv 4 (evalZeroVar 0 B₄)) +
      eval ![0, a1, a2, a3, 0, a5] (evalZeroVar 4 (evalZeroVar 0 B₄)) = eval ![a0, a1, a2, a3, a4, a5] B₄ := by
    have h0 := eq_X_mul_pderiv_add_evalZeroVar (hB₄MA 0)
    have hpd0_4 : (pderiv 0 B₄).degreeOf 4 ≤ 1 := (degreeOf_pderiv_le' 0 4 B₄).trans (hB₄MA 4)
    have hev0_4 : (evalZeroVar 0 B₄).degreeOf 4 ≤ 1 := by
      have hs : evalZeroVar 0 B₄ = B₄ - X 0 * pderiv 0 B₄ := by linear_combination -h0
      rw [hs, sub_eq_add_neg]; refine (degreeOf_add_le 4 _ _).trans (max_le (hB₄MA 4) ?_)
      rw [degreeOf_neg]; refine (degreeOf_mul_le 4 _ _).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne (by decide), zero_add]; exact hpd0_4
    have hexp : B₄ = X 0 * (X 4 * pderiv 4 (pderiv 0 B₄) + evalZeroVar 4 (pderiv 0 B₄)) +
        (X 4 * pderiv 4 (evalZeroVar 0 B₄) + evalZeroVar 4 (evalZeroVar 0 B₄)) := by
      conv_lhs => rw [h0, eq_X_mul_pderiv_add_evalZeroVar hpd0_4, eq_X_mul_pderiv_add_evalZeroVar hev0_4]
    have hbe := congrArg (MvPolynomial.eval ![a0, a1, a2, a3, a4, a5]) hexp
    simp only [map_add, map_mul, eval_X] at hbe
    have hv0 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → K) 0 = a0 := rfl
    have hv4 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → K) 4 = a4 := rfl
    rw [hv0, hv4] at hbe
    have hnot04 (R : MvPolynomial (Fin 6) K) (h0n : (0 : Fin 6) ∉ R.vars) (h4n : (4 : Fin 6) ∉ R.vars) :
        eval ![a0, a1, a2, a3, a4, a5] R = eval ![0, a1, a2, a3, 0, a5] R :=
      eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi h0n | exact absurd hi h4n
    have hnot0_pd4 (R : MvPolynomial (Fin 6) K) (h0n : (0 : Fin 6) ∉ R.vars) : (0 : Fin 6) ∉ (pderiv 4 R).vars := by
      intro hm
      have hd0 : R.degreeOf 0 = 0 := Classical.byContradiction fun hne ↦ h0n (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hm
      have h2 := degreeOf_pderiv_le' (4 : Fin 6) 0 R
      omega
    have hnot0_ev4 (R : MvPolynomial (Fin 6) K) (hR4 : R.degreeOf 4 ≤ 1) (h0n : (0 : Fin 6) ∉ R.vars) :
        (0 : Fin 6) ∉ (evalZeroVar 4 R).vars := by
      intro hm
      have hd0 : R.degreeOf 0 = 0 := Classical.byContradiction fun hne ↦ h0n (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have hsub : evalZeroVar 4 R = R - X 4 * pderiv 4 R := by
        linear_combination -(eq_X_mul_pderiv_add_evalZeroVar hR4)
      have hle : (evalZeroVar 4 R).degreeOf 0 ≤ 0 := by
        rw [hsub, sub_eq_add_neg]
        refine (degreeOf_add_le 0 _ _).trans (max_le (le_of_eq hd0) ?_)
        rw [degreeOf_neg]
        refine (degreeOf_mul_le 0 _ _).trans ?_
        rw [MvPolynomial.degreeOf_X_of_ne (by decide), zero_add]
        exact (degreeOf_pderiv_le' 4 0 R).trans (le_of_eq hd0)
      exact mem_vars_iff_degreeOf_ne_zero.mp hm (by omega)
    rw [hnot04 _ (hnot0_pd4 _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₄MA 0))) (notMem_vars_pderiv_of_degreeOf_le_one hpd0_4),
      hnot04 _ (hnot0_ev4 _ hpd0_4 (notMem_vars_pderiv_of_degreeOf_le_one (hB₄MA 0))) (notMem_vars_evalZeroVar 4 _),
      hnot04 _ (hnot0_pd4 _ (notMem_vars_evalZeroVar 0 B₄)) (notMem_vars_pderiv_of_degreeOf_le_one hev0_4),
      hnot04 _ (hnot0_ev4 _ hev0_4 (notMem_vars_evalZeroVar 0 B₄)) (notMem_vars_evalZeroVar 4 _)] at hbe
    linear_combination -hbe
  -- Deduce ALL FOUR vanishing conditions of `eq_lin_comb_p0_p1_of_four_vanish` for `B₄`!
  have hB4_v1 : ∀ t a2 a4 a5 : K, eval ![t, t, a2, t, a4, a5] B₄ = 0 := by
    -- Lift `G_open` to `MvPolynomial (Fin 5) K` (`X 0=w01, X 1=w12, X 2=w13, X 3=w14, X 4=w02`)!
    have hG5 : rename (fun i : Fin 4 ↦ i.castSucc) G_open ≠ (0 : MvPolynomial (Fin 5) K) :=
      fun h0 ↦ hGopen_ne (rename_injective _ (Fin.castSucc_injective 4) (by rwa [map_zero]))
    have hP0 : aeval ![X 2, X 2, X 1, X 2, X 4, X 0] B₄ = (0 : MvPolynomial (Fin 5) K) := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG5 fun x hx ↦ ?_
      rw [eval_rename] at hx
      have hGu : eval ![x 0, x 1, x 2, x 3] G_open ≠ 0 := by
        convert hx using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
      obtain ⟨_, ⟨_, _, h0114, _, _, h1314⟩, ⟨c₃₄, hc₃₄⟩, _⟩ := hBoth (x 0) (x 1) (x 2) (x 3) hGu
      have hspec := hc₃₄ (x 4) (x 2) (x 1 + 1) (x 2)
      have hom2d0 : om2Den (x 0) (x 2) (x 2) (x 3) (x 2) = 0 := by dsimp only [om2Den]; ring
      have hom2n0 : om2Num (x 0) (x 2) (x 2) (x 3) (x 2) = 0 := by dsimp only [om2Num]; ring
      have hom0d : om0Den (x 0) (x 1) (x 2) (x 3) (x 1 + 1) (x 2) = x 2 - x 3 := by dsimp only [om0Den]; ring
      have hom0n : om0Num (x 0) (x 1) (x 2) (x 3) (x 1 + 1) (x 2) = x 2 * (x 2 - x 3) := by dsimp only [om0Num]; ring
      rw [hom2d0, hom2n0, hom0d, hom0n] at hspec
      simp only [zero_mul, add_zero, mul_zero] at hspec
      have hfac : (x 0 - x 3) * (x 2 - x 3) * eval ![x 2, x 2, x 1, x 2, x 4, x 0] B₄ = 0 := by
        rw [← hB4_slot0]; linear_combination hspec
      have hB0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (sub_ne_zero.mpr h0114) (sub_ne_zero.mpr h1314))
      rw [eval_aeval_eq]; convert hB0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    intro t a2 a4 a5
    have h1 := congrArg (MvPolynomial.eval ![a5, a2, t, 0, a4]) hP0
    rw [map_zero, eval_aeval_eq] at h1
    convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hB4_v2 : ∀ u v a1 a4 : K, eval ![u, a1, u, v, a4, v] B₄ = 0 := by
    have hG5 : rename (fun i : Fin 4 ↦ i.castSucc) G_open ≠ (0 : MvPolynomial (Fin 5) K) :=
      fun h0 ↦ hGopen_ne (rename_injective _ (Fin.castSucc_injective 4) (by rwa [map_zero]))
    have hP0 : aeval ![X 1, X 2, X 1, X 0, X 4, X 0] B₄ = (0 : MvPolynomial (Fin 5) K) := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG5 fun x hx ↦ ?_
      rw [eval_rename] at hx
      have hGu : eval ![x 0, x 1, x 2, x 3] G_open ≠ 0 := by
        convert hx using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
      obtain ⟨_, ⟨_, _, h0114, _, _, h1314⟩, ⟨c₃₄, hc₃₄⟩, _⟩ := hBoth (x 0) (x 1) (x 2) (x 3) hGu
      have hspec := hc₃₄ (x 4) (x 0) (x 3 + 1) (x 3)
      have hom2d0 : om2Den (x 0) (x 0) (x 2) (x 3) (x 3) = 0 := by dsimp only [om2Den]; ring
      have hom2n0 : om2Num (x 0) (x 0) (x 2) (x 3) (x 3) = 0 := by dsimp only [om2Num]; ring
      have hom0d : om0Den (x 0) (x 1) (x 2) (x 3) (x 3 + 1) (x 3) = x 2 - x 3 := by dsimp only [om0Den]; ring
      have hom0n : om0Num (x 0) (x 1) (x 2) (x 3) (x 3 + 1) (x 3) = x 1 * (x 2 - x 3) := by dsimp only [om0Num]; ring
      rw [hom2d0, hom2n0, hom0d, hom0n] at hspec
      simp only [zero_mul, add_zero, mul_zero] at hspec
      have hfac : (x 0 - x 3) * (x 2 - x 3) * eval ![x 1, x 2, x 1, x 0, x 4, x 0] B₄ = 0 := by
        rw [← hB4_slot0]; linear_combination hspec
      have hB0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (sub_ne_zero.mpr h0114) (sub_ne_zero.mpr h1314))
      rw [eval_aeval_eq]; convert hB0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    intro u v a1 a4
    have h1 := congrArg (MvPolynomial.eval ![v, u, a1, 0, a4]) hP0
    rw [map_zero, eval_aeval_eq] at h1
    convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hB4_v3 : ∀ u v a2 a3 : K, eval ![u, u, a2, a3, v, v] B₄ = 0 := by
    have hG5 : rename (fun i : Fin 4 ↦ i.castSucc) G_open ≠ (0 : MvPolynomial (Fin 5) K) :=
      fun h0 ↦ hGopen_ne (rename_injective _ (Fin.castSucc_injective 4) (by rwa [map_zero]))
    have hP0 : aeval ![X 2, X 2, X 1, X 4, X 0, X 0] B₄ = (0 : MvPolynomial (Fin 5) K) := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG5 fun x hx ↦ ?_
      rw [eval_rename] at hx
      have hGu : eval ![x 0, x 1, x 2, x 3] G_open ≠ 0 := by
        convert hx using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
      obtain ⟨_, ⟨_, _, _, _, h1214, _⟩, _, ⟨c₂₄, hc₂₄⟩⟩ := hBoth (x 0) (x 1) (x 2) (x 3) hGu
      have hspec := hc₂₄ (x 4) (x 3 + 1) (x 3) (x 3 + 1)
      have hom0d : om0Den (x 0) (x 1) (x 2) (x 3) (x 3) (x 3 + 1) = -(x 1 - x 3) := by dsimp only [om0Den]; ring
      have hom0n : om0Num (x 0) (x 1) (x 2) (x 3) (x 3) (x 3 + 1) = x 2 * -(x 1 - x 3) := by dsimp only [om0Num]; ring
      have hom3d : om3Den (x 0) (x 3 + 1) (x 1) (x 3) (x 3) = x 1 - x 3 := by dsimp only [om3Den]; ring
      have hom3n : om3Num (x 0) (x 3 + 1) (x 1) (x 3) (x 3) = x 0 * (x 1 - x 3) := by dsimp only [om3Num]; ring
      rw [hom0d, hom0n, hom3d, hom3n, sub_self, mul_zero, zero_mul] at hspec
      have hfac : -(x 1 - x 3) * (x 1 - x 3) * eval ![x 2, x 2, x 1, x 4, x 0, x 0] B₄ = 0 := by
        rw [← hB4_slot04]; linear_combination hspec
      have hB0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1214)) (sub_ne_zero.mpr h1214))
      rw [eval_aeval_eq]; convert hB0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    intro u v a2 a3
    have h1 := congrArg (MvPolynomial.eval ![v, a2, u, 0, a3]) hP0
    rw [map_zero, eval_aeval_eq] at h1
    convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  have hB4_v4 : ∀ t a1 a3 a5 : K, eval ![t, a1, t, a3, t, a5] B₄ = 0 := by
    have hG5 : rename (fun i : Fin 4 ↦ i.castSucc) G_open ≠ (0 : MvPolynomial (Fin 5) K) :=
      fun h0 ↦ hGopen_ne (rename_injective _ (Fin.castSucc_injective 4) (by rwa [map_zero]))
    have hP0 : aeval ![X 1, X 2, X 1, X 4, X 1, X 0] B₄ = (0 : MvPolynomial (Fin 5) K) := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG5 fun x hx ↦ ?_
      rw [eval_rename] at hx
      have hGu : eval ![x 0, x 1, x 2, x 3] G_open ≠ 0 := by
        convert hx using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
      obtain ⟨_, ⟨_, _, _, _, h1214, _⟩, _, ⟨c₂₄, hc₂₄⟩⟩ := hBoth (x 0) (x 1) (x 2) (x 3) hGu
      have hspec := hc₂₄ (x 4) (x 0 + 1) (x 1) (x 2 + 1)
      have hom0d : om0Den (x 0) (x 1) (x 2) (x 3) (x 1) (x 2 + 1) = -(x 1 - x 3) := by dsimp only [om0Den]; ring
      have hom0n : om0Num (x 0) (x 1) (x 2) (x 3) (x 1) (x 2 + 1) = x 1 * -(x 1 - x 3) := by dsimp only [om0Num]; ring
      have hom3d : om3Den (x 0) (x 0 + 1) (x 1) (x 3) (x 1) = x 1 - x 3 := by dsimp only [om3Den]; ring
      have hom3n : om3Num (x 0) (x 0 + 1) (x 1) (x 3) (x 1) = x 1 * (x 1 - x 3) := by dsimp only [om3Num]; ring
      rw [hom0d, hom0n, hom3d, hom3n, sub_self, mul_zero, zero_mul, zero_mul] at hspec
      have hfac : -(x 1 - x 3) * (x 1 - x 3) * eval ![x 1, x 2, x 1, x 4, x 1, x 0] B₄ = 0 := by
        rw [← hB4_slot04]; linear_combination hspec
      have hB0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1214)) (sub_ne_zero.mpr h1214))
      rw [eval_aeval_eq]; convert hB0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
    intro t a1 a3 a5
    have h1 := congrArg (MvPolynomial.eval ![a5, t, a1, 0, a3]) hP0
    rw [map_zero, eval_aeval_eq] at h1
    convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
  -- Apply `eq_lin_comb_p0_p1_of_four_vanish` ⇒ `B₄ = C c₀ * om6P0 + C c₁ * om6P1` with `c₀ + c₁ ≠ 0`!
  obtain ⟨c₀, c₁, hB4_eq⟩ := eq_lin_comb_p0_p1_of_four_vanish hB₄MA hB4_v1 hB4_v2 hB4_v3 hB4_v4
  have hc01 : c₀ + c₁ ≠ 0 := by
    intro h0; apply hB₄
    have hc1 : c₁ = -c₀ := eq_neg_of_add_eq_zero_right h0
    refine ⟨C c₀, ?_⟩
    rw [hB4_eq, hc1, map_neg, ← om6P0_sub_om6P1]; ring
  -- Pick ONE point `u = ![w01, w12, w13, w14]` where `eval u G_open ≠ 0`!
  have hex_u : ∃ u : Fin 4 → K, eval u G_open ≠ 0 := by
    by_contra hall; push Not at hall
    exact hGopen_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0)
      fun u _ ↦ hall u)
  obtain ⟨u, huG⟩ := hex_u
  let w01 := u 0; let w12 := u 1; let w13 := u 2; let w14 := u 3
  have hu_eq : ![w01, w12, w13, w14] = u := by ext i; fin_cases i <;> rfl
  obtain ⟨hFu, ⟨h0112, h0113, h0114, h1213, h1214, h1314⟩, ⟨c₃₄, hc₃₄⟩, ⟨c₂₄, hc₂₄⟩⟩ :=
    hBoth w01 w12 w13 w14 (hu_eq.symm ▸ huG)
  -- At this fixed `(w01, w12, w13, w14)`, identify `B₃` and `B₂` on ALL `(w02, w04, w24)` and `(w03, w04, w34)`!
  have hB4_ev (v : Fin 6 → K) : eval v B₄ = c₀ * eval v om6P0 + c₁ * eval v om6P1 := by
    rw [hB4_eq, map_add, map_mul, map_mul, eval_C, eval_C]
  -- First `B₂` on ALL `(w03, w04, w34)` (direct from `hc₂₄` + `p0p1_ratio_on_om0_om3`!):
  have hB2_id : c₂₄ ≠ 0 ∧ ∀ w03 w04 w34 : K,
      c₂₄ * eval ![w34, w14, w13, w04, w03, w01] B₂ =
      c₁ * eval ![w34, w14, w13, w04, w03, w01] om6P0 +
      c₀ * eval ![w34, w14, w13, w04, w03, w01] om6P1 := by
    have hall : ∀ w03 w04 w34 : K,
        c₂₄ * eval ![w34, w14, w13, w04, w03, w01] B₂ =
        c₁ * eval ![w34, w14, w13, w04, w03, w01] om6P0 +
        c₀ * eval ![w34, w14, w13, w04, w03, w01] om6P1 := by
      -- Prove the polynomial in `(w03, w04, w34)` vanishes by evaluating on Zariski-open locus!
      let Pdiff : MvPolynomial (Fin 3) K :=
        C c₂₄ * aeval ![X 2, C w14, C w13, X 1, X 0, C w01] B₂ -
        C c₁ * aeval ![X 2, C w14, C w13, X 1, X 0, C w01] (om6P0 (K := K)) -
        C c₀ * aeval ![X 2, C w14, C w13, X 1, X 0, C w01] (om6P1 (K := K))
      suffices hP0 : Pdiff = 0 by
        intro w03 w04 w34
        have h1 := congrArg (MvPolynomial.eval ![w03, w04, w34]) hP0
        simp only [Pdiff, map_zero, map_sub, map_mul, eval_C, eval_aeval_eq] at h1
        have he (Q : MvPolynomial (Fin 6) K) :
            eval (fun i ↦ eval ![w03, w04, w34] (![X 2, C w14, C w13, X 1, X 0, C w01] i)) Q =
            eval ![w34, w14, w13, w04, w03, w01] Q :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [he, he, he] at h1; linear_combination h1
      -- For any `(w03, w04, w34)` with `w04 ≠ w14` and `w34 ≠ w14`, pick `w24` avoiding `{w12, w14}` and roots of `om0Den, om3Den`!
      let G3 : MvPolynomial (Fin 3) K := (X 1 - C w14) * (X 2 - C w14) * (X 1 - C w01)
      have hG3_ne : G3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, w14 + 1, 0]) h0; simp at this)
          (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, 0, w14 + 1]) h0; simp at this))
          (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, w01 + 1, 0]) h0; simp at this)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun x hx ↦ ?_
      simp only [G3, map_mul, map_sub, eval_X, eval_C] at hx
      have hx114 : x 1 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      have hx214 : x 2 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      have hx101 : x 1 ≠ w01 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      -- `om0Den` is linear in `w24` with coeff `w13 - w14 ≠ 0`; `om3Den` is linear in `w24` with coeff `w14 - w01 ≠ 0`!
      let q0 : Polynomial K :=
        Polynomial.C (w13 - w14) * Polynomial.X + Polynomial.C (w12 * w14 - w12 * x 2 - w13 * w14 + w14 * x 2)
      let q3 : Polynomial K :=
        Polynomial.C (w14 - w01) * Polynomial.X + Polynomial.C (w01 * w14 + x 1 * w12 - x 1 * w14 - w12 * w14)
      have hq0_ne : q0 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0
        simp [q0] at this; exact h1314 (sub_eq_zero.mp this)
      have hq3_ne : q3 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0
        simp [q3] at this; exact h0114 (sub_eq_zero.mp this).symm
      let bad24 := ({w12, w14} : Finset K) ∪ q0.roots.toFinset ∪ q3.roots.toFinset
      obtain ⟨w24, hw24⟩ := bad24.finite_toSet.exists_notMem
      simp only [bad24, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Multiset.mem_toFinset, Polynomial.mem_roots hq0_ne, Polynomial.mem_roots hq3_ne,
        Polynomial.IsRoot, not_or] at hw24
      obtain ⟨⟨⟨hw12, hw14⟩, hD0⟩, hN3⟩ := hw24
      have hD0' : om0Den w01 w12 w13 w14 w24 (x 2) ≠ 0 := by
        intro h0; apply hD0; dsimp only [q0]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [om0Den] at h0; linear_combination h0
      have hN3' : om3Den w01 (x 1) w12 w14 w24 ≠ 0 := by
        intro h0; apply hN3; dsimp only [q3]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [om3Den] at h0; linear_combination h0
      have hspec := hc₂₄ (x 0) (x 1) w24 (x 2)
      let wStar : Fin 10 → K :=
        ![w01, om3Num w01 (x 1) w12 w14 w24 / om3Den w01 (x 1) w12 w14 w24, x 0, x 1,
          w12, w13, w14, om0Num w01 w12 w13 w14 w24 (x 2) / om0Den w01 w12 w13 w14 w24 (x 2), w24, x 2]
      have hlhs : om3Num w01 (x 1) w12 w14 w24 * om0Num w01 w12 w13 w14 w24 (x 2) *
            eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
          om3Den w01 (x 1) w12 w14 w24 * om0Num w01 w12 w13 w14 w24 (x 2) *
            eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
          om3Num w01 (x 1) w12 w14 w24 * om0Den w01 w12 w13 w14 w24 (x 2) *
            eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
          om3Den w01 (x 1) w12 w14 w24 * om0Den w01 w12 w13 w14 w24 (x 2) *
            eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄)) =
          om3Den w01 (x 1) w12 w14 w24 * om0Den w01 w12 w13 w14 w24 (x 2) * eval (wLow4 wStar) B₄ := by
        have h1 := hB4_slot04 (om0Num w01 w12 w13 w14 w24 (x 2) / om0Den w01 w12 w13 w14 w24 (x 2))
          w13 w12 (x 0) (om3Num w01 (x 1) w12 w14 w24 / om3Den w01 (x 1) w12 w14 w24) w01
        have hw4e : wLow4 wStar = ![om0Num w01 w12 w13 w14 w24 (x 2) / om0Den w01 w12 w13 w14 w24 (x 2),
            w13, w12, x 0, om3Num w01 (x 1) w12 w14 w24 / om3Den w01 (x 1) w12 w14 w24, w01] := by
          ext i; fin_cases i <;> rfl
        rw [hw4e, ← h1]
        set d3 := om3Den w01 (x 1) w12 w14 w24
        set n3 := om3Num w01 (x 1) w12 w14 w24
        set d0 := om0Den w01 w12 w13 w14 w24 (x 2)
        set n0 := om0Num w01 w12 w13 w14 w24 (x 2)
        have h3c : d3 * (n3 / d3) = n3 := mul_div_cancel₀ n3 hN3'
        have h0c : d0 * (n0 / d0) = n0 := mul_div_cancel₀ n0 hD0'
        calc _ = (d3 * (n3 / d3)) * (d0 * (n0 / d0)) * eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (pderiv 0 B₄)) +
              d3 * (d0 * (n0 / d0)) * eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (pderiv 0 B₄)) +
              (d3 * (n3 / d3)) * d0 * eval ![0, w13, w12, x 0, 0, w01] (pderiv 4 (evalZeroVar 0 B₄)) +
              d3 * d0 * eval ![0, w13, w12, x 0, 0, w01] (evalZeroVar 4 (evalZeroVar 0 B₄)) := by rw [h3c, h0c]
          _ = _ := by ring
      rw [hlhs, hB4_ev] at hspec
      have hrat := p0p1_ratio_on_om0_om3 c₀ c₁ w01 (x 0) (x 1) w12 w13 w14 w24 (x 2) hD0' hN3'
      have hfac : (w01 - w12) * (w12 - w13) * (w12 - w24) * (w14 - w24) *
          (c₂₄ * eval ![x 2, w14, w13, x 1, x 0, w01] B₂ -
           c₁ * eval ![x 2, w14, w13, x 1, x 0, w01] om6P0 -
           c₀ * eval ![x 2, w14, w13, x 1, x 0, w01] om6P1) = 0 := by
        have hw2e : wLow2 wStar = ![x 2, w14, w13, x 1, x 0, w01] := by ext i; fin_cases i <;> rfl
        dsimp only at hrat; rw [show wLow2 _ = ![x 2, w14, w13, x 1, x 0, w01] by ext i; fin_cases i <;> rfl] at hrat
        linear_combination -hspec + hrat
      have hdiff0 := (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h0112) (sub_ne_zero.mpr h1213))
          (sub_ne_zero.mpr (Ne.symm hw12))) (sub_ne_zero.mpr (Ne.symm hw14)))
      simp only [Pdiff, map_sub, map_mul, eval_C, eval_aeval_eq]
      have he (Q : MvPolynomial (Fin 6) K) :
          eval (fun i ↦ eval x (![X 2, C w14, C w13, X 1, X 0, C w01] i)) Q =
          eval ![x 2, w14, w13, x 1, x 0, w01] Q :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
      rw [he, he, he]; exact hdiff0
    refine ⟨?_, hall⟩
    intro hc0
    -- If `c₂₄ = 0`, then `c₁ p₀ + c₀ p₁ = 0` at `![w34, w14, w13, w04, w03, w01]` for all `w03, w04, w34`!
    -- At `w04 = w14, w03 = w13 + 1, w34 = w14 + 1`: `p₁ = 0` and `p₀ = -(w01 - w14) ≠ 0` ⇒ `c₁ = 0`!
    -- At `w03 = w13, w04 = w14 + 1, w34 = w13 + 1`: `p₀ = 0` and `p₁ = -(w01 - w13) ≠ 0` ⇒ `c₀ = 0`!
    have h1 := hall (w13 + 1) w14 (w14 + 1)
    rw [hc0, zero_mul, eval_om6P0, eval_om6P1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h1
    have hc1z : c₁ = 0 := by
      have : -(w01 - w14) * c₁ = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr h0114))
    have h2 := hall w13 (w14 + 1) (w13 + 1)
    rw [hc0, zero_mul, eval_om6P0, eval_om6P1] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h2
    have hc0z : c₀ = 0 := by
      have : -(w01 - w13) * c₀ = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr h0113))
    rw [hc0z, hc1z, add_zero] at hc01; exact hc01 rfl
  -- Second `B₃` on ALL `(w02, w04, w24)` (direct from `hc₃₄` + `p0p1_ratio_on_om0_om2`!):
  have hB3_id : c₃₄ ≠ 0 ∧ ∀ w02 w04 w24 : K,
      c₃₄ * eval ![w24, w14, w12, w04, w02, w01] B₃ =
      c₀ * eval ![w24, w14, w12, w04, w02, w01] om6P0 +
      c₁ * eval ![w24, w14, w12, w04, w02, w01] om6P1 := by
    have hall : ∀ w02 w04 w24 : K,
        c₃₄ * eval ![w24, w14, w12, w04, w02, w01] B₃ =
        c₀ * eval ![w24, w14, w12, w04, w02, w01] om6P0 +
        c₁ * eval ![w24, w14, w12, w04, w02, w01] om6P1 := by
      let Pdiff : MvPolynomial (Fin 3) K :=
        C c₃₄ * aeval ![X 2, C w14, C w12, X 1, X 0, C w01] B₃ -
        C c₀ * aeval ![X 2, C w14, C w12, X 1, X 0, C w01] (om6P0 (K := K)) -
        C c₁ * aeval ![X 2, C w14, C w12, X 1, X 0, C w01] (om6P1 (K := K))
      suffices hP0 : Pdiff = 0 by
        intro w02 w04 w24
        have h1 := congrArg (MvPolynomial.eval ![w02, w04, w24]) hP0
        simp only [Pdiff, map_zero, map_sub, map_mul, eval_C, eval_aeval_eq] at h1
        have he (Q : MvPolynomial (Fin 6) K) :
            eval (fun i ↦ eval ![w02, w04, w24] (![X 2, C w14, C w12, X 1, X 0, C w01] i)) Q =
            eval ![w24, w14, w12, w04, w02, w01] Q :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [he, he, he] at h1; linear_combination h1
      let G3 : MvPolynomial (Fin 3) K := (X 1 - C w01) * (X 1 - C w14) * (X 2 - C w12)
      have hG3_ne : G3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, w01 + 1, 0]) h0; simp at this)
          (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, w14 + 1, 0]) h0; simp at this))
          (fun h0 ↦ by have := congrArg (MvPolynomial.eval ![0, 0, w12 + 1]) h0; simp at this)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun x hx ↦ ?_
      simp only [G3, map_mul, map_sub, eval_X, eval_C] at hx
      have hx101 : x 1 ≠ w01 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      have hx114 : x 1 ≠ w14 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      have hx212 : x 2 ≠ w12 := sub_ne_zero.mp (fun h0 ↦ hx (by simp [h0]))
      -- Choose `w34` outside `{w13, w14}` and avoiding `om0Den = 0` and the denominator of `w03`:
      -- `om0Den` is linear in `w34` with coeff `w14 - w12 ≠ 0`;
      -- `w03` solving `om2Num/om2Den = x 1` has denominator `-(w01 - x 1)*(w14 - w34) - (x 1 - w14)*(w13 - w34)`
      -- = `(w01 - w14)*w34 + (w13*(w14 - x 1) + w14*(x 1 - w01))` (linear in `w34` with coeff `w01 - w14 ≠ 0`!)!
      let q0 : Polynomial K :=
        Polynomial.C (w14 - w12) * Polynomial.X + Polynomial.C (w12 * w14 - w13 * w14 + w13 * x 2 - w14 * x 2)
      let qd : Polynomial K :=
        Polynomial.C (w01 - w14) * Polynomial.X + Polynomial.C (w13 * (w14 - x 1) + w14 * (x 1 - w01))
      have hq0_ne : q0 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0
        simp [q0] at this; exact h1214 (sub_eq_zero.mp this).symm
      have hqd_ne : qd ≠ 0 := fun h0 ↦ by
        have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0
        simp [qd] at this; exact h0114 (sub_eq_zero.mp this)
      let bad34 := ({w13, w14} : Finset K) ∪ q0.roots.toFinset ∪ qd.roots.toFinset
      obtain ⟨w34, hw34⟩ := bad34.finite_toSet.exists_notMem
      simp only [bad34, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Multiset.mem_toFinset, Polynomial.mem_roots hq0_ne, Polynomial.mem_roots hqd_ne,
        Polynomial.IsRoot, not_or] at hw34
      obtain ⟨⟨⟨hw34_13, hw34_14⟩, hD0⟩, hden03⟩ := hw34
      have hD0' : om0Den w01 w12 w13 w14 (x 2) w34 ≠ 0 := by
        intro h0; apply hD0; dsimp only [q0]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [om0Den] at h0; linear_combination h0
      let den03 : K := (w01 - x 1) * (w14 - w34) + (x 1 - w14) * (w13 - w34)
      have hden03' : den03 ≠ 0 := by
        intro h0; apply hden03; dsimp only [qd]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [den03] at h0; linear_combination -h0
      let w03 : K := ((w01 - x 1) * w13 * (w14 - w34) + w01 * (x 1 - w14) * (w13 - w34)) / den03
      have hN2' : om2Den w01 w03 w13 w14 w34 ≠ 0 := by
        have hfac : om2Den w01 w03 w13 w14 w34 =
            (w01 - w14) * (w01 - w13) * (w14 - w34) * (w13 - w34) / den03 := by
          dsimp only [om2Den, w03]; field_simp [hden03']; dsimp only [den03]; ring
        rw [hfac]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h0114) (sub_ne_zero.mpr h0113))
          (sub_ne_zero.mpr (Ne.symm hw34_14))) (sub_ne_zero.mpr (Ne.symm hw34_13))) hden03'
      have hN2_eq : om2Num w01 w03 w13 w14 w34 = x 1 * om2Den w01 w03 w13 w14 w34 := by
        dsimp only [om2Num, om2Den, w03]; field_simp [hden03']; dsimp only [den03]; ring
      have hspec := hc₃₄ (x 0) w03 (x 2) w34
      let wStar : Fin 10 → K :=
        ![w01, x 0, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
          w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) w34 / om0Den w01 w12 w13 w14 (x 2) w34, x 2, w34]
      have hlhs : om0Num w01 w12 w13 w14 (x 2) w34 * eval ![0, w13, w12, w03, x 0, w01] (pderiv 0 B₄) +
          om0Den w01 w12 w13 w14 (x 2) w34 * eval ![0, w13, w12, w03, x 0, w01] (evalZeroVar 0 B₄) =
          om0Den w01 w12 w13 w14 (x 2) w34 * eval (wLow4 wStar) B₄ := by
        have h1 := hB4_slot0 (om0Num w01 w12 w13 w14 (x 2) w34 / om0Den w01 w12 w13 w14 (x 2) w34) w13 w12 w03 (x 0) w01
        have hw4e : wLow4 wStar = ![om0Num w01 w12 w13 w14 (x 2) w34 / om0Den w01 w12 w13 w14 (x 2) w34,
            w13, w12, w03, x 0, w01] := by ext i; fin_cases i <;> rfl
        rw [hw4e, ← h1]
        have h0c := mul_div_cancel₀ (om0Num w01 w12 w13 w14 (x 2) w34) hD0'
        calc _ = (om0Den w01 w12 w13 w14 (x 2) w34 * (om0Num w01 w12 w13 w14 (x 2) w34 / om0Den w01 w12 w13 w14 (x 2) w34)) *
              eval ![0, w13, w12, w03, x 0, w01] (pderiv 0 B₄) +
              om0Den w01 w12 w13 w14 (x 2) w34 * eval ![0, w13, w12, w03, x 0, w01] (evalZeroVar 0 B₄) := by rw [h0c]
          _ = _ := by ring
      have hrhs : om2Num w01 w03 w13 w14 w34 * eval ![x 2, w14, w12, 0, x 0, w01] (pderiv 3 B₃) +
          om2Den w01 w03 w13 w14 w34 * eval ![x 2, w14, w12, 0, x 0, w01] (evalZeroVar 3 B₃) =
          om2Den w01 w03 w13 w14 w34 * eval ![x 2, w14, w12, x 1, x 0, w01] B₃ := by
        have hbe := congrArg (MvPolynomial.eval ![x 2, w14, w12, x 1, x 0, w01]) (eq_X_mul_pderiv_add_evalZeroVar (hB₃MA 3))
        rw [map_add, map_mul, eval_X] at hbe
        have hv3 : (![x 2, w14, w12, x 1, x 0, w01] : Fin 6 → K) 3 = x 1 := rfl
        rw [hv3] at hbe
        have hp (Q : MvPolynomial (Fin 6) K) (hnot : (3 : Fin 6) ∉ Q.vars) :
            eval ![x 2, w14, w12, x 1, x 0, w01] Q = eval ![x 2, w14, w12, 0, x 0, w01] Q :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₃MA 3)), hp _ (notMem_vars_evalZeroVar 3 B₃)] at hbe
        rw [hN2_eq, hbe]; ring
      rw [hlhs, hrhs, hB4_ev] at hspec
      have hrat := p0p1_ratio_on_om0_om2 c₀ c₁ w01 (x 0) w03 w12 w13 w14 (x 2) w34 hD0' hN2'
      have hw04_eq : om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34 = x 1 := by
        rw [hN2_eq, mul_div_cancel_right₀ _ hN2']
      have hw3e : wLow3 wStar = ![x 2, w14, w12, x 1, x 0, w01] := by
        ext i; fin_cases i <;> simp [wLow3, wStar, hw04_eq]
      dsimp only at hrat
      rw [show wLow3 ![w01, x 0, w03, om2Num w01 w03 w13 w14 w34 / om2Den w01 w03 w13 w14 w34,
          w12, w13, w14, om0Num w01 w12 w13 w14 (x 2) w34 / om0Den w01 w12 w13 w14 (x 2) w34, x 2, w34] =
          ![x 2, w14, w12, x 1, x 0, w01] from hw3e] at hrat
      have hfac : (w12 - w13) * om2Den w01 w03 w13 w14 w34 *
          (c₃₄ * eval ![x 2, w14, w12, x 1, x 0, w01] B₃ -
           c₀ * eval ![x 2, w14, w12, x 1, x 0, w01] om6P0 -
           c₁ * eval ![x 2, w14, w12, x 1, x 0, w01] om6P1) = 0 := by
        linear_combination -hspec + hrat
      have hdiff0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (sub_ne_zero.mpr h1213) hN2')
      simp only [Pdiff, map_sub, map_mul, eval_C, eval_aeval_eq]
      have he (Q : MvPolynomial (Fin 6) K) :
          eval (fun i ↦ eval x (![X 2, C w14, C w12, X 1, X 0, C w01] i)) Q =
          eval ![x 2, w14, w12, x 1, x 0, w01] Q :=
        eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
      rw [he, he, he]; exact hdiff0
    refine ⟨?_, hall⟩
    intro hc0
    have h1 := hall (w12 + 1) w14 (w14 + 1)
    rw [hc0, zero_mul, eval_om6P0, eval_om6P1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h1
    have hc0z : c₀ = 0 := by
      have : -(w01 - w14) * c₀ = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr h0114))
    have h2 := hall w12 (w14 + 1) (w12 + 1)
    rw [hc0, zero_mul, eval_om6P0, eval_om6P1] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h2
    have hc1z : c₁ = 0 := by
      have : -(w01 - w12) * c₁ = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr h0112))
    rw [hc0z, hc1z, add_zero] at hc01; exact hc01 rfl
  -- FINAL KILL: Fix ONE generic `(w03, w24, w34)` and parameterize `(r₂, r₄)` via Möbius `(w04, w02)`!
  obtain ⟨hc24_ne, hB2_eq⟩ := hB2_id
  obtain ⟨hc34_ne, hB3_eq⟩ := hB3_id
  -- Pick `w03 ∉ {w01, w13, w14}`, `w24 ∉ {w12, w14}`, `w34 ∉ {w13, w14}` with `om0Den ≠ 0`, `w23 ∉ {w12, w13}`!
  obtain ⟨w03, hw03⟩ := (({w01, w13, w14} : Finset K).finite_toSet).exists_notMem
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hw03
  obtain ⟨hw03_01, hw03_13, hw03_14⟩ := hw03
  obtain ⟨w24, hw24⟩ := (({w12, w14} : Finset K).finite_toSet).exists_notMem
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hw24
  obtain ⟨hw24_12, hw24_14⟩ := hw24
  -- `om0Den(w34) = (w14 - w12)*w34 + ...` (coeff ≠ 0); `om0Num - w12*om0Den` vanishes iff `w34 = w14`;
  -- `om0Num - w13*om0Den` vanishes iff `w34 = w13`!
  let q_om0 : Polynomial K :=
    Polynomial.C (w14 - w12) * Polynomial.X + Polynomial.C (w12 * w14 - w13 * w14 + w13 * w24 - w14 * w24)
  have hqom0_ne : q_om0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0
    simp [q_om0] at this; exact h1214 (sub_eq_zero.mp this).symm
  obtain ⟨w34, hw34⟩ := (({w13, w14} : Finset K) ∪ q_om0.roots.toFinset).finite_toSet.exists_notMem
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Multiset.mem_toFinset, Polynomial.mem_roots hqom0_ne, Polynomial.IsRoot, not_or] at hw34
  obtain ⟨⟨hw34_13, hw34_14⟩, hD0_not⟩ := hw34
  have hD0 : om0Den w01 w12 w13 w14 w24 w34 ≠ 0 := by
    intro h0; apply hD0_not; dsimp only [q_om0]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [om0Den] at h0; linear_combination h0
  let w23 : K := om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34
  have hw23_12 : w23 ≠ w12 := by
    intro h0
    have h1 : om0Num w01 w12 w13 w14 w24 w34 - w12 * om0Den w01 w12 w13 w14 w24 w34 = 0 := by
      dsimp only [w23] at h0; rw [div_eq_iff hD0] at h0; linear_combination h0
    have hfac : (w12 - w13) * (w12 - w24) * (w14 - w34) = 0 := by
      dsimp only [om0Num, om0Den] at h1; linear_combination -h1
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1213) (sub_ne_zero.mpr (Ne.symm hw24_12)))
      (sub_ne_zero.mpr (Ne.symm hw34_14)) hfac
  have hw23_13 : w23 ≠ w13 := by
    intro h0
    have h1 : om0Num w01 w12 w13 w14 w24 w34 - w13 * om0Den w01 w12 w13 w14 w24 w34 = 0 := by
      dsimp only [w23] at h0; rw [div_eq_iff hD0] at h0; linear_combination h0
    have hfac : -(w12 - w13) * (w14 - w24) * (w13 - w34) = 0 := by
      dsimp only [om0Num, om0Den] at h1; linear_combination h1
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1213)) (sub_ne_zero.mpr (Ne.symm hw24_14)))
      (sub_ne_zero.mpr (Ne.symm hw34_13)) hfac
  -- Compute the Möbius pole exclusions `b₂`, `b₄`:
  let a2_mob : K := -(w03 - w13) * (w14 - w34)
  let c2_mob : K := (w01 - w03) * (w13 - w34)
  let b₂ : K := a2_mob / c2_mob
  let a4_mob : K := (w01 - w03) * (w13 - w23)
  let c4_mob : K := -(w03 - w13) * (w12 - w23)
  let b₄ : K := a4_mob / c4_mob
  have hc2_ne : c2_mob ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hw03_01)) (sub_ne_zero.mpr (Ne.symm hw34_13))
  have hc4_ne : c4_mob ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw03_13)) (sub_ne_zero.mpr (Ne.symm hw23_12))
  have ha2_ne : a2_mob ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw03_13)) (sub_ne_zero.mpr (Ne.symm hw34_14))
  have ha4_ne : a4_mob ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hw03_01)) (sub_ne_zero.mpr (Ne.symm hw23_13))
  -- Apply `homog_eq_zero_of_p0p1_quadric` to `specF ![w01, w12, w13, w14]`!
  apply hFu
  refine homog_eq_zero_of_p0p1_quadric (hspecF_hom ![w01, w12, w13, w14]) hc01
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hα₂ hc24_ne))
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hα₃ hc34_ne))
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hα₄)
    (b₂ := b₂) (b₄ := b₄) ?_
  intro r₂ r₄ hr2 hr4 hr24 hrb2 hrb4
  have hden2 : a2_mob - r₂ * c2_mob ≠ 0 := fun h0 ↦ hrb2 (by
    dsimp only [b₂]; exact (eq_div_iff hc2_ne).mpr (by linear_combination -h0))
  have hden4 : a4_mob - r₄ * c4_mob ≠ 0 := fun h0 ↦ hrb4 (by
    dsimp only [b₄]; exact (eq_div_iff hc4_ne).mpr (by linear_combination -h0))
  let w04 : K := (w01 * a2_mob - r₂ * w14 * c2_mob) / (a2_mob - r₂ * c2_mob)
  let w02 : K := (w12 * a4_mob - r₄ * w01 * c4_mob) / (a4_mob - r₄ * c4_mob)
  let w : Fin 10 → K := ![w01, w02, w03, w04, w12, w13, w14, w23, w24, w34]
  have hw04_14 : w04 - w14 ≠ 0 := by
    have hfac : w04 - w14 = (w01 - w14) * a2_mob / (a2_mob - r₂ * c2_mob) := by
      dsimp only [w04]; field_simp [hden2]; ring
    rw [hfac]; exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h0114) ha2_ne) hden2
  have hw02_01 : w02 - w01 ≠ 0 := by
    have hfac : w02 - w01 = (w12 - w01) * a4_mob / (a4_mob - r₄ * c4_mob) := by
      dsimp only [w02]; field_simp [hden4]; ring
    rw [hfac]; exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h0112)) ha4_ne) hden4
  have hp1_2 : eval (wLow2 w) om6P1 ≠ 0 := by
    rw [eval_om6P1]
    have heq : (wLow2 w 5 - wLow2 w 4) * (wLow2 w 3 - wLow2 w 1) * (wLow2 w 2 - wLow2 w 0) =
        (w04 - w14) * c2_mob := by dsimp only [wLow2, w, c2_mob]; simp; ring
    rw [heq]; exact mul_ne_zero hw04_14 hc2_ne
  have hp0_2 : eval (wLow2 w) om6P0 = r₂ * eval (wLow2 w) om6P1 := by
    rw [eval_om6P0, eval_om6P1]
    have hmul : (a2_mob - r₂ * c2_mob) * w04 = w01 * a2_mob - r₂ * w14 * c2_mob :=
      mul_div_cancel₀ _ hden2
    refine mul_left_cancel₀ hden2 ?_
    have hL : (a2_mob - r₂ * c2_mob) * ((wLow2 w 5 - wLow2 w 3) * (wLow2 w 4 - wLow2 w 2) * (wLow2 w 1 - wLow2 w 0)) =
        (w01 * (a2_mob - r₂ * c2_mob) - (a2_mob - r₂ * c2_mob) * w04) * (-a2_mob) := by
      dsimp only [wLow2, w, a2_mob]; simp; ring
    have hR : (a2_mob - r₂ * c2_mob) * (r₂ * ((wLow2 w 5 - wLow2 w 4) * (wLow2 w 3 - wLow2 w 1) * (wLow2 w 2 - wLow2 w 0))) =
        r₂ * ((a2_mob - r₂ * c2_mob) * w04 - w14 * (a2_mob - r₂ * c2_mob)) * c2_mob := by
      dsimp only [wLow2, w, c2_mob]; simp; ring
    rw [hL, hR, hmul]; ring
  have hp1_4 : eval (wLow4 w) om6P1 ≠ 0 := by
    rw [eval_om6P1]
    have heq : (wLow4 w 5 - wLow4 w 4) * (wLow4 w 3 - wLow4 w 1) * (wLow4 w 2 - wLow4 w 0) =
        (w02 - w01) * c4_mob := by dsimp only [wLow4, w, c4_mob]; simp; ring
    rw [heq]; exact mul_ne_zero hw02_01 hc4_ne
  have hp0_4 : eval (wLow4 w) om6P0 = r₄ * eval (wLow4 w) om6P1 := by
    rw [eval_om6P0, eval_om6P1]
    have hmul : (a4_mob - r₄ * c4_mob) * w02 = w12 * a4_mob - r₄ * w01 * c4_mob :=
      mul_div_cancel₀ _ hden4
    refine mul_left_cancel₀ hden4 ?_
    have hL : (a4_mob - r₄ * c4_mob) * ((wLow4 w 5 - wLow4 w 3) * (wLow4 w 4 - wLow4 w 2) * (wLow4 w 1 - wLow4 w 0)) =
        ((a4_mob - r₄ * c4_mob) * w02 - w12 * (a4_mob - r₄ * c4_mob)) * a4_mob := by
      dsimp only [wLow4, w, a4_mob]; simp; ring
    have hR : (a4_mob - r₄ * c4_mob) * (r₄ * ((wLow4 w 5 - wLow4 w 4) * (wLow4 w 3 - wLow4 w 1) * (wLow4 w 2 - wLow4 w 0))) =
        r₄ * ((a4_mob - r₄ * c4_mob) * w02 - w01 * (a4_mob - r₄ * c4_mob)) * c4_mob := by
      dsimp only [wLow4, w, c4_mob]; simp; ring
    rw [hL, hR, hmul]; ring
  have hp1_3 : eval (wLow3 w) om6P1 ≠ 0 := by
    rw [eval_om6P1]
    have heq : (wLow3 w 5 - wLow3 w 4) * (wLow3 w 3 - wLow3 w 1) * (wLow3 w 2 - wLow3 w 0) =
        -(w02 - w01) * (w04 - w14) * (w12 - w24) := by dsimp only [wLow3, w]; simp
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw02_01) hw04_14) (sub_ne_zero.mpr (Ne.symm hw24_12))
  have hp0_3 : eval (wLow3 w) om6P0 = (r₂ * r₄) * eval (wLow3 w) om6P1 := by
    have hmult := p0_p1_mult_identity_on_om0 w01 w02 w03 w04 w12 w13 w14 w24 w34 hD0
    dsimp only at hmult
    have hw_eq : ![w01, w02, w03, w04, w12, w13, w14,
        om0Num w01 w12 w13 w14 w24 w34 / om0Den w01 w12 w13 w14 w24 w34, w24, w34] = w := rfl
    rw [hw_eq, hp0_2, hp0_4] at hmult
    have hfac : eval (wLow2 w) om6P1 * eval (wLow4 w) om6P1 *
        (eval (wLow3 w) om6P0 - (r₂ * r₄) * eval (wLow3 w) om6P1) = 0 := by linear_combination -hmult
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1_2 hp1_4))
  have hom0 : eval (wLow0 w) omega6Poly = 0 :=
    eval_om0_eq_zero_of_div w01 w02 w03 w04 w12 w13 w14 w24 w34 hD0
  have hom2_eq : eval (wLow2 w) omega6Poly = (r₂ - 1) * eval (wLow2 w) om6P1 := by
    rw [← om6P0_sub_om6P1, map_sub, hp0_2]; ring
  have hom3_eq : eval (wLow3 w) omega6Poly = (r₂ * r₄ - 1) * eval (wLow3 w) om6P1 := by
    rw [← om6P0_sub_om6P1, map_sub, hp0_3]; ring
  have hom4_eq : eval (wLow4 w) omega6Poly = (r₄ - 1) * eval (wLow4 w) om6P1 := by
    rw [← om6P0_sub_om6P1, map_sub, hp0_4]; ring
  have hom2 : eval (wLow2 w) omega6Poly ≠ 0 := by
    rw [hom2_eq]; exact mul_ne_zero (sub_ne_zero.mpr hr2) hp1_2
  have hom3 : eval (wLow3 w) omega6Poly ≠ 0 := by
    rw [hom3_eq]; exact mul_ne_zero (sub_ne_zero.mpr hr24) hp1_3
  have hom4 : eval (wLow4 w) omega6Poly ≠ 0 := by
    rw [hom4_eq]; exact mul_ne_zero (sub_ne_zero.mpr hr4) hp1_4
  have hv := hvan w hom0 hom2 hom3 hom4
  rw [← hspecF_eval] at hv
  have hvec : ![-(1 : K) / (α₂ * c₂₄) * ((c₁ * r₂ + c₀) / (r₂ - 1)),
      -(1 : K) / (α₃ * c₃₄) * ((c₀ * (r₂ * r₄) + c₁) / (r₂ * r₄ - 1)),
      -(1 : K) / α₄ * ((c₀ * r₄ + c₁) / (r₄ - 1))] =
      ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
        -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
        -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)] := by
    ext i; fin_cases i
    · change -(1 : K) / (α₂ * c₂₄) * ((c₁ * r₂ + c₀) / (r₂ - 1)) =
          -eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly)
      have h2 : eval (wLow2 w) B₂ = (c₁ * eval (wLow2 w) om6P0 + c₀ * eval (wLow2 w) om6P1) / c₂₄ :=
        (eq_div_iff hc24_ne).mpr (by rw [mul_comm]; exact hB2_eq w03 w04 w34)
      rw [h2, hom2_eq, hp0_2]
      field_simp [hα₂, hc24_ne, sub_ne_zero.mpr hr2, hp1_2]
    · change -(1 : K) / (α₃ * c₃₄) * ((c₀ * (r₂ * r₄) + c₁) / (r₂ * r₄ - 1)) =
          -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly)
      have h3 : eval (wLow3 w) B₃ = (c₀ * eval (wLow3 w) om6P0 + c₁ * eval (wLow3 w) om6P1) / c₃₄ :=
        (eq_div_iff hc34_ne).mpr (by rw [mul_comm]; exact hB3_eq w02 w04 w24)
      rw [h3, hom3_eq, hp0_3]
      field_simp [hα₃, hc34_ne, sub_ne_zero.mpr hr24, hp1_3]
    · change -(1 : K) / α₄ * ((c₀ * r₄ + c₁) / (r₄ - 1)) =
          -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)
      rw [hB4_ev, hom4_eq, hp0_4]
      field_simp [hα₄, sub_ne_zero.mpr hr4, hp1_4]
  rw [hvec]; exact hv

end Omega6TripleKill

/-! ## 3. Free-`W₁` Leaf `(α)` Wronskian Collapse on `V(Ω₆(w_{-j₀}))` -/

section FreeW1LeafAlphaWronskian

variable {K : Type*} [Field K]

/-- Overwrite the 4 weight-1 vertices of `lower j₀` (`w.1 j₀ = false ∧ weight = 1`) by `x₁`,
leaving `e_{j₀}` (the unique weight-1 vertex with `w.1 j₀ = true`) **COMPLETELY FREE**! -/
def w1DiagFreeOf (j₀ : Fin 5) (x₀ x₁ e : K) (a : InitialData 4 K) : InitialData 4 K :=
  fun w ↦
    if Cube.weight w.1 = 0 then x₀
    else if Cube.weight w.1 = 1 then if w.1 j₀ then e else x₁
    else a w

/-- Upper-face evaluation profile at `a' = w1DiagFreeOf j₀ x₀ x₁ e a` (substituting `Z_k = -lowerB4 k / lowerA4 k`
for all `k ≠ j₀`, and `0` at `k = j₀` which is unused by `wronskianSub P (w3Sub (dIdx i j₀))`!). -/
noncomputable def leafAlphaFreeUpperProf (P : MvPolynomial (Vertex 4) K) (j₀ : Fin 5)
    (a' : InitialData 4 K) (i : Fin 5) : NonTop4 → K :=
  fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a' ⟨_, hw⟩
    else
      let k := missCoord (Fin.insertNth i true v.1)
      if k = j₀ then 0
      else -eval a' (lowerB4 (polyFn P) k) / eval a' (lowerA4 (polyFn P) k)

/-- **Free-`W₁` Leaf `(α)` Wronskian Collapse on `V(Ω₆(w_{-j₀}))`:**
Directly from `LeafAlphaPoleStep.omega6_dvd_M0_of_leafAlpha` and `leafAlphaBezoutPair_identity`!
With `e_{j₀} = e` completely FREE and the 4 weight-1 vertices of `lower j₀` equal to `x₁`,
at ANY `(x₀, x₁, e, a)` where `Ω₆(lowerW2 a j₀) = 0`, `α(x₀, x₁, lowerW3 a j₀) ≠ 0`, and
`lowerA4 k ≠ 0` for all `k ≠ j₀`:
`W_{Y_{dIdx i j₀}}(P)(upper i)` annihilates BOTH `A(upper j₀)` AND `B(upper j₀)`! -/
theorem leafAlpha_freeW1_wronskian_on_V_omega6 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0)
    {j₀ i : Fin 5} (hji : j₀ ≠ i)
    (x₀ x₁ e : K) (a : InitialData 4 K)
    (hom0 : eval (lowerW2 a j₀) omega6Poly = 0)
    (hα0 : eval (Sum.elim ![x₀, x₁] (lowerW3 a j₀)) (w1DiagAlpha P) ≠ 0)
    (hlowA_ne : ∀ k : Fin 5, k ≠ j₀ →
      eval (w1DiagFreeOf j₀ x₀ x₁ e a) (lowerA4 (polyFn P) k) ≠ 0) :
    let a' := w1DiagFreeOf j₀ x₀ x₁ e a
    eval (leafAlphaFreeUpperProf P j₀ a' i) (wronskianSub P (w3Sub (dIdx i j₀))) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topASub P) = 0 ∧
    eval (leafAlphaFreeUpperProf P j₀ a' i) (wronskianSub P (w3Sub (dIdx i j₀))) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topBSub P) = 0 := by
  intro a'
  obtain ⟨qM, hqM⟩ := omega6_dvd_M0_of_leafAlpha h hS0 hS1 hS2 hS3 hα_ne hji
  -- Also deduce `p0 ∣ aeval (w1DiagLowerSub j₀) (leafAlphaBezoutNPair P j₀ i)` from `leafAlphaBezoutPair_identity`!
  let p0 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub j₀) omega6W2
  have hp0_prime : Prime p0 :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_rename_of_injective (lowerInitSub_injective j₀) irreducible_omega6W2)
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Evaluate `aeval (w1DiagLowerSub j₀)` on `lowerA4 j₀` and `lowerB4 j₀`:
  let αLiftMap : (Fin 2 ⊕ Fin 4) → InitialVertex 4 := fun s ↦
    match s with
    | Sum.inl k => if k = 0 then lowerInitSub j₀ v0Sub else lowerInitSub j₀ lagW1_0
    | Sum.inr m => lowerInitSub j₀ (w3Sub m)
  have hlowAB_diag (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v, Q.degreeOf v ≤ 1)
      (Qα : MvPolynomial (Fin 2 ⊕ Fin 4) K)
      (hfac : ∀ x₀' x₁' w y, eval (w1DiagProfile x₀' x₁' w y) Q = eval (Sum.elim ![x₀', x₁'] y) Qα * eval w omega6Poly) :
      aeval (w1DiagLowerSub (K := K) j₀) (rename (lowerInitSub j₀) Q) = p0 * rename αLiftMap Qα := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0) fun b _ ↦ ?_)
    rw [map_sub, map_mul, eval_aeval_eq, eval_rename]
    let bx₀ := b (lowerInitSub j₀ v0Sub)
    let bx₁ := b (lowerInitSub j₀ lagW1_0)
    let bw : Fin 6 → K := fun k ↦ b (lowerInitSub j₀ (lagW2Sub k))
    let byy : Fin 4 → K := fun m ↦ b (lowerInitSub j₀ (w3Sub m))
    have hprof : ((fun w' ↦ eval b (w1DiagLowerSub j₀ w')) ∘ lowerInitSub j₀) = w1DiagProfile bx₀ bx₁ bw byy := by
      funext v
      have hj0_false : (lowerInitSub j₀ v).1 j₀ = false := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, (lowerInitSub j' u).1 j' = false := by decide
        exact this j₀ v
      have hwt : Cube.weight (lowerInitSub j₀ v).1 = Cube.weight v.1 := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, Cube.weight (lowerInitSub j' u).1 = Cube.weight u.1 := by decide
        exact this j₀ v
      dsimp only [Function.comp_apply, w1DiagLowerSub, w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · have hv0 : v = v0Sub := by
          have : ∀ u : NonTop4, Cube.weight u.1 = 0 → u = v0Sub := by decide
          exact this v hw0
        subst hv0; simp [show Cube.weight v0Sub.1 = 0 by decide, hwt, bx₀]
      · by_cases hw1 : Cube.weight v.1 = 1
        · simp [hw1, hwt, hj0_false, bx₁]
        · by_cases hw2 : Cube.weight v.1 = 2
          · simp only [hw2, hwt, hj0_false, ↓reduceIte, bw]
            rw [ite_eq_right (by decide : ¬ (2 = 1 ∧ True)), eval_X]
            congr 1; congr 1; apply Subtype.ext
            have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
            exact this v.1 hw2
          · have hw3 : Cube.weight v.1 = 3 := by
              have : ∀ u : NonTop4, Cube.weight u.1 ≠ 0 → Cube.weight u.1 ≠ 1 → Cube.weight u.1 ≠ 2 → Cube.weight u.1 = 3 := by decide
              exact this v hw0 hw1 hw2
            simp only [hw0, hw1, hw2, hwt, hj0_false, ↓reduceIte, byy]
            rw [ite_eq_right (by decide : ¬ (False ∧ True)), eval_X]
            congr 1; congr 1; apply Subtype.ext
            have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
            exact this v.1 hw3
    rw [hprof, hfac bx₀ bx₁ bw byy]
    have hp0_ev : eval b p0 = eval bw omega6Poly := by
      dsimp only [p0, omega6W2]; rw [eval_rename, eval_rename]; rfl
    have hα_ev : eval b (rename αLiftMap Qα) = eval (Sum.elim ![bx₀, bx₁] byy) Qα := by
      rw [eval_rename]
      refine congrArg (fun g ↦ eval g Qα) (funext fun s ↦ ?_)
      cases s with | inl k => fin_cases k <;> simp [αLiftMap, bx₀, bx₁] | inr m => simp [αLiftMap, byy]
    rw [hp0_ev, hα_ev]; ring
  have hlowA_diag : aeval (w1DiagLowerSub (K := K) j₀) (lowerA4 (polyFn P) j₀) = p0 * rename αLiftMap (w1DiagAlpha P) := by
    rw [lowerA4_eq_rename_topASub h.multiAffine j₀]
    exact hlowAB_diag (topASub P) hA1 (w1DiagAlpha P) fun x₀' x₁' w y ↦ by
      rw [eval_w1DiagAlpha]
      exact w1Diag_eq_mul_omega6 hA1 x₀' x₁' y
        (fun t w3 w4 w5 ↦ (hS0 x₀' x₁' t w3 w4 w5 y).1)
        (fun t w1 w2 w5 ↦ (hS1 x₀' x₁' t w1 w2 w5 y).1)
        (fun t w0 w2 w4 ↦ (hS2 x₀' x₁' t w0 w2 w4 y).1)
        (fun t w0 w1 w3 ↦ (hS3 x₀' x₁' t w0 w1 w3 y).1) w
  have hlowB_diag : aeval (w1DiagLowerSub (K := K) j₀) (lowerB4 (polyFn P) j₀) = p0 * rename αLiftMap (w1DiagBeta P) := by
    rw [lowerB4_eq_rename_topBSub h.multiAffine j₀]
    exact hlowAB_diag (topBSub P) hB1 (w1DiagBeta P) fun x₀' x₁' w y ↦ by
      rw [eval_w1DiagBeta]
      exact w1Diag_eq_mul_omega6 hB1 x₀' x₁' y
        (fun t w3 w4 w5 ↦ (hS0 x₀' x₁' t w3 w4 w5 y).2)
        (fun t w1 w2 w5 ↦ (hS1 x₀' x₁' t w1 w2 w5 y).2)
        (fun t w0 w2 w4 ↦ (hS2 x₀' x₁' t w0 w2 w4 y).2)
        (fun t w0 w1 w3 ↦ (hS3 x₀' x₁' t w0 w1 w3 y).2) w
  -- From `M0 * (p0 * β) = N0 * (p0 * α)` and `M0 = p0 * qM`, cancel `p0` ⇒ `N0 * α = p0 * (qM * β)`!
  have hN0_rel : aeval (w1DiagLowerSub (K := K) j₀) (leafAlphaBezoutNPair P j₀ i) * rename αLiftMap (w1DiagAlpha P) =
      p0 * (qM * rename αLiftMap (w1DiagBeta P)) := by
    have hid := congrArg (aeval (w1DiagLowerSub (K := K) j₀)) (leafAlphaBezoutPair_identity h hji)
    rw [map_mul, map_mul, hlowA_diag, hlowB_diag, hqM] at hid
    have hmul : p0 * (aeval (w1DiagLowerSub (K := K) j₀) (leafAlphaBezoutNPair P j₀ i) * rename αLiftMap (w1DiagAlpha P) -
        p0 * (qM * rename αLiftMap (w1DiagBeta P))) = 0 := by linear_combination -hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp0_prime.ne_zero)
  -- `w1DiagLowerSub j₀` fixes `a'`!
  have hdiag_a' : (fun w ↦ eval a' (w1DiagLowerSub (K := K) j₀ w)) = a' := by
    funext w; dsimp only [w1DiagLowerSub]
    split_ifs with hc
    · rw [eval_X]
      have hw1 : Cube.weight (lowerInitSub j₀ lagW1_0).1 = 1 := by
        have : ∀ j' : Fin 5, Cube.weight (lowerInitSub j' lagW1_0).1 = 1 := by decide
        exact this j₀
      have hj0f : (lowerInitSub j₀ lagW1_0).1 j₀ = false := by
        have : ∀ j' : Fin 5, (lowerInitSub j' lagW1_0).1 j' = false := by decide
        exact this j₀
      simp [a', w1DiagFreeOf, hc.1, hc.2, hw1, hj0f]
    · exact eval_X w
  have hp0_a' : eval a' p0 = 0 := by
    dsimp only [p0, omega6W2]; rw [eval_rename, eval_rename]
    have heq : ((a' ∘ lowerInitSub j₀) ∘ lagW2Sub) = lowerW2 a j₀ := by
      funext s
      have hw2 : Cube.weight (lowerInitSub j₀ (lagW2Sub s)).1 = 2 := by
        have : ∀ j' : Fin 5, ∀ s' : Fin 6, Cube.weight (lowerInitSub j' (lagW2Sub s')).1 = 2 := by decide
        exact this j₀ s
      simp [a', w1DiagFreeOf, lowerW2, hw2]
    rw [heq]; exact hom0
  have hM0_ev : eval a' (leafAlphaBezoutMPair P j₀ i) = 0 := by
    have h1 := congrArg (MvPolynomial.eval a') hqM
    rw [eval_aeval_eq, hdiag_a', map_mul, hp0_a', zero_mul] at h1; exact h1
  have hN0_ev : eval a' (leafAlphaBezoutNPair P j₀ i) = 0 := by
    have h1 := congrArg (MvPolynomial.eval a') hN0_rel
    rw [map_mul, eval_aeval_eq, hdiag_a', map_mul, hp0_a', zero_mul] at h1
    have hα_a' : eval a' (rename αLiftMap (w1DiagAlpha P)) ≠ 0 := by
      rw [eval_rename]
      have harg : (a' ∘ αLiftMap) = Sum.elim ![x₀, x₁] (lowerW3 a j₀) := by
        funext s; cases s with
        | inl k =>
          fin_cases k
          · have hw0 : Cube.weight (lowerInitSub j₀ v0Sub).1 = 0 := by
              have : ∀ j' : Fin 5, Cube.weight (lowerInitSub j' v0Sub).1 = 0 := by decide
              exact this j₀
            simp [αLiftMap, a', w1DiagFreeOf, hw0]
          · have hw1 : Cube.weight (lowerInitSub j₀ lagW1_0).1 = 1 := by
              have : ∀ j' : Fin 5, Cube.weight (lowerInitSub j' lagW1_0).1 = 1 := by decide
              exact this j₀
            have hj0f : (lowerInitSub j₀ lagW1_0).1 j₀ = false := by
              have : ∀ j' : Fin 5, (lowerInitSub j' lagW1_0).1 j' = false := by decide
              exact this j₀
            simp [αLiftMap, a', w1DiagFreeOf, hw1, hj0f]
        | inr m =>
          have hw3 : Cube.weight (lowerInitSub j₀ (w3Sub m)).1 = 3 := by
            have : ∀ j' : Fin 5, ∀ m' : Fin 4, Cube.weight (lowerInitSub j' (w3Sub m')).1 = 3 := by decide
            exact this j₀ m
          have hw0' : Cube.weight (lowerInitSub j₀ (w3Sub m)).1 ≠ 0 := by omega
          have hw1' : Cube.weight (lowerInitSub j₀ (w3Sub m)).1 ≠ 1 := by omega
          dsimp only [Function.comp_apply, αLiftMap, a', w1DiagFreeOf, Sum.elim_inr, lowerW3]
          rw [ite_eq_right hw0', ite_eq_right hw1']; rfl
      rwa [harg]
    exact (mul_eq_zero.mp h1).resolve_right hα_a'
  -- Unpack `hM0_ev` and `hN0_ev` via `eval_clearedUpperPair` and `eval_upperAB4_of_lowerA4_ne_zero`!
  let w3ij := w3Sub (dIdx i j₀)
  have hpdA_MA : ∀ v : NonTop4, (pderiv w3ij (topASub P)).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le' w3ij v _).trans (hA1 v)
  have hpdB_MA : ∀ v : NonTop4, (pderiv w3ij (topBSub P)).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le' w3ij v _).trans (hB1 v)
  have hev0_MA (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v, Q.degreeOf v ≤ 1) :
      ∀ v : NonTop4, (evalZeroVar w3ij Q).degreeOf v ≤ 1 := fun v ↦ by
    by_cases hv : v = w3ij
    · subst hv
      have h0 : (evalZeroVar w3ij Q).degreeOf w3ij = 0 :=
        Classical.byContradiction fun hne ↦ notMem_vars_evalZeroVar w3ij Q
          (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      omega
    · have hsub : evalZeroVar w3ij Q = Q - X w3ij * pderiv w3ij Q := by
        linear_combination -(eq_X_mul_pderiv_add_evalZeroVar (hQ1 w3ij))
      rw [hsub, sub_eq_add_neg]; refine (degreeOf_add_le v _ _).trans (max_le (hQ1 v) ?_)
      rw [degreeOf_neg]; refine (degreeOf_mul_le v _ _).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne hv, zero_add]
      exact (degreeOf_pderiv_le' w3ij v Q).trans (hQ1 v)
  have hsucc_ne (k : Fin 4) (hk : k ≠ dIdx i j₀) : i.succAbove k ≠ j₀ := fun heq ↦ by
    have : ∀ i' j' : Fin 5, i' ≠ j' → ∀ k' : Fin 4, i'.succAbove k' = j' → k' = dIdx i' j' := by decide
    exact hk (this i j₀ hji.symm k heq)
  have hprof_j0 :
      (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4 then a' ⟨_, hw⟩
        else -eval a' (lowerB4 (polyFn P) (missCoord (Fin.insertNth j₀ true v.1))) /
              eval a' (lowerA4 (polyFn P) (missCoord (Fin.insertNth j₀ true v.1)))) =
      leafAlphaFreeUpperProf P j₀ a' j₀ := by
    funext v; dsimp only [leafAlphaFreeUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth j₀ true v.1) < 4
    · simp [hw]
    · have hkj : missCoord (Fin.insertNth j₀ true v.1) ≠ j₀ := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth j' true u.1) < 4 →
            missCoord (Fin.insertNth j' true u.1) ≠ j' := by decide
        exact this j₀ v hw
      simp [hw, hkj]
  have hprof_i {Q : MvPolynomial NonTop4 K} (hnot : w3ij ∉ Q.vars) :
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a' ⟨_, hw⟩
        else -eval a' (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
              eval a' (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) Q =
      eval (leafAlphaFreeUpperProf P j₀ a' i) Q := by
    refine eval_congr_vars fun v hv ↦ ?_; dsimp only [leafAlphaFreeUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth i true v.1) < 4
    · simp [hw]
    · have hkj : missCoord (Fin.insertNth i true v.1) ≠ j₀ := fun heq ↦ by
        have hv_eq : v = w3ij := by
          have : ∀ i' j' : Fin 5, i' ≠ j' → ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth i' true u.1) < 4 →
              missCoord (Fin.insertNth i' true u.1) = j' → u = w3Sub (dIdx i' j') := by decide
          exact this i j₀ hji.symm v hw heq
        exact hnot (hv_eq ▸ hv)
      simp [hw, hkj]
  have hp1 : (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a' (lowerA4 (polyFn P) (i.succAbove k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA_ne _ (hsucc_ne k (Finset.ne_of_mem_erase hk))
  have hp2 : (∏ k ∈ Finset.univ.erase j₀, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA_ne k (Finset.ne_of_mem_erase hk)
  rw [leafAlphaBezoutMPair, map_sub, map_mul, map_mul,
    eval_clearedUpperPair hji.symm hpdA_MA (notMem_vars_pderiv_of_degreeOf_le_one (hA1 w3ij)) a' (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_clearedUpperPair hji.symm hpdB_MA (notMem_vars_pderiv_of_degreeOf_le_one (hB1 w3ij)) a' (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_upperA4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    eval_upperB4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    hprof_j0, hprof_i (notMem_vars_pderiv_of_degreeOf_le_one (hA1 w3ij)),
    hprof_i (notMem_vars_pderiv_of_degreeOf_le_one (hB1 w3ij))] at hM0_ev
  rw [leafAlphaBezoutNPair, map_sub, map_mul, map_mul,
    eval_clearedUpperPair hji.symm (hev0_MA _ hA1) (notMem_vars_evalZeroVar w3ij _) a' (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_clearedUpperPair hji.symm (hev0_MA _ hB1) (notMem_vars_evalZeroVar w3ij _) a' (fun k hk ↦ hlowA_ne _ (hsucc_ne k hk)),
    eval_upperA4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    eval_upperB4_of_lowerA4_ne_zero h.multiAffine a' j₀ hlowA_ne,
    hprof_j0, hprof_i (notMem_vars_evalZeroVar w3ij _),
    hprof_i (notMem_vars_evalZeroVar w3ij _)] at hN0_ev
  have hM_fac :
      ((∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a' (lowerA4 (polyFn P) (i.succAbove k))) *
       (∏ k ∈ Finset.univ.erase j₀, eval a' (lowerA4 (polyFn P) k))) *
      (eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topASub P)) *
        eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topBSub P) -
       eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topBSub P)) *
        eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topASub P)) = 0 := by
    linear_combination hM0_ev
  have hN_fac :
      ((∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a' (lowerA4 (polyFn P) (i.succAbove k))) *
       (∏ k ∈ Finset.univ.erase j₀, eval a' (lowerA4 (polyFn P) k))) *
      (eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topASub P)) *
        eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topBSub P) -
       eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topBSub P)) *
        eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topASub P)) = 0 := by
    linear_combination hN0_ev
  have hM_eq : eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topASub P)) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topBSub P) -
      eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topBSub P)) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topASub P) = 0 :=
    (mul_eq_zero.mp hM_fac).resolve_left (mul_ne_zero hp1 hp2)
  have hN_eq : eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topASub P)) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topBSub P) -
      eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topBSub P)) *
      eval (leafAlphaFreeUpperProf P j₀ a' j₀) (topASub P) = 0 :=
    (mul_eq_zero.mp hN_fac).resolve_left (mul_ne_zero hp1 hp2)
  -- Since `leafAlphaFreeUpperProf P j₀ a' i w3ij = 0`, `eval _ Q = eval _ (evalZeroVar w3ij Q)`!
  have hw3ij_zero : leafAlphaFreeUpperProf P j₀ a' i w3ij = 0 := by
    dsimp only [leafAlphaFreeUpperProf, w3ij, w3Sub]
    have hnot : ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4 := by
      have : ∀ i' j' : Fin 5, ¬ Cube.weight (Fin.insertNth i' true (lagW3 (dIdx i' j'))) < 4 := by decide
      exact this i j₀
    have hmc : missCoord (Fin.insertNth i true (lagW3 (dIdx i j₀))) = j₀ := by
      have : ∀ i' j' : Fin 5, i' ≠ j' → missCoord (Fin.insertNth i' true (lagW3 (dIdx i' j'))) = j' := by decide
      exact this i j₀ hji.symm
    simp [hnot, hmc]
  have hev_eq (Q : MvPolynomial NonTop4 K) (hQ1 : Q.degreeOf w3ij ≤ 1) :
      eval (leafAlphaFreeUpperProf P j₀ a' i) Q =
      eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij Q) := by
    have h1 := congrArg (MvPolynomial.eval (leafAlphaFreeUpperProf P j₀ a' i)) (eq_X_mul_pderiv_add_evalZeroVar hQ1)
    rw [map_add, map_mul, eval_X, hw3ij_zero, zero_mul, zero_add] at h1; exact h1
  rw [wronskianSub, map_sub, map_mul, map_mul, hev_eq (topASub P) (hA1 w3ij), hev_eq (topBSub P) (hB1 w3ij)]
  constructor
  · linear_combination eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topASub P)) * hM_eq -
      eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topASub P)) * hN_eq
  · linear_combination eval (leafAlphaFreeUpperProf P j₀ a' i) (evalZeroVar w3ij (topBSub P)) * hM_eq -
      eval (leafAlphaFreeUpperProf P j₀ a' i) (pderiv w3ij (topBSub P)) * hN_eq

end FreeW1LeafAlphaWronskian

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
