module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDischarge
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Order2

/-!
# Foundations for Regime `I₁` Closure (`RegimeI1Helper`)

This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic,
arbitrary degree `d ≤ 16`) the core algebraic machinery for **Regime `I₁`** (`InRegimeI1 P`):

1. **`a1Poly P m`, `b1Poly P m`:** first-order `W₁`-partial derivatives of `topASub P` and
   `topBSub P` restricted to `{W₁ = x₁⁴}`, as polynomials in `(x₀, x₁, w, y) : Fin 2 ⊕ Fin 6 ⊕ Fin 4`.
2. **`sum_a1Poly_eq_zero`, `sum_b1Poly_eq_zero`:** `∑ m : Fin 4, a1Poly P m = 0` and
   `∑ m : Fin 4, b1Poly P m = 0` for every multiaffine `P` in `InRegimeI1 P`.
3. **`exists_a1Poly_or_b1Poly_ne_zero`:** NO `AllDegCandidate P` in `InRegimeI1 P` can have all
   8 first-order `W₁`-derivatives identically zero (discharged by `RegimeI1Order2`).
4. **`a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero`:** if `b1Poly P m ≠ 0`, then
   `a1Poly (invertPoly P) m ≠ 0` (reducing `InRegimeI1 P` to `∃ m, a1Poly P m ≠ 0`!).
5. **`w1Perturb_crossPoly4_zero`:** exact `ε → 0` cross-identity on the 5-cube `Q₅` under
   `W₁(Q₅) = x₁ + ε · u`: for EVERY `i, j : Fin 5`, whenever `A1_k ≠ 0` for all `k : Fin 5`,
   `A(upper_i^0) * B(upper_j^0) = B(upper_i^0) * A(upper_j^0)` where `Z_k = -B1_k / A1_k`!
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

section RegimeI1Helper

variable {K : Type*} [Field K]

/-- Coordinate specialization `NonTop4 → MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K` for `{W₁ = x₁⁴}`:
`Sum.inl 0` = `x₀`, `Sum.inl 1` = `x₁`, `Sum.inr (Sum.inl s)` = `w_s`, `Sum.inr (Sum.inr m)` = `y_m`. -/
def w1DiagMap : NonTop4 → MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K := fun v ↦
  if Cube.weight v.1 = 0 then X (Sum.inl 0)
  else if Cube.weight v.1 = 1 then X (Sum.inl 1)
  else if Cube.weight v.1 = 2 then X (Sum.inr (Sum.inl (lagW2Idx v.1)))
  else X (Sum.inr (Sum.inr (lagW3Idx v.1)))

/-- First-order `W₁`-partial derivative of `topASub P` restricted to `{W₁ = x₁⁴}`. -/
def a1Poly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K :=
  aeval w1DiagMap (pderiv (w1Sub m) (topASub P))

/-- First-order `W₁`-partial derivative of `topBSub P` restricted to `{W₁ = x₁⁴}`. -/
def b1Poly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K :=
  aeval w1DiagMap (pderiv (w1Sub m) (topBSub P))

/-- Point evaluation map corresponding to `w1DiagMap`. -/
def w1DiagPt (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) : Fin 2 ⊕ Fin 6 ⊕ Fin 4 → K :=
  Sum.elim ![x₀, x₁] (Sum.elim w y)

theorem eval_w1DiagMap_eq (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (R : MvPolynomial NonTop4 K) :
    eval (w1DiagPt x₀ x₁ w y) (aeval w1DiagMap R) = eval (w1DiagProfile x₀ x₁ w y) R := by
  rw [eval_aeval_eq]
  refine congrArg (fun g ↦ eval g R) ?_
  funext v
  dsimp only [w1DiagMap, w1DiagPt, w1DiagProfile]
  split_ifs <;> simp

theorem eval_a1Poly (P : MvPolynomial (Vertex 4) K) (m : Fin 4)
    (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
    eval (w1DiagPt x₀ x₁ w y) (a1Poly P m) =
      eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub m) (topASub P)) :=
  eval_w1DiagMap_eq x₀ x₁ w y _

theorem eval_b1Poly (P : MvPolynomial (Vertex 4) K) (m : Fin 4)
    (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
    eval (w1DiagPt x₀ x₁ w y) (b1Poly P m) =
      eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub m) (topBSub P)) :=
  eval_w1DiagMap_eq x₀ x₁ w y _

/-- `InRegimeI1 P` implies both `topASub P` and `topBSub P` vanish identically on `{W₁ = x₁⁴}`. -/
theorem eval_topABSub_w1Const_eq_zero_of_inRegimeI1 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) (x₁ : K) (f : NonTop4 → K) :
    eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (topASub P) = 0 ∧
    eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (topBSub P) = 0 := by
  let g : NonTop4 → K := fun v ↦ if Cube.weight v.1 = 1 then x₁ else f v
  have hP (t : K) : eval (extTop4 g t) P = 0 := by
    refine hI1 (extTop4 g t) fun v hv1 ↦ ?_
    have hv_ne : v ≠ top4V := fun h4 ↦ by
      have : Cube.weight v = 4 := by rw [h4]; decide
      omega
    have hw0_ne : (![true, false, false, false] : Vertex 4) ≠ top4V := by decide
    have hw0_wt : Cube.weight (![true, false, false, false] : Vertex 4) = 1 := by decide
    simp only [extTop4, hv_ne, hw0_ne, ↓reduceDIte, g, hv1, hw0_wt, ↓reduceIte]
  have hB0 : eval g (topBSub P) = 0 := by
    rw [topBSub, eval_restrictNonTop]; exact hP 0
  have hA0 : eval g (topASub P) = 0 := by
    have h1 := hP 1
    have h0 := hP 0
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (extTop4 g 0) 1
    have he1 : update (extTop4 g 0) top4V 1 = extTop4 g 1 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have he0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    rw [he1, he0, h1, h0] at hlin
    rw [topASub, eval_restrictNonTop]
    linear_combination -hlin
  exact ⟨hA0, hB0⟩

/-- Helper: univariate Taylor expansion of a multiaffine `R : MvPolynomial NonTop4 K`
under `W₁ ↦ x₁ + T · u`: coefficient 0 is `R|_{W₁=x₁⁴}` and coefficient 1 is
`∑ m, u m * (pderiv (w1Sub m) R)|_{W₁=x₁⁴}`! -/
theorem poly_w1Perturb_coeff_zero_one {R : MvPolynomial NonTop4 K}
    (hMA : ∀ v : NonTop4, R.degreeOf v ≤ 1)
    (x₁ : K) (u : Fin 4 → K) (f : NonTop4 → K) :
    let g : NonTop4 → Polynomial K := fun v ↦
      if Cube.weight v.1 = 1 then Polynomial.C x₁ + Polynomial.C (u (w1Idx v.1)) * Polynomial.X
      else Polynomial.C (f v)
    let f₀ : NonTop4 → K := fun v ↦ if Cube.weight v.1 = 1 then x₁ else f v
    (aeval g R).coeff 0 = eval f₀ R ∧
    (aeval g R).coeff 1 = ∑ m : Fin 4, u m * eval f₀ (pderiv (w1Sub m) R) := by
  classical
  intro g f₀
  -- First prove for any `R` (without assuming `hMA`) by induction on `R`!
  have hgen (Q : MvPolynomial NonTop4 K) :
      (aeval g Q).coeff 0 = eval f₀ Q ∧
      (aeval g Q).coeff 1 = ∑ m : Fin 4, u m * eval f₀ (pderiv (w1Sub m) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp [Polynomial.coeff_C]
    | add p q ihp ihq =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp.1, ihq.1, ihp.2, ihq.2,
        map_add, ← Finset.sum_add_distrib]
      refine ⟨rfl, Finset.sum_congr rfl fun m _ ↦ ?_⟩
      rw [map_add, map_add, mul_add]
    | mul_X p s ih =>
      rw [map_mul, aeval_X]
      have hg_c0 : (g s).coeff 0 = f₀ s := by
        dsimp only [g, f₀]; split_ifs <;> simp [Polynomial.coeff_C, Polynomial.coeff_X]
      have hg_c1 : (g s).coeff 1 = if Cube.weight s.1 = 1 then u (w1Idx s.1) else 0 := by
        dsimp only [g]; split_ifs <;> simp [Polynomial.coeff_C, Polynomial.coeff_X]
      constructor
      · rw [Polynomial.mul_coeff_zero, ih.1, hg_c0, map_mul, eval_X]
      · have hm1 : ((aeval g) p * g s).coeff 1 =
            ((aeval g) p).coeff 0 * (g s).coeff 1 + ((aeval g) p).coeff 1 * (g s).coeff 0 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp
        rw [hm1, ih.1, ih.2, hg_c0, hg_c1]
        have hpd (m : Fin 4) :
            eval f₀ (pderiv (w1Sub m) (p * X s)) =
              eval f₀ (pderiv (w1Sub m) p) * f₀ s +
              eval f₀ p * (if s = w1Sub m then 1 else 0) := by
          by_cases hsm : s = w1Sub m
          · subst hsm
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_self,
              map_add, map_mul, map_mul, eval_X, map_one]
            simp; ring
          · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_of_ne hsm,
              map_add, map_mul, map_mul, eval_X, map_zero]
            simp [hsm]; ring
        simp_rw [hpd, mul_add, Finset.sum_add_distrib]
        have hsum1 : ∑ m : Fin 4, u m * (eval f₀ (pderiv (w1Sub m) p) * f₀ s) =
            (∑ m : Fin 4, u m * eval f₀ (pderiv (w1Sub m) p)) * f₀ s := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        have hsum2 : ∑ m : Fin 4, u m * (eval f₀ p * if s = w1Sub m then 1 else 0) =
            eval f₀ p * if Cube.weight s.1 = 1 then u (w1Idx s.1) else 0 := by
          by_cases hw1 : Cube.weight s.1 = 1
          · rw [ite_eq_left hw1, Finset.sum_eq_single (w1Idx s.1)]
            · rw [w1Sub_w1Idx hw1]; simp; ring
            · intro m _ hne
              have hsne : s ≠ w1Sub m := fun h ↦ hne (by rw [h, w1Idx_w1Sub])
              simp [hsne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hw1, mul_zero]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hsne : s ≠ w1Sub m := fun h ↦ hw1 (by rw [h, w1Sub_weight])
            simp [hsne]
        rw [hsum1, hsum2]; ring
  exact hgen R

/-- For any `P` in `InRegimeI1 P`, `∑ m : Fin 4, a1Poly P m = 0` and `∑ m : Fin 4, b1Poly P m = 0`. -/
theorem sum_a1Poly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) :
    ∑ m : Fin 4, a1Poly P m = 0 := by
  classical
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K) ≠ 0) fun z _ ↦ ?_
  let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1)
  let w : Fin 6 → K := fun s ↦ z (Sum.inr (Sum.inl s))
  let y : Fin 4 → K := fun m ↦ z (Sum.inr (Sum.inr m))
  have hz_eq : z = w1DiagPt x₀ x₁ w y := by
    funext s; rcases s with i | (s | m)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  rw [hz_eq, map_sum]
  simp_rw [eval_a1Poly]
  let g : NonTop4 → Polynomial K := fun v ↦
    if Cube.weight v.1 = 1 then Polynomial.C x₁ + Polynomial.C (1 : K) * Polynomial.X
    else Polynomial.C (w1DiagProfile x₀ x₁ w y v)
  have hpoly0 : aeval g (topASub P) = 0 := by
    by_contra hne
    have hfin : ((aeval g (topASub P)).roots.toFinset : Set K).Finite := Finset.finite_toSet _
    obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).diff hfin).nonempty
    apply ht
    refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_))
    rw [Polynomial.IsRoot.def]
    have hev : (aeval g (topASub P)).eval t =
        eval (fun v : NonTop4 ↦ (g v).eval t) (topASub P) := by
      induction (topASub P) using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev]
    have hfn : (fun v : NonTop4 ↦ (g v).eval t) =
        fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ + t else w1DiagProfile x₀ x₁ w y v := by
      funext v; dsimp only [g]; split_ifs <;> simp
    rw [hfn]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 hMA hI1 (x₁ + t) _).1
  have hc1 := (poly_w1Perturb_coeff_zero_one hA1 x₁ (fun _ ↦ 1) (w1DiagProfile x₀ x₁ w y)).2
  rw [hpoly0, Polynomial.coeff_zero] at hc1
  have hf0 : (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else w1DiagProfile x₀ x₁ w y v) =
      w1DiagProfile x₀ x₁ w y := by
    funext v; dsimp only [w1DiagProfile]
    by_cases h0 : Cube.weight v.1 = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v.1 = 1 <;> simp [h0, h1]
  rw [hf0] at hc1
  simpa using hc1.symm

theorem sum_b1Poly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) :
    ∑ m : Fin 4, b1Poly P m = 0 := by
  classical
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K) ≠ 0) fun z _ ↦ ?_
  let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1)
  let w : Fin 6 → K := fun s ↦ z (Sum.inr (Sum.inl s))
  let y : Fin 4 → K := fun m ↦ z (Sum.inr (Sum.inr m))
  have hz_eq : z = w1DiagPt x₀ x₁ w y := by
    funext s; rcases s with i | (s | m)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  rw [hz_eq, map_sum]
  simp_rw [eval_b1Poly]
  let g : NonTop4 → Polynomial K := fun v ↦
    if Cube.weight v.1 = 1 then Polynomial.C x₁ + Polynomial.C (1 : K) * Polynomial.X
    else Polynomial.C (w1DiagProfile x₀ x₁ w y v)
  have hpoly0 : aeval g (topBSub P) = 0 := by
    by_contra hne
    have hfin : ((aeval g (topBSub P)).roots.toFinset : Set K).Finite := Finset.finite_toSet _
    obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).diff hfin).nonempty
    apply ht
    refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_))
    rw [Polynomial.IsRoot.def]
    have hev : (aeval g (topBSub P)).eval t =
        eval (fun v : NonTop4 ↦ (g v).eval t) (topBSub P) := by
      induction (topBSub P) using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev]
    have hfn : (fun v : NonTop4 ↦ (g v).eval t) =
        fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ + t else w1DiagProfile x₀ x₁ w y v := by
      funext v; dsimp only [g]; split_ifs <;> simp
    rw [hfn]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 hMA hI1 (x₁ + t) _).2
  have hc1 := (poly_w1Perturb_coeff_zero_one hB1 x₁ (fun _ ↦ 1) (w1DiagProfile x₀ x₁ w y)).2
  rw [hpoly0, Polynomial.coeff_zero] at hc1
  have hf0 : (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else w1DiagProfile x₀ x₁ w y v) =
      w1DiagProfile x₀ x₁ w y := by
    funext v; dsimp only [w1DiagProfile]
    by_cases h0 : Cube.weight v.1 = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v.1 = 1 <;> simp [h0, h1]
  rw [hf0] at hc1
  simpa using hc1.symm

/-- **Order-2 Exclusion (`exists_a1Poly_or_b1Poly_ne_zero`):**
Every `AllDegCandidate P` in `InRegimeI1 P` has at least one nonzero first-order `W₁`-derivative! -/
theorem exists_a1Poly_or_b1Poly_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) :
    (∃ m : Fin 4, a1Poly P m ≠ 0) ∨ (∃ m : Fin 4, b1Poly P m ≠ 0) := by
  by_contra h0
  push Not at h0
  obtain ⟨hA0, hB0⟩ := h0
  have hprof (x₁ : K) (f : NonTop4 → K) :
      (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) =
        w1DiagProfile (f bot4V) x₁ (fun s ↦ f (lagW2Sub s)) (fun m ↦ f ⟨lagW3 m, lagW3_ne_top4V m⟩) := by
    funext v; dsimp only [w1DiagProfile]
    by_cases hw0 : Cube.weight v.1 = 0
    · have hv0 : v = bot4V := Subtype.ext (by revert v hw0; decide)
      rw [ite_eq_right (by omega), ite_eq_left hw0, hv0]
    · by_cases hw1 : Cube.weight v.1 = 1
      · simp [hw0, hw1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hv2 : lagW2Sub (lagW2Idx v.1) = v :=
            Subtype.ext ((by decide : ∀ r : Vertex 4, Cube.weight r = 2 → lagW2 (lagW2Idx r) = r) v.1 hw2)
          rw [ite_eq_right hw1, ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2, hv2]
        · have hw3 : Cube.weight v.1 = 3 := by
            have := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hv3 : (⟨lagW3 (lagW3Idx v.1), lagW3_ne_top4V _⟩ : NonTop4) = v :=
            Subtype.ext ((by decide : ∀ r : Vertex 4, Cube.weight r = 3 → lagW3 (lagW3Idx r) = r) v.1 hw3)
          rw [ite_eq_right hw1, ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2, hv3]
  have hSp : IsSpechtW1 P := isSpechtW1_of_w1Deriv_eq_zero h.multiAffine
    (fun x₁ f ↦ (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁ f).1)
    (fun x₁ f ↦ (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁ f).2)
    (fun m x₁ f ↦ by
      rw [hprof x₁ f, ← eval_a1Poly, hA0 m, map_zero])
    (fun m x₁ f ↦ by
      rw [hprof x₁ f, ← eval_b1Poly, hB0 m, map_zero])
  exact not_isSpechtW1_of_allDegCandidate h hSp

/-- **`invertPoly` swaps `b1Poly` into `a1Poly` (`a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero`):**
if `P ∈ InRegimeI1 P` and `b1Poly P m ≠ 0`, then `a1Poly (invertPoly P) m ≠ 0`! -/
theorem a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) {m : Fin 4} (hb : b1Poly P m ≠ 0) :
    a1Poly (invertPoly P) m ≠ 0 := by
  -- Pick a point `(x₀, x₁, w, y)` with ALL 12 coordinates nonzero where `b1Poly P m ≠ 0`!
  let nonzProd : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K :=
    ∏ s : Fin 2 ⊕ Fin 6 ⊕ Fin 4, X s
  have hprod_ne : nonzProd * b1Poly P m ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ X_ne_zero s) hb
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_mul, map_prod] at hz
  have hz1 := mul_ne_zero_iff.mp hz
  have hznz : ∀ s : Fin 2 ⊕ Fin 6 ⊕ Fin 4, z s ≠ 0 := fun s ↦ by
    have h1 := Finset.prod_ne_zero_iff.mp hz1.1 s (Finset.mem_univ s)
    simpa using h1
  let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1)
  let w : Fin 6 → K := fun s ↦ z (Sum.inr (Sum.inl s))
  let y : Fin 4 → K := fun r ↦ z (Sum.inr (Sum.inr r))
  have hz_eq : z = w1DiagPt x₀ x₁ w y := by
    funext s; rcases s with i | (s | r)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  have hbm_ne : eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub m) (topBSub P)) ≠ 0 := by
    rw [← eval_b1Poly, ← hz_eq]; exact hz1.2
  -- Evaluate `a1Poly (invertPoly P) m` at `(x₀⁻¹, x₁⁻¹, w⁻¹, y⁻¹)`!
  intro ha0
  have ha_ev : eval (w1DiagProfile x₀⁻¹ x₁⁻¹ (fun s ↦ (w s)⁻¹) (fun r ↦ (y r)⁻¹))
      (pderiv (w1Sub m) (topASub (invertPoly P))) = 0 := by
    rw [← eval_a1Poly, ha0, map_zero]
  -- Pick `t ∈ K \ {0, x₁⁻¹}` and evaluate `topASub (invertPoly P)` at `update f_inv (w1Sub m) t`!
  let finv : NonTop4 → K := w1DiagProfile x₀⁻¹ x₁⁻¹ (fun s ↦ (w s)⁻¹) (fun r ↦ (y r)⁻¹)
  have hfinv_nz : ∀ v : NonTop4, finv v ≠ 0 := fun v ↦ by
    dsimp only [finv, w1DiagProfile]
    split_ifs
    · exact inv_ne_zero (hznz (Sum.inl 0))
    · exact inv_ne_zero (hznz (Sum.inl 1))
    · exact inv_ne_zero (hznz (Sum.inr (Sum.inl _)))
    · exact inv_ne_zero (hznz (Sum.inr (Sum.inr _)))
  obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).diff
    ({0, x₁⁻¹} : Set K).toFinite).nonempty
  have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
  have htx : t ≠ x₁⁻¹ := fun h ↦ ht (by simp [h])
  have hupd_nz : ∀ v : NonTop4, update finv (w1Sub m) t v ≠ 0 := fun v ↦ by
    by_cases hv : v = w1Sub m
    · subst hv; simpa using ht0
    · simp [hv, hfinv_nz v]
  have hQA1 : ∀ v : NonTop4, (topASub (invertPoly P)).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u _).trans
      (isMultiAffine_invertPoly P u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  have hlinQ1 := eval_update_of_degreeOf_le_one (hQA1 (w1Sub m)) finv t
  have hlinQ0 := eval_update_of_degreeOf_le_one (hQA1 (w1Sub m)) finv (finv (w1Sub m))
  rw [update_eq_self] at hlinQ0
  have hQ0 : eval finv (topASub (invertPoly P)) = 0 := by
    have hinvI1 := inRegimeI1_invertPoly hMA hI1
    have hfn : finv = fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁⁻¹ else finv v := by
      funext v; dsimp only [finv, w1DiagProfile]
      by_cases h0 : Cube.weight v.1 = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v.1 = 1 <;> simp [h0, h1]
    rw [hfn]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 (isMultiAffine_invertPoly P) hinvI1 x₁⁻¹ finv).1
  have hlinQ : eval (update finv (w1Sub m) t) (topASub (invertPoly P)) = 0 := by
    have hdiff : eval (update finv (w1Sub m) t) (topASub (invertPoly P)) -
        eval finv (topASub (invertPoly P)) =
        (t - finv (w1Sub m)) * eval finv (pderiv (w1Sub m) (topASub (invertPoly P))) := by
      linear_combination hlinQ1 - hlinQ0
    rw [hQ0, ha_ev, sub_zero, mul_zero] at hdiff
    exact hdiff
  rw [(eval_topABSub_invertPoly hMA (update finv (w1Sub m) t) hupd_nz).1] at hlinQ
  have hB_upd0 : eval (fun v : NonTop4 ↦ (update finv (w1Sub m) t v)⁻¹) (topBSub P) = 0 :=
    (mul_eq_zero.mp hlinQ).resolve_left (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hupd_nz v)
  have hinv_eq : (fun v : NonTop4 ↦ (update finv (w1Sub m) t v)⁻¹) =
      update (w1DiagProfile x₀ x₁ w y) (w1Sub m) t⁻¹ := by
    funext v
    by_cases hv : v = w1Sub m
    · subst hv; simp
    · simp only [update_of_ne hv]
      dsimp only [finv, w1DiagProfile]
      split_ifs <;> simp
  rw [hinv_eq] at hB_upd0
  have hlinP1 := eval_update_of_degreeOf_le_one (hB1 (w1Sub m)) (w1DiagProfile x₀ x₁ w y) t⁻¹
  have hlinP0 := eval_update_of_degreeOf_le_one (hB1 (w1Sub m)) (w1DiagProfile x₀ x₁ w y)
    (w1DiagProfile x₀ x₁ w y (w1Sub m))
  rw [update_eq_self] at hlinP0
  have hP0 : eval (w1DiagProfile x₀ x₁ w y) (topBSub P) = 0 := by
    have hfn : w1DiagProfile x₀ x₁ w y =
        fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else w1DiagProfile x₀ x₁ w y v := by
      funext v; dsimp only [w1DiagProfile]
      by_cases h0 : Cube.weight v.1 = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v.1 = 1 <;> simp [h0, h1]
    rw [hfn]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 hMA hI1 x₁ _).2
  have hwm_val : w1DiagProfile x₀ x₁ w y (w1Sub m) = x₁ := by
    have hw1 := w1Sub_weight m
    have hw0 : Cube.weight (w1Sub m).1 ≠ 0 := by omega
    simp [w1DiagProfile, hw0, hw1]
  have hlinP : (t⁻¹ - x₁) * eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub m) (topBSub P)) = 0 := by
    have h1 : eval (update (w1DiagProfile x₀ x₁ w y) (w1Sub m) t⁻¹) (topBSub P) -
        eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
        (t⁻¹ - w1DiagProfile x₀ x₁ w y (w1Sub m)) *
          eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub m) (topBSub P)) := by
      linear_combination hlinP1 - hlinP0
    rw [hB_upd0, hP0, hwm_val, sub_self] at h1
    exact h1.symm
  have hdiff : t⁻¹ - x₁ ≠ 0 := sub_ne_zero.mpr fun heq ↦
    htx (by rw [← inv_inv t, heq])
  exact hbm_ne ((mul_eq_zero.mp hlinP).resolve_left hdiff)

/-- 5-cube `W₁`-perturbation profile `W₁(Q₅) = x₁ + ε · u`. -/
def w1PerturbInit (x₁ ε : K) (a : InitialData 4 K) (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 1 then x₁ + ε * a w else a w

/-- `W₁ = x₁⁴` lower-face profile on face `k : Fin 5` from `a : InitialData 4 K`. -/
def w1DiagLower (x₁ : K) (a : InitialData 4 K) (k : Fin 5) (v : NonTop4) : K :=
  if Cube.weight v.1 = 1 then x₁ else lower4 a k v.1

/-- First-order `A₁` and `B₁` on lower face `k : Fin 5` from `(x₁, a)`. -/
def lowerA1Val (P : MvPolynomial (Vertex 4) K) (x₁ : K) (a : InitialData 4 K) (k : Fin 5) : K :=
  ∑ m : Fin 4, a (w1Init (k.succAbove m)) * eval (w1DiagLower x₁ a k) (pderiv (w1Sub m) (topASub P))

def lowerB1Val (P : MvPolynomial (Vertex 4) K) (x₁ : K) (a : InitialData 4 K) (k : Fin 5) : K :=
  ∑ m : Fin 4, a (w1Init (k.succAbove m)) * eval (w1DiagLower x₁ a k) (pderiv (w1Sub m) (topBSub P))

/-- The `ε = 0` upper-face profile `upper_i^0 = (x₁, w_{i*}, y_{i**}, Z_{-i})` with `Z_k = -B1_k / A1_k`. -/
def upperProfI1 (P : MvPolynomial (Vertex 4) K) (x₁ : K) (a : InitialData 4 K) (i : Fin 5)
    (v : NonTop4) : K :=
  if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
    if Cube.weight v.1 = 0 then x₁ else a ⟨Fin.insertNth i true v.1, hw⟩
  else
    -lowerB1Val P x₁ a (missCoord (Fin.insertNth i true v.1)) /
      lowerA1Val P x₁ a (missCoord (Fin.insertNth i true v.1))

private theorem lowerInit_w1Sub_eq_w1Init (k : Fin 5) (m : Fin 4) :
    lowerInitSub k (w1Sub m) = w1Init (k.succAbove m) := by
  apply Subtype.ext
  revert k m; decide

private theorem w1Perturb_lower_eq (x₁ ε : K) (a : InitialData 4 K) (k : Fin 5) (v : NonTop4) :
    lower4 (w1PerturbInit x₁ ε a) k v.1 =
      if Cube.weight v.1 = 1 then x₁ + ε * a (w1Init (k.succAbove (w1Idx v.1)))
      else lower4 a k v.1 := by
  have hlt := lower4_of_ne_top k v.2
  simp only [lower4, ext0, hlt, dite_true, w1PerturbInit]
  have hwt : Cube.weight (Fin.insertNth k false v.1) = Cube.weight v.1 := by
    simp [Cube.CountingCompletion.weight_insertNth]
  by_cases hw1 : Cube.weight v.1 = 1
  · have hwt1 : Cube.weight (Fin.insertNth k false v.1) = 1 := hwt.trans hw1
    simp only [hw1, hwt1, ↓reduceIte]
    have hsub : (⟨Fin.insertNth k false v.1, hlt⟩ : InitialVertex 4) =
        w1Init (k.succAbove (w1Idx v.1)) := by
      rw [← lowerInit_w1Sub_eq_w1Init k (w1Idx v.1), w1Sub_w1Idx hw1]
      rfl
    rw [hsub]
  · have hwt1 : Cube.weight (Fin.insertNth k false v.1) ≠ 1 := fun h ↦ hw1 (hwt.symm.trans h)
    simp only [hw1, hwt1, ↓reduceIte]

/-- **Master `ε → 0` Cross-Identity for Regime `I₁` (`w1Perturb_crossPoly4_zero`):**
Over ANY infinite field `K`, for ANY `AllDegCandidate P` in `InRegimeI1 P`, ANY `x₁ : K`,
ANY `a : InitialData 4 K` with `∀ k : Fin 5, lowerA1Val P x₁ a k ≠ 0`, and ANY `i, j : Fin 5`:
`A(upperProfI1 i) * B(upperProfI1 j) = B(upperProfI1 i) * A(upperProfI1 j)`! -/
theorem w1Perturb_crossPoly4_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (x₁ : K) (a : InitialData 4 K)
    (hA1_nz : ∀ k : Fin 5, lowerA1Val P x₁ a k ≠ 0) (i j : Fin 5) :
    eval (upperProfI1 P x₁ a i) (topASub P) * eval (upperProfI1 P x₁ a j) (topBSub P) =
    eval (upperProfI1 P x₁ a i) (topBSub P) * eval (upperProfI1 P x₁ a j) (topASub P) := by
  classical
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Polynomial `A_k(T)` and `B_k(T)` on each lower face `k` along `W₁ = x₁ + T · u`:
  let gLow (k : Fin 5) : NonTop4 → Polynomial K := fun v ↦
    if Cube.weight v.1 = 1 then
      Polynomial.C x₁ + Polynomial.C (a (w1Init (k.succAbove (w1Idx v.1)))) * Polynomial.X
    else Polynomial.C (lower4 a k v.1)
  let polyA (k : Fin 5) : Polynomial K := aeval (gLow k) (topASub P)
  let polyB (k : Fin 5) : Polynomial K := aeval (gLow k) (topBSub P)
  have hA_c0 (k : Fin 5) : (polyA k).coeff 0 = 0 := by
    rw [(poly_w1Perturb_coeff_zero_one hAdeg x₁ (fun m ↦ a (w1Init (k.succAbove m)))
      (fun v ↦ lower4 a k v.1)).1]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁ _).1
  have hB_c0 (k : Fin 5) : (polyB k).coeff 0 = 0 := by
    rw [(poly_w1Perturb_coeff_zero_one hBdeg x₁ (fun m ↦ a (w1Init (k.succAbove m)))
      (fun v ↦ lower4 a k v.1)).1]
    exact (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁ _).2
  have hA_c1 (k : Fin 5) : (polyA k).coeff 1 = lowerA1Val P x₁ a k :=
    (poly_w1Perturb_coeff_zero_one hAdeg x₁ (fun m ↦ a (w1Init (k.succAbove m)))
      (fun v ↦ lower4 a k v.1)).2
  have hB_c1 (k : Fin 5) : (polyB k).coeff 1 = lowerB1Val P x₁ a k :=
    (poly_w1Perturb_coeff_zero_one hBdeg x₁ (fun m ↦ a (w1Init (k.succAbove m)))
      (fun v ↦ lower4 a k v.1)).2
  -- Factor out `Polynomial.X`: `polyA k = X * qA k`, `polyB k = X * qB k`!
  let qA (k : Fin 5) : Polynomial K := (polyA k).divX
  let qB (k : Fin 5) : Polynomial K := (polyB k).divX
  have hqA_mul (k : Fin 5) : Polynomial.X * qA k = polyA k := by
    have h1 := Polynomial.X_mul_divX_add (polyA k)
    rw [hA_c0 k, map_zero, add_zero] at h1
    exact h1
  have hqB_mul (k : Fin 5) : Polynomial.X * qB k = polyB k := by
    have h1 := Polynomial.X_mul_divX_add (polyB k)
    rw [hB_c0 k, map_zero, add_zero] at h1
    exact h1
  have hqA_ev0 (k : Fin 5) : (qA k).eval 0 = lowerA1Val P x₁ a k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add, hA_c1 k]
  have hqB_ev0 (k : Fin 5) : (qB k).eval 0 = lowerB1Val P x₁ a k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add, hB_c1 k]
  have hqA_ne (k : Fin 5) : qA k ≠ 0 := fun h0 ↦
    hA1_nz k (by rw [← hqA_ev0 k, h0, Polynomial.eval_zero])
  -- Helper: evaluate `polyA k` / `polyB k` at any `ε : K` = `eval (w1PerturbInit x₁ ε a) (lowerA4 / lowerB4 k)`!
  have hpolyA_ev (k : Fin 5) (ε : K) :
      (polyA k).eval ε = eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k) := by
    dsimp only [polyA]
    have hev : (aeval (gLow k) (topASub P)).eval ε = eval (fun v ↦ (gLow k v).eval ε) (topASub P) := by
      induction (topASub P) using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev, lowerA4_eq_rename_topASub h.multiAffine k, eval_rename]
    refine congrArg (fun g ↦ eval g (topASub P)) ?_
    funext v
    have hlow : (w1PerturbInit x₁ ε a ∘ lowerInitSub k) v = lower4 (w1PerturbInit x₁ ε a) k v.1 := by
      simp [lower4, ext0, lower4_of_ne_top k v.2, lowerInitSub, lowerInit]
    rw [hlow, w1Perturb_lower_eq]; dsimp only [gLow]; split_ifs <;> (simp; try ring)
  have hpolyB_ev (k : Fin 5) (ε : K) :
      (polyB k).eval ε = eval (w1PerturbInit x₁ ε a) (lowerB4 (polyFn P) k) := by
    dsimp only [polyB]
    have hev : (aeval (gLow k) (topBSub P)).eval ε = eval (fun v ↦ (gLow k v).eval ε) (topBSub P) := by
      induction (topBSub P) using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev, lowerB4_eq_rename_topBSub h.multiAffine k, eval_rename]
    refine congrArg (fun g ↦ eval g (topBSub P)) ?_
    funext v
    have hlow : (w1PerturbInit x₁ ε a ∘ lowerInitSub k) v = lower4 (w1PerturbInit x₁ ε a) k v.1 := by
      simp [lower4, ext0, lower4_of_ne_top k v.2, lowerInitSub, lowerInit]
    rw [hlow, w1Perturb_lower_eq]; dsimp only [gLow]; split_ifs <;> (simp; try ring)
  -- Build the cleared upper-face polynomials `uA r, uB r : Polynomial K` using `qA, qB`!
  let uPoly (r : Fin 5) (R : MvPolynomial NonTop4 K) : Polynomial K :=
    ∑ d ∈ R.support, Polynomial.C (R.coeff d) *
      ∏ v : NonTop4,
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          (if Cube.weight v.1 = 0 then
            Polynomial.C x₁ + Polynomial.C (a ⟨Fin.insertNth r true v.1, hw⟩) * Polynomial.X
           else Polynomial.C (a ⟨Fin.insertNth r true v.1, hw⟩)) ^ d v
        else
          (let k := missCoord (Fin.insertNth r true v.1)
           if d v = 0 then qA k else -qB k)
  have huPoly_ev (r : Fin 5) (R : MvPolynomial NonTop4 K) (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1)
      (ε : K) (hq_nz : ∀ k : Fin 5, (qA k).eval ε ≠ 0) :
      (uPoly r R).eval ε =
        (∏ k ∈ Finset.univ.erase r, (qA k).eval ε) *
          eval (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
              if Cube.weight v.1 = 0 then x₁ + ε * a ⟨Fin.insertNth r true v.1, hw⟩
              else a ⟨Fin.insertNth r true v.1, hw⟩
            else
              -(qB (missCoord (Fin.insertNth r true v.1))).eval ε /
                (qA (missCoord (Fin.insertNth r true v.1))).eval ε) R := by
    let prof : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
        if Cube.weight v.1 = 0 then x₁ + ε * a ⟨Fin.insertNth r true v.1, hw⟩
        else a ⟨Fin.insertNth r true v.1, hw⟩
      else
        -(qB (missCoord (Fin.insertNth r true v.1))).eval ε /
          (qA (missCoord (Fin.insertNth r true v.1))).eval ε
    have hprod_bij : (∏ k ∈ Finset.univ.erase r, (qA k).eval ε) =
        ∏ v : NonTop4, if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
          else (qA (missCoord (Fin.insertNth r true v.1))).eval ε := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4)]
      have h1 : ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4),
          (if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
            else (qA (missCoord (Fin.insertNth r true v.1))).eval ε) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      rw [h1, one_mul]
      have hstep1 : (∏ k ∈ Finset.univ.erase r, (qA k).eval ε) =
          ∏ m : Fin 4, (qA (r.succAbove m)).eval ε := by
        symm
        refine Finset.prod_bij (fun (m : Fin 4) _ ↦ r.succAbove m)
          (fun m _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r m, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
        intro k hk
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
        exact ⟨m, Finset.mem_univ m, rfl⟩
      rw [hstep1]
      refine Finset.prod_bij (fun (m : Fin 4) _ ↦ ⟨lagW3 m, lagW3_ne_top4V m⟩) ?_ ?_ ?_ ?_
      · intro m _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        have hwt : Cube.weight (Fin.insertNth r true (lagW3 m)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        omega
      · intro m1 _ m2 _ heq
        have h1' : lagW3 m1 = lagW3 m2 := congrArg Subtype.val heq
        exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) m1 m2 h1'
      · intro v hv
        have hge : ¬ Cube.weight (Fin.insertNth r true v.1) < 4 := (Finset.mem_filter.mp hv).2
        have hw3 : Cube.weight v.1 = 3 := by
          have h1' := Cube.CountingCompletion.weight_insertNth r true v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          simp only [↓reduceIte] at h1'; omega
        refine ⟨lagW3Idx v.1, Finset.mem_univ _, Subtype.ext ?_⟩
        exact (by decide : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u) v.1 hw3
      · intro m _
        dsimp only
        have hwt : Cube.weight (Fin.insertNth r true (lagW3 m)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 m)) < 4 := by omega
        rw [ite_eq_right hnotlt]
        have hmiss : missCoord (Fin.insertNth r true (lagW3 m)) = r.succAbove m :=
          (by decide : ∀ (r : Fin 5) (m : Fin 4), missCoord (Fin.insertNth r true (lagW3 m)) = r.succAbove m) r m
        rw [hmiss]
    dsimp only [uPoly]
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_monomial,
      mul_left_comm, hprod_bij,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hdv : d v ≤ 1 := (monomial_le_degreeOf v hd).trans (hR v)
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul]
      by_cases hw0 : Cube.weight v.1 = 0 <;> (simp [hw0]; try ring)
    · simp only [hw, ↓reduceDIte, ↓reduceIte]
      interval_cases hdve : d v
      · simp
      · simp only [pow_one, Nat.reduceEqDiff, ↓reduceIte, Polynomial.eval_neg]
        exact (mul_div_cancel₀ _ (hq_nz _)).symm
  -- Now define the cleared cross polynomial `C(T) := uPoly i A * uPoly j B - uPoly i B * uPoly j A`!
  let Cpoly : Polynomial K :=
    uPoly i (topASub P) * uPoly j (topBSub P) - uPoly i (topBSub P) * uPoly j (topASub P)
  have hCpoly0 : Cpoly = 0 := by
    by_contra hne
    let bad : Set K := {0} ∪ (Cpoly.roots.toFinset : Set K) ∪
      ⋃ k : Fin 5, ((qA k).roots.toFinset : Set K)
    have hbad_fin : bad.Finite :=
      ((Set.finite_singleton 0).union (Finset.finite_toSet _)).union
        (Set.finite_iUnion fun k ↦ Finset.finite_toSet _)
    obtain ⟨ε, -, hε⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbad_fin).nonempty
    have hε0 : ε ≠ 0 := fun h0 ↦ hε (Set.mem_union_left _ (Set.mem_union_left _ (by simp [h0])))
    have hq_nz (k : Fin 5) : (qA k).eval ε ≠ 0 := fun h0 ↦
      hε (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k,
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hqA_ne k)).mpr h0))⟩))
    have hlowA_nz (k : Fin 5) : eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [← hpolyA_ev k ε, ← hqA_mul k, Polynomial.eval_mul, Polynomial.eval_X]
      exact mul_ne_zero hε0 (hq_nz k)
    -- Evaluate `crossPoly4 (polyFn P) i j` at `w1PerturbInit x₁ ε a`!
    have hcross0 : crossPoly4 (polyFn P) i j = 0 :=
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j
    have hcross : eval (w1PerturbInit x₁ ε a) (crossPoly4 (polyFn P) i j) = 0 := by
      rw [hcross0, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (w1PerturbInit x₁ ε a) i (fun k _ ↦ hlowA_nz k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (w1PerturbInit x₁ ε a) j (fun k _ ↦ hlowA_nz k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (w1PerturbInit x₁ ε a) i (fun k _ ↦ hlowA_nz k),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (w1PerturbInit x₁ ε a) j (fun k _ ↦ hlowA_nz k)] at hcross
    have hprof_eq (r : Fin 5) :
        (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
            w1PerturbInit x₁ ε a ⟨Fin.insertNth r true v.1, hw⟩
          else
            -eval (w1PerturbInit x₁ ε a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
              eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) =
        fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
            if Cube.weight v.1 = 0 then x₁ + ε * a ⟨Fin.insertNth r true v.1, hw⟩
            else a ⟨Fin.insertNth r true v.1, hw⟩
          else
            -(qB (missCoord (Fin.insertNth r true v.1))).eval ε /
              (qA (missCoord (Fin.insertNth r true v.1))).eval ε := by
      funext v
      by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
      · simp only [hw, ↓reduceDIte, w1PerturbInit]
        have hwt : Cube.weight (Fin.insertNth r true v.1) = Cube.weight v.1 + 1 := by
          simp [Cube.CountingCompletion.weight_insertNth]; omega
        have h0 : Cube.weight v.1 = 0 → Cube.weight (Fin.insertNth r true v.1) = 1 := fun h ↦ by omega
        by_cases h0' : Cube.weight v.1 = 0
        · simp [h0 h0', h0', mul_comm]
        · have hne1 : Cube.weight (Fin.insertNth r true v.1) ≠ 1 := fun h1 ↦ h0' (by omega)
          simp [hne1, h0']
      · simp only [hw, ↓reduceDIte]
        rw [← hpolyA_ev (missCoord (Fin.insertNth r true v.1)) ε,
            ← hpolyB_ev (missCoord (Fin.insertNth r true v.1)) ε,
            ← hqA_mul (missCoord (Fin.insertNth r true v.1)),
            ← hqB_mul (missCoord (Fin.insertNth r true v.1)),
            Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
        field_simp [hε0, hq_nz (missCoord (Fin.insertNth r true v.1))]
    rw [hprof_eq i, hprof_eq j] at hcross
    have hCev : Cpoly.eval ε = 0 := by
      dsimp only [Cpoly]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        huPoly_ev i (topASub P) hAdeg ε hq_nz, huPoly_ev j (topBSub P) hBdeg ε hq_nz,
        huPoly_ev i (topBSub P) hBdeg ε hq_nz, huPoly_ev j (topASub P) hAdeg ε hq_nz]
      have hprod_ne : (∏ k ∈ Finset.univ.erase i, eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase j, eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k)) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_nz k)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_nz k)
      let profEps (r : Fin 5) : NonTop4 → K := fun v ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          if Cube.weight v.1 = 0 then x₁ + ε * a ⟨Fin.insertNth r true v.1, hw⟩
          else a ⟨Fin.insertNth r true v.1, hw⟩
        else -(qB (missCoord (Fin.insertNth r true v.1))).eval ε /
          (qA (missCoord (Fin.insertNth r true v.1))).eval ε
      have hcross_fac :
          eval (profEps i) (topASub P) * eval (profEps j) (topBSub P) -
          eval (profEps i) (topBSub P) * eval (profEps j) (topASub P) = 0 := by
        have hmul0 : ((∏ k ∈ Finset.univ.erase i, eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k)) *
            (∏ k ∈ Finset.univ.erase j, eval (w1PerturbInit x₁ ε a) (lowerA4 (polyFn P) k))) *
            (eval (profEps i) (topASub P) * eval (profEps j) (topBSub P) -
             eval (profEps i) (topBSub P) * eval (profEps j) (topASub P)) = 0 := by
          dsimp only [profEps]; linear_combination -hcross
        exact (mul_eq_zero.mp hmul0).resolve_left hprod_ne
      dsimp only [profEps] at hcross_fac
      linear_combination ((∏ k ∈ Finset.univ.erase i, (qA k).eval ε) *
        (∏ k ∈ Finset.univ.erase j, (qA k).eval ε)) * hcross_fac
    exact hε (Set.mem_union_left _ (Set.mem_union_right _
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hCev)))))
  -- Evaluate `Cpoly.eval 0 = 0`!
  have hq0_nz (k : Fin 5) : (qA k).eval 0 ≠ 0 := by rw [hqA_ev0 k]; exact hA1_nz k
  have hC0 : Cpoly.eval 0 = 0 := by rw [hCpoly0, Polynomial.eval_zero]
  dsimp only [Cpoly] at hC0
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    huPoly_ev i (topASub P) hAdeg 0 hq0_nz, huPoly_ev j (topBSub P) hBdeg 0 hq0_nz,
    huPoly_ev i (topBSub P) hBdeg 0 hq0_nz, huPoly_ev j (topASub P) hAdeg 0 hq0_nz] at hC0
  have hprof0 (r : Fin 5) :
      (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          if Cube.weight v.1 = 0 then x₁ + 0 * a ⟨Fin.insertNth r true v.1, hw⟩
          else a ⟨Fin.insertNth r true v.1, hw⟩
        else -(qB (missCoord (Fin.insertNth r true v.1))).eval 0 /
          (qA (missCoord (Fin.insertNth r true v.1))).eval 0) =
      upperProfI1 P x₁ a r := by
    funext v; dsimp only [upperProfI1]
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · simp only [hw, ↓reduceDIte]; split_ifs <;> simp
    · simp only [hw, ↓reduceDIte, hqA_ev0, hqB_ev0]
  rw [hprof0 i, hprof0 j] at hC0
  have hprod0_ne : (∏ k ∈ Finset.univ.erase i, (qA k).eval 0) *
      (∏ k ∈ Finset.univ.erase j, (qA k).eval 0) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hq0_nz k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hq0_nz k)
  have hmul0 : ((∏ k ∈ Finset.univ.erase i, (qA k).eval 0) *
      (∏ k ∈ Finset.univ.erase j, (qA k).eval 0)) *
      (eval (upperProfI1 P x₁ a i) (topASub P) * eval (upperProfI1 P x₁ a j) (topBSub P) -
       eval (upperProfI1 P x₁ a i) (topBSub P) * eval (upperProfI1 P x₁ a j) (topASub P)) = 0 := by
    linear_combination hC0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hprod0_ne)

end RegimeI1Helper

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
