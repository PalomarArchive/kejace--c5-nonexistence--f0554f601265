module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RatJacobian
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafGammaAndI1

/-!
# Pure-Kernel Exclusion of Order-2 Regime `I₁` (`r_A = r_B = 2 → False`, All Degrees `d ≤ 16`)

This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic,
arbitrary degree `d ≤ 16`):

1. **`isSpechtW1_of_w1Deriv_eq_zero`:**
   If `P` is multiaffine and vanishes identically on `{W₁ = x₁⁴}` together with all four first-order
   `W₁`-partial derivatives, then BOTH `topASub P` and `topBSub P` lie in the exact 2-dimensional
   Specht space `c₁ (u₀ - u₁)(u₂ - u₃) + c₂ (u₀ - u₂)(u₁ - u₃)` in `W₁`, hence are **homogeneously
   degree-2 affine-invariant** under `u ↦ s · u + t⁴` (`IsSpechtW1 P`)!
2. **`not_isSpechtW1_of_allDegCandidate`:**
   NO `AllDegCandidate P` over ANY infinite field `K` can satisfy `IsSpechtW1 P`!
   **Proof (20 lines of pure algebra, ZERO `ε`, ZERO Jacobians, ZERO `CharZero`):**
   Applying the 2-parameter weight-1 affine transformation `e_k ↦ s · e_k + t` (`s ≠ 0, t ∈ K`) on
   the full generic 5-cube `Q_5` multiplies every `lowerA4 j` and `lowerB4 j` by `s²`, leaving ALL
   FIVE lower-face solves `Z_j = -lowerB4 j / lowerA4 j` identically invariant while shifting ONLY
   `W₀(upper 0) = s e₀ + t` and `W₀(upper 1) = s e₁ + t`. Equating coefficients of `(s, t)` in
   `crossPoly4 0 1 = 0` yields `wronskianSub P bot4V (upper 0) * topASub P (upper 1) = 0` on the
   full generic 5-cube, contradicting `wronskianSub_ne_zero` and `coprime_topABSub`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-- Weight-3 coordinate index of a weight-3 vertex of `Vertex 4`. -/
private def w3Idx (v : Vertex 4) : Fin 4 :=
  if !v 0 then 0 else if !v 1 then 1 else if !v 2 then 2 else 3

private theorem w3Idx_inj_of_ge4 (k' : Fin 5) (x y : NonTop4)
    (hx : ¬ Cube.weight (Fin.insertNth k' true x.1) < 4)
    (hy : ¬ Cube.weight (Fin.insertNth k' true y.1) < 4)
    (heq : w3Idx x.1 = w3Idx y.1) : x = y := by
  have hwt (u : NonTop4) (hu : ¬ Cube.weight (Fin.insertNth k' true u.1) < 4) : Cube.weight u.1 = 3 := by
    have h1 := Cube.CountingCompletion.weight_insertNth k' true u.1
    have hle := Cube.CountingCompletion.weight_le u.1
    have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
    simp only [↓reduceIte] at h1
    omega
  obtain ⟨r, hr⟩ := (weight_eq_three_iff x.1).mp (hwt x hx)
  obtain ⟨s, hs⟩ := (weight_eq_three_iff y.1).mp (hwt y hy)
  have hw3 : ∀ m : Fin 4, w3Idx (lagW3 m) = m := by decide
  rw [hr, hs, hw3, hw3] at heq
  exact Subtype.ext (by rw [hr, hs, heq])

private theorem missCoord_eq_succAbove_w3Idx (k' : Fin 5) (u : NonTop4)
    (hu : ¬ Cube.weight (Fin.insertNth k' true u.1) < 4) :
    missCoord (Fin.insertNth k' true u.1) = k'.succAbove (w3Idx u.1) := by
  revert k' u hu; decide

private theorem edgeY5_disj_succAbove (k' : Fin 5) (a b : Fin 4) (h : a ≠ b) :
    edgeY5 (k'.succAbove a) k' (Fin.succAbove_ne k' a) ≠
    edgeY5 (k'.succAbove b) k' (Fin.succAbove_ne k' b) := by
  revert k' a b h; decide

noncomputable section

section RegimeI1Order2

variable {K : Type*} [Field K]

/-- Bottom vertex `0000 : NonTop4`. -/
def bot4V : NonTop4 := ⟨fun _ : Fin 4 ↦ false, by decide⟩

/-- The 4 weight-1 vertices of `NonTop4`. -/
def w1Sub (m : Fin 4) : NonTop4 :=
  ⟨fun k : Fin 4 ↦ decide (k = m), by revert m; decide⟩

/-- Weight-1 coordinate index of a weight-1 vertex of `Vertex 4`. -/
def w1Idx (v : Vertex 4) : Fin 4 :=
  if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3

theorem w1Sub_weight (m : Fin 4) : Cube.weight (w1Sub m).1 = 1 := by
  revert m; decide

theorem w1Idx_w1Sub (m : Fin 4) : w1Idx (w1Sub m).1 = m := by
  revert m; decide

theorem w1Sub_w1Idx {v : NonTop4} (hv : Cube.weight v.1 = 1) : w1Sub (w1Idx v.1) = v := by
  apply Subtype.ext
  revert v hv; decide

/-- The 5 weight-1 initial vertices of the 5-cube `InitialVertex 4`. -/
def w1Init (k : Fin 5) : InitialVertex 4 :=
  ⟨fun r : Fin 5 ↦ decide (r = k), by revert k; decide⟩

theorem w1Init_weight (k : Fin 5) : Cube.weight (w1Init k).1 = 1 := by
  revert k; decide

/-- Affine weight-1 action `u ↦ s · u + t` on `NonTop4 → K`. -/
def affW1NonTop (s t : K) (f : NonTop4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 1 then s * f v + t else f v

/-- Affine weight-1 action `e_k ↦ s · e_k + t` on `InitialData 4 K`. -/
def affW1Init (s t : K) (a : InitialData 4 K) (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 1 then s * a w + t else a w

/-- Homogeneous degree-2 weight-1 affine invariance (`r_A = r_B = 2` Specht property). -/
def IsSpechtW1 (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ (s t : K) (f : NonTop4 → K),
    eval (affW1NonTop s t f) (topASub P) = s ^ 2 * eval f (topASub P) ∧
    eval (affW1NonTop s t f) (topBSub P) = s ^ 2 * eval f (topBSub P)

/-- Split `NonTop4` into the 11 non-weight-1 vertices and the 4 weight-1 vertices. -/
private abbrev NonW1 := {v : NonTop4 // Cube.weight v.1 ≠ 1}

private def splitW1Equiv : NonTop4 ≃ NonW1 ⊕ Fin 4 where
  toFun v := if h : Cube.weight v.1 = 1 then Sum.inr (w1Idx v.1) else Sum.inl ⟨v, h⟩
  invFun s := match s with | Sum.inl u => u.1 | Sum.inr m => w1Sub m
  left_inv v := by
    by_cases h : Cube.weight v.1 = 1
    · simp only [h, ↓reduceDIte]; exact w1Sub_w1Idx h
    · simp only [h, ↓reduceDIte]
  right_inv s := by
    cases s with
    | inl u => simp [u.2]
    | inr m => simp [w1Sub_weight, w1Idx_w1Sub]

/-- View `F : MvPolynomial NonTop4 K` as a polynomial in `Fin 4` (the 4 weight-1 variables)
over the coefficient ring `MvPolynomial NonW1 K`. -/
private def toW1Poly (F : MvPolynomial NonTop4 K) : MvPolynomial (Fin 4) (MvPolynomial NonW1 K) :=
  aeval (fun v : NonTop4 ↦
    if h : Cube.weight v.1 = 1 then (X (w1Idx v.1) : MvPolynomial (Fin 4) (MvPolynomial NonW1 K))
    else C (X ⟨v, h⟩)) F

private theorem eval_toW1Poly (F : MvPolynomial NonTop4 K) (f : NonTop4 → K) :
    eval (fun m : Fin 4 ↦ f (w1Sub m))
      (MvPolynomial.map (MvPolynomial.eval (fun u : NonW1 ↦ f u.1)) (toW1Poly F)) = eval f F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [toW1Poly]
  | add p q ihp ihq => simp only [toW1Poly, map_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p v ih =>
    simp only [toW1Poly, map_mul, aeval_X] at ih ⊢
    rw [ih]
    congr 1
    by_cases hv : Cube.weight v.1 = 1
    · simp only [hv, ↓reduceDIte, map_X, eval_X, w1Sub_w1Idx hv]
    · simp only [hv, ↓reduceDIte, map_C, eval_C, eval_X]

private theorem pderiv_toW1Poly (F : MvPolynomial NonTop4 K) (m : Fin 4) :
    pderiv m (toW1Poly F) = toW1Poly (pderiv (w1Sub m) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [toW1Poly]
  | add p q ihp ihq => simp only [toW1Poly, map_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p v ih =>
    have hpdX : pderiv m (toW1Poly (X v : MvPolynomial NonTop4 K)) =
        toW1Poly (pderiv (w1Sub m) (X v : MvPolynomial NonTop4 K)) := by
      dsimp only [toW1Poly]
      rw [aeval_X, pderiv_X]
      by_cases hv : Cube.weight v.1 = 1
      · simp only [hv, ↓reduceDIte, pderiv_X]
        by_cases hm : w1Sub m = v
        · subst hm; simp [w1Idx_w1Sub]
        · have hne : m ≠ w1Idx v.1 := fun heq ↦ hm (by rw [heq, w1Sub_w1Idx hv])
          simp [hm, hne, Pi.single_apply]
      · simp only [hv, ↓reduceDIte, pderiv_C]
        have hne : w1Sub m ≠ v := fun heq ↦ hv (by rw [← heq]; exact w1Sub_weight m)
        simp [hne, Pi.single_apply]
    have hmul : toW1Poly (p * X v) = toW1Poly p * toW1Poly (X v) := map_mul _ _ _
    have hadd : toW1Poly (p * pderiv (w1Sub m) (X v) + X v * pderiv (w1Sub m) p) =
        toW1Poly p * toW1Poly (pderiv (w1Sub m) (X v)) +
        toW1Poly (X v) * toW1Poly (pderiv (w1Sub m) p) := by
      simp only [toW1Poly, map_add, map_mul]
    rw [hmul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hadd, ih, hpdX]

private theorem degreeOf_toW1Poly_le_one {F : MvPolynomial NonTop4 K}
    (hMA : ∀ v : NonTop4, F.degreeOf v ≤ 1) (m : Fin 4) :
    (toW1Poly F).degreeOf m ≤ 1 := by
  have hmon (d : NonTop4 →₀ ℕ) (hd : d ∈ F.support) :
      (toW1Poly (monomial d (F.coeff d))).degreeOf m ≤ 1 := by
    have hd1 : d (w1Sub m) ≤ 1 :=
      (MvPolynomial.le_degreeOf_of_mem_support (w1Sub m) hd).trans (hMA (w1Sub m))
    rw [monomial_eq, show toW1Poly (C (F.coeff d) * d.prod fun v k ↦ X v ^ k) =
        C (C (F.coeff d)) * ∏ v ∈ d.support, (toW1Poly (X v)) ^ d v from by
      simp only [toW1Poly, map_mul, aeval_C, Finsupp.prod, map_prod, map_pow]; rfl]
    refine (degreeOf_mul_le m _ _).trans ?_
    rw [degreeOf_C, zero_add]
    have hprod : ∀ s : Finset NonTop4,
        (∏ v ∈ s, (toW1Poly (X v : MvPolynomial NonTop4 K)) ^ d v).degreeOf m ≤
          if w1Sub m ∈ s then d (w1Sub m) else 0 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine (degreeOf_mul_le m _ _).trans ?_
        have ha_deg : ((toW1Poly (X a : MvPolynomial NonTop4 K)) ^ d a).degreeOf m ≤
            if a = w1Sub m then d a else 0 := by
          dsimp only [toW1Poly]; rw [aeval_X]
          by_cases hv : Cube.weight a.1 = 1
          · simp only [hv, ↓reduceDIte]
            by_cases ham : a = w1Sub m
            · subst ham
              have hdeg_le : (X m ^ d (w1Sub m) : MvPolynomial (Fin 4) (MvPolynomial NonW1 K)).degreeOf m ≤ d (w1Sub m) := by
                induction d (w1Sub m) with
                | zero => simp
                | succ k ihk =>
                  rw [pow_succ]
                  exact (degreeOf_mul_le m _ _).trans (by
                    have hdx : (X m : MvPolynomial (Fin 4) (MvPolynomial NonW1 K)).degreeOf m = 1 := by simp
                    rw [hdx]; omega)
              simp only [w1Idx_w1Sub, ↓reduceIte]
              exact hdeg_le
            · have hne : m ≠ w1Idx a.1 := fun heq ↦ ham (by rw [heq, w1Sub_w1Idx hv])
              have hdeg0 : (X (w1Idx a.1) ^ d a : MvPolynomial (Fin 4) (MvPolynomial NonW1 K)).degreeOf m = 0 := by
                induction d a with
                | zero => simp
                | succ k ihk =>
                  rw [pow_succ]
                  exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le m _ _).trans (by rw [ihk, MvPolynomial.degreeOf_X_of_ne hne]))
              simp [ham, hdeg0]
          · have ham : a ≠ w1Sub m := fun heq ↦ hv (by rw [heq]; exact w1Sub_weight m)
            simp only [hv, ↓reduceDIte, ← map_pow, degreeOf_C, ham, ↓reduceIte, le_refl]
        by_cases ham : a = w1Sub m
        · subst ham
          have hnot : w1Sub m ∉ s := ha
          simp only [↓reduceIte, hnot, Finset.mem_insert_self] at ha_deg ih ⊢
          omega
        · have hmem_iff : w1Sub m ∈ insert a s ↔ w1Sub m ∈ s := by
            simp [Finset.mem_insert, Ne.symm ham]
          simp only [ham, ↓reduceIte, hmem_iff] at ha_deg ih ⊢
          omega
    have hle := hprod d.support
    by_cases hm : w1Sub m ∈ d.support
    · simp only [hm, ↓reduceIte] at hle; exact hle.trans hd1
    · simp only [hm, ↓reduceIte] at hle; exact hle.trans (Nat.zero_le 1)
  conv_lhs => rw [F.as_sum]
  rw [show toW1Poly (∑ d ∈ F.support, monomial d (F.coeff d)) =
      ∑ d ∈ F.support, toW1Poly (monomial d (F.coeff d)) from map_sum _ _ _]
  classical
  have hsum_le : ∀ s : Finset (NonTop4 →₀ ℕ), (∀ d ∈ s, (toW1Poly (monomial d (F.coeff d))).degreeOf m ≤ 1) →
      (∑ d ∈ s, toW1Poly (monomial d (F.coeff d))).degreeOf m ≤ 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (degreeOf_add_le m _ _).trans (max_le (hs a (Finset.mem_insert_self a s))
        (ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)))
  exact hsum_le F.support hmon

private theorem degreeOf_pderiv_le_any {σ : Type*} [DecidableEq σ]
    (s r : σ) (P : MvPolynomial σ K) : (pderiv s P).degreeOf r ≤ P.degreeOf r := by
  refine (MvPolynomial.degreeOf_le_iff).mpr fun d hd ↦ ?_
  have hmem : d + Finsupp.single s (1 : ℕ) ∈ P.support := by
    by_contra hnot
    have h1 := MvPolynomial.notMem_support_iff.mp hnot
    have h2 := MvPolynomial.mem_support_iff.mp hd
    rw [coeff_pderiv, h1, zero_mul] at h2
    exact h2 rfl
  have hle' := MvPolynomial.le_degreeOf_of_mem_support r hmem
  have hge : d r ≤ (d + Finsupp.single s (1 : ℕ)) r := by simp only [Finsupp.add_apply]; omega
  exact hge.trans hle'

/-- **Exact Order-2 Specht Characterization (`isSpechtW1_of_w1Deriv_eq_zero`):**
Over ANY infinite field `K`, if `P` is multiaffine and BOTH `topASub P`, `topBSub P`, and ALL FOUR
of their first-order `W₁`-partial derivatives vanish on `{W₁ = x₁⁴}`, then `IsSpechtW1 P` holds! -/
theorem isSpechtW1_of_w1Deriv_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hA0 : ∀ (x₁ : K) (f : NonTop4 → K),
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (topASub P) = 0)
    (hB0 : ∀ (x₁ : K) (f : NonTop4 → K),
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (topBSub P) = 0)
    (hA1 : ∀ (m : Fin 4) (x₁ : K) (f : NonTop4 → K),
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (pderiv (w1Sub m) (topASub P)) = 0)
    (hB1 : ∀ (m : Fin 4) (x₁ : K) (f : NonTop4 → K),
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (pderiv (w1Sub m) (topBSub P)) = 0) :
    IsSpechtW1 P := by
  classical
  have hsingle (F : MvPolynomial NonTop4 K) (hFMA : ∀ v : NonTop4, F.degreeOf v ≤ 1)
      (h0 : ∀ (x₁ : K) (f : NonTop4 → K),
        eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) F = 0)
      (h1 : ∀ (m : Fin 4) (x₁ : K) (f : NonTop4 → K),
        eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) (pderiv (w1Sub m) F) = 0) :
      ∀ (s t : K) (f : NonTop4 → K), eval (affW1NonTop s t f) F = s ^ 2 * eval f F := by
    have hdiag0 (G : MvPolynomial NonTop4 K)
        (hG : ∀ (x₁ : K) (f : NonTop4 → K),
          eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) G = 0) :
        aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial (MvPolynomial NonW1 K))) (toW1Poly G) = 0 := by
      refine Polynomial.ext fun n ↦ ?_
      rw [Polynomial.coeff_zero]
      have hzero : ∀ g : NonW1 → K,
          eval g ((aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial (MvPolynomial NonW1 K)))
            (toW1Poly G)).coeff n) = 0 := by
        intro g
        -- Evaluate the polynomial in X at every x₁ : K using Polynomial.eval_map!
        let q : Polynomial K := Polynomial.map (MvPolynomial.eval g)
          (aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial (MvPolynomial NonW1 K))) (toW1Poly G))
        have hq_eval (x₁ : K) : q.eval x₁ = 0 := by
          let f : NonTop4 → K := fun v ↦ if hv : Cube.weight v.1 = 1 then x₁ else g ⟨v, hv⟩
          have hf_eq : (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else f v) = f := by
            funext v; dsimp only [f]; split_ifs <;> rfl
          have hev := hG x₁ f
          rw [hf_eq, ← eval_toW1Poly G f] at hev
          have hq_eq : q.eval x₁ = eval (fun m : Fin 4 ↦ f (w1Sub m))
              (MvPolynomial.map (MvPolynomial.eval (fun u : NonW1 ↦ f u.1)) (toW1Poly G)) := by
            have hg_eq : (fun u : NonW1 ↦ f u.1) = g := by funext u; simp [f, u.2]
            have hfm : (fun m : Fin 4 ↦ f (w1Sub m)) = fun _ : Fin 4 ↦ x₁ := by
              funext m; simp [f, w1Sub_weight m]
            rw [hg_eq, hfm]
            dsimp only [q]
            clear hev hG hf_eq hg_eq hfm f
            induction toW1Poly G using MvPolynomial.induction_on with
            | C p => simp
            | add p₁ p₂ ih₁ ih₂ =>
              simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
            | mul_X p₁ m ih₁ =>
              simp only [map_mul, aeval_X, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
                Polynomial.eval_X, MvPolynomial.map_X, eval_X, ih₁]
          rw [hq_eq, hev]
        have hq0 : q = 0 := by
          by_contra hne
          have hfin : (q.roots.toFinset : Set K).Finite := Finset.finite_toSet _
          have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
          obtain ⟨x₁, -, hx₁⟩ := (hinf.sdiff hfin).nonempty
          exact hx₁ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hne).mpr (Polynomial.IsRoot.def.mpr (hq_eval x₁)))))
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff n) hq0
        simpa only [q, Polynomial.coeff_map, Polynomial.coeff_zero] using hc
      exact CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonW1 K) ≠ 0) fun g _ ↦ hzero g
    have hdiagA := hdiag0 F h0
    have hdiagA1 : ∀ m : Fin 4,
        aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial (MvPolynomial NonW1 K)))
          (pderiv m (toW1Poly F)) = 0 := fun m ↦ by
      rw [pderiv_toW1Poly]; exact hdiag0 (pderiv (w1Sub m) F) (h1 m)
    obtain ⟨c₁, c₂, hsp⟩ := eq_specht_of_shift_order_ge_two (toW1Poly F)
      (degreeOf_toW1Poly_le_one hFMA) hdiagA hdiagA1
    intro s t f
    rw [← eval_toW1Poly F (affW1NonTop s t f), ← eval_toW1Poly F f]
    have hnonw1 : (fun u : NonW1 ↦ affW1NonTop s t f u.1) = (fun u : NonW1 ↦ f u.1) := by
      funext u; simp [affW1NonTop, u.2]
    rw [hnonw1, hsp]
    simp only [map_add, map_mul, map_sub, map_C, map_X, eval_C, eval_X, affW1NonTop,
      w1Sub_weight, ↓reduceIte]
    ring
  intro s t f
  exact ⟨hsingle (topASub P) (fun v ↦ degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le_any top4V w P).trans (hMA w)) v) hA0 hA1 s t f,
    hsingle (topBSub P) (fun v ↦ degreeOf_restrictNonTop_le hMA v) hB0 hB1 s t f⟩

/-- On the generic 5-cube `Q_5`, `affW1Init s t` scales `lowerA4` and `lowerB4` by `s²` when `IsSpechtW1 P`. -/
private theorem eval_lowerAB_affW1Init [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hSp : IsSpechtW1 P) (s t : K) (a : InitialData 4 K) (j : Fin 5) :
    eval (affW1Init s t a) (lowerA4 (polyFn P) j) = s ^ 2 * eval a (lowerA4 (polyFn P) j) ∧
    eval (affW1Init s t a) (lowerB4 (polyFn P) j) = s ^ 2 * eval a (lowerB4 (polyFn P) j) := by
  have hfn : (fun v : NonTop4 ↦ affW1Init s t a (lowerInitSub j v)) =
      affW1NonTop s t (fun v : NonTop4 ↦ a (lowerInitSub j v)) := by
    funext v
    have hw : Cube.weight (lowerInitSub j v).1 = Cube.weight v.1 := by
      simp [lowerInitSub, lowerInit, Cube.CountingCompletion.weight_insertNth]
    simp [affW1Init, affW1NonTop, hw]
  constructor
  · rw [lowerA4_eq_rename_topASub hMA j, eval_rename, eval_rename]
    change eval (fun v : NonTop4 ↦ affW1Init s t a (lowerInitSub j v)) (topASub P) = _
    rw [hfn, (hSp s t _).1]; rfl
  · rw [lowerB4_eq_rename_topBSub hMA j, eval_rename, eval_rename]
    change eval (fun v : NonTop4 ↦ affW1Init s t a (lowerInitSub j v)) (topBSub P) = _
    rw [hfn, (hSp s t _).2]; rfl

private theorem upperProf_affW1Init [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hSp : IsSpechtW1 P) {s : K} (hs : s ≠ 0) (t : K) (a : InitialData 4 K) (k : Fin 5)
    (hA : ∀ j : Fin 5, j ≠ k → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then affW1Init s t a ⟨_, hw⟩
      else -eval (affW1Init s t a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
            eval (affW1Init s t a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))) =
    update (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1))))
      bot4V (s * a (w1Init k) + t) := by
  funext v
  by_cases hv0 : v = bot4V
  · subst hv0
    rw [update_self]
    have hlt : Cube.weight (Fin.insertNth k true bot4V.1) < 4 := by
      have : ∀ k' : Fin 5, Cube.weight (Fin.insertNth k' true bot4V.1) < 4 := by decide
      exact this k
    have hw1 : Cube.weight (Fin.insertNth k true bot4V.1) = 1 := by
      have : ∀ k' : Fin 5, Cube.weight (Fin.insertNth k' true bot4V.1) = 1 := by decide
      exact this k
    have hveq : (⟨Fin.insertNth k true bot4V.1, hlt⟩ : InitialVertex 4) = w1Init k := by
      apply Subtype.ext
      have : ∀ k' : Fin 5, Fin.insertNth k' true bot4V.1 = (w1Init k').1 := by decide
      exact this k
    simp only [hlt, ↓reduceDIte, affW1Init]
    rw [ite_eq_left hw1, hveq]
  · rw [update_of_ne hv0]
    by_cases hw : Cube.weight (Fin.insertNth k true v.1) < 4
    · simp only [hw, ↓reduceDIte, affW1Init]
      have hne1 : Cube.weight (Fin.insertNth k true v.1) ≠ 1 := by
        intro h1
        have : ∀ k' : Fin 5, ∀ u : Vertex 4, Cube.weight (Fin.insertNth k' true u) = 1 → u = bot4V.1 := by decide
        exact hv0 (Subtype.ext (this k v.1 h1))
      simp only [hne1, ↓reduceIte]
    · simp only [hw, ↓reduceDIte]
      have hlow := eval_lowerAB_affW1Init hMA hSp s t a (missCoord (Fin.insertNth k true v.1))
      rw [hlow.1, hlow.2]
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
      have hne : missCoord (Fin.insertNth k true v.1) ≠ k := by
        have : ∀ k' : Fin 5, ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth k' true u.1) < 4 →
            missCoord (Fin.insertNth k' true u.1) ≠ k' := by decide
        exact this k v hw
      have hAj := hA _ hne
      field_simp [hs2, hAj]

/-- **Generic 5-Cube Nonvanishing of `upper 0` for `wronskianSub` & `upper 1` for `topASub`:**
On the full unconstrained 5-cube `Q_5`, for any `AllDegCandidate P` over an infinite field `K`,
there exists `a : InitialData 4 K` with `a (w1Init 0) ≠ a (w1Init 1)`, all `lowerA4 j ≠ 0`,
`wronskianSub P bot4V ≠ 0` on `upper 0`, AND `topASub P ≠ 0` on `upper 1`! -/
private theorem exists_generic_cube5_point [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ∃ a : InitialData 4 K,
      a (w1Init 0) ≠ a (w1Init 1) ∧
      (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) ∧
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))))
        (wronskianSub P bot4V) ≠ 0 ∧
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))))
        (topASub P) ≠ 0 := by
  classical
  -- Step 1: Build the cleared polynomial `CW0` for `wronskianSub P bot4V` on `upper 0` (nonzero!).
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 :=
    fun v ↦ degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le_any top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 :=
    fun v ↦ degreeOf_restrictNonTop_le h.multiAffine v
  have hW_deg : ∀ m : Fin 4, (wronskianSub P bot4V).degreeOf ⟨lagW3 m, lagW3_ne_top4V m⟩ ≤ 2 := by
    intro m
    rw [wronskianSub]
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add
        ((degreeOf_pderiv_le_any _ _ _).trans (hA1 _)) (hB1 _))
    · exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hA1 _)
        ((degreeOf_pderiv_le_any _ _ _).trans (hB1 _)))
  let clearedUpper (k : Fin 5) (deg : ℕ) (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ Q.support,
      C (Q.coeff d) *
        (∏ r : Fin 4, (-lowerB4 (polyFn P) (k.succAbove r)) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩ *
          (lowerA4 (polyFn P) (k.succAbove r)) ^ (deg - d ⟨lagW3 r, lagW3_ne_top4V r⟩)) *
        (∏ v ∈ d.support,
          if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then (X ⟨_, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d v
          else 1)
  have heval_cl (k : Fin 5) (deg : ℕ) (Q : MvPolynomial NonTop4 K)
      (hQd : ∀ r : Fin 4, Q.degreeOf ⟨lagW3 r, lagW3_ne_top4V r⟩ ≤ deg)
      (a : InitialData 4 K) (hA : ∀ j : Fin 5, j ≠ k → eval a (lowerA4 (polyFn P) j) ≠ 0) :
      eval a (clearedUpper k deg Q) =
        (∏ r : Fin 4, eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ deg) *
          eval (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
            else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
                  eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))) Q := by
    let prof : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))
    dsimp only [clearedUpper]
    conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    conv_rhs =>
      rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
      simp only [map_pow, eval_X]
    conv_lhs => rw [map_mul, map_mul, eval_C, map_prod, map_prod]
    have hsplit : ∏ v ∈ d.support, prof v ^ d v =
        (∏ r : Fin 4, prof ⟨lagW3 r, lagW3_ne_top4V r⟩ ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩) *
        (∏ v ∈ d.support, if Cube.weight (Fin.insertNth k true v.1) < 4 then prof v ^ d v else 1) := by
      have hw3_iff (v : NonTop4) :
          ¬ Cube.weight (Fin.insertNth k true v.1) < 4 ↔ ∃ r : Fin 4, v = ⟨lagW3 r, lagW3_ne_top4V r⟩ := by
        constructor
        · intro hge
          have hv3 : Cube.weight v.1 = 3 := by
            have : ∀ k' : Fin 5, ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth k' true u.1) < 4 →
                Cube.weight u.1 = 3 := by decide
            exact this k v hge
          obtain ⟨r, hr⟩ := (weight_eq_three_iff v.1).mp hv3
          exact ⟨r, Subtype.ext hr⟩
        · rintro ⟨r, rfl⟩
          have : ∀ k' : Fin 5, ∀ r' : Fin 4, ¬ Cube.weight (Fin.insertNth k' true (lagW3 r')) < 4 := by decide
          exact this k r
      have hpart := (Finset.prod_filter_mul_prod_filter_not d.support
        (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth k true v.1) < 4)
        (fun v ↦ prof v ^ d v)).symm
      rw [hpart]
      congr 1
      · let img : Finset NonTop4 := Finset.univ.image fun r : Fin 4 ↦ (⟨lagW3 r, lagW3_ne_top4V r⟩ : NonTop4)
        have hsub : d.support.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth k true v.1) < 4) ⊆ img := by
          intro v hv
          obtain ⟨r, hr⟩ := (hw3_iff v).mp (Finset.mem_filter.mp hv).2
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
        rw [Finset.prod_subset hsub (fun v _ hnot ↦ by
          have hv0 : d v = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,
              by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ‹_›; exact (hw3_iff _).mpr ⟨r, rfl⟩⟩)
          rw [hv0, pow_zero])]
        rw [Finset.prod_image (fun r₁ _ r₂ _ h ↦ by
          have : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b := by decide
          exact this r₁ r₂ (congrArg Subtype.val h))]
      · rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth k true v.1) < 4 <;> simp [hw]
    rw [hsplit]
    have hnon3 : ∏ v ∈ d.support, eval a (if hw : Cube.weight (Fin.insertNth k true v.1) < 4
          then (X ⟨_, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d v else 1) =
        ∏ v ∈ d.support, if Cube.weight (Fin.insertNth k true v.1) < 4 then prof v ^ d v else 1 := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth k true v.1) < 4 <;> simp [hw, prof]
    rw [hnon3]
    have h3 : (∏ r : Fin 4, eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ deg) *
        (∏ r : Fin 4, prof ⟨lagW3 r, lagW3_ne_top4V r⟩ ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩) =
        ∏ r : Fin 4, eval a ((-lowerB4 (polyFn P) (k.succAbove r)) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩ *
          (lowerA4 (polyFn P) (k.succAbove r)) ^ (deg - d ⟨lagW3 r, lagW3_ne_top4V r⟩)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hge : ¬ Cube.weight (Fin.insertNth k true (lagW3 r)) < 4 := by
        have : ∀ k' : Fin 5, ∀ r' : Fin 4, ¬ Cube.weight (Fin.insertNth k' true (lagW3 r')) < 4 := by decide
        exact this k r
      have hmc : missCoord (Fin.insertNth k true (lagW3 r)) = k.succAbove r := by
        have : ∀ k' : Fin 5, ∀ r' : Fin 4, missCoord (Fin.insertNth k' true (lagW3 r')) = k'.succAbove r' := by decide
        exact this k r
      have hle : d ⟨lagW3 r, lagW3_ne_top4V r⟩ ≤ deg :=
        (MvPolynomial.le_degreeOf_of_mem_support _ hd).trans (hQd r)
      have hAr : eval a (lowerA4 (polyFn P) (k.succAbove r)) ≠ 0 := hA _ (Fin.succAbove_ne k r)
      simp only [prof, hge, ↓reduceDIte, hmc, map_mul, map_pow, map_neg]
      rw [div_pow, mul_comm (eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ deg),
        mul_comm ((-eval a (lowerB4 (polyFn P) (k.succAbove r))) ^ d _)]
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hAr)]
      have hadd : deg - d ⟨lagW3 r, lagW3_ne_top4V r⟩ + d ⟨lagW3 r, lagW3_ne_top4V r⟩ = deg :=
        Nat.sub_add_cancel hle
      symm
      calc eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ (deg - d ⟨lagW3 r, lagW3_ne_top4V r⟩) *
            (-eval a (lowerB4 (polyFn P) (k.succAbove r))) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩ *
            eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩
          = (-eval a (lowerB4 (polyFn P) (k.succAbove r))) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩ *
            (eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ (deg - d ⟨lagW3 r, lagW3_ne_top4V r⟩) *
             eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩) := by ring
        _ = (-eval a (lowerB4 (polyFn P) (k.succAbove r))) ^ d ⟨lagW3 r, lagW3_ne_top4V r⟩ *
            eval a (lowerA4 (polyFn P) (k.succAbove r)) ^ deg := by rw [← pow_add, hadd]
    rw [← h3]; ring
  -- Step 2: For ANY nonzero `Q : MvPolynomial NonTop4 K` with `deg_W3 ≤ deg`, `clearedUpper k deg Q ≠ 0`
  -- by Möbius surjectivity on the 4 disjoint private weight-3 vertices `edgeY5 (k.succAbove r) k`!
  have hcl_ne (k : Fin 5) (deg : ℕ) (Q : MvPolynomial NonTop4 K) (hQne : Q ≠ 0)
      (hQd : ∀ r : Fin 4, Q.degreeOf ⟨lagW3 r, lagW3_ne_top4V r⟩ ≤ deg) :
      clearedUpper k deg Q ≠ 0 := by
    intro h0
    let Rz := MvPolynomial (InitialVertex 4 ⊕ Fin 4) K
    let upMap : NonTop4 → InitialVertex 4 ⊕ Fin 4 := fun v ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then Sum.inl ⟨_, hw⟩
      else Sum.inr (w3Idx v.1)
    have hup_inj : Function.Injective upMap := by
      intro u v huv
      by_cases hu : Cube.weight (Fin.insertNth k true u.1) < 4 <;>
        by_cases hv : Cube.weight (Fin.insertNth k true v.1) < 4
      · simp only [upMap, hu, hv, ↓reduceDIte] at huv
        have hval := congrArg Subtype.val (Sum.inl.inj huv)
        exact Subtype.ext (funext fun r ↦ by
          have := congrFun hval (k.succAbove r); simpa using this)
      · simp only [upMap, hu, hv, ↓reduceDIte] at huv; exact absurd huv Sum.inl_ne_inr
      · simp only [upMap, hu, hv, ↓reduceDIte] at huv; exact absurd huv Sum.inr_ne_inl
      · simp only [upMap, hu, hv, ↓reduceDIte] at huv
        exact w3Idx_inj_of_ge4 k u v hu hv (Sum.inr.inj huv)
    have hdeg_ren (j : Fin 5) (s : NonTop4) (F : MvPolynomial NonTop4 K) :
        (rename (lowerInitSub j) F).degreeOf (lowerInitSub j s) ≤ F.degreeOf s := by
      have hmon (d : NonTop4 →₀ ℕ) (hd : d ∈ F.support) :
          (rename (lowerInitSub j) (monomial d (F.coeff d))).degreeOf (lowerInitSub j s) ≤ F.degreeOf s := by
        rw [monomial_eq, map_mul, rename_C, Finsupp.prod, map_prod]
        simp_rw [map_pow, rename_X]
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add]
        have hprod : ∀ t : Finset NonTop4,
            (∏ v ∈ t, (X (lowerInitSub j v) : MvPolynomial (InitialVertex 4) K) ^ d v).degreeOf (lowerInitSub j s) ≤
              if s ∈ t then d s else 0 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha]
            refine (degreeOf_mul_le _ _ _).trans ?_
            have ha_le : ((X (lowerInitSub j a) : MvPolynomial (InitialVertex 4) K) ^ d a).degreeOf (lowerInitSub j s) ≤
                if a = s then d a else 0 := by
              by_cases has : a = s
              · subst has
                simp only [↓reduceIte]
                induction d a with
                | zero => simp
                | succ m ihm =>
                  rw [pow_succ]
                  exact (degreeOf_mul_le _ _ _).trans (by
                    have hdx : (X (lowerInitSub j a) : MvPolynomial (InitialVertex 4) K).degreeOf (lowerInitSub j a) = 1 := by simp
                    rw [hdx]; omega)
              · have hne : lowerInitSub j s ≠ lowerInitSub j a := fun h ↦ has (lowerInitSub_injective j h).symm
                simp only [has, ↓reduceIte]
                induction d a with
                | zero => simp
                | succ m ihm =>
                  rw [pow_succ]
                  exact (degreeOf_mul_le _ _ _).trans (by rw [MvPolynomial.degreeOf_X_of_ne hne]; omega)
            by_cases has : a = s
            · subst has; simp only [↓reduceIte, ha, Finset.mem_insert_self] at ha_le ih ⊢; omega
            · have hmem : s ∈ insert a t ↔ s ∈ t := by simp [Finset.mem_insert, Ne.symm has]
              simp only [has, ↓reduceIte, hmem] at ha_le ih ⊢; omega
        have hle := hprod d.support
        by_cases hs : s ∈ d.support
        · simp only [hs, ↓reduceIte] at hle
          exact hle.trans (MvPolynomial.le_degreeOf_of_mem_support s hd)
        · simp only [hs, ↓reduceIte] at hle; exact hle.trans (Nat.zero_le _)
      conv_lhs => rw [F.as_sum, map_sum]
      have hsum_le : ∀ t : Finset (NonTop4 →₀ ℕ),
          (∀ d ∈ t, (rename (lowerInitSub j) (monomial d (F.coeff d))).degreeOf (lowerInitSub j s) ≤ F.degreeOf s) →
          (∑ d ∈ t, rename (lowerInitSub j) (monomial d (F.coeff d))).degreeOf (lowerInitSub j s) ≤ F.degreeOf s := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact (degreeOf_add_le _ _ _).trans (max_le (ht a (Finset.mem_insert_self a t))
            (ih fun d hd ↦ ht d (Finset.mem_insert_of_mem hd)))
      exact hsum_le F.support hmon
    have hpderiv_ren (j : Fin 5) (s : NonTop4) (F : MvPolynomial NonTop4 K) :
        pderiv (lowerInitSub j s) (rename (lowerInitSub j) F) = rename (lowerInitSub j) (pderiv s F) := by
      induction F using MvPolynomial.induction_on with
      | C c => simp
      | add f g ihf ihg => simp [ihf, ihg]
      | mul_X f v ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul, pderiv_X]
        by_cases hvs : v = s
        · subst hvs; simp
        · have hne : lowerInitSub j v ≠ lowerInitSub j s := fun h ↦ hvs (lowerInitSub_injective j h)
          simp [hvs, hne]
    let denP (r : Fin 4) : Rz :=
      X (Sum.inr r) * rename Sum.inl (pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r))
        (lowerA4 (polyFn P) (k.succAbove r))) +
      rename Sum.inl (pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r))
        (lowerB4 (polyFn P) (k.succAbove r)))
    have hW_ne (r : Fin 4) :
        rename (lowerInitSub (k.succAbove r))
          (wronskianSub P ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩) ≠ 0 := by
      intro hz
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (lowerInitSub_injective _) (by rw [hz, map_zero]))
    have hden_ne (r : Fin 4) : denP r ≠ 0 := by
      intro hdz
      have hev_t (t : K) (a : InitialData 4 K) :
          t * eval a (pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerA4 (polyFn P) (k.succAbove r))) +
          eval a (pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerB4 (polyFn P) (k.succAbove r))) = 0 := by
        have h1 := congrArg (MvPolynomial.eval (Sum.elim a (fun _ : Fin 4 ↦ t))) hdz
        dsimp only [denP] at h1
        rw [map_zero, map_add, map_mul, eval_X, eval_rename, eval_rename] at h1
        exact h1
      have hB0 : pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerB4 (polyFn P) (k.succAbove r)) = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0)
          fun a _ ↦ by simpa using hev_t 0 a
      have hA0 : pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerA4 (polyFn P) (k.succAbove r)) = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0)
          fun a _ ↦ by
            have hb := congrArg (MvPolynomial.eval a) hB0; rw [map_zero] at hb
            have h1 := hev_t 1 a; rw [hb, one_mul, add_zero] at h1; exact h1
      have hW0 : rename (lowerInitSub (k.succAbove r))
          (wronskianSub P ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩) = 0 := by
        rw [wronskianSub, map_sub, map_mul, map_mul,
          ← lowerA4_eq_rename_topASub h.multiAffine, ← lowerB4_eq_rename_topBSub h.multiAffine]
        have hpdA : rename (lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topASub P)) =
            pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerA4 (polyFn P) (k.succAbove r)) := by
          rw [lowerA4_eq_rename_topASub h.multiAffine, edgeY5_eq_lowerInit, hpderiv_ren]
        have hpdB : rename (lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topBSub P)) =
            pderiv (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (lowerB4 (polyFn P) (k.succAbove r)) := by
          rw [lowerB4_eq_rename_topBSub h.multiAffine, edgeY5_eq_lowerInit, hpderiv_ren]
        rw [hpdA, hpdB, hA0, hB0]; ring
      exact hW_ne r hW0
    let bigG : Rz :=
      rename upMap Q *
      ∏ r : Fin 4,
        (rename Sum.inl (rename (lowerInitSub (k.succAbove r))
          (wronskianSub P ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩)) * denP r)
    have hbigG_ne : bigG ≠ 0 := by
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mul_ne_zero ?_ (hden_ne r))
      · intro hz; exact hQne (rename_injective _ hup_inj (by rw [hz, map_zero]))
      · intro hz; exact hW_ne r (rename_injective Sum.inl Sum.inl_injective (by rw [hz, map_zero]))
    have hexPt : ∃ pt : (InitialVertex 4 ⊕ Fin 4) → K, eval pt bigG ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbigG_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : Rz) ≠ 0) fun f _ ↦ hall f)
    obtain ⟨pt, hpt⟩ := hexPt
    let aBase : InitialData 4 K := fun w ↦ pt (Sum.inl w)
    let zTgt : Fin 4 → K := fun r ↦ pt (Sum.inr r)
    have hpt' := mul_ne_zero_iff.mp (by rwa [map_mul] at hpt)
    have hQ_pt : eval (pt ∘ upMap) Q ≠ 0 := by have h1 := hpt'.1; rwa [eval_rename] at h1
    have hhits (r : Fin 4) : ∃ t : K,
        eval (update aBase (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) t) (lowerA4 (polyFn P) (k.succAbove r)) ≠ 0 ∧
        -eval (update aBase (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) t) (lowerB4 (polyFn P) (k.succAbove r)) /
          eval (update aBase (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) t) (lowerA4 (polyFn P) (k.succAbove r)) = zTgt r := by
      have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hpt'.2)) r (Finset.mem_univ r)
      have h1' := mul_ne_zero_iff.mp (by rwa [map_mul] at h1)
      let e := edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)
      have hAe_deg : (lowerA4 (polyFn P) (k.succAbove r)).degreeOf e ≤ 1 := by
        rw [lowerA4_eq_rename_topASub h.multiAffine, show e = lowerInitSub (k.succAbove r)
          ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ from edgeY5_eq_lowerInit _ _ _]
        exact (hdeg_ren _ _ _).trans (hA1 _)
      have hBe_deg : (lowerB4 (polyFn P) (k.succAbove r)).degreeOf e ≤ 1 := by
        rw [lowerB4_eq_rename_topBSub h.multiAffine, show e = lowerInitSub (k.succAbove r)
          ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ from edgeY5_eq_lowerInit _ _ _]
        exact (hdeg_ren _ _ _).trans (hB1 _)
      have hW_ev : eval aBase (pderiv e (lowerA4 (polyFn P) (k.succAbove r))) *
          eval aBase (lowerB4 (polyFn P) (k.succAbove r)) -
          eval aBase (lowerA4 (polyFn P) (k.succAbove r)) *
          eval aBase (pderiv e (lowerB4 (polyFn P) (k.succAbove r))) ≠ 0 := by
        have h2 := h1'.1; rw [eval_rename, eval_rename] at h2
        rw [wronskianSub, map_sub, map_mul, map_mul] at h2
        have hpdA : eval (aBase ∘ lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topASub P)) =
            eval aBase (pderiv e (lowerA4 (polyFn P) (k.succAbove r))) := by
          rw [lowerA4_eq_rename_topASub h.multiAffine, show e = lowerInitSub (k.succAbove r)
            ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ from edgeY5_eq_lowerInit _ _ _,
            hpderiv_ren, eval_rename]
        have hpdB : eval (aBase ∘ lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topBSub P)) =
            eval aBase (pderiv e (lowerB4 (polyFn P) (k.succAbove r))) := by
          rw [lowerB4_eq_rename_topBSub h.multiAffine, show e = lowerInitSub (k.succAbove r)
            ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ from edgeY5_eq_lowerInit _ _ _,
            hpderiv_ren, eval_rename]
        have hAeq : eval (aBase ∘ lowerInitSub (k.succAbove r)) (topASub P) =
            eval aBase (lowerA4 (polyFn P) (k.succAbove r)) := by
          rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename]
        have hBeq : eval (aBase ∘ lowerInitSub (k.succAbove r)) (topBSub P) =
            eval aBase (lowerB4 (polyFn P) (k.succAbove r)) := by
          rw [lowerB4_eq_rename_topBSub h.multiAffine, eval_rename]
        change eval (aBase ∘ lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topASub P)) *
          eval (aBase ∘ lowerInitSub (k.succAbove r)) (topBSub P) -
          eval (aBase ∘ lowerInitSub (k.succAbove r)) (topASub P) *
          eval (aBase ∘ lowerInitSub (k.succAbove r))
            (pderiv ⟨lagW3 (dIdx (k.succAbove r) k), lagW3_ne_top4V _⟩ (topBSub P)) ≠ 0 at h2
        rwa [hpdA, hpdB, hAeq, hBeq] at h2
      have hD_ev : zTgt r * eval aBase (pderiv e (lowerA4 (polyFn P) (k.succAbove r))) +
          eval aBase (pderiv e (lowerB4 (polyFn P) (k.succAbove r))) ≠ 0 := by
        have h2 := h1'.2; dsimp only [denP] at h2
        rw [map_add, map_mul, eval_X, eval_rename, eval_rename] at h2; exact h2
      let a0 := eval (update aBase e 0) (lowerA4 (polyFn P) (k.succAbove r))
      let a1 := eval aBase (pderiv e (lowerA4 (polyFn P) (k.succAbove r)))
      let b0 := eval (update aBase e 0) (lowerB4 (polyFn P) (k.succAbove r))
      let b1 := eval aBase (pderiv e (lowerB4 (polyFn P) (k.succAbove r)))
      have hlinA (t : K) : eval (update aBase e t) (lowerA4 (polyFn P) (k.succAbove r)) = a0 + t * a1 := by
        have h1 := eval_update_of_degreeOf_le_one hAe_deg aBase t
        have h2 := eval_update_of_degreeOf_le_one hAe_deg aBase 0
        linear_combination h1 - h2
      have hlinB (t : K) : eval (update aBase e t) (lowerB4 (polyFn P) (k.succAbove r)) = b0 + t * b1 := by
        have h1 := eval_update_of_degreeOf_le_one hBe_deg aBase t
        have h2 := eval_update_of_degreeOf_le_one hBe_deg aBase 0
        linear_combination h1 - h2
      have hW0 : a1 * b0 - a0 * b1 ≠ 0 := by
        have hA_b := hlinA (aBase e); rw [update_eq_self] at hA_b
        have hB_b := hlinB (aBase e); rw [update_eq_self] at hB_b
        intro h0'; apply hW_ev; rw [hA_b, hB_b]; linear_combination h0'
      let t := -(zTgt r * a0 + b0) / (zTgt r * a1 + b1)
      have hden : zTgt r * a1 + b1 ≠ 0 := hD_ev
      have hAt : a0 + t * a1 ≠ 0 := by
        intro h0'; apply hW0
        have h1 : (zTgt r * a1 + b1) * (a0 + t * a1) = 0 := by rw [h0', mul_zero]
        have h2 : (zTgt r * a1 + b1) * t = -(zTgt r * a0 + b0) := by
          dsimp only [t]; field_simp [hden]
        linear_combination -h1 + a1 * h2
      refine ⟨t, by rw [hlinA t]; exact hAt, ?_⟩
      rw [hlinA t, hlinB t, div_eq_iff hAt]
      have h2 : (zTgt r * a1 + b1) * t = -(zTgt r * a0 + b0) := by
        dsimp only [t]; field_simp [hden]
      linear_combination -h2
    let aNew : InitialData 4 K := fun w ↦
      if hex : ∃ r : Fin 4, edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r) = w then (hhits hex.choose).choose
      else aBase w
    have hlow_eq (r : Fin 4) :
        aNew ∘ lowerInitSub (k.succAbove r) =
          update aBase (edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)) (hhits r).choose ∘
            lowerInitSub (k.succAbove r) := by
      funext v; dsimp only [Function.comp_apply, aNew]
      by_cases hv : lowerInitSub (k.succAbove r) v = edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r)
      · rw [hv, update_self]
        have hex : ∃ r' : Fin 4, edgeY5 (k.succAbove r') k (Fin.succAbove_ne k r') =
            edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r) := ⟨r, rfl⟩
        rw [dite_eq_left hex]
        have heq : hex.choose = r := by
          by_contra hne
          exact edgeY5_disj_succAbove k hex.choose r hne hex.choose_spec
        have hch : ∀ r₁ r₂ : Fin 4, r₁ = r₂ → (hhits r₁).choose = (hhits r₂).choose := by rintro r₁ _ rfl; rfl
        exact hch _ _ heq
      · rw [update_of_ne hv]
        have hnex : ¬ ∃ r' : Fin 4, edgeY5 (k.succAbove r') k (Fin.succAbove_ne k r') =
            lowerInitSub (k.succAbove r) v := by
          rintro ⟨r', hr'⟩
          by_cases hrr' : r' = r
          · subst hrr'; exact hv hr'.symm
          · exact edgeY5_not_in_lower (Fin.succAbove_ne k r')
              (fun h ↦ hrr' (Fin.succAbove_right_injective h).symm) (Fin.succAbove_ne k r) v hr'.symm
        exact dite_eq_right hnex
    have hA_new (j : Fin 5) (hj : j ≠ k) : eval aNew (lowerA4 (polyFn P) j) ≠ 0 := by
      have hjr : k.succAbove (dIdx k j) = j := succAbove_dIdx hj
      rw [← hjr, lowerA4_eq_rename_topASub h.multiAffine, eval_rename, hlow_eq, ← eval_rename,
        ← lowerA4_eq_rename_topASub h.multiAffine]
      exact (hhits (dIdx k j)).choose_spec.1
    have hev0 := congrArg (MvPolynomial.eval aNew) h0
    rw [map_zero, heval_cl k deg Q hQd aNew hA_new] at hev0
    have hQ_zero := (mul_eq_zero.mp hev0).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero deg (hA_new _ (Fin.succAbove_ne k r)))
    have hprof_eq : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then aNew ⟨_, hw⟩
        else -eval aNew (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
              eval aNew (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))) = pt ∘ upMap := by
      funext v; dsimp only [Function.comp_apply, upMap]
      by_cases hw : Cube.weight (Fin.insertNth k true v.1) < 4
      · simp only [hw, ↓reduceDIte, aNew]
        have hnex : ¬ ∃ r : Fin 4, edgeY5 (k.succAbove r) k (Fin.succAbove_ne k r) = ⟨Fin.insertNth k true v.1, hw⟩ := by
          rintro ⟨r, hr⟩
          have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hr
          simp only [edgeY5_val, ne_eq, not_true_eq_false, and_false, decide_false,
            Fin.insertNth_apply_same] at hbit
          exact Bool.false_ne_true hbit
        exact dite_eq_right hnex
      · simp only [hw, ↓reduceDIte]
        have hmc : missCoord (Fin.insertNth k true v.1) = k.succAbove (w3Idx v.1) :=
          missCoord_eq_succAbove_w3Idx k v hw
        rw [hmc, lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, hlow_eq, ← eval_rename, ← eval_rename,
          ← lowerA4_eq_rename_topASub h.multiAffine, ← lowerB4_eq_rename_topBSub h.multiAffine]
        exact (hhits (w3Idx v.1)).choose_spec.2
    rw [hprof_eq] at hQ_zero
    exact hQ_pt hQ_zero
  -- Step 3: Multiply ALL nonzero polynomials on `InitialVertex 4` and evaluate at one point `a`!
  let Big : MvPolynomial (InitialVertex 4) K :=
    (X (w1Init 0) - X (w1Init 1)) *
    (∏ j : Fin 5, lowerA4 (polyFn P) j) *
    clearedUpper 0 2 (wronskianSub P bot4V) *
    clearedUpper 1 1 (topASub P)
  have hBig_ne : Big ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · intro h0
      have h1 := congrArg (MvPolynomial.eval (fun w : InitialVertex 4 ↦ if w = w1Init 0 then (1 : K) else 0)) h0
      have hne : w1Init (0 : Fin 5) ≠ w1Init (1 : Fin 5) := by decide
      simp [Ne.symm hne] at h1
    · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [lowerA4_eq_rename_topASub h.multiAffine j]
      intro h0
      exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
        (rename_injective _ (lowerInitSub_injective j) (by rw [h0, map_zero]))
    · exact hcl_ne 0 2 (wronskianSub P bot4V)
        (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine bot4V) hW_deg
    · exact hcl_ne 1 1 (topASub P)
        (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1 (fun r ↦ hA1 _)
  have hexA : ∃ a : InitialData 4 K, eval a Big ≠ 0 := by
    by_contra hall; push Not at hall
    exact hBig_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0) fun f _ ↦ hall f)
  obtain ⟨a, ha⟩ := hexA
  have ha1 := mul_ne_zero_iff.mp (by rwa [map_mul] at ha)
  have ha1l := ha1.1
  have ha2 := mul_ne_zero_iff.mp (by rwa [map_mul] at ha1l)
  have ha2l := ha2.1
  have ha3 := mul_ne_zero_iff.mp (by rwa [map_mul] at ha2l)
  have hne01 : a (w1Init 0) ≠ a (w1Init 1) := sub_ne_zero.mp (by simpa using ha3.1)
  have hAj : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 := fun j ↦
    (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha3.2)) j (Finset.mem_univ j)
  have hW0_ne : eval (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))))
      (wronskianSub P bot4V) ≠ 0 := by
    have h1 := ha2.2
    rw [heval_cl 0 2 (wronskianSub P bot4V) hW_deg a (fun j _ ↦ hAj j)] at h1
    exact (mul_ne_zero_iff.mp h1).2
  have hA1_ne : eval (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))))
      (topASub P) ≠ 0 := by
    have h1 := ha1.2
    rw [heval_cl 1 1 (topASub P) (fun r ↦ hA1 _) a (fun j _ ↦ hAj j)] at h1
    exact (mul_ne_zero_iff.mp h1).2
  exact ⟨a, hne01, hAj, hW0_ne, hA1_ne⟩

/-- **Unconditional Death of Order-2 Regime `I₁` (`not_isSpechtW1_of_allDegCandidate`):**
NO `AllDegCandidate P` over ANY infinite field `K` (arbitrary characteristic, arbitrary degree
`d ≤ 16`) can satisfy `IsSpechtW1 P` (i.e., `r_A = r_B = 2` is impossible)! -/
theorem not_isSpechtW1_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hSp : IsSpechtW1 P) : False := by
  classical
  obtain ⟨a, hne01, hAj, hW0_ne, hA1_ne⟩ := exists_generic_cube5_point h
  let f₀ : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))
  let f₁ : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))
  have hAdeg : (topASub P).degreeOf bot4V ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le_any top4V u P).trans (h.multiAffine u)) bot4V
  have hBdeg : (topBSub P).degreeOf bot4V ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine bot4V
  let a₀ := eval (update f₀ bot4V 0) (topASub P)
  let a₁ := eval f₀ (pderiv bot4V (topASub P))
  let b₀ := eval (update f₀ bot4V 0) (topBSub P)
  let b₁ := eval f₀ (pderiv bot4V (topBSub P))
  let a₀' := eval (update f₁ bot4V 0) (topASub P)
  let a₁' := eval f₁ (pderiv bot4V (topASub P))
  let b₀' := eval (update f₁ bot4V 0) (topBSub P)
  let b₁' := eval f₁ (pderiv bot4V (topBSub P))
  have hlinA₀ (z : K) : eval (update f₀ bot4V z) (topASub P) = a₀ + z * a₁ := by
    have h1 := eval_update_of_degreeOf_le_one hAdeg f₀ z
    have h2 := eval_update_of_degreeOf_le_one hAdeg f₀ 0
    linear_combination h1 - h2
  have hlinB₀ (z : K) : eval (update f₀ bot4V z) (topBSub P) = b₀ + z * b₁ := by
    have h1 := eval_update_of_degreeOf_le_one hBdeg f₀ z
    have h2 := eval_update_of_degreeOf_le_one hBdeg f₀ 0
    linear_combination h1 - h2
  have hlinA₁ (z : K) : eval (update f₁ bot4V z) (topASub P) = a₀' + z * a₁' := by
    have h1 := eval_update_of_degreeOf_le_one hAdeg f₁ z
    have h2 := eval_update_of_degreeOf_le_one hAdeg f₁ 0
    linear_combination h1 - h2
  have hlinB₁ (z : K) : eval (update f₁ bot4V z) (topBSub P) = b₀' + z * b₁' := by
    have h1 := eval_update_of_degreeOf_le_one hBdeg f₁ z
    have h2 := eval_update_of_degreeOf_le_one hBdeg f₁ 0
    linear_combination h1 - h2
  let e₀ := a (w1Init 0)
  let e₁ := a (w1Init 1)
  have hcross_st (s t : K) (hs : s ≠ 0) :
      (a₀ + (s * e₀ + t) * a₁) * (b₀' + (s * e₁ + t) * b₁') -
      (b₀ + (s * e₀ + t) * b₁) * (a₀' + (s * e₁ + t) * a₁') = 0 := by
    have hlow_st (j : Fin 5) : eval (affW1Init s t a) (lowerA4 (polyFn P) j) ≠ 0 := by
      rw [(eval_lowerAB_affW1Init h.multiAffine hSp s t a j).1]
      exact mul_ne_zero (pow_ne_zero 2 hs) (hAj j)
    have hcross0 : crossPoly4 (polyFn P) (0 : Fin 5) (1 : Fin 5) = 0 :=
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent 0 1
    have hc : eval (affW1Init s t a) (crossPoly4 (polyFn P) (0 : Fin 5) (1 : Fin 5)) = 0 := by
      rw [hcross0, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (affW1Init s t a) 0 (fun j _ ↦ hlow_st j),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (affW1Init s t a) 1 (fun j _ ↦ hlow_st j),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (affW1Init s t a) 0 (fun j _ ↦ hlow_st j),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (affW1Init s t a) 1 (fun j _ ↦ hlow_st j)] at hc
    rw [upperProf_affW1Init h.multiAffine hSp hs t a 0 (fun j _ ↦ hAj j),
      upperProf_affW1Init h.multiAffine hSp hs t a 1 (fun j _ ↦ hAj j),
      hlinA₀, hlinB₀, hlinA₁, hlinB₁] at hc
    have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (affW1Init s t a) (lowerA4 (polyFn P) j)) *
        (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (affW1Init s t a) (lowerA4 (polyFn P) j)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_st j)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_st j)
    have hc' : ((∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (affW1Init s t a) (lowerA4 (polyFn P) j)) *
        (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (affW1Init s t a) (lowerA4 (polyFn P) j))) *
        ((a₀ + (s * e₀ + t) * a₁) * (b₀' + (s * e₁ + t) * b₁') -
         (b₀ + (s * e₀ + t) * b₁) * (a₀' + (s * e₁ + t) * a₁')) = 0 := by
      linear_combination -hc
    exact (mul_eq_zero.mp hc').resolve_left hprod_ne
  let Q : MvPolynomial (Fin 2) K :=
    (C a₀ + (X 0 * C e₀ + X 1) * C a₁) * (C b₀' + (X 0 * C e₁ + X 1) * C b₁') -
    (C b₀ + (X 0 * C e₀ + X 1) * C b₁) * (C a₀' + (X 0 * C e₁ + X 1) * C a₁')
  have hQ0 : Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (R := K) 0) fun f hf ↦ ?_
    have hs : f 0 ≠ 0 := by simpa using hf
    simpa [Q] using hcross_st (f 0) (f 1) hs
  have hpoly_zero (c0 c1 c2 : K) (hval : ∀ x : K, c0 + c1 * x + c2 * x ^ 2 = 0) :
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    let p : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
    have hp0 : p = 0 := by
      by_contra hne
      have hfin : (p.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      obtain ⟨x, -, hx⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hfin).nonempty
      exact hx (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr (Polynomial.IsRoot.def.mpr (by simpa [p] using hval x)))))
    have hc0 : p.coeff 0 = 0 := by rw [hp0, Polynomial.coeff_zero]
    have hc1 : p.coeff 1 = 0 := by rw [hp0, Polynomial.coeff_zero]
    have hc2 : p.coeff 2 = 0 := by rw [hp0, Polynomial.coeff_zero]
    exact ⟨by simpa [p, Polynomial.coeff_C] using hc0,
      by simpa [p, Polynomial.coeff_C] using hc1,
      by simpa [p, Polynomial.coeff_C] using hc2⟩
  have hst_all (s t : K) :
      (a₀ + (s * e₀ + t) * a₁) * (b₀' + (s * e₁ + t) * b₁') -
      (b₀ + (s * e₀ + t) * b₁) * (a₀' + (s * e₁ + t) * a₁') = 0 := by
    have h1 := congrArg (MvPolynomial.eval ![s, t]) hQ0
    simpa [Q] using h1
  have ht0 := hpoly_zero (a₀ * b₀' - b₀ * a₀') ((a₁ * b₀' - b₁ * a₀') + (a₀ * b₁' - b₀ * a₁'))
    (a₁ * b₁' - b₁ * a₁') fun t ↦ by have h1 := hst_all 0 t; linear_combination h1
  have hs0 := hpoly_zero (a₀ * b₀' - b₀ * a₀')
    (e₀ * (a₁ * b₀' - b₁ * a₀') + e₁ * (a₀ * b₁' - b₀ * a₁'))
    (e₀ * e₁ * (a₁ * b₁' - b₁ * a₁')) fun s ↦ by have h1 := hst_all s 0; linear_combination h1
  have h00 : a₀ * b₀' - b₀ * a₀' = 0 := ht0.1
  have h01 : (a₁ * b₀' - b₁ * a₀') + (a₀ * b₁' - b₀ * a₁') = 0 := ht0.2.1
  have h02 : a₁ * b₁' - b₁ * a₁' = 0 := ht0.2.2
  have h10 : e₀ * (a₁ * b₀' - b₁ * a₀') + e₁ * (a₀ * b₁' - b₀ * a₁') = 0 := hs0.2.1
  have hu : a₁ * b₀' - b₁ * a₀' = 0 := by
    have hsub : (e₀ - e₁) * (a₁ * b₀' - b₁ * a₀') = 0 := by linear_combination h10 - e₁ * h01
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne01)
  have hv : a₀ * b₁' - b₀ * a₁' = 0 := by linear_combination h01 - hu
  have hW_val : eval f₀ (wronskianSub P bot4V) = a₁ * b₀ - b₁ * a₀ := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    have hA_f := hlinA₀ (f₀ bot4V); rw [update_eq_self] at hA_f
    have hB_f := hlinB₀ (f₀ bot4V); rw [update_eq_self] at hB_f
    rw [hA_f, hB_f]; ring
  have hA1_val : eval f₁ (topASub P) = a₀' + f₁ bot4V * a₁' := by
    have hA_f := hlinA₁ (f₁ bot4V); rwa [update_eq_self] at hA_f
  have hprod0 : (a₁ * b₀ - b₁ * a₀) * (a₀' + f₁ bot4V * a₁') = 0 := by
    have h1 : (a₁ * b₀ - b₁ * a₀) * a₀' = 0 := by linear_combination a₀ * hu - a₁ * h00
    have h2' : (a₁ * b₀ - b₁ * a₀) * a₁' = 0 := by linear_combination -a₁ * hv + a₀ * h02
    linear_combination h1 + f₁ bot4V * h2'
  rw [← hW_val, ← hA1_val] at hprod0
  exact mul_ne_zero hW0_ne hA1_ne hprod0

end RegimeI1Order2

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
