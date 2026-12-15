module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1A

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 1B (`Step1A2`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of Subcases `4B-3` and `4B-1` of Step 1 (`all_zero`),
building on `LeafBetaH2ClassAconstBranchIIbStep1A.lean`:

1. **Section 1 — Single-Denominator Clearing (`clearedUpperEval4`):**
   - For any `r ≠ 4` and any multiaffine `Q` free of `{y₀, y₁, y₂}`, `clearedUpperEval4 P r Q`
     clears ONLY `lowerA4 (polyFn P) 4` (`eval a (clearedUpperEval4 P r Q) = eval a (lowerA4 4) * Q(U_r)`),
     making bit-4 `= 1` hyperplane specializations (`e23 = 0`, `w23_3 = 0`, `e13 = 0`, `w13_3 = 0`, `e12 = 0`)
     completely independent of `lowerA4 0..3`.
2. **Section 2 — Subcase `4B-3` (`f₁₀ ≠ 0 ∧ g₁₀ ≠ 0 → False`).**
3. **Section 3 — Subcase `4B-1` (`g₁₀ = 0 ∧ f₁₀ ≠ 0 → False`), yielding `AllZeroHyp.f10_eq_zero`.**
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbStep1A2

variable {K : Type*} [Field K]

/-! ## 1. Single-Denominator Clearing (`clearedUpperEval4`) for `{y₀, y₁, y₂}`-free Polynomials -/

/-- Single-lower cleared evaluation of a `{y₀, y₁, y₂}`-free multiaffine polynomial `Q` on `U_r`
(`r ≠ 4`), clearing ONLY `lowerA4 (polyFn P) 4` (so any bit-4 `= 1` specialization preserves the
denominator). -/
def clearedUpperEval4 (P : MvPolynomial (Vertex 4) K) (r : Fin 5)
    (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ Q.support, C (Q.coeff d) *
    (∏ u : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else if u = w3Sub 3 then
        if d u = 0 then lowerA4 (polyFn P) 4 else -lowerB4 (polyFn P) 4
      else 1)

private theorem eval_clearedUpperEval4_gen {P : MvPolynomial (Vertex 4) K} {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars)
    (a : InitialData 4 K) (LA LA' LB : MvPolynomial (InitialVertex 4) K)
    (hLA : LA = LA') (haA4 : eval a LA' ≠ 0)
    (hup3 : upperProf P a r (w3Sub 3) = -eval a LB / eval a LA') :
    eval a (∑ d ∈ Q.support, C (Q.coeff d) *
      (∏ u : NonTop4,
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if u = w3Sub 3 then
          if d u = 0 then LA else -LB
        else 1)) =
      eval a LA' * eval (upperProf P a r) Q := by
  subst hLA
  have hsum : eval (upperProf P a r) Q =
      ∑ d ∈ Q.support, Q.coeff d * ∏ u : NonTop4, (upperProf P a r u) ^ d u := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1; rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
    · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hpart : (∏ u : NonTop4, eval a (if hw : Cube.weight (Fin.insertNth r true u.1) < 4
      then (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else if u = w3Sub 3 then (if d u = 0 then LA else -LB) else 1)) =
      (∏ u : NonTop4, (if u = w3Sub 3 then eval a LA else 1) * (upperProf P a r u) ^ d u) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · have hu3 : u ≠ w3Sub 3 := fun h' ↦ by subst h'; fin_cases r <;> simp_all <;> exact absurd hw (by decide)
      simp [hw, hu3, upperProf_of_lt P a r u hw]
    · simp only [hw, ↓reduceDIte]
      by_cases hu3 : u = w3Sub 3
      · subst hu3; simp only [↓reduceIte]
        have hle : d (w3Sub 3) ≤ 1 := (monomial_le_degreeOf (w3Sub 3) hd).trans (hQd (w3Sub 3))
        by_cases hdu : d (w3Sub 3) = 0
        · simp [hdu]
        · have hd1 : d (w3Sub 3) = 1 := by omega
          rw [ite_eq_right hdu, hd1, pow_one, map_neg, hup3, mul_div_cancel₀ _ haA4]
      · simp only [hu3, ↓reduceIte, map_one, one_mul]
        have hdu0 : d u = 0 := by
          by_contra hdu
          have hum : u ∈ Q.vars := (mem_vars_iff_mem_support u).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdu⟩
          have hu012 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 := by
            have hv : ∀ (k : Fin 5) (b0 b1 b2 b3 : Bool),
                let v : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
                k ≠ 4 → v ≠ top4V → ¬Cube.weight (Fin.insertNth k true v) < 4 →
                v ≠ (w3Sub 3).1 → v = (w3Sub 0).1 ∨ v = (w3Sub 1).1 ∨ v = (w3Sub 2).1 := by
              intro k b0 b1 b2 b3
              fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
            have hu_eq : u.1 = fun i ↦ if i = 0 then u.1 0 else if i = 1 then u.1 1 else if i = 2 then u.1 2 else u.1 3 := by
              ext i; fin_cases i <;> rfl
            rcases hv r (u.1 0) (u.1 1) (u.1 2) (u.1 3) hr4 (hu_eq ▸ u.2) (hu_eq ▸ hw)
                (fun h ↦ hu3 (Subtype.ext (hu_eq.trans h))) with h | h | h
            · exact Or.inl (Subtype.ext (hu_eq.trans h))
            · exact Or.inr (Or.inl (Subtype.ext (hu_eq.trans h)))
            · exact Or.inr (Or.inr (Subtype.ext (hu_eq.trans h)))
          rcases hu012 with rfl | rfl | rfl
          · exact hQ0 hum
          · exact hQ1 hum
          · exact hQ2 hum
        simp [hdu0]
  rw [hpart, Finset.prod_mul_distrib]
  have hprodA4 : (∏ u : NonTop4, if u = w3Sub 3 then eval a LA else 1) =
      eval a LA := by simp
  rw [hprodA4]; ring

theorem eval_clearedUpperEval4 {P : MvPolynomial (Vertex 4) K} {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars)
    (a : InitialData 4 K) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval a (clearedUpperEval4 P r Q) =
      eval a (lowerA4 (polyFn P) 4) * eval (upperProf P a r) Q := by
  have hup4 : upSlot r 4 = w3Sub 3 := by fin_cases r <;> simp_all <;> decide
  unfold clearedUpperEval4
  refine eval_clearedUpperEval4_gen hr4 hQd hQ0 hQ1 hQ2 a _ _ _ ?_ haA4 ?_
  · exact congrArg (lowerA4 (polyFn P)) rfl
  · rw [← hup4, upperProf_upSlot P a hr4.symm]
    unfold lowerZ; simp only [Function.comp_id]

theorem clearedUpperEval4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQne : Q ≠ 0)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) :
    clearedUpperEval4 P r Q ≠ 0 := by
  intro h0; apply hQne
  refine eq_zero_of_eval_upperProf_zero h r Q 1 one_ne_zero fun a _ haA ↦ ?_
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_clearedUpperEval4 hr4 hQd hQ0 hQ1 hQ2 a (haA 4)] at hev
  exact (mul_eq_zero.mp hev).resolve_left (haA 4)

/-- Two-lower cleared evaluation of a `{y₀, y₁}`-free multiaffine polynomial `Q` on `U_r`
(`r ∈ {0, 1, 2}`), clearing ONLY `lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4`. -/
def clearedUpperEval34 (P : MvPolynomial (Vertex 4) K) (r : Fin 5)
    (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  lowerA4 (polyFn P) 3 * clearedUpperEval4 P r (evalZeroVar (w3Sub 2) Q) -
    lowerB4 (polyFn P) 3 * clearedUpperEval4 P r (pderiv (w3Sub 2) Q)

theorem clearedUpperEval4_zero (P : MvPolynomial (Vertex 4) K) (r : Fin 5) :
    clearedUpperEval4 P r (0 : MvPolynomial NonTop4 K) = 0 := by
  unfold clearedUpperEval4; rw [MvPolynomial.support_zero, Finset.sum_empty]

private theorem mvpoly_zsm_gen (a b₁ b₂ c : MvPolynomial (InitialVertex 4) K) (hb : b₁ = b₂) :
    a * 0 - b₁ * c = -b₂ * c := by
  subst hb; rw [mul_zero, zero_sub, neg_mul]

theorem clearedUpperEval34_of_evalZeroVar_eq_zero {P : MvPolynomial (Vertex 4) K} {r : Fin 5}
    {Q Q' : MvPolynomial NonTop4 K}
    (hez : evalZeroVar (w3Sub 2) Q = 0) (hpd : pderiv (w3Sub 2) Q = Q') :
    clearedUpperEval34 P r Q = -lowerB4 (polyFn P) 3 * clearedUpperEval4 P r Q' := by
  unfold clearedUpperEval34
  rw [hez, hpd, clearedUpperEval4_zero]
  refine mvpoly_zsm_gen _ _ _ _ ?_
  exact congrArg (lowerB4 (polyFn P)) rfl

theorem eval_clearedUpperEval34 [Infinite K] {P : MvPolynomial (Vertex 4) K} {r : Fin 5}
    (hr3 : r ≠ 3) (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars)
    (a : InitialData 4 K) (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0)
    (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval a (clearedUpperEval34 P r Q) =
      eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) * eval (upperProf P a r) Q := by
  have hup3 : upSlot r 3 = w3Sub 2 := by fin_cases r <;> simp_all <;> decide
  have hZ3 : upperProf P a r (w3Sub 2) = -eval a (lowerB4 (polyFn P) 3) / eval a (lowerA4 (polyFn P) 3) := by
    rw [← hup3, upperProf_upSlot P a hr3.symm]; unfold lowerZ; simp only [Function.comp_id]
  have hdecomp : eval (upperProf P a r) Q =
      eval (upperProf P a r) (evalZeroVar (w3Sub 2) Q) +
        upperProf P a r (w3Sub 2) * eval (upperProf P a r) (pderiv (w3Sub 2) Q) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 2))]
    simp only [map_add, map_mul, eval_X]; ring
  unfold clearedUpperEval34
  rw [map_sub, map_mul, map_mul,
    eval_clearedUpperEval4 hr4 (deg_le_one_ez hQd _)
      (notMem_vars_ez_of_notMem _ _ _ hQ0) (notMem_vars_ez_of_notMem _ _ _ hQ1)
      (notMem_vars_evalZeroVar _ _) a haA4,
    eval_clearedUpperEval4 hr4 (deg_le_one_pd hQd _)
      (notMem_vars_pd_of_notMem _ _ _ hQ0) (notMem_vars_pd_of_notMem _ _ _ hQ1)
      (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))) a haA4,
    hdecomp, hZ3]
  field_simp [haA3]; ring

theorem clearedUpperEval34_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r : Fin 5} (hr3 : r ≠ 3) (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQne : Q ≠ 0)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) :
    clearedUpperEval34 P r Q ≠ 0 := by
  intro h0; apply hQne
  refine eq_zero_of_eval_upperProf_zero h r Q 1 one_ne_zero fun a _ haA ↦ ?_
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_clearedUpperEval34 hr3 hr4 hQd hQ0 hQ1 a (haA 3) (haA 4)] at hev
  exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (haA 3) (haA 4))

theorem evalZeroVar_clearedUpperEval4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {r : Fin 5} (hr4 : r ≠ 4)
    {Q : MvPolynomial NonTop4 K} (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQne : Q ≠ 0)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars)
    {w : InitialVertex 4} (hw4 : w.1 4 = true)
    (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ w) :
    evalZeroVar w (clearedUpperEval4 P r Q) ≠ 0 := by
  intro h0; apply hQne
  refine eq_zero_of_eval_upperProf_bit4_zero h hr4 hQ0 hQ1 hQ2 hw4 hdir 1
    (by rw [map_one]; exact one_ne_zero) fun a haw _ haA4 ↦ ?_
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_evalZeroVar, show update a w 0 = a from by ext x; by_cases hx : x = w <;> simp [hx, haw],
    eval_clearedUpperEval4 hr4 hQd hQ0 hQ1 hQ2 a haA4] at hev
  exact (mul_eq_zero.mp hev).resolve_left haA4

theorem evalZeroVar_rename_lower_of_bit_true [Infinite K] {m : Fin 5} {w : InitialVertex 4}
    (hwm : w.1 m = true) (Q : MvPolynomial NonTop4 K) :
    evalZeroVar w (rename (lowerInitSub m) Q) = rename (lowerInitSub m) Q :=
  evalZeroVar_eq_self_of_notMem fun hmem ↦ by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) Q hmem)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hu
    simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool), hwm] at hb
    exact Bool.noConfusion hb

theorem evalZeroVar_rename_lower_of_notMem [Infinite K] {m : Fin 5} {w : InitialVertex 4}
    {v : NonTop4} (hwv : lowerInitSub m v = w) {Q : MvPolynomial NonTop4 K} (hv : v ∉ Q.vars) :
    evalZeroVar w (rename (lowerInitSub m) Q) = rename (lowerInitSub m) Q :=
  evalZeroVar_eq_self_of_notMem fun hmem ↦ by
    obtain ⟨u, huQ, hu⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) Q hmem)
    exact hv ((lowerInitSub_injective m (hu.trans hwv.symm)) ▸ huQ)

theorem comp_update_lower_of_bit_true (m : Fin 5) {w : InitialVertex 4} (hwm : w.1 m = true)
    (a : InitialData 4 K) (t : K) :
    update a w t ∘ lowerInitSub m = a ∘ lowerInitSub m := by
  ext u; simp only [Function.comp_apply]
  refine Function.update_of_ne (fun heq ↦ ?_) t a
  have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
  simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool), hwm] at hb
  exact Bool.noConfusion hb

theorem upSlot_mem_012 : ∀ r : Fin 5, ∀ m : Fin 5, m ≠ r → m ≠ (if r = 4 then 3 else 4) →
    upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 := by decide

theorem eval_upperProf_update_indep4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {r : Fin 5} (hr4 : r ≠ 4) {w : InitialVertex 4} (hw4 : w.1 4 = true)
    {Q : MvPolynomial NonTop4 K}
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars)
    (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ w)
    (a : InitialData 4 K) (t : K) :
    eval (upperProf P (update a w t) r) Q = eval (upperProf P a r) Q :=
  eval_upperProf_update_indep hMA r w Q hdir (fun m hm hmem ↦ by
    by_cases hm4 : m = 4
    · exact hm4 ▸ hw4
    · exfalso
      have hm' : m ≠ (if r = 4 then 3 else 4) := by rw [ite_eq_right hr4]; exact hm4
      rcases upSlot_mem_012 r m hm hm' with h0 | h1 | h2
      · exact hQ0 (h0 ▸ hmem)
      · exact hQ1 (h1 ▸ hmem)
      · exact hQ2 (h2 ▸ hmem)) a t

theorem upper_dir_ne_of_bit_false {r : Fin 5} {w : InitialVertex 4} (hwr : w.1 r = false)
    (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4) :
    (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ w := fun heq ↦ by
  have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 r) heq
  simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hwr] at hb
  exact Bool.noConfusion hb

theorem upper_dir_ne_of_notMem {r : Fin 5} {w : InitialVertex 4} {v : NonTop4}
    {hv_lt : Cube.weight (Fin.insertNth r true v.1) < 4}
    (hwv : (⟨Fin.insertNth r true v.1, hv_lt⟩ : InitialVertex 4) = w)
    {Q : MvPolynomial NonTop4 K} (hv : v ∉ Q.vars) :
    ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ w := fun u hu hw heq ↦ by
  have h1 : Fin.insertNth (α := fun _ ↦ Bool) r true u.1 = Fin.insertNth r true v.1 :=
    congrArg Subtype.val (heq.trans hwv.symm)
  have h2 : u = v := Subtype.ext (funext fun i ↦ by
    have hi := congrArg (fun f : Cube.Vertex 5 ↦ f (r.succAbove i)) h1
    simpa only [Fin.insertNth_apply_succAbove] using hi)
  exact hv (h2 ▸ hu)

theorem funext_zero_of_eval_zero [Infinite K] {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ K} (h : ∀ a : σ → K, eval a p = 0) : p = 0 :=
  CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ h a

theorem eq_zero_of_mul_eq_zero_right {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (hb : b ≠ 0) (hab : a * b = 0) : a = 0 :=
  (mul_eq_zero.mp hab).resolve_right hb

/-- Helper: bilinear decomposition in `(u3SubB, w03SubB)`. -/
theorem decomp_u3_w03 [Infinite K] (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
    Q = evalZeroVar u3SubB (evalZeroVar w03SubB Q) +
        X u3SubB * evalZeroVar w03SubB (pderiv u3SubB Q) +
        X w03SubB * evalZeroVar u3SubB (pderiv w03SubB Q) +
        X u3SubB * X w03SubB * pderiv u3SubB (pderiv w03SubB Q) := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd w03SubB)
  have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le w03SubB u3SubB Q).trans (hQd u3SubB))
  have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w03SubB u3SubB Q).trans (hQd u3SubB))
  rw [← evalZeroVar_pderiv (by decide : w03SubB ≠ u3SubB) (hQd u3SubB)] at h3
  rw [h2, h3] at h1; linear_combination h1

namespace AllZeroHyp

private theorem A011_decomp_w13_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hz : AllZeroHyp P) :
    A011 P = X w13SubB * g10 P + X (w3Sub 2) * g01 P + X w13SubB * X (w3Sub 2) * g11 P := by
  have h := decomp_w13_y2 (A011 P) hz.A011_deg
  rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl,
    hz.g00_eq_zero, zero_add] at h
  exact h

private theorem B111_decomp_w13_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hz : AllZeroHyp P) :
    B111 P = X w13SubB * f10 P + X (w3Sub 2) * f01 P + X w13SubB * X (w3Sub 2) * f11 P := by
  have h := decomp_w13_y2 (B111 P) hz.B111_deg
  rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl,
    hz.f00_eq_zero, zero_add] at h
  exact h

/-! ## 2. Subcase `4B-3`: `f₁₀ ≠ 0 ∧ g₁₀ ≠ 0 → False` -/

set_option maxHeartbeats 1600000 in
/-- **Subcase 4B-3 Step 1 (`(4B3-1)`):** `O(e₀₃¹)` coefficient of `(AZ1)` when `f₁₀ ≠ 0, g₁₀ ≠ 0`. -/
private theorem subcase_4B3_eq1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K)
    (hw0 : a w0V ≠ 0) (he02 : a e02V ≠ 0) (he12 : a e12V ≠ 0)
    (he13 : a e13V ≠ 0) (hw23_3 : a w23_3V ≠ 0)
    (hL0g10 : eval (a ∘ lowerInitSub 0) (g10 P) ≠ 0)
    (hL1A011 : eval (a ∘ lowerInitSub 1) (A011 P) ≠ 0)
    (hL3A011 : eval (a ∘ lowerInitSub 3) (A011 P) ≠ 0)
    (haA24 : eval a (lowerA4 (polyFn P) 2) ≠ 0 ∧ eval a (lowerA4 (polyFn P) 4) ≠ 0)
    (hZ2 : lowerZ P id a 2 ≠ 0) :
    eval (a ∘ lowerInitSub 1) (B111 P) * eval (a ∘ lowerInitSub 0) (g10 P) * eval (upperProf P a 0) (f10 P) *
      (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) -
        eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P)) =
    eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) (A011 P) * eval (upperProf P a 0) (g10 P) *
      (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
        eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P)) := by
  have hMA := hz.cand.multiAffine
  have hg00 := hz.g00_eq_zero; have hf00 := hz.f00_eq_zero
  have he03_L0 : e03V = lowerInitSub 0 (w3Sub 2) := by decide
  have he03_L3 : e03V = lowerInitSub 3 (w3Sub 0) := by decide
  have h_w13_y2_dead (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      (w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) ∧
      (w3Sub 2 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w13SubB))⟩⟩
  have hAv := h_w13_y2_dead (A011 P) hz.A011_deg
  have hBv := h_w13_y2_dead (B111 P) hz.B111_deg
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy2 : w3Sub 2 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e03V Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
      have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 3) = false := by simp
      rw [hf] at hb; exact Bool.noConfusion hb
    · have hm3 : m ≠ 3 := fun h' ↦ hQy2 (by rw [← show upSlot 0 3 = w3Sub 2 by decide, ← h']; exact hmem)
      simp [e03V, edgeY5_val, hm, hm3]
  have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
      (hQw13 : w13SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e03V Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have hw13 : (⟨Fin.insertNth 1 true w13SubB.1, by decide⟩ : InitialVertex 4) = e03V := by decide
      have huv : u = w13SubB := Subtype.ext (insertNth_bool_injective 1 true
        (congrArg Subtype.val (heq.trans hw13.symm)))
      exact hQw13 (huv ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h']; exact hmem)
      have hm3 : m ≠ 3 := fun h' ↦ hQy2 (by rw [← show upSlot 1 3 = w3Sub 2 by decide, ← h']; exact hmem)
      simp [e03V, edgeY5_val, hm0, hm3]
  let d30 := a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) (A011 P)
  let d31 := eval (a ∘ lowerInitSub 3) (A1 P)
  let n3 := a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) (B111 P)
  have hd30 : d30 ≠ 0 := mul_ne_zero (mul_ne_zero hw23_3 he13) hL3A011
  let d00 := a w23_3V * eval (a ∘ lowerInitSub 0) (g10 P)
  let d01 := eval (a ∘ lowerInitSub 0) (g01 P) + a w23_3V * eval (a ∘ lowerInitSub 0) (g11 P)
  have hd00 : d00 ≠ 0 := mul_ne_zero hw23_3 hL0g10
  let d0p : Polynomial K := Polynomial.C d00 + Polynomial.C d01 * Polynomial.X
  let d3p : Polynomial K := Polynomial.C d30 + Polynomial.C d31 * Polynomial.X
  let q_t : Polynomial K := Polynomial.X * d0p * d3p
  have hq_ne : q_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd00))
      (poly_C_add_C_mul_X_ne_zero hd30)
  let bL0p : Polynomial K := Polynomial.C (a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P)) +
      Polynomial.C (eval (a ∘ lowerInitSub 0) (f01 P) + a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P)) * Polynomial.X
  let u0Bp : Polynomial K := d3p * Polynomial.C (a e13V * eval (upperProf P a 0) (f10 P)) -
      Polynomial.X * Polynomial.C n3 * Polynomial.C (eval (upperProf P a 0) (f01 P) + a e13V * eval (upperProf P a 0) (f11 P))
  let u0Ap : Polynomial K := d3p * Polynomial.C (a e13V * eval (upperProf P a 0) (g10 P)) -
      Polynomial.X * Polynomial.C n3 * Polynomial.C (eval (upperProf P a 0) (g01 P) + a e13V * eval (upperProf P a 0) (g11 P))
  let u1A_1 : Polynomial K := d3p * Polynomial.C (eval (upperProf P a 1) (g10 P)) -
      Polynomial.C n3 * Polynomial.C (eval (upperProf P a 1) (g01 P)) -
      Polynomial.X * Polynomial.C n3 * Polynomial.C (eval (upperProf P a 1) (g11 P))
  let u1B_1 : Polynomial K := d3p * Polynomial.C (eval (upperProf P a 1) (f10 P)) -
      Polynomial.C n3 * Polynomial.C (eval (upperProf P a 1) (f01 P)) -
      Polynomial.X * Polynomial.C n3 * Polynomial.C (eval (upperProf P a 1) (f11 P))
  let P_t : Polynomial K :=
    Polynomial.C (eval (a ∘ lowerInitSub 1) (B111 P)) * d0p * u0Bp * u1A_1 -
    bL0p * Polynomial.C (eval (a ∘ lowerInitSub 1) (A011 P)) * u0Ap * u1B_1
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, d0p, d3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : d00 + d01 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd3 : d30 + d31 * t ≠ 0 := right_ne_zero_of_mul ht
    have hL0A_t : eval (update a e03V t ∘ lowerInitSub 0) (A011 P) = d00 + d01 * t := by
      rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) he03_L0 a t]
      conv_lhs => rw [hz.A011_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
        eval_update_of_notMem hAv.1.1, eval_update_of_notMem hAv.2.1.1, eval_update_of_notMem hAv.2.2.1]
      have h0w13 : (a ∘ lowerInitSub 0) w13SubB = a w23_3V := congrArg a (by decide)
      rw [h0w13]; dsimp only [d00, d01]; ring
    have hL0B_t : eval (update a e03V t ∘ lowerInitSub 0) (B111 P) = bL0p.eval t := by
      rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) he03_L0 a t]
      conv_lhs => rw [hz.B111_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
        eval_update_of_notMem hBv.1.1, eval_update_of_notMem hBv.2.1.1, eval_update_of_notMem hBv.2.2.1]
      have h0w13 : (a ∘ lowerInitSub 0) w13SubB = a w23_3V := congrArg a (by decide)
      rw [h0w13]; simp [bL0p]; ring
    have hL3_A_t : eval (update a e03V t) (lowerA4 (polyFn P) 3) = d30 + d31 * t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) he03_L3 a t,
        hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self, eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h3w : (a ∘ lowerInitSub 3) w23SubB = a w23_3V := congrArg a (by decide)
      have h3y : (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V := congrArg a (by decide)
      rw [h3w, h3y]; dsimp only [d30, d31]; ring
    have hZ3_t : lowerZ P id (update a e03V t) 3 = -(t * n3) / (d30 + d31 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) he03_L3 a t,
        hz.B_eq, hz.B1_eq, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self, eval_update_of_notMem hz.B111_dead.1,
        eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
      have h3w : (a ∘ lowerInitSub 3) w23SubB = a w23_3V := congrArg a (by decide)
      have h3y : (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V := congrArg a (by decide)
      rw [h3w, h3y]; dsimp only [n3, d30, d31]; ring_nf
    have hAa234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update a e03V t) (lowerA4 (polyFn P) m) ≠ 0 := fun m hm0 hm1 ↦ by
      by_cases hm3 : m = 3
      · subst hm3; rw [hL3_A_t]; exact hd3
      · rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm3 a t]
        have hm24 : m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm24 with rfl | rfl
        · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA24.1
        · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA24.2
    have hZ2_t : lowerZ P id (update a e03V t) 2 = lowerZ P id a 2 := by
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]
    have haz := hz.AZ1 (update a e03V t) (by rw [hL0A_t]; exact hd0)
      (by rw [comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)]; exact hL1A011)
      (by rw [Function.update_of_ne (by decide : w0V ≠ e03V)]; exact hw0)
      (by rw [Function.update_of_ne (by decide : e02V ≠ e03V)]; exact he02)
      (by rw [Function.update_of_ne (by decide : e12V ≠ e03V)]; exact he12)
      hAa234 (by rw [hZ2_t]; exact hZ2)
    rw [hL0A_t, hL0B_t, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide)] at haz
    set z3t := -(t * n3) / (d30 + d31 * t)
    have hinv3 : (d30 + d31 * t) * z3t = -(t * n3) := mul_div_cancel₀ _ hd3
    have hU0_y2 : upperProf P (update a e03V t) 0 (w3Sub 2) = z3t := by
      rw [← hZ3_t]; simpa [show upSlot 0 3 = w3Sub 2 by decide] using upperProf_upSlot P _ (r := 0) (m := 3) (by decide)
    have hU0_w13 : upperProf P (update a e03V t) 0 w13SubB = a e13V := by
      rw [upperProf_eq_of_lt_eq P _ 0 w13SubB e13V (by decide) (by decide)]
      exact Function.update_of_ne (by decide : e13V ≠ e03V) t a
    have hU1_y2 : upperProf P (update a e03V t) 1 (w3Sub 2) = z3t := by
      rw [← hZ3_t]; simpa [show upSlot 1 3 = w3Sub 2 by decide] using upperProf_upSlot P _ (r := 1) (m := 3) (by decide)
    have hU1_w13 : upperProf P (update a e03V t) 1 w13SubB = t := by
      rw [upperProf_eq_of_lt_eq P _ 1 w13SubB e03V (by decide) (by decide), update_self]
    have hU0B_cl : (d30 + d31 * t) * eval (upperProf P (update a e03V t) 0) (B111 P) = u0Bp.eval t := by
      conv_lhs => rw [hz.B111_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, hU0_w13, hU0_y2,
        hU0_ind (f10 P) hBv.1.1 t, hU0_ind (f01 P) hBv.2.1.1 t, hU0_ind (f11 P) hBv.2.2.1 t]
      simp only [u0Bp, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (eval (upperProf P a 0) (f01 P) + a e13V * eval (upperProf P a 0) (f11 P)) * hinv3
    have hU0A_cl : (d30 + d31 * t) * eval (upperProf P (update a e03V t) 0) (A011 P) = u0Ap.eval t := by
      conv_lhs => rw [hz.A011_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, hU0_w13, hU0_y2,
        hU0_ind (g10 P) hAv.1.1 t, hU0_ind (g01 P) hAv.2.1.1 t, hU0_ind (g11 P) hAv.2.2.1 t]
      simp only [u0Ap, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (eval (upperProf P a 0) (g01 P) + a e13V * eval (upperProf P a 0) (g11 P)) * hinv3
    have hU1A_cl : (d30 + d31 * t) * eval (upperProf P (update a e03V t) 1) (A011 P) = t * u1A_1.eval t := by
      conv_lhs => rw [hz.A011_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, hU1_w13, hU1_y2,
        hU1_ind (g10 P) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1)) hAv.1.1 hAv.1.2 t,
        hU1_ind (g01 P) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1)) hAv.2.1.1 hAv.2.1.2 t,
        hU1_ind (g11 P) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1)) hAv.2.2.1 hAv.2.2.2 t]
      simp only [u1A_1, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (eval (upperProf P a 1) (g01 P) + t * eval (upperProf P a 1) (g11 P)) * hinv3
    have hU1B_cl : (d30 + d31 * t) * eval (upperProf P (update a e03V t) 1) (B111 P) = t * u1B_1.eval t := by
      conv_lhs => rw [hz.B111_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X, hU1_w13, hU1_y2,
        hU1_ind (f10 P) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1)) hBv.1.1 hBv.1.2 t,
        hU1_ind (f01 P) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1)) hBv.2.1.1 hBv.2.1.2 t,
        hU1_ind (f11 P) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1)) hBv.2.2.1 hBv.2.2.2 t]
      simp only [u1B_1, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (eval (upperProf P a 1) (f01 P) + t * eval (upperProf P a 1) (f11 P)) * hinv3
    have hfac : t * P_t.eval t = 0 := by
      simp only [P_t, d0p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (d30 + d31 * t) ^ 2 * haz -
        eval (a ∘ lowerInitSub 1) (B111 P) * (d00 + d01 * t) * (d30 + d31 * t) *
          eval (upperProf P (update a e03V t) 1) (A011 P) * hU0B_cl -
        eval (a ∘ lowerInitSub 1) (B111 P) * (d00 + d01 * t) * u0Bp.eval t * hU1A_cl +
        bL0p.eval t * eval (a ∘ lowerInitSub 1) (A011 P) * (d30 + d31 * t) *
          eval (upperProf P (update a e03V t) 1) (B111 P) * hU0A_cl +
        bL0p.eval t * eval (a ∘ lowerInitSub 1) (A011 P) * u0Ap.eval t * hU1B_cl
    exact (mul_eq_zero.mp hfac).resolve_left ht0
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, d0p, d3p, bL0p, u0Bp, u0Ap, u1A_1, u1B_1, Polynomial.eval_zero,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_mul, add_zero, sub_zero] at h0
  have hne : a w23_3V ^ 3 * a e13V ^ 3 * eval (a ∘ lowerInitSub 3) (A011 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hw23_3) (pow_ne_zero 3 he13)) hL3A011
  have hfac : a w23_3V ^ 3 * a e13V ^ 3 * eval (a ∘ lowerInitSub 3) (A011 P) *
      (eval (a ∘ lowerInitSub 1) (B111 P) * eval (a ∘ lowerInitSub 0) (g10 P) * eval (upperProf P a 0) (f10 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P)) -
       eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) (A011 P) * eval (upperProf P a 0) (g10 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) = 0 := by
    dsimp only [d00, d30, n3] at h0; linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

set_option maxHeartbeats 2400000 in
/-- **Subcase 4B-3 Step 1 (`W_{y₂}(B₁,₁₁, A₀,₁₁) = 0`):** Proved unconditionally from `(4B3-1)`. -/
private theorem subcase_4B3_Wy2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P ≠ 0) (hg10 : g10 P ≠ 0) :
    pairWronskian (B111 P) (A011 P) (w3Sub 2) = 0 := by
  have hMA := hz.cand.multiAffine
  have hg00 := hz.g00_eq_zero; have hf00 := hz.f00_eq_zero
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  have hf10_deg : ∀ v, (f10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hdead_w13_y2 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
      (hd : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w23SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w23SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.1),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.2),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.2),
      notMem_vars_evalZeroVar _ _⟩⟩
  have hB10_01 := hdead_w13_y2 (B111 P) hz.B111_deg hz.B111_dead
  have hA10_01 := hdead_w13_y2 (A011 P) hz.A011_deg hz.A011_dead
  let M1_cl : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 1 (g10 P) -
      rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 1 (g01 P)
  by_cases hM1 : M1_cl = 0
  · -- `M_1 = 0`: holds on `{lowerA4 4 ≠ 0}` directly via `clearedUpperEval4`!
    have hM1_ev : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) =
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P) := fun a haA4 ↦ by
      have h0 := congrArg (MvPolynomial.eval a) hM1
      simp only [M1_cl, map_zero, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg10_deg
          hA10_01.1.1 hA10_01.1.2.1 hA10_01.1.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg01_deg
          hA10_01.2.1 hA10_01.2.2.1 hA10_01.2.2.2.1 a haA4] at h0
      have hfac : eval a (lowerA4 (polyFn P) 4) *
          (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) -
           eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P)) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA4)
    have hg01_ne : g01 P ≠ 0 := fun h0 ↦ by
      apply hg10
      refine eq_zero_of_eval_upperProf_zero hz.cand 1 (g10 P) (rename (lowerInitSub 3) (A011 P))
        (rename_lowerInitSub_ne_zero 3 hz.A011_ne) fun a haG haA ↦ ?_
      have h1 := hM1_ev a (haA 4); rw [h0, map_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by simpa [eval_rename] using haG)
    -- Also `f01 * g10 = f10 * g01` from `(4B3-1)` with `M_1 = 0`:
    have hf01g10 : f01 P * g10 P = f10 P * g01 P := by
      let Gf : MvPolynomial (InitialVertex 4) K :=
        X w0V * X e02V * X e12V * X e13V * X w23_3V *
          rename (lowerInitSub 0) (g10 P) * rename (lowerInitSub 0) (f10 P) *
          rename (lowerInitSub 1) (A011 P) * rename (lowerInitSub 3) (A011 P) *
          rename (lowerInitSub 3) (B111 P) * lowerB4 (polyFn P) 2 * clearedUpperEval P 0 (g10 P)
      have hGf : Gf ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (MvPolynomial.X_ne_zero w0V) (MvPolynomial.X_ne_zero e02V)) (MvPolynomial.X_ne_zero e12V))
            (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero w23_3V))
            (rename_lowerInitSub_ne_zero 0 hg10)) (rename_lowerInitSub_ne_zero 0 hf10))
            (rename_lowerInitSub_ne_zero 1 hz.A011_ne)) (rename_lowerInitSub_ne_zero 3 hz.A011_ne))
            (rename_lowerInitSub_ne_zero 3 hz.B111_ne)) (hB_ne 2))
            (clearedUpperEval_ne_zero hz.cand 0 hg10_deg hg10)
      refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero hz.cand 1 (f01 P * g10 P - f10 P * g01 P) Gf hGf
        fun a haG haA ↦ ?_)
      simp only [Gf, map_mul, eval_X, eval_rename] at haG
      have hZ2 : lowerZ P id a 2 ≠ 0 := by
        rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
        · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2
      have h0 := hz.subcase_4B3_eq1 a
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul haG)))))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul haG)))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
        ⟨haA 2, haA 4⟩ hZ2
      have h1 := hM1_ev a (haA 4)
      rw [sub_eq_zero.mpr h1, mul_zero] at h0
      have hcl0 := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 0 hg10_deg a (fun k _ ↦ haA k)] at hcl0
      have hpre : eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
          eval (upperProf P a 0) (g10 P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero
          (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
          (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul haG))))))
          (right_ne_zero_of_mul hcl0)
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hpre)
      have hBL3 : eval (a ∘ lowerInitSub 3) (B111 P) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      rw [map_sub, map_mul, map_mul]
      have hfac : eval (a ∘ lowerInitSub 3) (B111 P) *
          (eval (upperProf P a 1) (f01 P) * eval (upperProf P a 1) (g10 P) -
           eval (upperProf P a 1) (f10 P) * eval (upperProf P a 1) (g01 P)) = 0 := by
        linear_combination eval (upperProf P a 1) (f10 P) * h1 - eval (upperProf P a 1) (g10 P) * h2
      exact (mul_eq_zero.mp hfac).resolve_left hBL3
    -- Now prove `f11 * g10 = f10 * g11` via `(p, q) = (w13_3V, e23V)` expansion of `hM1_ev`:
    have hf11g10 : f11 P * g10 P = f10 P * g11 P := by
      by_contra hne_fg11
      have hp_L3 : w13_3V = lowerInitSub 3 w13SubB := by decide
      have hq_L3 : e23V = lowerInitSub 3 (w3Sub 2) := by decide
      have hp_U1 : (⟨Fin.insertNth 1 true u3SubB.1, by decide⟩ : InitialVertex 4) = w13_3V := by decide
      have hq_U1 : (⟨Fin.insertNth 1 true w03SubB.1, by decide⟩ : InitialVertex 4) = e23V := by decide
      let α00 := evalZeroVar u3SubB (evalZeroVar w03SubB (g10 P))
      let α10 := evalZeroVar w03SubB (pderiv u3SubB (g10 P))
      let α01 := evalZeroVar u3SubB (pderiv w03SubB (g10 P))
      let α11 := pderiv u3SubB (pderiv w03SubB (g10 P))
      let β00 := evalZeroVar u3SubB (evalZeroVar w03SubB (g01 P))
      let β10 := evalZeroVar w03SubB (pderiv u3SubB (g01 P))
      let β01 := evalZeroVar u3SubB (pderiv w03SubB (g01 P))
      let β11 := pderiv u3SubB (pderiv w03SubB (g01 P))
      have h_pq_eq : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
          eval (a ∘ lowerInitSub 3) (g10 P) ≠ 0 →
          eval (a ∘ lowerInitSub 3) (g01 P) ≠ 0 →
          (eval (a ∘ lowerInitSub 3) (f11 P) * eval (a ∘ lowerInitSub 3) (g10 P) -
            eval (a ∘ lowerInitSub 3) (f10 P) * eval (a ∘ lowerInitSub 3) (g11 P)) ≠ 0 →
          eval (upperProf P a 1) β00 = 0 ∧
          eval (upperProf P a 1) α00 = 0 ∧
          eval (upperProf P a 1) α10 * eval (a ∘ lowerInitSub 3) (g10 P) =
            eval (a ∘ lowerInitSub 3) (f10 P) * eval (upperProf P a 1) β10 ∧
          eval (upperProf P a 1) β10 * eval (a ∘ lowerInitSub 3) (g01 P) =
            eval (upperProf P a 1) β01 * eval (a ∘ lowerInitSub 3) (g10 P) ∧
          eval (a ∘ lowerInitSub 3) (g10 P) *
            (eval (a ∘ lowerInitSub 3) (g10 P) * eval (upperProf P a 1) α11 -
              eval (a ∘ lowerInitSub 3) (f10 P) * eval (upperProf P a 1) β11) =
            (eval (a ∘ lowerInitSub 3) (f11 P) * eval (a ∘ lowerInitSub 3) (g10 P) -
              eval (a ∘ lowerInitSub 3) (f10 P) * eval (a ∘ lowerInitSub 3) (g11 P)) *
            eval (upperProf P a 1) β10 ∧
          (eval (upperProf P a 1) α11 * eval (a ∘ lowerInitSub 3) (g10 P) =
            eval (a ∘ lowerInitSub 3) (f10 P) * eval (upperProf P a 1) β11 →
              eval (upperProf P a 1) β10 = 0 ∧ eval (upperProf P a 1) β01 = 0 ∧ eval (upperProf P a 1) β11 = 0) :=
        fun a haA4 hg10_3 hg01_3 hfg11_3 ↦ by
        have h_ind_pq (Q : MvPolynomial NonTop4 K)
            (h0 : w3Sub 0 ∉ Q.vars) (h1 : w3Sub 1 ∉ Q.vars) (h2 : w3Sub 2 ∉ Q.vars)
            (hu3 : u3SubB ∉ Q.vars) (hw03 : w03SubB ∉ Q.vars) (p q : K) :
            eval (upperProf P (update (update a w13_3V p) e23V q) 1) Q = eval (upperProf P a 1) Q := by
          have hstep1 : eval (upperProf P (update (update a w13_3V p) e23V q) 1) Q =
              eval (upperProf P (update a w13_3V p) 1) Q :=
            eval_upperProf_update_indep hMA 1 e23V Q
              (fun u hu hw heq ↦ hw03 (Subtype.ext (insertNth_bool_injective 1 true
                (congrArg Subtype.val (heq.trans hq_U1.symm))) ▸ hu))
              (fun m hm1 hmem ↦ by
                by_cases hm4 : m = 4
                · subst hm4; decide
                · exfalso
                  have hup : upSlot 1 m = w3Sub 0 ∨ upSlot 1 m = w3Sub 1 ∨ upSlot 1 m = w3Sub 2 :=
                    upSlot_mem_012 1 m hm1 hm4
                  rcases hup with hc | hc | hc
                  · exact h0 (hc ▸ hmem)
                  · exact h1 (hc ▸ hmem)
                  · exact h2 (hc ▸ hmem)) _ q
          rw [hstep1]
          exact eval_upperProf_update_indep hMA 1 w13_3V Q
            (fun u hu hw heq ↦ hu3 (Subtype.ext (insertNth_bool_injective 1 true
              (congrArg Subtype.val (heq.trans hp_U1.symm))) ▸ hu))
            (fun m hm1 hmem ↦ by
              by_cases hm4 : m = 4
              · subst hm4; decide
              · exfalso
                have hup : upSlot 1 m = w3Sub 0 ∨ upSlot 1 m = w3Sub 1 ∨ upSlot 1 m = w3Sub 2 :=
                  upSlot_mem_012 1 m hm1 hm4
                rcases hup with hc | hc | hc
                · exact h0 (hc ▸ hmem)
                · exact h1 (hc ▸ hmem)
                · exact h2 (hc ▸ hmem)) a p
        have hL3_ind_pq (Q : MvPolynomial NonTop4 K) (hw13 : w13SubB ∉ Q.vars) (hy2 : w3Sub 2 ∉ Q.vars)
            (p q : K) :
            eval (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) Q = eval (a ∘ lowerInitSub 3) Q := by
          rw [eval_update_lower_indep_of_notMem 3 e23V (w3Sub 2) hq_L3 Q hy2,
            eval_update_lower_indep_of_notMem 3 w13_3V w13SubB hp_L3 Q hw13]
        have hEvPQ (p q : K) :
            (p * eval (a ∘ lowerInitSub 3) (g10 P) + q * eval (a ∘ lowerInitSub 3) (g01 P) +
              p * q * eval (a ∘ lowerInitSub 3) (g11 P)) *
            (eval (upperProf P a 1) α00 + p * eval (upperProf P a 1) α10 +
              q * eval (upperProf P a 1) α01 + p * q * eval (upperProf P a 1) α11) =
            (p * eval (a ∘ lowerInitSub 3) (f10 P) + q * eval (a ∘ lowerInitSub 3) (f01 P) +
              p * q * eval (a ∘ lowerInitSub 3) (f11 P)) *
            (eval (upperProf P a 1) β00 + p * eval (upperProf P a 1) β10 +
              q * eval (upperProf P a 1) β01 + p * q * eval (upperProf P a 1) β11) := by
          have haA4_pq : eval (update (update a w13_3V p) e23V q) (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              eval_update_rename_lower_indep 4 e23V (by decide),
              eval_update_rename_lower_indep 4 w13_3V (by decide)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
          have h0 := hM1_ev (update (update a w13_3V p) e23V q) haA4_pq
          have hA3 : eval (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) (A011 P) =
              p * eval (a ∘ lowerInitSub 3) (g10 P) + q * eval (a ∘ lowerInitSub 3) (g01 P) +
                p * q * eval (a ∘ lowerInitSub 3) (g11 P) := by
            conv_lhs => rw [hz.A011_decomp_w13_y2]
            simp only [map_add, map_mul, eval_X,
              hL3_ind_pq (g10 P) hA10_01.1.2.2.2.2 hA10_01.1.2.2.1 p q,
              hL3_ind_pq (g01 P) hA10_01.2.2.2.2.2 hA10_01.2.2.2.1 p q,
              hL3_ind_pq (g11 P) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)))) p q]
            have hp3 : (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) w13SubB = p := by
              change update (update a w13_3V p) e23V q (lowerInitSub 3 w13SubB) = p
              rw [← hp_L3, Function.update_of_ne (by decide : w13_3V ≠ e23V), update_self]
            have hq3 : (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) (w3Sub 2) = q := by
              change update (update a w13_3V p) e23V q (lowerInitSub 3 (w3Sub 2)) = q
              rw [← hq_L3, update_self]
            rw [hp3, hq3]
          have hB3 : eval (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) (B111 P) =
              p * eval (a ∘ lowerInitSub 3) (f10 P) + q * eval (a ∘ lowerInitSub 3) (f01 P) +
                p * q * eval (a ∘ lowerInitSub 3) (f11 P) := by
            conv_lhs => rw [hz.B111_decomp_w13_y2]
            simp only [map_add, map_mul, eval_X,
              hL3_ind_pq (f10 P) hB10_01.1.2.2.2.2 hB10_01.1.2.2.1 p q,
              hL3_ind_pq (f01 P) hB10_01.2.2.2.2.2 hB10_01.2.2.2.1 p q,
              hL3_ind_pq (f11 P) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)))) p q]
            have hp3 : (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) w13SubB = p := by
              change update (update a w13_3V p) e23V q (lowerInitSub 3 w13SubB) = p
              rw [← hp_L3, Function.update_of_ne (by decide : w13_3V ≠ e23V), update_self]
            have hq3 : (update (update a w13_3V p) e23V q ∘ lowerInitSub 3) (w3Sub 2) = q := by
              change update (update a w13_3V p) e23V q (lowerInitSub 3 (w3Sub 2)) = q
              rw [← hq_L3, update_self]
            rw [hp3, hq3]
          have hp1 : upperProf P (update (update a w13_3V p) e23V q) 1 u3SubB = p := by
            rw [upperProf_eq_of_lt_eq P _ 1 u3SubB w13_3V (by decide) hp_U1,
              Function.update_of_ne (by decide : w13_3V ≠ e23V), update_self]
          have hq1 : upperProf P (update (update a w13_3V p) e23V q) 1 w03SubB = q := by
            rw [upperProf_eq_of_lt_eq P _ 1 w03SubB e23V (by decide) hq_U1, update_self]
          have hU1_g10 : eval (upperProf P (update (update a w13_3V p) e23V q) 1) (g10 P) =
              eval (upperProf P a 1) α00 + p * eval (upperProf P a 1) α10 +
                q * eval (upperProf P a 1) α01 + p * q * eval (upperProf P a 1) α11 := by
            conv_lhs => rw [decomp_u3_w03 (g10 P) hg10_deg]
            change eval (upperProf P (update (update a w13_3V p) e23V q) 1)
              (α00 + X u3SubB * α10 + X w03SubB * α01 + X u3SubB * X w03SubB * α11) = _
            simp only [map_add, map_mul, eval_X, hp1, hq1,
              h_ind_pq α00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.1.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.1.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.1.2.2.1))
                (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)) p q,
              h_ind_pq α10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg u3SubB)))
                (notMem_vars_evalZeroVar _ _) p q,
              h_ind_pq α01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.2.1))
                (notMem_vars_evalZeroVar _ _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))) p q,
              h_ind_pq α11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.1.2.2.1))
                (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg10_deg u3SubB)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))) p q]
          have hU1_g01 : eval (upperProf P (update (update a w13_3V p) e23V q) 1) (g01 P) =
              eval (upperProf P a 1) β00 + p * eval (upperProf P a 1) β10 +
                q * eval (upperProf P a 1) β01 + p * q * eval (upperProf P a 1) β11 := by
            conv_lhs => rw [decomp_u3_w03 (g01 P) hg01_deg]
            change eval (upperProf P (update (update a w13_3V p) e23V q) 1)
              (β00 + X u3SubB * β10 + X w03SubB * β01 + X u3SubB * X w03SubB * β11) = _
            simp only [map_add, map_mul, eval_X, hp1, hq1,
              h_ind_pq β00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.2.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA10_01.2.2.2.1))
                (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)) p q,
              h_ind_pq β10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg u3SubB)))
                (notMem_vars_evalZeroVar _ _) p q,
              h_ind_pq β01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.2.1))
                (notMem_vars_evalZeroVar _ _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg w03SubB))) p q,
              h_ind_pq β11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.2.1))
                (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg01_deg u3SubB)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg w03SubB))) p q]
          rw [hA3, hB3, hU1_g10, hU1_g01] at h0; exact h0
        set G10 := eval (a ∘ lowerInitSub 3) (g10 P); set G01 := eval (a ∘ lowerInitSub 3) (g01 P)
        set G11 := eval (a ∘ lowerInitSub 3) (g11 P)
        set F10 := eval (a ∘ lowerInitSub 3) (f10 P); set F01 := eval (a ∘ lowerInitSub 3) (f01 P)
        set F11 := eval (a ∘ lowerInitSub 3) (f11 P)
        set A00 := eval (upperProf P a 1) α00; set A10 := eval (upperProf P a 1) α10
        set A01 := eval (upperProf P a 1) α01; set A11 := eval (upperProf P a 1) α11
        set B00 := eval (upperProf P a 1) β00; set B10 := eval (upperProf P a 1) β10
        set B01 := eval (upperProf P a 1) β01; set B11 := eval (upperProf P a 1) β11
        have hfg01 : F01 * G10 = F10 * G01 := by
          simpa only [map_mul] using congrArg (MvPolynomial.eval (a ∘ lowerInitSub 3)) hf01g10
        have hp_coeff (q : K) := quad_coeffs_eq_zero_outside
          (q * (G01 * (A00 + q * A01) - F01 * (B00 + q * B01)))
          (G10 * (A00 + q * A01) + q * G01 * (A10 + q * A11) + q * G11 * (A00 + q * A01) -
            (F10 * (B00 + q * B01) + q * F01 * (B10 + q * B11) + q * F11 * (B00 + q * B01)))
          (G10 * (A10 + q * A11) + q * G11 * (A10 + q * A11) -
            (F10 * (B10 + q * B11) + q * F11 * (B10 + q * B11)))
          1 one_ne_zero fun p _ ↦ by have h0 := hEvPQ p q; linear_combination h0
        have hp0_q := quad_coeffs_eq_zero_outside
          0 (G01 * A00 - F01 * B00) (G01 * A01 - F01 * B01) 1 one_ne_zero fun q _ ↦ by
            linear_combination (hp_coeff q).1
        have hp1_q := quad_coeffs_eq_zero_outside
          (G10 * A00 - F10 * B00)
          (G10 * A01 - F10 * B01 + G01 * A10 - F01 * B10 + G11 * A00 - F11 * B00)
          (G01 * A11 - F01 * B11 + G11 * A01 - F11 * B01)
          1 one_ne_zero fun q _ ↦ by linear_combination (hp_coeff q).2.1
        have hp2_q := quad_coeffs_eq_zero_outside
          (G10 * A10 - F10 * B10)
          (G10 * A11 - F10 * B11 + G11 * A10 - F11 * B10)
          (G11 * A11 - F11 * B11)
          1 one_ne_zero fun q _ ↦ by linear_combination (hp_coeff q).2.2
        have hA00 : G10 * A00 = F10 * B00 := sub_eq_zero.mp hp1_q.1
        have hA10 : G10 * A10 = F10 * B10 := sub_eq_zero.mp hp2_q.1
        have hA01 : G10 * A01 = F10 * B01 := by
          have hfac : G01 * (G10 * A01 - F10 * B01) = 0 := by
            linear_combination G10 * hp0_q.2.2 + B01 * hfg01
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg01_3)
        have hB00 : B00 = 0 := by
          have hfac : (F11 * G10 - F10 * G11) * B00 = 0 := by
            linear_combination -G10 * hp1_q.2.1 + G10 * (sub_eq_zero.mpr hA01) +
              G01 * (sub_eq_zero.mpr hA10) - B10 * hfg01 + G11 * (sub_eq_zero.mpr hA00)
          exact (mul_eq_zero.mp hfac).resolve_left hfg11_3
        have hA00_0 : A00 = 0 := by
          rw [hB00, mul_zero] at hA00; exact (mul_eq_zero.mp hA00).resolve_left hg10_3
        have hrel_10 : G10 * (G10 * A11 - F10 * B11) = (F11 * G10 - F10 * G11) * B10 := by
          linear_combination G10 * hp2_q.2.1 - G11 * (sub_eq_zero.mpr hA10)
        have hrel_01 : G01 * (G10 * A11 - F10 * B11) = (F11 * G10 - F10 * G11) * B01 := by
          linear_combination G10 * hp1_q.2.2 - G11 * (sub_eq_zero.mpr hA01) + B11 * hfg01
        have hB10_01 : B10 * G01 = B01 * G10 := by
          have hfac : (F11 * G10 - F10 * G11) * (B10 * G01 - B01 * G10) = 0 := by
            linear_combination G01 * (-hrel_10) + G10 * hrel_01
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hfg11_3)
        refine ⟨hB00, hA00_0, by linear_combination hA10, hB10_01, hrel_10, fun hA11 ↦ ?_⟩
        have hB10_0 : B10 = 0 := by
          rw [sub_eq_zero.mpr (by linear_combination hA11), mul_zero] at hrel_10
          exact (mul_eq_zero.mp hrel_10.symm).resolve_left hfg11_3
        have hB01_0 : B01 = 0 := by
          rw [sub_eq_zero.mpr (by linear_combination hA11), mul_zero] at hrel_01
          exact (mul_eq_zero.mp hrel_01.symm).resolve_left hfg11_3
        have hB11_0 : B11 = 0 := by
          have hA11' : G10 * A11 - F10 * B11 = 0 := by linear_combination hA11
          have hfac : (F11 * G10 - F10 * G11) * B11 = 0 := by
            linear_combination -G10 * hp2_q.2.2 + G11 * hA11'
          exact (mul_eq_zero.mp hfac).resolve_left hfg11_3
        exact ⟨hB10_0, hB01_0, hB11_0⟩
      let H_pq' : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 3) (g10 P) *
          rename (lowerInitSub 3) (f11 P * g10 P - f10 P * g11 P) * rename (lowerInitSub 3) (g01 P)
      have hH_pq' : H_pq' ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 3 hg10)) (rename_lowerInitSub_ne_zero 3 (sub_ne_zero.mpr hne_fg11)))
          (rename_lowerInitSub_ne_zero 3 hg01_ne)
      have h_pq_of_H (a : InitialData 4 K) (haH : eval a H_pq' ≠ 0) := by
        simp only [H_pq', map_mul, map_prod, eval_rename] at haH
        exact h_pq_eq a
          ((Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
            4 (Finset.mem_univ 4))
          (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
          (right_ne_zero_of_mul haH)
          (by simpa [map_sub, map_mul] using right_ne_zero_of_mul (left_ne_zero_of_mul haH))
      have hβ00_zero : β00 = 0 :=
        eq_zero_of_eval_upperProf_zero hz.cand 1 β00 H_pq' hH_pq' fun a haH _ ↦ (h_pq_of_H a haH).1
      have hα00_zero : α00 = 0 :=
        eq_zero_of_eval_upperProf_zero hz.cand 1 α00 H_pq' hH_pq' fun a haH _ ↦ (h_pq_of_H a haH).2.1
      have hβ10_ne : β10 ≠ 0 := fun h0 ↦ by
        have hβ01_zero : β01 = 0 :=
          eq_zero_of_eval_upperProf_zero hz.cand 1 β01 H_pq' hH_pq' fun a haH _ ↦ by
            have h1 := (h_pq_of_H a haH).2.2.2.1; rw [h0, map_zero, zero_mul] at h1
            simp only [H_pq', map_mul, eval_rename] at haH
            exact (mul_eq_zero.mp h1.symm).resolve_right
              (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
        have hβ11_zero : β11 = 0 :=
          eq_zero_of_eval_upperProf_zero hz.cand 1 β11 H_pq' hH_pq' fun a haH _ ↦ by
            have hq := h_pq_of_H a haH
            have hrel := hq.2.2.2.2.1; rw [h0, map_zero, mul_zero] at hrel
            simp only [H_pq', map_mul, eval_rename] at haH
            have hg10_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
            have hA11 := sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left hg10_3)
            exact (hq.2.2.2.2.2 (by linear_combination hA11)).2.2
        exact hg01_ne (by
          have hdec := decomp_u3_w03 (g01 P) hg01_deg
          change g01 P = β00 + X u3SubB * β10 + X w03SubB * β01 + X u3SubB * X w03SubB * β11 at hdec
          rw [hβ00_zero, h0, hβ01_zero, hβ11_zero] at hdec; simpa using hdec)
      -- Deduce `pairWronskian (g01 P) (g10 P) w03SubB = 0` via `w3V = L₃.w₀₃` with `C a = β10(U₁) ≠ 0`!
      have hβ10_deg : ∀ v, β10.degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hg01_deg _) _
      have hWw03_g : pairWronskian (g10 P) (g01 P) w03SubB = 0 := by
        have hw3_L3 : lowerInitSub 3 w03SubB = w3V := by decide
        have hU1_w3 (Q : MvPolynomial NonTop4 K) (hQy : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars)
            (a : InitialData 4 K) (t : K) :
            eval (upperProf P (update a w3V t) 1) Q = eval (upperProf P a 1) Q :=
          eval_upperProf_update_indep hMA 1 w3V Q
            (fun u _ hw heq ↦ by
              have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
              simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb
              exact Bool.noConfusion hb)
            (fun m hm1 hmem ↦ by
              by_cases hm4 : m = 4
              · subst hm4; decide
              · exfalso
                have hup : upSlot 1 m = w3Sub 0 ∨ upSlot 1 m = w3Sub 1 ∨ upSlot 1 m = w3Sub 2 :=
                  upSlot_mem_012 1 m hm1 hm4
                rcases hup with hc | hc | hc
                · exact hQy.1 (hc ▸ hmem)
                · exact hQy.2.1 (hc ▸ hmem)
                · exact hQy.2.2 (hc ▸ hmem)) a t
        have hWsym : pairWronskian (g01 P) (g10 P) w03SubB = 0 :=
          pairWronskian_eq_zero_of_solo_direct_lower 3 w03SubB (hg01_deg w03SubB) (hg10_deg w03SubB)
            (H_pq' * clearedUpperEval P 1 β10)
            (mul_ne_zero hH_pq' (clearedUpperEval_ne_zero hz.cand 1 hβ10_deg hβ10_ne))
            (fun a ↦ eval (upperProf P a 1) β10) (fun a ↦ eval (upperProf P a 1) β01)
            (fun a haH ↦ by
              simp only [H_pq', map_mul, map_prod] at haH
              have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
                  (left_ne_zero_of_mul haH))))) m (Finset.mem_univ m)
              have hcl := right_ne_zero_of_mul haH
              rw [eval_clearedUpperEval 1 hβ10_deg a (fun k _ ↦ haA k)] at hcl
              exact right_ne_zero_of_mul hcl)
            (fun a t ↦ by
              rw [hw3_L3]
              exact hU1_w3 β10 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.2.1)⟩ a t)
            (fun a t ↦ by
              rw [hw3_L3]
              exact hU1_w3 β01 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA10_01.2.2.2.1)⟩ a t)
            (fun a haH ↦ by
              rw [map_mul] at haH
              linear_combination (h_pq_of_H a (left_ne_zero_of_mul haH)).2.2.2.1)
        rw [pairWronskian_symm, hWsym, neg_zero]
      -- Extract `α11 * β10 = α10 * β11` from `hWw03_g` + `α00 = β00 = 0` (arbitrary characteristic!):
      have hα11β10 : α11 * β10 = α10 * β11 := by
        have hWeq := pairWronskian_eq_pderiv_evalZeroVar (hg10_deg w03SubB) (hg01_deg w03SubB)
        rw [hWw03_g] at hWeq
        have hez_g10 : evalZeroVar w03SubB (g10 P) = X u3SubB * α10 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w03SubB u3SubB (g10 P)).trans (hg10_deg u3SubB))
          rw [← evalZeroVar_pderiv (by decide : w03SubB ≠ u3SubB) (hg10_deg u3SubB)] at h1
          change evalZeroVar w03SubB (g10 P) = X u3SubB * α10 + α00 at h1
          rw [hα00_zero, add_zero] at h1; exact h1
        have hez_g01 : evalZeroVar w03SubB (g01 P) = X u3SubB * β10 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w03SubB u3SubB (g01 P)).trans (hg01_deg u3SubB))
          rw [← evalZeroVar_pderiv (by decide : w03SubB ≠ u3SubB) (hg01_deg u3SubB)] at h1
          change evalZeroVar w03SubB (g01 P) = X u3SubB * β10 + β00 at h1
          rw [hβ00_zero, add_zero] at h1; exact h1
        have hpd_g10 : pderiv w03SubB (g10 P) = α01 + X u3SubB * α11 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le w03SubB u3SubB (g10 P)).trans (hg10_deg u3SubB))
          linear_combination h1
        have hpd_g01 : pderiv w03SubB (g01 P) = β01 + X u3SubB * β11 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le w03SubB u3SubB (g01 P)).trans (hg01_deg u3SubB))
          linear_combination h1
        rw [hez_g10, hez_g01, hpd_g10, hpd_g01] at hWeq
        have hmul : X u3SubB * ((α01 * β10 - α10 * β01) + X u3SubB * (α11 * β10 - α10 * β11)) = 0 := by
          linear_combination -hWeq
        have hlin := (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero u3SubB)
        have hdp := congrArg (pderiv u3SubB) hlin
        have hnot_u3 (Q : MvPolynomial NonTop4 K) (hQ : u3SubB ∉ Q.vars) : pderiv u3SubB Q = 0 :=
          pderiv_eq_zero_of_notMem_vars hQ
        rw [map_zero, map_add, map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
          pderiv_X_self, map_sub, Derivation.leibniz, Derivation.leibniz,
          hnot_u3 α01 (notMem_vars_evalZeroVar _ _),
          hnot_u3 β10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg u3SubB))),
          hnot_u3 α10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg u3SubB))),
          hnot_u3 β01 (notMem_vars_evalZeroVar _ _),
          hnot_u3 α11 (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg10_deg u3SubB))),
          hnot_u3 β11 (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg01_deg u3SubB)))] at hdp
        simp only [smul_eq_mul, mul_zero, sub_self, zero_add, add_zero, mul_one] at hdp
        exact sub_eq_zero.mp hdp
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero
        (mul_ne_zero hH_pq' (clearedUpperEval_ne_zero hz.cand 1 hβ10_deg hβ10_ne))
      have hq := h_pq_of_H a (by rw [map_mul] at ha; exact left_ne_zero_of_mul ha)
      simp only [H_pq', map_mul, map_prod, eval_rename] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul ha))))) m (Finset.mem_univ m)
      have hβ10_a : eval (upperProf P a 1) β10 ≠ 0 := by
        have hcl := right_ne_zero_of_mul ha
        rw [eval_clearedUpperEval 1 hβ10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have h11_ev := congrArg (MvPolynomial.eval (upperProf P a 1)) hα11β10
      simp only [map_mul] at h11_ev
      have hA11_eq : eval (upperProf P a 1) α11 * eval (a ∘ lowerInitSub 3) (g10 P) =
          eval (a ∘ lowerInitSub 3) (f10 P) * eval (upperProf P a 1) β11 := by
        have hfac : eval (upperProf P a 1) β10 *
            (eval (upperProf P a 1) α11 * eval (a ∘ lowerInitSub 3) (g10 P) -
             eval (a ∘ lowerInitSub 3) (f10 P) * eval (upperProf P a 1) β11) = 0 := by
          linear_combination eval (a ∘ lowerInitSub 3) (g10 P) * h11_ev +
            eval (upperProf P a 1) β11 * hq.2.2.1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hβ10_a)
      exact hβ10_a (hq.2.2.2.2.2 hA11_eq).1
    rw [pairWronskian_eq_pderiv_evalZeroVar (hz.B111_deg (w3Sub 2)) (hz.A011_deg (w3Sub 2))]
    have hezB : evalZeroVar (w3Sub 2) (B111 P) = X w13SubB * f10 P := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB (B111 P)).trans (hz.B111_deg w13SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.B111_deg w13SubB)] at h1
      change evalZeroVar (w3Sub 2) (B111 P) = X w13SubB * f10 P + f00 P at h1
      rw [hf00, add_zero] at h1; exact h1
    have hezA : evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB (A011 P)).trans (hz.A011_deg w13SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.A011_deg w13SubB)] at h1
      change evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P + g00 P at h1
      rw [hg00, add_zero] at h1; exact h1
    have hpdB : pderiv (w3Sub 2) (B111 P) = f01 P + X w13SubB * f11 P := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) w13SubB (B111 P)).trans (hz.B111_deg w13SubB))
      linear_combination h1
    have hpdA : pderiv (w3Sub 2) (A011 P) = g01 P + X w13SubB * g11 P := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) w13SubB (A011 P)).trans (hz.A011_deg w13SubB))
      linear_combination h1
    rw [hezB, hezA, hpdB, hpdA]
    linear_combination X w13SubB * hf01g10 + X w13SubB ^ 2 * hf11g10
  · -- `M_1 ≠ 0`: `e13V = L₁.y₂` is solo in `(4B3-1)` → `W_{y₂}(B111, A011) = 0`!
    let H4B3 : MvPolynomial (InitialVertex 4) K :=
      X w0V * X e02V * X e12V * X e13V * X w23_3V *
        rename (lowerInitSub 0) (g10 P) * rename (lowerInitSub 0) (f10 P) *
        rename (lowerInitSub 1) (A011 P) * rename (lowerInitSub 3) (A011 P) *
        (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 2 *
        clearedUpperEval P 0 (f10 P) * M1_cl
    have hH4B3 : H4B3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero w0V) (MvPolynomial.X_ne_zero e02V)) (MvPolynomial.X_ne_zero e12V))
          (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero w23_3V))
          (rename_lowerInitSub_ne_zero 0 hg10)) (rename_lowerInitSub_ne_zero 0 hf10))
          (rename_lowerInitSub_ne_zero 1 hz.A011_ne)) (rename_lowerInitSub_ne_zero 3 hz.A011_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)) (hB_ne 2))
          (clearedUpperEval_ne_zero hz.cand 0 hf10_deg hf10)) hM1
    have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars)
        (hQw13 : w13SubB ∉ Q.vars) (a : InitialData 4 K) (t : K) :
        eval (upperProf P (update a e13V t) 0) Q = eval (upperProf P a 0) Q :=
      eval_upperProf_update_indep hMA 0 e13V Q
        (fun u hu hw heq ↦ hQw13 (Subtype.ext (insertNth_bool_injective 0 true
          (congrArg Subtype.val (heq.trans (by decide : (⟨Fin.insertNth 0 true w13SubB.1, by decide⟩ : InitialVertex 4) = e13V).symm))) ▸ hu))
        (fun m hm0 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup : upSlot 0 m = w3Sub 0 ∨ upSlot 0 m = w3Sub 1 ∨ upSlot 0 m = w3Sub 2 :=
              upSlot_mem_012 0 m hm0 hm4
            rcases hup with hc | hc | hc
            · exact hQy.1 (hc ▸ hmem)
            · exact hQy.2.1 (hc ▸ hmem)
            · exact hQy.2.2 (hc ▸ hmem)) a t
    have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars)
        (a : InitialData 4 K) (t : K) :
        eval (upperProf P (update a e13V t) 1) Q = eval (upperProf P a 1) Q :=
      eval_upperProf_update_indep hMA 1 e13V Q
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e13V, edgeY5_val] at hb
          have hf : decide ((1 : Fin 5) ≠ 1 ∧ (1 : Fin 5) ≠ 3) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm1 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; decide
          · exfalso
            have hup : upSlot 1 m = w3Sub 0 ∨ upSlot 1 m = w3Sub 1 ∨ upSlot 1 m = w3Sub 2 :=
              upSlot_mem_012 1 m hm1 hm4
            rcases hup with hc | hc | hc
            · exact hQy.1 (hc ▸ hmem)
            · exact hQy.2.1 (hc ▸ hmem)
            · exact hQy.2.2 (hc ▸ hmem)) a t
    have he13_L1 : lowerInitSub 1 (w3Sub 2) = e13V := by decide
    refine pairWronskian_eq_zero_of_solo_direct_lower 1 (w3Sub 2) (hz.B111_deg (w3Sub 2)) (hz.A011_deg (w3Sub 2))
      H4B3 hH4B3
      (fun a ↦ eval (a ∘ lowerInitSub 0) (g10 P) * eval (upperProf P a 0) (f10 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P)))
      (fun a ↦ eval (a ∘ lowerInitSub 0) (f10 P) * eval (upperProf P a 0) (g10 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P)))
      (fun a haH ↦ by
        simp only [H4B3, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at haH
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hL0g⟩, _⟩, _⟩, _⟩, hAprod⟩, _⟩, hcl0⟩, hM1ne⟩ := haH
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
          (Finset.prod_ne_zero_iff.mp hAprod) m (Finset.mem_univ m)
        rw [eval_clearedUpperEval 0 hf10_deg a (fun k _ ↦ haA k)] at hcl0
        simp only [M1_cl, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg10_deg
            hA10_01.1.1 hA10_01.1.2.1 hA10_01.1.2.2.1 a (haA 4),
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg01_deg
            hA10_01.2.1 hA10_01.2.2.1 hA10_01.2.2.2.1 a (haA 4)] at hM1ne
        have hM1ne' : eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (g10 P) -
            eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (g01 P) ≠ 0 := fun h0 ↦
          hM1ne (by linear_combination eval a (lowerA4 (polyFn P) 4) * h0)
        exact mul_ne_zero (mul_ne_zero hL0g (right_ne_zero_of_mul hcl0)) hM1ne')
      (fun a t ↦ by
        rw [he13_L1, eval_update_rename_lower_indep 0 e13V (by decide),
          eval_update_lower_indep_of_notMem 3 e13V (w3Sub 1) (by decide) _ hz.A011_dead.2.1,
          eval_update_lower_indep_of_notMem 3 e13V (w3Sub 1) (by decide) _ hz.B111_dead.2.1,
          hU0_ind (f10 P) ⟨hB10_01.1.1, hB10_01.1.2.1, hB10_01.1.2.2.1⟩ hB10_01.1.2.2.2.2,
          hU1_ind (g10 P) ⟨hA10_01.1.1, hA10_01.1.2.1, hA10_01.1.2.2.1⟩,
          hU1_ind (g01 P) ⟨hA10_01.2.1, hA10_01.2.2.1, hA10_01.2.2.2.1⟩])
      (fun a t ↦ by
        rw [he13_L1, eval_update_rename_lower_indep 0 e13V (by decide),
          eval_update_lower_indep_of_notMem 3 e13V (w3Sub 1) (by decide) _ hz.A011_dead.2.1,
          eval_update_lower_indep_of_notMem 3 e13V (w3Sub 1) (by decide) _ hz.B111_dead.2.1,
          hU0_ind (g10 P) ⟨hA10_01.1.1, hA10_01.1.2.1, hA10_01.1.2.2.1⟩ hA10_01.1.2.2.2.2,
          hU1_ind (f10 P) ⟨hB10_01.1.1, hB10_01.1.2.1, hB10_01.1.2.2.1⟩,
          hU1_ind (f01 P) ⟨hB10_01.2.1, hB10_01.2.2.1, hB10_01.2.2.2.1⟩])
      (fun a haH ↦ by
        simp only [H4B3, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at haH
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0, he02⟩, he12⟩, he13⟩, hw23_3⟩, hL0g⟩, _⟩, hL1A⟩, hL3A⟩, hAprod⟩, hB2⟩, _⟩, _⟩ := haH
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
          (Finset.prod_ne_zero_iff.mp hAprod) m (Finset.mem_univ m)
        have hZ2 : lowerZ P id a 2 ≠ 0 := by
          rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
          · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB2
          · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2
        have h0 := hz.subcase_4B3_eq1 a hw0 he02 he12 he13 hw23_3 hL0g hL1A hL3A ⟨haA 2, haA 4⟩ hZ2
        linear_combination h0)

set_option maxHeartbeats 2000000 in
/-- **Subcase 4B-3 Kill (`f₁₀ ≠ 0 ∧ g₁₀ ≠ 0 → False`):**
Proves `a₁₁₁,₀ = 0` via `e03 = 0` on `U₂` vs `U₃`, then closes via `(hEq_r)` (`r = 3, 4`). -/
theorem subcase_4B3_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P ≠ 0) (hg10 : g10 P ≠ 0) : False := by
  have hMA := hz.cand.multiAffine
  have hg00 := hz.g00_eq_zero; have hf00 := hz.f00_eq_zero
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hWy2 := hz.subcase_4B3_Wy2 hf10 hg10
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  have hf10_deg : ∀ v, (f10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hdead5 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
      (hd : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w23SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 1 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w23SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.1),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.2),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hd.2.2),
      notMem_vars_evalZeroVar _ _⟩⟩
  have hB10_01 := hdead5 (B111 P) hz.B111_deg hz.B111_dead
  have hA10_01 := hdead5 (A011 P) hz.A011_deg hz.A011_dead
  -- From `hWy2` + `hf00 = hg00 = 0`, deduce `B111 * g10 = A011 * f10` and `f01 * g10 = f10 * g01`:
  have hBg10_Af10 : B111 P * g10 P = A011 P * f10 P := by
    have h1 : B111 P * evalZeroVar (w3Sub 2) (A011 P) = evalZeroVar (w3Sub 2) (B111 P) * A011 P := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun x _ ↦ ?_)
      simp only [map_sub, map_mul, eval_evalZeroVar]
      linear_combination -(cross_update_of_pairWronskian_zero (hz.B111_deg _) (hz.A011_deg _) hWy2 x 0)
    have hezB : evalZeroVar (w3Sub 2) (B111 P) = X w13SubB * f10 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB (B111 P)).trans (hz.B111_deg w13SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.B111_deg w13SubB)] at h0
      change evalZeroVar (w3Sub 2) (B111 P) = X w13SubB * f10 P + f00 P at h0
      rw [hf00, add_zero] at h0; exact h0
    have hezA : evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB (A011 P)).trans (hz.A011_deg w13SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.A011_deg w13SubB)] at h0
      change evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P + g00 P at h0
      rw [hg00, add_zero] at h0; exact h0
    rw [hezB, hezA] at h1
    have hfac : X w13SubB * (B111 P * g10 P - A011 P * f10 P) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero w13SubB))
  have hf01g10 : f01 P * g10 P = f10 P * g01 P := by
    have h1 := congrArg (fun Q ↦ evalZeroVar w13SubB (pderiv (w3Sub 2) Q)) hBg10_Af10
    have hdpB : pderiv (w3Sub 2) (g10 P) = 0 := pderiv_eq_zero_of_notMem_vars hA10_01.1.2.2.1
    have hdpA : pderiv (w3Sub 2) (f10 P) = 0 := pderiv_eq_zero_of_notMem_vars hB10_01.1.2.2.1
    simp only [Derivation.leibniz, smul_eq_mul, hdpB, hdpA, mul_zero, zero_add, map_mul,
      evalZeroVar_eq_self_of_notMem hA10_01.1.2.2.2.2,
      evalZeroVar_eq_self_of_notMem hB10_01.1.2.2.2.2] at h1
    change g10 P * f01 P = f10 P * g01 P at h1
    linear_combination h1
  -- Step 2: `a111_0 = 0` by evaluating `B(U₂) A(U₃) = B(U₃) A(U₂)` at `e03V = 0`!
  have ha111_0 : a111_0 P = 0 := by
    have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧
        w13SubB ∉ (a111_0 P).vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
       notMem_vars_evalZeroVar _ _⟩
    let G03 : MvPolynomial (InitialVertex 4) K :=
      X e01V * X w0V * X e02V * X w23_3V *
        rename (lowerInitSub 0) (f10 P) * rename (lowerInitSub 0) (g10 P) *
        lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 *
        lowerA4 (polyFn P) 3 * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 *
        clearedUpperEval P 3 (B111 P)
    have hez_L0A : evalZeroVar e03V (lowerA4 (polyFn P) 0) ≠ 0 := by
      intro h0
      have h1 : evalZeroVar (w3Sub 2) (topASub P) = 0 := by
        apply MvPolynomial.rename_injective (lowerInitSub 0) (lowerInitSub_injective 0)
        rw [map_zero]
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
          one_ne_zero fun a _ ↦ ?_
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, eval_evalZeroVar, lowerA4_eq_rename_topASub hMA, eval_rename,
          comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) a 0] at hev
        rwa [eval_rename, eval_evalZeroVar]
      exact hf10 (hz.f10_eq_zero_of_y2_dvd_A h1)
    have hez_L3A : evalZeroVar e03V (lowerA4 (polyFn P) 3) ≠ 0 := by
      intro h0
      apply hz.hA0ne
      apply MvPolynomial.rename_injective (lowerInitSub 3) (lowerInitSub_injective 3)
      rw [map_zero]
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
        one_ne_zero fun a _ ↦ ?_
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_evalZeroVar, lowerA4_eq_rename_topASub hMA, eval_rename,
        comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a 0] at hev
      rwa [eval_rename, eval_evalZeroVar]
    have hez_U3B : evalZeroVar e03V (clearedUpperEval P 3 (B111 P)) ≠ 0 := by
      intro h0
      apply hz.B111_ne
      refine eq_zero_of_eval_upperProf_zero hz.cand 3 (B111 P)
        (evalZeroVar e03V (lowerA4 (polyFn P) 0) * evalZeroVar e03V (lowerA4 (polyFn P) 1) *
          evalZeroVar e03V (lowerA4 (polyFn P) 2) * evalZeroVar e03V (lowerA4 (polyFn P) 4))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hez_L0A
          (by rw [lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 1 = true)]
              rw [← lowerA4_eq_rename_topASub hMA]; exact hA_ne 1))
          (by rw [lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 2 = true)]
              rw [← lowerA4_eq_rename_topASub hMA]; exact hA_ne 2))
          (by rw [lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 4 = true)]
              rw [← lowerA4_eq_rename_topASub hMA]; exact hA_ne 4)) fun a haG _ ↦ ?_
      simp only [map_mul, eval_evalZeroVar] at haG
      have hA_03 (m : Fin 5) (hm3 : m ≠ 3) : eval (update a e03V 0) (lowerA4 (polyFn P) m) ≠ 0 := by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 := by fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl | rfl
        · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
        · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
        · exact right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        · exact right_ne_zero_of_mul haG
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_evalZeroVar, eval_clearedUpperEval 3 hz.B111_deg (update a e03V 0) hA_03] at hev
      have hpne : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval (update a e03V 0) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hA_03 k (Finset.mem_erase.mp hk).1
      have hB0 := (mul_eq_zero.mp hev).resolve_left hpne
      have hind : eval (upperProf P (update a e03V 0) 3) (B111 P) = eval (upperProf P a 3) (B111 P) :=
        eval_upperProf_update_indep hMA 3 e03V (B111 P)
          (fun u _ hw heq ↦ by
            have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
            simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e03V, edgeY5_val] at hb
            have hf : decide ((3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 3) = false := by simp
            rw [hf] at hb; exact Bool.noConfusion hb)
          (fun m hm3 hmem ↦ by
            by_cases hm0 : m = 0
            · subst hm0; exact absurd hmem (by simpa [show upSlot 3 0 = w3Sub 0 by decide] using hz.B111_dead.1)
            · simp [e03V, edgeY5_val, hm0, hm3]) a 0
      rwa [hind] at hB0
    have hG03_ne : evalZeroVar e03V G03 ≠ 0 := by
      simp only [G03, map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (by rw [evalZeroVar_X_of_ne (by decide : e01V ≠ e03V)]; exact MvPolynomial.X_ne_zero _)
          (by rw [evalZeroVar_X_of_ne (by decide : w0V ≠ e03V)]; exact MvPolynomial.X_ne_zero _))
          (by rw [evalZeroVar_X_of_ne (by decide : e02V ≠ e03V)]; exact MvPolynomial.X_ne_zero _))
          (by rw [evalZeroVar_X_of_ne (by decide : w23_3V ≠ e03V)]; exact MvPolynomial.X_ne_zero _))
          (by rw [evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 (w3Sub 2) = e03V) hB10_01.1.2.2.1]
              exact rename_lowerInitSub_ne_zero 0 hf10))
          (by rw [evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 (w3Sub 2) = e03V) hA10_01.1.2.2.1]
              exact rename_lowerInitSub_ne_zero 0 hg10))
          hez_L0A)
          (by rw [lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 1 = true)]
              rw [← lowerA4_eq_rename_topASub hMA]; exact hA_ne 1))
          (by rw [lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 2 = true)]
              rw [← lowerA4_eq_rename_topASub hMA]; exact hA_ne 2))
          hez_L3A)
          (by rw [lowerB4_eq_rename_topBSub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 1 = true)]
              rw [← lowerB4_eq_rename_topBSub hMA]; exact hB_ne 1))
          (by rw [lowerB4_eq_rename_topBSub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 2 = true)]
              rw [← lowerB4_eq_rename_topBSub hMA]; exact hB_ne 2))
          hez_U3B
    refine eq_zero_of_eval_upperProf_bit4_zero hz.cand (r := 2) (by decide)
      ha111_dead.1 ha111_dead.2.1 ha111_dead.2.2.1 (by decide : e03V.1 4 = true)
      (fun u hu hw heq ↦ ha111_dead.2.2.2 (Subtype.ext (insertNth_bool_injective 2 true
        (congrArg Subtype.val (heq.trans (by decide : (⟨Fin.insertNth 2 true w13SubB.1, by decide⟩ : InitialVertex 4) = e03V).symm))) ▸ hu))
      G03 hG03_ne fun a ha03 haG haA4 ↦ ?_
    simp only [G03, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he01, hw0⟩, he02⟩, hw23_3⟩, hL0f⟩, _⟩, hA0⟩, hA1⟩, hA2⟩, hA3⟩, hB1⟩, _⟩, hclU3B⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      fin_cases m
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact haA4
    have hU3B : eval (upperProf P a 3) (B111 P) ≠ 0 := by
      rw [eval_clearedUpperEval 3 hz.B111_deg a (fun k _ ↦ haA k)] at hclU3B
      exact right_ne_zero_of_mul hclU3B
    have hZ0 : lowerZ P id a 0 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_)
        (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA0)
      rw [hz.B_eq, hz.B1_eq]; conv_lhs => rw [hz.B111_decomp_w13_y2]
      simp only [map_add, map_mul, eval_X]
      have h0y0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V := congrArg a (by decide)
      have h0w23 : (a ∘ lowerInitSub 0) w23SubB = a w0V := congrArg a (by decide)
      have h0y1 : (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V := congrArg a (by decide)
      have h0w13 : (a ∘ lowerInitSub 0) w13SubB = a w23_3V := congrArg a (by decide)
      have h0y2 : (a ∘ lowerInitSub 0) (w3Sub 2) = 0 := (congrArg a (by decide : lowerInitSub 0 (w3Sub 2) = e03V)).trans ha03
      rw [h0y0, h0w23, h0y1, h0w13, h0y2]
      simp only [zero_mul, mul_zero, add_zero]
      exact mul_ne_zero he01 (mul_ne_zero (mul_ne_zero hw0 he02) (mul_ne_zero hw23_3 hL0f))
    have hZ1 : lowerZ P id a 1 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
      · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB1
      · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA1
    have hZ3 : lowerZ P id a 3 = 0 := by
      rw [lowerZ_id_eq hMA, hz.B_eq, map_mul, eval_X]
      have h3y0 : (a ∘ lowerInitSub 3) (w3Sub 0) = 0 := (congrArg a (by decide : lowerInitSub 3 (w3Sub 0) = e03V)).trans ha03
      rw [h3y0, zero_mul, neg_zero, zero_div]
    have hcr := cross_upperProf hz.cand a 2 3 haA
    have hU2_w13 : upperProf P a 2 w13SubB = 0 := by
      rw [upperProf_eq_of_lt_eq P a 2 w13SubB e03V (by decide) (by decide), ha03]
    have hU2_y2 : upperProf P a 2 (w3Sub 2) = 0 := by
      rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot P a (by decide), hZ3]
    have hBU2 : eval (upperProf P a 2) (topBSub P) = 0 := by
      rw [hz.B_eq, hz.B1_eq]; conv_lhs => rw [hz.B111_decomp_w13_y2]
      simp [hU2_w13, hU2_y2]
    have hAU2 : eval (upperProf P a 2) (topASub P) =
        lowerZ P id a 0 * a e01V * lowerZ P id a 1 * eval (upperProf P a 2) (a111_0 P) := by
      rw [hz.A_eq, hz.A0_eq, hz.A1_eq]
      have h00_eval (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
          eval (upperProf P a 2) Q = eval (upperProf P a 2) (evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q)) := by
        conv_lhs => rw [decomp_w13_y2 Q hQd]
        simp [hU2_w13, hU2_y2]
      have hU2_y0 : upperProf P a 2 (w3Sub 0) = lowerZ P id a 0 := by
        simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P a (r := 2) (m := 0) (by decide)
      have hU2_y1 : upperProf P a 2 (w3Sub 1) = lowerZ P id a 1 := by
        simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 2) (m := 1) (by decide)
      have hU2_w23 : upperProf P a 2 w23SubB = a e01V :=
        upperProf_eq_of_lt_eq P a 2 w23SubB e01V (by decide) (by decide)
      simp only [map_add, map_mul, eval_X, hU2_y0, hU2_y1, hU2_w23,
        h00_eval (A011 P) hz.A011_deg, h00_eval (A110 P) hz.A110_deg,
        h00_eval (A101 P) hz.A101_deg, h00_eval (A111 P) hz.A111_deg]
      rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl,
        show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A110 P)) = a110_0 P from rfl,
        show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A101 P)) = a101_0 P from rfl,
        show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A111 P)) = a111_0 P from rfl,
        hg00, ha110_0, ha101_0]
      simp only [map_zero, mul_zero, zero_add, add_zero]; ring
    have hBU3 : eval (upperProf P a 3) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X]
      have h3y0 : upperProf P a 3 (w3Sub 0) = lowerZ P id a 0 := by
        simpa [show upSlot 3 0 = w3Sub 0 by decide] using upperProf_upSlot P a (r := 3) (m := 0) (by decide)
      have h3y1 : upperProf P a 3 (w3Sub 1) = lowerZ P id a 1 := by
        simpa [show upSlot 3 1 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 3) (m := 1) (by decide)
      have h3w23 : upperProf P a 3 w23SubB = a e01V :=
        upperProf_eq_of_lt_eq P a 3 w23SubB e01V (by decide) (by decide)
      rw [h3y0, h3y1, h3w23]
      exact mul_ne_zero hZ0 (mul_ne_zero (mul_ne_zero he01 hZ1) hU3B)
    rw [hBU2, zero_mul, hAU2] at hcr
    have hpre : eval (upperProf P a 3) (topBSub P) * (lowerZ P id a 0 * a e01V * lowerZ P id a 1) ≠ 0 :=
      mul_ne_zero hBU3 (mul_ne_zero (mul_ne_zero hZ0 he01) hZ1)
    have hfac : eval (upperProf P a 3) (topBSub P) * (lowerZ P id a 0 * a e01V * lowerZ P id a 1) *
        eval (upperProf P a 2) (a111_0 P) = 0 := by linear_combination -hcr
    exact (mul_eq_zero.mp hfac).resolve_left hpre
  -- Step 3: Close 4B-3 via `(hEq_r)` (`r = 3, 4`) → `M_r * D_r = 0` → `f10 = C c * g10`!
  have hMD_eq (r : Fin 5) (hr : r = 3 ∨ r = 4) :
      (rename (lowerInitSub 2) (g10 P) * clearedUpperEval P r (g10 P) -
        rename (lowerInitSub 2) (f10 P) * clearedUpperEval P r (g01 P)) = 0 ∨
      (clearedUpperEval P 2 (f10 P) * clearedUpperEval P r (g10 P) -
        clearedUpperEval P r (f10 P) * clearedUpperEval P 2 (g10 P)) = 0 := by
    let Mr := rename (lowerInitSub 2) (g10 P) * clearedUpperEval P r (g10 P) -
        rename (lowerInitSub 2) (f10 P) * clearedUpperEval P r (g01 P)
    let Dr := clearedUpperEval P 2 (f10 P) * clearedUpperEval P r (g10 P) -
        clearedUpperEval P r (f10 P) * clearedUpperEval P 2 (g10 P)
    suffices hprod : Mr * Dr = 0 from mul_eq_zero.mp hprod
    let H := (∏ m : Fin 5, lowerA4 (polyFn P) m) * X e01V * X w0V * X e12V *
        rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
        rename (lowerInitSub 2) (A011 P) * lowerB4 (polyFn P) 1 *
        clearedUpperEval P 2 (A011 P) * rename (lowerInitSub 2) (g10 P) * clearedUpperEval P 2 (g10 P)
    have hH : H ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (MvPolynomial.X_ne_zero e01V))
          (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
          (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
          (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (hB_ne 1))
          (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne))
          (rename_lowerInitSub_ne_zero 2 hg10)) (clearedUpperEval_ne_zero hz.cand 2 hg10_deg hg10)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun a haH ↦ ?_
    simp only [H, map_mul, map_prod, eval_X, eval_rename] at haH
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))))))) m (Finset.mem_univ m)
    have hZ1 : lowerZ P id a 1 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
      · simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
      · simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
    have hEq_a := hz.hEq r hr a
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul haH)))))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul haH)))))
      (fun m _ _ ↦ haA m) hZ1
    rw [ha111_0, map_zero, mul_zero, sub_zero] at hEq_a
    have hL0_A110 : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
    have hL2_A011 : eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul haH))))
    have hU2_A011 : eval (upperProf P a 2) (A011 P) ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
      rw [eval_clearedUpperEval 2 hz.A011_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hL2_g10 : eval (a ∘ lowerInitSub 2) (g10 P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul haH)
    have hU2_g10 : eval (upperProf P a 2) (g10 P) ≠ 0 := by
      have hcl := right_ne_zero_of_mul haH
      rw [eval_clearedUpperEval 2 hg10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hBg_L2 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hBg10_Af10
    have hBg_U2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hBg10_Af10
    have hfg_Ur := congrArg (MvPolynomial.eval (upperProf P a r)) hf01g10
    simp only [map_mul] at hBg_L2 hBg_U2 hfg_Ur
    have hprod_ev :
        (eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a r) (g01 P)) *
        (eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g10 P) -
          eval (upperProf P a r) (f10 P) * eval (upperProf P a 2) (g10 P)) = 0 := by
      have hfac : eval (a ∘ lowerInitSub 0) (A110 P) * eval (a ∘ lowerInitSub 2) (A011 P) *
          eval (upperProf P a 2) (A011 P) *
          ((eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g10 P) -
            eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a r) (g01 P)) *
          (eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g10 P) -
            eval (upperProf P a r) (f10 P) * eval (upperProf P a 2) (g10 P))) = 0 := by
        linear_combination
          eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a 2) (g10 P) * eval (upperProf P a r) (g10 P) * hEq_a -
          eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a r) (g10 P) *
            (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a r) (g10 P) -
              eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a r) (g01 P)) *
            eval (a ∘ lowerInitSub 2) (g10 P) * hBg_U2 +
          eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 2) (A011 P) * eval (upperProf P a r) (g10 P) *
            eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g01 P) * hBg_L2 -
          eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 2) (A011 P) * eval (upperProf P a 2) (g10 P) *
            eval (upperProf P a r) (g10 P) * eval (upperProf P a r) (f01 P) * hBg_L2 -
          eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 2) (A011 P) *
            eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a 2) (g10 P) * hfg_Ur
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hL0_A110 hL2_A011) hU2_A011)
    simp only [Mr, Dr, map_mul, map_sub, eval_rename,
      eval_clearedUpperEval r hg10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hg01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hf10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hg10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hf10_deg a (fun k _ ↦ haA k)]
    have hpr : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ^ 2 *
        (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        ((eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a r) (g01 P)) *
        (eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g10 P) -
          eval (upperProf P a r) (f10 P) * eval (upperProf P a 2) (g10 P))) = 0 := by
      rw [hprod_ev, mul_zero]
    linear_combination hpr
  -- Extract the pointwise `M_r = 0 ∨ D_r = 0` disjunction for `r = 3` and `r = 4`:
  have hMD3 := hMD_eq 3 (Or.inl rfl)
  have hMD4 := hMD_eq 4 (Or.inr rfl)
  have hM_ev (r : Fin 5) (hM : rename (lowerInitSub 2) (g10 P) * clearedUpperEval P r (g10 P) -
      rename (lowerInitSub 2) (f10 P) * clearedUpperEval P r (g01 P) = 0)
      (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g10 P) =
        eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a r) (g01 P) := by
    have h0 := congrArg (MvPolynomial.eval a) hM
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval r hg10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hg01_deg a (fun k _ ↦ haA k)] at h0
    have hp : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
    have hfac : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        (eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g10 P) -
         eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a r) (g01 P)) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp)
  have hD_ev (r : Fin 5) (hD : clearedUpperEval P 2 (f10 P) * clearedUpperEval P r (g10 P) -
      clearedUpperEval P r (f10 P) * clearedUpperEval P 2 (g10 P) = 0)
      (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g10 P) =
        eval (upperProf P a r) (f10 P) * eval (upperProf P a 2) (g10 P) := by
    have h0 := congrArg (MvPolynomial.eval a) hD
    simp only [map_zero, map_sub, map_mul,
      eval_clearedUpperEval 2 hf10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hg10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hf10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hg10_deg a (fun k _ ↦ haA k)] at h0
    have hp : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)
    have hfac : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        (eval (upperProf P a 2) (f10 P) * eval (upperProf P a r) (g10 P) -
         eval (upperProf P a r) (f10 P) * eval (upperProf P a 2) (g10 P)) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp)
  -- Helper: if `M_r = 0` (`r = 3` or `r = 4`), then `g01 ≠ 0` and `W_{y₃}(g10, g01) = 0` (via `e34V = L_{7-r}.y₃`)!
  have hWy3_g_of_M (r : Fin 5) (hr : r = 3 ∨ r = 4)
      (hM : rename (lowerInitSub 2) (g10 P) * clearedUpperEval P r (g10 P) -
        rename (lowerInitSub 2) (f10 P) * clearedUpperEval P r (g01 P) = 0) :
      g01 P ≠ 0 ∧ pairWronskian (g10 P) (g01 P) (w3Sub 3) = 0 := by
    have hg01_ne : g01 P ≠ 0 := fun h0 ↦ hg10 (eq_zero_of_eval_upperProf_zero hz.cand r (g10 P)
      (rename (lowerInitSub 2) (g10 P)) (rename_lowerInitSub_ne_zero 2 hg10) fun a haG haA ↦ by
      have h1 := hM_ev r hM a haA; rw [h0, map_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by simpa [eval_rename] using haG))
    refine ⟨hg01_ne, ?_⟩
    set k : Fin 5 := if r = 3 then 4 else 3
    have hkr : k ≠ r := by rcases hr with rfl | rfl <;> decide
    have hup : upSlot r k = w3Sub 3 := by rcases hr with rfl | rfl <;> decide
    have hvk : e34V = lowerInitSub k (w3Sub 3) := by rcases hr with rfl | rfl <;> decide
    rw [← hup]
    refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand r k hkr e34V (w3Sub 3) hvk
      (hg10_deg _) (hg01_deg _)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e34V, edgeY5_val] at hb
        have hf : decide (r ≠ 3 ∧ r ≠ 4) = false := by rcases hr with rfl | rfl <;> simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun u _ hw heq ↦ by
        have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e34V, edgeY5_val] at hb
        have hf : decide (r ≠ 3 ∧ r ≠ 4) = false := by rcases hr with rfl | rfl <;> simp
        rw [hf] at hb; exact Bool.noConfusion hb)
      (fun m hmr hmk hmem ↦ by
        have hup' : upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 :=
          upSlot_mem_012 r m hmr (by rcases hr with rfl | rfl <;> exact hmk)
        rcases hup' with h0 | h1 | h2
        · rw [h0] at hmem; exact absurd hmem hA10_01.1.1
        · rw [h1] at hmem; exact absurd hmem hA10_01.1.2.1
        · rw [h2] at hmem; exact absurd hmem hA10_01.1.2.2.1)
      (fun m hmr hmk hmem ↦ by
        have hup' : upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 :=
          upSlot_mem_012 r m hmr (by rcases hr with rfl | rfl <;> exact hmk)
        rcases hup' with h0 | h1 | h2
        · rw [h0] at hmem; exact absurd hmem hA10_01.2.1
        · rw [h1] at hmem; exact absurd hmem hA10_01.2.2.1
        · rw [h2] at hmem; exact absurd hmem hA10_01.2.2.2.1)
      (rename (lowerInitSub 2) (g10 P)) (rename_lowerInitSub_ne_zero 2 hg10)
      (fun a ↦ eval (a ∘ lowerInitSub 2) (g10 P)) (fun a ↦ eval (a ∘ lowerInitSub 2) (f10 P))
      (fun a haG _ ↦ by simpa [eval_rename] using haG)
      (fun a t ↦ eval_update_rename_lower_indep 2 e34V (by decide) a t _)
      (fun a t ↦ eval_update_rename_lower_indep 2 e34V (by decide) a t _)
      (fun a _ haA ↦ by linear_combination hM_ev r hM a haA)
  -- Kill `W_{y₃}(f10, g10) = 0` from `hMD4`:
  have hWy3_fg : pairWronskian (f10 P) (g10 P) (w3Sub 3) = 0 := by
    rcases hMD4 with hM4 | hD4
    · obtain ⟨hg01_ne, hWy3_g⟩ := hWy3_g_of_M 4 (Or.inr rfl) hM4
      obtain ⟨G10', G01', hG10'd, hG01'd, hG01'ne, hG10'sub, hG01'sub, hdead_g, hrel_g⟩ :=
        exists_reduced_ratio_of_dead_vars hg10_deg hg01_deg hg01_ne [w3Sub 3]
          (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hWy3_g)
      have hG10'y : ∀ j : Fin 4, w3Sub j ∉ G10'.vars := fun j ↦ by
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · exact fun hm ↦ hA10_01.1.1 (hG10'sub hm)
        · exact fun hm ↦ hA10_01.1.2.1 (hG10'sub hm)
        · exact fun hm ↦ hA10_01.1.2.2.1 (hG10'sub hm)
        · exact (hdead_g (w3Sub 3) (by simp)).1
      have hG01'y : ∀ j : Fin 4, w3Sub j ∉ G01'.vars := fun j ↦ by
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · exact fun hm ↦ hA10_01.2.1 (hG01'sub hm)
        · exact fun hm ↦ hA10_01.2.2.1 (hG01'sub hm)
        · exact fun hm ↦ hA10_01.2.2.2.1 (hG01'sub hm)
        · exact (hdead_g (w3Sub 3) (by simp)).2
      have hU4_e24 (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars)
          (a : InitialData 4 K) (t : K) :
          eval (upperProf P (update a e24V t) 4) Q = eval (upperProf P a 4) Q :=
        eval_upperProf_update_indep hMA 4 e24V Q
          (fun u _ hw heq ↦ by
            have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
            simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
            have hf : decide ((4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 4) = false := by simp
            rw [hf] at hb; exact Bool.noConfusion hb)
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub 4 m with h0 | h1 | h2 | h3
            · exact hQy 0 (h0 ▸ hmem)
            · exact hQy 1 (h1 ▸ hmem)
            · exact hQy 2 (h2 ▸ hmem)
            · exact hQy 3 (h3 ▸ hmem)) a t
      have he24_L2 : lowerInitSub 2 (w3Sub 3) = e24V := by decide
      refine pairWronskian_eq_zero_of_solo_direct_lower 2 (w3Sub 3) (hf10_deg (w3Sub 3)) (hg10_deg (w3Sub 3))
        ((∏ m : Fin 5, lowerA4 (polyFn P) m) * clearedUpperEval P 4 (g01 P) * clearedUpperEval P 4 G01')
        (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (clearedUpperEval_ne_zero hz.cand 4 hg01_deg hg01_ne))
          (clearedUpperEval_ne_zero hz.cand 4 hG01'd hG01'ne))
        (fun a ↦ eval (upperProf P a 4) G01') (fun a ↦ eval (upperProf P a 4) G10')
        (fun a haH ↦ by
          simp only [map_mul, map_prod] at haH
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haH))) m (Finset.mem_univ m)
          have hcl := right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval 4 hG01'd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
        (fun a t ↦ by rw [he24_L2]; exact hU4_e24 G01' hG01'y a t)
        (fun a t ↦ by rw [he24_L2]; exact hU4_e24 G10' hG10'y a t)
        (fun a haH ↦ by
          simp only [map_mul, map_prod] at haH
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haH))) m (Finset.mem_univ m)
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haH)
          rw [eval_clearedUpperEval 4 hg01_deg a (fun k _ ↦ haA k)] at hcl
          have hg01_4 := right_ne_zero_of_mul hcl
          have h0 := hM_ev 4 hM4 a haA
          have hrg := congrArg (MvPolynomial.eval (upperProf P a 4)) hrel_g
          simp only [map_mul] at hrg
          have hfac : eval (upperProf P a 4) (g01 P) *
              (eval (a ∘ lowerInitSub 2) (f10 P) * eval (upperProf P a 4) G01' -
               eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a 4) G10') = 0 := by
            linear_combination -eval (upperProf P a 4) G01' * h0 + eval (a ∘ lowerInitSub 2) (g10 P) * hrg
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg01_4))
    · -- `D_4 = 0`: vary `e24V = L₄.y₂` to move only `U₂.y₃ = Z₄`!
      have hup : upSlot 2 4 = w3Sub 3 := by decide
      rw [← hup]
      refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 2 4 (by decide) e24V (w3Sub 2) (by decide)
        (hf10_deg _) (hg10_deg _)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
          have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 4) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
          have hf : decide ((2 : Fin 5) ≠ 2 ∧ (2 : Fin 5) ≠ 4) = false := by simp
          rw [hf] at hb; exact Bool.noConfusion hb)
        (fun m hm2 hm4 hmem ↦ by
          have hup' : upSlot 2 m = w3Sub 0 ∨ upSlot 2 m = w3Sub 1 ∨ upSlot 2 m = w3Sub 2 :=
            upSlot_mem_012 2 m hm2 hm4
          rcases hup' with h0 | h1 | h2
          · rw [h0] at hmem; exact absurd hmem hB10_01.1.1
          · rw [h1] at hmem; exact absurd hmem hB10_01.1.2.1
          · rw [h2] at hmem; exact absurd hmem hB10_01.1.2.2.1)
        (fun m hm2 hm4 hmem ↦ by
          have hup' : upSlot 2 m = w3Sub 0 ∨ upSlot 2 m = w3Sub 1 ∨ upSlot 2 m = w3Sub 2 :=
            upSlot_mem_012 2 m hm2 hm4
          rcases hup' with h0 | h1 | h2
          · rw [h0] at hmem; exact absurd hmem hA10_01.1.1
          · rw [h1] at hmem; exact absurd hmem hA10_01.1.2.1
          · rw [h2] at hmem; exact absurd hmem hA10_01.1.2.2.1)
        (clearedUpperEval P 4 (g10 P)) (clearedUpperEval_ne_zero hz.cand 4 hg10_deg hg10)
        (fun a ↦ eval (upperProf P a 4) (g10 P)) (fun a ↦ eval (upperProf P a 4) (f10 P))
        (fun a haG haA ↦ by
          rw [eval_clearedUpperEval 4 hg10_deg a (fun k _ ↦ haA k)] at haG; exact right_ne_zero_of_mul haG)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (g10 P)
          (fun u _ hw heq ↦ by
            have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
            simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
            have hf : decide ((4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 4) = false := by simp
            rw [hf] at hb; exact Bool.noConfusion hb)
          (fun m hm4 hmem ↦ by
            by_cases hm3 : m = 3
            · subst hm3; decide
            · exfalso
              have hup' : upSlot 4 m = w3Sub 0 ∨ upSlot 4 m = w3Sub 1 ∨ upSlot 4 m = w3Sub 2 :=
                upSlot_mem_012 4 m hm4 hm3
              rcases hup' with h0 | h1 | h2
              · rw [h0] at hmem; exact hA10_01.1.1 hmem
              · rw [h1] at hmem; exact hA10_01.1.2.1 hmem
              · rw [h2] at hmem; exact hA10_01.1.2.2.1 hmem) a t)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (f10 P)
          (fun u _ hw heq ↦ by
            have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
            simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), e24V, edgeY5_val] at hb
            have hf : decide ((4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 4) = false := by simp
            rw [hf] at hb; exact Bool.noConfusion hb)
          (fun m hm4 hmem ↦ by
            by_cases hm3 : m = 3
            · subst hm3; decide
            · exfalso
              have hup' : upSlot 4 m = w3Sub 0 ∨ upSlot 4 m = w3Sub 1 ∨ upSlot 4 m = w3Sub 2 :=
                upSlot_mem_012 4 m hm4 hm3
              rcases hup' with h0 | h1 | h2
              · rw [h0] at hmem; exact hB10_01.1.1 hmem
              · rw [h1] at hmem; exact hB10_01.1.2.1 hmem
              · rw [h2] at hmem; exact hB10_01.1.2.2.1 hmem) a t)
        (fun a _ haA ↦ by linear_combination hD_ev 4 hD4 a haA)
  -- Strip `y₃` from `(f10, g10)` → `(F₁, G₁)` free of `{y₀..y₃, w₂₃, w₁₃}`, and kill all remaining direct variables!
  obtain ⟨F₁, G₁, hF₁d, hG₁d, hG₁ne, hF₁sub, hG₁sub, hdead1, hrel1⟩ :=
    exists_reduced_ratio_of_dead_vars hf10_deg hg10_deg hg10 [w3Sub 3]
      (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hWy3_fg)
  have hF₁y : ∀ j : Fin 4, w3Sub j ∉ F₁.vars := fun j ↦ by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact fun hm ↦ hB10_01.1.1 (hF₁sub hm)
    · exact fun hm ↦ hB10_01.1.2.1 (hF₁sub hm)
    · exact fun hm ↦ hB10_01.1.2.2.1 (hF₁sub hm)
    · exact (hdead1 (w3Sub 3) (by simp)).1
  have hG₁y : ∀ j : Fin 4, w3Sub j ∉ G₁.vars := fun j ↦ by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact fun hm ↦ hA10_01.1.1 (hG₁sub hm)
    · exact fun hm ↦ hA10_01.1.2.1 (hG₁sub hm)
    · exact fun hm ↦ hA10_01.1.2.2.1 (hG₁sub hm)
    · exact (hdead1 (w3Sub 3) (by simp)).2
  -- Helper: given `M_r = 0 ∨ D_r = 0` (`r ∈ {3, 4}`), kill `pairWronskian F₁ G₁ v = 0` whenever
  -- `v ∉ {y₀..y₃}` and `(lowerInitSub 2 v).1 r = false` (equivalently `(insertNth 2 true v.1) r = false`)!
  have hkill_r (r : Fin 5) (hr : r = 3 ∨ r = 4)
      (hMD : (rename (lowerInitSub 2) (g10 P) * clearedUpperEval P r (g10 P) -
          rename (lowerInitSub 2) (f10 P) * clearedUpperEval P r (g01 P)) = 0 ∨
        (clearedUpperEval P 2 (f10 P) * clearedUpperEval P r (g10 P) -
          clearedUpperEval P r (f10 P) * clearedUpperEval P 2 (g10 P)) = 0)
      (v : NonTop4) (hv_lt : Cube.weight (Fin.insertNth 2 true v.1) < 4)
      (hbit_L : (lowerInitSub 2 v).1 r = false) (hbit_U : (Fin.insertNth (α := fun _ ↦ Bool) 2 true v.1) r = false) :
      pairWronskian F₁ G₁ v = 0 := by
    have hUr_ind (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars)
        (e : InitialVertex 4) (hbit : e.1 r = false) (a : InitialData 4 K) (t : K) :
        eval (upperProf P (update a e t) r) Q = eval (upperProf P a r) Q :=
      eval_upperProf_update_indep hMA r e Q
        (fun u _ hw heq ↦ by
          have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hbit] at hb
          exact Bool.noConfusion hb)
        (fun m _ hmem ↦ by
          exfalso; rcases upSlot_mem_w3Sub r m with h0 | h1 | h2 | h3
          · exact hQy 0 (h0 ▸ hmem)
          · exact hQy 1 (h1 ▸ hmem)
          · exact hQy 2 (h2 ▸ hmem)
          · exact hQy 3 (h3 ▸ hmem)) a t
    rcases hMD with hM | hD
    · obtain ⟨hg01_ne, hWy3_g⟩ := hWy3_g_of_M r hr hM
      obtain ⟨G10', G01', hG10'd, hG01'd, hG01'ne, hG10'sub, hG01'sub, hdead_g, hrel_g⟩ :=
        exists_reduced_ratio_of_dead_vars hg10_deg hg01_deg hg01_ne [w3Sub 3]
          (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact hWy3_g)
      have hG10'y : ∀ j : Fin 4, w3Sub j ∉ G10'.vars := fun j ↦ by
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · exact fun hm ↦ hA10_01.1.1 (hG10'sub hm)
        · exact fun hm ↦ hA10_01.1.2.1 (hG10'sub hm)
        · exact fun hm ↦ hA10_01.1.2.2.1 (hG10'sub hm)
        · exact (hdead_g (w3Sub 3) (by simp)).1
      have hG01'y : ∀ j : Fin 4, w3Sub j ∉ G01'.vars := fun j ↦ by
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · exact fun hm ↦ hA10_01.2.1 (hG01'sub hm)
        · exact fun hm ↦ hA10_01.2.2.1 (hG01'sub hm)
        · exact fun hm ↦ hA10_01.2.2.2.1 (hG01'sub hm)
        · exact (hdead_g (w3Sub 3) (by simp)).2
      refine pairWronskian_eq_zero_of_solo_direct_lower 2 v (hF₁d v) (hG₁d v)
        ((∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 2) (g10 P) *
          clearedUpperEval P r (g01 P) * clearedUpperEval P r G01')
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 2 hg10)) (clearedUpperEval_ne_zero hz.cand r hg01_deg hg01_ne))
          (clearedUpperEval_ne_zero hz.cand r hG01'd hG01'ne))
        (fun a ↦ eval (upperProf P a r) G01') (fun a ↦ eval (upperProf P a r) G10')
        (fun a haH ↦ by
          simp only [map_mul, map_prod] at haH
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
              m (Finset.mem_univ m)
          have hcl := right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval r hG01'd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
        (hUr_ind G01' hG01'y (lowerInitSub 2 v) hbit_L)
        (hUr_ind G10' hG10'y (lowerInitSub 2 v) hbit_L)
        (fun a haH ↦ by
          simp only [map_mul, map_prod, eval_rename] at haH
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
              m (Finset.mem_univ m)
          have hg10_L2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
          have hg01_Ur : eval (upperProf P a r) (g01 P) ≠ 0 := by
            have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haH)
            rw [eval_clearedUpperEval r hg01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          have h0 := hM_ev r hM a haA
          have hr1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hrel1
          have hrg := congrArg (MvPolynomial.eval (upperProf P a r)) hrel_g
          simp only [map_mul] at hr1 hrg
          have hfac : eval (a ∘ lowerInitSub 2) (g10 P) * eval (upperProf P a r) (g01 P) *
              (eval (a ∘ lowerInitSub 2) F₁ * eval (upperProf P a r) G01' -
               eval (a ∘ lowerInitSub 2) G₁ * eval (upperProf P a r) G10') = 0 := by
            linear_combination
              -eval (a ∘ lowerInitSub 2) G₁ * eval (upperProf P a r) G01' * h0 -
              eval (upperProf P a r) (g01 P) * eval (upperProf P a r) G01' * hr1 +
              eval (a ∘ lowerInitSub 2) (g10 P) * eval (a ∘ lowerInitSub 2) G₁ * hrg
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg10_L2 hg01_Ur)))
    · -- `D_r = 0`: vary `e = ⟨insertNth 2 true v.1, hv_lt⟩` on `U_2`!
      let ev : InitialVertex 4 := ⟨Fin.insertNth 2 true v.1, hv_lt⟩
      refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 2 ev v hv_lt rfl (hF₁d v) (hG₁d v)
        (fun m _ hmem ↦ by
          exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
          · exact hF₁y 0 (h0 ▸ hmem)
          · exact hF₁y 1 (h1 ▸ hmem)
          · exact hF₁y 2 (h2 ▸ hmem)
          · exact hF₁y 3 (h3 ▸ hmem))
        (fun m _ hmem ↦ by
          exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
          · exact hG₁y 0 (h0 ▸ hmem)
          · exact hG₁y 1 (h1 ▸ hmem)
          · exact hG₁y 2 (h2 ▸ hmem)
          · exact hG₁y 3 (h3 ▸ hmem))
        (clearedUpperEval P 2 (g10 P) * clearedUpperEval P r (g10 P) * clearedUpperEval P r G₁)
        (mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero hz.cand 2 hg10_deg hg10)
          (clearedUpperEval_ne_zero hz.cand r hg10_deg hg10))
          (clearedUpperEval_ne_zero hz.cand r hG₁d hG₁ne))
        (fun a ↦ eval (upperProf P a r) G₁) (fun a ↦ eval (upperProf P a r) F₁)
        (fun a haG haA ↦ by
          rw [map_mul] at haG
          have hcl := right_ne_zero_of_mul haG
          rw [eval_clearedUpperEval r hG₁d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
        (hUr_ind G₁ hG₁y ev hbit_U) (hUr_ind F₁ hF₁y ev hbit_U)
        (fun a haG haA ↦ by
          simp only [map_mul] at haG
          have hg2 : eval (upperProf P a 2) (g10 P) ≠ 0 := by
            have hcl := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
            rw [eval_clearedUpperEval 2 hg10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          have hgr : eval (upperProf P a r) (g10 P) ≠ 0 := by
            have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
            rw [eval_clearedUpperEval r hg10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          have h0 := hD_ev r hD a haA
          have hr2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel1
          have hrr := congrArg (MvPolynomial.eval (upperProf P a r)) hrel1
          simp only [map_mul] at hr2 hrr
          have hfac : eval (upperProf P a 2) (g10 P) * eval (upperProf P a r) (g10 P) *
              (eval (upperProf P a 2) F₁ * eval (upperProf P a r) G₁ -
               eval (upperProf P a 2) G₁ * eval (upperProf P a r) F₁) = 0 := by
            linear_combination eval (upperProf P a 2) G₁ * eval (upperProf P a r) G₁ * h0 -
              eval (upperProf P a r) (g10 P) * eval (upperProf P a r) G₁ * hr2 +
              eval (upperProf P a 2) (g10 P) * eval (upperProf P a 2) G₁ * hrr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg2 hgr)))
  have hWall : ∀ v : NonTop4, pairWronskian F₁ G₁ v = 0 := fun v ↦ by
    by_cases hv : v ∈ F₁.vars ∨ v ∈ G₁.vars
    · have hv_w23 : v ≠ w23SubB := fun h' ↦ hv.elim
        (fun hf ↦ hB10_01.1.2.2.2.1 (hF₁sub (h' ▸ hf))) (fun hg ↦ hA10_01.1.2.2.2.1 (hG₁sub (h' ▸ hg)))
      have hv_y : ∀ j : Fin 4, v ≠ w3Sub j := fun j h' ↦ hv.elim
        (fun hf ↦ hF₁y j (h' ▸ hf)) (fun hg ↦ hG₁y j (h' ▸ hg))
      have hv_lt : Cube.weight (Fin.insertNth 2 true v.1) < 4 :=
        weight_insertNth_lt_four_of_ne_w3 2 v (hv_y 0) (hv_y 1) (hv_y 2) (hv_y 3)
      have hbit : ((lowerInitSub 2 v).1 3 = false ∧ (Fin.insertNth (α := fun _ ↦ Bool) 2 true v.1) 3 = false) ∨
          ((lowerInitSub 2 v).1 4 = false ∧ (Fin.insertNth (α := fun _ ↦ Bool) 2 true v.1) 4 = false) := by
        have hv : ∀ (b0 b1 b2 b3 : Bool),
            let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
            w ≠ top4V → w ≠ w23SubB.1 → w ≠ (w3Sub 0).1 → w ≠ (w3Sub 1).1 →
            (Fin.insertNth (α := fun _ ↦ Bool) 2 false w 3 = false ∧ Fin.insertNth (α := fun _ ↦ Bool) 2 true w 3 = false) ∨
            (Fin.insertNth (α := fun _ ↦ Bool) 2 false w 4 = false ∧ Fin.insertNth (α := fun _ ↦ Bool) 2 true w 4 = false) := by decide
        have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
          ext i; fin_cases i <;> rfl
        have hres := hv (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2)
          (fun h ↦ hv_w23 (Subtype.ext (hv_eq.trans h)))
          (fun h ↦ hv_y 0 (Subtype.ext (hv_eq.trans h)))
          (fun h ↦ hv_y 1 (Subtype.ext (hv_eq.trans h)))
        simpa only [lowerInitSub, lowerInit, ← hv_eq] using hres
      rcases hbit with ⟨hL3, hU3⟩ | ⟨hL4, hU4⟩
      · exact hkill_r 3 (Or.inl rfl) hMD3 v hv_lt hL3 hU3
      · exact hkill_r 4 (Or.inr rfl) hMD4 v hv_lt hL4 hU4
    · push Not at hv; exact pairWronskian_eq_zero_of_notMem hv.1 hv.2
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hF₁d hG₁d hG₁ne hWall
  have hf10_eq : f10 P = C c * g10 P := by
    have hfac : G₁ * (f10 P - C c * g10 P) = 0 := by linear_combination hrel1 + g10 P * hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hG₁ne)
  have hB111_eq : B111 P = C c * A011 P := by
    have hfac : g10 P * (B111 P - C c * A011 P) = 0 := by linear_combination hBg10_Af10 + A011 P * hf10_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg10)
  exact hz.not_B111_prop_A011 hB111_eq


end AllZeroHyp

end BranchIIbStep1A2

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
