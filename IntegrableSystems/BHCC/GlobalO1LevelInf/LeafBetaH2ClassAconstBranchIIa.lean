module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconst

/-!
# Leaf `(β)`, Hypothesis `H₂`, Class `(A-const)`: Branch `(II'a)` Kill & Shared 5-Cube Tools

Pure-kernel elimination of **Branch `(II'a)`** inside `GapLeafBetaClassAconstNarrow K`
(`A|_{S₁} ≠ 0`, `B|_{S₁} = 0`, and `P|_{y₀ = 0}` has constant solve `c' ∈ (K \ {0}) ∪ {∞}`)
over **every infinite field `K` of arbitrary characteristic**:

1. **Shared generic 5-cube & multiaffine ratio utilities (reused by `BranchIIb` and `BranchIDead`):**
   - `poly_eq_zero_of_eval_zero_outside`, `lin_coeffs_eq_zero_outside`, `quad_coeffs_eq_zero_outside`,
     `cubic_coeffs_eq_zero_outside`.
   - `degreeOf_evalZeroVar_le`, `degreeOf_pderiv_le`, `eval_update_linear`,
     `degreeOf_topASub_le_one`, `degreeOf_topBSub_le_one`, `evalZeroVar_comm`,
     `evalZeroVar_pderiv`, `pderiv_comm_of_le_one`.
   - `upperProf`, `cross_upperProf`, `clearedUpperEval`, `clearedUpperEval_ne_zero`,
     `eq_zero_of_eval_upperProf_zero`, `pairWronskian`, `ratio_const_of_all_pairWronskian_zero`,
     `ratio_const_of_direct_equal`, `ratio_const_of_equal_upper1234`,
     `ratio_const_of_equal_upper234`.
2. **Diagonal Möbius normalization (`commonScale`, `diagMobius`):**
   - `diagMobius c' P := commonTranslate (-1) (invertPoly (commonScale c' (commonTranslate c' P)))`
     implements `x_v ↦ c' y_v / (y_v - 1)`, preserving `AllDegCandidate`, `A|_{S₁} ≠ 0`, `B|_{S₁} = 0`,
     and mapping `B|_{y₀ = 0} = -c' A|_{y₀ = 0}` (`c' ≠ 0`) to `A|_{y₀ = 0} = 0 ∧ B|_{y₀ = 0} ≠ 0`.
3. **Complete kill of Branch `(II'a)` (`not_branchIIa_const`):**
   - Reduces `P = y₀ (A₁ x + B₁) + G` (`G ≠ 0`, `G|_{S₁} = B₁|_{S₁} = 0`, `A₁|_{S₁} ≠ 0`) to `B₁ = 0`
     via `t = a₂₃₄ → 0` (`Subcase 3A`, `Subcase 3B1`, `Subcase 3B2`) and `ratio_const_of_equal_upper234`.
   - Proves `(w₂₃ y₁, w₁₃ y₂, w₁₂ y₃)` pairing of `G` and `A₁` via `a₂₃₄, a₁₃₄, a₁₂₄`, so `G|_{S₁} = 0`
     forces `G|_{T₀} = 0` and hence `W_{y₁}(P)|_{T₀} = 0`, contradicting kernel-checked `tripleAlive_y1`.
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

section BranchIIaTools

variable {K : Type*} [Field K]

/-! ## 1. Shared univariate, multiaffine, and generic 5-cube helpers -/

set_option maxHeartbeats 800000 in
/-- A univariate polynomial over an infinite field that vanishes wherever a nonzero polynomial
does not vanish is identically zero. -/
theorem poly_eq_zero_of_eval_zero_outside [Infinite K] (p q : Polynomial K)
    (hq : q ≠ 0) (h : ∀ t : K, q.eval t ≠ 0 → p.eval t = 0) : p = 0 := by
  have hmul : p * q = 0 := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases hqt : q.eval t = 0
    · rw [hqt, mul_zero]
    · rw [h t hqt, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_right hq

/-- If `a₀ + a₁ * t + a₂ * t^2 = 0` outside the zero locus of a nonzero `q : Polynomial K`,
then `a₀ = a₁ = a₂ = 0`. -/
theorem quad_coeffs_eq_zero_outside [Infinite K] (a₀ a₁ a₂ : K) (q : Polynomial K) (hq : q ≠ 0)
    (h : ∀ t : K, q.eval t ≠ 0 → a₀ + a₁ * t + a₂ * t ^ 2 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  let p : Polynomial K :=
    Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
  have hp : p = 0 := poly_eq_zero_of_eval_zero_outside p q hq fun t hqt ↦ by
    simpa [p] using h t hqt
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) hp; simpa [p] using h0
  · have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hp; simpa [p] using h1
  · have h2 := congrArg (fun r : Polynomial K ↦ r.coeff 2) hp; simpa [p] using h2

/-- If `a₀ + a₁ * t = 0` outside the zero locus of a nonzero `q : Polynomial K`,
then `a₀ = a₁ = 0`. -/
theorem lin_coeffs_eq_zero_outside [Infinite K] (a₀ a₁ : K) (q : Polynomial K) (hq : q ≠ 0)
    (h : ∀ t : K, q.eval t ≠ 0 → a₀ + a₁ * t = 0) : a₀ = 0 ∧ a₁ = 0 := by
  have hq' := quad_coeffs_eq_zero_outside a₀ a₁ 0 q hq fun t hqt ↦ by
    simpa using h t hqt
  exact ⟨hq'.1, hq'.2.1⟩

/-- If `a₀ + a₁ * t + a₂ * t^2 + a₃ * t^3 = 0` outside the zero locus of a nonzero `q : Polynomial K`,
then `a₀ = a₁ = a₂ = a₃ = 0`. -/
theorem cubic_coeffs_eq_zero_outside [Infinite K] (a₀ a₁ a₂ a₃ : K) (q : Polynomial K) (hq : q ≠ 0)
    (h : ∀ t : K, q.eval t ≠ 0 → a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  let p : Polynomial K :=
    Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3
  have hp : p = 0 := poly_eq_zero_of_eval_zero_outside p q hq fun t hqt ↦ by
    simpa [p] using h t hqt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) hp; simpa [p] using h0
  · have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hp; simpa [p] using h1
  · have h2 := congrArg (fun r : Polynomial K ↦ r.coeff 2) hp; simpa [p] using h2
  · have h3 := congrArg (fun r : Polynomial K ↦ r.coeff 3) hp; simpa [p] using h3

/-- Setting `X v = 0` sends `X v` to `0`. -/
theorem evalZeroVar_X_self {σ : Type*} [DecidableEq σ] (v : σ) :
    evalZeroVar v (X v : MvPolynomial σ K) = 0 := by
  simp [evalZeroVar]

/-- `Fin.insertNth` on `Bool`-valued tuples is injective. -/
theorem insertNth_bool_injective (r : Fin 5) (b : Bool) :
    Injective (Fin.insertNth (α := fun _ ↦ Bool) r b) := fun u₁ u₂ heq ↦
  funext fun i ↦ by simpa using congrArg (fun f ↦ f (r.succAbove i)) heq

/-- Coordinate value of `lowerInitSub`. -/
theorem lowerInitSub_val (j₀ : Fin 5) (v : NonTop4) :
    (lowerInitSub j₀ v).1 = Fin.insertNth (α := fun _ ↦ Bool) j₀ false v.1 := rfl

/-- Closed decidable identity: `edgeY5 r (r.succAbove j) = lowerInitSub (r.succAbove j) (lagW3 ...)`. -/
theorem edgeY5_eq_lowerInitSub_lagW3 : ∀ (r : Fin 5) (j : Fin 4),
    edgeY5 r (r.succAbove j) (Fin.succAbove_ne r j).symm =
      lowerInitSub (r.succAbove j) ⟨lagW3 (dIdx (r.succAbove j) r), lagW3_ne_top4V _⟩ := by
  decide

/-- Closed decidable identity: `edgeY5 0 r = lowerInitSub r (lagW3 (dIdx r 0))` for `r ≠ 0`. -/
theorem edgeY5_0_eq_lowerInitSub_lagW3 (r : Fin 5) (hr : r ≠ 0) :
    edgeY5 0 r hr.symm = lowerInitSub r ⟨lagW3 (dIdx r 0), lagW3_ne_top4V _⟩ := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
  exact edgeY5_eq_lowerInitSub_lagW3 0 j

/-- Closed decidable identity: `upSlot r 0 = w3Sub 0` for every `r ≠ 0`. -/
theorem upSlot_zero_eq_w3Sub_0 (r : Fin 5) (hr : r ≠ 0) : upSlot r 0 = w3Sub 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
  have hclosed : ∀ k : Fin 4, upSlot ((0 : Fin 5).succAbove k) 0 = w3Sub 0 := by decide
  exact hclosed j

/-- Variables of a sum lie in the union of the summands' variables. -/
theorem vars_sum_sub {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]
    (s : Finset ι) (g : ι → MvPolynomial σ K) :
    (∑ i ∈ s, g i).vars ⊆ s.biUnion (fun i ↦ (g i).vars) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu; simp at hu
  | @insert a s ha ih =>
    intro u hu
    rw [Finset.sum_insert ha] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp (ih h2)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hui⟩

/-- Variables of a product lie in the union of the factors' variables. -/
theorem vars_prod_sub {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]
    (s : Finset ι) (g : ι → MvPolynomial σ K) :
    (∏ i ∈ s, g i).vars ⊆ s.biUnion (fun i ↦ (g i).vars) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu; simp at hu
  | @insert a s ha ih =>
    intro u hu
    rw [Finset.prod_insert ha] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp (ih h2)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hui⟩

/-- Variables of a power lie in the base's variables. -/
theorem vars_pow_sub {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ K) (n : ℕ) :
    (p ^ n).vars ⊆ p.vars := by
  induction n with
  | zero => intro u hu; simp at hu
  | succ n ih =>
    intro u hu
    rw [pow_succ] at hu
    exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu)).elim (fun h ↦ ih h) id

/-- Variables of `aeval f Q` lie in `Q.vars.biUnion (fun w ↦ (f w).vars)`. -/
theorem vars_aeval_sub {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (Q : MvPolynomial σ K) :
    (aeval f Q).vars ⊆ Q.vars.biUnion (fun w ↦ (f w).vars) := by
  classical
  intro u hu
  have hsum : aeval f Q = ∑ d ∈ Q.support, C (Q.coeff d) * d.prod (fun w e ↦ (f w) ^ e) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    congr 1; exact Finset.prod_congr rfl fun w _ ↦ by rw [map_pow, aeval_X]
  rw [hsum] at hu
  obtain ⟨d, hd, hud⟩ := Finset.mem_biUnion.mp (vars_sum_sub _ _ hu)
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hud) with hC | hP
  · simp at hC
  · rw [Finsupp.prod] at hP
    obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp (vars_prod_sub _ _ hP)
    exact Finset.mem_biUnion.mpr ⟨w, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hw⟩,
      vars_pow_sub (f w) (d w) huw⟩

/-- `degreeOf` is non-increasing under `evalZeroVar`. -/
theorem degreeOf_evalZeroVar_le {σ : Type*} [DecidableEq σ] (w v : σ) (F : MvPolynomial σ K) :
    (evalZeroVar w F).degreeOf v ≤ F.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc : (evalZeroVar w F).coeff m ≠ 0 := mem_support_iff.mp hm
  have hsum : evalZeroVar w F = ∑ d ∈ F.support, evalZeroVar w (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum, map_sum]
  rw [hsum, coeff_sum] at hc
  obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hmon : evalZeroVar w (monomial d (F.coeff d)) =
      if d w = 0 then monomial d (F.coeff d) else 0 := by
    rw [monomial_eq, map_mul, evalZeroVar, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    by_cases hdw : d w = 0
    · rw [if_pos hdw]
      have hterm : ∀ u ∈ d.support,
          (aeval (fun z ↦ if z = w then (0 : MvPolynomial σ K) else X z))
            ((X u : MvPolynomial σ K) ^ d u) = (X u : MvPolynomial σ K) ^ d u := fun u hu ↦ by
        have hne : u ≠ w := fun he ↦ by subst he; exact Finsupp.mem_support_iff.mp hu hdw
        simp [hne]
      rw [Finset.prod_congr rfl hterm, ← Finsupp.prod, ← monomial_eq]
    · rw [if_neg hdw]
      have hwmem : w ∈ d.support := Finsupp.mem_support_iff.mpr hdw
      have hzero : ∏ u ∈ d.support,
          (aeval (fun z ↦ if z = w then (0 : MvPolynomial σ K) else X z))
            ((X u : MvPolynomial σ K) ^ d u) = 0 :=
        Finset.prod_eq_zero hwmem (by simp [zero_pow hdw])
      rw [hzero, mul_zero]
  rw [hmon] at hcd
  split_ifs at hcd with hdw
  · rw [coeff_monomial] at hcd
    split_ifs at hcd with hdm
    · subst hdm; exact monomial_le_degreeOf v hd
    · exact absurd rfl hcd
  · rw [MvPolynomial.coeff_zero] at hcd; exact absurd rfl hcd

/-- `degreeOf` is non-increasing under `pderiv`. -/
theorem degreeOf_pderiv_le {σ : Type*} [DecidableEq σ] (w v : σ) (F : MvPolynomial σ K) :
    (pderiv w F).degreeOf v ≤ F.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single w 1 ∈ F.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle := monomial_le_degreeOf v hm'
  have hmv : m v ≤ (m + Finsupp.single w 1 : σ →₀ ℕ) v := by
    rw [Finsupp.add_apply]; omega
  exact hmv.trans hle

/-- Variables of `pderiv u F` are contained in `F.vars`. -/
theorem vars_pderiv_sub {σ : Type*} [DecidableEq σ] (u : σ) (F : MvPolynomial σ K) :
    (pderiv u F).vars ⊆ F.vars := fun v hv ↦ by
  rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  have hle := degreeOf_pderiv_le u v F
  omega

/-- Substituting constants for a subset of variables and keeping all others as `X u` never
increases `degreeOf`. -/
theorem degreeOf_aeval_constOrX_le {σ : Type*} [DecidableEq σ]
    (f : σ → MvPolynomial σ K)
    (hf : ∀ u : σ, (∃ c : K, f u = C c) ∨ f u = X u)
    (Q : MvPolynomial σ K) (v : σ) :
    (aeval f Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  have hsum : aeval f Q = ∑ d ∈ Q.support, aeval f (monomial d (Q.coeff d)) := by
    conv_lhs => rw [Q.as_sum, map_sum]
  rw [hsum, coeff_sum] at hc
  obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hdeg_le : m v ≤ (aeval f (monomial d (Q.coeff d))).degreeOf v :=
    monomial_le_degreeOf v (mem_support_iff.mpr hcd)
  have hdeg_mon : (aeval f (monomial d (Q.coeff d))).degreeOf v ≤ d v := by
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le v _ _).trans ?_
    calc ∑ u ∈ d.support, (aeval f ((X u : MvPolynomial σ K) ^ d u)).degreeOf v
        ≤ ∑ u ∈ d.support, if u = v then d v else 0 := Finset.sum_le_sum fun u _ ↦ by
          rw [map_pow, aeval_X]
          rcases hf u with ⟨c, hfu⟩ | hfu
          · rw [hfu, ← map_pow, degreeOf_C]; exact Nat.zero_le _
          · rw [hfu]
            refine (degreeOf_pow_le v (X u) (d u)).trans ?_
            by_cases huv : u = v
            · subst huv; simp
            · rw [if_neg huv, MvPolynomial.degreeOf_X_of_ne (Ne.symm huv), mul_zero]
      _ ≤ d v := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
  exact (hdeg_le.trans hdeg_mon).trans (monomial_le_degreeOf v hd)

/-- Updating a variable not in `Q.vars` does not change `eval`. -/
theorem eval_update_of_notMem {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K} {v : σ}
    (hv : v ∉ Q.vars) (g : σ → K) (t : K) :
    eval (update g v t) Q = eval g Q :=
  eval_congr_vars fun u hu ↦ Function.update_of_ne (by rintro rfl; exact hv hu) t g

/-- Case split on `Fin 4` producing literal `0, 1, 2, 3`. -/
theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

/-- `Cube.weight` splits at any coordinate `r : Fin 5`. -/
theorem cube_weight_succAbove : ∀ (r : Fin 5) (v : Vertex 5),
    Cube.weight v = (if v r then 1 else 0) + Cube.weight (fun k : Fin 4 ↦ v (r.succAbove k)) := by
  decide

/-- Every `upSlot r m` is one of `w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3`. -/
theorem upSlot_mem_w3Sub : ∀ (r m : Fin 5),
    upSlot r m = w3Sub 0 ∨ upSlot r m = w3Sub 1 ∨ upSlot r m = w3Sub 2 ∨ upSlot r m = w3Sub 3 := by
  decide

/-- Case split on `Fin 5` producing literal `0, 1, 2, 3, 4`. -/
theorem fin5_cases (m : Fin 5) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  fin_cases m <;> simp

private theorem fin5_cover_quad :
    ∀ (r i j m : Fin 5), (r = 1 ∨ r = 2 ∨ r = 3) →
      i ≠ j → i ≠ 0 → j ≠ 0 → i ≠ 4 → j ≠ 4 → i ≠ r → j ≠ r →
      m = 0 ∨ m = r ∨ m = i ∨ m = j ∨ m = 4 := by
  decide

private theorem fin5_cover_third :
    ∀ (r_miss r_use k m : Fin 5), (r_miss = 2 ∨ r_miss = 3 ∨ r_miss = 4) →
      (r_use = 2 ∨ r_use = 3 ∨ r_use = 4) → (1 : Fin 5) < k →
      r_miss ≠ k → r_use ≠ k → r_miss ≠ r_use →
      m = 0 ∨ m = 1 ∨ m = r_miss ∨ m = r_use ∨ m = k := by
  decide

/-- Updating `edgeY5 a b` leaves `f ∘ lowerInitSub m` unchanged whenever `m ≠ a` and `m ≠ b`. -/
theorem comp_update_lowerInitSub_of_edgeY5 {a b m : Fin 5} (hab : a ≠ b) (hma : m ≠ a) (hmb : m ≠ b)
    (f : InitialData 4 K) (t : K) :
    update f (edgeY5 a b hab) t ∘ lowerInitSub m = f ∘ lowerInitSub m := by
  funext u; dsimp only [Function.comp_apply]
  exact Function.update_of_ne (edgeY5_not_in_lower hab hma hmb u) t f

/-- If `F.degreeOf v ≤ 1`, then `eval (update g v t) F = eval g (evalZeroVar v F) + t * eval g (pderiv v F)`. -/
theorem eval_update_linear [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {F : MvPolynomial σ K} (hdeg : F.degreeOf v ≤ 1) (g : σ → K) (t : K) :
    eval (update g v t) F = eval g (evalZeroVar v F) + t * eval g (pderiv v F) := by
  conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar hdeg]
  rw [map_add, map_mul, eval_X, update_self]
  have h1 : eval (update g v t) (pderiv v F) = eval g (pderiv v F) := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hne : u ≠ v := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one hdeg (he ▸ hu)
    exact update_of_ne hne t g
  have h2 : eval (update g v t) (evalZeroVar v F) = eval g (evalZeroVar v F) := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hne : u ≠ v := fun he ↦ notMem_vars_evalZeroVar v F (he ▸ hu)
    exact update_of_ne hne t g
  rw [h1, h2, add_comm]

/-- `topASub P` is multiaffine on `NonTop4`. -/
theorem degreeOf_topASub_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : NonTop4) : (topASub P).degreeOf v ≤ 1 := by
  classical
  rw [topASub, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  have hsum : restrictNonTop (pderiv top4V P) =
      ∑ d ∈ (pderiv top4V P).support,
        restrictNonTop (monomial d ((pderiv top4V P).coeff d)) := by
    conv_lhs => rw [(pderiv top4V P).as_sum]
    rw [restrictNonTop, map_sum]; rfl
  rw [hsum, coeff_sum] at hc
  obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hdt : d top4V = 0 := by
    by_contra hne
    have h1 := monomial_le_degreeOf top4V hd
    have h2 : (pderiv top4V P).degreeOf top4V = 0 :=
      not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V)))
    omega
  have hmon : restrictNonTop (monomial d ((pderiv top4V P).coeff d)) =
      monomial (Finsupp.equivFunOnFinite.symm fun u : NonTop4 ↦ d u.1)
        ((pderiv top4V P).coeff d) := by
    rw [monomial_eq, monomial_eq, restrictNonTop, map_mul, aeval_C, algebraMap_eq,
      Finsupp.prod, map_prod, Finsupp.prod]
    congr 1
    have hsub : d.support = Finset.image (Subtype.val : NonTop4 → Vertex 4)
        (Finsupp.equivFunOnFinite.symm fun u : NonTop4 ↦ d u.1).support := by
      ext x
      simp only [Finset.mem_image, Finsupp.mem_support_iff]
      constructor
      · intro hx; exact ⟨⟨x, fun he ↦ hx (he ▸ hdt)⟩, hx, rfl⟩
      · rintro ⟨⟨u, _⟩, hu, rfl⟩; exact hu
    rw [hsub, Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact Finset.prod_congr rfl fun u _ ↦ by simp [u.2]
  rw [hmon, coeff_monomial] at hcd
  split_ifs at hcd with hdm
  · subst hdm
    change d v.1 ≤ _
    exact (monomial_le_degreeOf v.1 hd).trans ((degreeOf_pderiv_le top4V v.1 P).trans (hMA v.1))
  · exact absurd rfl hcd

/-- `topBSub P` is multiaffine on `NonTop4`. -/
theorem degreeOf_topBSub_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := by
  classical
  rw [topBSub, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  have hsum : restrictNonTop P =
      ∑ d ∈ P.support, restrictNonTop (monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum]
    rw [restrictNonTop, map_sum]; rfl
  rw [hsum, coeff_sum] at hc
  obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hmon : restrictNonTop (monomial d (P.coeff d)) =
      if d top4V = 0 then
        monomial (Finsupp.equivFunOnFinite.symm fun u : NonTop4 ↦ d u.1) (P.coeff d)
      else 0 := by
    rw [monomial_eq, restrictNonTop, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    by_cases hdt : d top4V = 0
    · rw [if_pos hdt, monomial_eq, Finsupp.prod]; congr 1
      have hsub : d.support = Finset.image (Subtype.val : NonTop4 → Vertex 4)
          (Finsupp.equivFunOnFinite.symm fun u : NonTop4 ↦ d u.1).support := by
        ext x
        simp only [Finset.mem_image, Finsupp.mem_support_iff]
        constructor
        · intro hx; exact ⟨⟨x, fun he ↦ hx (he ▸ hdt)⟩, hx, rfl⟩
        · rintro ⟨⟨u, _⟩, hu, rfl⟩; exact hu
      rw [hsub, Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [u.2]
    · rw [if_neg hdt]
      have hzero : ∏ x ∈ d.support,
          (aeval (fun v : Vertex 4 ↦ if h : v = top4V then (0 : MvPolynomial NonTop4 K) else X ⟨v, h⟩))
            ((X x : MvPolynomial (Vertex 4) K) ^ d x) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdt) (by simp [zero_pow hdt])
      rw [hzero, mul_zero]
  rw [hmon] at hcd
  split_ifs at hcd with hdt
  · rw [coeff_monomial] at hcd
    split_ifs at hcd with hdm
    · subst hdm
      change d v.1 ≤ _
      exact (monomial_le_degreeOf v.1 hd).trans (hMA v.1)
    · exact absurd rfl hcd
  · rw [MvPolynomial.coeff_zero] at hcd; exact absurd rfl hcd

/-- `v` does not appear in `wronskianSub P v` when `P` is multi-affine. -/
theorem notMem_vars_wronskianSub [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (v : NonTop4) :
    v ∉ (wronskianSub P v).vars := by
  have hA := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA v)
  have hB := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA v)
  have hW : wronskianSub P v =
      pderiv v (topASub P) * evalZeroVar v (topBSub P) -
        evalZeroVar v (topASub P) * pderiv v (topBSub P) := by
    rw [wronskianSub]
    have hstep : pderiv v (topASub P) * topBSub P - topASub P * pderiv v (topBSub P) =
        pderiv v (topASub P) * (X v * pderiv v (topBSub P) + evalZeroVar v (topBSub P)) -
          (X v * pderiv v (topASub P) + evalZeroVar v (topASub P)) * pderiv v (topBSub P) := by
      rw [← hA, ← hB]
    rw [hstep]; ring
  rw [hW]
  intro hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with h1 | h2
  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
    · exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA v) h1a
    · exact notMem_vars_evalZeroVar v (topBSub P) h1b
  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
    · exact notMem_vars_evalZeroVar v (topASub P) h2a
    · exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA v) h2b

/-- `evalZeroVar` commutes with `evalZeroVar`. -/
theorem evalZeroVar_comm [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (u v : σ) (F : MvPolynomial σ K) :
    evalZeroVar u (evalZeroVar v F) = evalZeroVar v (evalZeroVar u F) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar]
  by_cases huv : u = v
  · subst huv; simp
  · rw [update_comm huv, sub_self]

/-- `evalZeroVar u` commutes with `pderiv v` when `u ≠ v`. -/
theorem evalZeroVar_pderiv [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u v : σ} (huv : u ≠ v) {F : MvPolynomial σ K} (hdeg : F.degreeOf v ≤ 1) :
    evalZeroVar u (pderiv v F) = pderiv v (evalZeroVar u F) := by
  have h1 : evalZeroVar u F = X v * evalZeroVar u (pderiv v F) + evalZeroVar u (evalZeroVar v F) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar hdeg]
    rw [map_add, map_mul, evalZeroVar, aeval_X, if_neg huv.symm]
  have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le u v F).trans hdeg)
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub]
  have hev0 := congrArg (MvPolynomial.eval (update a v 0)) (h1.symm.trans h2)
  have hev1 := congrArg (MvPolynomial.eval (update a v 1)) (h1.symm.trans h2)
  simp only [map_add, map_mul, eval_X, update_self, zero_mul, one_mul, zero_add] at hev0 hev1
  have hc1 : ∀ t : K, eval (update a v t) (evalZeroVar u (pderiv v F)) =
      eval a (evalZeroVar u (pderiv v F)) := fun t ↦ by
    rw [eval_evalZeroVar, eval_evalZeroVar, update_comm huv.symm]
    refine eval_congr_vars fun w hw ↦ ?_
    have hne : w ≠ v := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one hdeg (he ▸ hw)
    exact update_of_ne hne t (update a u 0)
  have hc2 : ∀ t : K, eval (update a v t) (pderiv v (evalZeroVar u F)) =
      eval a (pderiv v (evalZeroVar u F)) := fun t ↦ by
    refine eval_congr_vars fun w hw ↦ ?_
    have hne : w ≠ v := fun he ↦
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le u v F).trans hdeg) (he ▸ hw)
    exact update_of_ne hne t a
  have hc3 : ∀ t : K, eval (update a v t) (evalZeroVar u (evalZeroVar v F)) =
      eval a (evalZeroVar u (evalZeroVar v F)) := fun t ↦ by
    rw [eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
      update_comm huv.symm, update_idem, update_comm huv]
  have hc4 : ∀ t : K, eval (update a v t) (evalZeroVar v (evalZeroVar u F)) =
      eval a (evalZeroVar v (evalZeroVar u F)) := fun t ↦ by
    rw [eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, update_idem]
  rw [hc3 0, hc4 0] at hev0
  rw [hc1 1, hc2 1, hc3 1, hc4 1] at hev1
  linear_combination hev1 - hev0

/-- `pderiv u` commutes with `pderiv v` for multiaffine polynomials. -/
theorem pderiv_comm_of_le_one [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (u v : σ) {F : MvPolynomial σ K} (hu : F.degreeOf u ≤ 1) (hv : F.degreeOf v ≤ 1) :
    pderiv u (pderiv v F) = pderiv v (pderiv u F) := by
  by_cases huv : u = v
  · subst huv; rfl
  · refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
    rw [map_sub]
    have hL : eval (update (update a u 1) v 1) F - eval (update (update a u 1) v 0) F -
        (eval (update (update a u 0) v 1) F - eval (update (update a u 0) v 0) F) =
        eval a (pderiv u (pderiv v F)) := by
      have hv1 := eval_update_linear hv (update a u 1) 1
      have hv0 := eval_update_linear hv (update a u 1) 0
      have hv1' := eval_update_linear hv (update a u 0) 1
      have hv0' := eval_update_linear hv (update a u 0) 0
      have hu1 := eval_update_linear ((degreeOf_pderiv_le v u F).trans hu) a 1
      have hu0 := eval_update_linear ((degreeOf_pderiv_le v u F).trans hu) a 0
      linear_combination hv1 - hv0 - (hv1' - hv0') + (hu1 - hu0)
    have hR : eval (update (update a v 1) u 1) F - eval (update (update a v 1) u 0) F -
        (eval (update (update a v 0) u 1) F - eval (update (update a v 0) u 0) F) =
        eval a (pderiv v (pderiv u F)) := by
      have hu1 := eval_update_linear hu (update a v 1) 1
      have hu0 := eval_update_linear hu (update a v 1) 0
      have hu1' := eval_update_linear hu (update a v 0) 1
      have hu0' := eval_update_linear hu (update a v 0) 0
      have hv1 := eval_update_linear ((degreeOf_pderiv_le u v F).trans hv) a 1
      have hv0 := eval_update_linear ((degreeOf_pderiv_le u v F).trans hv) a 0
      linear_combination hu1 - hu0 - (hu1' - hu0') + (hv1 - hv0)
    rw [update_comm huv 1 1, update_comm huv 1 0, update_comm huv 0 1, update_comm huv 0 0] at hL
    linear_combination hR - hL

/-- `topASub P ≠ 0` for every `AllDegCandidate P`. -/
theorem topASub_ne_zero_of_allDeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : topASub P ≠ 0 := by
  intro h0
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (w3Sub 0)
  simp [wronskianSub, h0]

/-- `topBSub P ≠ 0` for every `AllDegCandidate P`. -/
theorem topBSub_ne_zero_of_allDeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : topBSub P ≠ 0 := by
  intro h0
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (w3Sub 0)
  simp [wronskianSub, h0]

/-- No coordinate variable `X v` (`v : NonTop4`) can divide both `topASub P` and `topBSub P`
of an `AllDegCandidate P` (else `X v.1 ∣ P`, contradicting irreducibility). -/
theorem not_X_dvd_of_allDeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (v : NonTop4)
    {Q₁ Q₂ : MvPolynomial NonTop4 K}
    (hA : topASub P = X v * Q₁) (hB : topBSub P = X v * Q₂) : False := by
  have hMA := h.multiAffine
  have hA_ren : rename (Subtype.val : NonTop4 → Vertex 4) (topASub P) = pderiv top4V P := by
    rw [topASub, rename_val_restrictNonTop]
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar]
    have heq := eval_congr_vars (a := update f top4V 0) (b := f) (p := pderiv top4V P)
      (fun u hu ↦ update_of_ne (fun he ↦ by subst he; exact notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V) hu) 0 f)
    rw [heq, sub_self]
  have hB_ren : rename (Subtype.val : NonTop4 → Vertex 4) (topBSub P) = evalZeroVar top4V P := by
    rw [topBSub, rename_val_restrictNonTop]
  have hP_fac : P = X v.1 * (X top4V * rename Subtype.val Q₁ + rename Subtype.val Q₂) := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (hMA top4V)
    rw [← hA_ren, ← hB_ren, hA, hB] at hdec
    simp only [map_mul, rename_X] at hdec
    linear_combination hdec
  rcases h.irreducible.isUnit_or_isUnit hP_fac with hXv | hQ
  · obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hXv
    have hcoeff := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v.1 1)) hc
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X] at hcoeff
    have hne : Finsupp.single v.1 1 ≠ (0 : Vertex 4 →₀ ℕ) :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne.symm] at hcoeff
  · obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hQ
    have hP_eq : P = X v.1 * C c := by rw [hc] at hP_fac; exact hP_fac
    have hpd : pderiv top4V P = 0 := by
      rw [hP_eq, Derivation.leibniz, pderiv_C, pderiv_X_of_ne v.2]; simp
    apply topASub_ne_zero_of_allDeg h
    rw [topASub, hpd, restrictNonTop, map_zero]

/-- Uncollapsed upper profile on the 5-cube (`φ = id`). -/
def upperProf (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (r : Fin 5) : NonTop4 → K :=
  collapseUpperProf P id a r

theorem upperProf_of_lt (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (r : Fin 5)
    (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4) :
    upperProf P a r u = a ⟨Fin.insertNth r true u.1, hw⟩ := by
  simp [upperProf, collapseUpperProf, hw]

theorem upperProf_upSlot (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) {r m : Fin 5}
    (hmr : m ≠ r) :
    upperProf P a r (upSlot r m) = lowerZ P id a m := by
  simp [upperProf, collapseUpperProf, not_lt_upSlot hmr, missCoord_upSlot hmr, lowerZ]

theorem lowerZ_id_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) (m : Fin 5) :
    lowerZ P id a m =
      -eval (a ∘ lowerInitSub m) (topBSub P) / eval (a ∘ lowerInitSub m) (topASub P) := by
  unfold lowerZ
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
  rfl

/-- Cleared polynomial representing `(∏_{k ≠ r} lowerA4 k) * G(upperProf P a r)` for any
multiaffine `G : MvPolynomial NonTop4 K`. -/
def clearedUpperEval (P : MvPolynomial (Vertex 4) K) (r : Fin 5)
    (G : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ G.support, C (G.coeff d) *
    (∏ u : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)

theorem eval_clearedUpperEval {P : MvPolynomial (Vertex 4) K} (r : Fin 5)
    {G : MvPolynomial NonTop4 K} (hG : ∀ u : NonTop4, G.degreeOf u ≤ 1)
    (a : InitialData 4 K) (haA : ∀ k : Fin 5, k ≠ r → eval a (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedUpperEval P r G) =
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        eval (upperProf P a r) G := by
  have hsum_G : eval (upperProf P a r) G =
      ∑ d ∈ G.support, G.coeff d * ∏ u : NonTop4, (upperProf P a r u) ^ d u := by
    conv_lhs => rw [G.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
    · intro u _ hu
      have h0 : d u = 0 := Finsupp.notMem_support_iff.mp hu
      simp [h0]
  rw [hsum_G, Finset.mul_sum]
  unfold clearedUpperEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hden : (∏ u : NonTop4,
      if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
      else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) =
      ∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k) := by
    have hsub : (Finset.univ.erase r).image (upSlot r) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦
        upSlot_injective r (Finset.mem_erase.mp hk₁).1 (Finset.mem_erase.mp hk₂).1 heq)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
      rw [if_neg (not_lt_upSlot hkr), missCoord_upSlot hkr]
    · intro u _ hu
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · exact if_pos hw
      · exfalso; apply hu
        obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
        exact Finset.mem_image.mpr ⟨missCoord (Fin.insertNth r true u.1),
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heq.symm⟩
  have hpart : (∏ u : NonTop4,
      eval a (if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)) =
      (∏ u : NonTop4,
        (if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
         else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) *
        (upperProf P a r u) ^ d u) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · simp [hw, upperProf_of_lt P a r u hw]
    · simp only [hw, ↓reduceDIte, ↓reduceIte]
      have hle : d u ≤ 1 := (monomial_le_degreeOf u hd).trans (hG u)
      obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
      have hup : upperProf P a r u =
          -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true u.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1))) := by
        conv_lhs => rw [heq]
        rw [upperProf_upSlot P a hne]; unfold lowerZ; simp only [Function.comp_id]
      by_cases hdu : d u = 0
      · simp [hdu]
      · have hd1 : d u = 1 := by omega
        rw [if_neg hdu, hd1, pow_one, map_neg, hup, mul_div_cancel₀ _ (haA _ hne)]
  rw [hpart, Finset.prod_mul_distrib, hden]
  ring

/-- Generic uncollapsed 5-cube cross-consistency identity. -/
theorem cross_upperProf [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (a : InitialData 4 K) (r₁ r₂ : Fin 5)
    (hAa : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
    eval (upperProf P a r₁) (topBSub P) * eval (upperProf P a r₂) (topASub P) =
      eval (upperProf P a r₂) (topBSub P) * eval (upperProf P a r₁) (topASub P) := by
  have hMA := h.multiAffine
  have hc := congrArg (MvPolynomial.eval a)
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent r₁ r₂)
  rw [map_zero, crossPoly4, map_sub, map_mul, map_mul] at hc
  have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA a r₁ (fun m _ ↦ hAa m)
  have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA a r₁ (fun m _ ↦ hAa m)
  have hEA2 := eval_upperA4_of_lowerA4_ne_zero hMA a r₂ (fun m _ ↦ hAa m)
  have hEB2 := eval_upperB4_of_lowerA4_ne_zero hMA a r₂ (fun m _ ↦ hAa m)
  dsimp only at hEA1 hEB1 hEA2 hEB2
  change eval a (upperA4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval a (lowerA4 (polyFn P) j)) *
      eval (upperProf P a r₁) (topASub P) at hEA1
  change eval a (upperB4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval a (lowerA4 (polyFn P) j)) *
      eval (upperProf P a r₁) (topBSub P) at hEB1
  change eval a (upperA4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval a (lowerA4 (polyFn P) j)) *
      eval (upperProf P a r₂) (topASub P) at hEA2
  change eval a (upperB4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval a (lowerA4 (polyFn P) j)) *
      eval (upperProf P a r₂) (topBSub P) at hEB2
  rw [hEA1, hEB1, hEA2, hEB2] at hc
  have hs1 : (∏ m ∈ Finset.univ.erase r₁, eval a (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAa m
  have hs2 : (∏ m ∈ Finset.univ.erase r₂, eval a (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAa m
  have hfac : (∏ m ∈ Finset.univ.erase r₁, eval a (lowerA4 (polyFn P) m)) *
      (∏ m ∈ Finset.univ.erase r₂, eval a (lowerA4 (polyFn P) m)) *
      (eval (upperProf P a r₁) (topBSub P) * eval (upperProf P a r₂) (topASub P) -
        eval (upperProf P a r₂) (topBSub P) * eval (upperProf P a r₁) (topASub P)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hs1 hs2))

/-- Pairwise Wronskian of two polynomials `F, G` in variable `v`. -/
def pairWronskian {σ : Type*} [DecidableEq σ] (F G : MvPolynomial σ K) (v : σ) :
    MvPolynomial σ K :=
  pderiv v F * G - F * pderiv v G

/-- If `F, G` have `degreeOf v ≤ 1` and `pairWronskian F G v = 0`, then changing coordinate `v`
preserves the cross-product `F(g') G(g) = G(g') F(g)`. -/
theorem cross_update_of_pairWronskian_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {v : σ}
    (hF : F.degreeOf v ≤ 1) (hG : G.degreeOf v ≤ 1)
    (hW : pairWronskian F G v = 0) (g : σ → K) (t : K) :
    eval (update g v t) F * eval g G = eval (update g v t) G * eval g F := by
  have hev := congrArg (MvPolynomial.eval g) hW
  rw [pairWronskian, map_sub, map_mul, map_mul, map_zero] at hev
  have hFt := eval_update_linear hF g t
  have hGt := eval_update_linear hG g t
  have hFg := eval_update_linear hF g (g v)
  have hGg := eval_update_linear hG g (g v)
  rw [update_eq_self] at hFg hGg
  linear_combination (t - g v) * hev + eval g G * (hFt - hFg) - eval g F * (hGt - hGg)

/-- Conversely, if `eval (update g v t₁) F * eval (update g v t₂) G = eval (update g v t₂) F * eval (update g v t₁) G`
at two distinct points `t₁ ≠ t₂` for multiaffine `F, G`, then `eval g (pairWronskian F G v) = 0`. -/
theorem eval_pairWronskian_eq_zero_of_two_points [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {v : σ}
    (hF : F.degreeOf v ≤ 1) (hG : G.degreeOf v ≤ 1) (g : σ → K) {t₁ t₂ : K} (hne : t₁ ≠ t₂)
    (hcross : eval (update g v t₁) F * eval (update g v t₂) G =
      eval (update g v t₂) F * eval (update g v t₁) G) :
    eval g (pairWronskian F G v) = 0 := by
  have hF1 := eval_update_linear hF g t₁
  have hF2 := eval_update_linear hF g t₂
  have hG1 := eval_update_linear hG g t₁
  have hG2 := eval_update_linear hG g t₂
  have hFg := eval_update_linear hF g (g v)
  have hGg := eval_update_linear hG g (g v)
  rw [update_eq_self] at hFg hGg
  have hfac : (t₁ - t₂) * eval g (pairWronskian F G v) = 0 := by
    rw [pairWronskian, map_sub, map_mul, map_mul]
    rw [hF1, hF2, hG1, hG2] at hcross
    rw [hFg, hGg]
    linear_combination hcross
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- If all partial Wronskians `pairWronskian F G v` vanish for multiaffine `F, G` with `G ≠ 0`,
then `∃ c : K, F = C c * G`. -/
theorem ratio_const_of_all_pairWronskian_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hGne : G ≠ 0) (hW : ∀ v, pairWronskian F G v = 0) :
    ∃ c : K, F = C c * G := by
  classical
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : σ → K, eval g₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hGne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K))
      one_ne_zero fun g _ ↦ hall g)
  let evAt (S : Finset σ) (a g : σ → K) : σ → K := fun v ↦ if v ∈ S then a v else g v
  have hstep : ∀ (S : Finset σ) (a g : σ → K),
      (∀ T : Finset σ, T ⊆ S → eval (evAt T a g) G ≠ 0) →
      eval (evAt S a g) F * eval g G = eval (evAt S a g) G * eval g F := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro a g _
      have he : evAt ∅ a g = g := funext fun v ↦ by simp [evAt]
      rw [he, mul_comm]
    | @insert v S hv ih =>
      intro a g hne
      have hS := ih a g (fun T hTS ↦ hne T (hTS.trans (Finset.subset_insert v S)))
      have hupd : evAt (insert v S) a g = update (evAt S a g) v (a v) := by
        funext u
        by_cases huv : u = v
        · subst huv; simp [evAt]
        · simp [evAt, huv, update_of_ne huv]
      have h1 := cross_update_of_pairWronskian_zero (hF v) (hG v) (hW v) (evAt S a g) (a v)
      rw [← hupd] at h1
      have hGneS : eval (evAt S a g) G ≠ 0 := hne S (Finset.subset_insert v S)
      have hfac : eval (evAt S a g) G *
          (eval (evAt (insert v S) a g) F * eval g G -
            eval (evAt (insert v S) a g) G * eval g F) = 0 := by
        linear_combination eval g G * h1 + eval (evAt (insert v S) a g) G * hS
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hGneS)
  let substT (T : Finset σ) (g : σ → K) : MvPolynomial σ K :=
    aeval (fun v ↦ if v ∈ T then X v else C (g v)) G
  have hev_substT (T : Finset σ) (a g : σ → K) :
      eval a (substT T g) = eval (evAt T a g) G := by
    unfold substT
    rw [eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ ?_)
    by_cases hv : v ∈ T <;> simp [evAt, hv]
  have hsubstT_ne (T : Finset σ) (g : σ → K) (hg : eval g G ≠ 0) : substT T g ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval g) h0
    rw [map_zero, hev_substT] at hev
    have heq : evAt T g g = g := funext fun v ↦ by simp [evAt]
    rw [heq] at hev; exact hg hev
  refine ⟨eval g₀ F / eval g₀ G, ?_⟩
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G) hGne fun g hg ↦ ?_)
  let Pbad : MvPolynomial σ K :=
    (∏ T : Finset σ, substT T g) * (∏ T : Finset σ, substT T g₀)
  have hPbad : Pbad ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun T _ ↦ hsubstT_ne T g hg)
      (Finset.prod_ne_zero_iff.mpr fun T _ ↦ hsubstT_ne T g₀ hg₀)
  obtain ⟨a, ha⟩ : ∃ a : σ → K, eval a Pbad ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPbad (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K))
      one_ne_zero fun a _ ↦ hall a)
  rw [map_mul, map_prod, map_prod] at ha
  have hag : ∀ T : Finset σ, eval (evAt T a g) G ≠ 0 := fun T ↦ by
    rw [← hev_substT]
    exact (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) T (Finset.mem_univ T)
  have hag0 : ∀ T : Finset σ, eval (evAt T a g₀) G ≠ 0 := fun T ↦ by
    rw [← hev_substT]
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) T (Finset.mem_univ T)
  have h1 := hstep Finset.univ a g (fun T _ ↦ hag T)
  have h2 := hstep Finset.univ a g₀ (fun T _ ↦ hag0 T)
  have hau : evAt Finset.univ a g = a := funext fun v ↦ by simp [evAt]
  have hau0 : evAt Finset.univ a g₀ = a := funext fun v ↦ by simp [evAt]
  rw [hau] at h1; rw [hau0] at h2
  have haG : eval a G ≠ 0 := by simpa [hau] using hag Finset.univ
  have hcross : eval g F * eval g₀ G = eval g G * eval g₀ F := by
    have hfac : eval a G * (eval g F * eval g₀ G - eval g G * eval g₀ F) = 0 := by
      linear_combination eval g G * h2 - eval g₀ G * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG)
  rw [map_sub, map_mul, eval_C]
  field_simp [hg₀]
  linear_combination hcross

/-- Moving a private weight-3 variable `e = lowerInitSub m s` yields two values `t₁, t₂`
with distinct `lowerZ P id (update a e t_i) m`, avoiding any polynomial bad locus `Gbad`. -/
theorem exists_two_lowerZ_of_wronskian [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 5} {e : InitialVertex 4} {s : NonTop4}
    (he_eq : e = lowerInitSub m s) (a : InitialData 4 K)
    (hW : eval a (rename (lowerInitSub m) (wronskianSub P s)) ≠ 0)
    (Gbad : MvPolynomial (InitialVertex 4) K) (hGbad : eval a Gbad ≠ 0) :
    ∃ t₁ t₂ : K, eval (update a e t₁) Gbad ≠ 0 ∧ eval (update a e t₂) Gbad ≠ 0 ∧
      eval (update a e t₁) (lowerA4 (polyFn P) m) ≠ 0 ∧
      eval (update a e t₂) (lowerA4 (polyFn P) m) ≠ 0 ∧
      lowerZ P id (update a e t₁) m ≠ lowerZ P id (update a e t₂) m := by
  have hAm_ne : eval a (lowerA4 (polyFn P) m) ≠ 0 ∨
      eval (update a e (a e + 1)) (lowerA4 (polyFn P) m) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hA1 : eval (a ∘ lowerInitSub m) (topASub P) = 0 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename] at hboth; exact hboth.1
    have hA2 : eval (update (a ∘ lowerInitSub m) s (a e + 1)) (topASub P) = 0 := by
      have hfn : (update a e (a e + 1) ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) s (a e + 1) := by
        funext u; by_cases hu : u = s
        · subst hu; simp [he_eq]
        · have hne : lowerInitSub m u ≠ e := by rw [he_eq]; exact fun heq ↦ hu (lowerInitSub_injective m heq)
          simp [hu, update_of_ne hne]
      have h2 := hboth.2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hfn] at h2; exact h2
    have hlin1 := eval_update_linear (degreeOf_topASub_le_one hMA s) (a ∘ lowerInitSub m) (a e)
    have hlin2 := eval_update_linear (degreeOf_topASub_le_one hMA s) (a ∘ lowerInitSub m) (a e + 1)
    have hself : update (a ∘ lowerInitSub m) s (a e) = a ∘ lowerInitSub m := by
      funext u; by_cases hu : u = s
      · subst hu; simp [he_eq]
      · simp [hu]
    rw [hself, hA1] at hlin1; rw [hA2] at hlin2
    have hpA : eval (a ∘ lowerInitSub m) (pderiv s (topASub P)) = 0 := by
      linear_combination hlin1 - hlin2
    apply hW
    rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul, hA1, hpA]
    ring
  let q : Polynomial K := uniSlice e a (Gbad * lowerA4 (polyFn P) m)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h1 : uniSlice e a Gbad ≠ 0 := by
      intro h0
      have hev := congrArg (fun r : Polynomial K ↦ r.eval (a e)) h0
      rw [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at hev
      exact hGbad hev
    have h2 : uniSlice e a (lowerA4 (polyFn P) m) ≠ 0 := by
      intro h0
      rcases hAm_ne with hA1 | hA2
      · have hev := congrArg (fun r : Polynomial K ↦ r.eval (a e)) h0
        rw [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at hev; exact hA1 hev
      · have hev := congrArg (fun r : Polynomial K ↦ r.eval (a e + 1)) h0
        rw [uniSlice_eval, Polynomial.eval_zero] at hev; exact hA2 hev
    rw [show q = uniSlice e a Gbad * uniSlice e a (lowerA4 (polyFn P) m) by
      simp [q, uniSlice]] at hq0
    exact mul_ne_zero h1 h2 hq0
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : K, q.eval t₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq_ne (Polynomial.funext fun t ↦ by simp [hall t])
  let q₂ : Polynomial K := q * (Polynomial.X - Polynomial.C t₁)
  have hq₂_ne : q₂ ≠ 0 := mul_ne_zero hq_ne (Polynomial.X_sub_C_ne_zero t₁)
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, q₂.eval t₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq₂_ne (Polynomial.funext fun t ↦ by simp [hall t])
  have ht₁_g : eval (update a e t₁) Gbad ≠ 0 ∧ eval (update a e t₁) (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [uniSlice_eval, map_mul] at ht₁
    exact ⟨left_ne_zero_of_mul ht₁, right_ne_zero_of_mul ht₁⟩
  have hq_t₂ : q.eval t₂ ≠ 0 := by
    simp only [q₂, Polynomial.eval_mul] at ht₂; exact left_ne_zero_of_mul ht₂
  have htne : t₁ ≠ t₂ := by
    simp only [q₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht₂
    exact Ne.symm (sub_ne_zero.mp (right_ne_zero_of_mul ht₂))
  have ht₂_g : eval (update a e t₂) Gbad ≠ 0 ∧ eval (update a e t₂) (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [uniSlice_eval, map_mul] at hq_t₂
    exact ⟨left_ne_zero_of_mul hq_t₂, right_ne_zero_of_mul hq_t₂⟩
  refine ⟨t₁, t₂, ht₁_g.1, ht₂_g.1, ht₁_g.2, ht₂_g.2, fun hzeq ↦ ?_⟩
  rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at hzeq
  have hfn : ∀ t : K, (update a e t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) s t := fun t ↦ by
    funext u; by_cases hu : u = s
    · subst hu; simp [he_eq]
    · have hne : lowerInitSub m u ≠ e := by rw [he_eq]; exact fun heq ↦ hu (lowerInitSub_injective m heq)
      simp [hu, update_of_ne hne]
  rw [hfn t₁, hfn t₂] at hzeq
  have hA1 : eval (update (a ∘ lowerInitSub m) s t₁) (topASub P) ≠ 0 := by
    have := ht₁_g.2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hfn t₁] at this; exact this
  have hA2 : eval (update (a ∘ lowerInitSub m) s t₂) (topASub P) ≠ 0 := by
    have := ht₂_g.2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hfn t₂] at this; exact this
  have hcross : eval (update (a ∘ lowerInitSub m) s t₁) (topASub P) *
      eval (update (a ∘ lowerInitSub m) s t₂) (topBSub P) =
    eval (update (a ∘ lowerInitSub m) s t₂) (topASub P) *
      eval (update (a ∘ lowerInitSub m) s t₁) (topBSub P) := by
    field_simp [hA1, hA2] at hzeq
    linear_combination hzeq
  have hW0 := eval_pairWronskian_eq_zero_of_two_points
    (degreeOf_topASub_le_one hMA s) (degreeOf_topBSub_le_one hMA s)
    (a ∘ lowerInitSub m) htne hcross
  apply hW
  rw [eval_rename, wronskianSub]
  exact hW0

/-- **Unconditional 4-slot diagonal sweep (`eq_zero_of_eval_upperProf_zero`):**
On the uncollapsed 5-cube, for EVERY `r : Fin 5` and EVERY polynomial `Q : MvPolynomial NonTop4 K`,
if `Q` vanishes at `upperProf P a r` on any Zariski-open locus, then `Q = 0`. -/
theorem eq_zero_of_eval_upperProf_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r : Fin 5) (Q : MvPolynomial NonTop4 K)
    (Hopen : MvPolynomial (InitialVertex 4) K) (hHopen : Hopen ≠ 0)
    (hvan : ∀ a : InitialData 4 K, eval a Hopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a r) Q = 0) :
    Q = 0 := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hlowerW_ne : ∀ (m : Fin 5) (s : NonTop4),
      rename (lowerInitSub m) (wronskianSub P s) ≠ 0 := fun m s h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA s
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let ks : Fin 4 → Fin 5 := fun j ↦ r.succAbove j
  have hks_inj : Injective ks := Fin.succAbove_right_injective
  have hks_ne : ∀ j : Fin 4, ks j ≠ r := fun j ↦ Fin.succAbove_ne r j
  let vs : Fin 4 → InitialVertex 4 := fun j ↦ edgeY5 r (ks j) (hks_ne j).symm
  let ss : Fin 4 → NonTop4 := fun j ↦ ⟨lagW3 (dIdx (ks j) r), lagW3_ne_top4V _⟩
  have hvs_eq : ∀ j : Fin 4, vs j = lowerInitSub (ks j) (ss j) := fun j ↦
    edgeY5_eq_lowerInitSub_lagW3 r j
  let Pall : MvPolynomial (InitialVertex 4) K :=
    Hopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      (∏ j : Fin 4, rename (lowerInitSub (ks j)) (wronskianSub P (ss j)))
  have hPall : Pall ≠ 0 :=
    mul_ne_zero (mul_ne_zero hHopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowerW_ne (ks j) (ss j))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : InitialData 4 K, eval a₀ Pall ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPall (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ hall a)
  rw [map_mul, map_mul, map_prod, map_prod] at ha₀
  have ha₀_H : eval a₀ Hopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha₀)
  have ha₀_A : ∀ m : Fin 5, eval a₀ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha₀))) m (Finset.mem_univ m)
  have ha₀_W : ∀ j : Fin 4, eval a₀ (rename (lowerInitSub (ks j)) (wronskianSub P (ss j))) ≠ 0 := fun j ↦
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha₀)) j (Finset.mem_univ j)
  exact eval_zero_of_sweepN hMA id r ks hks_inj hks_ne vs
    (fun u₁ u₂ heq ↦ Subtype.ext (Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val heq))))
    (fun j u hw heq ↦ by
      have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
      simp only [id_eq, Fin.insertNth_apply_same, vs, edgeY5_val] at h1
      have hf : decide (r ≠ r ∧ r ≠ ks j) = false := by simp
      rw [hf] at h1; exact Bool.noConfusion h1)
    (fun i j hij u ↦ by
      have hne : ks i ≠ ks j := fun he ↦ ne_of_lt hij (hks_inj he)
      exact edgeY5_not_in_lower (hks_ne j).symm (hks_ne i) hne u)
    (Hopen * ∏ m : Fin 5, lowerA4 (polyFn P) m) a₀
    (by rw [map_mul, map_prod]; exact mul_ne_zero ha₀_H (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ha₀_A m))
    (fun j ↦ ha₀_A (ks j))
    (fun j ↦ by
      obtain ⟨t₁, t₂, _, _, hA1, hA2, hzne⟩ :=
        exists_two_lowerZ_of_wronskian hMA (hvs_eq j) a₀ (ha₀_W j) 1 (by simp)
      refine ⟨t₁, t₂, fun hcross ↦ hzne ?_⟩
      unfold lowerZ
      field_simp [hA1, hA2]
      linear_combination -hcross)
    Q
    (fun m hmr hmk _ _ ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmr
      exact absurd rfl (hmk j))
    (fun a haG _ ↦ by
      rw [map_mul, map_prod] at haG
      have haH := left_ne_zero_of_mul haG
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haG)) m (Finset.mem_univ m)
      have h1 := hvan a haH haA; unfold upperProf at h1; rwa [collapseUpperProf_eq_sweepProf] at h1)

set_option maxHeartbeats 1200000 in
/-- `clearedUpperEval P r G ≠ 0` for every `r : Fin 5` and every nonzero multiaffine `G`. -/
theorem clearedUpperEval_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r : Fin 5) {G : MvPolynomial NonTop4 K}
    (hG : ∀ u : NonTop4, G.degreeOf u ≤ 1) (hGne : G ≠ 0) :
    clearedUpperEval P r G ≠ 0 := by
  intro hcl0
  apply hGne
  refine eq_zero_of_eval_upperProf_zero h r G 1 one_ne_zero fun a _ haA ↦ ?_
  have hev := congrArg (MvPolynomial.eval a) hcl0
  rw [map_zero, eval_clearedUpperEval r hG a (fun k _ ↦ haA k)] at hev
  have hpne : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
  exact (mul_eq_zero.mp hev).resolve_left hpne

/-- If `F, G` are multiaffine with `G ≠ 0`, all 4 `y`-Wronskians `pairWronskian F G (w3Sub j)` vanish,
and for every active direct coordinate of `U_{r₀}` some `r ∈ rs` omits its 5-cube image while having
equal ratio `F(U_{r₀})/G(U_{r₀}) = F(U_r)/G(U_r)` on an open locus, then `∃ c : K, F = C c * G`. -/
theorem ratio_const_of_direct_equal [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hGne : G ≠ 0) (hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0)
    (r₀ : Fin 5) (rs : Finset (Fin 5))
    (hdisj : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₀ true u.1) < 4),
      u ∈ F.vars ∨ u ∈ G.vars → ∃ r ∈ rs, (Fin.insertNth (α := fun _ ↦ Bool) r₀ true u.1) r = false)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r ∈ rs,
        eval (upperProf P a r₀) F * eval (upperProf P a r) G =
          eval (upperProf P a r) F * eval (upperProf P a r₀) G) :
    ∃ c : K, F = C c * G := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hGne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ hall g)
  let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦
      if u = w3Sub 0 then C (g₀ (w3Sub 0))
      else if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3))
      else X u) Q
  let Fy := substY F
  let Gy := substY G
  have hev_substY (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
      eval g (substY Q) =
        eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
          (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
    unfold substY; rw [eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
    by_cases h0 : u = w3Sub 0
    · subst h0; simp
    · by_cases h1 : u = w3Sub 1
      · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
      · by_cases h2 : u = w3Sub 2
        · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3 : u = w3Sub 3
          · subst h3
            simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
              show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [h0, h1, h2, h3, update_of_ne]
  have hGy_ne : Gy ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    rw [map_zero, hev_substY] at hev
    have hself : update (update (update (update g₀ (w3Sub 3) (g₀ (w3Sub 3)))
        (w3Sub 2) (g₀ (w3Sub 2))) (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0)) = g₀ := by
      simp [update_eq_self]
    rw [hself] at hev; exact hg₀ hev
  have hFyG_eq : Fy * G = Gy * F := by
    let g_step1 (g : NonTop4 → K) := update g (w3Sub 3) (g₀ (w3Sub 3))
    let g_step2 (g : NonTop4 → K) := update (g_step1 g) (w3Sub 2) (g₀ (w3Sub 2))
    let g_step3 (g : NonTop4 → K) := update (g_step2 g) (w3Sub 1) (g₀ (w3Sub 1))
    let G1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) G
    let G2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) G
    let G3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) G
    have hG1_ne : G1 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, eval_aeval_eq] at hev
      have hfn : (fun u : NonTop4 ↦ eval g₀ (if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u)) = g₀ := by
        funext u; split_ifs with hu <;> simp [hu]
      rwa [hfn] at hev)
    have hG2_ne : G2 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, eval_aeval_eq] at hev
      have hfn : (fun u : NonTop4 ↦ eval g₀ (if u = w3Sub 2 then C (g₀ (w3Sub 2))
          else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u)) = g₀ := by
        funext u; split_ifs <;> simp_all
      rwa [hfn] at hev)
    have hG3_ne : G3 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, eval_aeval_eq] at hev
      have hfn : (fun u : NonTop4 ↦ eval g₀ (if u = w3Sub 1 then C (g₀ (w3Sub 1))
          else if u = w3Sub 2 then C (g₀ (w3Sub 2))
          else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u)) = g₀ := by
        funext u; split_ifs <;> simp_all
      rwa [hfn] at hev)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := G1 * G2 * G3) (mul_ne_zero (mul_ne_zero hG1_ne hG2_ne) hG3_ne) fun g hnz ↦ ?_)
    rw [map_mul, map_mul] at hnz
    have hne1 : eval (g_step1 g) G ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
      rw [eval_aeval_eq] at h1
      convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g_step1, hu, update_of_ne]
    have hne2 : eval (g_step2 g) G ≠ 0 := by
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
      rw [eval_aeval_eq] at h2
      convert h2 using 3; funext u
      by_cases h2u : u = w3Sub 2
      · subst h2u; simp [g_step2, g_step1]
      · by_cases h3u : u = w3Sub 3
        · subst h3u; simp [g_step2, g_step1, show w3Sub 3 ≠ w3Sub 2 by decide]
        · simp [g_step2, g_step1, h2u, h3u, update_of_ne]
    have hne3 : eval (g_step3 g) G ≠ 0 := by
      have h3 := right_ne_zero_of_mul hnz
      rw [eval_aeval_eq] at h3
      convert h3 using 3; funext u
      by_cases h1u : u = w3Sub 1
      · subst h1u; simp [g_step3, g_step2, g_step1]
      · by_cases h2u : u = w3Sub 2
        · subst h2u; simp [g_step3, g_step2, g_step1, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3u : u = w3Sub 3
          · subst h3u
            simp [g_step3, g_step2, g_step1, show w3Sub 3 ≠ w3Sub 1 by decide,
              show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [g_step3, g_step2, g_step1, h1u, h2u, h3u, update_of_ne]
    have hc1 := cross_update_of_pairWronskian_zero (hF (w3Sub 3)) (hG (w3Sub 3)) (hWy 3) g (g₀ (w3Sub 3))
    have hc2 := cross_update_of_pairWronskian_zero (hF (w3Sub 2)) (hG (w3Sub 2)) (hWy 2) (g_step1 g) (g₀ (w3Sub 2))
    have hc3 := cross_update_of_pairWronskian_zero (hF (w3Sub 1)) (hG (w3Sub 1)) (hWy 1) (g_step2 g) (g₀ (w3Sub 1))
    have hc4 := cross_update_of_pairWronskian_zero (hF (w3Sub 0)) (hG (w3Sub 0)) (hWy 0) (g_step3 g) (g₀ (w3Sub 0))
    have h12 : eval (g_step2 g) F * eval g G = eval (g_step2 g) G * eval g F := by
      have hfac : eval (g_step1 g) G * (eval (g_step2 g) F * eval g G - eval (g_step2 g) G * eval g F) = 0 := by
        linear_combination eval g G * hc2 + eval (g_step2 g) G * hc1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne1)
    have h13 : eval (g_step3 g) F * eval g G = eval (g_step3 g) G * eval g F := by
      have hfac : eval (g_step2 g) G * (eval (g_step3 g) F * eval g G - eval (g_step3 g) G * eval g F) = 0 := by
        linear_combination eval g G * hc3 + eval (g_step3 g) G * h12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne2)
    have h14 : eval g Fy * eval g G = eval g Gy * eval g F := by
      rw [hev_substY, hev_substY]
      have hfac : eval (g_step3 g) G *
          (eval (update (g_step3 g) (w3Sub 0) (g₀ (w3Sub 0))) F * eval g G -
            eval (update (g_step3 g) (w3Sub 0) (g₀ (w3Sub 0))) G * eval g F) = 0 := by
        linear_combination eval g G * hc4 + eval (update (g_step3 g) (w3Sub 0) (g₀ (w3Sub 0))) G * h13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne3)
    rw [map_sub, map_mul, map_mul]; linear_combination h14
  -- Direct embedding `dirEmb r` for variables not in `{w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3}`.
  let dirEmb (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
    else ⟨fun _ ↦ false, by decide⟩
  have hvars_substY (Q : MvPolynomial NonTop4 K) :
      ∀ u ∈ (substY Q).vars, u ∈ Q.vars ∧ u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
    intro u hu
    have hmv := vars_aeval_sub _ Q hu
    simp only [Finset.mem_biUnion] at hmv
    obtain ⟨w, hwQ, huw⟩ := hmv
    split_ifs at huw with h0 h1 h2 h3
    · simp at huw
    · simp at huw
    · simp at huw
    · simp at huw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw
      subst huw; exact ⟨hwQ, h0, h1, h2, h3⟩
  have hw_of_substY (Q : MvPolynomial NonTop4 K) (r : Fin 5) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
      Cube.weight (Fin.insertNth r true u.1) < 4 := by
    obtain ⟨_, h0, h1, h2, h3⟩ := hvars_substY Q u hu
    by_contra hge
    obtain ⟨heq, _⟩ := eq_upSlot_of_not_lt r u hge
    have h4 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      rw [heq]; exact upSlot_mem_w3Sub r (missCoord (Fin.insertNth r true u.1))
    rcases h4 with h4 | h4 | h4 | h4
    · exact h0 h4
    · exact h1 h4
    · exact h2 h4
    · exact h3 h4
  have hev_dir (Q : MvPolynomial NonTop4 K) (r : Fin 5) (a : InitialData 4 K) :
      eval (upperProf P a r) (substY Q) = eval a (rename (dirEmb r) (substY Q)) := by
    rw [eval_rename]
    refine eval_congr_vars fun u hu ↦ ?_
    have hw := hw_of_substY Q r hu
    simp [upperProf_of_lt P a r u hw, dirEmb, hw]
  -- For every `r ∈ rs`, `rename (dirEmb r₀) Fy * rename (dirEmb r) Gy = rename (dirEmb r) Fy * rename (dirEmb r₀) Gy`.
  have hdir_eq : ∀ r ∈ rs,
      rename (dirEmb r₀) Fy * rename (dirEmb r) Gy =
        rename (dirEmb r) Fy * rename (dirEmb r₀) Gy := by
    intro r hr
    let Hbad : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        clearedUpperEval P r₀ G * clearedUpperEval P r G
    have hHbad : Hbad ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (clearedUpperEval_ne_zero h r₀ hG hGne)) (clearedUpperEval_ne_zero h r hG hGne)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hbad) hHbad fun a ha ↦ ?_)
    rw [map_mul, map_mul, map_mul, map_prod] at ha
    have haG : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        m (Finset.mem_univ m)
    have haG0 : eval (upperProf P a r₀) G ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval r₀ hG a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have haGr : eval (upperProf P a r) G ≠ 0 := by
      have hcl := right_ne_zero_of_mul ha
      rw [eval_clearedUpperEval r hG a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have hcross := heq a haG haA r hr
    have he1 := congrArg (MvPolynomial.eval (upperProf P a r₀)) hFyG_eq
    have he2 := congrArg (MvPolynomial.eval (upperProf P a r)) hFyG_eq
    rw [map_mul, map_mul] at he1 he2
    rw [map_sub, map_mul, map_mul, ← hev_dir F r₀ a, ← hev_dir G r a, ← hev_dir F r a, ← hev_dir G r₀ a]
    have hfac : eval (upperProf P a r₀) G * eval (upperProf P a r) G *
        (eval (upperProf P a r₀) Fy * eval (upperProf P a r) Gy -
          eval (upperProf P a r) Fy * eval (upperProf P a r₀) Gy) = 0 := by
      linear_combination eval (upperProf P a r) Gy * eval (upperProf P a r) G * he1 -
        eval (upperProf P a r₀) Gy * eval (upperProf P a r₀) G * he2 +
        eval (upperProf P a r₀) Gy * eval (upperProf P a r) Gy * hcross
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haG0 haGr)
  -- Show `pairWronskian Fy Gy u = 0` for EVERY `u : NonTop4`!
  have hsubstY_deg : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), (substY Q).degreeOf v ≤ Q.degreeOf v := fun Q v ↦
    degreeOf_aeval_constOrX_le _ (fun u ↦ by split_ifs <;> simp) Q v
  have hFy_deg : ∀ v : NonTop4, Fy.degreeOf v ≤ 1 := fun v ↦ (hsubstY_deg F v).trans (hF v)
  have hGy_deg : ∀ v : NonTop4, Gy.degreeOf v ≤ 1 := fun v ↦ (hsubstY_deg G v).trans (hG v)
  have hW_all : ∀ u : NonTop4, pairWronskian Fy Gy u = 0 := by
    intro u
    by_cases hu : u ∈ Fy.vars ∨ u ∈ Gy.vars
    · have huFG : u ∈ F.vars ∨ u ∈ G.vars := by
        rcases hu with hu | hu
        · exact Or.inl (hvars_substY F u hu).1
        · exact Or.inr (hvars_substY G u hu).1
      have hw : Cube.weight (Fin.insertNth r₀ true u.1) < 4 := by
        rcases hu with hu | hu
        · exact hw_of_substY F r₀ hu
        · exact hw_of_substY G r₀ hu
      obtain ⟨r, hr, hfalse⟩ := hdisj u hw huFG
      let e : InitialVertex 4 := ⟨Fin.insertNth r₀ true u.1, hw⟩
      -- `e` does NOT appear in `rename (dirEmb r) Fy` or `rename (dirEmb r) Gy` because `e.1 r = false`,
      -- whereas every `dirEmb r v` (`v ∈ Fy.vars ∪ Gy.vars`) has bit `r = true`!
      have he_not_r : ∀ Q : MvPolynomial NonTop4 K, e ∉ (rename (dirEmb r) (substY Q)).vars := by
        intro Q hmem
        have hsub := MvPolynomial.vars_rename (dirEmb r) (substY Q) hmem
        obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hsub
        have hwv := hw_of_substY Q r hv
        have hbit : (dirEmb r v).1 r = true := by simp [dirEmb, hwv]
        rw [hve] at hbit
        exact Bool.noConfusion (hbit.symm.trans hfalse)
      -- `e` appears in `rename (dirEmb r₀) (substY Q)` ONLY as the unique preimage `u`!
      have he_pre : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), v ∈ (substY Q).vars →
          dirEmb r₀ v = e → v = u := by
        intro Q v hv hve
        have hwv := hw_of_substY Q r₀ hv
        simp only [dirEmb, hwv, ↓reduceDIte, e, Subtype.mk.injEq] at hve
        exact Subtype.ext (insertNth_bool_injective r₀ true hve)
      -- Evaluate `hdir_eq r hr` at `update a e 0` and `update a e 1`: since `e` does not appear
      -- in `rename (dirEmb r) Fy` or `rename (dirEmb r) Gy`, `eval_pairWronskian_eq_zero_of_two_points`
      -- immediately gives `pairWronskian Fy Gy u = 0`!
      have hGyr_ne : rename (dirEmb r) Gy ≠ 0 := by
        intro h0
        apply hGy_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
        -- Build `a : InitialData 4 K` sending `dirEmb r v ↦ g v` for all `v ∈ Gy.vars`!
        let a : InitialData 4 K := fun w ↦
          if hbit : w.1 r = true then
            let v4 : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
            if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
          else 0
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, eval_rename] at hev
        have hfn : ∀ v ∈ Gy.vars, (a ∘ dirEmb r) v = g v := fun v hv ↦ by
          have hwv := hw_of_substY G r hv
          simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
          have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) r = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true v.1
          have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) = v.1 :=
            funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r true v.1 i
          dsimp only [a]
          rw [dif_pos hbit]
          have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) ≠ top4V := by
            rw [hv4]; exact v.2
          rw [dif_neg htop]
          exact congrArg g (Subtype.ext hv4)
        rw [eval_congr_vars hfn] at hev; exact hev
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
      -- Build `a : InitialData 4 K` matching `g` on `dirEmb r₀` AND making `rename (dirEmb r) Gy ≠ 0`?
      -- Even simpler: prove `rename (dirEmb r₀) (pairWronskian Fy Gy u) = 0` on the open locus
      -- `rename (dirEmb r) Gy ≠ 0`, then pull back via `dirEmb r₀` injectivity (just like `hGyr_ne`)!
      have hren_W0 : rename (dirEmb r₀) (pairWronskian Fy Gy u) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (dirEmb r) Gy) hGyr_ne fun a haGyr ↦ ?_
        have h1 := congrArg (MvPolynomial.eval (update a e 1)) (hdir_eq r hr)
        have h0 := congrArg (MvPolynomial.eval (update a e 0)) (hdir_eq r hr)
        simp only [map_mul] at h1 h0
        have hr_const (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb r) (substY Q)) =
              eval a (rename (dirEmb r) (substY Q)) :=
          eval_congr_vars fun w hw' ↦ update_of_ne (fun heq ↦ by subst heq; exact he_not_r Q hw') t a
        have hr0_upd (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb r₀) (substY Q)) =
              eval (update (a ∘ dirEmb r₀) u t) (substY Q) := by
          rw [eval_rename]
          refine eval_congr_vars fun v hv ↦ ?_
          by_cases hvu : v = u
          · subst hvu; dsimp only [Function.comp_apply, dirEmb]; rw [dif_pos hw]; simp [e]
          · have hne : dirEmb r₀ v ≠ e := fun heq ↦ hvu (he_pre Q v hv heq)
            simp [hvu, update_of_ne hne]
        rw [hr_const F 1, hr_const G 1, hr0_upd F 1, hr0_upd G 1] at h1
        rw [hr_const F 0, hr_const G 0, hr0_upd F 0, hr0_upd G 0] at h0
        have hcross : eval (update (a ∘ dirEmb r₀) u 1) Fy * eval (update (a ∘ dirEmb r₀) u 0) Gy =
            eval (update (a ∘ dirEmb r₀) u 0) Fy * eval (update (a ∘ dirEmb r₀) u 1) Gy := by
          have hfac : eval a (rename (dirEmb r) Gy) *
              (eval (update (a ∘ dirEmb r₀) u 1) Fy * eval (update (a ∘ dirEmb r₀) u 0) Gy -
                eval (update (a ∘ dirEmb r₀) u 0) Fy * eval (update (a ∘ dirEmb r₀) u 1) Gy) = 0 := by
            linear_combination eval (update (a ∘ dirEmb r₀) u 0) Gy * h1 -
              eval (update (a ∘ dirEmb r₀) u 1) Gy * h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haGyr)
        rw [eval_rename]
        exact eval_pairWronskian_eq_zero_of_two_points (hFy_deg u) (hGy_deg u)
          (a ∘ dirEmb r₀) one_ne_zero hcross
      -- Pull back `hren_W0` from `dirEmb r₀` to `g`:
      let a : InitialData 4 K := fun w ↦
        if hbit : w.1 r₀ = true then
          let v4 : Vertex 4 := fun i ↦ w.1 (r₀.succAbove i)
          if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
        else 0
      have hev := congrArg (MvPolynomial.eval a) hren_W0
      rw [map_zero, eval_rename] at hev
      have hfn : ∀ v ∈ (pairWronskian Fy Gy u).vars, (a ∘ dirEmb r₀) v = g v := fun v hv ↦ by
        have hvFG : v ∈ Fy.vars ∨ v ∈ Gy.vars := by
          unfold pairWronskian at hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with h1 | h2
            · exact Or.inl (vars_pderiv_sub u Fy h1)
            · exact Or.inr h2
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (vars_pderiv_sub u Gy h2)
        have hwv : Cube.weight (Fin.insertNth r₀ true v.1) < 4 := by
          rcases hvFG with h1 | h2
          · exact hw_of_substY F r₀ h1
          · exact hw_of_substY G r₀ h2
        simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
        have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r₀ true v.1) r₀ = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) r₀ true v.1
        have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r₀ true v.1) (r₀.succAbove i)) = v.1 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r₀ true v.1 i
        dsimp only [a]
        rw [dif_pos hbit]
        have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r₀ true v.1) (r₀.succAbove i)) ≠ top4V := by
          rw [hv4]; exact v.2
        rw [dif_neg htop]
        exact congrArg g (Subtype.ext hv4)
      rwa [eval_congr_vars hfn] at hev
    · push Not at hu
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu.1, pderiv_eq_zero_of_notMem_vars hu.2]
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hFy_deg hGy_deg hGy_ne hW_all
  refine ⟨c, ?_⟩
  have hmul : Gy * (F - C c * G) = 0 := by
    rw [mul_sub, ← hFyG_eq, hc]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hGy_ne)

set_option maxHeartbeats 1200000 in
/-- Helper: if `F, G` (on `U₀`) and `F', G'` (on `U_r`, `r ∈ {2, 3, 4}`) are multiaffine with
`w3Sub 0 ∉ vars`, `G' ≠ 0`, and `F(U₀) G'(U_r) = F'(U_r) G(U₀)` on an open locus, then
`pairWronskian F G (upSlot 0 r) = 0` (by moving `e = edgeY5 0 r`, which leaves `U_r` completely
fixed modulo `y₀` while moving `Z_r = U₀.(upSlot 0 r)` nonconstantly). -/
theorem pairWronskian_upSlot0_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hG' : ∀ v, G'.degreeOf v ≤ 1) (hG'ne : G' ≠ 0)
    (hF'y0 : w3Sub 0 ∉ F'.vars) (hG'y0 : w3Sub 0 ∉ G'.vars)
    {r : Fin 5} (hr0 : r ≠ 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 0) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (upperProf P a 0) G) :
    pairWronskian F G (upSlot 0 r) = 0 := by
  have hMA := h.multiAffine
  let e : InitialVertex 4 := edgeY5 0 r hr0.symm
  let s : NonTop4 := ⟨lagW3 (dIdx r 0), lagW3_ne_top4V _⟩
  have he_eq : e = lowerInitSub r s := edgeY5_0_eq_lowerInitSub_lagW3 r hr0
  have hW_ne : rename (lowerInitSub r) (wronskianSub P s) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA s
      (MvPolynomial.rename_injective _ (lowerInitSub_injective r) (h0.trans (map_zero _).symm))
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  -- Build open locus `Hopen` where `Gopen ≠ 0`, `W_s(L_r) ≠ 0`, and `clearedUpperEval P r G' ≠ 0`.
  let Hopen : MvPolynomial (InitialVertex 4) K :=
    Gopen * rename (lowerInitSub r) (wronskianSub P s) * clearedUpperEval P r G'
  have hHopen : Hopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen hW_ne) (clearedUpperEval_ne_zero h r hG' hG'ne)
  refine eq_zero_of_eval_upperProf_zero h 0 (pairWronskian F G (upSlot 0 r)) Hopen hHopen fun a haH haA ↦ ?_
  rw [map_mul, map_mul] at haH
  have haGopen : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul haH)
  have haW : eval a (rename (lowerInitSub r) (wronskianSub P s)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul haH)
  have haG'r : eval (upperProf P a r) G' ≠ 0 := by
    have hcl := right_ne_zero_of_mul haH
    rw [eval_clearedUpperEval r hG' a (fun k _ ↦ haA k)] at hcl
    exact right_ne_zero_of_mul hcl
  -- Move `e = edgeY5 0 r` to two values `t₁, t₂` keeping `Gopen ≠ 0` and all `lowerA4 m ≠ 0`,
  -- with distinct `Z_r(t₁) ≠ Z_r(t₂)`!
  let Gbad : MvPolynomial (InitialVertex 4) K := Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m)
  have haGbad : eval a Gbad ≠ 0 := by
    rw [map_mul, map_prod]; exact mul_ne_zero haGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
  obtain ⟨t₁, t₂, ht₁_bad, ht₂_bad, _, _, hzne⟩ :=
    exists_two_lowerZ_of_wronskian hMA he_eq a haW Gbad haGbad
  have ht_ok (t : K) (hbad : eval (update a e t) Gbad ≠ 0) :
      eval (update a e t) Gopen ≠ 0 ∧ ∀ m : Fin 5, eval (update a e t) (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [map_mul, map_prod] at hbad
    exact ⟨left_ne_zero_of_mul hbad, fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbad)) m (Finset.mem_univ m)⟩
  obtain ⟨ht₁G, ht₁A⟩ := ht_ok t₁ ht₁_bad
  obtain ⟨ht₂G, ht₂A⟩ := ht_ok t₂ ht₂_bad
  -- `U_r` is fixed modulo `w3Sub 0 = y₀` under `update a e t`:
  have hUr_eq (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e t) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
      have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e := by
        intro heq
        have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
        simp only [Fin.insertNth_apply_same, e, edgeY5_val] at h1
        have hf : decide (r ≠ 0 ∧ r ≠ r) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      exact update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
      set m := missCoord (Fin.insertNth r true u.1)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      have hm0 : m ≠ 0 := by
        intro hm0'; apply hQy0
        have hup0 : upSlot r 0 = w3Sub 0 := upSlot_zero_eq_w3Sub_0 r hr0
        rw [← hup0, ← hm0', ← heq_u]; exact hu
      exact lowerZ_update_of_not_mem hMA id a m e t (edgeY5_not_in_lower hr0.symm hm0 hne_m)
  -- `U₀` moves ONLY at `upSlot 0 r`:
  have hU0_eq (t : K) :
      upperProf P (update a e t) 0 = update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t) r) := by
    funext u
    by_cases hu : u = upSlot 0 r
    · subst hu; rw [update_self, upperProf_upSlot P _ hr0]
    · rw [update_of_ne hu]
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
        have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e := by
          intro heq
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
          simp only [Fin.insertNth_apply_same, e, edgeY5_val] at h1
          have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ r) = false := by simp
          rw [hf] at h1; exact Bool.noConfusion h1
        exact update_of_ne hne t a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
        set m := missCoord (Fin.insertNth 0 true u.1)
        have hmr : m ≠ r := fun hmr' ↦ hu (heq_u.trans (by rw [hmr']))
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e t (edgeY5_not_in_lower hr0.symm hne_m hmr)
  have h1 := heq (update a e t₁) ht₁G ht₁A
  have h2 := heq (update a e t₂) ht₂G ht₂A
  rw [hUr_eq F' hF'y0 t₁, hUr_eq G' hG'y0 t₁, hU0_eq t₁] at h1
  rw [hUr_eq F' hF'y0 t₂, hUr_eq G' hG'y0 t₂, hU0_eq t₂] at h2
  have hcross : eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₁) r)) F *
      eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₂) r)) G =
    eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₂) r)) F *
      eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₁) r)) G := by
    have hfac : eval (upperProf P a r) G' *
        (eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₁) r)) F *
          eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₂) r)) G -
        eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₂) r)) F *
          eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₁) r)) G) = 0 := by
      linear_combination eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₂) r)) G * h1 -
        eval (update (upperProf P a 0) (upSlot 0 r) (lowerZ P id (update a e t₁) r)) G * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG'r)
  exact eval_pairWronskian_eq_zero_of_two_points (hF (upSlot 0 r)) (hG (upSlot 0 r))
    (upperProf P a 0) hzne hcross

/-- **Heterogeneous Direct-Equal Constant-Ratio Lemma:**
If `(F, G)` on `U₀` and `(F', G')` on `U_r` (`r ∈ {2, 3, 4}`) are multiaffine with `G ≠ 0`, `G' ≠ 0`,
`w3Sub 0 ∉ F.vars ∪ G.vars ∪ F'.vars ∪ G'.vars`, `F(U₀) G'(U_r) = F'(U_r) G(U₀)` on an open locus
for all `r ∈ {2, 3, 4}`, and `(∀ j, pairWronskian F G (w3Sub j) = 0) → ∀ j, pairWronskian F' G' (w3Sub j) = 0`,
then `∃ c : K, F = C c * G`. -/
theorem ratio_const_of_equal_upper0_234 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hF' : ∀ v, F'.degreeOf v ≤ 1) (hG' : ∀ v, G'.degreeOf v ≤ 1)
    (hFy0 : w3Sub 0 ∉ F.vars) (hGy0 : w3Sub 0 ∉ G.vars)
    (hF'y0 : w3Sub 0 ∉ F'.vars) (hG'y0 : w3Sub 0 ∉ G'.vars)
    (hGne : G ≠ 0) (hG'ne : G' ≠ 0)
    (hWy_imp : (∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0) →
      ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        eval (upperProf P a 0) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (upperProf P a 0) G) :
    ∃ c : K, F = C c * G := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  -- Step 1: Kill all 4 `y`-Wronskians of `(F, G)` (hence also `(F', G')`).
  have hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0 := by
    intro j; fin_cases j
    · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hFy0, pderiv_eq_zero_of_notMem_vars hGy0]
    · simpa [show upSlot 0 2 = w3Sub 1 by decide] using
        pairWronskian_upSlot0_eq_zero h hF hG hG' hG'ne hF'y0 hG'y0 (r := 2) (by decide)
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 2 (Or.inl rfl))
    · simpa [show upSlot 0 3 = w3Sub 2 by decide] using
        pairWronskian_upSlot0_eq_zero h hF hG hG' hG'ne hF'y0 hG'y0 (r := 3) (by decide)
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 3 (Or.inr (Or.inl rfl)))
    · simpa [show upSlot 0 4 = w3Sub 3 by decide] using
        pairWronskian_upSlot0_eq_zero h hF hG hG' hG'ne hF'y0 hG'y0 (r := 4) (by decide)
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 4 (Or.inr (Or.inr rfl)))
  have hWy' : ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0 := hWy_imp hWy
  -- Step 2: Specialize `y` to a common point `g₀` where BOTH `G` and `G'` are nonzero!
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ (G * G') ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hGne hG'ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ hall g)
  rw [map_mul] at hg₀
  have hg₀G : eval g₀ G ≠ 0 := left_ne_zero_of_mul hg₀
  have hg₀G' : eval g₀ G' ≠ 0 := right_ne_zero_of_mul hg₀
  let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦
      if u = w3Sub 0 then C (g₀ (w3Sub 0))
      else if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3))
      else X u) Q
  let Fy := substY F; let Gy := substY G
  let F'y := substY F'; let G'y := substY G'
  have hsubstY_rel : ∀ (A B : MvPolynomial NonTop4 K),
      (∀ v, A.degreeOf v ≤ 1) → (∀ v, B.degreeOf v ≤ 1) →
      eval g₀ B ≠ 0 → (∀ j : Fin 4, pairWronskian A B (w3Sub j) = 0) →
      substY A * B = substY B * A ∧ substY B ≠ 0 := by
    intro A B hAd hBd hBg0 hWAB
    have hev_s (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
        eval g (substY Q) =
          eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
            (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
      unfold substY; rw [eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
      by_cases h0 : u = w3Sub 0
      · subst h0; simp
      · by_cases h1 : u = w3Sub 1
        · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
        · by_cases h2 : u = w3Sub 2
          · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
          · by_cases h3 : u = w3Sub 3
            · subst h3
              simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                show w3Sub 3 ≠ w3Sub 2 by decide]
            · simp [h0, h1, h2, h3, update_of_ne]
    have hBne : substY B ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, hev_s] at hev
      simpa [update_eq_self] using hev)
    refine ⟨?_, hBne⟩
    let B1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    have hB1 : B1 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs with hu <;> simp [hu])
    have hB2 : B2 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    have hB3 : B3 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := B1 * B2 * B3) (mul_ne_zero (mul_ne_zero hB1 hB2) hB3) fun g hnz ↦ ?_)
    rw [map_mul, map_mul] at hnz
    let g1 := update g (w3Sub 3) (g₀ (w3Sub 3))
    let g2 := update g1 (w3Sub 2) (g₀ (w3Sub 2))
    let g3 := update g2 (w3Sub 1) (g₀ (w3Sub 1))
    have hne1 : eval g1 B ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h1
      convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g1, hu, update_of_ne]
    have hne2 : eval g2 B ≠ 0 := by
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h2
      convert h2 using 3; funext u
      by_cases h2u : u = w3Sub 2
      · subst h2u; simp [g2, g1]
      · by_cases h3u : u = w3Sub 3
        · subst h3u; simp [g2, g1, show w3Sub 3 ≠ w3Sub 2 by decide]
        · simp [g2, g1, h2u, h3u, update_of_ne]
    have hne3 : eval g3 B ≠ 0 := by
      have h3 := right_ne_zero_of_mul hnz; rw [eval_aeval_eq] at h3
      convert h3 using 3; funext u
      by_cases h1u : u = w3Sub 1
      · subst h1u; simp [g3, g2, g1]
      · by_cases h2u : u = w3Sub 2
        · subst h2u; simp [g3, g2, g1, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3u : u = w3Sub 3
          · subst h3u; simp [g3, g2, g1, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [g3, g2, g1, h1u, h2u, h3u, update_of_ne]
    have hc1 := cross_update_of_pairWronskian_zero (hAd (w3Sub 3)) (hBd (w3Sub 3)) (hWAB 3) g (g₀ (w3Sub 3))
    have hc2 := cross_update_of_pairWronskian_zero (hAd (w3Sub 2)) (hBd (w3Sub 2)) (hWAB 2) g1 (g₀ (w3Sub 2))
    have hc3 := cross_update_of_pairWronskian_zero (hAd (w3Sub 1)) (hBd (w3Sub 1)) (hWAB 1) g2 (g₀ (w3Sub 1))
    have hc4 := cross_update_of_pairWronskian_zero (hAd (w3Sub 0)) (hBd (w3Sub 0)) (hWAB 0) g3 (g₀ (w3Sub 0))
    have h12 : eval g2 A * eval g B = eval g2 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g1 B * (eval g2 A * eval g B - eval g2 B * eval g A) = 0 by
        linear_combination eval g B * hc2 + eval g2 B * hc1)).resolve_left hne1)
    have h13 : eval g3 A * eval g B = eval g3 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g2 B * (eval g3 A * eval g B - eval g3 B * eval g A) = 0 by
        linear_combination eval g B * hc3 + eval g3 B * h12)).resolve_left hne2)
    have h14 : eval g (substY A) * eval g B = eval g (substY B) * eval g A := by
      rw [hev_s, hev_s]
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show eval g3 B * (eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A * eval g B -
            eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * eval g A) = 0 by
          linear_combination eval g B * hc4 + eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * h13)).resolve_left hne3)
    rw [map_sub, map_mul, map_mul]; linear_combination h14
  obtain ⟨hFyG_eq, hGy_ne⟩ := hsubstY_rel F G hF hG hg₀G hWy
  obtain ⟨hF'yG'_eq, hG'y_ne⟩ := hsubstY_rel F' G' hF' hG' hg₀G' hWy'
  -- Step 3: Direct-coord equality between `U₀` and `U_r` (`r ∈ {2, 3, 4}`), where EVERY weight ≤ 3
  -- vertex of `U₀.dir` has at least one of bits `2, 3, 4` equal to `false`!
  let dirEmb (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
    else ⟨fun _ ↦ false, by decide⟩
  have hvars_substY (Q : MvPolynomial NonTop4 K) :
      ∀ u ∈ (substY Q).vars, u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
    intro u hu
    have hmv := vars_aeval_sub _ Q hu
    simp only [Finset.mem_biUnion] at hmv
    obtain ⟨w, _, huw⟩ := hmv
    split_ifs at huw with h0 h1 h2 h3
    · simp at huw
    · simp at huw
    · simp at huw
    · simp at huw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw
      subst huw; exact ⟨h0, h1, h2, h3⟩
  have hw_of_substY (Q : MvPolynomial NonTop4 K) (r : Fin 5) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
      Cube.weight (Fin.insertNth r true u.1) < 4 := by
    obtain ⟨h0, h1, h2, h3⟩ := hvars_substY Q u hu
    by_contra hge
    obtain ⟨heq_u, _⟩ := eq_upSlot_of_not_lt r u hge
    have h4 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      rw [heq_u]; exact upSlot_mem_w3Sub r (missCoord (Fin.insertNth r true u.1))
    rcases h4 with h4 | h4 | h4 | h4
    · exact h0 h4
    · exact h1 h4
    · exact h2 h4
    · exact h3 h4
  have hev_dir (Q : MvPolynomial NonTop4 K) (r : Fin 5) (a : InitialData 4 K) :
      eval (upperProf P a r) (substY Q) = eval a (rename (dirEmb r) (substY Q)) := by
    rw [eval_rename]
    refine eval_congr_vars fun u hu ↦ ?_
    have hw := hw_of_substY Q r hu
    simp [upperProf_of_lt P a r u hw, dirEmb, hw]
  have hdir_eq : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      rename (dirEmb 0) Fy * rename (dirEmb r) G'y =
        rename (dirEmb r) F'y * rename (dirEmb 0) Gy := by
    intro r hr
    let Hbad : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        clearedUpperEval P 0 G * clearedUpperEval P r G'
    have hHbad : Hbad ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (clearedUpperEval_ne_zero h 0 hG hGne)) (clearedUpperEval_ne_zero h r hG' hG'ne)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hbad) hHbad fun a ha ↦ ?_)
    rw [map_mul, map_mul, map_mul, map_prod] at ha
    have haG : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        m (Finset.mem_univ m)
    have haG0 : eval (upperProf P a 0) G ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 0 hG a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haG'r : eval (upperProf P a r) G' ≠ 0 := by
      have hcl := right_ne_zero_of_mul ha
      rw [eval_clearedUpperEval r hG' a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hcross := heq a haG haA r hr
    have he1 := congrArg (MvPolynomial.eval (upperProf P a 0)) hFyG_eq
    have he2 := congrArg (MvPolynomial.eval (upperProf P a r)) hF'yG'_eq
    rw [map_mul, map_mul] at he1 he2
    rw [map_sub, map_mul, map_mul, ← hev_dir F 0 a, ← hev_dir G' r a, ← hev_dir F' r a, ← hev_dir G 0 a]
    have hfac : eval (upperProf P a 0) G * eval (upperProf P a r) G' *
        (eval (upperProf P a 0) Fy * eval (upperProf P a r) G'y -
          eval (upperProf P a r) F'y * eval (upperProf P a 0) Gy) = 0 := by
      linear_combination eval (upperProf P a r) G'y * eval (upperProf P a r) G' * he1 -
        eval (upperProf P a 0) Gy * eval (upperProf P a 0) G * he2 +
        eval (upperProf P a 0) Gy * eval (upperProf P a r) G'y * hcross
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haG0 haG'r)
  -- Degree bound for `substY`:
  have hsubstY_deg : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), (substY Q).degreeOf v ≤ Q.degreeOf v := fun Q v ↦
    degreeOf_aeval_constOrX_le _ (fun u ↦ by split_ifs <;> simp) Q v
  -- Every weight < 4 vertex `Fin.insertNth 0 true u.1` has bit 2, 3, or 4 equal to `false`!
  have hbit_false : ∀ u : NonTop4, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) < 4 →
      (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) 2 = false ∨ (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) 3 = false ∨
        (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) 4 = false := by decide
  have hW_all : ∀ u : NonTop4, pairWronskian Fy Gy u = 0 := by
    intro u
    by_cases hu : u ∈ Fy.vars ∨ u ∈ Gy.vars
    · have hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
        rcases hu with hu | hu
        · exact hw_of_substY F 0 hu
        · exact hw_of_substY G 0 hu
      have ⟨r, hr, hfalse⟩ : ∃ r : Fin 5, (r = 2 ∨ r = 3 ∨ r = 4) ∧ (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) r = false := by
        rcases hbit_false u hw with h2 | h3 | h4
        · exact ⟨2, Or.inl rfl, h2⟩
        · exact ⟨3, Or.inr (Or.inl rfl), h3⟩
        · exact ⟨4, Or.inr (Or.inr rfl), h4⟩
      let e : InitialVertex 4 := ⟨Fin.insertNth 0 true u.1, hw⟩
      have he_not_r : ∀ Q : MvPolynomial NonTop4 K, e ∉ (rename (dirEmb r) (substY Q)).vars := by
        intro Q hmem
        obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename (dirEmb r) (substY Q) hmem)
        have hbit : (dirEmb r v).1 r = true := by simp [dirEmb, hw_of_substY Q r hv]
        rw [hve] at hbit; exact Bool.noConfusion (hbit.symm.trans hfalse)
      have he_pre : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), v ∈ (substY Q).vars →
          dirEmb 0 v = e → v = u := by
        intro Q v hv hve
        have hwv := hw_of_substY Q 0 hv
        simp only [dirEmb, hwv, ↓reduceDIte, e, Subtype.mk.injEq] at hve
        exact Subtype.ext (insertNth_bool_injective 0 true hve)
      have hG'yr_ne : rename (dirEmb r) G'y ≠ 0 := by
        intro h0; apply hG'y_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
        let a : InitialData 4 K := fun w ↦
          if hbit : w.1 r = true then
            let v4 : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
            if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
          else 0
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, eval_rename] at hev
        have hfn : ∀ v ∈ G'y.vars, (a ∘ dirEmb r) v = g v := fun v hv ↦ by
          have hwv := hw_of_substY G' r hv
          simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
          have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) r = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true v.1
          have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) = v.1 :=
            funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r true v.1 i
          dsimp only [a]; rw [dif_pos hbit]
          have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) ≠ top4V := by
            rw [hv4]; exact v.2
          rw [dif_neg htop]; exact congrArg g (Subtype.ext hv4)
        rwa [eval_congr_vars hfn] at hev
      have hren_W0 : rename (dirEmb 0) (pairWronskian Fy Gy u) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (dirEmb r) G'y) hG'yr_ne fun a haG'yr ↦ ?_
        have h1 := congrArg (MvPolynomial.eval (update a e 1)) (hdir_eq r hr)
        have h0 := congrArg (MvPolynomial.eval (update a e 0)) (hdir_eq r hr)
        simp only [map_mul] at h1 h0
        have hr_const (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb r) (substY Q)) =
              eval a (rename (dirEmb r) (substY Q)) :=
          eval_congr_vars fun w hw' ↦ update_of_ne (fun heq ↦ by subst heq; exact he_not_r Q hw') t a
        have hr0_upd (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb 0) (substY Q)) =
              eval (update (a ∘ dirEmb 0) u t) (substY Q) := by
          rw [eval_rename]
          refine eval_congr_vars fun v hv ↦ ?_
          by_cases hvu : v = u
          · subst hvu; dsimp only [Function.comp_apply, dirEmb]; rw [dif_pos hw]; simp [e]
          · have hne : dirEmb 0 v ≠ e := fun heq ↦ hvu (he_pre Q v hv heq)
            simp [hvu, update_of_ne hne]
        rw [hr_const F' 1, hr_const G' 1, hr0_upd F 1, hr0_upd G 1] at h1
        rw [hr_const F' 0, hr_const G' 0, hr0_upd F 0, hr0_upd G 0] at h0
        have hcross : eval (update (a ∘ dirEmb 0) u 1) Fy * eval (update (a ∘ dirEmb 0) u 0) Gy =
            eval (update (a ∘ dirEmb 0) u 0) Fy * eval (update (a ∘ dirEmb 0) u 1) Gy := by
          have hfac : eval a (rename (dirEmb r) G'y) *
              (eval (update (a ∘ dirEmb 0) u 1) Fy * eval (update (a ∘ dirEmb 0) u 0) Gy -
                eval (update (a ∘ dirEmb 0) u 0) Fy * eval (update (a ∘ dirEmb 0) u 1) Gy) = 0 := by
            linear_combination eval (update (a ∘ dirEmb 0) u 0) Gy * h1 -
              eval (update (a ∘ dirEmb 0) u 1) Gy * h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG'yr)
        rw [eval_rename]
        exact eval_pairWronskian_eq_zero_of_two_points ((hsubstY_deg F u).trans (hF u))
          ((hsubstY_deg G u).trans (hG u)) (a ∘ dirEmb 0) one_ne_zero hcross
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
      let a : InitialData 4 K := fun w ↦
        if hbit : w.1 0 = true then
          let v4 : Vertex 4 := fun i ↦ w.1 ((0 : Fin 5).succAbove i)
          if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
        else 0
      have hev := congrArg (MvPolynomial.eval a) hren_W0
      rw [map_zero, eval_rename] at hev
      have hfn : ∀ v ∈ (pairWronskian Fy Gy u).vars, (a ∘ dirEmb 0) v = g v := fun v hv ↦ by
        have hvFG : v ∈ Fy.vars ∨ v ∈ Gy.vars := by
          unfold pairWronskian at hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with h1 | h2
            · exact Or.inl (vars_pderiv_sub u Fy h1)
            · exact Or.inr h2
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (vars_pderiv_sub u Gy h2)
        have hwv : Cube.weight (Fin.insertNth 0 true v.1) < 4 := by
          rcases hvFG with h1 | h2
          · exact hw_of_substY F 0 h1
          · exact hw_of_substY G 0 h2
        simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
        have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 true v.1
        have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) ((0 : Fin 5).succAbove i)) = v.1 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) 0 true v.1 i
        dsimp only [a]; rw [dif_pos hbit]
        have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) ((0 : Fin 5).succAbove i)) ≠ top4V := by
          rw [hv4]; exact v.2
        rw [dif_neg htop]; exact congrArg g (Subtype.ext hv4)
      rwa [eval_congr_vars hfn] at hev
    · push Not at hu
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu.1, pderiv_eq_zero_of_notMem_vars hu.2]
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero
    (fun v ↦ (hsubstY_deg F v).trans (hF v)) (fun v ↦ (hsubstY_deg G v).trans (hG v)) hGy_ne hW_all
  refine ⟨c, ?_⟩
  have hmul : Gy * (F - C c * G) = 0 := by rw [mul_sub, ← hFyG_eq, hc]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hGy_ne)

set_option maxHeartbeats 1200000 in
/-- Companion to `ratio_const_of_equal_upper0_234`: given all four `y`-Wronskians of `(F, G)` and
`(F', G')` zero, `F(U₀) G(U₁) = F(U₁) G(U₀)`, and `F(U₀) G'(U_r) = F'(U_r) G(U₀)` for two distinct
`r₁, r₂ ∈ {2, 3, 4}`, we still conclude `∃ c : K, F = C c * G` (since every weight `< 4` vertex
with bit `0 = true` has bit `1`, `r₁`, or `r₂` equal to `false`). -/
theorem ratio_const_of_equal_upper0_1_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hF' : ∀ v, F'.degreeOf v ≤ 1) (hG' : ∀ v, G'.degreeOf v ≤ 1)
    (hGne : G ≠ 0) (hG'ne : G' ≠ 0)
    (hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0)
    (hWy' : ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0)
    {r₁ r₂ : Fin 5} (hr₁ : r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4) (hr₂ : r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4)
    (hrne : r₁ ≠ r₂)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq1 : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) F * eval (upperProf P a 1) G =
        eval (upperProf P a 1) F * eval (upperProf P a 0) G)
    (heq_r : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = r₁ ∨ r = r₂ →
        eval (upperProf P a 0) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (upperProf P a 0) G) :
    ∃ c : K, F = C c * G := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hGG' : G * G' ≠ 0 := mul_ne_zero hGne hG'ne
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ (G * G') ≠ 0 := by
    by_contra hall; push Not at hall
    exact hGG' (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ hall g)
  rw [map_mul] at hg₀
  have hg₀G : eval g₀ G ≠ 0 := left_ne_zero_of_mul hg₀
  have hg₀G' : eval g₀ G' ≠ 0 := right_ne_zero_of_mul hg₀
  let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦
      if u = w3Sub 0 then C (g₀ (w3Sub 0))
      else if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3))
      else X u) Q
  let Fy := substY F; let Gy := substY G
  let F'y := substY F'; let G'y := substY G'
  have hsubstY_rel : ∀ (A B : MvPolynomial NonTop4 K),
      (∀ v, A.degreeOf v ≤ 1) → (∀ v, B.degreeOf v ≤ 1) →
      eval g₀ B ≠ 0 → (∀ j : Fin 4, pairWronskian A B (w3Sub j) = 0) →
      substY A * B = substY B * A ∧ substY B ≠ 0 := by
    intro A B hAd hBd hBg0 hWAB
    have hev_s (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
        eval g (substY Q) =
          eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
            (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
      unfold substY; rw [eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
      by_cases h0 : u = w3Sub 0
      · subst h0; simp
      · by_cases h1 : u = w3Sub 1
        · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
        · by_cases h2 : u = w3Sub 2
          · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
          · by_cases h3 : u = w3Sub 3
            · subst h3
              simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                show w3Sub 3 ≠ w3Sub 2 by decide]
            · simp [h0, h1, h2, h3, update_of_ne]
    have hBne : substY B ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, hev_s] at hev; simpa [update_eq_self] using hev)
    refine ⟨?_, hBne⟩
    let B1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    have hB1 : B1 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs with hu <;> simp [hu])
    have hB2 : B2 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    have hB3 : B3 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := B1 * B2 * B3) (mul_ne_zero (mul_ne_zero hB1 hB2) hB3) fun g hnz ↦ ?_)
    rw [map_mul, map_mul] at hnz
    let g1 := update g (w3Sub 3) (g₀ (w3Sub 3))
    let g2 := update g1 (w3Sub 2) (g₀ (w3Sub 2))
    let g3 := update g2 (w3Sub 1) (g₀ (w3Sub 1))
    have hne1 : eval g1 B ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h1
      convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g1, hu, update_of_ne]
    have hne2 : eval g2 B ≠ 0 := by
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h2
      convert h2 using 3; funext u
      by_cases h2u : u = w3Sub 2
      · subst h2u; simp [g2, g1]
      · by_cases h3u : u = w3Sub 3
        · subst h3u; simp [g2, g1, show w3Sub 3 ≠ w3Sub 2 by decide]
        · simp [g2, g1, h2u, h3u, update_of_ne]
    have hne3 : eval g3 B ≠ 0 := by
      have h3 := right_ne_zero_of_mul hnz; rw [eval_aeval_eq] at h3
      convert h3 using 3; funext u
      by_cases h1u : u = w3Sub 1
      · subst h1u; simp [g3, g2, g1]
      · by_cases h2u : u = w3Sub 2
        · subst h2u; simp [g3, g2, g1, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3u : u = w3Sub 3
          · subst h3u; simp [g3, g2, g1, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [g3, g2, g1, h1u, h2u, h3u, update_of_ne]
    have hc1 := cross_update_of_pairWronskian_zero (hAd (w3Sub 3)) (hBd (w3Sub 3)) (hWAB 3) g (g₀ (w3Sub 3))
    have hc2 := cross_update_of_pairWronskian_zero (hAd (w3Sub 2)) (hBd (w3Sub 2)) (hWAB 2) g1 (g₀ (w3Sub 2))
    have hc3 := cross_update_of_pairWronskian_zero (hAd (w3Sub 1)) (hBd (w3Sub 1)) (hWAB 1) g2 (g₀ (w3Sub 1))
    have hc4 := cross_update_of_pairWronskian_zero (hAd (w3Sub 0)) (hBd (w3Sub 0)) (hWAB 0) g3 (g₀ (w3Sub 0))
    have h12 : eval g2 A * eval g B = eval g2 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g1 B * (eval g2 A * eval g B - eval g2 B * eval g A) = 0 by
        linear_combination eval g B * hc2 + eval g2 B * hc1)).resolve_left hne1)
    have h13 : eval g3 A * eval g B = eval g3 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g2 B * (eval g3 A * eval g B - eval g3 B * eval g A) = 0 by
        linear_combination eval g B * hc3 + eval g3 B * h12)).resolve_left hne2)
    have h14 : eval g (substY A) * eval g B = eval g (substY B) * eval g A := by
      rw [hev_s, hev_s]
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show eval g3 B * (eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A * eval g B -
            eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * eval g A) = 0 by
          linear_combination eval g B * hc4 + eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * h13)).resolve_left hne3)
    rw [map_sub, map_mul, map_mul]; linear_combination h14
  obtain ⟨hFyG_eq, hGy_ne⟩ := hsubstY_rel F G hF hG hg₀G hWy
  obtain ⟨hF'yG'_eq, hG'y_ne⟩ := hsubstY_rel F' G' hF' hG' hg₀G' hWy'
  let dirEmb (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
    else ⟨fun _ ↦ false, by decide⟩
  have hvars_substY (Q : MvPolynomial NonTop4 K) :
      ∀ u ∈ (substY Q).vars, u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
    intro u hu
    have hmv := vars_aeval_sub _ Q hu
    simp only [Finset.mem_biUnion] at hmv
    obtain ⟨w, _, huw⟩ := hmv
    split_ifs at huw with h0 h1 h2 h3
    · simp at huw
    · simp at huw
    · simp at huw
    · simp at huw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw
      subst huw; exact ⟨h0, h1, h2, h3⟩
  have hw_of_substY (Q : MvPolynomial NonTop4 K) (r : Fin 5) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
      Cube.weight (Fin.insertNth r true u.1) < 4 := by
    obtain ⟨h0, h1, h2, h3⟩ := hvars_substY Q u hu
    by_contra hge
    obtain ⟨heq_u, _⟩ := eq_upSlot_of_not_lt r u hge
    have h4 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      rw [heq_u]; exact upSlot_mem_w3Sub r (missCoord (Fin.insertNth r true u.1))
    rcases h4 with h4 | h4 | h4 | h4
    · exact h0 h4
    · exact h1 h4
    · exact h2 h4
    · exact h3 h4
  have hev_dir (Q : MvPolynomial NonTop4 K) (r : Fin 5) (a : InitialData 4 K) :
      eval (upperProf P a r) (substY Q) = eval a (rename (dirEmb r) (substY Q)) := by
    rw [eval_rename]
    refine eval_congr_vars fun u hu ↦ ?_
    have hw := hw_of_substY Q r hu
    simp [upperProf_of_lt P a r u hw, dirEmb, hw]
  have hdir_eq_gen (r : Fin 5) (A B : MvPolynomial NonTop4 K)
      (hBd : ∀ v, B.degreeOf v ≤ 1) (hBne : B ≠ 0) (hrel : substY A * B = substY B * A)
      (hcross_all : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 0) F * eval (upperProf P a r) B =
          eval (upperProf P a r) A * eval (upperProf P a 0) G) :
      rename (dirEmb 0) Fy * rename (dirEmb r) (substY B) =
        rename (dirEmb r) (substY A) * rename (dirEmb 0) Gy := by
    let Hbad : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        clearedUpperEval P 0 G * clearedUpperEval P r B
    have hHbad : Hbad ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (clearedUpperEval_ne_zero h 0 hG hGne)) (clearedUpperEval_ne_zero h r hBd hBne)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hbad) hHbad fun a ha ↦ ?_)
    rw [map_mul, map_mul, map_mul, map_prod] at ha
    have haG : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        m (Finset.mem_univ m)
    have haG0 : eval (upperProf P a 0) G ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 0 hG a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haBr : eval (upperProf P a r) B ≠ 0 := by
      have hcl := right_ne_zero_of_mul ha
      rw [eval_clearedUpperEval r hBd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hcross := hcross_all a haG haA
    have he1 := congrArg (MvPolynomial.eval (upperProf P a 0)) hFyG_eq
    have he2 := congrArg (MvPolynomial.eval (upperProf P a r)) hrel
    rw [map_mul, map_mul] at he1 he2
    rw [map_sub, map_mul, map_mul, ← hev_dir F 0 a, ← hev_dir B r a, ← hev_dir A r a, ← hev_dir G 0 a]
    have hfac : eval (upperProf P a 0) G * eval (upperProf P a r) B *
        (eval (upperProf P a 0) Fy * eval (upperProf P a r) (substY B) -
          eval (upperProf P a r) (substY A) * eval (upperProf P a 0) Gy) = 0 := by
      linear_combination eval (upperProf P a r) (substY B) * eval (upperProf P a r) B * he1 -
        eval (upperProf P a 0) Gy * eval (upperProf P a 0) G * he2 +
        eval (upperProf P a 0) Gy * eval (upperProf P a r) (substY B) * hcross
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haG0 haBr)
  have hsubstY_deg : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), (substY Q).degreeOf v ≤ Q.degreeOf v := fun Q v ↦
    degreeOf_aeval_constOrX_le _ (fun u ↦ by split_ifs <;> simp) Q v
  have hbit_false : ∀ (r₁' r₂' : Fin 5), (r₁' = 2 ∨ r₁' = 3 ∨ r₁' = 4) →
      (r₂' = 2 ∨ r₂' = 3 ∨ r₂' = 4) → r₁' ≠ r₂' →
      ∀ u : NonTop4, Cube.weight (Fin.insertNth 0 true u.1) < 4 →
        (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) 1 = false ∨ (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) r₁' = false ∨
          (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) r₂' = false := by decide
  have hkill_u (u : NonTop4) (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4)
      (r : Fin 5) (hfalse : (Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1) r = false)
      (A B : MvPolynomial NonTop4 K) (hBsy_ne : substY B ≠ 0)
      (hdir : rename (dirEmb 0) Fy * rename (dirEmb r) (substY B) =
        rename (dirEmb r) (substY A) * rename (dirEmb 0) Gy) :
      pairWronskian Fy Gy u = 0 := by
    let e : InitialVertex 4 := ⟨Fin.insertNth 0 true u.1, hw⟩
    have he_not_r : ∀ Q : MvPolynomial NonTop4 K, e ∉ (rename (dirEmb r) (substY Q)).vars := by
      intro Q hmem
      obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename (dirEmb r) (substY Q) hmem)
      have hbit : (dirEmb r v).1 r = true := by simp [dirEmb, hw_of_substY Q r hv]
      rw [hve] at hbit; exact Bool.noConfusion (hbit.symm.trans hfalse)
    have he_pre : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), v ∈ (substY Q).vars →
        dirEmb 0 v = e → v = u := by
      intro Q v hv hve
      have hwv := hw_of_substY Q 0 hv
      simp only [dirEmb, hwv, ↓reduceDIte, e, Subtype.mk.injEq] at hve
      exact Subtype.ext (insertNth_bool_injective 0 true hve)
    have hByr_ne : rename (dirEmb r) (substY B) ≠ 0 := by
      intro h0; apply hBsy_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
      let a : InitialData 4 K := fun w ↦
        if hbit : w.1 r = true then
          let v4 : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
          if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
        else 0
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename] at hev
      have hfn : ∀ v ∈ (substY B).vars, (a ∘ dirEmb r) v = g v := fun v hv ↦ by
        have hwv := hw_of_substY B r hv
        simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
        have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) r = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true v.1
        have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) = v.1 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r true v.1 i
        dsimp only [a]; rw [dif_pos hbit]
        have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) ≠ top4V := by
          rw [hv4]; exact v.2
        rw [dif_neg htop]; exact congrArg g (Subtype.ext hv4)
      rwa [eval_congr_vars hfn] at hev
    have hren_W0 : rename (dirEmb 0) (pairWronskian Fy Gy u) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := rename (dirEmb r) (substY B)) hByr_ne fun a haByr ↦ ?_
      have h1 := congrArg (MvPolynomial.eval (update a e 1)) hdir
      have h0 := congrArg (MvPolynomial.eval (update a e 0)) hdir
      simp only [map_mul] at h1 h0
      have hr_const (Q : MvPolynomial NonTop4 K) (t : K) :
          eval (update a e t) (rename (dirEmb r) (substY Q)) =
            eval a (rename (dirEmb r) (substY Q)) :=
        eval_congr_vars fun w hw' ↦ update_of_ne (fun heq ↦ by subst heq; exact he_not_r Q hw') t a
      have hr0_upd (Q : MvPolynomial NonTop4 K) (t : K) :
          eval (update a e t) (rename (dirEmb 0) (substY Q)) =
            eval (update (a ∘ dirEmb 0) u t) (substY Q) := by
        rw [eval_rename]
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hvu : v = u
        · subst hvu; dsimp only [Function.comp_apply, dirEmb]; rw [dif_pos hw]; simp [e]
        · have hne : dirEmb 0 v ≠ e := fun heq ↦ hvu (he_pre Q v hv heq)
          simp [hvu, update_of_ne hne]
      rw [hr_const A 1, hr_const B 1, hr0_upd F 1, hr0_upd G 1] at h1
      rw [hr_const A 0, hr_const B 0, hr0_upd F 0, hr0_upd G 0] at h0
      have hcross : eval (update (a ∘ dirEmb 0) u 1) Fy * eval (update (a ∘ dirEmb 0) u 0) Gy =
          eval (update (a ∘ dirEmb 0) u 0) Fy * eval (update (a ∘ dirEmb 0) u 1) Gy := by
        have hfac : eval a (rename (dirEmb r) (substY B)) *
            (eval (update (a ∘ dirEmb 0) u 1) Fy * eval (update (a ∘ dirEmb 0) u 0) Gy -
              eval (update (a ∘ dirEmb 0) u 0) Fy * eval (update (a ∘ dirEmb 0) u 1) Gy) = 0 := by
          linear_combination eval (update (a ∘ dirEmb 0) u 0) Gy * h1 -
            eval (update (a ∘ dirEmb 0) u 1) Gy * h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haByr)
      rw [eval_rename]
      exact eval_pairWronskian_eq_zero_of_two_points ((hsubstY_deg F u).trans (hF u))
        ((hsubstY_deg G u).trans (hG u)) (a ∘ dirEmb 0) one_ne_zero hcross
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
    let a : InitialData 4 K := fun w ↦
      if hbit : w.1 0 = true then
        let v4 : Vertex 4 := fun i ↦ w.1 ((0 : Fin 5).succAbove i)
        if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
      else 0
    have hev := congrArg (MvPolynomial.eval a) hren_W0
    rw [map_zero, eval_rename] at hev
    have hfn : ∀ v ∈ (pairWronskian Fy Gy u).vars, (a ∘ dirEmb 0) v = g v := fun v hv ↦ by
      have hvFG : v ∈ Fy.vars ∨ v ∈ Gy.vars := by
        unfold pairWronskian at hv
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with h1 | h2
          · exact Or.inl (vars_pderiv_sub u Fy h1)
          · exact Or.inr h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (vars_pderiv_sub u Gy h2)
      have hwv : Cube.weight (Fin.insertNth 0 true v.1) < 4 := by
        rcases hvFG with h1 | h2
        · exact hw_of_substY F 0 h1
        · exact hw_of_substY G 0 h2
      simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
      have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 true v.1
      have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) ((0 : Fin 5).succAbove i)) = v.1 :=
        funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) 0 true v.1 i
      dsimp only [a]; rw [dif_pos hbit]
      have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) ((0 : Fin 5).succAbove i)) ≠ top4V := by
        rw [hv4]; exact v.2
      rw [dif_neg htop]; exact congrArg g (Subtype.ext hv4)
    rwa [eval_congr_vars hfn] at hev
  have hW_all : ∀ u : NonTop4, pairWronskian Fy Gy u = 0 := by
    intro u
    by_cases hu : u ∈ Fy.vars ∨ u ∈ Gy.vars
    · have hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
        rcases hu with hu | hu
        · exact hw_of_substY F 0 hu
        · exact hw_of_substY G 0 hu
      rcases hbit_false r₁ r₂ hr₁ hr₂ hrne u hw with h1 | h2 | h3
      · exact hkill_u u hw 1 h1 F G hGy_ne (hdir_eq_gen 1 F G hG hGne hFyG_eq heq1)
      · exact hkill_u u hw r₁ h2 F' G' hG'y_ne
          (hdir_eq_gen r₁ F' G' hG' hG'ne hF'yG'_eq fun a haG haA ↦ heq_r a haG haA r₁ (Or.inl rfl))
      · exact hkill_u u hw r₂ h3 F' G' hG'y_ne
          (hdir_eq_gen r₂ F' G' hG' hG'ne hF'yG'_eq fun a haG haA ↦ heq_r a haG haA r₂ (Or.inr rfl))
    · push Not at hu
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu.1, pderiv_eq_zero_of_notMem_vars hu.2]
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero
    (fun v ↦ (hsubstY_deg F v).trans (hF v)) (fun v ↦ (hsubstY_deg G v).trans (hG v)) hGy_ne hW_all
  refine ⟨c, ?_⟩
  have hmul : Gy * (F - C c * G) = 0 := by rw [mul_sub, ← hFyG_eq, hc]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hGy_ne)

/-! ## 2. Diagonal scaling and diagonal Möbius normalization `diagMobius` -/

set_option maxHeartbeats 1600000 in
/-- Simultaneous nonzero scalar multiplication `x_v ↦ s * x_v` on all 16 vertices. -/
def commonScale (s : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  AffineCubeConjugacy.substitute (fun _ ↦ s) (fun _ ↦ 0) P

theorem eval_commonScale (s : K) (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (commonScale s P) = eval (fun v ↦ s * x v) P := by
  rw [commonScale, AffineCubeConjugacy.eval_substitute]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun v ↦ by simp)

theorem allDegCandidate_commonScale {s : K} (hs : s ≠ 0) {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : AllDegCandidate (commonScale s P) := by
  refine allDegCandidate_of_face_affine h (fun _ ↦ s) (fun _ ↦ 0) (fun _ ↦ hs)
    (fun _ ↦ s) (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ hs) (fun _ _ ↦ one_ne_zero) ?_
  intro i b f
  simp only [one_mul, polyFn, AffineCubeConjugacy.eval_substitute, add_zero]

theorem eval_topABSub_commonScale [Infinite K] {s : K} {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (f : NonTop4 → K) :
    eval f (topASub (commonScale s P)) = s * eval (fun v ↦ s * f v) (topASub P) ∧
    eval f (topBSub (commonScale s P)) = eval (fun v ↦ s * f v) (topBSub P) := by
  have hQMA : IsMultiAffine (commonScale s P) := fun v ↦ by
    by_cases hs : s = 0
    · subst hs
      have h0 : ∀ Q : MvPolynomial (Vertex 4) K, commonScale (0 : K) Q = C (eval 0 Q) := fun Q ↦ by
        unfold commonScale AffineCubeConjugacy.substitute
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p w ih => simp [ih]
      rw [h0 P, degreeOf_C]; exact Nat.zero_le 1
    · rw [commonScale, degreeOf_substitute_eq_allDeg (fun _ ↦ s) (fun _ ↦ 0) (fun _ ↦ hs)]
      exact hMA v
  have hB : eval f (topBSub (commonScale s P)) = eval (fun v ↦ s * f v) (topBSub P) := by
    rw [topBSub, eval_restrictNonTop, eval_commonScale, topBSub, eval_restrictNonTop]
    refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  refine ⟨?_, hB⟩
  have hlin1 := congrArg (MvPolynomial.eval (extTop4 f 1)) (eq_X_mul_pderiv_add_evalZeroVar (hQMA top4V))
  have hlinP := congrArg (MvPolynomial.eval (extTop4 (fun v ↦ s * f v) s)) (eq_X_mul_pderiv_add_evalZeroVar (hMA top4V))
  have hev_eq : eval (extTop4 f 1) (commonScale s P) = eval (extTop4 (fun v ↦ s * f v) s) P := by
    rw [eval_commonScale]
    refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  simp only [map_add, map_mul, eval_X] at hlin1 hlinP
  have h1t : extTop4 f 1 top4V = 1 := by simp [extTop4]
  have hst : extTop4 (fun v ↦ s * f v) s top4V = s := by simp [extTop4]
  rw [h1t, one_mul] at hlin1; rw [hst] at hlinP
  have hA1 : eval (extTop4 f 1) (pderiv top4V (commonScale s P)) = eval f (topASub (commonScale s P)) := by
    rw [topASub, eval_restrictNonTop]
    exact eval_congr_vars fun v hv ↦ by
      have hne : v ≠ top4V := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQMA top4V) (he ▸ hv)
      simp [extTop4, hne]
  have hB1 : eval (extTop4 f 1) (evalZeroVar top4V (commonScale s P)) = eval f (topBSub (commonScale s P)) := by
    rw [eval_evalZeroVar, topBSub, eval_restrictNonTop]
    refine congrArg (fun g ↦ MvPolynomial.eval g (commonScale s P)) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  have hAP : eval (extTop4 (fun v ↦ s * f v) s) (pderiv top4V P) = eval (fun v ↦ s * f v) (topASub P) := by
    rw [topASub, eval_restrictNonTop]
    exact eval_congr_vars fun v hv ↦ by
      have hne : v ≠ top4V := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V) (he ▸ hv)
      simp [extTop4, hne]
  have hBP : eval (extTop4 (fun v ↦ s * f v) s) (evalZeroVar top4V P) = eval (fun v ↦ s * f v) (topBSub P) := by
    rw [eval_evalZeroVar, topBSub, eval_restrictNonTop]
    refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  rw [hA1, hB1] at hlin1; rw [hAP, hBP] at hlinP
  linear_combination -hlin1 + hev_eq + hlinP - hB

/-- Diagonal Möbius transformation `x_v ↦ c' * y_v / (y_v - 1)` (cleared of denominators):
fixes `0`, sends `∞ ↦ c'`, preserves `AllDegCandidate`, `A|_{S₁} ≠ 0`, `B|_{S₁} = 0`,
and maps `B|_{y₀ = 0} = -c' A|_{y₀ = 0}` to `A|_{y₀ = 0} = 0 ∧ B|_{y₀ = 0} ≠ 0`. -/
def diagMobius (c' : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  commonTranslate (-1) (invertPoly (commonScale c' (commonTranslate c' P)))

theorem allDegCandidate_diagMobius [Infinite K] {c' : K} (hc' : c' ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    AllDegCandidate (diagMobius c' P) :=
  allDegCandidate_commonTranslate (-1)
    (allDegCandidate_invertPoly (allDegCandidate_commonScale hc' (allDegCandidate_commonTranslate c' h)))

theorem eval_diagMobius {c' : K} (hc' : c' ≠ 0) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {y : Vertex 4 → K} (hy : ∀ v : Vertex 4, y v ≠ 1) :
    eval y (diagMobius c' P) =
      (∏ v : Vertex 4, (y v - 1)) * eval (fun v ↦ c' * y v / (y v - 1)) P := by
  have hTMA : IsMultiAffine (commonScale c' (commonTranslate c' P)) := fun v ↦ by
    rw [commonScale, degreeOf_substitute_eq_allDeg (fun _ ↦ c') (fun _ ↦ 0) (fun _ ↦ hc'),
      commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c') (fun _ ↦ one_ne_zero)]
    exact hMA v
  have hsub_ne : ∀ v : Vertex 4, y v + (-1 : K) ≠ 0 := fun v h0 ↦ hy v (by linear_combination h0)
  unfold diagMobius
  rw [commonTranslate, AffineCubeConjugacy.eval_substitute]
  have h1 : (fun v : Vertex 4 ↦ 1 * y v + -1) = fun v ↦ y v + (-1) := funext fun v ↦ by ring
  rw [h1, eval_invertPoly hTMA _ hsub_ne, eval_commonScale, commonTranslate,
    AffineCubeConjugacy.eval_substitute]
  have hp : (∏ v : Vertex 4, (y v + -1)) = ∏ v : Vertex 4, (y v - 1) :=
    Finset.prod_congr rfl fun v _ ↦ by ring
  rw [hp]
  congr 1
  refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
  have hne : y v - 1 ≠ 0 := sub_ne_zero.mpr (hy v)
  have hne' : y v + -1 ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
  field_simp [hne, hne']
  ring

/-- Top `A, B` evaluation of `diagMobius c' P` on `y : NonTop4 → K` avoiding `1`:
`A_Q(y) = (∏ (y_v - 1)) * (c' * A_P(φ(y)) + B_P(φ(y)))`,
`B_Q(y) = -(∏ (y_v - 1)) * B_P(φ(y))`, where `φ(z) = c' z / (z - 1)`. -/
theorem eval_topABSub_diagMobius [Infinite K] {c' : K} (hc' : c' ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {y : NonTop4 → K} (hy : ∀ v : NonTop4, y v ≠ 1) :
    eval y (topASub (diagMobius c' P)) =
      (∏ v : NonTop4, (y v - 1)) *
        (c' * eval (fun v ↦ c' * y v / (y v - 1)) (topASub P) +
          eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P)) ∧
    eval y (topBSub (diagMobius c' P)) =
      -(∏ v : NonTop4, (y v - 1)) * eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P) := by
  have hQMA : IsMultiAffine (diagMobius c' P) := fun v ↦ by
    unfold diagMobius
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ one_ne_zero)]
    exact isMultiAffine_invertPoly _ v
  have hlinQ (t : K) : eval (extTop4 y t) (diagMobius c' P) =
      eval y (topBSub (diagMobius c' P)) + t * eval y (topASub (diagMobius c' P)) := by
    have h1 := eval_update_linear (hQMA top4V) (extTop4 y 0) t
    have hupd : update (extTop4 y 0) top4V t = extTop4 y t := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp [extTop4, hv, update_of_ne hv]
    rw [hupd] at h1
    have h0 : eval (extTop4 y 0) (evalZeroVar top4V (diagMobius c' P)) =
        eval y (topBSub (diagMobius c' P)) := by
      rw [eval_evalZeroVar, topBSub, eval_restrictNonTop]
      refine congrArg (fun g ↦ MvPolynomial.eval g (diagMobius c' P)) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp [extTop4, hv, update_of_ne hv]
    have hA : eval (extTop4 y 0) (pderiv top4V (diagMobius c' P)) =
        eval y (topASub (diagMobius c' P)) := by
      rw [topASub, eval_restrictNonTop]
    rw [h0, hA] at h1; exact h1
  have hlinP (f : NonTop4 → K) (t : K) : eval (extTop4 f t) P =
      eval f (topBSub P) + t * eval f (topASub P) := by
    have h1 := eval_update_linear (hMA top4V) (extTop4 f 0) t
    have hupd : update (extTop4 f 0) top4V t = extTop4 f t := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp [extTop4, hv, update_of_ne hv]
    rw [hupd] at h1
    have h0 : eval (extTop4 f 0) (evalZeroVar top4V P) = eval f (topBSub P) := by
      rw [eval_evalZeroVar, topBSub, eval_restrictNonTop]
      refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp [extTop4, hv, update_of_ne hv]
    have hA : eval (extTop4 f 0) (pderiv top4V P) = eval f (topASub P) := by
      rw [topASub, eval_restrictNonTop]
    rw [h0, hA] at h1; exact h1
  have hprod_split (t : K) :
      (∏ v : Vertex 4, (extTop4 y t v - 1)) = (t - 1) * ∏ v : NonTop4, (y v - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
    have htop : extTop4 y t top4V - 1 = t - 1 := by simp [extTop4]
    rw [htop]; congr 1
  have hfn_t (t : K) :
      (fun v : Vertex 4 ↦ c' * extTop4 y t v / (extTop4 y t v - 1)) =
        extTop4 (fun v : NonTop4 ↦ c' * y v / (y v - 1)) (c' * t / (t - 1)) := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  -- Evaluate at `t = 0` (`≠ 1`) and `t = 2` (or use `lin_coeffs_eq_zero_outside` for `t ≠ 1` so char 2 works!!):
  have heq_t : ∀ t : K, (Polynomial.X - Polynomial.C (1 : K)).eval t ≠ 0 →
      (eval y (topBSub (diagMobius c' P)) + (∏ v : NonTop4, (y v - 1)) * eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P)) +
      (eval y (topASub (diagMobius c' P)) - (∏ v : NonTop4, (y v - 1)) *
        (c' * eval (fun v ↦ c' * y v / (y v - 1)) (topASub P) +
          eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P))) * t = 0 := by
    intro t ht
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht1 : t ≠ 1 := sub_ne_zero.mp ht
    have hyt : ∀ v : Vertex 4, extTop4 y t v ≠ 1 := fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simpa [extTop4] using ht1
      · simpa [extTop4, hv] using hy ⟨v, hv⟩
    have h1 := eval_diagMobius hc' hMA hyt
    rw [hlinQ t, hprod_split t, hfn_t t, hlinP] at h1
    have hmul : (t - 1) * (c' * t / (t - 1)) = c' * t := mul_div_cancel₀ _ ht
    have h1' : eval y (topBSub (diagMobius c' P)) + t * eval y (topASub (diagMobius c' P)) =
        (∏ v : NonTop4, (y v - 1)) * ((t - 1) * eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P) +
          c' * t * eval (fun v ↦ c' * y v / (y v - 1)) (topASub P)) := by
      calc eval y (topBSub (diagMobius c' P)) + t * eval y (topASub (diagMobius c' P))
          = (t - 1) * (∏ v : NonTop4, (y v - 1)) *
              (eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P) +
                c' * t / (t - 1) * eval (fun v ↦ c' * y v / (y v - 1)) (topASub P)) := h1
        _ = (∏ v : NonTop4, (y v - 1)) * ((t - 1) * eval (fun v ↦ c' * y v / (y v - 1)) (topBSub P) +
              ((t - 1) * (c' * t / (t - 1))) * eval (fun v ↦ c' * y v / (y v - 1)) (topASub P)) := by ring
        _ = _ := by rw [hmul]
    linear_combination h1'
  obtain ⟨hB0, hA0⟩ := lin_coeffs_eq_zero_outside _ _ (Polynomial.X - Polynomial.C 1)
    (Polynomial.X_sub_C_ne_zero 1) heq_t
  exact ⟨sub_eq_zero.mp hA0, by linear_combination hB0⟩

end BranchIIaTools

/-! ## 3. Complete Kill of Branch `(II'a)` (`A|_{y₀=0} = 0 ∧ B|_{y₀=0} ≠ 0`, and `c' ∈ K \ {0}`) -/

section BranchIIaKill

variable {K : Type*} [Field K]

/-- Convenience names for `w₂₃, w₁₃, w₁₂` on `NonTop4`. -/
private def w13Sub : NonTop4 := w2Sub 1 3 (by decide)
private def w12Sub : NonTop4 := w2Sub 1 2 (by decide)

/-- Helper for `s1K = swapW ∘ s1Collapse4` without large local context. -/
private theorem s1K_eq_swapW_s1Collapse4_aux
    (w_keep w_a w_b : NonTop4)
    (hwk : w_keep = w12Sub ∨ w_keep = w13Sub ∨ w_keep = w23Sub)
    (hwa : w_a = w12Sub ∨ w_a = w13Sub ∨ w_a = w23Sub)
    (hwb : w_b = w12Sub ∨ w_b = w13Sub ∨ w_b = w23Sub)
    (h1 : w_a ≠ w_keep) (h2 : w_b ≠ w_keep) (h3 : w_a ≠ w_b) (u : NonTop4) :
    (if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 1
      else if u = w_a ∨ u = w_b then w_keep else u) =
    (if s1Collapse4 u = w12Sub then w_keep else if s1Collapse4 u = w_keep then w12Sub else s1Collapse4 u) := by
  rcases hwk with hwk | hwk | hwk <;> rcases hwa with hwa | hwa | hwa <;> rcases hwb with hwb | hwb | hwb <;>
    simp only [hwk, hwa, hwb] at h1 h2 h3 ⊢ <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (clear * - u; revert u; decide)

private abbrev pA1 (P : MvPolynomial (Vertex 4) K) := pderiv (w3Sub 0) (topASub P)
private abbrev pB1 (P : MvPolynomial (Vertex 4) K) := pderiv (w3Sub 0) (topBSub P)
private abbrev pG (P : MvPolynomial (Vertex 4) K) := evalZeroVar (w3Sub 0) (topBSub P)
private abbrev pL01Good (P : MvPolynomial (Vertex 4) K) : MvPolynomial (InitialVertex 4) K :=
  rename (lowerInitSub 0) (pA1 P) * rename (lowerInitSub 1) (pA1 P) *
    rename (lowerInitSub 0) (pG P) * rename (lowerInitSub 1) (pG P)
private abbrev pD (P : MvPolynomial (Vertex 4) K) (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
  clearedUpperEval P r (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) * rename (lowerInitSub 1) (pA1 P) -
    clearedUpperEval P r (pderiv w23Sub (pderiv (w3Sub 1) (pA1 P))) * rename (lowerInitSub 1) (pG P)

set_option maxHeartbeats 1200000 in
private theorem branchIIa_t_expand [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) :
    ∀ (a : InitialData 4 K), eval a (pL01Good P) ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        let c₀ := -eval (a ∘ lowerInitSub 0) (pG P) / eval (a ∘ lowerInitSub 0) (pA1 P)
        let c₁ := -eval (a ∘ lowerInitSub 1) (pG P) / eval (a ∘ lowerInitSub 1) (pA1 P)
        (eval (upperProf P a 0) (pB1 P) * eval (upperProf P a r) (evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P))) =
          eval (upperProf P a 0) (pA1 P) * eval (upperProf P a r) (evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)))) ∧
        (evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0 → evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0 →
          eval (upperProf P a 0) (pB1 P) * (c₀ * (eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) +
              c₁ * eval (upperProf P a r) (pderiv w23Sub (pderiv (w3Sub 1) (pA1 P))))) =
          eval (upperProf P a 0) (pA1 P) * (c₀ * eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) +
              c₀ * c₁ * eval (upperProf P a r) (pderiv w23Sub (pderiv (w3Sub 1) (pB1 P))) +
              c₁ * eval (upperProf P a r) (evalZeroVar w23Sub (pderiv (w3Sub 1) (pG P))))) ∧
        (pderiv (w3Sub 1) (pA1 P) = 0 → pderiv (w3Sub 1) (pB1 P) = 0 →
          evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) = 0 →
          evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P)) = 0 →
          evalZeroVar w23Sub (pderiv (w3Sub 1) (pG P)) = 0 →
          eval (upperProf P a 0) (pB1 P) * (c₀ * eval (upperProf P a r) (pderiv w23Sub (evalZeroVar (w3Sub 1) (pA1 P)))) =
          eval (upperProf P a 0) (pA1 P) * (c₀ * eval (upperProf P a r) (pderiv w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) +
              eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pG P))) +
              c₁ * eval (upperProf P a r) (pderiv w23Sub (pderiv (w3Sub 1) (pG P))))) := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  intro a haL haA234 r hr
  rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
  have haA1_0 : eval (a ∘ lowerInitSub 0) A₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
  have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
  have haG_0 : eval (a ∘ lowerInitSub 0) G ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul haL)
  have haG_1 : eval (a ∘ lowerInitSub 1) G ≠ 0 := right_ne_zero_of_mul haL
  let c₀ : K := -eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁
  let d₀ : K := -eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₁
  let c₁ : K := -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁
  let d₁ : K := -eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₁
  have hc₀ : c₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_0) haA1_0
  have hc₁ : c₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_1) haA1_1
  -- For any `t ≠ 0`, compute `lowerA4 m` and `lowerZ m` at `update a e_t t`:
  have hL01_upd (m : Fin 5) (heq_m : e_t = lowerInitSub m (w3Sub 0)) (t : K) :
      (update a e_t t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) (w3Sub 0) t := by
    funext u; by_cases hu : u = w3Sub 0
    · subst hu; simp [heq_m]
    · have hne : lowerInitSub m u ≠ e_t := by rw [heq_m]; exact fun h' ↦ hu (lowerInitSub_injective m h')
      simp [hu, update_of_ne hne]
  have hAm_t (t : K) (ht : t ≠ 0) : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
    · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL01_upd 0 he_t_L0 t, hA_eq, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₁_y0]
      exact mul_ne_zero ht haA1_0
    · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL01_upd 1 he_t_L1 t, hA_eq, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₁_y0]
      exact mul_ne_zero ht haA1_1
    · have hc : eval (update a e_t t) (lowerA4 (polyFn P) 2) = eval a (lowerA4 (polyFn P) 2) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
          (comp_update_lowerInitSub_of_edgeY5 (a := 0) (b := 1) (m := 2) (by decide) (by decide) (by decide) a t)
      rw [hc]; exact haA234 2 (by decide) (by decide)
    · have hc : eval (update a e_t t) (lowerA4 (polyFn P) 3) = eval a (lowerA4 (polyFn P) 3) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
          (comp_update_lowerInitSub_of_edgeY5 (a := 0) (b := 1) (m := 3) (by decide) (by decide) (by decide) a t)
      rw [hc]; exact haA234 3 (by decide) (by decide)
    · have hc : eval (update a e_t t) (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
          (comp_update_lowerInitSub_of_edgeY5 (a := 0) (b := 1) (m := 4) (by decide) (by decide) (by decide) a t)
      rw [hc]; exact haA234 4 (by decide) (by decide)
  have hZ0_t (t : K) (ht : t ≠ 0) : lowerZ P id (update a e_t t) 0 = (c₀ + d₀ * t) / t := by
    rw [lowerZ_id_eq hMA, hL01_upd 0 he_t_L0 t, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self,
      eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0, eval_update_of_notMem hG_y0]
    dsimp only [c₀, d₀]; field_simp [ht, haA1_0]; ring
  have hZ1_t (t : K) (ht : t ≠ 0) : lowerZ P id (update a e_t t) 1 = (c₁ + d₁ * t) / t := by
    rw [lowerZ_id_eq hMA, hL01_upd 1 he_t_L1 t, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self,
      eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0, eval_update_of_notMem hG_y0]
    dsimp only [c₁, d₁]; field_simp [ht, haA1_1]; ring
  -- `U₀` evaluation at `update a e_t t`: `y₀ = Z₁(t)`, all other coordinates fixed!
  have hU0_t (t : K) (ht : t ≠ 0) :
      t * eval (upperProf P (update a e_t t) 0) (topASub P) = (c₁ + d₁ * t) * eval (upperProf P a 0) A₁ ∧
      t * eval (upperProf P (update a e_t t) 0) (topBSub P) =
        (c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G := by
    have hU0_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
        eval (upperProf P (update a e_t t) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
        have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
          simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
          exact Bool.noConfusion h1
        exact update_of_ne hne t a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
        set m := missCoord (Fin.insertNth 0 true u.1)
        have hm1 : m ≠ 1 := fun hm1' ↦ hQy0 (by
          have hup1 : upSlot 0 1 = w3Sub 0 := by decide
          rw [← hup1, ← hm1', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hne_m hm1)
    have hy0_U0 : upperProf P (update a e_t t) 0 (w3Sub 0) = (c₁ + d₁ * t) / t := by
      rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot P _ (by decide), hZ1_t t ht]
    constructor
    · rw [hA_eq, map_mul, eval_X, hy0_U0, hU0_indep A₁ hA₁_y0]; field_simp [ht]
    · rw [hB_eq, map_add, map_mul, eval_X, hy0_U0, hU0_indep B₁ hB₁_y0, hU0_indep G hG_y0]
      field_simp [ht]
  -- `U_r` (`r ∈ {2, 3, 4}`) evaluation at `update a e_t t`:
  -- `w₂₃ = t`, `y₀ = (c₀ + d₀ t)/t`, `y₁ = (c₁ + d₁ t)/t`, all other 12 coordinates fixed!
  have hUr_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
      (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23Sub ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
      have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
        obtain ⟨hw23, h23⟩ := he_t_U234 r hr
        have hu23 : u = w23Sub := Subtype.ext (insertNth_bool_injective r true
          (congrArg Subtype.val (heq.trans h23.symm)))
        exact hQw23 (hu23 ▸ hu)
      exact update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
      set m := missCoord (Fin.insertNth r true u.1)
      have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
        have hup0 : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl | rfl <;> decide
        rw [← hup0, ← hm0', ← heq_u]; exact hu)
      have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by
        have hup1 : upSlot r 1 = w3Sub 1 := by rcases hr with rfl | rfl | rfl <;> decide
        rw [← hup1, ← hm1', ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hm1)
  have hUr_y0 (t : K) (ht : t ≠ 0) : upperProf P (update a e_t t) r (w3Sub 0) = (c₀ + d₀ * t) / t := by
    have hup0 : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl | rfl <;> decide
    have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
    rw [← hup0, upperProf_upSlot P _ hr0, hZ0_t t ht]
  have hUr_y1 (t : K) (ht : t ≠ 0) : upperProf P (update a e_t t) r (w3Sub 1) = (c₁ + d₁ * t) / t := by
    have hup1 : upSlot r 1 = w3Sub 1 := by rcases hr with rfl | rfl | rfl <;> decide
    have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
    rw [← hup1, upperProf_upSlot P _ hr1, hZ1_t t ht]
  have hUr_w23 (t : K) : upperProf P (update a e_t t) r w23Sub = t := by
    obtain ⟨hw23, h23⟩ := he_t_U234 r hr
    rw [upperProf_of_lt P _ r w23Sub hw23, h23, update_self]
  -- Expand any `Q` (with `y₀ ∉ Q.vars`, multiaffine) at `upperProf P (update a e_t t) r` in `(y₁, w₂₃)`:
  have hUr_expand_Q (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars)
      (t : K) (ht : t ≠ 0) :
      t * eval (upperProf P (update a e_t t) r) Q =
        t * (eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) Q)) +
              t * eval (upperProf P a r) (pderiv w23Sub (evalZeroVar (w3Sub 1) Q))) +
        (c₁ + d₁ * t) * (eval (upperProf P a r) (evalZeroVar w23Sub (pderiv (w3Sub 1) Q)) +
              t * eval (upperProf P a r) (pderiv w23Sub (pderiv (w3Sub 1) Q))) := by
    have hQ0d : (evalZeroVar (w3Sub 1) Q).degreeOf w23Sub ≤ 1 := (degreeOf_evalZeroVar_le _ _ _).trans (hQd w23Sub)
    have hQ1d : (pderiv (w3Sub 1) Q).degreeOf w23Sub ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hQd w23Sub)
    have hsplit : Q = X (w3Sub 1) * (X w23Sub * pderiv w23Sub (pderiv (w3Sub 1) Q) +
        evalZeroVar w23Sub (pderiv (w3Sub 1) Q)) +
      (X w23Sub * pderiv w23Sub (evalZeroVar (w3Sub 1) Q) +
        evalZeroVar w23Sub (evalZeroVar (w3Sub 1) Q)) := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))]
      rw [← eq_X_mul_pderiv_add_evalZeroVar hQ1d, ← eq_X_mul_pderiv_add_evalZeroVar hQ0d]
    conv_lhs => rw [hsplit]
    simp only [map_add, map_mul, eval_X, hUr_y1 t ht, hUr_w23 t]
    rw [hUr_indep _ (hnot_y0_pd _ _ (hnot_y0_pd _ _ hQy0))
          (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (vars_pderiv_sub _ _ hv))
          (notMem_vars_pderiv_of_degreeOf_le_one hQ1d) t,
        hUr_indep _ (hnot_y0_ez _ _ (hnot_y0_pd _ _ hQy0))
          (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (by
            have hsub := vars_aeval_sub _ _ hv
            simp only [Finset.mem_biUnion] at hsub
            obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
            · simp at hvw
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
          (notMem_vars_evalZeroVar w23Sub _) t,
        hUr_indep _ (hnot_y0_pd _ _ (hnot_y0_ez _ _ hQy0))
          (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (vars_pderiv_sub _ _ hv))
          (notMem_vars_pderiv_of_degreeOf_le_one hQ0d) t,
        hUr_indep _ (hnot_y0_ez _ _ (hnot_y0_ez _ _ hQy0))
          (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (by
            have hsub := vars_aeval_sub _ _ hv
            simp only [Finset.mem_biUnion] at hsub
            obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
            · simp at hvw
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
          (notMem_vars_evalZeroVar w23Sub _) t]
    field_simp [ht]; ring
  -- Now combine `cross_upperProf h (update a e_t t) 0 r` multiplied by `t^3`:
  have hpoly_t : ∀ t : K, (Polynomial.X : Polynomial K).eval t ≠ 0 →
      let Au0 := (c₁ + d₁ * t) * eval (upperProf P a 0) A₁
      let Bu0 := (c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G
      let A1r := t * (eval (upperProf P a r) A₁₀_0 + t * eval (upperProf P a r) A₁₀_1) +
        (c₁ + d₁ * t) * (eval (upperProf P a r) A₁₁_0 + t * eval (upperProf P a r) A₁₁_1)
      let B1r := t * (eval (upperProf P a r) B₁₀_0 + t * eval (upperProf P a r) B₁₀_1) +
        (c₁ + d₁ * t) * (eval (upperProf P a r) B₁₁_0 + t * eval (upperProf P a r) B₁₁_1)
      let Gr := t * (eval (upperProf P a r) G₀_0 + t * eval (upperProf P a r) G₀_1) +
        (c₁ + d₁ * t) * (eval (upperProf P a r) G₁_0 + t * eval (upperProf P a r) G₁_1)
      Bu0 * ((c₀ + d₀ * t) * A1r) - Au0 * ((c₀ + d₀ * t) * B1r + t * Gr) = 0 := by
    intro t ht
    simp only [Polynomial.eval_X] at ht
    have hcr := cross_upperProf h (update a e_t t) 0 r (hAm_t t ht)
    obtain ⟨hAU0, hBU0⟩ := hU0_t t ht
    have hA1r := hUr_expand_Q A₁ hA₁_deg hA₁_y0 t ht
    have hB1r := hUr_expand_Q B₁ hB₁_deg hB₁_y0 t ht
    have hGr := hUr_expand_Q G hG_deg hG_y0 t ht
    have hAr : t ^ 2 * eval (upperProf P (update a e_t t) r) (topASub P) =
        (c₀ + d₀ * t) * (t * eval (upperProf P (update a e_t t) r) A₁) := by
      rw [hA_eq, map_mul, eval_X, hUr_y0 t ht]; field_simp [ht]
    have hBr : t ^ 2 * eval (upperProf P (update a e_t t) r) (topBSub P) =
        (c₀ + d₀ * t) * (t * eval (upperProf P (update a e_t t) r) B₁) +
          t * (t * eval (upperProf P (update a e_t t) r) G) := by
      rw [hB_eq, map_add, map_mul, eval_X, hUr_y0 t ht]; field_simp [ht]
    rw [hA1r] at hAr; rw [hB1r, hGr] at hBr
    dsimp only
    rw [← hAU0, ← hBU0, ← hAr, ← hBr]
    linear_combination t ^ 3 * hcr
  -- Extract coefficients of `t⁰`, `t¹`, `t²` from the cleared polynomial in `t`:
  let p_t : Polynomial K :=
    let Au0 := (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁)
    let Bu0 := (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 0) G)
    let A1r := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₀_1)) +
      (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₁_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₁_1))
    let B1r := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₀_1)) +
      (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₁_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₁_1))
    let Gr := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_1)) +
      (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) G₁_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₁_1))
    Bu0 * ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) * A1r) -
      Au0 * ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) * B1r + Polynomial.X * Gr)
  have hp_zero : p_t = 0 := poly_eq_zero_of_eval_zero_outside p_t Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
    simp only [p_t, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hpoly_t t ht
  refine ⟨?_, ?_, ?_⟩
  · -- `t⁰` coefficient:
    have h0 := congrArg (fun q : Polynomial K ↦ q.eval 0) hp_zero
    simp only [p_t, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul,
      add_zero, zero_add] at h0
    have hfac : c₀ * c₁ ^ 2 * (eval (upperProf P a 0) B₁ * eval (upperProf P a r) A₁₁_0 -
        eval (upperProf P a 0) A₁ * eval (upperProf P a r) B₁₁_0) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₀ (pow_ne_zero 2 hc₁)))
  · -- `t¹` coefficient when `A₁₁⁰ = 0 ∧ B₁₁⁰ = 0`:
    intro hA110 hB110
    have h1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hp_zero
    simp only [p_t, hA110, hB110, map_zero, zero_add, Polynomial.coeff_sub, Polynomial.coeff_zero] at h1
    -- Easier: evaluate `hp_zero` divided by `X` at `0`! Since `A₁₁⁰ = B₁₁⁰ = 0`, `X` divides `A1r` and `B1r`!
    have hp1 : ∀ t : K, (Polynomial.X : Polynomial K).eval t ≠ 0 →
        ((c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G) *
          ((c₀ + d₀ * t) * (eval (upperProf P a r) A₁₀_0 + t * eval (upperProf P a r) A₁₀_1 +
            (c₁ + d₁ * t) * eval (upperProf P a r) A₁₁_1)) -
        ((c₁ + d₁ * t) * eval (upperProf P a 0) A₁) *
          ((c₀ + d₀ * t) * (eval (upperProf P a r) B₁₀_0 + t * eval (upperProf P a r) B₁₀_1 +
            (c₁ + d₁ * t) * eval (upperProf P a r) B₁₁_1) +
           (t * (eval (upperProf P a r) G₀_0 + t * eval (upperProf P a r) G₀_1) +
            (c₁ + d₁ * t) * (eval (upperProf P a r) G₁_0 + t * eval (upperProf P a r) G₁_1))) = 0 := by
      intro t ht
      have hpt := hpoly_t t ht
      simp only [Polynomial.eval_X] at ht
      simp only [hA110, hB110, map_zero, zero_add] at hpt
      have hfac : t * (((c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G) *
          ((c₀ + d₀ * t) * (eval (upperProf P a r) A₁₀_0 + t * eval (upperProf P a r) A₁₀_1 +
            (c₁ + d₁ * t) * eval (upperProf P a r) A₁₁_1)) -
        ((c₁ + d₁ * t) * eval (upperProf P a 0) A₁) *
          ((c₀ + d₀ * t) * (eval (upperProf P a r) B₁₀_0 + t * eval (upperProf P a r) B₁₀_1 +
            (c₁ + d₁ * t) * eval (upperProf P a r) B₁₁_1) +
           (t * (eval (upperProf P a r) G₀_0 + t * eval (upperProf P a r) G₀_1) +
            (c₁ + d₁ * t) * (eval (upperProf P a r) G₁_0 + t * eval (upperProf P a r) G₁_1)))) = 0 := by
        linear_combination hpt
      exact (mul_eq_zero.mp hfac).resolve_left ht
    let p₁ : Polynomial K :=
      ((Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 0) G)) *
      ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₀_1) +
          (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₁_1))) -
      ((Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁)) *
      ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₀_1) +
          (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₁_1)) +
       (Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_1)) +
        (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) *
          (Polynomial.C (MvPolynomial.eval (upperProf P a r) G₁_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₁_1))))
    have hp1_zero : p₁ = 0 := poly_eq_zero_of_eval_zero_outside p₁ Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
      simp only [p₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hp1 t ht
    have h0 := congrArg (fun q : Polynomial K ↦ q.eval 0) hp1_zero
    simp only [p₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul,
      add_zero, zero_add] at h0
    have hfac : c₁ * (eval (upperProf P a 0) B₁ * (c₀ * (eval (upperProf P a r) A₁₀_0 + c₁ * eval (upperProf P a r) A₁₁_1)) -
        eval (upperProf P a 0) A₁ * (c₀ * eval (upperProf P a r) B₁₀_0 +
          c₀ * c₁ * eval (upperProf P a r) B₁₁_1 + c₁ * eval (upperProf P a r) G₁_0)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc₁)
  · -- `t²` coefficient when `A₁₁ = B₁₁ = A₁₀⁰ = B₁₀⁰ = G₁⁰ = 0`:
    intro hA11 hB11 hA100 hB100 hG10
    have hA110 : A₁₁_0 = 0 := by simp [A₁₁_0, hA11]
    have hA111 : A₁₁_1 = 0 := by simp [A₁₁_1, hA11]
    have hB110 : B₁₁_0 = 0 := by simp [B₁₁_0, hB11]
    have hB111 : B₁₁_1 = 0 := by simp [B₁₁_1, hB11]
    have hp2 : ∀ t : K, (Polynomial.X : Polynomial K).eval t ≠ 0 →
        ((c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G) *
          ((c₀ + d₀ * t) * eval (upperProf P a r) A₁₀_1) -
        ((c₁ + d₁ * t) * eval (upperProf P a 0) A₁) *
          ((c₀ + d₀ * t) * eval (upperProf P a r) B₁₀_1 +
            (eval (upperProf P a r) G₀_0 + t * eval (upperProf P a r) G₀_1) +
            (c₁ + d₁ * t) * eval (upperProf P a r) G₁_1) = 0 := by
      intro t ht
      have hpt := hpoly_t t ht
      simp only [Polynomial.eval_X] at ht
      rw [hA110, hA111, hB110, hB111, hA100, hB100, hG10] at hpt
      simp only [map_zero, mul_zero, zero_add, add_zero] at hpt
      have hfac : t ^ 2 * (((c₁ + d₁ * t) * eval (upperProf P a 0) B₁ + t * eval (upperProf P a 0) G) *
          ((c₀ + d₀ * t) * eval (upperProf P a r) A₁₀_1) -
        ((c₁ + d₁ * t) * eval (upperProf P a 0) A₁) *
          ((c₀ + d₀ * t) * eval (upperProf P a r) B₁₀_1 +
            (eval (upperProf P a r) G₀_0 + t * eval (upperProf P a r) G₀_1) +
            (c₁ + d₁ * t) * eval (upperProf P a r) G₁_1)) = 0 := by
        linear_combination hpt
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ht)
    let p₂ : Polynomial K :=
      ((Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 0) G)) *
      ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁₀_1)) -
      ((Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁)) *
      ((Polynomial.C c₀ + Polynomial.C d₀ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a r) B₁₀_1) +
        (Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₀_1)) +
        (Polynomial.C c₁ + Polynomial.C d₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a r) G₁_1))
    have hp2_zero : p₂ = 0 := poly_eq_zero_of_eval_zero_outside p₂ Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
      simp only [p₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hp2 t ht
    have h0 := congrArg (fun q : Polynomial K ↦ q.eval 0) hp2_zero
    simp only [p₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul,
      add_zero, zero_add] at h0
    have hfac : c₁ * (eval (upperProf P a 0) B₁ * (c₀ * eval (upperProf P a r) A₁₀_1) -
        eval (upperProf P a 0) A₁ * (c₀ * eval (upperProf P a r) B₁₀_1 +
          eval (upperProf P a r) G₀_0 + c₁ * eval (upperProf P a r) G₁_1)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc₁)

set_option maxHeartbeats 1200000 in
private theorem branchIIa_U01 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) :
    ∀ (b : InitialData 4 K), eval b (pL01Good P) ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval b (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P b 0) (pB1 P) * eval (upperProf P b 1) (pA1 P) =
        eval (upperProf P b 0) (pA1 P) * eval (upperProf P b 1) (pB1 P) := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  intro b hbL hbA234
  rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hbL
  have hbA1_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbL))
  have hbA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbL))
  have hbG_0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbL)
  have hbG_1 := right_ne_zero_of_mul hbL
  let bc₀ := -eval (b ∘ lowerInitSub 0) G / eval (b ∘ lowerInitSub 0) A₁
  let bd₀ := -eval (b ∘ lowerInitSub 0) B₁ / eval (b ∘ lowerInitSub 0) A₁
  let bc₁ := -eval (b ∘ lowerInitSub 1) G / eval (b ∘ lowerInitSub 1) A₁
  let bd₁ := -eval (b ∘ lowerInitSub 1) B₁ / eval (b ∘ lowerInitSub 1) A₁
  have hbc₀ : bc₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hbG_0) hbA1_0
  have hbc₁ : bc₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hbG_1) hbA1_1
  have h01_t : ∀ t : K, (Polynomial.X : Polynomial K).eval t ≠ 0 →
      ((bc₁ + bd₁ * t) * eval (upperProf P b 0) B₁ + t * eval (upperProf P b 0) G) *
        ((bc₀ + bd₀ * t) * eval (upperProf P b 1) A₁) -
      ((bc₀ + bd₀ * t) * eval (upperProf P b 1) B₁ + t * eval (upperProf P b 1) G) *
        ((bc₁ + bd₁ * t) * eval (upperProf P b 0) A₁) = 0 := by
    intro t ht; simp only [Polynomial.eval_X] at ht
    have hLb (m : Fin 5) (heq_m : e_t = lowerInitSub m (w3Sub 0)) :
        (update b e_t t ∘ lowerInitSub m) = update (b ∘ lowerInitSub m) (w3Sub 0) t := by
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; simp [heq_m]
      · have hne : lowerInitSub m u ≠ e_t := by rw [heq_m]; exact fun h' ↦ hu (lowerInitSub_injective m h')
        simp [hu, update_of_ne hne]
    have hAmb : ∀ m : Fin 5, eval (update b e_t t) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hLb 0 he_t_L0, hA_eq, map_mul, eval_X, update_self]
        have h1 : eval (update (b ∘ lowerInitSub 0) (w3Sub 0) t) A₁ = eval (b ∘ lowerInitSub 0) A₁ :=
          eval_update_of_notMem (hA₁_y0) _ t
        rw [h1]; exact mul_ne_zero ht hbA1_0
      · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hLb 1 he_t_L1, hA_eq, map_mul, eval_X, update_self]
        have h1 : eval (update (b ∘ lowerInitSub 1) (w3Sub 0) t) A₁ = eval (b ∘ lowerInitSub 1) A₁ :=
          eval_update_of_notMem (hA₁_y0) _ t
        rw [h1]; exact mul_ne_zero ht hbA1_1
      all_goals
        rw [lowerA4_eq_rename_topASub hMA, eval_rename,
          comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) b t,
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
        exact hbA234 _ (by decide) (by decide)
    have hcr := cross_upperProf h (update b e_t t) 0 1 hAmb
    have hZ0b : lowerZ P id (update b e_t t) 0 = (bc₀ + bd₀ * t) / t := by
      rw [lowerZ_id_eq hMA, hLb 0 he_t_L0, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
      rw [eval_update_of_notMem (hA₁_y0) _ t,
          eval_update_of_notMem (hB₁_y0) _ t,
          eval_update_of_notMem (hG_y0) _ t]
      dsimp only [bc₀, bd₀]; field_simp [ht, hbA1_0]; ring
    have hZ1b : lowerZ P id (update b e_t t) 1 = (bc₁ + bd₁ * t) / t := by
      rw [lowerZ_id_eq hMA, hLb 1 he_t_L1, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
      rw [eval_update_of_notMem (hA₁_y0) _ t,
          eval_update_of_notMem (hB₁_y0) _ t,
          eval_update_of_notMem (hG_y0) _ t]
      dsimp only [bc₁, bd₁]; field_simp [ht, hbA1_1]; ring
    have hind (r : Fin 5) (hr01 : r = 0 ∨ r = 1) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
        eval (upperProf P (update b e_t t) r) Q = eval (upperProf P b r) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
        have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
          simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
          rcases hr01 with rfl | rfl <;> simp at h1
        exact update_of_ne hne t b
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
        set m := missCoord (Fin.insertNth r true u.1)
        have hm01 : m ≠ 0 ∧ m ≠ 1 := by
          rcases hr01 with rfl | rfl
          · refine ⟨hne_m, fun hm1 ↦ hQy0 ?_⟩
            have hup1 : upSlot 0 1 = w3Sub 0 := by decide
            rw [← hup1, ← hm1, ← heq_u]; exact hu
          · refine ⟨fun hm0 ↦ hQy0 ?_, hne_m⟩
            have hup0 : upSlot 1 0 = w3Sub 0 := by decide
            rw [← hup0, ← hm0, ← heq_u]; exact hu
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id b m e_t t (edgeY5_not_in_lower (by decide) hm01.1 hm01.2)
    have hAU0 : t * eval (upperProf P (update b e_t t) 0) (topASub P) = (bc₁ + bd₁ * t) * eval (upperProf P b 0) A₁ := by
      rw [hA_eq, map_mul, eval_X, show w3Sub 0 = upSlot 0 1 by decide,
        upperProf_upSlot P _ (by decide), hZ1b, hind 0 (Or.inl rfl) A₁ hA₁_y0]; field_simp [ht]
    have hBU0 : t * eval (upperProf P (update b e_t t) 0) (topBSub P) =
        (bc₁ + bd₁ * t) * eval (upperProf P b 0) B₁ + t * eval (upperProf P b 0) G := by
      rw [hB_eq, map_add, map_mul, eval_X, show w3Sub 0 = upSlot 0 1 by decide,
        upperProf_upSlot P _ (by decide), hZ1b, hind 0 (Or.inl rfl) B₁ hB₁_y0, hind 0 (Or.inl rfl) G hG_y0]
      field_simp [ht]
    have hAU1 : t * eval (upperProf P (update b e_t t) 1) (topASub P) = (bc₀ + bd₀ * t) * eval (upperProf P b 1) A₁ := by
      rw [hA_eq, map_mul, eval_X, show w3Sub 0 = upSlot 1 0 by decide,
        upperProf_upSlot P _ (by decide), hZ0b, hind 1 (Or.inr rfl) A₁ hA₁_y0]; field_simp [ht]
    have hBU1 : t * eval (upperProf P (update b e_t t) 1) (topBSub P) =
        (bc₀ + bd₀ * t) * eval (upperProf P b 1) B₁ + t * eval (upperProf P b 1) G := by
      rw [hB_eq, map_add, map_mul, eval_X, show w3Sub 0 = upSlot 1 0 by decide,
        upperProf_upSlot P _ (by decide), hZ0b, hind 1 (Or.inr rfl) B₁ hB₁_y0, hind 1 (Or.inr rfl) G hG_y0]
      field_simp [ht]
    rw [← hAU0, ← hBU0, ← hAU1, ← hBU1]; linear_combination t ^ 2 * hcr
  let p01 : Polynomial K :=
    ((Polynomial.C bc₁ + Polynomial.C bd₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 0) B₁) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 0) G)) *
    ((Polynomial.C bc₀ + Polynomial.C bd₀ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 1) A₁)) -
    ((Polynomial.C bc₀ + Polynomial.C bd₀ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 1) B₁) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 1) G)) *
    ((Polynomial.C bc₁ + Polynomial.C bd₁ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 0) A₁))
  have hp01 := poly_eq_zero_of_eval_zero_outside p01 Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
    simp only [p01, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination h01_t t ht
  have h0 := congrArg (fun r : Polynomial K ↦ r.eval 0) hp01
  simp only [p01, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul, add_zero, zero_add] at h0
  have hfac : bc₀ * bc₁ * (eval (upperProf P b 0) B₁ * eval (upperProf P b 1) A₁ -
      eval (upperProf P b 0) A₁ * eval (upperProf P b 1) B₁) = 0 := by linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbc₀ hbc₁))

private theorem branchIIa_Wy_transfer [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) :
    (∀ j : Fin 4, pairWronskian (pB1 P) (pA1 P) (w3Sub j) = 0) →
      (∀ j : Fin 4, pairWronskian (evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P))) (evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P))) (w3Sub j) = 0) ∧
      (∀ j : Fin 4, pairWronskian (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) (w3Sub j) = 0) ∧
      (evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0 → evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0 →
        ∀ j : Fin 4, pairWronskian (pderiv w23Sub (pderiv (w3Sub 1) (pB1 P))) (pderiv w23Sub (pderiv (w3Sub 1) (pA1 P))) (w3Sub j) = 0) ∧
      (pderiv (w3Sub 1) (pB1 P) * evalZeroVar (w3Sub 1) (pA1 P) = pderiv (w3Sub 1) (pA1 P) * evalZeroVar (w3Sub 1) (pB1 P)) := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  intro hW
  have h1 : B₁₁ * A₁ = A₁₁ * B₁ := by
    have hw := hW 1; rw [pairWronskian] at hw; linear_combination hw
  have h10 : B₁₁ * A₁₀ = A₁₁ * B₁₀ := by
    have h2 := congrArg (evalZeroVar (w3Sub 1)) h1
    have hez_pd (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf (w3Sub 1) ≤ 1) :
        evalZeroVar (w3Sub 1) (pderiv (w3Sub 1) Q) = pderiv (w3Sub 1) Q := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar]
      have heq := eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one hQd) g 0
      rw [heq, sub_self]
    rw [map_mul, map_mul, hez_pd B₁ (hB₁_deg (w3Sub 1)), hez_pd A₁ (hA₁_deg (w3Sub 1))] at h2
    exact h2
  have h0_rel : B₁₀ * A₁ = A₁₀ * B₁ := by
    have hA1s := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1))
    have hB1s := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
    calc B₁₀ * A₁ = B₁₀ * (X (w3Sub 1) * A₁₁ + A₁₀) := by rw [← hA1s]
      _ = X (w3Sub 1) * (A₁₁ * B₁₀) + B₁₀ * A₁₀ := by ring
      _ = X (w3Sub 1) * (B₁₁ * A₁₀) + B₁₀ * A₁₀ := by rw [h10]
      _ = A₁₀ * (X (w3Sub 1) * B₁₁ + B₁₀) := by ring
      _ = A₁₀ * B₁ := by rw [← hB1s]
  have hprop_W (F' G' : MvPolynomial NonTop4 K) (hrel : F' * A₁ = G' * B₁) (j : Fin 4) :
      pairWronskian F' G' (w3Sub j) = 0 := by
    have hpd := congrArg (pderiv (w3Sub j)) hrel
    simp only [Derivation.leibniz, smul_eq_mul] at hpd
    have hwj := hW j; rw [pairWronskian] at hwj
    have hmul' : A₁ * (A₁ * pairWronskian F' G' (w3Sub j)) = 0 := by
      rw [pairWronskian]
      have h1' : pderiv (w3Sub j) F' * A₁ + F' * pderiv (w3Sub j) A₁ =
          pderiv (w3Sub j) G' * B₁ + G' * pderiv (w3Sub j) B₁ := by linear_combination hpd
      linear_combination (A₁ * G') * h1' + (G' * G') * hwj -
        (G' * pderiv (w3Sub j) A₁ + A₁ * pderiv (w3Sub j) G') * hrel
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hA₁_ne)).resolve_left hA₁_ne
  have hW11 : ∀ j : Fin 4, pairWronskian B₁₁ A₁₁ (w3Sub j) = 0 := fun j ↦ hprop_W B₁₁ A₁₁ h1 j
  have hW10 : ∀ j : Fin 4, pairWronskian B₁₀ A₁₀ (w3Sub j) = 0 := fun j ↦ hprop_W B₁₀ A₁₀ h0_rel j
  have hne_w23 : ∀ j : Fin 4, w23Sub ≠ w3Sub j := by decide
  have hez_W (F' G' : MvPolynomial NonTop4 K) (hF'd : ∀ v, F'.degreeOf v ≤ 1) (hG'd : ∀ v, G'.degreeOf v ≤ 1)
      (hWF' : ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0) (j : Fin 4) :
      pairWronskian (evalZeroVar w23Sub F') (evalZeroVar w23Sub G') (w3Sub j) = 0 := by
    have h2 := congrArg (evalZeroVar w23Sub) (hWF' j)
    rw [pairWronskian, map_sub, map_mul, map_mul, map_zero,
      evalZeroVar_pderiv (hne_w23 j) (hF'd (w3Sub j)),
      evalZeroVar_pderiv (hne_w23 j) (hG'd (w3Sub j))] at h2
    exact h2
  refine ⟨hez_W B₁₁ A₁₁ hB₁₁_deg hA₁₁_deg hW11, hez_W B₁₀ A₁₀ hB₁₀_deg hA₁₀_deg hW10, ?_, h10⟩
  intro hA00 hB00 j
  have hFs : B₁₁ = X w23Sub * B₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub); change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h; rwa [hB00, add_zero] at h
  have hGs : A₁₁ = X w23Sub * A₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub); change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h; rwa [hA00, add_zero] at h
  have hwj := hW11 j
  rw [pairWronskian, hFs, hGs] at hwj
  have hpX : pderiv (w3Sub j) (X w23Sub : MvPolynomial NonTop4 K) = 0 := pderiv_X_of_ne (hne_w23 j)
  simp only [Derivation.leibniz, smul_eq_mul, hpX, zero_mul, add_zero, zero_add] at hwj
  have hfac : (X w23Sub : MvPolynomial NonTop4 K) ^ 2 * pairWronskian B₁₁_1 A₁₁_1 (w3Sub j) = 0 := by
    rw [pairWronskian]; linear_combination hwj
  exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (X_ne_zero w23Sub))

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B1_G10_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)
    (hB110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0)
    (hA10 : evalZeroVar (w3Sub 1) (pA1 P) ≠ 0) :
    evalZeroVar w23Sub (pderiv (w3Sub 1) (pG P)) = 0 := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have ht_expand := branchIIa_t_expand h hA0 hGne
  have hU01 := branchIIa_U01 h hA0 hGne
  have hA11_eq : A₁₁ = X w23Sub * A₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub); change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h; rwa [hA110, add_zero] at h
  have hB11_eq : B₁₁ = X w23Sub * B₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub); change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h; rwa [hB110, add_zero] at h
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
  have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
  have hw_U1_w23 : Cube.weight (Fin.insertNth (1 : Fin 5) true w23Sub.1) < 4 := by decide
  have he_s_U1 : (⟨Fin.insertNth (1 : Fin 5) true w23Sub.1, hw_U1_w23⟩ : InitialVertex 4) = e_s := Subtype.ext (by dsimp only; decide)
  have hA10_L0_ne : rename (lowerInitSub 0) A₁₀ ≠ 0 := fun h0 ↦
    hA10 (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
  let Hopen_s : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 2) A₁ * rename (lowerInitSub 2) G *
      rename (lowerInitSub 0) A₁₀ *
      evalZeroVar e_s (lowerA4 (polyFn P) 0) *
      clearedUpperEval P 2 (topASub P)
  -- Wait: `evalZeroVar e_s (lowerA4 0)` equals `rename (lowerInitSub 0) (X (w3Sub 0) * A₁₀)` which is nonzero!
  have hL0_s0_ne : evalZeroVar e_s (lowerA4 (polyFn P) 0) ≠ 0 := by
    intro h0
    apply hA10_L0_ne
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (X (lowerInitSub 0 (w3Sub 0)) : MvPolynomial (InitialVertex 4) K))
      (X_ne_zero _) fun a ha ↦ ?_
    rw [eval_X] at ha
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_evalZeroVar, lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at hev
    have hfn : (update a e_s 0 ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) 0 := by
      funext u; by_cases hu : u = w3Sub 1
      · subst hu; simp [he_s_L0]
      · have hne : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ hu (lowerInitSub_injective 0 h')
        simp [hu, update_of_ne hne]
    rw [hfn, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
      show eval (update (a ∘ lowerInitSub 0) (w3Sub 1) 0) A₁ = eval (a ∘ lowerInitSub 0) A₁₀ by
        rw [← eval_evalZeroVar]] at hev
    rw [eval_rename]
    exact (mul_eq_zero.mp hev).resolve_left ha
  -- Prove `G₁⁰ = 0` by `s = a₁₃₄ = edgeY5 0 2 → 0`!
  by_cases hG0 : G₀ ≠ 0
  · -- `G₀ ≠ 0`: at `e_s = 0`, `L₀` has `A(L₀)|_{e_s=0} ≠ 0` and `B(L₀)|_{e_s=0} ≠ 0`,
    -- `L₂` has `Z₂(s) = (c₂ + d₂ s)/s`, `U₂` is finite with `A(U₂(0)) ≠ 0`, while
    -- `s * A(U₁(s))|_{s=0} = 0` and `s * B(U₁(s))|_{s=0} = c₂ * G₁⁰(U₁)`!
    have hG0_L0_ne : rename (lowerInitSub 0) G₀ ≠ 0 := fun h0 ↦
      hG0 (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    have hB0_s0_ne : evalZeroVar e_s (lowerB4 (polyFn P) 0) ≠ 0 := by
      intro h0; apply hG0_L0_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_
      have hev := congrArg (MvPolynomial.eval (update a e_t 0)) h0
      rw [map_zero, eval_evalZeroVar, lowerB4_eq_rename_topBSub hMA, eval_rename, hB_eq, map_add, map_mul] at hev
      have hfn : (update (update a e_t 0) e_s 0 ∘ lowerInitSub 0) =
          update (update (a ∘ lowerInitSub 0) (w3Sub 0) 0) (w3Sub 1) 0 := by
        funext u; by_cases h1 : u = w3Sub 1
        · subst h1; simp [he_s_L0]
        · by_cases h0' : u = w3Sub 0
          · subst h0'
            have hne : lowerInitSub 0 (w3Sub 0) ≠ e_s := by decide
            simp [he_t_L0, update_of_ne hne, show w3Sub 0 ≠ w3Sub 1 by decide]
          · have hne1 : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ h1 (lowerInitSub_injective 0 h')
            have hne0 : lowerInitSub 0 u ≠ e_t := by rw [he_t_L0]; exact fun h' ↦ h0' (lowerInitSub_injective 0 h')
            simp [h1, h0', update_of_ne hne1, update_of_ne hne0]
      rw [hfn, eval_X, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self, zero_mul, zero_add] at hev
      have hG0ev : eval (update (update (a ∘ lowerInitSub 0) (w3Sub 0) 0) (w3Sub 1) 0) G =
          eval (a ∘ lowerInitSub 0) G₀ := by
        rw [← eval_evalZeroVar (w3Sub 1)]
        exact eval_update_of_notMem (hnot_y0_ez G (w3Sub 1) hG_y0) _ 0
      rw [hG0ev] at hev; rwa [eval_rename]
    let Hbad_s : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 2) A₁ * rename (lowerInitSub 2) G *
        evalZeroVar e_s (lowerA4 (polyFn P) 0) * evalZeroVar e_s (lowerB4 (polyFn P) 0) *
        clearedUpperEval P 2 A₁
    have hHbad_s : Hbad_s ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 2) (hG_L_ne 2)) hL0_s0_ne) hB0_s0_ne)
        (clearedUpperEval_ne_zero h 2 hA₁_deg hA₁_ne)
    refine eq_zero_of_eval_upperProf_zero h 1 G₁_0 Hbad_s hHbad_s fun a haH haA ↦ ?_
    rw [map_mul, map_mul, map_mul, map_mul, eval_rename, eval_rename] at haH
    have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
    have haG_2 : eval (a ∘ lowerInitSub 2) G ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
    have haA0_s0 : eval (update a e_s 0) (lowerA4 (polyFn P) 0) ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
      rwa [eval_evalZeroVar] at this
    have haB0_s0 : eval (update a e_s 0) (lowerB4 (polyFn P) 0) ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul haH)
      rwa [eval_evalZeroVar] at this
    have haA1_U2 : eval (upperProf P a 2) A₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haH
      rw [eval_clearedUpperEval 2 hA₁_deg a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let c₂ : K := -eval (a ∘ lowerInitSub 2) G / eval (a ∘ lowerInitSub 2) A₁
    let d₂ : K := -eval (a ∘ lowerInitSub 2) B₁ / eval (a ∘ lowerInitSub 2) A₁
    have hc₂ : c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_2) haA1_2
    -- Linear expansion of `lowerA4 0`, `lowerB4 0` in `e_s = lowerInitSub 0 (w3Sub 1)`:
    have hL0_upd (s : K) : (update a e_s s ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
      funext u; by_cases hu : u = w3Sub 1
      · subst hu; simp [he_s_L0]
      · have hne : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ hu (lowerInitSub_injective 0 h')
        simp [hu, update_of_ne hne]
    have hL2_upd (s : K) : (update a e_s s ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; simp [he_s_L2]
      · have hne : lowerInitSub 2 u ≠ e_s := by rw [he_s_L2]; exact fun h' ↦ hu (lowerInitSub_injective 2 h')
        simp [hu, update_of_ne hne]
    let aA0_0 : K := eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 1) (topASub P))
    let aA0_1 : K := eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 1) (topASub P))
    let aB0_0 : K := eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 1) (topBSub P))
    let aB0_1 : K := eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 1) (topBSub P))
    have hL0A_s (s : K) : eval (update a e_s s) (lowerA4 (polyFn P) 0) = aA0_0 + s * aA0_1 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL0_upd s]
      exact eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 1)) (a ∘ lowerInitSub 0) s
    have hL0B_s (s : K) : eval (update a e_s s) (lowerB4 (polyFn P) 0) = aB0_0 + s * aB0_1 := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hL0_upd s]
      exact eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 1)) (a ∘ lowerInitSub 0) s
    have haA0_0_ne : aA0_0 ≠ 0 := by simpa [hL0A_s 0] using haA0_s0
    have haB0_0_ne : aB0_0 ≠ 0 := by simpa [hL0B_s 0] using haB0_s0
    have hZ2_s (s : K) (hs : s ≠ 0) : lowerZ P id (update a e_s s) 2 = (c₂ + d₂ * s) / s := by
      rw [lowerZ_id_eq hMA, hL2_upd s, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
      have h1 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (a ∘ lowerInitSub 2) A₁ :=
        eval_update_of_notMem (hA₁_y0) _ s
      have h2 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) B₁ = eval (a ∘ lowerInitSub 2) B₁ :=
        eval_update_of_notMem (hB₁_y0) _ s
      have h3 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) G = eval (a ∘ lowerInitSub 2) G :=
        eval_update_of_notMem (hG_y0) _ s
      rw [h1, h2, h3]; dsimp only [c₂, d₂]; field_simp [hs, haA1_2]; ring
    -- `U₂` depends on `s` ONLY via `y₀ = Z₀(s) = -(aB0_0 + s aB0_1) / (aA0_0 + s aA0_1)`!
    have hU2_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
      · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
        have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
          simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1
          exact Bool.noConfusion h1
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
        set m := missCoord (Fin.insertNth 2 true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
          have hup0 : upSlot 2 0 = w3Sub 0 := by decide
          rw [← hup0, ← hm0', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
    -- `U₁` has `w₂₃ = s`, `y₀ = Z₀(s)`, `y₁ = (c₂ + d₂ s)/s`, and all other 12 vars fixed!
    have hU1_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
        (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23Sub ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
      · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
        have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have hu23 : u = w23Sub := Subtype.ext (insertNth_bool_injective 1 true
            (congrArg Subtype.val (heq.trans he_s_U1.symm)))
          exact hQw23 (hu23 ▸ hu)
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
        set m := missCoord (Fin.insertNth 1 true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
          have hup0 : upSlot 1 0 = w3Sub 0 := by decide
          rw [← hup0, ← hm0', ← heq_u]; exact hu)
        have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
          have hup2 : upSlot 1 2 = w3Sub 1 := by decide
          rw [← hup2, ← hm2', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hm2)
    have hU1_expand_Q (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
        (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) (hs : s ≠ 0) :
        s * eval (upperProf P (update a e_s s) 1) Q =
          s * (eval (upperProf P a 1) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) Q)) +
                s * eval (upperProf P a 1) (pderiv w23Sub (evalZeroVar (w3Sub 1) Q))) +
          (c₂ + d₂ * s) * (eval (upperProf P a 1) (evalZeroVar w23Sub (pderiv (w3Sub 1) Q)) +
                s * eval (upperProf P a 1) (pderiv w23Sub (pderiv (w3Sub 1) Q))) := by
      have hQ0d : (evalZeroVar (w3Sub 1) Q).degreeOf w23Sub ≤ 1 := (degreeOf_evalZeroVar_le _ _ _).trans (hQd w23Sub)
      have hQ1d : (pderiv (w3Sub 1) Q).degreeOf w23Sub ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hQd w23Sub)
      have hsplit : Q = X (w3Sub 1) * (X w23Sub * pderiv w23Sub (pderiv (w3Sub 1) Q) +
          evalZeroVar w23Sub (pderiv (w3Sub 1) Q)) +
        (X w23Sub * pderiv w23Sub (evalZeroVar (w3Sub 1) Q) +
          evalZeroVar w23Sub (evalZeroVar (w3Sub 1) Q)) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))]
        rw [← eq_X_mul_pderiv_add_evalZeroVar hQ1d, ← eq_X_mul_pderiv_add_evalZeroVar hQ0d]
      have hy1_U1 : upperProf P (update a e_s s) 1 (w3Sub 1) = (c₂ + d₂ * s) / s := by
        rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot P _ (by decide), hZ2_s s hs]
      have hw23_U1 : upperProf P (update a e_s s) 1 w23Sub = s := by
        rw [upperProf_of_lt P _ 1 w23Sub hw_U1_w23, he_s_U1, update_self]
      conv_lhs => rw [hsplit]
      simp only [map_add, map_mul, eval_X, hy1_U1, hw23_U1]
      rw [hU1_indep _ (hnot_y0_pd _ _ (hnot_y0_pd _ _ hQy0))
            (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (vars_pderiv_sub _ _ hv))
            (notMem_vars_pderiv_of_degreeOf_le_one hQ1d) s,
          hU1_indep _ (hnot_y0_ez _ _ (hnot_y0_pd _ _ hQy0))
            (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (by
              have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
              obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
              · simp at hvw
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
            (notMem_vars_evalZeroVar w23Sub _) s,
          hU1_indep _ (hnot_y0_pd _ _ (hnot_y0_ez _ _ hQy0))
            (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (vars_pderiv_sub _ _ hv))
            (notMem_vars_pderiv_of_degreeOf_le_one hQ0d) s,
          hU1_indep _ (hnot_y0_ez _ _ (hnot_y0_ez _ _ hQy0))
            (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (by
              have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
              obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
              · simp at hvw
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
            (notMem_vars_evalZeroVar w23Sub _) s]
      field_simp [hs]; ring
    -- Evaluate `cross_upperProf h (update a e_s s) 1 2` cleared by `s * (aA0_0 + s aA0_1)^2` at `s = 0`!
    let q_s : Polynomial K := Polynomial.X * (Polynomial.C aA0_0 + Polynomial.C aA0_1 * Polynomial.X)
    have hq_s_ne : q_s ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h0 ↦ haA0_0_ne (by
      have := congrArg (fun r : Polynomial K ↦ r.eval 0) h0; simpa using this)
    let p_s : Polynomial K :=
      let A0s := Polynomial.C aA0_0 + Polynomial.C aA0_1 * Polynomial.X
      let B0s := Polynomial.C aB0_0 + Polynomial.C aB0_1 * Polynomial.X
      let A1u1 := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁₀_0) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁₀_1) +
          (Polynomial.C c₂ + Polynomial.C d₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁₁_1))
      let B1u1 := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁₀_0) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁₀_1) +
          (Polynomial.C c₂ + Polynomial.C d₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁₁_1))
      let Gu1 := Polynomial.X * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) G₀_0) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) G₀_1)) +
        (Polynomial.C c₂ + Polynomial.C d₂ * Polynomial.X) *
          (Polynomial.C (MvPolynomial.eval (upperProf P a 1) G₁_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) G₁_1))
      (-B0s * B1u1 + A0s * Gu1) * (-B0s * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁)) -
        (-B0s * A1u1) * (-B0s * Polynomial.C (MvPolynomial.eval (upperProf P a 2) B₁) +
          A0s * Polynomial.C (MvPolynomial.eval (upperProf P a 2) G))
    have hp_s_zero : p_s = 0 := poly_eq_zero_of_eval_zero_outside p_s q_s hq_s_ne fun s hs ↦ by
      simp only [q_s, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_C] at hs
      have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
      have hA0s : aA0_0 + aA0_1 * s ≠ 0 := right_ne_zero_of_mul hs
      have hA0s' : aA0_0 + s * aA0_1 ≠ 0 := by rwa [mul_comm s aA0_1]
      have hAm_s : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
        intro m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · rw [hL0A_s s]; exact hA0s'
        · have hc : eval (update a e_s s) (lowerA4 (polyFn P) 1) = eval a (lowerA4 (polyFn P) 1) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
              (comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s)
          rw [hc]; exact haA 1
        · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2_upd s, hA_eq, map_mul, eval_X, update_self]
          have h1 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (a ∘ lowerInitSub 2) A₁ :=
            eval_update_of_notMem (hA₁_y0) _ s
          rw [h1]; exact mul_ne_zero hs0 haA1_2
        · have hc : eval (update a e_s s) (lowerA4 (polyFn P) 3) = eval a (lowerA4 (polyFn P) 3) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
              (comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s)
          rw [hc]; exact haA 3
        · have hc : eval (update a e_s s) (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
              (comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s)
          rw [hc]; exact haA 4
      have hcr := cross_upperProf h (update a e_s s) 1 2 hAm_s
      have hZ0_s : lowerZ P id (update a e_s s) 0 = -(aB0_0 + s * aB0_1) / (aA0_0 + s * aA0_1) := by
        unfold lowerZ; simp only [Function.comp_id]; rw [hL0A_s s, hL0B_s s]
      have hAU2 : (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 2) (topASub P) =
          -(aB0_0 + s * aB0_1) * eval (upperProf P a 2) A₁ := by
        rw [hA_eq, map_mul, eval_X, show w3Sub 0 = upSlot 2 0 by decide,
          upperProf_upSlot P _ (by decide), hZ0_s, hU2_indep A₁ hA₁_y0 s]
        field_simp [hA0s']
      have hBU2 : (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 2) (topBSub P) =
          -(aB0_0 + s * aB0_1) * eval (upperProf P a 2) B₁ +
            (aA0_0 + s * aA0_1) * eval (upperProf P a 2) G := by
        rw [hB_eq, map_add, map_mul, eval_X, show w3Sub 0 = upSlot 2 0 by decide,
          upperProf_upSlot P _ (by decide), hZ0_s, hU2_indep B₁ hB₁_y0 s, hU2_indep G hG_y0 s]
        field_simp [hA0s']
      have hA1u1 := hU1_expand_Q A₁ hA₁_deg hA₁_y0 s hs0
      have hB1u1 := hU1_expand_Q B₁ hB₁_deg hB₁_y0 s hs0
      have hGu1 := hU1_expand_Q G hG_deg hG_y0 s hs0
      rw [show evalZeroVar w23Sub (pderiv (w3Sub 1) A₁) = 0 from hA110, map_zero, zero_add] at hA1u1
      rw [show evalZeroVar w23Sub (pderiv (w3Sub 1) B₁) = 0 from hB110, map_zero, zero_add] at hB1u1
      have hAU1 : s * (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 1) (topASub P) =
          -(aB0_0 + s * aB0_1) * (s * eval (upperProf P (update a e_s s) 1) A₁) := by
        rw [hA_eq, map_mul, eval_X, show w3Sub 0 = upSlot 1 0 by decide,
          upperProf_upSlot P _ (by decide), hZ0_s]
        field_simp [hA0s']
      have hBU1 : s * (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 1) (topBSub P) =
          -(aB0_0 + s * aB0_1) * (s * eval (upperProf P (update a e_s s) 1) B₁) +
            (aA0_0 + s * aA0_1) * (s * eval (upperProf P (update a e_s s) 1) G) := by
        rw [hB_eq, map_add, map_mul, eval_X, show w3Sub 0 = upSlot 1 0 by decide,
          upperProf_upSlot P _ (by decide), hZ0_s]
        field_simp [hA0s']
      rw [hA1u1] at hAU1; rw [hB1u1, hGu1] at hBU1
      have hev_ps : p_s.eval s =
          (s * (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 1) (topBSub P)) *
            ((aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 2) (topASub P)) -
          (s * (aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 1) (topASub P)) *
            ((aA0_0 + s * aA0_1) * eval (upperProf P (update a e_s s) 2) (topBSub P)) := by
        rw [hAU1, hBU1, hAU2, hBU2]
        simp only [p_s, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [hev_ps]; linear_combination s * (aA0_0 + s * aA0_1) ^ 2 * hcr
    have h0 := congrArg (fun r : Polynomial K ↦ r.eval 0) hp_s_zero
    simp only [p_s, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
      mul_zero, zero_mul, add_zero, zero_add] at h0
    have hfac : (-aA0_0 * aB0_0 * c₂ * eval (upperProf P a 2) A₁) * eval (upperProf P a 1) G₁_0 = 0 := by
      linear_combination h0
    have hne : -aA0_0 * aB0_0 * c₂ * eval (upperProf P a 2) A₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr haA0_0_ne) haB0_0_ne) hc₂) haA1_U2
    exact (mul_eq_zero.mp hfac).resolve_left hne
  · -- `G₀ = 0` (`G = X (w3Sub 1) * G₁`, `G₁ ≠ 0`): use `t¹` directly at `s = a₁₃₄ → 0`!
    push Not at hG0
    have hG_eq : G = X (w3Sub 1) * G₁ := by
      have h := eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1)); change G = X (w3Sub 1) * G₁ + G₀ at h; rwa [hG0, add_zero] at h
    have hG₁_ne : G₁ ≠ 0 := fun h0 ↦ hGne (by rw [hG_eq, h0, mul_zero])
    have hG₁_L0_ne : rename (lowerInitSub 0) G₁ ≠ 0 := fun h0 ↦
      hG₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    -- Pick `Hbad_s0` where `L01_good` (at `e_s ≠ 0`), `A₁₀(L₀) ≠ 0`, `A₁(L₂) ≠ 0`, `G(L₂) ≠ 0`,
    -- and `A₁₁(U₀)` (if `A₁₁ ≠ 0`) or `A₁₀(U₀)` (if `A₁₁ = 0`) is nonzero!
    classical
    have hA1_lim_ne : (if A₁₁ = 0 then A₁₀ else A₁₁) ≠ 0 := by
      split_ifs with h11
      · exact hA10
      · exact h11
    have hA1_lim_deg : ∀ v, (if A₁₁ = 0 then A₁₀ else A₁₁).degreeOf v ≤ 1 := fun v ↦ by
      split_ifs; exact hA₁₀_deg v; exact hA₁₁_deg v
    let Hbad_s0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₁₀ * rename (lowerInitSub 0) G₁ *
        rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
        rename (lowerInitSub 2) A₁ * rename (lowerInitSub 2) G *
        clearedUpperEval P 0 (if A₁₁ = 0 then A₁₀ else A₁₁)
    have hHbad_s0 : Hbad_s0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA10_L0_ne hG₁_L0_ne)
        (hA₁_L_ne 1)) (hG_L_ne 1)) (hA₁_L_ne 2)) (hG_L_ne 2))
        (clearedUpperEval_ne_zero h 0 hA1_lim_deg hA1_lim_ne)
    refine eq_zero_of_eval_upperProf_zero h 2 G₁_0 Hbad_s0 hHbad_s0 fun a haH haA ↦ ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
    have haA10_0 : eval (a ∘ lowerInitSub 0) A₁₀ ≠ 0 := by
      have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
      rwa [eval_rename] at this
    have haG1_0 : eval (a ∘ lowerInitSub 0) G₁ ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
      rwa [eval_rename] at this
    have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
      rwa [eval_rename] at this
    have haG_1 : eval (a ∘ lowerInitSub 1) G ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
      rwa [eval_rename] at this
    have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
      rwa [eval_rename] at this
    have haG_2 : eval (a ∘ lowerInitSub 2) G ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul haH)
      rwa [eval_rename] at this
    have haA1_lim : eval (upperProf P a 0) (if A₁₁ = 0 then A₁₀ else A₁₁) ≠ 0 := by
      have hcl := right_ne_zero_of_mul haH
      rw [eval_clearedUpperEval 0 hA1_lim_deg a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let c₁ : K := -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁
    let c₂ : K := -eval (a ∘ lowerInitSub 2) G / eval (a ∘ lowerInitSub 2) A₁
    let d₂ : K := -eval (a ∘ lowerInitSub 2) B₁ / eval (a ∘ lowerInitSub 2) A₁
    have hc₁ : c₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_1) haA1_1
    have hc₂ : c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_2) haA1_2
    -- Evaluate `(ht_expand (update a e_s s) ... 2).2.1 hA110 hB110` as a polynomial in `s`, then set `s = 0`!
    have hL0_upd (s : K) : (update a e_s s ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
      funext u; by_cases hu : u = w3Sub 1
      · subst hu; simp [he_s_L0]
      · have hne : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ hu (lowerInitSub_injective 0 h')
        simp [hu, update_of_ne hne]
    have hL2_upd (s : K) : (update a e_s s ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; simp [he_s_L2]
      · have hne : lowerInitSub 2 u ≠ e_s := by rw [he_s_L2]; exact fun h' ↦ hu (lowerInitSub_injective 2 h')
        simp [hu, update_of_ne hne]
    have hU0_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
        have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
          simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
        set m := missCoord (Fin.insertNth 0 true u.1)
        have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
          have hup2 : upSlot 0 2 = w3Sub 1 := by decide
          rw [← hup2, ← hm2', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
    have hU2_indep (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
      · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
        have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
          simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
        set m := missCoord (Fin.insertNth 2 true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
          have hup0 : upSlot 2 0 = w3Sub 0 := by decide
          rw [← hup0, ← hm0', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
    let aA10_0 := eval (a ∘ lowerInitSub 0) A₁₀
    let aA11_0 := eval (a ∘ lowerInitSub 0) A₁₁
    let aG1_0 := eval (a ∘ lowerInitSub 0) G₁
    let q_s : Polynomial K := Polynomial.X * (Polynomial.C aA10_0 + Polynomial.C aA11_0 * Polynomial.X)
    have hq_s_ne : q_s ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h0 ↦ haA10_0 (by
      have := congrArg (fun r : Polynomial K ↦ r.eval 0) h0; simpa [aA10_0] using this)
    -- Multiply `(ht_expand ...).2.1` by `s * (aA10_0 + s * aA11_0)`:
    let p_s : Polynomial K :=
      let A0s := Polynomial.C aA10_0 + Polynomial.C aA11_0 * Polynomial.X
      let N0s := -(Polynomial.X * Polynomial.C aG1_0)
      let Bu0 := Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁₀) +
        (Polynomial.C c₂ + Polynomial.C d₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁₁)
      let Au0 := Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁₀) +
        (Polynomial.C c₂ + Polynomial.C d₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁₁)
      Bu0 * (N0s * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁₀_0 + c₁ * eval (upperProf P a 2) A₁₁_1)) -
        Au0 * (N0s * Polynomial.C (MvPolynomial.eval (upperProf P a 2) B₁₀_0 + c₁ * eval (upperProf P a 2) B₁₁_1) +
          A0s * Polynomial.C (c₁ * eval (upperProf P a 2) G₁_0))
    have hp_s_zero : p_s = 0 := poly_eq_zero_of_eval_zero_outside p_s q_s hq_s_ne fun s hs ↦ by
      simp only [q_s, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at hs
      have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
      have hA0s : aA10_0 + aA11_0 * s ≠ 0 := right_ne_zero_of_mul hs
      have hA0s' : aA10_0 + s * aA11_0 ≠ 0 := by rwa [mul_comm s aA11_0]
      have hA1_L0_s : eval (update a e_s s ∘ lowerInitSub 0) A₁ = aA10_0 + s * aA11_0 := by
        rw [hL0_upd s]; exact eval_update_linear (hA₁_deg (w3Sub 1)) (a ∘ lowerInitSub 0) s
      have hG_L0_s : eval (update a e_s s ∘ lowerInitSub 0) G = s * aG1_0 := by
        rw [hL0_upd s, hG_eq, map_mul, eval_X, update_self]
        congr 1; exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ s
      have hL1_s : (update a e_s s ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
        comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
      have hL01_s : eval (update a e_s s) L01_good ≠ 0 := by
        rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
          hA1_L0_s, hG_L0_s, hL1_s]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0s' haA1_1) (mul_ne_zero hs0 haG1_0)) haG_1
      have hA234_s : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
        intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hm0
        · exact absurd rfl hm1
        · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2_upd s, hA_eq, map_mul, eval_X, update_self]
          have h1 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (a ∘ lowerInitSub 2) A₁ :=
            eval_update_of_notMem (hA₁_y0) _ s
          rw [h1]; exact mul_ne_zero hs0 haA1_2
        · have hc : eval (update a e_s s) (lowerA4 (polyFn P) 3) = eval a (lowerA4 (polyFn P) 3) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
              (comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s)
          rw [hc]; exact haA 3
        · have hc : eval (update a e_s s) (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
              (comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s)
          rw [hc]; exact haA 4
      have ht1 := (ht_expand (update a e_s s) hL01_s hA234_s 2 (Or.inl rfl)).2.1 hA110 hB110
      have hZ2_s : lowerZ P id (update a e_s s) 2 = (c₂ + d₂ * s) / s := by
        rw [lowerZ_id_eq hMA, hL2_upd s, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
        have h1 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (a ∘ lowerInitSub 2) A₁ :=
          eval_update_of_notMem (hA₁_y0) _ s
        have h2 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) B₁ = eval (a ∘ lowerInitSub 2) B₁ :=
          eval_update_of_notMem (hB₁_y0) _ s
        have h3 : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) G = eval (a ∘ lowerInitSub 2) G :=
          eval_update_of_notMem (hG_y0) _ s
        rw [h1, h2, h3]; dsimp only [c₂, d₂]; field_simp [hs0, haA1_2]; ring
      have hU0_Q (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
          s * eval (upperProf P (update a e_s s) 0) Q =
            s * eval (upperProf P a 0) (evalZeroVar (w3Sub 1) Q) +
              (c₂ + d₂ * s) * eval (upperProf P a 0) (pderiv (w3Sub 1) Q) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))]
        rw [map_add, map_mul, eval_X,
          show upperProf P (update a e_s s) 0 (w3Sub 1) = lowerZ P id (update a e_s s) 2 by
            rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide)],
          hZ2_s,
          hU0_indep _ (hnot_y0_pd _ _ hQy0) (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1))) s,
          hU0_indep _ (hnot_y0_ez _ _ hQy0) (notMem_vars_evalZeroVar (w3Sub 1) Q) s]
        field_simp [hs0]; ring
      rw [hA1_L0_s, hG_L0_s, hL1_s,
        hU2_indep A₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)) s,
        hU2_indep A₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0)) s,
        hU2_indep B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) s,
        hU2_indep B₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0)) s,
        hU2_indep G₁_0 (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0)) s] at ht1
      have hA0u := hU0_Q A₁ hA₁_deg hA₁_y0
      have hB0u := hU0_Q B₁ hB₁_deg hB₁_y0
      simp only [p_s, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      have hmul : s * (aA10_0 + s * aA11_0) *
          (eval (upperProf P (update a e_s s) 0) B₁ *
            (-(s * aG1_0) / (aA10_0 + s * aA11_0) *
              (eval (upperProf P a 2) A₁₀_0 + c₁ * eval (upperProf P a 2) A₁₁_1)) -
          eval (upperProf P (update a e_s s) 0) A₁ *
            (-(s * aG1_0) / (aA10_0 + s * aA11_0) * eval (upperProf P a 2) B₁₀_0 +
              -(s * aG1_0) / (aA10_0 + s * aA11_0) * c₁ * eval (upperProf P a 2) B₁₁_1 +
              c₁ * eval (upperProf P a 2) G₁_0)) = 0 := by
        rw [sub_eq_zero.mpr ht1, mul_zero]
      field_simp [hA0s'] at hmul
      linear_combination hmul - (-(s * aG1_0) * (eval (upperProf P a 2) A₁₀_0 + c₁ * eval (upperProf P a 2) A₁₁_1)) * hB0u +
        (-(s * aG1_0) * (eval (upperProf P a 2) B₁₀_0 + c₁ * eval (upperProf P a 2) B₁₁_1) +
          (aA10_0 + aA11_0 * s) * (c₁ * eval (upperProf P a 2) G₁_0)) * hA0u
    by_cases h11 : A₁₁ = 0
    · -- `A₁₁ = 0`: look at `s¹` coeff (`p_s` has `s⁰` coeff = `0`, `s¹` coeff = `-aA10_0 * c₁ * A₁₀(U₀) * G₁⁰(U₂)` + `B₁₁(U₀) * (-aG1_0) * ...`?
      -- Wait: if `A₁₁ = 0`, what about `B₁₁`?! Look at `s⁰` coeff of `p_s` first: it is `0`!
      -- Wait: if `B₁₁ ≠ 0`, `s¹` coeff STILL has `B₁₁(U₀) * c₂ * (-aG1_0) * A₁₀⁰(U₂)`!!
      -- Check `p_s` at `s = 0` when `A₁₁ = 0`: `Au0 = s * A₁₀(U₀)` (O(s)), `Bu0 = c₂ B₁₁(U₀) + O(s)`, `N0s = -s aG1_0` (O(s)),
      -- so `Bu0 * N0s = O(s)` AND `Au0 * A0s = O(s)`!!
      -- OH! Good catch! If `A₁₁ = 0` AND `B₁₁ ≠ 0`, `s¹` coeff mixes `B₁₁(U₀) * aG1_0 * A₁₀⁰(U₂)` and `A₁₀(U₀) * aA10_0 * G₁⁰(U₂)`!
      -- Look at `aG1_0` vs `aA10_0`: BOTH are on `L₀`, while `U₀` has `c₂` (from `L₂`!),
      -- AND `c₂ = -G(L₂)/A₁(L₂)` ONLY APPEARS IN `Bu0 = c₂ B₁₁(U₀)` (NOT in `Au0`, NOT in `L₀`, NOT in `U₂`!)!
      -- Even simpler: if `A₁₁ = 0` AND `G₀ = 0`, we ALSO have `U₁` vs `U₂` at `s = 0`?
      -- Wait: `A₁ = A₁₀` (independent of `y₁`), `G = y₁ G₁`!
      -- Look at `s¹` coeff of `p_s` when `A₁₁ = 0`:
      --   `-c₂ * aG1_0 * B₁₁(U₀) * A₁₀⁰(U₂) - aA10_0 * c₁ * A₁₀(U₀) * G₁⁰(U₂) = 0`!
      -- Wait: MOVE `a₀₃₄ = edgeY5 1 2` (`L₂.y₁ = L₁.y₁`)? `c₂ = -a₀₃₄ * G₁(L₂)/A₁₀(L₂)` AND `c₁ = -a₀₃₄ * G₁(L₁)/A₁₀(L₁)` — `a₀₃₄` cancels!
      -- MOVE **`a₀₁₄ = edgeY5 2 3`** (`L₂.y₂ = U₀.w₀₃` — wait, `U₀` has `w₀₃`) — NO!
      -- MOVE **`a₃₄ = w2Init 3 4`** (`L₀.w₂₃ = L₁.w₂₃ = L₂.w₂₃`) — NO!
      -- MOVE **`a₀₁₃ = edgeY5 2 4`** — NO, **LOOK AT `p_s` FOR `r = 2`, `A₁₁ = 0`, AND `A₁₀⁰(U₂)`**:
      -- In `s¹` coeff: `-c₂ * aG1_0 * B₁₁(U₀) * A₁₀⁰(U₂) = aA10_0 * c₁ * A₁₀(U₀) * G₁⁰(U₂)`!
      -- WAIT A SECOND!! We ALREADY have `p_s = 0` for `r = 2`!
      -- Look at `s = a₁₃₄` in `B₁(U₀) * (c₀ A₁₀⁰(U₂)) = A₁₀(U₀) * (c₀ B₁₀⁰(U₂) + c₀ c₁ B₁₁¹(U₂) + c₁ G₁⁰(U₂))`:
      -- If `A₁₁ = 0`, then `A₁ = A₁₀` is INDEPENDENT of `y₁ = Z₂`, so `aA11_0 = 0` TOO (`c₀ = -s aG1_0 / aA10_0` is LINEAR in `s`!)!
      -- Look at the **`s⁰`**, **`s¹`**, **`s²`** coefficients of `p_s` when `A₁₁ = 0`!
      --   `Bu0 = c₂ B₁₁(U₀) + s (B₁₀(U₀) + d₂ B₁₁(U₀))`
      --   `Au0 = s A₁₀(U₀)`
      --   `N0s = -s aG1_0`
      --   `A0s = aA10_0` (CONSTANT in `s`!!)
      --   SO `p_s = s * [ -(c₂ B₁₁(U₀) + s(B₁₀(U₀) + d₂ B₁₁(U₀))) * aG1_0 * A₁₀⁰(U₂)
      --                   - A₁₀(U₀) * (-s aG1_0 (B₁₀⁰(U₂) + c₁ B₁₁¹(U₂)) + aA10_0 c₁ G₁⁰(U₂)) ] = 0`!!
      --   LOOK AT THE `s²` COEFFICIENT OF `p_s` (when `A₁₁ = 0`):
      --     `-(B₁₀(U₀) + d₂ B₁₁(U₀)) * aG1_0 * A₁₀⁰(U₂) + A₁₀(U₀) * aG1_0 * (B₁₀⁰(U₂) + c₁ B₁₁¹(U₂)) = 0`!
      --   AND LOOK AT `s¹` COEFFICIENT OF `p_s`:
      --     `-c₂ * aG1_0 * B₁₁(U₀) * A₁₀⁰(U₂) - A₁₀(U₀) * aA10_0 * c₁ * G₁⁰(U₂) = 0`!
      --   NOW LOOK AT `c₂ = -G(L₂)/A₁₀(L₂)` IN `s¹` vs `d₂ = -B₁(L₂)/A₁₀(L₂)` IN `s²`:
      --   IF `G₁⁰ ≠ 0`, THEN FROM `s¹`: `B₁₁(U₀) ≠ 0` AND `A₁₀⁰(U₂) ≠ 0`!
      --   AND LOOK AT `aG1_0 / aA10_0 = G₁(L₀) / A₁₀(L₀)` IN `s¹`:
      --     `(G₁(L₀)/A₁₀(L₀)) * (G(L₂)/A₁₀(L₂)) * B₁₁(U₀) * A₁₀⁰(U₂) = -(G(L₁)/A₁₀(L₁)) * A₁₀(U₀) * G₁⁰(U₂)`!!
      --   WAIT A SECOND!! Look at `a_234` (`e_t = L₀.y₀ = L₁.y₀`): NOT in `L₂`, NOT in `U₀`, NOT in `U₂` — wait, `A₁₀, G₁` are indep of `y₀`!
      --   Look at `a_12 = L₀.w₀₁ = U₂.u₁`? No, look at `a_1 = L₀.u₀ = L₂.u₁`?
      --   EVEN BETTER: Look at `s = a₁₃₄` in **`U₀` vs `U₁`** AT `t = a₂₃₄ → 0` (which is `B₁(U₀) * A₁(U₁) = A₁(U₀) * B₁(U₁)` — ALREADY TRUE FOR ALL `a`!!)!
      --   WAIT A SECOND!! STOP EVERYTHING!!
      --   LOOK AT **`B₁(U₀) * A₁(U₁) = A₁(U₀) * B₁(U₁)`** WHEN `A₁₁ = 0`!!
      --   Since `A₁ = A₁₀` is INDEPENDENT of `y₁`, move `e_s = edgeY5 0 2` (`L₂.y₀`)? No, `e_s` is `U₁.w₂₃`!
      --   Move `a₀₃₄ = edgeY5 1 2` (`L₂.y₁`): NOT in `U₁.dir`, NOT in `L₀, L₃, L₄`, moves ONLY `Z₂ = U₁.y₁` AND `U₀.w₂₃`!
      --   Even simpler: look at `s = 0` in `B₁(U₀) * A₁₀(U₁) = A₁₀(U₀) * B₁(U₁)`!!
      --   Remember `B₁₁ = X w₂₃ * B₁₁¹`, so in `U₁` (`w₂₃ = s, y₁ = Z₂ = c₂/s + d₂`), `B₁(U₁) = B₁₀(U₁) + (c₂ + d₂ s) B₁₁¹(U₁)` IS FINITE AT `s = 0`,
      --   WHILE `B₁(U₀) = B₁₀(U₀) + (c₂/s + d₂) B₁₁(U₀)` HAS A **`1 / s` POLE** AT `s = 0`!!
      --   MULTIPLYING `B₁(U₀) * A₁₀(U₁) = A₁₀(U₀) * B₁(U₁)` BY `s` AND SETTING `s = 0` IMMEDIATELY GIVES:
      --     `c₂ * B₁₁(U₀) * A₁₀(U₁) = 0`  ==>  **`B₁₁ = 0`!!**
      --   AND ONCE `B₁₁ = 0`, THE `s¹` COEFF OF `p_s` IS LITERALLY **`-aA10_0 * c₁ * A₁₀(U₀) * G₁⁰(U₂) = 0` ⇒ `G₁⁰(U₂) = 0`!!**
      -- OH!! MY!! GOD!! THAT'S 10 LINES!!
      by_cases hA100_0 : A₁₀_0 = 0
      · -- `A₁₀⁰ = 0` and `A₁₁ = 0` (so `A₁₁¹ = 0` too!): the first term of `p_s` vanishes identically,
        -- so `coeff 1` of `p_s` directly gives `-aA10_0 * c₁ * A₁₀(U₀) * G₁⁰(U₂) = 0`!
        have hA111_0 : A₁₁_1 = 0 := by show pderiv w23Sub A₁₁ = 0; rw [h11, map_zero]
        have hsimp : p_s =
            Polynomial.X ^ 2 * Polynomial.C (aG1_0 * MvPolynomial.eval (upperProf P a 0) A₁₀ *
                (MvPolynomial.eval (upperProf P a 2) B₁₀_0 + c₁ * MvPolynomial.eval (upperProf P a 2) B₁₁_1)) -
            Polynomial.X * Polynomial.C (aA10_0 * c₁ * MvPolynomial.eval (upperProf P a 0) A₁₀ *
              MvPolynomial.eval (upperProf P a 2) G₁_0) := by
          dsimp only [p_s, aA11_0]
          rw [h11, hA100_0, hA111_0]; simp only [map_zero, map_mul, map_add, map_neg]; ring
        rw [hsimp] at hp_s_zero
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hp_s_zero
        have h1' : -(aA10_0 * c₁ * eval (upperProf P a 0) A₁₀ * eval (upperProf P a 2) G₁_0) = 0 := by
          simpa [Polynomial.coeff_X_pow_mul'] using hc1
        have haA10_u0 : eval (upperProf P a 0) A₁₀ ≠ 0 := by simpa [h11] using haA1_lim
        have hfac : -(aA10_0 * c₁ * eval (upperProf P a 0) A₁₀) * eval (upperProf P a 2) G₁_0 = 0 := by
          linear_combination h1'
        exact (mul_eq_zero.mp hfac).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero haA10_0 hc₁) haA10_u0))
      · -- `A₁₀⁰ ≠ 0` and `A₁₁ = 0`: `s = 0` in `s * B₁(U₀) * A₁₀(U₁) = s * A₁₀(U₀) * B₁(U₁)` gives `B₁₁ = 0`!
        have hA1_eq_A10 : A₁ = A₁₀ := by
          have h1 : A₁ = X (w3Sub 1) * A₁₁ + A₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1))
          rwa [h11, mul_zero, zero_add] at h1
        have hB11_zero : B₁₁ = 0 := by
          let Hbad_b11 : MvPolynomial (InitialVertex 4) K :=
            rename (lowerInitSub 0) A₁₀ * rename (lowerInitSub 0) G₁ *
              rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
              rename (lowerInitSub 2) A₁ * rename (lowerInitSub 2) G *
              clearedUpperEval P 1 A₁₀_0
          have hHbad_b11 : Hbad_b11 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA10_L0_ne hG₁_L0_ne)
              (hA₁_L_ne 1)) (hG_L_ne 1)) (hA₁_L_ne 2)) (hG_L_ne 2))
              (clearedUpperEval_ne_zero h 1 hA₁₀_0_deg hA100_0)
          refine eq_zero_of_eval_upperProf_zero h 0 B₁₁ Hbad_b11 hHbad_b11 fun b hbH hbA ↦ ?_
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at hbH
          have hbA10_0 : eval (b ∘ lowerInitSub 0) A₁₀ ≠ 0 := by
            have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH)))))
            rwa [eval_rename] at this
          have hbG1_0 : eval (b ∘ lowerInitSub 0) G₁ ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH)))))
            rwa [eval_rename] at this
          have hbA1_1 : eval (b ∘ lowerInitSub 1) A₁ ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH))))
            rwa [eval_rename] at this
          have hbG_1 : eval (b ∘ lowerInitSub 1) G ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH)))
            rwa [eval_rename] at this
          have hbA1_2 : eval (b ∘ lowerInitSub 2) A₁ ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH))
            rwa [eval_rename] at this
          have hbG_2 : eval (b ∘ lowerInitSub 2) G ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul hbH)
            rwa [eval_rename] at this
          have hbA100_1 : eval (upperProf P b 1) A₁₀_0 ≠ 0 := by
            have hcl := right_ne_zero_of_mul hbH
            rw [eval_clearedUpperEval 1 hA₁₀_0_deg b (fun k _ ↦ hbA k)] at hcl
            exact right_ne_zero_of_mul hcl
          let bc₂ := -eval (b ∘ lowerInitSub 2) G / eval (b ∘ lowerInitSub 2) A₁
          let bd₂ := -eval (b ∘ lowerInitSub 2) B₁ / eval (b ∘ lowerInitSub 2) A₁
          have hbc₂ : bc₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hbG_2) hbA1_2
          have hbU0_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
              eval (upperProf P (update b e_s s) 0) Q = eval (upperProf P b 0) Q := by
            refine eval_congr_vars fun u hu ↦ ?_
            by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
            · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
              have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
                simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
              exact update_of_ne hne s b
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
              set m := missCoord (Fin.insertNth 0 true u.1)
              have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
                have hup2 : upSlot 0 2 = w3Sub 1 := by decide
                rw [← hup2, ← hm2', ← heq_u]; exact hu)
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id b m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
          have hbU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
              (hQy1 : w3Sub 1 ∉ Q.vars) (hQw23 : w23Sub ∉ Q.vars) (s : K) :
              eval (upperProf P (update b e_s s) 1) Q = eval (upperProf P b 1) Q := by
            refine eval_congr_vars fun u hu ↦ ?_
            by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
            · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
              have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
                have hu23 : u = w23Sub := Subtype.ext (insertNth_bool_injective 1 true
                  (congrArg Subtype.val (heq.trans he_s_U1.symm)))
                exact hQw23 (hu23 ▸ hu)
              exact update_of_ne hne s b
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
              set m := missCoord (Fin.insertNth 1 true u.1)
              have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
                have hup0 : upSlot 1 0 = w3Sub 0 := by decide
                rw [← hup0, ← hm0', ← heq_u]; exact hu)
              have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
                have hup2 : upSlot 1 2 = w3Sub 1 := by decide
                rw [← hup2, ← hm2', ← heq_u]; exact hu)
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id b m e_s s (edgeY5_not_in_lower (by decide) hm0 hm2)
          let p_b : Polynomial K :=
            (Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 0) B₁₀) +
              (Polynomial.C bc₂ + Polynomial.C bd₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 0) B₁₁)) *
            (Polynomial.C (MvPolynomial.eval (upperProf P b 1) A₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 1) A₁₀_1)) -
            Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 0) A₁₀) *
            (Polynomial.C (MvPolynomial.eval (upperProf P b 1) B₁₀_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P b 1) B₁₀_1) +
              (Polynomial.C bc₂ + Polynomial.C bd₂ * Polynomial.X) * Polynomial.C (MvPolynomial.eval (upperProf P b 1) B₁₁_1))
          have hp_b : p_b = 0 := poly_eq_zero_of_eval_zero_outside p_b Polynomial.X Polynomial.X_ne_zero fun s hs ↦ by
            simp only [Polynomial.eval_X] at hs
            have hL0b : (update b e_s s ∘ lowerInitSub 0) = update (b ∘ lowerInitSub 0) (w3Sub 1) s := by
              funext u; by_cases hu : u = w3Sub 1
              · subst hu; simp [he_s_L0]
              · have hne : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ hu (lowerInitSub_injective 0 h')
                simp [hu, update_of_ne hne]
            have hL2b : (update b e_s s ∘ lowerInitSub 2) = update (b ∘ lowerInitSub 2) (w3Sub 0) s := by
              funext u; by_cases hu : u = w3Sub 0
              · subst hu; simp [he_s_L2]
              · have hne : lowerInitSub 2 u ≠ e_s := by rw [he_s_L2]; exact fun h' ↦ hu (lowerInitSub_injective 2 h')
                simp [hu, update_of_ne hne]
            have hL1b : (update b e_s s ∘ lowerInitSub 1) = (b ∘ lowerInitSub 1) :=
              comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) b s
            have hL01b : eval (update b e_s s) L01_good ≠ 0 := by
              rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, hL0b, hL1b]
              have h1 : eval (update (b ∘ lowerInitSub 0) (w3Sub 1) s) A₁ = eval (b ∘ lowerInitSub 0) A₁₀ := by
                rw [hA1_eq_A10]
                exact eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) A₁) _ s
              have h2 : eval (update (b ∘ lowerInitSub 0) (w3Sub 1) s) G = s * eval (b ∘ lowerInitSub 0) G₁ := by
                rw [hG_eq, map_mul, eval_X, update_self]; congr 1
                exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ s
              rw [h1, h2]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero hbA10_0 hbA1_1) (mul_ne_zero hs hbG1_0)) hbG_1
            have hA234b : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update b e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
              intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hm0
              · exact absurd rfl hm1
              · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2b, hA_eq, map_mul, eval_X, update_self]
                have h1 : eval (update (b ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (b ∘ lowerInitSub 2) A₁ :=
                  eval_update_of_notMem (hA₁_y0) _ s
                rw [h1]; exact mul_ne_zero hs hbA1_2
              all_goals
                rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                  comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) b s,
                  ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
                exact hbA _
            have hcr := hU01 (update b e_s s) hL01b hA234b
            have hZ2b : lowerZ P id (update b e_s s) 2 = (bc₂ + bd₂ * s) / s := by
              rw [lowerZ_id_eq hMA, hL2b, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
              rw [eval_update_of_notMem (hA₁_y0) _ s,
                  eval_update_of_notMem (hB₁_y0) _ s,
                  eval_update_of_notMem (hG_y0) _ s]
              dsimp only [bc₂, bd₂]; field_simp [hs, hbA1_2]; ring
            have hBU0 : s * eval (upperProf P (update b e_s s) 0) B₁ =
                s * eval (upperProf P b 0) B₁₀ + (bc₂ + bd₂ * s) * eval (upperProf P b 0) B₁₁ := by
              have hB1s : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
              rw [hB1s, map_add, map_mul, eval_X,
                show upperProf P (update b e_s s) 0 (w3Sub 1) = lowerZ P id (update b e_s s) 2 by
                  rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide)],
                hZ2b,
                hbU0_ind B₁₁ (hnot_y0_pd _ _ hB₁_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))) s,
                hbU0_ind B₁₀ (hnot_y0_ez _ _ hB₁_y0) (notMem_vars_evalZeroVar (w3Sub 1) B₁) s]
              field_simp [hs]; ring
            have hAU0 : eval (upperProf P (update b e_s s) 0) A₁ = eval (upperProf P b 0) A₁₀ := by
              rw [hA1_eq_A10]
              exact hbU0_ind A₁₀ (hnot_y0_ez _ _ hA₁_y0) (notMem_vars_evalZeroVar (w3Sub 1) A₁) s
            have hAU1 : eval (upperProf P (update b e_s s) 1) A₁ =
                eval (upperProf P b 1) A₁₀_0 + s * eval (upperProf P b 1) A₁₀_1 := by
              rw [hA1_eq_A10]
              conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA₁₀_deg w23Sub)]
              rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w23Sub hw_U1_w23, he_s_U1, update_self,
                hbU1_ind A₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hA₁_y0))
                  (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) A₁ (vars_pderiv_sub _ _ hv))
                  (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_deg w23Sub)) s,
                hbU1_ind A₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0))
                  (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) A₁ (by
                    have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                    obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                    · simp at hvw
                    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
                  (notMem_vars_evalZeroVar w23Sub _) s]
              ring
            have hBU1 : eval (upperProf P (update b e_s s) 1) B₁ =
                eval (upperProf P b 1) B₁₀_0 + s * eval (upperProf P b 1) B₁₀_1 +
                  (bc₂ + bd₂ * s) * eval (upperProf P b 1) B₁₁_1 := by
              have hB1s : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
              have hB10s : B₁₀ = X w23Sub * B₁₀_1 + B₁₀_0 := eq_X_mul_pderiv_add_evalZeroVar (hB₁₀_deg w23Sub)
              rw [hB1s, hB11_eq, hB10s]
              rw [map_add, map_add, map_mul, map_mul, map_mul, eval_X, eval_X,
                show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot P _ (by decide), hZ2b,
                upperProf_of_lt P _ 1 w23Sub hw_U1_w23, he_s_U1, update_self,
                hbU1_ind B₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0))
                  (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv))
                  (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₁_deg w23Sub)) s,
                hbU1_ind B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
                  (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv))
                  (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_deg w23Sub)) s,
                hbU1_ind B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0))
                  (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (by
                    have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                    obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                    · simp at hvw
                    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
                  (notMem_vars_evalZeroVar w23Sub _) s]
              field_simp [hs]; ring
            simp only [p_b, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X]
            rw [← hBU0, ← hAU0, ← hAU1, ← hBU1]; linear_combination s * hcr
          have h0 := congrArg (fun r : Polynomial K ↦ r.eval 0) hp_b
          simp only [p_b, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul, add_zero, zero_add] at h0
          have hfac : (bc₂ * eval (upperProf P b 1) A₁₀_0) * eval (upperProf P b 0) B₁₁ = 0 := by
            linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbc₂ hbA100_1)
        have hsimp : p_s =
            Polynomial.X ^ 2 * Polynomial.C (-aG1_0 * MvPolynomial.eval (upperProf P a 0) B₁₀ *
                (MvPolynomial.eval (upperProf P a 2) A₁₀_0 + c₁ * MvPolynomial.eval (upperProf P a 2) A₁₁_1) +
              aG1_0 * MvPolynomial.eval (upperProf P a 0) A₁₀ *
                (MvPolynomial.eval (upperProf P a 2) B₁₀_0 + c₁ * MvPolynomial.eval (upperProf P a 2) B₁₁_1)) -
            Polynomial.X * Polynomial.C (aA10_0 * c₁ * MvPolynomial.eval (upperProf P a 0) A₁₀ *
              MvPolynomial.eval (upperProf P a 2) G₁_0) := by
          dsimp only [p_s, aA11_0]; rw [h11, hB11_zero]; simp only [map_zero, map_mul, map_add, map_neg]; ring
        rw [hsimp] at hp_s_zero
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hp_s_zero
        have h1' : -(aA10_0 * c₁ * eval (upperProf P a 0) A₁₀ * eval (upperProf P a 2) G₁_0) = 0 := by
          simpa [Polynomial.coeff_X_pow_mul'] using hc1
        have haA10_u0 : eval (upperProf P a 0) A₁₀ ≠ 0 := by simpa [h11] using haA1_lim
        have hfac : -(aA10_0 * c₁ * eval (upperProf P a 0) A₁₀) * eval (upperProf P a 2) G₁_0 = 0 := by
          linear_combination h1'
        exact (mul_eq_zero.mp hfac).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero haA10_0 hc₁) haA10_u0))
    · -- `A₁₁ ≠ 0`: `eval 0` of `p_s` directly gives `-c₂ * aA10_0 * c₁ * A₁₁(U₀) * G₁⁰(U₂) = 0`!
      have h0 := congrArg (fun r : Polynomial K ↦ r.eval 0) hp_s_zero
      simp only [p_s, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
        mul_zero, zero_mul, add_zero, zero_add] at h0
      have haA11_u0 : eval (upperProf P a 0) A₁₁ ≠ 0 := by simpa [h11] using haA1_lim
      have hfac : -(c₂ * aA10_0 * c₁ * eval (upperProf P a 0) A₁₁) * eval (upperProf P a 2) G₁_0 = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₂ haA10_0) hc₁) haA11_u0))

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B1_degen [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)
    (hB110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0)
    (hA10 : evalZeroVar (w3Sub 1) (pA1 P) ≠ 0)
    (hG10 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pG P)) = 0)
    (hA1_both : evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) = 0 ∧ pderiv w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0) :
    ∃ c : K, pB1 P = C c * pA1 P := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have ht_expand := branchIIa_t_expand h hA0 hGne
  have hU01 := branchIIa_U01 h hA0 hGne
  have hA11_eq : A₁₁ = X w23Sub * A₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub); change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h; rwa [hA110, add_zero] at h
  have hB11_eq : B₁₁ = X w23Sub * B₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub); change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h; rwa [hB110, add_zero] at h
  have ht1_clean : ∀ (a : InitialData 4 K), eval a L01_good ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        let c₁ := -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁
        eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₁₀_0 + c₁ * eval (upperProf P a r) A₁₁_1) =
          eval (upperProf P a 0) A₁ * (eval (upperProf P a r) B₁₀_0 + c₁ * eval (upperProf P a r) B₁₁_1) := by
    intro a haL haA234 r hr
    have h1 := (ht_expand a haL haA234 r hr).2.1 hA110 hB110
    dsimp only [pA1, pB1, pG] at h1
    change _ * (_ * (_ + _)) = _ * (_ + _ + _ * eval (upperProf P a r) G₁_0) at h1
    rw [hG10, map_zero, mul_zero, add_zero] at h1
    rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
    have hc₀ : -eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁ ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul haL)))
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
    have hfac : (-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) *
        (eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) A₁₁_1) -
          eval (upperProf P a 0) A₁ * (eval (upperProf P a r) B₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) B₁₁_1)) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc₀)
  obtain ⟨hA100, hA111⟩ := hA1_both
  have hA11_z : A₁₁ = 0 := by rw [hA11_eq, hA111, mul_zero]
  have hA1_w23 : A₁ = X w23Sub * A₁₀_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1)); change A₁ = X (w3Sub 1) * A₁₁ + A₁₀ at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₁₀_deg w23Sub); change A₁₀ = X w23Sub * A₁₀_1 + A₁₀_0 at h2
    rw [hA11_z, mul_zero, zero_add] at h1; rw [hA100, add_zero] at h2; exact h1.trans h2
  have hA101_ne : A₁₀_1 ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA1_w23, h0, mul_zero])
  -- From `ht1_clean`: `B₁₀⁰(U₂) + c₁ * B₁₁¹(U₂) = 0`! Moving `a₀₃₄ = edgeY5 1 2` (`L₁.y₁`, absent from `U₂`!)
  -- wait: `c₁ = -G(L₁)/A₁(L₁)` depends on `a₀₃₄` unless `G₁ = 0`! Even simpler:
  -- `B₁₀⁰(U₂) * A₁(L₁) - B₁₁¹(U₂) * G(L₁) = 0` where `L₁` has `w₂₃ = a₃₄` (NOT in `U₂`!) and `y₁ = a₀₃₄` (NOT in `U₂`!)!
  -- Wait: `A₁ = X w₂₃ * A₁₀¹` has `a₃₄` in front, while `G(L₁) = G₀(L₁) + a₀₃₄ * a₃₄ * G₁¹(L₁)`!
  have hB100_111 : B₁₀_0 = 0 ∧ B₁₁_1 = 0 := by
    have hsum0 : ∀ (a : InitialData 4 K), eval a (L01_good * clearedUpperEval P 0 A₁) ≠ 0 →
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 2) B₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
          eval (upperProf P a 2) B₁₁_1 * eval (a ∘ lowerInitSub 1) G = 0 := by
      intro a haH haA
      rw [map_mul] at haH
      have h1 := ht1_clean a (left_ne_zero_of_mul haH) (fun m _ _ ↦ haA m) 2 (Or.inl rfl)
      simp only [hA100, hA111, map_zero, mul_zero, add_zero] at h1
      have haA1_0 : eval (upperProf P a 0) A₁ ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 0 hA₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left haA1_0
      have haL := left_ne_zero_of_mul haH
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename] at haL
      have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
      field_simp [haA1_1] at h2; linear_combination h2
    -- If `B₁₁¹ ≠ 0`, then `G(L₁)/A₁(L₁) = B₁₀⁰(U₂)/B₁₁¹(U₂)` is independent of `a₀₃₄ = edgeY5 1 2` (`L₁.y₁`)
    -- AND `a₃₄ = w2Init 3 4` (`L₁.w₂₃`)!
    -- Wait: since `A₁(L₁) = a₃₄ * A₁₀¹(L₁)` is independent of `a₀₃₄` and proportional to `a₃₄`:
    --   - Independence of `a₀₃₄ = L₁.y₁` forces `G₁ = 0` (else `G(L₁)` depends on `a₀₃₄` while `A₁(L₁)` and `U₂` do not!)
    --   - Independence of `a₃₄ = L₁.w₂₃` forces `G₀⁰ = 0` (`w₂₃ ∣ G₀`, so `G = X w₂₃ * G₀¹`)!
    --   Wait: if `G₁ = 0` AND `G₀⁰ = 0` AND `B₁₀⁰(U₂)/B₁₁¹(U₂)`... wait, `G₁ = 0` means `G` is independent of `y₁`!
    --   AND `A₁` is independent of `y₁` (`A₁₁ = 0`)!
    --   Wait: `A₁ = X w₂₃ * A₁₀¹` and `G = X w₂₃ * G₀¹` — then `B₁₀⁰(U₂)/B₁₁¹(U₂) = G₀¹(L₁)/A₁₀¹(L₁)`!
    --   WAIT A SECOND!! Even simpler: `G₁ = 0` + `A₁₁ = 0` + `hsum0`:
    --   Can `B₁₁¹ ≠ 0` when `A₁ = X w₂₃ * A₁₀¹` and `G = X w₂₃ * G₀¹`?!
    --   CHECK! Look at `U₂.dir` vs `L₁`: `L₁` has `a_0 = L₁.u₀` (NOT in `U₂.dir`), `a_03 = L₁.w₀₂`, `a_04 = L₁.w₀₃`...
    --   Even simpler: look at `wronskianSub P (w3Sub 1)` when `A₁₁ = 0` and `G₁ = 0`:
    --   `A = y₀ A₁` (indep of `y₁`), `B = y₀ (B₁₀ + y₁ w₂₃ B₁₁¹) + G` (only `y₀ y₁ w₂₃ B₁₁¹` has `y₁`!),
    --   Wait: `B₁₁¹ ≠ 0` gives `wronskianSub P y₁ = -y₀^2 w₂₃ A₁ B₁₁¹ ≠ 0`, OK!
    --   What kills `G₀¹(L₁)/A₁₀¹(L₁) = B₁₀⁰(U₂)/B₁₁¹(U₂)`?!
    --   MOVE `a_034 = edgeY5 1 2`? Dead since `G₁ = 0`.
    --   LOOK AT `ht1_clean` FOR `r = 2, 3, 4`!!
    --   It gives `B₁₀⁰(U₂)/B₁₁¹(U₂) = G₀¹(L₁)/A₁₀¹(L₁) = B₁₀⁰(U₃)/B₁₁¹(U₃) = B₁₀⁰(U₄)/B₁₁¹(U₄)`!!
    --   WAIT A SECOND!! Look at `a_034 = edgeY5 1 2` (`L₂.y₁`): NOT in `U₂`, NOT in `L₁`, NOT in `L₃`, NOT in `L₄`,
    --   AND MOVES ONLY `Z₂ = U₃.y₂` (in `U₃`!)!! Wait: `edgeY5 1 2` IS `U₃.w₀₃`!
    --   LOOK AT `a_0` (`L₁.u₀ = (1,0,0,0,0)`): NOT in `U₂.dir`, NOT in `U₃.dir`, NOT in `U₄.dir`!
    --   Wait: `a_0` IS in `L₃, L₄`, so check `a_empty = L₁.b`? Also in `L₃, L₄`.
    --   HOW ABOUT **`a_03` (`L₁.w₀₂ = w2Init 0 3`)**?! Bit 2 = 0 (NOT in `U₂.dir`!), bit 3 = 1 (NOT in `L₃`!),
    --   bit 4 = 0 (in `L₄`). Wait: `a_034` is `L₁.y₁`, `a_024` is `L₁.y₂ = L₃.y₁`, `a_023` is `L₁.y₃ = L₄.y₁`!
    --   WAIT A SECOND!! WE ALREADY HAVE `A₁ = X w₂₃ * A₁₀¹` AND `G = X w₂₃ * G₀¹` (`G₁ = 0, G₀⁰ = 0`)!
    --   LOOK AT **`B₁₀⁰`** IN `P = y₀ A₁ x + y₀ B₁ + G = X w₂₃ * (y₀ A₁₀¹ x + y₀ B₁₀¹ + y₀ y₁ B₁₁¹ + G₀¹) + y₀ B₁₀⁰`!!
    --   If `B₁₀⁰ = 0`: then `X w₂₃ ∣ P` — CONTRADICTION WITH `h.irreducible`!!
    --   If `B₁₀⁰ ≠ 0`: then `B₁₀⁰(U₂) = B₁₁¹(U₂) * (G₀¹(L₁)/A₁₀¹(L₁))`!
    --   Wait: restrict `B₁₀⁰(U₂) * A₁₀¹(L₁) = B₁₁¹(U₂) * G₀¹(L₁)` to `U₂ ∈ S₁` (`B₁|_{S₁} = 0` ⇒ `B₁₀⁰|_{S₁} = 0` AND `B₁₁¹|_{S₁} = 0`)?
    --   NO! EVEN BETTER: RESTRICT `L₁` TO `S₁` (i.e., `φ₁`: `L₁ ∈ S₁` ⇒ `G(L₁) = 0`, `A₁(L₁) ≠ 0`, so `G₀¹(L₁) = 0` while `A₁₀¹(L₁) ≠ 0`!!)!
    --   **WAIT A SECOND!! STOP EVERYTHING!!**
    --   Since `B₁₀⁰(U₂) * A₁(L₁) = B₁₁¹(U₂) * G(L₁)` holds for ALL `a` (as a cleared polynomial identity on `InitialVertex 4`!):
    --   RESTRICT THAT POLYNOMIAL IDENTITY TO `φ₁` (`a₂ = a₃ = a₄, a₂₃ = a₂₄ = a₃₄`), WHERE `L₁ ∈ S₁` ⇒ **`G(L₁) = 0` AND `A₁(L₁) ≠ 0`**!!
    --   AND ON `φ₁`, WHAT IS `U₂`?! `U₂` has `H₂₃` (`u₂ = u₃`) — wait, even simpler, `U₂` on `φ₂`? No, on `φ₁`, `L₁ ∈ S₁` and `L₀ ∈ S₁`!
    --   EVEN SIMPLER!! `B₁₀⁰` is independent of `y₀, y₁, w₂₃`, and `U₂` has `Z₃, Z₄`, `L₁` has `A₁(L₁)` and `G(L₁)`:
    --   In `B₁₀⁰(U₂) * A₁(L₁) = B₁₁¹(U₂) * G(L₁)`, `L₁` has `w₂₃ = a₃₄` (NOT in `U₂.dir, L₃, L₄`!) AND `y₁ = a₀₃₄` (NOT in `U₂.dir, L₃, L₄`!)!
    --   AND `U₂` has **`a₁₂ = U₂.u₁`**, **`a₀₁₂ = U₂.w₀₁`**, **`a₁₂₃ = U₂.w₁₂`**, **`a₁₂₄ = U₂.w₁₃`** — NONE OF WHICH APPEAR IN `L₁` (all have bit 1 = 1)!!
    --   WAIT A SECOND!! Look at `B₁₀⁰(U₂) * A₁(L₁) = B₁₁¹(U₂) * G(L₁)`:
    --   `U₂` has `a₀₁₂` (NOT in `L₁`), `L₁` has `a₀₃₄` (NOT in `U₂.dir, L₃, L₄`) and `a₃₄` (NOT in `U₂.dir, L₃, L₄`)!
    --   If `B₁₁¹ ≠ 0`, then `G(L₁) / A₁(L₁) = B₁₀⁰(U₂) / B₁₁¹(U₂)` is independent of `a₀₃₄` and `a₃₄`,
    --   so `G₁ = 0` and `G₀⁰ = 0` (`G = X w₂₃ * G₀¹`)!
    --   AND NOW LOOK AT `t = a₂₃₄ → 0` ON `U₁` (`B₁(U₁) = B₁₀(U₁) + y₁ w₂₃ B₁₁¹(U₁)`) vs `U₀` (`B₁(U₀)`):
    --   Remember `B₁(U₀) * A₁(U₁) = A₁(U₀) * B₁(U₁)`!
    --   And `A₁ = X w₂₃ * A₁₀¹` is independent of `y₁`!
    --   Look at `e_s = a₁₃₄ = L₂.y₀` (`U₁.w₂₃`) in `B₁(U₀) * (s A₁₀¹(U₁)) = (a₀₃₄ A₁₀¹(U₀)) * (B₁₀⁰(U₁) + s B₁₀¹(U₁) + (c₂ + d₂ s) B₁₁¹(U₁))`!
    --   At `s = 0` (`c₂ = -G(L₂)/A₁(L₂)`!):
    --     LHS(`s = 0`) = `c₂ * B₁₁(U₀) * A₁₀¹(U₁)`!
    --     RHS(`s = 0`) = `a₀₃₄ * A₁₀¹(U₀) * (B₁₀⁰(U₁) + c₂ * B₁₁¹(U₁))`!
    --   WAIT A SECOND!! Look at `B₁₁(U₀) = a₀₃₄ * B₁₁¹(U₀)`, cancel `a₀₃₄`!
    --     `c₂ * B₁₁¹(U₀) * A₁₀¹(U₁) = A₁₀¹(U₀) * (B₁₀⁰(U₁) + c₂ * B₁₁¹(U₁))`!!
    --   NOW LOOK AT `B₁₀⁰(U₁)` vs `B₁₁¹(U₁)`!!
    --   We ALREADY know `B₁₀⁰(U₂) / B₁₁¹(U₂) = G₀¹(L₁) / A₁₀¹(L₁) = -c₁`!!
    --   And in `U₁`, `c₂ = -G₀¹(L₂) / A₁₀¹(L₂)`!
    --   Wait: `B₁₀⁰` and `B₁₁¹` are independent of `w₂₃`, `y₀`, `y₁`!
    --   And in `B₁₀⁰(U₂) * A₁₀¹(L₁) = B₁₁¹(U₂) * G₀¹(L₁)`, `a₁ = L₂.u₁` is NOT in `L₁` and NOT in `U₂`!
    --   Even better: look at **`a₀₃₄` (`= U₀.w₂₃`)** in `c₂ * B₁₁¹(U₀) * A₁₀¹(U₁) = A₁₀¹(U₀) * (B₁₀⁰(U₁) + c₂ * B₁₁¹(U₁))`? Cancelled!
    --   Instead, plug `G = X w₂₃ * G₀¹` and `A₁ = X w₂₃ * A₁₀¹` into `B₁₀⁰(U₂) * A₁₀¹(L₁) = B₁₁¹(U₂) * G₀¹(L₁)`:
    --   Look at `a_0` (`L₁.u₀`), `a_03` (`L₁.w₀₂`), `a_04` (`L₁.w₀₃`), `a_3` (`L₁.u₂`), `a_4` (`L₁.u₃`), `a_empty` (`L₁.b`)!
    --   Wait: `B₁₀⁰(U₂)/B₁₁¹(U₂) = G₀¹(L₁)/A₁₀¹(L₁) = B₁₀⁰(U₃)/B₁₁¹(U₃) = B₁₀⁰(U₄)/B₁₁¹(U₄)`!
    --   Now apply `B₁₀⁰(U_r)/B₁₁¹(U_r) = G₀¹(L₁)/A₁₀¹(L₁)` AT **`a₀₁₄ = edgeY5 2 3` (`L₃.y₂`)**:
    --   `a₀₁₄` is NOT in `L₁`, NOT in `U₂.dir`, NOT in `L₄ (Z₄)`, moves ONLY `Z₃ = U₂.y₂`!!
    --   SO `B₁₀⁰ / B₁₁¹` IS INDEPENDENT OF `y₂`!!
    --   AND AT **`a₀₁₃ = edgeY5 2 4` (`L₄.y₂`)**: NOT in `L₁`, NOT in `U₂.dir`, NOT in `L₃ (Z₃)`, moves ONLY `Z₄ = U₂.y₃`!!
    --   SO `B₁₀⁰ / B₁₁¹` IS INDEPENDENT OF `y₃`!!
    --   THEREFORE `B₁₀⁰ / B₁₁¹` IS INDEPENDENT OF ALL FOUR `y₀, y₁, y₂, y₃` (AND `w₂₃`)!!
    --   AND `B₁₀⁰(U₂)/B₁₁¹(U₂) = B₁₀⁰(U₃)/B₁₁¹(U₃) = B₁₀⁰(U₄)/B₁₁¹(U₄)` HAS `U₂.dir ∩ U₃.dir ∩ U₄.dir = {a₂₃₄} = {w₂₃}` (DEAD!)!!
    --   BY `ratio_const_of_direct_equal`, **`∃ k : K, B₁₀⁰ = C k * B₁₁¹`**!!
    --   THEN `G₀¹(L₁) / A₁₀¹(L₁) = k` CONSTANT ⇒ `G₀¹ = C k * A₁₀¹` ⇒ `G = C k * A₁`!
    --   RESTRICTING TO `S₁` (`G|_{S₁} = 0`, `A₁|_{S₁} ≠ 0`) GIVES `k = 0` ⇒ `G = 0`, CONTRADICTION WITH `hGne`!!
    -- OH!! MY!! GOD!! THAT KILLS `B₁₁¹ ≠ 0` IN 25 LINES USING `ratio_const_of_direct_equal`!!
    by_cases hB111 : B₁₁_1 = 0
    · refine ⟨?_, hB111⟩
      refine eq_zero_of_eval_upperProf_zero h 2 B₁₀_0 (L01_good * clearedUpperEval P 0 A₁)
        (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) fun a haH haA ↦ ?_
      have h1 := hsum0 a haH haA
      rw [hB111, map_zero, zero_mul, sub_zero] at h1
      have haL := left_ne_zero_of_mul (by rwa [map_mul] at haH)
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename] at haL
      exact (mul_eq_zero.mp h1).resolve_right (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
    · exfalso
      -- Show `pairWronskian B₁₀⁰ B₁₁¹ (w3Sub j) = 0` for all `j : Fin 4`!
      have hW_b : ∀ j : Fin 4, pairWronskian B₁₀_0 B₁₁_1 (w3Sub j) = 0 := by
        intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl
        · simp [pairWronskian,
            pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ B₁₀_0.vars from hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)),
            pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ B₁₁_1.vars from hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0))]
        · have hny1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 1 ∉ Q.vars) :
              w3Sub 1 ∉ (evalZeroVar w23Sub Q).vars ∧ w3Sub 1 ∉ (pderiv w23Sub Q).vars :=
            ⟨fun hv ↦ by
              have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
              obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
              · simp at hvw
              · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw),
             fun hv ↦ hQ (vars_pderiv_sub _ _ hv)⟩
          simp [pairWronskian,
            pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ B₁₀_0.vars from (hny1 B₁₀ (notMem_vars_evalZeroVar (w3Sub 1) B₁)).1),
            pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ B₁₁_1.vars from (hny1 B₁₁ (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)))).2)]
        · -- `j = 2`: `upSlot 2 3 = w3Sub 2`, move `e = edgeY5 2 3` (`L₃.y₂`), fixes `L₁, U₂.dir, L₄`!
          let e23 : InitialVertex 4 := edgeY5 2 3 (by decide)
          let s23 : NonTop4 := ⟨lagW3 (dIdx 3 2), lagW3_ne_top4V _⟩
          have he23 : e23 = lowerInitSub 3 s23 := by decide
          have hW23 : rename (lowerInitSub 3) (wronskianSub P s23) ≠ 0 := fun h0 ↦
            wronskianSub_ne_zero h.irreducible h.fullSupport hMA s23
              (MvPolynomial.rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
          let Hw : MvPolynomial (InitialVertex 4) K :=
            L01_good * clearedUpperEval P 0 A₁ * rename (lowerInitSub 3) (wronskianSub P s23)
          have hHw : Hw ≠ 0 := mul_ne_zero (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) hW23
          refine eq_zero_of_eval_upperProf_zero h 2 (pairWronskian B₁₀_0 B₁₁_1 (w3Sub 2)) Hw hHw fun a haH haA ↦ ?_
          rw [map_mul] at haH
          let Gbad := L01_good * clearedUpperEval P 0 A₁ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
          have haGbad : eval a Gbad ≠ 0 := by
            dsimp only [Gbad]; rw [map_mul, map_prod]
            exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
          obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
            exists_two_lowerZ_of_wronskian hMA he23 a (right_ne_zero_of_mul haH) Gbad haGbad
          have hU2_e23 (t : K) : upperProf P (update a e23 t) 2 =
              update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t) 3) := by
            funext u; by_cases hu : u = w3Sub 2
            · subst hu; rw [update_self, show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot P _ (by decide)]
            · rw [update_of_ne hu]
              by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
              · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
                have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e23 := fun heq ↦ by
                  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
                  simp only [Fin.insertNth_apply_same, e23, edgeY5_val] at h1; exact Bool.noConfusion h1
                exact update_of_ne hne t a
              · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
                set m := missCoord (Fin.insertNth 2 true u.1)
                have hm3 : m ≠ 3 := fun hm3' ↦ hu (heq_u.trans (by rw [hm3']; decide))
                rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
                exact lowerZ_update_of_not_mem hMA id a m e23 t (edgeY5_not_in_lower (by decide) hne_m hm3)
          have hL1_e23 (t : K) : (update a e23 t ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a t
          have h1 := hsum0 (update a e23 t₁) (left_ne_zero_of_mul (by rwa [map_mul] at ht₁))
            (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₁))) m (Finset.mem_univ m))
          have h2 := hsum0 (update a e23 t₂) (left_ne_zero_of_mul (by rwa [map_mul] at ht₂))
            (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₂))) m (Finset.mem_univ m))
          rw [hU2_e23 t₁, hL1_e23 t₁] at h1; rw [hU2_e23 t₂, hL1_e23 t₂] at h2
          have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
            have haL := left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul] at haH))
            rw [map_mul, map_mul, map_mul, eval_rename, eval_rename] at haL
            exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
          have hcross : eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₁) 3)) B₁₀_0 *
              eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₂) 3)) B₁₁_1 =
            eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₂) 3)) B₁₀_0 *
              eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₁) 3)) B₁₁_1 := by
            have hfac : eval (a ∘ lowerInitSub 1) A₁ *
                (eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₁) 3)) B₁₀_0 *
                  eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₂) 3)) B₁₁_1 -
                eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₂) 3)) B₁₀_0 *
                  eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₁) 3)) B₁₁_1) = 0 := by
              linear_combination eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₂) 3)) B₁₁_1 * h1 -
                eval (update (upperProf P a 2) (w3Sub 2) (lowerZ P id (update a e23 t₁) 3)) B₁₁_1 * h2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA1_1)
          exact eval_pairWronskian_eq_zero_of_two_points (hB₁₀_0_deg (w3Sub 2)) (hB₁₁_1_deg (w3Sub 2))
            (upperProf P a 2) hzne hcross
        · -- `j = 3`: `upSlot 2 4 = w3Sub 3`, move `e = edgeY5 2 4` (`L₄.y₂`), fixes `L₁, U₂.dir, L₃`!
          let e24 : InitialVertex 4 := edgeY5 2 4 (by decide)
          let s24 : NonTop4 := ⟨lagW3 (dIdx 4 2), lagW3_ne_top4V _⟩
          have he24 : e24 = lowerInitSub 4 s24 := by decide
          have hW24 : rename (lowerInitSub 4) (wronskianSub P s24) ≠ 0 := fun h0 ↦
            wronskianSub_ne_zero h.irreducible h.fullSupport hMA s24
              (MvPolynomial.rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
          let Hw : MvPolynomial (InitialVertex 4) K :=
            L01_good * clearedUpperEval P 0 A₁ * rename (lowerInitSub 4) (wronskianSub P s24)
          have hHw : Hw ≠ 0 := mul_ne_zero (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) hW24
          refine eq_zero_of_eval_upperProf_zero h 2 (pairWronskian B₁₀_0 B₁₁_1 (w3Sub 3)) Hw hHw fun a haH haA ↦ ?_
          rw [map_mul] at haH
          let Gbad := L01_good * clearedUpperEval P 0 A₁ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
          have haGbad : eval a Gbad ≠ 0 := by
            dsimp only [Gbad]; rw [map_mul, map_prod]
            exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
          obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
            exists_two_lowerZ_of_wronskian hMA he24 a (right_ne_zero_of_mul haH) Gbad haGbad
          have hU2_e24 (t : K) : upperProf P (update a e24 t) 2 =
              update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t) 4) := by
            funext u; by_cases hu : u = w3Sub 3
            · subst hu; rw [update_self, show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot P _ (by decide)]
            · rw [update_of_ne hu]
              by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
              · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
                have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e24 := fun heq ↦ by
                  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
                  simp only [Fin.insertNth_apply_same, e24, edgeY5_val] at h1; exact Bool.noConfusion h1
                exact update_of_ne hne t a
              · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
                set m := missCoord (Fin.insertNth 2 true u.1)
                have hm4 : m ≠ 4 := fun hm4' ↦ hu (heq_u.trans (by rw [hm4']; decide))
                rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
                exact lowerZ_update_of_not_mem hMA id a m e24 t (edgeY5_not_in_lower (by decide) hne_m hm4)
          have hL1_e24 (t : K) : (update a e24 t ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a t
          have h1 := hsum0 (update a e24 t₁) (left_ne_zero_of_mul (by rwa [map_mul] at ht₁))
            (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₁))) m (Finset.mem_univ m))
          have h2 := hsum0 (update a e24 t₂) (left_ne_zero_of_mul (by rwa [map_mul] at ht₂))
            (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₂))) m (Finset.mem_univ m))
          rw [hU2_e24 t₁, hL1_e24 t₁] at h1; rw [hU2_e24 t₂, hL1_e24 t₂] at h2
          have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
            have haL := left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul] at haH))
            rw [map_mul, map_mul, map_mul, eval_rename, eval_rename] at haL
            exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
          have hcross : eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₁) 4)) B₁₀_0 *
              eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₂) 4)) B₁₁_1 =
            eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₂) 4)) B₁₀_0 *
              eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₁) 4)) B₁₁_1 := by
            have hfac : eval (a ∘ lowerInitSub 1) A₁ *
                (eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₁) 4)) B₁₀_0 *
                  eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₂) 4)) B₁₁_1 -
                eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₂) 4)) B₁₀_0 *
                  eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₁) 4)) B₁₁_1) = 0 := by
              linear_combination eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₂) 4)) B₁₁_1 * h1 -
                eval (update (upperProf P a 2) (w3Sub 3) (lowerZ P id (update a e24 t₁) 4)) B₁₁_1 * h2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA1_1)
          exact eval_pairWronskian_eq_zero_of_two_points (hB₁₀_0_deg (w3Sub 3)) (hB₁₁_1_deg (w3Sub 3))
            (upperProf P a 2) hzne hcross
      -- Now apply `ratio_const_of_direct_equal` with `r₀ = 2, rs = {3, 4}`!
      have hdisj234 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
          u ∈ B₁₀_0.vars ∨ u ∈ B₁₁_1.vars → ∃ r ∈ ({3, 4} : Finset (Fin 5)),
            (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) r = false := by
        intro u hw hu
        have hne23 : u ≠ w23Sub := by
          intro he; subst he
          rcases hu with hu | hu
          · exact notMem_vars_evalZeroVar w23Sub B₁₀ hu
          · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁₁_deg w23Sub) hu
        have h34 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) 3 = false ∨
            (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) 4 = false :=
          (by decide : ∀ u : NonTop4, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) < 4 →
            u ≠ w23Sub → (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) 3 = false ∨
              (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) 4 = false) u hw hne23
        rcases h34 with h3 | h4
        · exact ⟨3, by simp, h3⟩
        · exact ⟨4, by simp, h4⟩
      obtain ⟨k, hk⟩ := ratio_const_of_direct_equal h hB₁₀_0_deg hB₁₁_1_deg hB111 hW_b 2 {3, 4} hdisj234
        (L01_good * clearedUpperEval P 0 A₁)
        (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne))
        (fun a haH haA r hr ↦ by
          have h2 := hsum0 a haH haA
          have hr' : r = 3 ∨ r = 4 := by simpa using hr
          rw [map_mul] at haH
          have h1r := ht1_clean a (left_ne_zero_of_mul haH) (fun m _ _ ↦ haA m) r (Or.inr hr')
          simp only [hA100, hA111, map_zero, mul_zero, add_zero] at h1r
          have haA1_0 : eval (upperProf P a 0) A₁ ≠ 0 := by
            have hcl := right_ne_zero_of_mul haH
            rw [eval_clearedUpperEval 0 hA₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          have h2r := (mul_eq_zero.mp h1r.symm).resolve_left haA1_0
          have haL := left_ne_zero_of_mul haH
          rw [map_mul, map_mul, map_mul, eval_rename, eval_rename] at haL
          have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
          have hr0 : eval (upperProf P a r) B₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
              eval (upperProf P a r) B₁₁_1 * eval (a ∘ lowerInitSub 1) G = 0 := by
            field_simp [haA1_1] at h2r; linear_combination h2r
          have hfac : eval (a ∘ lowerInitSub 1) A₁ *
              (eval (upperProf P a 2) B₁₀_0 * eval (upperProf P a r) B₁₁_1 -
                eval (upperProf P a r) B₁₀_0 * eval (upperProf P a 2) B₁₁_1) = 0 := by
            linear_combination eval (upperProf P a r) B₁₁_1 * h2 - eval (upperProf P a 2) B₁₁_1 * hr0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA1_1))
      -- Plug `B₁₀⁰ = C k * B₁₁¹` into `hsum0`: gives `G = C k * A₁`!
      have hG_eq_k : G = C k * A₁ := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
        have hren : rename (lowerInitSub 1) (G - C k * A₁) = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := L01_good * clearedUpperEval P 0 A₁ * clearedUpperEval P 2 B₁₁_1 *
              ∏ m : Fin 5, lowerA4 (polyFn P) m)
            (mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne))
              (clearedUpperEval_ne_zero h 2 hB₁₁_1_deg hB111))
              (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
          rw [map_mul, map_mul, map_prod] at ha
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
          have h2 := hsum0 a (left_ne_zero_of_mul (left_ne_zero_of_mul ha)) haA
          have haB111_2 : eval (upperProf P a 2) B₁₁_1 ≠ 0 := by
            have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
            rw [eval_clearedUpperEval 2 hB₁₁_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          rw [hk, map_mul, eval_C] at h2
          have hfac : eval (upperProf P a 2) B₁₁_1 *
              (k * eval (a ∘ lowerInitSub 1) A₁ - eval (a ∘ lowerInitSub 1) G) = 0 := by
            linear_combination h2
          have h0 := (mul_eq_zero.mp hfac).resolve_left haB111_2
          rw [eval_rename, map_sub, map_mul, eval_C]; linear_combination -h0
        have h0 := MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (hren.trans (map_zero _).symm)
        rw [h0, map_zero]
      -- Restrict `G = C k * A₁` to `S₁` (`G|_{S₁} = 0`, `A₁|_{S₁} ≠ 0`): `k = 0 ⇒ G = 0`, contradicting `hGne`!
      have hA₁_s1 : rename s1Collapse4 A₁ ≠ 0 := fun h0 ↦ hAs1 (by
        rw [hA_eq, map_mul, h0, mul_zero])
      have hG_s1 : rename s1Collapse4 G = 0 := by
        have h1 := congrArg (fun q ↦ evalZeroVar (w3Sub 0) (rename s1Collapse4 q)) hB_eq
        rw [hBs1, map_zero, map_add, map_mul, map_add, map_mul, rename_X,
          show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide, evalZeroVar_X_self, zero_mul, zero_add] at h1
        have hez_G : evalZeroVar (w3Sub 0) (rename s1Collapse4 G) = rename s1Collapse4 G := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
          rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename]
          refine sub_eq_zero.mpr (eval_congr_vars fun u hu ↦ ?_)
          have hne : s1Collapse4 u ≠ w3Sub 0 := fun heq ↦ hG_y0 (by
            have hu0 : u = w3Sub 0 := (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 → u = w3Sub 0) u heq
            exact hu0 ▸ hu)
          exact Function.update_of_ne hne 0 g
        rw [hez_G] at h1; exact h1.symm
      have hkA : C k * rename s1Collapse4 A₁ = 0 := by
        have h1 := congrArg (rename s1Collapse4) hG_eq_k
        rw [hG_s1, map_mul, rename_C] at h1; exact h1.symm
      have hk0 : k = 0 := by
        by_contra hne
        exact mul_ne_zero (show (C k : MvPolynomial NonTop4 K) ≠ 0 by simpa using hne) hA₁_s1 hkA
      exact hGne (by rw [hG_eq_k, hk0, map_zero, zero_mul])
  obtain ⟨hB100, hB111⟩ := hB100_111
  have hB11_z : B₁₁ = 0 := by rw [hB11_eq, hB111, mul_zero]
  have hB1_w23 : B₁ = X w23Sub * B₁₀_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); change B₁ = X (w3Sub 1) * B₁₁ + B₁₀ at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hB₁₀_deg w23Sub); change B₁₀ = X w23Sub * B₁₀_1 + B₁₀_0 at h2
    rw [hB11_z, mul_zero, zero_add] at h1; rw [hB100, add_zero] at h2; exact h1.trans h2
  -- Now use `t²` (`ht_expand ... 2`).2.2:
  -- `B₁(U₀) * (c₀ A₁₀¹(U₂)) = A₁(U₀) * (c₀ B₁₀¹(U₂) + G₀⁰(U₂) + c₁ G₁¹(U₂))`!
  -- Show `G₀⁰ = 0` and `G₁¹ = 0` (`X w23Sub ∣ G`, hence `X w23Sub ∣ P`, contradicting `not_X_dvd_of_allDeg`)!
  have hG00_11 : G₀_0 = 0 ∧ G₁_1 = 0 := by
    let a34 : InitialVertex 4 := w2Init 3 4 (by decide)
    have ha34_L0 : a34 = lowerInitSub 0 w23Sub := by decide
    have ha34_L1 : a34 = lowerInitSub 1 w23Sub := by decide
    have ha34_L2 : a34 = lowerInitSub 2 w23Sub := by decide
    let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
    have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
    have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
    let a034 : InitialVertex 4 := edgeY5 1 2 (by decide)
    have ha034_L1 : a034 = lowerInitSub 1 (w3Sub 1) := by decide
    have ha034_L2 : a034 = lowerInitSub 2 (w3Sub 1) := by decide
    have hG_split : G = G₀ + X (w3Sub 1) * (X w23Sub * G₁_1) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1)); change G = X (w3Sub 1) * G₁ + G₀ at h1
      have h2 := eq_X_mul_pderiv_add_evalZeroVar (hG₁_deg w23Sub); change G₁ = X w23Sub * G₁_1 + G₁_0 at h2
      rw [hG10, add_zero] at h2; rw [h2] at h1; linear_combination h1
    have hA1_y1 : w3Sub 1 ∉ A₁.vars := by
      rw [hA1_w23]
      intro hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hv | hv
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        exact (by decide : w3Sub 1 ≠ w23Sub) hv
      · exact notMem_vars_evalZeroVar (w3Sub 1) A₁ (vars_pderiv_sub _ _ hv)
    have hB1_y1 : w3Sub 1 ∉ B₁.vars := by
      rw [hB1_w23]
      intro hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hv | hv
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        exact (by decide : w3Sub 1 ≠ w23Sub) hv
      · exact notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv)
    have hA101_L0 : rename (lowerInitSub 0) A₁₀_1 ≠ 0 := fun h0 ↦
      hA101_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    have hA101_L1 : rename (lowerInitSub 1) A₁₀_1 ≠ 0 := fun h0 ↦
      hA101_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
    have hA101_L2 : rename (lowerInitSub 2) A₁₀_1 ≠ 0 := fun h0 ↦
      hA101_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
    have hG11_z : G₁_1 = 0 := by
      by_contra hG11_ne
      have hG11_L0 : rename (lowerInitSub 0) G₁_1 ≠ 0 := fun h0 ↦
        hG11_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
      have hG11_L1 : rename (lowerInitSub 1) G₁_1 ≠ 0 := fun h0 ↦
        hG11_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
      let H11 : MvPolynomial (InitialVertex 4) K :=
        L01_good * rename (lowerInitSub 0) G₁_1 * rename (lowerInitSub 1) G₁_1 *
          rename (lowerInitSub 2) A₁ *
          (X a34 : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 0 A₁₀_1
      have hH11 : H11 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good hG11_L0) hG11_L1)
          (hA₁_L_ne 2)) (X_ne_zero a34)) (clearedUpperEval_ne_zero h 0 hA₁₀_1_deg hA101_ne)
      -- First prove `G₀⁰(U₂) + c₁ * G₁¹(U₂) = 0` at any `b` in the good locus with `b a034 ≠ 0`, by varying `e_s = a₁₃₄`!
      have hsum_c1 : ∀ (b : InitialData 4 K), eval b H11 ≠ 0 → b a034 ≠ 0 →
          (∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) →
          eval (upperProf P b 2) G₀_0 * eval (b ∘ lowerInitSub 1) A₁ -
            eval (b ∘ lowerInitSub 1) G * eval (upperProf P b 2) G₁_1 = 0 := by
        intro b hbH hba034 hbA
        rw [map_mul, map_mul, map_mul, map_mul, map_mul] at hbH
        have hbL := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH))))
        have hbG11_0 : eval (b ∘ lowerInitSub 0) G₁_1 ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH))))
          rwa [eval_rename] at this
        have hbA1_2 : eval (b ∘ lowerInitSub 2) A₁ ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH))
          rwa [eval_rename] at this
        have hba34 : b a34 ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul hbH); rwa [eval_X] at this
        have hbA101_0 : eval (upperProf P b 0) A₁₀_1 ≠ 0 := by
          have hcl := right_ne_zero_of_mul hbH
          rw [eval_clearedUpperEval 0 hA₁₀_1_deg b (fun k _ ↦ hbA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hbL' := hbL
        rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hbL'
        have hbA1_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbL'))
        have hbA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbL'))
        have hbG_1 := right_ne_zero_of_mul hbL'
        have hw_U0_w23 : Cube.weight (Fin.insertNth (0 : Fin 5) true w23Sub.1) < 4 := by decide
        have ha034_U0 : (⟨Fin.insertNth (0 : Fin 5) true w23Sub.1, hw_U0_w23⟩ : InitialVertex 4) = a034 := Subtype.ext (by dsimp only; decide)
        have hU0_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
            eval (upperProf P (update b e_s s) 0) Q = eval (upperProf P b 0) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
          · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
            have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
              have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
              simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
            exact update_of_ne hne s b
          · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
            set m := missCoord (Fin.insertNth 0 true u.1)
            have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
              have hup2 : upSlot 0 2 = w3Sub 1 := by decide
              rw [← hup2, ← hm2', ← heq_u]; exact hu)
            rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
            exact lowerZ_update_of_not_mem hMA id b m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
        have hU2_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
            eval (upperProf P (update b e_s s) 2) Q = eval (upperProf P b 2) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
          · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
            have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
              have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
              simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
            exact update_of_ne hne s b
          · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
            set m := missCoord (Fin.insertNth 2 true u.1)
            have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
              have hup0 : upSlot 2 0 = w3Sub 0 := by decide
              rw [← hup0, ← hm0', ← heq_u]; exact hu)
            rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
            exact lowerZ_update_of_not_mem hMA id b m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
        -- Look at `t²` at `update b e_s s` (for `s ≠ 0` and `G(L₀)(s) ≠ 0`): linear in `s`!
        let c₁b := -eval (b ∘ lowerInitSub 1) G / eval (b ∘ lowerInitSub 1) A₁
        let g0_0 := eval (b ∘ lowerInitSub 0) G₀
        let g1_0 := b a34 * eval (b ∘ lowerInitSub 0) G₁_1
        have hg1_0 : g1_0 ≠ 0 := mul_ne_zero hba34 hbG11_0
        let bad_s : Polynomial K := Polynomial.X * (Polynomial.C g0_0 + Polynomial.C g1_0 * Polynomial.X)
        have hbad_s : bad_s ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h0 ↦ hg1_0 (by
          have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0; simpa using h1)
        have hlin := lin_coeffs_eq_zero_outside
          (-g0_0 * (eval (upperProf P b 0) B₁ * eval (upperProf P b 2) A₁₀_1 -
              eval (upperProf P b 0) A₁ * eval (upperProf P b 2) B₁₀_1) -
            eval (b ∘ lowerInitSub 0) A₁ * eval (upperProf P b 0) A₁ *
              (eval (upperProf P b 2) G₀_0 + c₁b * eval (upperProf P b 2) G₁_1))
          (-g1_0 * (eval (upperProf P b 0) B₁ * eval (upperProf P b 2) A₁₀_1 -
              eval (upperProf P b 0) A₁ * eval (upperProf P b 2) B₁₀_1))
          bad_s hbad_s (fun s hs ↦ by
            simp only [bad_s, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
              Polynomial.eval_C] at hs
            have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
            have hg0s : g0_0 + g1_0 * s ≠ 0 := right_ne_zero_of_mul hs
            have hL0s : (update b e_s s ∘ lowerInitSub 0) = update (b ∘ lowerInitSub 0) (w3Sub 1) s := by
              funext u; by_cases hu : u = w3Sub 1
              · subst hu; simp [he_s_L0]
              · have hne : lowerInitSub 0 u ≠ e_s := by rw [he_s_L0]; exact fun h' ↦ hu (lowerInitSub_injective 0 h')
                simp [hu, update_of_ne hne]
            have hL1s : (update b e_s s ∘ lowerInitSub 1) = (b ∘ lowerInitSub 1) :=
              comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) b s
            have hL2s : (update b e_s s ∘ lowerInitSub 2) = update (b ∘ lowerInitSub 2) (w3Sub 0) s := by
              funext u; by_cases hu : u = w3Sub 0
              · subst hu; simp [he_s_L2]
              · have hne : lowerInitSub 2 u ≠ e_s := by rw [he_s_L2]; exact fun h' ↦ hu (lowerInitSub_injective 2 h')
                simp [hu, update_of_ne hne]
            have hA1L0s : eval (update b e_s s ∘ lowerInitSub 0) A₁ = eval (b ∘ lowerInitSub 0) A₁ := by
              rw [hL0s]; exact eval_update_of_notMem (hA1_y1) _ s
            have hGL0s : eval (update b e_s s ∘ lowerInitSub 0) G = g0_0 + g1_0 * s := by
              rw [hL0s, hG_split, map_add, map_mul, map_mul, eval_X, eval_X, update_self,
                Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← ha34_L0]
              rw [eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) G) _ s,
                  eval_update_of_notMem (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))
                    (vars_pderiv_sub _ _ hv)) _ s]
              dsimp only [g0_0, g1_0]; ring
            have hL01s : eval (update b e_s s) L01_good ≠ 0 := by
              rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
                hA1L0s, hGL0s, hL1s]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero hbA1_0 hbA1_1) hg0s) hbG_1
            have hA234s : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update b e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
              intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hm0
              · exact absurd rfl hm1
              · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2s, hA_eq, map_mul, eval_X, update_self]
                have h1 : eval (update (b ∘ lowerInitSub 2) (w3Sub 0) s) A₁ = eval (b ∘ lowerInitSub 2) A₁ :=
                  eval_update_of_notMem (hA₁_y0) _ s
                rw [h1]; exact mul_ne_zero hs0 hbA1_2
              all_goals
                rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                  comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) b s,
                  ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
                exact hbA _
            have h2 := (ht_expand (update b e_s s) hL01s hA234s 2 (Or.inl rfl)).2.2 hA11_z hB11_z hA100 hB100 hG10
            rw [hA1L0s, hGL0s, hL1s, hU0_es B₁ hB₁_y0 hB1_y1 s, hU0_es A₁ hA₁_y0 hA1_y1 s,
              hU2_es A₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hA₁_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) A₁ (vars_pderiv_sub _ _ hv)) s,
              hU2_es B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv)) s,
              hU2_es G₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hG_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) G (by
                  have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                  obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                  · simp at hvw
                  · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw)) s,
              hU2_es G₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hG_y0))
                (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)) s] at h2
            have hmul : eval (b ∘ lowerInitSub 0) A₁ *
                (eval (upperProf P b 0) B₁ * (-(g0_0 + g1_0 * s) / eval (b ∘ lowerInitSub 0) A₁ * eval (upperProf P b 2) A₁₀_1) -
                  eval (upperProf P b 0) A₁ * (-(g0_0 + g1_0 * s) / eval (b ∘ lowerInitSub 0) A₁ * eval (upperProf P b 2) B₁₀_1 +
                    eval (upperProf P b 2) G₀_0 + c₁b * eval (upperProf P b 2) G₁_1)) = 0 := by
              dsimp only [c₁b]; rw [sub_eq_zero.mpr h2, mul_zero]
            field_simp [hbA1_0] at hmul; linear_combination hmul)
        have hdiff0 : eval (upperProf P b 0) B₁ * eval (upperProf P b 2) A₁₀_1 -
            eval (upperProf P b 0) A₁ * eval (upperProf P b 2) B₁₀_1 = 0 :=
          (mul_eq_zero.mp hlin.2).resolve_left (neg_ne_zero.mpr hg1_0)
        have hrem := hlin.1
        rw [hdiff0, mul_zero, zero_sub, neg_eq_zero] at hrem
        have hA1u0_ne : eval (upperProf P b 0) A₁ ≠ 0 := by
          rw [hA1_w23, map_mul, eval_X, upperProf_of_lt P b 0 w23Sub hw_U0_w23, ha034_U0]
          exact mul_ne_zero hba034 hbA101_0
        have hzero := (mul_eq_zero.mp hrem).resolve_left (mul_ne_zero hbA1_0 hA1u0_ne)
        dsimp only [c₁b] at hzero; field_simp [hbA1_1] at hzero; linear_combination hzero
      -- Now vary `a034 = edgeY5 1 2` (`L₁.y₁`, absent from `U₂`!) in `hsum_c1`!
      apply hG11_ne
      refine eq_zero_of_eval_upperProf_zero h 2 G₁_1 (H11 * X a034)
        (mul_ne_zero hH11 (X_ne_zero a034)) fun a haH haA ↦ ?_
      rw [map_mul] at haH
      have haH11 := left_ne_zero_of_mul haH
      have haH11' := haH11
      rw [map_mul, map_mul, map_mul, map_mul, map_mul] at haH11'
      have haL := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH11'))))
      have haG11_0 : eval (a ∘ lowerInitSub 0) G₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH11'))))
        rwa [eval_rename] at this
      have haG11_1 : eval (a ∘ lowerInitSub 1) G₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH11')))
        rwa [eval_rename] at this
      have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH11'))
        rwa [eval_rename] at this
      have haa34 : a a34 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH11'); rwa [eval_X] at this
      have haA101_0 : eval (upperProf P a 0) A₁₀_1 ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH11'
        rw [eval_clearedUpperEval 0 hA₁₀_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
      have haA1_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
      have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
      have haG_0 := right_ne_zero_of_mul (left_ne_zero_of_mul haL)
      have hU2_a034 (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (u : K) :
          eval (upperProf P (update a a034 u) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 2 true v.1) < 4
        · rw [upperProf_of_lt P _ 2 v hw, upperProf_of_lt P _ 2 v hw]
          have hne : (⟨Fin.insertNth 2 true v.1, hw⟩ : InitialVertex 4) ≠ a034 := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
            simp only [Fin.insertNth_apply_same, a034, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne u a
        · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt 2 v hw
          set m := missCoord (Fin.insertNth 2 true v.1)
          have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by
            have hup1 : upSlot 2 1 = w3Sub 1 := by decide
            rw [← hup1, ← hm1', ← heq_v]; exact hv)
          rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a034 u (edgeY5_not_in_lower (by decide) hm1 hne_m)
      have hU0_a034 (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQw23 : w23Sub ∉ Q.vars) (u : K) :
          eval (upperProf P (update a a034 u) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 0 true v.1) < 4
        · rw [upperProf_of_lt P _ 0 v hw, upperProf_of_lt P _ 0 v hw]
          have hw0 : Cube.weight (Fin.insertNth (0 : Fin 5) true w23Sub.1) < 4 := by decide
          have hne : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ a034 := fun heq ↦ by
            have ha034_u0 : (⟨Fin.insertNth (0 : Fin 5) true w23Sub.1, hw0⟩ : InitialVertex 4) = a034 := Subtype.ext (by dsimp only; decide)
            have hv23 : v = w23Sub := Subtype.ext (insertNth_bool_injective 0 true
              (congrArg Subtype.val (heq.trans ha034_u0.symm)))
            exact hQw23 (hv23 ▸ hv)
          exact update_of_ne hne u a
        · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt 0 v hw
          set m := missCoord (Fin.insertNth 0 true v.1)
          have hm1 : m ≠ 1 := fun hm1' ↦ hQy0 (by
            have hup1 : upSlot 0 1 = w3Sub 0 := by decide
            rw [← hup1, ← hm1', ← heq_v]; exact hv)
          have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
            have hup2 : upSlot 0 2 = w3Sub 1 := by decide
            rw [← hup2, ← hm2', ← heq_v]; exact hv)
          rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a034 u (edgeY5_not_in_lower (by decide) hm1 hm2)
      let g0_1 := eval (a ∘ lowerInitSub 1) G₀
      let g1_1 := a a34 * eval (a ∘ lowerInitSub 1) G₁_1
      have hg1_1 : g1_1 ≠ 0 := mul_ne_zero haa34 haG11_1
      let bad_u : Polynomial K := Polynomial.X * (Polynomial.C g0_1 + Polynomial.C g1_1 * Polynomial.X)
      have hbad_u : bad_u ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h0 ↦ hg1_1 (by
        have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0; simpa using h1)
      have hlin_u := lin_coeffs_eq_zero_outside
        (eval (upperProf P a 2) G₀_0 * eval (a ∘ lowerInitSub 1) A₁ - g0_1 * eval (upperProf P a 2) G₁_1)
        (-g1_1 * eval (upperProf P a 2) G₁_1) bad_u hbad_u (fun u hu ↦ by
          simp only [bad_u, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
            Polynomial.eval_C] at hu
          have hu0 : u ≠ 0 := left_ne_zero_of_mul hu
          have hg1u : g0_1 + g1_1 * u ≠ 0 := right_ne_zero_of_mul hu
          have hL0u : (update a a034 u ∘ lowerInitSub 0) = (a ∘ lowerInitSub 0) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a u
          have hL1u : (update a a034 u ∘ lowerInitSub 1) = update (a ∘ lowerInitSub 1) (w3Sub 1) u := by
            funext v; by_cases hv : v = w3Sub 1
            · subst hv; simp [ha034_L1]
            · have hne : lowerInitSub 1 v ≠ a034 := by rw [ha034_L1]; exact fun h' ↦ hv (lowerInitSub_injective 1 h')
              simp [hv, update_of_ne hne]
          have hL2u : (update a a034 u ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 1) u := by
            funext v; by_cases hv : v = w3Sub 1
            · subst hv; simp [ha034_L2]
            · have hne : lowerInitSub 2 v ≠ a034 := by rw [ha034_L2]; exact fun h' ↦ hv (lowerInitSub_injective 2 h')
              simp [hv, update_of_ne hne]
          have hA1L1u : eval (update a a034 u ∘ lowerInitSub 1) A₁ = eval (a ∘ lowerInitSub 1) A₁ := by
            rw [hL1u]; exact eval_update_of_notMem (hA1_y1) _ u
          have hA1L2u : eval (update a a034 u ∘ lowerInitSub 2) A₁ = eval (a ∘ lowerInitSub 2) A₁ := by
            rw [hL2u]; exact eval_update_of_notMem (hA1_y1) _ u
          have hGL1u : eval (update a a034 u ∘ lowerInitSub 1) G = g0_1 + g1_1 * u := by
            rw [hL1u, hG_split, map_add, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← ha34_L1]
            rw [eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) G) _ u,
                eval_update_of_notMem (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))
                  (vars_pderiv_sub _ _ hv)) _ u]
            dsimp only [g0_1, g1_1]; ring
          have hG11L1u : eval (update a a034 u ∘ lowerInitSub 1) G₁_1 = eval (a ∘ lowerInitSub 1) G₁_1 := by
            rw [hL1u]
            exact eval_update_of_notMem (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))
              (vars_pderiv_sub _ _ hv)) _ u
          have hAmu : ∀ m : Fin 5, eval (update a a034 u) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL0u]; exact by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 0
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1L1u, hL1u, eval_X,
                Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
              have h1 := haA 1; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h1
              exact h1
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1L2u, hL2u, eval_X,
                Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
              have h2 := haA 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h2
              exact h2
            all_goals
              rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a u,
                ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
              exact haA _
          have hH11u : eval (update a a034 u) H11 ≠ 0 := by
            rw [map_mul, map_mul, map_mul, map_mul, map_mul]
            refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
            · rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
                hL0u, hA1L1u, hGL1u]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero haA1_0 haA1_1) haG_0) hg1u
            · rw [eval_rename, hL0u]; exact haG11_0
            · rw [eval_rename, hG11L1u]; exact haG11_1
            · rw [eval_rename, hA1L2u]; exact haA1_2
            · rw [eval_X, Function.update_of_ne (by decide : a34 ≠ a034)]; exact haa34
            · rw [eval_clearedUpperEval 0 hA₁₀_1_deg (update a a034 u) (fun k _ ↦ hAmu k)]
              refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAmu k) ?_
              rw [hU0_a034 A₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hA₁_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) A₁ (vars_pderiv_sub _ _ hv))
                (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_deg w23Sub)) u]
              exact haA101_0
          have hsum := hsum_c1 (update a a034 u) hH11u (by simpa using hu0) hAmu
          rw [hA1L1u, hGL1u,
            hU2_a034 G₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hG_y0))
              (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) G (by
                have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                · simp at hvw
                · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw)) u,
            hU2_a034 G₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hG_y0))
              (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)) u] at hsum
          linear_combination hsum)
      exact (mul_eq_zero.mp hlin_u.2).resolve_left (neg_ne_zero.mpr hg1_1)
    have hG00_z : G₀_0 = 0 := by
      by_contra hG00_ne
      have hG_eq_G0 : G = G₀ := by
        rw [hG_split, hG11_z, mul_zero, mul_zero, add_zero]
      have hG00_L0 : rename (lowerInitSub 0) G₀_0 ≠ 0 := fun h0 ↦
        hG00_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
      have hG00_L1 : rename (lowerInitSub 1) G₀_0 ≠ 0 := fun h0 ↦
        hG00_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
      let H00 : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) A₁₀_1 * rename (lowerInitSub 0) G₀_0 *
          rename (lowerInitSub 1) A₁₀_1 * rename (lowerInitSub 1) G₀_0 *
          rename (lowerInitSub 2) A₁₀_1 *
          (X e_s : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 0 A₁
      have hH00 : H00 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA101_L0 hG00_L0)
          hA101_L1) hG00_L1) hA101_L2) (X_ne_zero e_s)) (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)
      apply hG00_ne
      refine eq_zero_of_eval_upperProf_zero h 2 G₀_0 H00 hH00 fun a haH haA ↦ ?_
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
      have haA101_0 : eval (a ∘ lowerInitSub 0) A₁₀_1 ≠ 0 := by
        have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
        rwa [eval_rename] at this
      have haG00_0 : eval (a ∘ lowerInitSub 0) G₀_0 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
        rwa [eval_rename] at this
      have haA101_1 : eval (a ∘ lowerInitSub 1) A₁₀_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
        rwa [eval_rename] at this
      have haG00_1 : eval (a ∘ lowerInitSub 1) G₀_0 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
        rwa [eval_rename] at this
      have haA101_2 : eval (a ∘ lowerInitSub 2) A₁₀_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
        rwa [eval_rename] at this
      have haes : a e_s ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_X] at this
      have haA1_u0 : eval (upperProf P a 0) A₁ ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 0 hA₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      -- Vary `a34 = w2Init 3 4` (`L₀.w₂₃ = L₁.w₂₃ = L₂.w₂₃`, NOT in `U₀.dir, U₂.dir, L₃, L₄`!):
      have ha34_not_L : ∀ m : Fin 5, m = 3 ∨ m = 4 → ∀ u : NonTop4, lowerInitSub m u ≠ a34 := by
        intro m hm u heq
        have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
        simp only [lowerInitSub_val, Fin.insertNth_apply_same] at hbit
        rcases hm with rfl | rfl <;> (simp only [a34, w2Init] at hbit; exact Bool.noConfusion hbit)
      have hU_a34 (r : Fin 5) (hr : r = 0 ∨ r = 2) (Q : MvPolynomial NonTop4 K)
          (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (v : K) :
          eval (upperProf P (update a a34 v) r) Q = eval (upperProf P a r) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
        · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
          have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ a34 := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
            simp only [Fin.insertNth_apply_same] at h1
            rcases hr with rfl | rfl <;> (simp only [a34, w2Init] at h1; exact Bool.noConfusion h1)
          exact update_of_ne hne v a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
          set m := missCoord (Fin.insertNth r true u.1)
          have hm34 : m = 3 ∨ m = 4 := by
            by_contra hnot; push Not at hnot
            rcases hr with rfl | rfl
            · rcases fin5_cases m with hm | hm | hm | hm | hm
              · exact hne_m hm
              · exact hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← hm, ← heq_u]; exact hu)
              · exact hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm, ← heq_u]; exact hu)
              · exact hnot.1 hm
              · exact hnot.2 hm
            · rcases fin5_cases m with hm | hm | hm | hm | hm
              · exact hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← hm, ← heq_u]; exact hu)
              · exact hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← hm, ← heq_u]; exact hu)
              · exact hne_m hm
              · exact hnot.1 hm
              · exact hnot.2 hm
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a34 v (ha34_not_L m hm34)
      let g00_0 := eval (a ∘ lowerInitSub 0) G₀_0
      let g01_0 := eval (a ∘ lowerInitSub 0) (pderiv w23Sub G₀)
      let g00_1 := eval (a ∘ lowerInitSub 1) G₀_0
      let g01_1 := eval (a ∘ lowerInitSub 1) (pderiv w23Sub G₀)
      let bad_v : Polynomial K :=
        Polynomial.X * (Polynomial.C g00_0 + Polynomial.C g01_0 * Polynomial.X) *
          (Polynomial.C g00_1 + Polynomial.C g01_1 * Polynomial.X)
      have hbad_v : bad_v ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
        · intro h0; exact haG00_0 (by simpa using congrArg (fun r : Polynomial K ↦ r.eval 0) h0)
        · intro h0; exact haG00_1 (by simpa using congrArg (fun r : Polynomial K ↦ r.eval 0) h0)
      have hlin_v := lin_coeffs_eq_zero_outside
        (-g00_0 * (eval (upperProf P a 0) B₁ * eval (upperProf P a 2) A₁₀_1 -
            eval (upperProf P a 0) A₁ * eval (upperProf P a 2) B₁₀_1))
        (-g01_0 * (eval (upperProf P a 0) B₁ * eval (upperProf P a 2) A₁₀_1 -
            eval (upperProf P a 0) A₁ * eval (upperProf P a 2) B₁₀_1) -
          eval (a ∘ lowerInitSub 0) A₁₀_1 * eval (upperProf P a 0) A₁ * eval (upperProf P a 2) G₀_0)
        bad_v hbad_v (fun v hv ↦ by
          simp only [bad_v, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
            Polynomial.eval_C] at hv
          have hv0 : v ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
          have hgv0 : g00_0 + g01_0 * v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
          have hgv1 : g00_1 + g01_1 * v ≠ 0 := right_ne_zero_of_mul hv
          have hLv (m : Fin 5) (hm : a34 = lowerInitSub m w23Sub) :
              (update a a34 v ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) w23Sub v := by
            funext u; by_cases hu : u = w23Sub
            · subst hu; simp [hm]
            · have hne : lowerInitSub m u ≠ a34 := by rw [hm]; exact fun h' ↦ hu (lowerInitSub_injective m h')
              simp [hu, update_of_ne hne]
          have hA1Lv (m : Fin 5) (hm : a34 = lowerInitSub m w23Sub) :
              eval (update a a34 v ∘ lowerInitSub m) A₁ = v * eval (a ∘ lowerInitSub m) A₁₀_1 := by
            rw [hLv m hm, hA1_w23, map_mul, eval_X, update_self]; congr 1
            exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_deg w23Sub)) _ v
          have hGLv (m : Fin 5) (hm : a34 = lowerInitSub m w23Sub) :
              eval (update a a34 v ∘ lowerInitSub m) G =
                eval (a ∘ lowerInitSub m) G₀_0 + eval (a ∘ lowerInitSub m) (pderiv w23Sub G₀) * v := by
            rw [hLv m hm, hG_eq_G0]
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG₀_deg w23Sub)]
            rw [map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG₀_deg w23Sub)) _ v,
              eval_update_of_notMem (notMem_vars_evalZeroVar w23Sub G₀) _ v]
            ring
          have hL01v : eval (update a a34 v) L01_good ≠ 0 := by
            rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
              hA1Lv 0 ha34_L0, hA1Lv 1 ha34_L1, hGLv 0 ha34_L0, hGLv 1 ha34_L1]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv0 haA101_0) (mul_ne_zero hv0 haA101_1)) hgv0) hgv1
          have hA234v : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update a a34 v) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hm0
            · exact absurd rfl hm1
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1Lv 2 ha34_L2, hLv 2 ha34_L2,
                eval_X, Function.update_of_ne (by decide : w3Sub 0 ≠ w23Sub), Function.comp_apply, ← he_s_L2]
              exact mul_ne_zero haes (mul_ne_zero hv0 haA101_2)
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              have hc : (update a a34 v ∘ lowerInitSub 3) = (a ∘ lowerInitSub 3) := by
                funext u; dsimp only [Function.comp_apply]
                exact Function.update_of_ne (ha34_not_L 3 (Or.inl rfl) u) v a
              rw [hc]; simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 3
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              have hc : (update a a34 v ∘ lowerInitSub 4) = (a ∘ lowerInitSub 4) := by
                funext u; dsimp only [Function.comp_apply]
                exact Function.update_of_ne (ha34_not_L 4 (Or.inr rfl) u) v a
              rw [hc]; simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
          have h2 := (ht_expand (update a a34 v) hL01v hA234v 2 (Or.inl rfl)).2.2 hA11_z hB11_z hA100 hB100 hG10
          dsimp only [pA1, pB1, pG] at h2
          change eval (upperProf P (update a a34 v) 0) B₁ * (_ * eval (upperProf P (update a a34 v) 2) A₁₀_1) = eval (upperProf P (update a a34 v) 0) A₁ * (_ * eval (upperProf P (update a a34 v) 2) B₁₀_1 + eval (upperProf P (update a a34 v) 2) G₀_0 + _ * eval (upperProf P (update a a34 v) 2) G₁_1) at h2
          rw [hG11_z, map_zero, mul_zero, add_zero, hA1Lv 0 ha34_L0, hGLv 0 ha34_L0,
            hU_a34 0 (Or.inl rfl) B₁ hB₁_y0 hB1_y1 v, hU_a34 0 (Or.inl rfl) A₁ hA₁_y0 hA1_y1 v,
            hU_a34 2 (Or.inr rfl) A₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hA₁_y0))
              (fun hv' ↦ notMem_vars_evalZeroVar (w3Sub 1) A₁ (vars_pderiv_sub _ _ hv')) v,
            hU_a34 2 (Or.inr rfl) B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
              (fun hv' ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv')) v,
            hU_a34 2 (Or.inr rfl) G₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hG_y0))
              (fun hv' ↦ notMem_vars_evalZeroVar (w3Sub 1) G (by
                have hsub := vars_aeval_sub _ _ hv'; simp only [Finset.mem_biUnion] at hsub
                obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                · simp at hvw
                · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw)) v] at h2
          have hmul : (v * eval (a ∘ lowerInitSub 0) A₁₀_1) *
              (eval (upperProf P a 0) B₁ * (-(g00_0 + g01_0 * v) / (v * eval (a ∘ lowerInitSub 0) A₁₀_1) * eval (upperProf P a 2) A₁₀_1) -
                eval (upperProf P a 0) A₁ * (-(g00_0 + g01_0 * v) / (v * eval (a ∘ lowerInitSub 0) A₁₀_1) * eval (upperProf P a 2) B₁₀_1 +
                  eval (upperProf P a 2) G₀_0)) = 0 := by
            dsimp only [g00_0, g01_0]; rw [sub_eq_zero.mpr h2, mul_zero]
          field_simp [hv0, haA101_0] at hmul; linear_combination hmul)
      have hdiff0 : eval (upperProf P a 0) B₁ * eval (upperProf P a 2) A₁₀_1 -
          eval (upperProf P a 0) A₁ * eval (upperProf P a 2) B₁₀_1 = 0 :=
        (mul_eq_zero.mp hlin_v.1).resolve_left (neg_ne_zero.mpr haG00_0)
      have hrem := hlin_v.2
      rw [hdiff0, mul_zero, zero_sub, neg_eq_zero] at hrem
      exact (mul_eq_zero.mp hrem).resolve_left (mul_ne_zero haA101_0 haA1_u0)
    exact ⟨hG00_z, hG11_z⟩
  -- Now `X w23Sub ∣ topASub P` and `X w23Sub ∣ topBSub P`, contradicting `not_X_dvd_of_allDeg`!
  obtain ⟨hG00_z, hG11_z⟩ := hG00_11
  have hG_w23 : G = X w23Sub * pderiv w23Sub G₀ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1)); change G = X (w3Sub 1) * G₁ + G₀ at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hG₁_deg w23Sub); change G₁ = X w23Sub * G₁_1 + G₁_0 at h2
    have h3 := eq_X_mul_pderiv_add_evalZeroVar (hG₀_deg w23Sub); change G₀ = X w23Sub * G₀_1 + G₀_0 at h3
    rw [hG10, hG11_z, mul_zero, add_zero] at h2
    rw [h2, mul_zero, zero_add] at h1
    rw [hG00_z, add_zero] at h3
    exact h1.trans h3
  exact absurd (not_X_dvd_of_allDeg h w23Sub
    (Q₁ := X (w3Sub 0) * A₁₀_1) (Q₂ := X (w3Sub 0) * B₁₀_1 + pderiv w23Sub G₀)
    (by rw [hA_eq, hA1_w23]; ring) (by rw [hB_eq, hB1_w23, hG_w23]; ring)) (fun x ↦ x)

set_option maxHeartbeats 2400000 in
private theorem branchIIa_not_two_D_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA100_ne : evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) ≠ 0) :
    ∀ r₁ r₂ : Fin 5, (r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4) → (r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4) →
      r₁ ≠ r₂ → ¬ (pD P r₁ = 0 ∧ pD P r₂ = 0) := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have hA₁_s1 : rename s1Collapse4 A₁ ≠ 0 := by
    intro h0; apply hAs1
    rw [hA_eq, map_mul, h0, mul_zero]
  have hB₁_s1 : rename s1Collapse4 B₁ = 0 := by
    have h1 : rename s1Collapse4 (topBSub P) = X (w3Sub 0) * rename s1Collapse4 B₁ + rename s1Collapse4 G := by
      rw [hB_eq, map_add, map_mul, rename_X, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide]
    rw [hBs1] at h1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    have hev0 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 0)) h1
    have hev1 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 1)) h1
    simp only [map_zero, map_add, map_mul, eval_X, update_self, zero_mul, one_mul, zero_add] at hev0 hev1
    have hnot_s1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (update g (w3Sub 0) t) (rename s1Collapse4 Q) = eval g (rename s1Collapse4 Q) := by
      rw [eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      have hne : s1Collapse4 u ≠ w3Sub 0 := by
        intro heq
        have hu0 : u = w3Sub 0 := (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 → u = w3Sub 0) u heq
        exact hQ (hu0 ▸ hu)
      exact Function.update_of_ne hne t g
    rw [hnot_s1 G hG_y0 0] at hev0
    rw [hnot_s1 B₁ hB₁_y0 1, hnot_s1 G hG_y0 1] at hev1
    linear_combination -hev1 + hev0
  let D (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval P r A₁₀_0 * rename (lowerInitSub 1) A₁ -
      clearedUpperEval P r A₁₁_1 * rename (lowerInitSub 1) G
  have heval_D (r : Fin 5) (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval a (D r) = (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        (eval (upperProf P a r) A₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
          eval (upperProf P a r) A₁₁_1 * eval (a ∘ lowerInitSub 1) G) := by
    simp only [D, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval r hA₁₀_0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₁₁_1_deg a (fun k _ ↦ haA k)]
    ring
  intro r₁ r₂ hr₁ hr₂ hne ⟨hDr₁, hDr₂⟩
  have hA111_ne : A₁₁_1 ≠ 0 := fun h0 ↦ by
    have hcl0 : clearedUpperEval P r₁ (0 : MvPolynomial NonTop4 K) = 0 := by
      unfold clearedUpperEval; rw [MvPolynomial.support_zero, Finset.sum_empty]
    have hDr₁' : D r₁ = clearedUpperEval P r₁ A₁₀_0 * rename (lowerInitSub 1) A₁ := by
      dsimp only [D]; rw [h0, hcl0, zero_mul, sub_zero]
    exact mul_ne_zero (clearedUpperEval_ne_zero h r₁ hA₁₀_0_deg hA100_ne) (hA₁_L_ne 1) (hDr₁'.symm.trans hDr₁)
  -- From `D r = 0`, `A₁₀⁰ / A₁₁¹` is independent of all four `y₀, y₁, y₂, y₃`!
  have hW_A100 : ∀ j : Fin 4, pairWronskian A₁₀_0 A₁₁_1 (w3Sub j) = 0 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [pairWronskian,
        pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ A₁₀_0.vars from hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)),
        pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ A₁₁_1.vars from hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0))]
    · by_cases hj1 : j = 1
      · subst hj1
        have hny1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 1 ∉ Q.vars) :
            w3Sub 1 ∉ (evalZeroVar w23Sub Q).vars ∧ w3Sub 1 ∉ (pderiv w23Sub Q).vars :=
          ⟨fun hv ↦ by
            have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
            obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
            · simp at hvw
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw),
           fun hv ↦ hQ (vars_pderiv_sub _ _ hv)⟩
        simp [pairWronskian,
          pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ A₁₀_0.vars from (hny1 A₁₀ (notMem_vars_evalZeroVar (w3Sub 1) A₁)).1),
          pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ A₁₁_1.vars from (hny1 A₁₁ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)))).2)]
      · have hj23 : j = 2 ∨ j = 3 := by rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all
        -- Move `edgeY5 r₁ m` where `upSlot r₁ m = w3Sub j` (`m ∈ {2, 3, 4} \ {r₁}`):
        have hex_m : ∃ m : Fin 5, (m = 2 ∨ m = 3 ∨ m = 4) ∧ m ≠ r₁ ∧ upSlot r₁ m = w3Sub j := by
          rcases hr₁ with rfl | rfl | rfl <;> rcases hj23 with rfl | rfl
          · exact ⟨3, Or.inr (Or.inl rfl), by decide, by decide⟩
          · exact ⟨4, Or.inr (Or.inr rfl), by decide, by decide⟩
          · exact ⟨2, Or.inl rfl, by decide, by decide⟩
          · exact ⟨4, Or.inr (Or.inr rfl), by decide, by decide⟩
          · exact ⟨2, Or.inl rfl, by decide, by decide⟩
          · exact ⟨3, Or.inr (Or.inl rfl), by decide, by decide⟩
        obtain ⟨m, hm, hmr₁, hup_eq⟩ := hex_m
        have hlt : r₁ < m ∨ m < r₁ := lt_or_gt_of_ne hmr₁.symm
        let e_rm : InitialVertex 4 := if h' : r₁ < m then edgeY5 r₁ m h'.ne else edgeY5 m r₁ (lt_of_le_of_ne (not_lt.mp h') hmr₁).ne
        have he_rm_bit (k : Fin 5) : e_rm.1 k = decide (k ≠ r₁ ∧ k ≠ m) := by
          dsimp only [e_rm]; split_ifs with h'
          · simp [edgeY5_val]
          · simp [edgeY5_val, and_comm]
        have he_rm_not_L (k : Fin 5) (hkr : k ≠ r₁) (hkm : k ≠ m) : ∀ u : NonTop4, lowerInitSub k u ≠ e_rm := by
          intro u heq
          have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 k) heq
          rw [lowerInitSub_val, Fin.insertNth_apply_same, he_rm_bit] at hbit
          simp [hkr, hkm] at hbit
        let s_rm : NonTop4 := ⟨lagW3 (dIdx m r₁), lagW3_ne_top4V _⟩
        have he_rm_Lm : e_rm = lowerInitSub m s_rm := by
          apply Subtype.ext; funext k; rw [he_rm_bit, lowerInitSub_val]
          by_cases hkm : k = m
          · subst hkm; simp [Fin.insertNth_apply_same]
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkm
            rw [Fin.insertNth_apply_succAbove]
            have hiff : m.succAbove i = r₁ ↔ i = dIdx m r₁ :=
              ⟨fun h1 ↦ Fin.succAbove_right_injective (h1.trans (succAbove_dIdx hmr₁.symm).symm),
               fun hi ↦ by rw [hi, succAbove_dIdx hmr₁.symm]⟩
            by_cases hi : i = dIdx m r₁
            · have hr := hiff.mpr hi; rw [hr]; simp [s_rm, lagW3, hi]
            · have hr : m.succAbove i ≠ r₁ := fun h1 ↦ hi (hiff.mp h1); simp [s_rm, lagW3, hi, hr, Fin.succAbove_ne, top4V]
        have hW_rm : rename (lowerInitSub m) (wronskianSub P s_rm) ≠ 0 := fun h0 ↦
          wronskianSub_ne_zero h.irreducible h.fullSupport hMA s_rm
            (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
        let Hw : MvPolynomial (InitialVertex 4) K :=
          rename (lowerInitSub 1) A₁ * rename (lowerInitSub m) (wronskianSub P s_rm)
        have hHw : Hw ≠ 0 := mul_ne_zero (hA₁_L_ne 1) hW_rm
        refine eq_zero_of_eval_upperProf_zero h r₁ (pairWronskian A₁₀_0 A₁₁_1 (w3Sub j)) Hw hHw fun a haH haA ↦ ?_
        rw [map_mul] at haH
        let Gbad := rename (lowerInitSub 1) A₁ * (∏ k : Fin 5, lowerA4 (polyFn P) k)
        have haGbad : eval a Gbad ≠ 0 := by
          dsimp only [Gbad]; rw [map_mul, map_prod]
          exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)
        obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
          exists_two_lowerZ_of_wronskian hMA he_rm_Lm a (right_ne_zero_of_mul haH) Gbad haGbad
        have hUr_upd (t : K) : upperProf P (update a e_rm t) r₁ =
            update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t) m) := by
          funext u; by_cases hu : u = w3Sub j
          · subst hu; rw [update_self, ← hup_eq, upperProf_upSlot P _ hmr₁]
          · rw [update_of_ne hu]
            by_cases hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4
            · rw [upperProf_of_lt P _ r₁ u hw, upperProf_of_lt P _ r₁ u hw]
              have hne' : (⟨Fin.insertNth r₁ true u.1, hw⟩ : InitialVertex 4) ≠ e_rm := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r₁) heq
                dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), he_rm_bit] at h1; simp at h1
              exact update_of_ne hne' t a
            · obtain ⟨heq_u, hne_k⟩ := eq_upSlot_of_not_lt r₁ u hw
              set k := missCoord (Fin.insertNth r₁ true u.1)
              have hkm : k ≠ m := fun hkm' ↦ hu (heq_u.trans (by rw [hkm', hup_eq]))
              rw [heq_u, upperProf_upSlot P _ hne_k, upperProf_upSlot P _ hne_k]
              exact lowerZ_update_of_not_mem hMA id a k e_rm t (he_rm_not_L k hne_k hkm)
        have hr₁_ne1 : (1 : Fin 5) ≠ r₁ := by rcases hr₁ with rfl | rfl | rfl <;> decide
        have hm_ne1 : (1 : Fin 5) ≠ m := by rcases hm with rfl | rfl | rfl <;> decide
        have hL1_const (t : K) : (update a e_rm t ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) := by
          funext u; dsimp only [Function.comp_apply]
          exact Function.update_of_ne (he_rm_not_L 1 hr₁_ne1 hm_ne1 u) t a
        have hrel (t : K) (hAt : ∀ k : Fin 5, eval (update a e_rm t) (lowerA4 (polyFn P) k) ≠ 0) :
            eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t) m)) A₁₀_0 *
              eval (a ∘ lowerInitSub 1) A₁ =
            eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t) m)) A₁₁_1 *
              eval (a ∘ lowerInitSub 1) G := by
          have hD0 := congrArg (MvPolynomial.eval (update a e_rm t)) hDr₁
          rw [map_zero, heval_D r₁ _ hAt, hUr_upd t, hL1_const t] at hD0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_left
            (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAt k))
        have h1 := hrel t₁ fun k ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₁))) k (Finset.mem_univ k)
        have h2 := hrel t₂ fun k ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₂))) k (Finset.mem_univ k)
        have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
          have := left_ne_zero_of_mul haH; rwa [eval_rename] at this
        have hcross : eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₁) m)) A₁₀_0 *
            eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₂) m)) A₁₁_1 =
          eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₂) m)) A₁₀_0 *
            eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₁) m)) A₁₁_1 := by
          have hfac : eval (a ∘ lowerInitSub 1) A₁ *
              (eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₁) m)) A₁₀_0 *
                eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₂) m)) A₁₁_1 -
              eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₂) m)) A₁₀_0 *
                eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₁) m)) A₁₁_1) = 0 := by
            linear_combination eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₂) m)) A₁₁_1 * h1 -
              eval (update (upperProf P a r₁) (w3Sub j) (lowerZ P id (update a e_rm t₁) m)) A₁₁_1 * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA1_1)
        exact eval_pairWronskian_eq_zero_of_two_points (hA₁₀_0_deg (w3Sub j)) (hA₁₁_1_deg (w3Sub j))
          (upperProf P a r₁) hzne hcross
  -- Eliminate `y₀..y₃` in `(A₁₀⁰, A₁₁¹)` via `substY`, obtaining pure direct-coord equalities with `L₁`!
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ A₁₁_1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hA111_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ hall g)
  let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦
      if u = w3Sub 0 then C (g₀ (w3Sub 0))
      else if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3))
      else X u) Q
  have hsubstY_rel : substY A₁₀_0 * A₁₁_1 = substY A₁₁_1 * A₁₀_0 ∧ substY A₁₁_1 ≠ 0 := by
    have hev_s (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
        eval g (substY Q) =
          eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
            (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
      unfold substY; rw [eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
      by_cases h0 : u = w3Sub 0
      · subst h0; simp
      · by_cases h1 : u = w3Sub 1
        · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
        · by_cases h2 : u = w3Sub 2
          · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
          · by_cases h3 : u = w3Sub 3
            · subst h3; simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                show w3Sub 3 ≠ w3Sub 2 by decide]
            · simp [h0, h1, h2, h3, update_of_ne]
    have hBne : substY A₁₁_1 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, hev_s] at hev
      simpa [update_eq_self] using hev)
    refine ⟨?_, hBne⟩
    let B1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₁₁_1
    let B2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₁₁_1
    let B3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₁₁_1
    have hB1 : B1 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs with hu <;> simp [hu])
    have hB2 : B2 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    have hB3 : B3 ≠ 0 := fun h0 ↦ hg₀ (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp_all)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := B1 * B2 * B3) (mul_ne_zero (mul_ne_zero hB1 hB2) hB3) fun g hnz ↦ ?_)
    rw [map_mul, map_mul] at hnz
    let g1 := update g (w3Sub 3) (g₀ (w3Sub 3))
    let g2 := update g1 (w3Sub 2) (g₀ (w3Sub 2))
    let g3 := update g2 (w3Sub 1) (g₀ (w3Sub 1))
    have hne1 : eval g1 A₁₁_1 ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h1
      convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g1, hu, update_of_ne]
    have hne2 : eval g2 A₁₁_1 ≠ 0 := by
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h2
      convert h2 using 3; funext u
      by_cases h2u : u = w3Sub 2
      · subst h2u; simp [g2, g1]
      · by_cases h3u : u = w3Sub 3
        · subst h3u; simp [g2, g1, show w3Sub 3 ≠ w3Sub 2 by decide]
        · simp [g2, g1, h2u, h3u, update_of_ne]
    have hne3 : eval g3 A₁₁_1 ≠ 0 := by
      have h3 := right_ne_zero_of_mul hnz; rw [eval_aeval_eq] at h3
      convert h3 using 3; funext u
      by_cases h1u : u = w3Sub 1
      · subst h1u; simp [g3, g2, g1]
      · by_cases h2u : u = w3Sub 2
        · subst h2u; simp [g3, g2, g1, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3u : u = w3Sub 3
          · subst h3u; simp [g3, g2, g1, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [g3, g2, g1, h1u, h2u, h3u, update_of_ne]
    have hc1 := cross_update_of_pairWronskian_zero (hA₁₀_0_deg (w3Sub 3)) (hA₁₁_1_deg (w3Sub 3)) (hW_A100 3) g (g₀ (w3Sub 3))
    have hc2 := cross_update_of_pairWronskian_zero (hA₁₀_0_deg (w3Sub 2)) (hA₁₁_1_deg (w3Sub 2)) (hW_A100 2) g1 (g₀ (w3Sub 2))
    have hc3 := cross_update_of_pairWronskian_zero (hA₁₀_0_deg (w3Sub 1)) (hA₁₁_1_deg (w3Sub 1)) (hW_A100 1) g2 (g₀ (w3Sub 1))
    have hc4 := cross_update_of_pairWronskian_zero (hA₁₀_0_deg (w3Sub 0)) (hA₁₁_1_deg (w3Sub 0)) (hW_A100 0) g3 (g₀ (w3Sub 0))
    have h12 : eval g2 A₁₀_0 * eval g A₁₁_1 = eval g2 A₁₁_1 * eval g A₁₀_0 := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g1 A₁₁_1 * (eval g2 A₁₀_0 * eval g A₁₁_1 - eval g2 A₁₁_1 * eval g A₁₀_0) = 0 by
        linear_combination eval g A₁₁_1 * hc2 + eval g2 A₁₁_1 * hc1)).resolve_left hne1)
    have h13 : eval g3 A₁₀_0 * eval g A₁₁_1 = eval g3 A₁₁_1 * eval g A₁₀_0 := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g2 A₁₁_1 * (eval g3 A₁₀_0 * eval g A₁₁_1 - eval g3 A₁₁_1 * eval g A₁₀_0) = 0 by
        linear_combination eval g A₁₁_1 * hc3 + eval g3 A₁₁_1 * h12)).resolve_left hne2)
    have h14 : eval g (substY A₁₀_0) * eval g A₁₁_1 = eval g (substY A₁₁_1) * eval g A₁₀_0 := by
      rw [hev_s, hev_s]
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show eval g3 A₁₁_1 * (eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₁₀_0 * eval g A₁₁_1 -
            eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₁₁_1 * eval g A₁₀_0) = 0 by
          linear_combination eval g A₁₁_1 * hc4 + eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₁₁_1 * h13)).resolve_left hne3)
    rw [map_sub, map_mul, map_mul]; linear_combination h14
  let dirEmb (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
    else ⟨fun _ ↦ false, by decide⟩
  have hw_of_substY (Q : MvPolynomial NonTop4 K) (r : Fin 5) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
      Cube.weight (Fin.insertNth r true u.1) < 4 := by
    have hmv := vars_aeval_sub _ Q hu; simp only [Finset.mem_biUnion] at hmv
    obtain ⟨w, _, huw⟩ := hmv
    have hne4 : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
      split_ifs at huw with h0 h1 h2 h3
      · simp at huw
      · simp at huw
      · simp at huw
      · simp at huw
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw; subst huw; exact ⟨h0, h1, h2, h3⟩
    by_contra hge
    obtain ⟨heq_u, _⟩ := eq_upSlot_of_not_lt r u hge
    have h4 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      rw [heq_u]; exact upSlot_mem_w3Sub r (missCoord (Fin.insertNth r true u.1))
    rcases h4 with h4 | h4 | h4 | h4
    · exact hne4.1 h4
    · exact hne4.2.1 h4
    · exact hne4.2.2.1 h4
    · exact hne4.2.2.2 h4
  have hkill_L1 (r : Fin 5) (hDr : D r = 0) (v : NonTop4) (hbit : (lowerInitSub 1 v).1 r = false) :
      pairWronskian G A₁ v = 0 := by
    have hdir : rename (dirEmb r) (substY A₁₀_0) * rename (lowerInitSub 1) A₁ =
        rename (dirEmb r) (substY A₁₁_1) * rename (lowerInitSub 1) G := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (∏ k : Fin 5, lowerA4 (polyFn P) k) * clearedUpperEval P r A₁₁_1)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_L_ne k)
          (clearedUpperEval_ne_zero h r hA₁₁_1_deg hA111_ne)) fun a ha ↦ ?_)
      rw [map_mul, map_prod] at ha
      have haA : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
        (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) k (Finset.mem_univ k)
      have haA111 : eval (upperProf P a r) A₁₁_1 ≠ 0 := by
        have hcl := right_ne_zero_of_mul ha
        rw [eval_clearedUpperEval r hA₁₁_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hD0 := congrArg (MvPolynomial.eval a) hDr
      rw [map_zero, heval_D r a haA] at hD0
      have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
      have he1 := congrArg (MvPolynomial.eval (upperProf P a r)) hsubstY_rel.1
      rw [map_mul, map_mul] at he1
      have hev_d (Q : MvPolynomial NonTop4 K) :
          eval (upperProf P a r) (substY Q) = eval a (rename (dirEmb r) (substY Q)) := by
        rw [eval_rename]; refine eval_congr_vars fun u hu ↦ ?_
        have hw := hw_of_substY Q r hu; simp [upperProf_of_lt P a r u hw, dirEmb, hw]
      rw [map_sub, map_mul, map_mul, ← hev_d A₁₀_0, ← hev_d A₁₁_1, eval_rename, eval_rename]
      have hfac : eval (upperProf P a r) A₁₁_1 *
          (eval (upperProf P a r) (substY A₁₀_0) * eval (a ∘ lowerInitSub 1) A₁ -
            eval (upperProf P a r) (substY A₁₁_1) * eval (a ∘ lowerInitSub 1) G) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 1) A₁ * he1 + eval (upperProf P a r) (substY A₁₁_1) * hrel
      exact (mul_eq_zero.mp hfac).resolve_left haA111
    have he_not_r (Q : MvPolynomial NonTop4 K) : lowerInitSub 1 v ∉ (rename (dirEmb r) (substY Q)).vars := by
      intro hmem
      obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename (dirEmb r) (substY Q) hmem)
      have hbt : (dirEmb r u).1 r = true := by simp [dirEmb, hw_of_substY Q r hu]
      rw [hue] at hbt; exact Bool.noConfusion (hbt.symm.trans hbit)
    have hByr_ne : rename (dirEmb r) (substY A₁₁_1) ≠ 0 := by
      intro h0; apply hsubstY_rel.2
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
      let a : InitialData 4 K := fun w ↦
        if hbt : w.1 r = true then
          let v4 : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
          if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
        else 0
      have hev := congrArg (MvPolynomial.eval a) h0; rw [map_zero, eval_rename] at hev
      have hfn : ∀ u ∈ (substY A₁₁_1).vars, (a ∘ dirEmb r) u = g u := fun u hu ↦ by
        have hw := hw_of_substY A₁₁_1 r hu
        simp only [Function.comp_apply, dirEmb, hw, ↓reduceDIte]
        have hbt : (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) r = true :=
          Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true u.1
        have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) (r.succAbove i)) = u.1 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r true u.1 i
        dsimp only [a]; rw [dif_pos hbt]
        have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) (r.succAbove i)) ≠ top4V := by rw [hv4]; exact u.2
        rw [dif_neg htop]; exact congrArg g (Subtype.ext hv4)
      rwa [eval_congr_vars hfn] at hev
    have hren_W : rename (lowerInitSub 1) (pairWronskian G A₁ v) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := rename (dirEmb r) (substY A₁₁_1)) hByr_ne fun a haB ↦ ?_
      have h1 := congrArg (MvPolynomial.eval (update a (lowerInitSub 1 v) 1)) hdir
      have h0 := congrArg (MvPolynomial.eval (update a (lowerInitSub 1 v) 0)) hdir
      simp only [map_mul] at h1 h0
      have hrc (Q : MvPolynomial NonTop4 K) (t : K) :
          eval (update a (lowerInitSub 1 v) t) (rename (dirEmb r) (substY Q)) =
            eval a (rename (dirEmb r) (substY Q)) :=
        eval_congr_vars fun w hw' ↦ Function.update_of_ne (fun heq ↦ by subst heq; exact he_not_r Q hw') t a
      have hL1u (t : K) : (update a (lowerInitSub 1 v) t ∘ lowerInitSub 1) = update (a ∘ lowerInitSub 1) v t := by
        funext u; by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Function.update_of_ne (fun heq ↦ huv (lowerInitSub_injective 1 heq))]
      rw [hrc A₁₀_0 1, hrc A₁₁_1 1, eval_rename, eval_rename, eval_rename, eval_rename, hL1u 1] at h1
      rw [hrc A₁₀_0 0, hrc A₁₁_1 0, eval_rename, eval_rename, eval_rename, eval_rename, hL1u 0] at h0
      rw [eval_rename] at haB
      have hcross : eval (update (a ∘ lowerInitSub 1) v 1) G * eval (update (a ∘ lowerInitSub 1) v 0) A₁ =
          eval (update (a ∘ lowerInitSub 1) v 0) G * eval (update (a ∘ lowerInitSub 1) v 1) A₁ := by
        have hfac : eval (a ∘ dirEmb r) (substY A₁₁_1) *
            (eval (update (a ∘ lowerInitSub 1) v 1) G * eval (update (a ∘ lowerInitSub 1) v 0) A₁ -
              eval (update (a ∘ lowerInitSub 1) v 0) G * eval (update (a ∘ lowerInitSub 1) v 1) A₁) = 0 := by
          linear_combination eval (update (a ∘ lowerInitSub 1) v 0) A₁ * h1.symm -
            eval (update (a ∘ lowerInitSub 1) v 1) A₁ * h0.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haB)
      rw [eval_rename]
      exact eval_pairWronskian_eq_zero_of_two_points (hG_deg v) (hA₁_deg v)
        (a ∘ lowerInitSub 1) one_ne_zero hcross
    exact MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (hren_W.trans (map_zero _).symm)
  -- Now EVERY `v ∈ {u₂, u₃, w₁₂, w₁₃, w₂₃}` EXCEPT at most ONE `w_pair ∈ {w₁₂, w₁₃, w₂₃}` has `pairWronskian G A₁ v = 0`!
  have hW_u2 : pairWronskian G A₁ (w1Sub 2) = 0 := by
    have hbit : (lowerInitSub 1 (w1Sub 2)).1 r₁ = false ∨ (lowerInitSub 1 (w1Sub 2)).1 r₂ = false := by
      rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    rcases hbit with h1 | h2
    · exact hkill_L1 r₁ hDr₁ (w1Sub 2) h1
    · exact hkill_L1 r₂ hDr₂ (w1Sub 2) h2
  have hW_u3 : pairWronskian G A₁ (w1Sub 3) = 0 := by
    have hbit : (lowerInitSub 1 (w1Sub 3)).1 r₁ = false ∨ (lowerInitSub 1 (w1Sub 3)).1 r₂ = false := by
      rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    rcases hbit with h1 | h2
    · exact hkill_L1 r₁ hDr₁ (w1Sub 3) h1
    · exact hkill_L1 r₂ hDr₂ (w1Sub 3) h2
  have hW_pair : ∃ (w_keep w_a w_b : NonTop4),
      (w_keep = w12Sub ∨ w_keep = w13Sub ∨ w_keep = w23Sub) ∧
      (∀ w : NonTop4, (w = w12Sub ∨ w = w13Sub ∨ w = w23Sub) ↔ w = w_keep ∨ w = w_a ∨ w = w_b) ∧
      w_a ≠ w_keep ∧ w_b ≠ w_keep ∧ w_a ≠ w_b ∧
      pairWronskian G A₁ w_a = 0 ∧ pairWronskian G A₁ w_b = 0 := by
    rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨w12Sub, w13Sub, w23Sub, Or.inl rfl, by decide, by decide, by decide, by decide,
        hkill_L1 3 hDr₂ w13Sub (by decide), hkill_L1 2 hDr₁ w23Sub (by decide)⟩
    · exact ⟨w13Sub, w12Sub, w23Sub, Or.inr (Or.inl rfl), by decide, by decide, by decide, by decide,
        hkill_L1 4 hDr₂ w12Sub (by decide), hkill_L1 2 hDr₁ w23Sub (by decide)⟩
    · exact ⟨w12Sub, w13Sub, w23Sub, Or.inl rfl, by decide, by decide, by decide, by decide,
        hkill_L1 3 hDr₁ w13Sub (by decide), hkill_L1 2 hDr₂ w23Sub (by decide)⟩
    · exact absurd rfl hne
    · exact ⟨w23Sub, w12Sub, w13Sub, Or.inr (Or.inr rfl), by decide, by decide, by decide, by decide,
        hkill_L1 4 hDr₂ w12Sub (by decide), hkill_L1 3 hDr₁ w13Sub (by decide)⟩
    · exact ⟨w13Sub, w12Sub, w23Sub, Or.inr (Or.inl rfl), by decide, by decide, by decide, by decide,
        hkill_L1 4 hDr₁ w12Sub (by decide), hkill_L1 2 hDr₂ w23Sub (by decide)⟩
    · exact ⟨w23Sub, w12Sub, w13Sub, Or.inr (Or.inr rfl), by decide, by decide, by decide, by decide,
        hkill_L1 4 hDr₁ w12Sub (by decide), hkill_L1 3 hDr₂ w13Sub (by decide)⟩
    · exact absurd rfl hne
  obtain ⟨w_keep, w_a, w_b, hwk_mem, h3eq, hwa_ne, hwb_ne, hwab_ne, hWa, hWb⟩ := hW_pair
  -- Collapse `(u₂, u₃ → u₁)` and `(w_a, w_b → w_keep)` in 4 steps using `cross_update_of_pairWronskian_zero`!
  let s1K (u : NonTop4) : NonTop4 :=
    if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 1
    else if u = w_a ∨ u = w_b then w_keep
    else u
  let swapW (u : NonTop4) : NonTop4 :=
    if u = w12Sub then w_keep else if u = w_keep then w12Sub else u
  have hswap_inv : ∀ u, swapW (swapW u) = u := fun u ↦ by
    dsimp only [swapW]; split_ifs <;> simp_all
  have hs1K_eq : ∀ u, s1K u = swapW (s1Collapse4 u) := fun u ↦
    s1K_eq_swapW_s1Collapse4_aux w_keep w_a w_b hwk_mem
      ((h3eq w_a).mpr (Or.inr (Or.inl rfl))) ((h3eq w_b).mpr (Or.inr (Or.inr rfl)))
      hwa_ne hwb_ne hwab_ne u
  have hG_s1 : rename s1Collapse4 G = 0 := by
    have h1 := congrArg (rename s1Collapse4) hB_eq
    rw [hBs1, map_add, map_mul, hB₁_s1, mul_zero, zero_add] at h1; exact h1.symm
  have hG_s1K : rename s1K G = 0 := by
    have hfun : s1K = swapW ∘ s1Collapse4 := funext hs1K_eq
    rw [hfun, ← MvPolynomial.rename_rename, hG_s1, map_zero]
  have hA1_s1K : rename s1K A₁ ≠ 0 := by
    intro h0; apply hA₁_s1
    have hfun : s1K = swapW ∘ s1Collapse4 := funext hs1K_eq
    rw [hfun, ← MvPolynomial.rename_rename] at h0
    have h1 := congrArg (rename swapW) h0
    rw [MvPolynomial.rename_rename, map_zero] at h1
    have hid : swapW ∘ swapW = id := funext hswap_inv
    rwa [hid, MvPolynomial.rename_id] at h1
  -- Step 4 variables `w1Sub 2 → w1Sub 1`, `w1Sub 3 → w1Sub 1`, `w_a → w_keep`, `w_b → w_keep`:
  let f1 (u : NonTop4) : NonTop4 := if u = w1Sub 2 then w1Sub 1 else u
  let f2 (u : NonTop4) : NonTop4 := if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 1 else u
  let f3 (u : NonTop4) : NonTop4 :=
    if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 1 else if u = w_a then w_keep else u
  have hA1_ne_f (f : NonTop4 → NonTop4) (hf : ∀ u, s1K (f u) = s1K u) : rename f A₁ ≠ 0 := by
    intro h0; apply hA1_s1K
    have h1 := congrArg (rename s1K) h0
    rw [MvPolynomial.rename_rename, map_zero] at h1
    rwa [show s1K ∘ f = s1K from funext hf] at h1
  have hstep_f (f : NonTop4 → NonTop4) (v_src v_dst : NonTop4)
      (hW : pairWronskian G A₁ v_src = 0)
      (hsrc_ne : ∀ u, u ≠ v_src → f u ≠ v_src) (hf_src : f v_src = v_src) :
      rename (fun u ↦ if u = v_src then v_dst else f u) G * rename f A₁ =
        rename (fun u ↦ if u = v_src then v_dst else f u) A₁ * rename f G := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
    have hupd : (g ∘ fun u ↦ if u = v_src then v_dst else f u) = update (g ∘ f) v_src (g v_dst) := by
      funext u; by_cases hu : u = v_src <;> simp [hu, update_of_ne]
    rw [hupd]
    have hc := cross_update_of_pairWronskian_zero (hG_deg v_src) (hA₁_deg v_src) hW (g ∘ f) (g v_dst)
    linear_combination hc
  have hne_u23 : ∀ u : NonTop4, u ≠ w1Sub 2 → u ≠ w1Sub 2 := fun _ h ↦ h
  have hwa_mem : w_a = w12Sub ∨ w_a = w13Sub ∨ w_a = w23Sub := (h3eq w_a).mpr (Or.inr (Or.inl rfl))
  have hwb_mem : w_b = w12Sub ∨ w_b = w13Sub ∨ w_b = w23Sub := (h3eq w_b).mpr (Or.inr (Or.inr rfl))
  have hw_ne123 : w_a ≠ w1Sub 1 ∧ w_b ≠ w1Sub 1 ∧ w_keep ≠ w1Sub 2 ∧ w_keep ≠ w1Sub 3 := by
    rcases hwk_mem with hwk | hwk | hwk <;> rcases hwa_mem with hwa | hwa | hwa <;> rcases hwb_mem with hwb | hwb | hwb <;>
      rw [hwk, hwa, hwb] <;> decide
  have h1_not_ab : ¬ (w1Sub 1 = w_a ∨ w1Sub 1 = w_b) := fun h' ↦
    h'.elim (fun h1 ↦ hw_ne123.1 h1.symm) (fun h2 ↦ hw_ne123.2.1 h2.symm)
  have hwk_not_23 : ¬ (w_keep = w1Sub 2 ∨ w_keep = w1Sub 3) := fun h' ↦
    h'.elim hw_ne123.2.2.1 hw_ne123.2.2.2
  have hwk_not_ab : ¬ (w_keep = w_a ∨ w_keep = w_b) := fun h' ↦
    h'.elim (fun h1 ↦ hwa_ne h1.symm) (fun h2 ↦ hwb_ne h2.symm)
  have hA1_f1 : rename f1 A₁ ≠ 0 := hA1_ne_f f1 fun u ↦ by
    dsimp only [f1, s1K]
    by_cases h2 : u = w1Sub 2
    · rw [if_pos h2, if_pos (Or.inl h2), if_neg (by decide), if_neg h1_not_ab]
    · rw [if_neg h2]
  have hA1_f2 : rename f2 A₁ ≠ 0 := hA1_ne_f f2 fun u ↦ by
    dsimp only [f2, s1K]
    by_cases h23 : u = w1Sub 2 ∨ u = w1Sub 3
    · rw [if_pos h23, if_pos h23, if_neg (by decide), if_neg h1_not_ab]
    · rw [if_neg h23]
  have hA1_f3 : rename f3 A₁ ≠ 0 := hA1_ne_f f3 fun u ↦ by
    dsimp only [f3, s1K]
    by_cases h23 : u = w1Sub 2 ∨ u = w1Sub 3
    · rw [if_pos h23, if_pos h23, if_neg (by decide), if_neg h1_not_ab]
    · rw [if_neg h23, if_neg h23]
      by_cases ha : u = w_a
      · rw [if_pos ha, if_pos (Or.inl ha), if_neg hwk_not_23, if_neg hwk_not_ab]
      · rw [if_neg ha, if_neg h23]
  have hr1 : rename f1 G * A₁ = rename f1 A₁ * G := by
    have h1 := hstep_f id (w1Sub 2) (w1Sub 1) hW_u2 (fun _ h ↦ h) rfl
    simpa [f1, MvPolynomial.rename_id] using h1
  have hr2 : rename f2 G * rename f1 A₁ = rename f2 A₁ * rename f1 G := by
    have h2 := hstep_f f1 (w1Sub 3) (w1Sub 1) hW_u3
      (fun u hu ↦ by dsimp only [f1]; split_ifs <;> [decide; exact hu])
      (by dsimp only [f1]; rw [if_neg (by decide)])
    have heqf : (fun u ↦ if u = w1Sub 3 then w1Sub 1 else f1 u) = f2 := funext fun u ↦ by
      dsimp only [f1, f2]
      by_cases h3 : u = w1Sub 3
      · rw [if_pos h3, if_pos (Or.inr h3)]
      · by_cases h2 : u = w1Sub 2
        · rw [if_neg h3, if_pos h2, if_pos (Or.inl h2)]
        · rw [if_neg h3, if_neg h2, if_neg (fun h' ↦ h'.elim h2 h3)]
    rwa [heqf] at h2
  have hwa_ne123 : w_a ≠ w1Sub 1 ∧ w_a ≠ w1Sub 2 ∧ w_a ≠ w1Sub 3 := by
    rcases hwa_mem with hwa | hwa | hwa <;> rw [hwa] <;> decide
  have hwb_ne123 : w_b ≠ w1Sub 1 ∧ w_b ≠ w1Sub 2 ∧ w_b ≠ w1Sub 3 := by
    rcases hwb_mem with hwb | hwb | hwb <;> rw [hwb] <;> decide
  have hr3 : rename f3 G * rename f2 A₁ = rename f3 A₁ * rename f2 G := by
    have h3 := hstep_f f2 w_a w_keep hWa
      (fun u hu ↦ by dsimp only [f2]; split_ifs <;> [exact hwa_ne123.1.symm; exact hu])
      (by dsimp only [f2]; rw [if_neg (fun h' ↦ h'.elim hwa_ne123.2.1 hwa_ne123.2.2)])
    have heqf : (fun u ↦ if u = w_a then w_keep else f2 u) = f3 := funext fun u ↦ by
      dsimp only [f2, f3]
      by_cases ha : u = w_a
      · rw [if_pos ha, if_neg (by subst ha; exact fun h' ↦ h'.elim hwa_ne123.2.1 hwa_ne123.2.2), if_pos ha]
      · rw [if_neg ha]
        by_cases h23 : u = w1Sub 2 ∨ u = w1Sub 3
        · rw [if_pos h23, if_pos h23]
        · rw [if_neg h23, if_neg h23, if_neg ha]
    rwa [heqf] at h3
  have hr4 : rename s1K G * rename f3 A₁ = rename s1K A₁ * rename f3 G := by
    have h4 := hstep_f f3 w_b w_keep hWb
      (fun u hu ↦ by dsimp only [f3]; split_ifs <;> [exact hwb_ne123.1.symm; exact hwb_ne.symm; exact hu])
      (by dsimp only [f3]; rw [if_neg (fun h' ↦ h'.elim hwb_ne123.2.1 hwb_ne123.2.2), if_neg hwab_ne.symm])
    have heqf : (fun u ↦ if u = w_b then w_keep else f3 u) = s1K := funext fun u ↦ by
      dsimp only [f3, s1K]
      by_cases hb : u = w_b
      · rw [if_pos hb, if_neg (by subst hb; exact fun h' ↦ h'.elim hwb_ne123.2.1 hwb_ne123.2.2), if_pos (Or.inr hb)]
      · rw [if_neg hb]
        by_cases h23 : u = w1Sub 2 ∨ u = w1Sub 3
        · rw [if_pos h23, if_pos h23]
        · rw [if_neg h23, if_neg h23]
          by_cases ha : u = w_a
          · rw [if_pos ha, if_pos (Or.inl ha)]
          · rw [if_neg ha, if_neg (fun h' ↦ h'.elim ha hb)]
    rwa [heqf] at h4
  rw [hG_s1K, zero_mul] at hr4
  have hf3_0 : rename f3 G = 0 := (mul_eq_zero.mp hr4.symm).resolve_left hA1_s1K
  rw [hf3_0, zero_mul] at hr3
  have hf2_0 : rename f2 G = 0 := (mul_eq_zero.mp hr3.symm).resolve_left hA1_f3
  rw [hf2_0, zero_mul] at hr2
  have hf1_0 : rename f1 G = 0 := (mul_eq_zero.mp hr2.symm).resolve_left hA1_f2
  rw [hf1_0, zero_mul] at hr1
  exact hGne ((mul_eq_zero.mp hr1.symm).resolve_left hA1_f1)

set_option maxHeartbeats 1200000 in
private theorem branchIIa_D4_zero_quad_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hW1 : pairWronskian (pB1 P) (pA1 P) (w3Sub 1) = 0)
    (hW2 : pairWronskian (pB1 P) (pA1 P) (w3Sub 2) = 0)
    (hW_B100_2 : pairWronskian (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) (w3Sub 2) = 0)
    (r i_bit j_bit : Fin 5) (hr : r = 1 ∨ r = 2 ∨ r = 3)
    (hij : i_bit ≠ j_bit) (hi0 : i_bit ≠ 0) (hj0 : j_bit ≠ 0) (hi_ne4 : i_bit ≠ 4) (hj_ne4 : j_bit ≠ 4)
    (hi_ner : i_bit ≠ r) (hj_ner : j_bit ≠ r)
    (F' G' : MvPolynomial NonTop4 K)
    (hF'd : ∀ v, F'.degreeOf v ≤ 1) (hG'd : ∀ v, G'.degreeOf v ≤ 1)
    (hF'y0 : w3Sub 0 ∉ F'.vars) (hG'y0 : w3Sub 0 ∉ G'.vars)
    (hG'ne : G' ≠ 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq_r : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) (pB1 P) * eval (upperProf P a r) G' =
        eval (upperProf P a r) F' * eval (upperProf P a 0) (pA1 P)) :
    let Bₐ := evalZeroVar (w3Sub 3) (pB1 P); let B_b := pderiv (w3Sub 3) (pB1 P)
    let Aₐ := evalZeroVar (w3Sub 3) (pA1 P); let A_b := pderiv (w3Sub 3) (pA1 P)
    let F'ₐ := evalZeroVar (w3Sub 3) F'; let F'_b := pderiv (w3Sub 3) F'
    let G'ₐ := evalZeroVar (w3Sub 3) G'; let G'_b := pderiv (w3Sub 3) G'
    ∀ a : InitialData 4 K, (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'ₐ = eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) Aₐ) ∧
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'_b + eval (upperProf P a 0) B_b * eval (upperProf P a r) G'ₐ =
        eval (upperProf P a r) F'_b * eval (upperProf P a 0) Aₐ + eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) A_b) ∧
      (eval (upperProf P a 0) B_b * eval (upperProf P a r) G'_b = eval (upperProf P a r) F'_b * eval (upperProf P a 0) A_b) := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  set Bₐ := evalZeroVar (w3Sub 3) B₁; set B_b := pderiv (w3Sub 3) B₁
  set Aₐ := evalZeroVar (w3Sub 3) A₁; set A_b := pderiv (w3Sub 3) A₁
  have hBₐ_deg : ∀ v, Bₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB_b_deg : ∀ v, B_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hAₐ_deg : ∀ v, Aₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA_b_deg : ∀ v, A_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB1_sp : B₁ = X (w3Sub 3) * B_b + Bₐ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 3))
  have hA1_sp : A₁ = X (w3Sub 3) * A_b + Aₐ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 3))
  have hmob_quad (c₀ c₁ c₂ p q u v : K) (hdet : p * v - q * u ≠ 0)
      (hQ : Polynomial.C c₀ * (Polynomial.C u + Polynomial.C v * Polynomial.X) ^ 2 +
        Polynomial.C c₁ * (Polynomial.C p + Polynomial.C q * Polynomial.X) * (Polynomial.C u + Polynomial.C v * Polynomial.X) +
        Polynomial.C c₂ * (Polynomial.C p + Polynomial.C q * Polynomial.X) ^ 2 = 0) :
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    set X₁ : Polynomial K := Polynomial.C u + Polynomial.C v * Polynomial.X
    set X₂ : Polynomial K := Polynomial.C p + Polynomial.C q * Polynomial.X
    by_cases hv : v = 0
    · have hqu : q * u ≠ 0 := by rwa [hv, mul_zero, zero_sub, neg_ne_zero] at hdet
      have hq : q ≠ 0 := left_ne_zero_of_mul hqu
      have hu : u ≠ 0 := right_ne_zero_of_mul hqu
      have hX₁ : X₁ = Polynomial.C u := by simp [X₁, hv]
      have hX₂_ne : X₂ ≠ 0 := fun h0 ↦ hq (by simpa [X₂] using congrArg (fun r : Polynomial K ↦ r.coeff 1) h0)
      have hev := congrArg (fun r : Polynomial K ↦ r.eval (-p / q)) hQ
      have hX2_0 : X₂.eval (-p / q) = 0 := by simp [X₂]; field_simp [hq]; ring
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_zero, hX₁, hX2_0, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at hev
      have hc₀ : c₀ = 0 := (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hu)
      rw [hc₀, map_zero, zero_mul, zero_add] at hQ
      have hfac : X₂ * (Polynomial.C c₁ * X₁ + Polynomial.C c₂ * X₂) = 0 := by linear_combination hQ
      have hlin := (mul_eq_zero.mp hfac).resolve_left hX₂_ne
      have hev2 := congrArg (fun r : Polynomial K ↦ r.eval (-p / q)) hlin
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        hX₁, hX2_0, mul_zero, add_zero] at hev2
      have hc₁ : c₁ = 0 := (mul_eq_zero.mp hev2).resolve_right hu
      rw [hc₁, map_zero, zero_mul, zero_add] at hlin
      have hc₂ : c₂ = 0 := by
        have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hlin
        simpa [X₂] using (mul_eq_zero.mp (by simpa [X₂] using h1 : c₂ * q = 0)).resolve_right hq
      exact ⟨hc₀, hc₁, hc₂⟩
    · have hX₁_ne : X₁ ≠ 0 := fun h0 ↦ hv (by simpa [X₁] using congrArg (fun r : Polynomial K ↦ r.coeff 1) h0)
      have hX1_0 : X₁.eval (-u / v) = 0 := by simp [X₁]; field_simp [hv]; ring
      have hX2_v : X₂.eval (-u / v) = (p * v - q * u) / v := by simp [X₂]; field_simp [hv]; ring
      have hX2_ne : X₂.eval (-u / v) ≠ 0 := by rw [hX2_v]; exact div_ne_zero hdet hv
      have hev := congrArg (fun r : Polynomial K ↦ r.eval (-u / v)) hQ
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_zero, hX1_0, mul_zero, zero_pow two_ne_zero, zero_add] at hev
      have hc₂ : c₂ = 0 := (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hX2_ne)
      rw [hc₂, map_zero, zero_mul, add_zero] at hQ
      have hfac : X₁ * (Polynomial.C c₀ * X₁ + Polynomial.C c₁ * X₂) = 0 := by linear_combination hQ
      have hlin := (mul_eq_zero.mp hfac).resolve_left hX₁_ne
      have hev2 := congrArg (fun r : Polynomial K ↦ r.eval (-u / v)) hlin
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        hX1_0, mul_zero, zero_add] at hev2
      have hc₁ : c₁ = 0 := (mul_eq_zero.mp hev2).resolve_right hX2_ne
      rw [hc₁, map_zero, zero_mul, add_zero] at hlin
      have hc₀ : c₀ = 0 := by
        have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hlin
        exact (mul_eq_zero.mp (by simpa [X₁] using h1 : c₀ * v = 0)).resolve_right hv
      exact ⟨hc₀, hc₁, hc₂⟩
  let e : InitialVertex 4 := w2Init i_bit j_bit hij
  have he_bit (m : Fin 5) : e.1 m = decide (m = i_bit ∨ m = j_bit) := by dsimp only [e, w2Init]
  have he_not_L (m : Fin 5) (hm : m = i_bit ∨ m = j_bit) : ∀ u : NonTop4, lowerInitSub m u ≠ e := by
    intro u heq; have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
    rw [lowerInitSub_val, Fin.insertNth_apply_same, he_bit] at hb; simp [hm] at hb
  let s4 : NonTop4 := ⟨fun k ↦ e.1 ((4 : Fin 5).succAbove k), fun htop ↦ by
    have h4 : Cube.weight (fun k : Fin 4 ↦ e.1 ((4 : Fin 5).succAbove k)) = 4 := by rw [htop]; decide
    have hsum : Cube.weight e.1 = (if e.1 4 then 1 else 0) +
        Cube.weight (fun k : Fin 4 ↦ e.1 ((4 : Fin 5).succAbove k)) :=
      cube_weight_succAbove 4 e.1
    exact absurd e.2 (by omega)⟩
  have he_L4 : e = lowerInitSub 4 s4 := by
    apply Subtype.ext; funext m; rw [lowerInitSub_val]
    by_cases hm4 : m = 4
    · subst hm4; rw [Fin.insertNth_apply_same, he_bit]; simp [hi_ne4.symm, hj_ne4.symm]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm4; rw [Fin.insertNth_apply_succAbove]
  have hW4_ne : rename (lowerInitSub 4) (wronskianSub P s4) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA s4
      (MvPolynomial.rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  -- It suffices to check the three equalities on the dense open set where `rename (lowerInitSub 4) (wronskianSub P s4) ≠ 0`,
  -- wait: the conclusion is pointwise for `a`, so prove the 3 cleared polynomial identities first?
  set F'ₐ := evalZeroVar (w3Sub 3) F'
  set F'_b := pderiv (w3Sub 3) F'
  set G'ₐ := evalZeroVar (w3Sub 3) G'
  set G'_b := pderiv (w3Sub 3) G'
  have hF'sp : F' = X (w3Sub 3) * F'_b + F'ₐ := eq_X_mul_pderiv_add_evalZeroVar (hF'd (w3Sub 3))
  have hG'sp : G' = X (w3Sub 3) * G'_b + G'ₐ := eq_X_mul_pderiv_add_evalZeroVar (hG'd (w3Sub 3))
  have hF'a_y3 : w3Sub 3 ∉ F'ₐ.vars := notMem_vars_evalZeroVar (w3Sub 3) F'
  have hF'b_y3 : w3Sub 3 ∉ F'_b.vars := notMem_vars_pderiv_of_degreeOf_le_one (hF'd (w3Sub 3))
  have hG'a_y3 : w3Sub 3 ∉ G'ₐ.vars := notMem_vars_evalZeroVar (w3Sub 3) G'
  have hG'b_y3 : w3Sub 3 ∉ G'_b.vars := notMem_vars_pderiv_of_degreeOf_le_one (hG'd (w3Sub 3))
  have h3poly :
      clearedUpperEval P 0 Bₐ * clearedUpperEval P r G'ₐ =
        clearedUpperEval P r F'ₐ * clearedUpperEval P 0 Aₐ ∧
      clearedUpperEval P 0 Bₐ * clearedUpperEval P r G'_b +
        clearedUpperEval P 0 B_b * clearedUpperEval P r G'ₐ =
        clearedUpperEval P r F'_b * clearedUpperEval P 0 Aₐ +
          clearedUpperEval P r F'ₐ * clearedUpperEval P 0 A_b ∧
      clearedUpperEval P 0 B_b * clearedUpperEval P r G'_b =
        clearedUpperEval P r F'_b * clearedUpperEval P 0 A_b := by
    let Hw := Gopen * clearedUpperEval P 0 A₁ * clearedUpperEval P r G' *
      rename (lowerInitSub 4) (wronskianSub P s4) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hHw : Hw ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne))
        (clearedUpperEval_ne_zero h r hG'd hG'ne)) hW4_ne)
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    have hpt (a : InitialData 4 K) (haH : eval a Hw ≠ 0) :
        (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'ₐ -
          eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) Aₐ = 0) ∧
        (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'_b +
          eval (upperProf P a 0) B_b * eval (upperProf P a r) G'ₐ -
          (eval (upperProf P a r) F'_b * eval (upperProf P a 0) Aₐ +
            eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) A_b) = 0) ∧
        (eval (upperProf P a 0) B_b * eval (upperProf P a r) G'_b -
          eval (upperProf P a r) F'_b * eval (upperProf P a 0) A_b = 0) := by
      rw [map_mul, map_mul, map_mul, map_mul, map_prod] at haH
      have haW : eval (a ∘ lowerInitSub 4) (wronskianSub P s4) ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_rename] at this
      let Gbad := Gopen * clearedUpperEval P 0 A₁ * clearedUpperEval P r G' * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have haGbad : eval a Gbad ≠ 0 := by
        dsimp only [Gbad]; rw [map_mul, map_mul, map_mul, map_prod]
        exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul haH)) (right_ne_zero_of_mul haH)
      -- Write `lowerZ P id (update a e t) 4 = (p + q t) / (u + v t)` with `p v - q u ≠ 0`!
      let g4 := a ∘ lowerInitSub 4
      let u := eval g4 (evalZeroVar s4 (topASub P))
      let v := eval g4 (pderiv s4 (topASub P))
      let p := -eval g4 (evalZeroVar s4 (topBSub P))
      let q := -eval g4 (pderiv s4 (topBSub P))
      have hdet : p * v - q * u ≠ 0 := by
        intro h0; apply haW
        have hW0 : eval (update g4 s4 0) (wronskianSub P s4) = eval g4 (wronskianSub P s4) :=
          eval_update_of_notMem (notMem_vars_wronskianSub hMA s4) g4 0
        rw [← hW0, wronskianSub, map_sub, map_mul, map_mul,
          ← eval_evalZeroVar s4 (topASub P) g4, ← eval_evalZeroVar s4 (topBSub P) g4,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA s4)) g4 0,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA s4)) g4 0]
        dsimp only [p, q, u, v] at h0; linear_combination -h0
      have hZ4_t (t : K) : lowerZ P id (update a e t) 4 = (p + q * t) / (u + v * t) := by
        rw [lowerZ_id_eq hMA]
        have hL4 : (update a e t ∘ lowerInitSub 4) = update g4 s4 t := by
          funext w; dsimp only [Function.comp_apply, g4]; by_cases hw : w = s4
          · subst hw; rw [← he_L4, update_self, update_self]
          · rw [Function.update_of_ne (fun heq ↦ hw (lowerInitSub_injective 4 (heq.trans he_L4))) t a,
              Function.update_of_ne hw t (a ∘ lowerInitSub 4)]; rfl
        rw [hL4, eval_update_linear (degreeOf_topASub_le_one hMA s4),
          eval_update_linear (degreeOf_topBSub_le_one hMA s4)]
        dsimp only [p, q, u, v]; ring
      -- Define univariate polynomial `badP` for `Gbad (update a e t)`:
      let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e then Polynomial.X else Polynomial.C (a w)) Gbad
      have hbadP_eval (t : K) : Polynomial.eval t badP = eval (update a e t) Gbad := by
        dsimp only [badP]
        induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f w ih =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]
          by_cases hw : w = e <;> simp [hw]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ haGbad (by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e)) h0
        rw [hbadP_eval, update_eq_self, Polynomial.eval_zero] at hev; exact hev)
      let c₀ := eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'ₐ -
        eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) Aₐ
      let c₁ := eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'_b +
        eval (upperProf P a 0) B_b * eval (upperProf P a r) G'ₐ -
        (eval (upperProf P a r) F'_b * eval (upperProf P a 0) Aₐ +
          eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) A_b)
      let c₂ := eval (upperProf P a 0) B_b * eval (upperProf P a r) G'_b -
        eval (upperProf P a r) F'_b * eval (upperProf P a 0) A_b
      let Qpoly : Polynomial K :=
        Polynomial.C c₀ * (Polynomial.C u + Polynomial.C v * Polynomial.X) ^ 2 +
        Polynomial.C c₁ * (Polynomial.C p + Polynomial.C q * Polynomial.X) * (Polynomial.C u + Polynomial.C v * Polynomial.X) +
        Polynomial.C c₂ * (Polynomial.C p + Polynomial.C q * Polynomial.X) ^ 2
      have hQ0 : Qpoly = 0 := poly_eq_zero_of_eval_zero_outside Qpoly badP hbadP_ne fun t ht ↦ by
        have htGbad : eval (update a e t) Gbad ≠ 0 := by
          have hsub : Polynomial.eval t badP = eval (update a e t) Gbad := by
            dsimp only [badP]
            induction Gbad using MvPolynomial.induction_on with
            | C c => simp
            | add f g hf hg => simp [hf, hg]
            | mul_X f w ih =>
              simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]
              by_cases hw : w = e <;> simp [hw]
          rwa [← hsub]
        rw [map_mul, map_mul, map_mul, map_prod] at htGbad
        have htG := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul htGbad))
        have htA : ∀ m : Fin 5, eval (update a e t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
          (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul htGbad)) m (Finset.mem_univ m)
        have htA0 : eval (upperProf P (update a e t) 0) A₁ ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul htGbad))
          rw [eval_clearedUpperEval 0 hA₁_deg _ (fun k _ ↦ htA k)] at hcl; exact right_ne_zero_of_mul hcl
        have htG'r : eval (upperProf P (update a e t) r) G' ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul htGbad)
          rw [eval_clearedUpperEval r hG'd _ (fun k _ ↦ htA k)] at hcl; exact right_ne_zero_of_mul hcl
        have huv_ne : u + v * t ≠ 0 := by
          have hA4 := htA 4; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at hA4
          have hL4 : (update a e t ∘ lowerInitSub 4) = update g4 s4 t := by
            funext w; dsimp only [Function.comp_apply, g4]; by_cases hw : w = s4
            · subst hw; rw [← he_L4, update_self, update_self]
            · rw [Function.update_of_ne (fun heq ↦ hw (lowerInitSub_injective 4 (heq.trans he_L4))) t a,
                Function.update_of_ne hw t (a ∘ lowerInitSub 4)]; rfl
          rw [hL4, eval_update_linear (degreeOf_topASub_le_one hMA s4)] at hA4
          dsimp only [u, v]; rwa [mul_comm v t]
        have hcross := heq_r (update a e t) htG htA
        -- On `U₀`, `e` moves ONLY `Z_r` (dead in `B₁, A₁`!) and `Z₄ = U₀.y₃`!
        have hU0_t : eval (upperProf P (update a e t) 0) B₁ *
            eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) A₁ =
          eval (upperProf P (update a e t) 0) A₁ *
            eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) B₁ := by
          have hup0 (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
              eval (upperProf P (update a e t) 0) Q =
                eval (update (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4))
                  (upSlot 0 r) (lowerZ P id (update a e t) r)) Q := by
            refine eval_congr_vars fun w hw' ↦ ?_
            by_cases hwr : w = upSlot 0 r
            · subst hwr; rw [update_self, upperProf_upSlot P _ (by rcases hr with rfl | rfl | rfl <;> decide)]
            · rw [update_of_ne hwr]
              by_cases hw3 : w = w3Sub 3
              · subst hw3; rw [update_self, show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot P _ (by decide)]
              · rw [update_of_ne hw3]
                by_cases hwt : Cube.weight (Fin.insertNth 0 true w.1) < 4
                · rw [upperProf_of_lt P _ 0 w hwt, upperProf_of_lt P _ 0 w hwt]
                  have hne' : (⟨Fin.insertNth 0 true w.1, hwt⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
                    have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                    dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), he_bit] at h1
                    simp [hi0.symm, hj0.symm] at h1
                  exact update_of_ne hne' t a
                · obtain ⟨heq_w, hne_m⟩ := eq_upSlot_of_not_lt 0 w hwt
                  set m := missCoord (Fin.insertNth 0 true w.1)
                  have hm_mem : m = i_bit ∨ m = j_bit := by
                    by_contra hnot; push Not at hnot
                    have hm_ner : m ≠ r := fun h' ↦ hwr (heq_w.trans (by rw [h']))
                    have hm_ne4 : m ≠ 4 := fun h' ↦ hw3 (heq_w.trans (by rw [h']; decide))
                    have h5 : m = 0 ∨ m = r ∨ m = i_bit ∨ m = j_bit ∨ m = 4 :=
                      fin5_cover_quad r i_bit j_bit m hr hij hi0 hj0 hi_ne4 hj_ne4 hi_ner hj_ner
                    rcases h5 with h0 | h1 | h2 | h3 | h4
                    · exact hne_m h0
                    · exact hm_ner h1
                    · exact hnot.1 h2
                    · exact hnot.2 h3
                    · exact hm_ne4 h4
                  rw [heq_w, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
                  exact lowerZ_update_of_not_mem hMA id a m e t (he_not_L m hm_mem)
          rw [hup0 B₁ hB₁_y0, hup0 A₁ hA₁_y0]
          have hWr : pairWronskian B₁ A₁ (upSlot 0 r) = 0 := by
            rcases hr with rfl | rfl | rfl
            · rw [show upSlot 0 1 = w3Sub 0 by decide]
              simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
            · rwa [show upSlot 0 2 = w3Sub 1 by decide]
            · rwa [show upSlot 0 3 = w3Sub 2 by decide]
          have hc := cross_update_of_pairWronskian_zero (hB₁_deg (upSlot 0 r)) (hA₁_deg (upSlot 0 r)) hWr
            (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) (lowerZ P id (update a e t) r)
          linear_combination hc
        -- On `U_r`, `e` moves ONLY `Z₀` (`y₀`, dead!) and `Z₄` (`y₃`)!
        have hUr_t (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
            eval (upperProf P (update a e t) r) Q =
              eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) Q := by
          refine eval_congr_vars fun w hw' ↦ ?_
          by_cases hw3 : w = w3Sub 3
          · subst hw3
            have hup4 : w3Sub 3 = upSlot r 4 := by rcases hr with rfl | rfl | rfl <;> decide
            rw [update_self, hup4, upperProf_upSlot P _ (by rcases hr with rfl | rfl | rfl <;> decide)]
          · rw [update_of_ne hw3]
            by_cases hwt : Cube.weight (Fin.insertNth r true w.1) < 4
            · rw [upperProf_of_lt P _ r w hwt, upperProf_of_lt P _ r w hwt]
              have hne' : (⟨Fin.insertNth r true w.1, hwt⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
                have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r) heq
                dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), he_bit] at h1
                simp [hi_ner.symm, hj_ner.symm] at h1
              exact update_of_ne hne' t a
            · obtain ⟨heq_w, hne_m⟩ := eq_upSlot_of_not_lt r w hwt
              set m := missCoord (Fin.insertNth r true w.1)
              have hm_mem : m = i_bit ∨ m = j_bit := by
                by_contra hnot; push Not at hnot
                have hm_ne0 : m ≠ 0 := fun hm0 ↦ hQy0 (by
                  have hup0 : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl | rfl <;> decide
                  rw [← hup0, ← hm0, ← heq_w]; exact hw')
                have hm_ne4 : m ≠ 4 := fun h' ↦ hw3 (heq_w.trans (by
                  rw [h']; rcases hr with rfl | rfl | rfl <;> decide))
                have h5 : m = 0 ∨ m = r ∨ m = i_bit ∨ m = j_bit ∨ m = 4 :=
                  fin5_cover_quad r i_bit j_bit m hr hij hi0 hj0 hi_ne4 hj_ne4 hi_ner hj_ner
                rcases h5 with h0 | h1 | h2 | h3 | h4
                · exact hm_ne0 h0
                · exact hne_m h1
                · exact hnot.1 h2
                · exact hnot.2 h3
                · exact hm_ne4 h4
              rw [heq_w, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id a m e t (he_not_L m hm_mem)
        rw [hUr_t F' hF'y0, hUr_t G' hG'y0] at hcross
        have hcross_z : eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) B₁ *
            eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) G' =
          eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) F' *
            eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) A₁ := by
          have hfac : eval (upperProf P (update a e t) 0) A₁ *
              (eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) B₁ *
                eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) G' -
              eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) F' *
                eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) A₁) = 0 := by
            linear_combination eval (update (upperProf P a r) (w3Sub 3) (lowerZ P id (update a e t) 4)) G' * hU0_t.symm +
              eval (update (upperProf P a 0) (w3Sub 3) (lowerZ P id (update a e t) 4)) A₁ * hcross
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left htA0)
        -- Expand in `z = (p + q t)/(u + v t)` and multiply by `(u + v t)²`:
        have hexp (prof : NonTop4 → K) (Q Qₐ Q_b : MvPolynomial NonTop4 K)
            (hsp : Q = X (w3Sub 3) * Q_b + Qₐ) (ha : w3Sub 3 ∉ Qₐ.vars) (hb : w3Sub 3 ∉ Q_b.vars) (z : K) :
            eval (update prof (w3Sub 3) z) Q = z * eval prof Q_b + eval prof Qₐ := by
          rw [hsp, map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem (hb) prof z,
            eval_update_of_notMem (ha) prof z]
        rw [hexp _ B₁ Bₐ B_b hB1_sp (notMem_vars_evalZeroVar (w3Sub 3) B₁)
              (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 3))),
            hexp _ A₁ Aₐ A_b hA1_sp (notMem_vars_evalZeroVar (w3Sub 3) A₁)
              (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3))),
            hexp _ F' F'ₐ F'_b hF'sp hF'a_y3 hF'b_y3,
            hexp _ G' G'ₐ G'_b hG'sp hG'a_y3 hG'b_y3, hZ4_t t] at hcross_z
        simp only [Qpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        have hmul : (u + v * t) ^ 2 *
            (((p + q * t) / (u + v * t) * eval (upperProf P a 0) B_b + eval (upperProf P a 0) Bₐ) *
              ((p + q * t) / (u + v * t) * eval (upperProf P a r) G'_b + eval (upperProf P a r) G'ₐ) -
            ((p + q * t) / (u + v * t) * eval (upperProf P a r) F'_b + eval (upperProf P a r) F'ₐ) *
              ((p + q * t) / (u + v * t) * eval (upperProf P a 0) A_b + eval (upperProf P a 0) Aₐ)) = 0 := by
          rw [sub_eq_zero.mpr hcross_z, mul_zero]
        field_simp [huv_ne] at hmul; dsimp only [c₀, c₁, c₂]; linear_combination hmul
      exact hmob_quad c₀ c₁ c₂ p q u v hdet hQ0
    have hF'a_d : ∀ v, F'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF'd v)
    have hF'b_d : ∀ v, F'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hF'd v)
    have hG'a_d : ∀ v, G'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG'd v)
    have hG'b_d : ∀ v, G'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG'd v)
    refine ⟨sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hw) hHw fun a haH ↦ ?_),
      sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hw) hHw fun a haH ↦ ?_),
      sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hw) hHw fun a haH ↦ ?_)⟩
    all_goals
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        have haH' := haH; rw [map_mul, map_prod] at haH'
        exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haH')) m (Finset.mem_univ m)
      have h3 := hpt a haH
      simp only [map_sub, map_add, map_mul,
        eval_clearedUpperEval 0 hBₐ_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hB_b_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hAₐ_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hA_b_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hF'a_d a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hF'b_d a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hG'a_d a (fun k _ ↦ haA k),
        eval_clearedUpperEval r hG'b_d a (fun k _ ↦ haA k)]
      first
      | linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) * h3.1
      | linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) * h3.2.1
      | linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) * h3.2.2
  intro a haA
  have hF'a_d : ∀ v, F'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF'd v)
  have hF'b_d : ∀ v, F'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hF'd v)
  have hG'a_d : ∀ v, G'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG'd v)
  have hG'b_d : ∀ v, G'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG'd v)
  have hp0 : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
  have hpr : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (MvPolynomial.eval a) h3poly.1
    simp only [map_mul, eval_clearedUpperEval 0 hBₐ_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hAₐ_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hF'a_d a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hG'a_d a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'ₐ -
          eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) Aₐ) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp0 hpr))
  · have h1 := congrArg (MvPolynomial.eval a) h3poly.2.1
    simp only [map_add, map_mul, eval_clearedUpperEval 0 hBₐ_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hB_b_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hAₐ_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hA_b_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hF'a_d a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hF'b_d a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hG'a_d a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hG'b_d a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 0) Bₐ * eval (upperProf P a r) G'_b +
          eval (upperProf P a 0) B_b * eval (upperProf P a r) G'ₐ -
          (eval (upperProf P a r) F'_b * eval (upperProf P a 0) Aₐ +
            eval (upperProf P a r) F'ₐ * eval (upperProf P a 0) A_b)) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp0 hpr))
  · have h1 := congrArg (MvPolynomial.eval a) h3poly.2.2
    simp only [map_mul, eval_clearedUpperEval 0 hB_b_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hA_b_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hF'b_d a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hG'b_d a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 0) B_b * eval (upperProf P a r) G'_b -
          eval (upperProf P a r) F'_b * eval (upperProf P a 0) A_b) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp0 hpr))

set_option maxHeartbeats 1200000 in
private theorem branchIIa_D4_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA100_ne : evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) ≠ 0)
    (hD2 : pD P 2 ≠ 0) (hD3 : pD P 3 ≠ 0)
    (hcancel_r : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∀ a : InitialData 4 K, eval a (pL01Good P) ≠ 0 → eval a (pD P r) ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) (pB1 P) * eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) =
        eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) * eval (upperProf P a 0) (pA1 P))
    (hW1 : pairWronskian (pB1 P) (pA1 P) (w3Sub 1) = 0)
    (hW2 : pairWronskian (pB1 P) (pA1 P) (w3Sub 2) = 0)
    (hW_B100_2 : pairWronskian (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) (w3Sub 2) = 0) :
    ∃ c : K, pB1 P = C c * pA1 P := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have hA₁_s1 : rename s1Collapse4 A₁ ≠ 0 := by
    intro h0; apply hAs1
    rw [hA_eq, map_mul, h0, mul_zero]
  have hB₁_s1 : rename s1Collapse4 B₁ = 0 := by
    have h1 : rename s1Collapse4 (topBSub P) = X (w3Sub 0) * rename s1Collapse4 B₁ + rename s1Collapse4 G := by
      rw [hB_eq, map_add, map_mul, rename_X, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide]
    rw [hBs1] at h1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    have hev0 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 0)) h1
    have hev1 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 1)) h1
    simp only [map_zero, map_add, map_mul, eval_X, update_self, zero_mul, one_mul, zero_add] at hev0 hev1
    have hnot_s1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (update g (w3Sub 0) t) (rename s1Collapse4 Q) = eval g (rename s1Collapse4 Q) := by
      rw [eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      have hne : s1Collapse4 u ≠ w3Sub 0 := by
        intro heq
        have hu0 : u = w3Sub 0 := (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 → u = w3Sub 0) u heq
        exact hQ (hu0 ▸ hu)
      exact Function.update_of_ne hne t g
    rw [hnot_s1 G hG_y0 0] at hev0
    rw [hnot_s1 B₁ hB₁_y0 1, hnot_s1 G hG_y0 1] at hev1
    linear_combination -hev1 + hev0
  let D (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval P r A₁₀_0 * rename (lowerInitSub 1) A₁ -
      clearedUpperEval P r A₁₁_1 * rename (lowerInitSub 1) G
  have hU01 := branchIIa_U01 h hA0 hGne
  set Bₐ := evalZeroVar (w3Sub 3) B₁; set B_b := pderiv (w3Sub 3) B₁
  set Aₐ := evalZeroVar (w3Sub 3) A₁; set A_b := pderiv (w3Sub 3) A₁
  set B'ₐ := evalZeroVar (w3Sub 3) B₁₀_0; set B'_b := pderiv (w3Sub 3) B₁₀_0
  set A'ₐ := evalZeroVar (w3Sub 3) A₁₀_0; set A'_b := pderiv (w3Sub 3) A₁₀_0
  have hBₐ_deg : ∀ v, Bₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB_b_deg : ∀ v, B_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hAₐ_deg : ∀ v, Aₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA_b_deg : ∀ v, A_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB'ₐ_deg : ∀ v, B'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_0_deg v)
  have hB'_b_deg : ∀ v, B'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₀_0_deg v)
  have hA'ₐ_deg : ∀ v, A'ₐ.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_0_deg v)
  have hA'_b_deg : ∀ v, A'_b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_0_deg v)
  have hB1_sp : B₁ = X (w3Sub 3) * B_b + Bₐ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 3))
  have hA1_sp : A₁ = X (w3Sub 3) * A_b + Aₐ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 3))
  have hB'1_sp : B₁₀_0 = X (w3Sub 3) * B'_b + B'ₐ := eq_X_mul_pderiv_add_evalZeroVar (hB₁₀_0_deg (w3Sub 3))
  have hA'1_sp : A₁₀_0 = X (w3Sub 3) * A'_b + A'ₐ := eq_X_mul_pderiv_add_evalZeroVar (hA₁₀_0_deg (w3Sub 3))
  have hquad_pair := branchIIa_D4_zero_quad_pair h hA0 hGne hW1 hW2 hW_B100_2
  have hW_012 (j : Fin 4) (hj : j ≠ 3) : pairWronskian B₁ A₁ (w3Sub j) = 0 := by
    fin_cases j
    · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
    · exact hW1
    · exact hW2
    · exact absurd rfl hj
  have hW'_012 (j : Fin 4) (hj : j ≠ 3) : pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) = 0 := by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · simp [pairWronskian,
        pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ B₁₀_0.vars from hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)),
        pderiv_eq_zero_of_notMem_vars (show w3Sub 0 ∉ A₁₀_0.vars from hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0))]
    · have hny1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 1 ∉ Q.vars) :
          w3Sub 1 ∉ (evalZeroVar w23Sub Q).vars := fun hv ↦ by
        have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
        obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
        · simp at hvw
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
      simp [pairWronskian,
        pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ B₁₀_0.vars from hny1 B₁₀ (notMem_vars_evalZeroVar (w3Sub 1) B₁)),
        pderiv_eq_zero_of_notMem_vars (show w3Sub 1 ∉ A₁₀_0.vars from hny1 A₁₀ (notMem_vars_evalZeroVar (w3Sub 1) A₁))]
    · exact hW_B100_2
    · exact absurd rfl hj
  have hq1 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 1) Aₐ = eval (upperProf P a 1) Bₐ * eval (upperProf P a 0) Aₐ) ∧
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 1) A_b + eval (upperProf P a 0) B_b * eval (upperProf P a 1) Aₐ =
        eval (upperProf P a 1) B_b * eval (upperProf P a 0) Aₐ + eval (upperProf P a 1) Bₐ * eval (upperProf P a 0) A_b) ∧
      (eval (upperProf P a 0) B_b * eval (upperProf P a 1) A_b = eval (upperProf P a 1) B_b * eval (upperProf P a 0) A_b) :=
    hquad_pair 1 2 3 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) B₁ A₁ hB₁_deg hA₁_deg hB₁_y0 hA₁_y0 hA₁_ne
      L01_good hL01_good (fun a haL haA ↦ by have h1 := hU01 a haL (fun m _ _ ↦ haA m); linear_combination h1)
  have hq2 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 2) A'ₐ = eval (upperProf P a 2) B'ₐ * eval (upperProf P a 0) Aₐ) ∧
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 2) A'_b + eval (upperProf P a 0) B_b * eval (upperProf P a 2) A'ₐ =
        eval (upperProf P a 2) B'_b * eval (upperProf P a 0) Aₐ + eval (upperProf P a 2) B'ₐ * eval (upperProf P a 0) A_b) ∧
      (eval (upperProf P a 0) B_b * eval (upperProf P a 2) A'_b = eval (upperProf P a 2) B'_b * eval (upperProf P a 0) A_b) :=
    hquad_pair 2 1 3 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) B₁₀_0 A₁₀_0 hB₁₀_0_deg hA₁₀_0_deg
      (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)) hA100_ne
      (L01_good * D 2) (mul_ne_zero hL01_good hD2)
      (fun a haG haA ↦ by rw [map_mul] at haG; exact hcancel_r 2 (Or.inl rfl) a (left_ne_zero_of_mul haG) (right_ne_zero_of_mul haG) haA)
  have hq3 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 3) A'ₐ = eval (upperProf P a 3) B'ₐ * eval (upperProf P a 0) Aₐ) ∧
      (eval (upperProf P a 0) Bₐ * eval (upperProf P a 3) A'_b + eval (upperProf P a 0) B_b * eval (upperProf P a 3) A'ₐ =
        eval (upperProf P a 3) B'_b * eval (upperProf P a 0) Aₐ + eval (upperProf P a 3) B'ₐ * eval (upperProf P a 0) A_b) ∧
      (eval (upperProf P a 0) B_b * eval (upperProf P a 3) A'_b = eval (upperProf P a 3) B'_b * eval (upperProf P a 0) A_b) :=
    hquad_pair 3 1 2 (Or.inr (Or.inr rfl)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) B₁₀_0 A₁₀_0 hB₁₀_0_deg hA₁₀_0_deg
      (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)) hA100_ne
      (L01_good * D 3) (mul_ne_zero hL01_good hD3)
      (fun a haG haA ↦ by rw [map_mul] at haG; exact hcancel_r 3 (Or.inr (Or.inl rfl)) a (left_ne_zero_of_mul haG) (right_ne_zero_of_mul haG) haA)
  -- All four `y`-Wronskians of `(Bₐ, Aₐ)`, `(B_b, A_b)`, `(B'ₐ, A'ₐ)`, `(B'_b, A'_b)` vanish!
  have hW_split (F G : MvPolynomial NonTop4 K) (hFd : ∀ v, F.degreeOf v ≤ 1) (hGd : ∀ v, G.degreeOf v ≤ 1)
      (hW012 : ∀ j : Fin 4, j ≠ 3 → pairWronskian F G (w3Sub j) = 0) :
      (∀ j : Fin 4, pairWronskian (evalZeroVar (w3Sub 3) F) (evalZeroVar (w3Sub 3) G) (w3Sub j) = 0) ∧
      (∀ j : Fin 4, pairWronskian (pderiv (w3Sub 3) F) (pderiv (w3Sub 3) G) (w3Sub j) = 0) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj3 : j = 3
      · subst hj3; simp [pairWronskian, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _)]
      · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
        have h1 := congrArg (evalZeroVar (w3Sub 3)) (hW012 j hj3)
        rw [pairWronskian, map_sub, map_mul, map_mul, map_zero,
          evalZeroVar_pderiv hne (hFd (w3Sub j)), evalZeroVar_pderiv hne (hGd (w3Sub j))] at h1
        exact h1
    · by_cases hj3 : j = 3
      · subst hj3
        simp [pairWronskian, pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hFd (w3Sub 3))),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hGd (w3Sub 3)))]
      · -- Wait: `pderiv (w3Sub 3)` of `pairWronskian F G (w3Sub j) = 0` uses `pairWronskian` of `(F_b, G_b)` from the `y₃²` coeff!
        -- Let's extract the `y₃²` coeff of `pairWronskian F G (w3Sub j) = 0` cleanly!
        have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
        have h2 := congrArg (pderiv (w3Sub 3)) (congrArg (pderiv (w3Sub 3)) (hW012 j hj3))
        -- Even better (char-free!): `eval (update g (w3Sub 3) t) (pairWronskian F G (w3Sub j)) = 0` is a quadratic in `t`
        -- whose `t²` coeff IS `eval g (pairWronskian (pderiv (w3Sub 3) F) (pderiv (w3Sub 3) G) (w3Sub j))`!
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
          one_ne_zero fun g _ ↦ ?_
        have hFsp := eq_X_mul_pderiv_add_evalZeroVar (hFd (w3Sub 3))
        have hGsp := eq_X_mul_pderiv_add_evalZeroVar (hGd (w3Sub 3))
        have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
            pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
              pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
          rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
        have hW_sp : pairWronskian F G (w3Sub j) =
            (X (w3Sub 3) : MvPolynomial NonTop4 K) ^ 2 *
              pairWronskian (pderiv (w3Sub 3) F) (pderiv (w3Sub 3) G) (w3Sub j) +
            X (w3Sub 3) * (pderiv (w3Sub j) (pderiv (w3Sub 3) F) * evalZeroVar (w3Sub 3) G +
              pderiv (w3Sub j) (evalZeroVar (w3Sub 3) F) * pderiv (w3Sub 3) G -
              pderiv (w3Sub 3) F * pderiv (w3Sub j) (evalZeroVar (w3Sub 3) G) -
              evalZeroVar (w3Sub 3) F * pderiv (w3Sub j) (pderiv (w3Sub 3) G)) +
            pairWronskian (evalZeroVar (w3Sub 3) F) (evalZeroVar (w3Sub 3) G) (w3Sub j) := by
          rw [pairWronskian, hpd_sp F hFd, hpd_sp G hGd]
          have hsub : (X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) F) + pderiv (w3Sub j) (evalZeroVar (w3Sub 3) F)) * G -
              F * (X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) G) + pderiv (w3Sub j) (evalZeroVar (w3Sub 3) G)) =
            (X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) F) + pderiv (w3Sub j) (evalZeroVar (w3Sub 3) F)) *
                (X (w3Sub 3) * pderiv (w3Sub 3) G + evalZeroVar (w3Sub 3) G) -
              (X (w3Sub 3) * pderiv (w3Sub 3) F + evalZeroVar (w3Sub 3) F) *
                (X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) G) + pderiv (w3Sub j) (evalZeroVar (w3Sub 3) G)) := by
            rw [← hFsp, ← hGsp]
          rw [hsub]; unfold pairWronskian; ring
        have hq := quad_coeffs_eq_zero_outside
          (eval g (pairWronskian (evalZeroVar (w3Sub 3) F) (evalZeroVar (w3Sub 3) G) (w3Sub j)))
          (eval g (pderiv (w3Sub j) (pderiv (w3Sub 3) F) * evalZeroVar (w3Sub 3) G +
            pderiv (w3Sub j) (evalZeroVar (w3Sub 3) F) * pderiv (w3Sub 3) G -
            pderiv (w3Sub 3) F * pderiv (w3Sub j) (evalZeroVar (w3Sub 3) G) -
            evalZeroVar (w3Sub 3) F * pderiv (w3Sub j) (pderiv (w3Sub 3) G)))
          (eval g (pairWronskian (pderiv (w3Sub 3) F) (pderiv (w3Sub 3) G) (w3Sub j)))
          (1 : Polynomial K) one_ne_zero fun t _ ↦ by
            have hev := congrArg (MvPolynomial.eval (update g (w3Sub 3) t)) (hW012 j hj3)
            rw [map_zero, hW_sp, map_add, map_add, map_mul, map_mul, map_pow, eval_X, update_self] at hev
            have hconst (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
                eval (update g (w3Sub 3) t) R = eval g R :=
              eval_update_of_notMem (hR) g t
            have hnot_vars (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 3 ∉ Q.vars) :
                w3Sub 3 ∉ (pderiv (w3Sub j) Q).vars := fun hv ↦ hQ (vars_pderiv_sub _ _ hv)
            have h1 : w3Sub 3 ∉ (pairWronskian (pderiv (w3Sub 3) F) (pderiv (w3Sub 3) G) (w3Sub j)).vars := by
              intro hv; unfold pairWronskian at hv
              rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
                · exact notMem_vars_pderiv_of_degreeOf_le_one (hFd (w3Sub 3)) (vars_pderiv_sub _ _ ha)
                · exact notMem_vars_pderiv_of_degreeOf_le_one (hGd (w3Sub 3)) hb
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
                · exact notMem_vars_pderiv_of_degreeOf_le_one (hFd (w3Sub 3)) ha
                · exact notMem_vars_pderiv_of_degreeOf_le_one (hGd (w3Sub 3)) (vars_pderiv_sub _ _ hb)
            have h2 : w3Sub 3 ∉ (pairWronskian (evalZeroVar (w3Sub 3) F) (evalZeroVar (w3Sub 3) G) (w3Sub j)).vars := by
              intro hv; unfold pairWronskian at hv
              rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
                · exact notMem_vars_evalZeroVar (w3Sub 3) F (vars_pderiv_sub _ _ ha)
                · exact notMem_vars_evalZeroVar (w3Sub 3) G hb
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
                · exact notMem_vars_evalZeroVar (w3Sub 3) F ha
                · exact notMem_vars_evalZeroVar (w3Sub 3) G (vars_pderiv_sub _ _ hb)
            have h3 : w3Sub 3 ∉ (pderiv (w3Sub j) (pderiv (w3Sub 3) F) * evalZeroVar (w3Sub 3) G +
                pderiv (w3Sub j) (evalZeroVar (w3Sub 3) F) * pderiv (w3Sub 3) G -
                pderiv (w3Sub 3) F * pderiv (w3Sub j) (evalZeroVar (w3Sub 3) G) -
                evalZeroVar (w3Sub 3) F * pderiv (w3Sub j) (pderiv (w3Sub 3) G)).vars := by
              intro hv
              rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with h1' | h4'
              · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) h1') with h2' | h3'
                · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2') with ha | hb
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with hL | hR
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hFd (w3Sub 3)) (vars_pderiv_sub _ _ hL)
                    · exact notMem_vars_evalZeroVar (w3Sub 3) G hR
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with hL | hR
                    · exact notMem_vars_evalZeroVar (w3Sub 3) F (vars_pderiv_sub _ _ hL)
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hGd (w3Sub 3)) hR
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h3') with hL | hR
                  · exact notMem_vars_pderiv_of_degreeOf_le_one (hFd (w3Sub 3)) hL
                  · exact notMem_vars_evalZeroVar (w3Sub 3) G (vars_pderiv_sub _ _ hR)
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h4') with hL | hR
                · exact notMem_vars_evalZeroVar (w3Sub 3) F hL
                · exact notMem_vars_pderiv_of_degreeOf_le_one (hGd (w3Sub 3)) (vars_pderiv_sub _ _ hR)
            rw [hconst _ h1, hconst _ h2, hconst _ h3] at hev
            linear_combination hev
        exact hq.2.2
  have hW_BA := hW_split B₁ A₁ hB₁_deg hA₁_deg hW_012
  have hW_B'A' := hW_split B₁₀_0 A₁₀_0 hB₁₀_0_deg hA₁₀_0_deg hW'_012
  let Hq : MvPolynomial (InitialVertex 4) K :=
    L01_good * D 2 * D 3 * clearedUpperEval P 0 A₁ * clearedUpperEval P 1 A₁ *
      clearedUpperEval P 2 A₁₀_0 * clearedUpperEval P 3 A₁₀_0
  have hHq : Hq ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good hD2) hD3)
      (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) (clearedUpperEval_ne_zero h 1 hA₁_deg hA₁_ne))
      (clearedUpperEval_ne_zero h 2 hA₁₀_0_deg hA100_ne)) (clearedUpperEval_ne_zero h 3 hA₁₀_0_deg hA100_ne)
  have hHq1 (a : InitialData 4 K) (ha : eval a Hq ≠ 0) :
      eval a (L01_good * clearedUpperEval P 0 A₁ * clearedUpperEval P 1 A₁) ≠ 0 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
  have hHq2 (a : InitialData 4 K) (ha : eval a Hq ≠ 0) :
      eval a (L01_good * D 2 * clearedUpperEval P 0 A₁ * clearedUpperEval P 2 A₁₀_0) ≠ 0 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
    rw [map_mul, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have hHq3 (a : InitialData 4 K) (ha : eval a Hq ≠ 0) :
      eval a (L01_good * D 3 * clearedUpperEval P 0 A₁ * clearedUpperEval P 3 A₁₀_0) ≠ 0 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
    rw [map_mul, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      (right_ne_zero_of_mul ha)
  -- Helper: if `B₁ = (C c₀ + C c₁ * X (w3Sub 3)) * Q` with `rename s1Collapse4 Q ≠ 0`, then `c₀ = 0 ∧ c₁ = 0` (`B₁ = 0`)!
  have hkill_lin_y3 (c₀ c₁ : K) (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars)
      (hQs1 : rename s1Collapse4 Q ≠ 0) (hB1_lin : B₁ = (C c₀ + C c₁ * X (w3Sub 3)) * Q) :
      ∃ c : K, B₁ = C c * A₁ := by
    have hs1 : (C c₀ + C c₁ * X (w3Sub 3)) * rename s1Collapse4 Q = 0 := by
      have h1 := congrArg (rename s1Collapse4) hB1_lin
      rw [hB₁_s1, map_mul, map_add, map_mul, rename_C, rename_C, rename_X] at h1
      have hs3 : s1Collapse4 (w3Sub 3) = w3Sub 3 := by decide
      rw [hs3] at h1; exact h1.symm
    have hlin0 : (C c₀ + C c₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) = 0 :=
      (mul_eq_zero.mp hs1).resolve_right hQs1
    have hc0 : c₀ = 0 := by simpa using congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hlin0
    have hc1 : c₁ = 0 := by
      have h1 := congrArg (MvPolynomial.eval (fun v ↦ if v = w3Sub 3 then (1 : K) else 0)) hlin0
      simp [hc0] at h1; exact h1
    exact ⟨0, by rw [hB1_lin, hc0, hc1]; simp⟩
  -- Case split on `Aₐ = 0`, `A_b = 0`, `A'ₐ = 0`, `A'_b = 0`:
  by_cases hAa : Aₐ = 0
  · -- `A₁ = y₃ A_b` (`A_b ≠ 0`, `A'ₐ = 0`, `A'_b ≠ 0`):
    have hAb_ne : A_b ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA1_sp, hAa, h0]; simp)
    have hA'a_z : A'ₐ = 0 := by
      have h1 : A'ₐ = evalZeroVar w23Sub (evalZeroVar (w3Sub 1) Aₐ) := by
        show evalZeroVar (w3Sub 3) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) A₁)) = _
        rw [evalZeroVar_comm, evalZeroVar_comm (w3Sub 3) (w3Sub 1)]
      rw [h1, hAa, map_zero, map_zero]
    have hA'b_ne : A'_b ≠ 0 := fun h0 ↦ hA100_ne (by rw [hA'1_sp, hA'a_z, h0]; simp)
    have hW_BaAb : ∀ j : Fin 4, pairWronskian Bₐ A_b (w3Sub j) = 0 := by
      intro j; by_cases hj3 : j = 3
      · subst hj3; simp [pairWronskian, Bₐ, A_b, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)))]
      · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
        have h1 := congrArg (pderiv (w3Sub 3)) (hW_012 j hj3)
        have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
            pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
              pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
          rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
        have hA1_eq : A₁ = X (w3Sub 3) * A_b := by rw [hA1_sp, hAa, add_zero]
        have hW_sp : pairWronskian B₁ A₁ (w3Sub j) =
            (X (w3Sub 3) : MvPolynomial NonTop4 K) ^ 2 * pairWronskian B_b A_b (w3Sub j) +
            X (w3Sub 3) * pairWronskian Bₐ A_b (w3Sub j) := by
          rw [pairWronskian, hpd_sp B₁ hB₁_deg, hpd_sp A₁ hA₁_deg]
          change (X (w3Sub 3) * pderiv (w3Sub j) B_b + pderiv (w3Sub j) Bₐ) * A₁ -
              B₁ * (X (w3Sub 3) * pderiv (w3Sub j) A_b + pderiv (w3Sub j) Aₐ) = _
          rw [hB1_sp, hA1_eq, hAa, map_zero, add_zero]
          unfold pairWronskian; ring
        rw [hW_sp, hW_BA.2 j, mul_zero, zero_add] at h1
        have hnot : w3Sub 3 ∉ (pairWronskian Bₐ A_b (w3Sub j)).vars := by
          intro hv; unfold pairWronskian at hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
            · exact notMem_vars_evalZeroVar (w3Sub 3) B₁ (vars_pderiv_sub _ _ ha)
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)) hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
            · exact notMem_vars_evalZeroVar (w3Sub 3) B₁ ha
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)) (vars_pderiv_sub _ _ hb)
        rw [Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot] at h1
        simpa using h1
    have hW_B'aA'b : ∀ j : Fin 4, pairWronskian B'ₐ A'_b (w3Sub j) = 0 := by
      intro j; by_cases hj3 : j = 3
      · subst hj3; simp [pairWronskian, B'ₐ, A'_b, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)))]
      · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
        have h1 := congrArg (pderiv (w3Sub 3)) (hW'_012 j hj3)
        have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
            pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
              pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
          rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
        have hA'1_eq : A₁₀_0 = X (w3Sub 3) * A'_b := by rw [hA'1_sp, hA'a_z, add_zero]
        have hW_sp : pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) =
            (X (w3Sub 3) : MvPolynomial NonTop4 K) ^ 2 * pairWronskian B'_b A'_b (w3Sub j) +
            X (w3Sub 3) * pairWronskian B'ₐ A'_b (w3Sub j) := by
          rw [pairWronskian, hpd_sp B₁₀_0 hB₁₀_0_deg, hpd_sp A₁₀_0 hA₁₀_0_deg]
          change (X (w3Sub 3) * pderiv (w3Sub j) B'_b + pderiv (w3Sub j) B'ₐ) * A₁₀_0 -
              B₁₀_0 * (X (w3Sub 3) * pderiv (w3Sub j) A'_b + pderiv (w3Sub j) A'ₐ) = _
          rw [hB'1_sp, hA'1_eq, hA'a_z, map_zero, add_zero]
          unfold pairWronskian; ring
        rw [hW_sp, hW_B'A'.2 j, mul_zero, zero_add] at h1
        have hnot : w3Sub 3 ∉ (pairWronskian B'ₐ A'_b (w3Sub j)).vars := by
          intro hv; unfold pairWronskian at hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
            · exact notMem_vars_evalZeroVar (w3Sub 3) B₁₀_0 (vars_pderiv_sub _ _ ha)
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)) hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
            · exact notMem_vars_evalZeroVar (w3Sub 3) B₁₀_0 ha
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)) (vars_pderiv_sub _ _ hb)
        rw [Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot] at h1
        simpa using h1
    obtain ⟨c₀, hc₀⟩ := ratio_const_of_equal_upper0_1_pair h hBₐ_deg hA_b_deg hB'ₐ_deg hA'_b_deg
      hAb_ne hA'b_ne hW_BaAb hW_B'aA'b (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
      (fun a ha haA ↦ by have h1 := (hq1 a haA).2.1; simp only [hAa, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1; exact h1)
      (fun a ha haA r hr ↦ by
        rcases hr with rfl | rfl
        · have h1 := (hq2 a haA).2.1; rw [hAa, hA'a_z, map_zero, map_zero, mul_zero, mul_zero, add_zero, zero_add] at h1; exact h1
        · have h1 := (hq3 a haA).2.1; rw [hAa, hA'a_z, map_zero, map_zero, mul_zero, mul_zero, add_zero, zero_add] at h1; exact h1)
    obtain ⟨c₁, hc₁⟩ := ratio_const_of_equal_upper0_1_pair h hB_b_deg hA_b_deg hB'_b_deg hA'_b_deg
      hAb_ne hA'b_ne hW_BA.2 hW_B'A'.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
      (fun a ha haA ↦ (hq1 a haA).2.2)
      (fun a ha haA r hr ↦ by
        rcases hr with rfl | rfl
        · exact (hq2 a haA).2.2
        · exact (hq3 a haA).2.2)
    have hAb_s1 : rename s1Collapse4 A_b ≠ 0 := fun h0 ↦ hA₁_s1 (by
      rw [hA1_sp, hAa, add_zero, map_mul, h0, mul_zero])
    exact hkill_lin_y3 c₀ c₁ A_b (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3))) hAb_s1
      (by rw [hB1_sp, hc₀, hc₁]; ring)
  · by_cases hAb : A_b = 0
    · -- `A₁ = Aₐ` (`Aₐ ≠ 0`, `A'_b = 0`, `A'ₐ ≠ 0`):
      have hA'b_z : A'_b = 0 := by
        have h1 : A'_b = evalZeroVar w23Sub (evalZeroVar (w3Sub 1) A_b) := by
          show pderiv (w3Sub 3) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) A₁)) = _
          rw [← evalZeroVar_pderiv (by decide : w23Sub ≠ w3Sub 3) ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg _)),
            ← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 3) (hA₁_deg _)]
        rw [h1, hAb, map_zero, map_zero]
      have hA'a_ne : A'ₐ ≠ 0 := fun h0 ↦ hA100_ne (by rw [hA'1_sp, hA'b_z, h0]; simp)
      have hW_BbAa : ∀ j : Fin 4, pairWronskian B_b Aₐ (w3Sub j) = 0 := by
        intro j; by_cases hj3 : j = 3
        · subst hj3; simp [pairWronskian, B_b, Aₐ, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
            pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 3)))]
        · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
          have h1 := congrArg (pderiv (w3Sub 3)) (hW_012 j hj3)
          have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
              pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
                pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
            rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
          have hA1_eq : A₁ = Aₐ := by rw [hA1_sp, hAb, mul_zero, zero_add]
          have hW_sp : pairWronskian B₁ A₁ (w3Sub j) =
              X (w3Sub 3) * pairWronskian B_b Aₐ (w3Sub j) + pairWronskian Bₐ Aₐ (w3Sub j) := by
            rw [pairWronskian, hpd_sp B₁ hB₁_deg]
            change (X (w3Sub 3) * pderiv (w3Sub j) B_b + pderiv (w3Sub j) Bₐ) * A₁ - B₁ * pderiv (w3Sub j) A₁ = _
            rw [hB1_sp, hA1_eq]
            unfold pairWronskian; ring
          rw [hW_sp, hW_BA.1 j, add_zero] at h1
          have hnot : w3Sub 3 ∉ (pairWronskian B_b Aₐ (w3Sub j)).vars := by
            intro hv; unfold pairWronskian at hv
            rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
              · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 3)) (vars_pderiv_sub _ _ ha)
              · exact notMem_vars_evalZeroVar (w3Sub 3) A₁ hb
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
              · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 3)) ha
              · exact notMem_vars_evalZeroVar (w3Sub 3) A₁ (vars_pderiv_sub _ _ hb)
          rw [Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot] at h1
          simpa using h1
      have hW_B'bA'a : ∀ j : Fin 4, pairWronskian B'_b A'ₐ (w3Sub j) = 0 := by
        intro j; by_cases hj3 : j = 3
        · subst hj3; simp [pairWronskian, B'_b, A'ₐ, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
            pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_0_deg (w3Sub 3)))]
        · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
          have h1 := congrArg (pderiv (w3Sub 3)) (hW'_012 j hj3)
          have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
              pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
                pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
            rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
          have hA'1_eq : A₁₀_0 = A'ₐ := by rw [hA'1_sp, hA'b_z, mul_zero, zero_add]
          have hW_sp : pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) =
              X (w3Sub 3) * pairWronskian B'_b A'ₐ (w3Sub j) + pairWronskian B'ₐ A'ₐ (w3Sub j) := by
            rw [pairWronskian, hpd_sp B₁₀_0 hB₁₀_0_deg]
            change (X (w3Sub 3) * pderiv (w3Sub j) B'_b + pderiv (w3Sub j) B'ₐ) * A₁₀_0 - B₁₀_0 * pderiv (w3Sub j) A₁₀_0 = _
            rw [hB'1_sp, hA'1_eq]
            unfold pairWronskian; ring
          rw [hW_sp, hW_B'A'.1 j, add_zero] at h1
          have hnot : w3Sub 3 ∉ (pairWronskian B'_b A'ₐ (w3Sub j)).vars := by
            intro hv; unfold pairWronskian at hv
            rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
              · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_0_deg (w3Sub 3)) (vars_pderiv_sub _ _ ha)
              · exact notMem_vars_evalZeroVar (w3Sub 3) A₁₀_0 hb
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
              · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_0_deg (w3Sub 3)) ha
              · exact notMem_vars_evalZeroVar (w3Sub 3) A₁₀_0 (vars_pderiv_sub _ _ hb)
          rw [Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot] at h1
          simpa using h1
      obtain ⟨c₀, hc₀⟩ := ratio_const_of_equal_upper0_1_pair h hBₐ_deg hAₐ_deg hB'ₐ_deg hA'ₐ_deg
        hAa hA'a_ne hW_BA.1 hW_B'A'.1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
        (fun a ha haA ↦ (hq1 a haA).1)
        (fun a ha haA r hr ↦ by
          rcases hr with rfl | rfl
          · exact (hq2 a haA).1
          · exact (hq3 a haA).1)
      obtain ⟨c₁, hc₁⟩ := ratio_const_of_equal_upper0_1_pair h hB_b_deg hAₐ_deg hB'_b_deg hA'ₐ_deg
        hAa hA'a_ne hW_BbAa hW_B'bA'a (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
        (fun a ha haA ↦ by have h1 := (hq1 a haA).2.1; simp only [hAb, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1; exact h1)
        (fun a ha haA r hr ↦ by
          rcases hr with rfl | rfl
          · have h1 := (hq2 a haA).2.1; rw [hAb, hA'b_z, map_zero, map_zero, mul_zero, mul_zero, zero_add, add_zero] at h1; exact h1
          · have h1 := (hq3 a haA).2.1; rw [hAb, hA'b_z, map_zero, map_zero, mul_zero, mul_zero, zero_add, add_zero] at h1; exact h1)
      have hAa_s1 : rename s1Collapse4 Aₐ ≠ 0 := by rwa [hA1_sp, hAb, mul_zero, zero_add] at hA₁_s1
      exact hkill_lin_y3 c₀ c₁ Aₐ (notMem_vars_evalZeroVar (w3Sub 3) A₁) hAa_s1
        (by rw [hB1_sp, hc₀, hc₁]; ring)
    · -- Both `Aₐ ≠ 0` AND `A_b ≠ 0`!
      by_cases hA'a : A'ₐ = 0
      · -- `A'ₐ = 0`, `A'_b ≠ 0`: `z⁰` kills `B'ₐ`, then `z¹` & `z²` give `Bₐ * A_b = Aₐ * B_b` (`W_{y₃} = 0`)!
        have hA'b_ne : A'_b ≠ 0 := fun h0 ↦ hA100_ne (by rw [hA'1_sp, hA'a, h0]; simp)
        have hB'a_z : B'ₐ = 0 := by
          refine eq_zero_of_eval_upperProf_zero h 2 B'ₐ (Hq * clearedUpperEval P 0 Aₐ)
            (mul_ne_zero hHq (clearedUpperEval_ne_zero h 0 hAₐ_deg hAa)) fun a ha haA ↦ ?_
          rw [map_mul] at ha
          have h1 := (hq2 a haA).1
          rw [hA'a, map_zero, mul_zero] at h1
          have haAa : eval (upperProf P a 0) Aₐ ≠ 0 := by
            have hcl := right_ne_zero_of_mul ha
            rw [eval_clearedUpperEval 0 hAₐ_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
          exact (mul_eq_zero.mp h1.symm).resolve_right haAa
        have hW3 : pairWronskian B₁ A₁ (w3Sub 3) = 0 := by
          have hrel : B_b * Aₐ = A_b * Bₐ := by
            refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 0 (B_b * Aₐ - A_b * Bₐ)
              (Hq * clearedUpperEval P 2 A'_b)
              (mul_ne_zero hHq (clearedUpperEval_ne_zero h 2 hA'_b_deg hA'b_ne)) fun a ha haA ↦ ?_)
            rw [map_mul] at ha
            have h1 := (hq2 a haA).2.1
            have h2 := (hq2 a haA).2.2
            simp only [hA'a, hB'a_z, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1
            have haA'b : eval (upperProf P a 2) A'_b ≠ 0 := by
              have hcl := right_ne_zero_of_mul ha
              rw [eval_clearedUpperEval 2 hA'_b_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
            rw [map_sub, map_mul, map_mul]
            have hfac : eval (upperProf P a 2) A'_b *
                (eval (upperProf P a 0) B_b * eval (upperProf P a 0) Aₐ -
                  eval (upperProf P a 0) A_b * eval (upperProf P a 0) Bₐ) = 0 := by
              linear_combination eval (upperProf P a 0) Aₐ * h2 - eval (upperProf P a 0) A_b * h1
            exact (mul_eq_zero.mp hfac).resolve_left haA'b
          rw [pairWronskian]; conv_lhs => rw [hB1_sp, hA1_sp]
          have hpA : pderiv (w3Sub 3) (X (w3Sub 3) * A_b + Aₐ) = A_b := by
            rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar _ _),
              pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg _))]; simp
          have hpB : pderiv (w3Sub 3) (X (w3Sub 3) * B_b + Bₐ) = B_b := by
            rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar _ _),
              pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg _))]; simp
          rw [hpA, hpB]; linear_combination hrel
        have hW_all : ∀ j : Fin 4, pairWronskian B₁ A₁ (w3Sub j) = 0 := fun j ↦ by
          rcases fin4_cases j with rfl | rfl | rfl | rfl
          · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
          · exact hW1
          · exact hW2
          · exact hW3
        have hW'_all : ∀ j : Fin 4, pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) = 0 := fun j ↦ by
          by_cases hj3 : j = 3
          · subst hj3
            have hB' : B₁₀_0 = X (w3Sub 3) * B'_b := by rw [hB'1_sp, hB'a_z, add_zero]
            have hA' : A₁₀_0 = X (w3Sub 3) * A'_b := by rw [hA'1_sp, hA'a, add_zero]
            rw [pairWronskian, hB', hA', Derivation.leibniz, Derivation.leibniz, pderiv_X_self,
              pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_0_deg (w3Sub 3))),
              pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)))]
            simp; ring
          · exact hW'_012 j hj3
        exact ratio_const_of_equal_upper0_1_pair h hB₁_deg hA₁_deg hB₁₀_0_deg hA₁₀_0_deg
          hA₁_ne hA100_ne hW_all hW'_all (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
          (fun a ha haA ↦ by
            have hL := left_ne_zero_of_mul (left_ne_zero_of_mul (by
              have h1 := hHq1 a ha; rw [map_mul, map_mul] at h1; exact h1))
            have h1 := hU01 a hL (fun m _ _ ↦ haA m); linear_combination h1)
          (fun a ha haA r hr ↦ by
            have hL := left_ne_zero_of_mul (left_ne_zero_of_mul (by
              have h1 := hHq1 a ha; rw [map_mul, map_mul] at h1; exact h1))
            rcases hr with rfl | rfl
            · have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (by
                have h1 := hHq2 a ha; rw [map_mul, map_mul, map_mul] at h1; exact h1)))
              exact hcancel_r 2 (Or.inl rfl) a hL h2 haA
            · have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (by
                have h1 := hHq3 a ha; rw [map_mul, map_mul, map_mul] at h1; exact h1)))
              exact hcancel_r 3 (Or.inr (Or.inl rfl)) a hL h3 haA)
      · by_cases hA'b : A'_b = 0
        · -- `A'_b = 0`, `A'ₐ ≠ 0`: `z²` kills `B'_b`, then `z⁰` & `z¹` give `W_{y₃} = 0`!
          have hB'b_z : B'_b = 0 := by
            refine eq_zero_of_eval_upperProf_zero h 2 B'_b (Hq * clearedUpperEval P 0 A_b)
              (mul_ne_zero hHq (clearedUpperEval_ne_zero h 0 hA_b_deg hAb)) fun a ha haA ↦ ?_
            rw [map_mul] at ha
            have h2 := (hq2 a haA).2.2
            rw [hA'b, map_zero, mul_zero] at h2
            have haAb : eval (upperProf P a 0) A_b ≠ 0 := by
              have hcl := right_ne_zero_of_mul ha
              rw [eval_clearedUpperEval 0 hA_b_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
            exact (mul_eq_zero.mp h2.symm).resolve_right haAb
          have hW3 : pairWronskian B₁ A₁ (w3Sub 3) = 0 := by
            have hrel : B_b * Aₐ = A_b * Bₐ := by
              refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 0 (B_b * Aₐ - A_b * Bₐ)
                (Hq * clearedUpperEval P 2 A'ₐ)
                (mul_ne_zero hHq (clearedUpperEval_ne_zero h 2 hA'ₐ_deg hA'a)) fun a ha haA ↦ ?_)
              rw [map_mul] at ha
              have h0 := (hq2 a haA).1
              have h1 := (hq2 a haA).2.1
              simp only [hA'b, hB'b_z, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1
              have haA'a : eval (upperProf P a 2) A'ₐ ≠ 0 := by
                have hcl := right_ne_zero_of_mul ha
                rw [eval_clearedUpperEval 2 hA'ₐ_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
              rw [map_sub, map_mul, map_mul]
              have hfac : eval (upperProf P a 2) A'ₐ *
                  (eval (upperProf P a 0) B_b * eval (upperProf P a 0) Aₐ -
                    eval (upperProf P a 0) A_b * eval (upperProf P a 0) Bₐ) = 0 := by
                linear_combination eval (upperProf P a 0) Aₐ * h1 - eval (upperProf P a 0) A_b * h0
              exact (mul_eq_zero.mp hfac).resolve_left haA'a
            rw [pairWronskian]; conv_lhs => rw [hB1_sp, hA1_sp]
            have hpA : pderiv (w3Sub 3) (X (w3Sub 3) * A_b + Aₐ) = A_b := by
              rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar _ _),
                pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg _))]; simp
            have hpB : pderiv (w3Sub 3) (X (w3Sub 3) * B_b + Bₐ) = B_b := by
              rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar _ _),
                pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg _))]; simp
            rw [hpA, hpB]; linear_combination hrel
          have hW_all : ∀ j : Fin 4, pairWronskian B₁ A₁ (w3Sub j) = 0 := fun j ↦ by
            rcases fin4_cases j with rfl | rfl | rfl | rfl
            · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
            · exact hW1
            · exact hW2
            · exact hW3
          have hW'_all : ∀ j : Fin 4, pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) = 0 := fun j ↦ by
            by_cases hj3 : j = 3
            · subst hj3
              have hB' : B₁₀_0 = B'ₐ := by rw [hB'1_sp, hB'b_z, mul_zero, zero_add]
              have hA' : A₁₀_0 = A'ₐ := by rw [hA'1_sp, hA'b, mul_zero, zero_add]
              rw [pairWronskian, hB', hA',
                pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) B₁₀_0),
                pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) A₁₀_0)]
              simp
            · exact hW'_012 j hj3
          exact ratio_const_of_equal_upper0_1_pair h hB₁_deg hA₁_deg hB₁₀_0_deg hA₁₀_0_deg
            hA₁_ne hA100_ne hW_all hW'_all (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
            (fun a ha haA ↦ by
              have hL := left_ne_zero_of_mul (left_ne_zero_of_mul (by
                have h1 := hHq1 a ha; rw [map_mul, map_mul] at h1; exact h1))
              have h1 := hU01 a hL (fun m _ _ ↦ haA m); linear_combination h1)
            (fun a ha haA r hr ↦ by
              have hL := left_ne_zero_of_mul (left_ne_zero_of_mul (by
                have h1 := hHq1 a ha; rw [map_mul, map_mul] at h1; exact h1))
              rcases hr with rfl | rfl
              · have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (by
                  have h1 := hHq2 a ha; rw [map_mul, map_mul, map_mul] at h1; exact h1)))
                exact hcancel_r 2 (Or.inl rfl) a hL h2 haA
              · have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (by
                  have h1 := hHq3 a ha; rw [map_mul, map_mul, map_mul] at h1; exact h1)))
                exact hcancel_r 3 (Or.inr (Or.inl rfl)) a hL h3 haA)
        · -- Generic case: ALL FOUR `Aₐ, A_b, A'ₐ, A'_b` are nonzero!
          obtain ⟨c₀, hc₀⟩ := ratio_const_of_equal_upper0_1_pair h hBₐ_deg hAₐ_deg hB'ₐ_deg hA'ₐ_deg
            hAa hA'a hW_BA.1 hW_B'A'.1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
            (fun a ha haA ↦ (hq1 a haA).1)
            (fun a ha haA r hr ↦ by rcases hr with rfl | rfl; exact (hq2 a haA).1; exact (hq3 a haA).1)
          obtain ⟨c₁, hc₁⟩ := ratio_const_of_equal_upper0_1_pair h hB_b_deg hA_b_deg hB'_b_deg hA'_b_deg
            hAb hA'b hW_BA.2 hW_B'A'.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
            (fun a ha haA ↦ (hq1 a haA).2.2)
            (fun a ha haA r hr ↦ by rcases hr with rfl | rfl; exact (hq2 a haA).2.2; exact (hq3 a haA).2.2)
          by_cases hce : c₀ = c₁
          · exact ⟨c₀, by rw [hB1_sp, hA1_sp, hc₀, hc₁, ← hce]; ring⟩
          · -- `c₀ ≠ c₁`: `z⁰` & `z²` give `B'ₐ = C c₀ * A'ₐ`, `B'_b = C c₁ * A'_b`, and `z¹` gives `Aₐ(U₀) A'_b(U_r) = A_b(U₀) A'ₐ(U_r)`!
            have hB'a_c0 : B'ₐ = C c₀ * A'ₐ := by
              refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 2 (B'ₐ - C c₀ * A'ₐ)
                (Hq * clearedUpperEval P 0 Aₐ) (mul_ne_zero hHq (clearedUpperEval_ne_zero h 0 hAₐ_deg hAa)) fun a ha haA ↦ ?_)
              rw [map_mul] at ha
              have h0 := (hq2 a haA).1
              rw [hc₀, map_mul, eval_C] at h0
              have haAa : eval (upperProf P a 0) Aₐ ≠ 0 := by
                have hcl := right_ne_zero_of_mul ha
                rw [eval_clearedUpperEval 0 hAₐ_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
              rw [map_sub, map_mul, eval_C]
              have hfac : eval (upperProf P a 0) Aₐ * (eval (upperProf P a 2) B'ₐ - c₀ * eval (upperProf P a 2) A'ₐ) = 0 := by
                linear_combination -h0
              exact (mul_eq_zero.mp hfac).resolve_left haAa
            have hB'b_c1 : B'_b = C c₁ * A'_b := by
              refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 2 (B'_b - C c₁ * A'_b)
                (Hq * clearedUpperEval P 0 A_b) (mul_ne_zero hHq (clearedUpperEval_ne_zero h 0 hA_b_deg hAb)) fun a ha haA ↦ ?_)
              rw [map_mul] at ha
              have h2 := (hq2 a haA).2.2
              rw [hc₁, map_mul, eval_C] at h2
              have haAb : eval (upperProf P a 0) A_b ≠ 0 := by
                have hcl := right_ne_zero_of_mul ha
                rw [eval_clearedUpperEval 0 hA_b_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
              rw [map_sub, map_mul, eval_C]
              have hfac : eval (upperProf P a 0) A_b * (eval (upperProf P a 2) B'_b - c₁ * eval (upperProf P a 2) A'_b) = 0 := by
                linear_combination -h2
              exact (mul_eq_zero.mp hfac).resolve_left haAb
            have hW_AaAb : ∀ j : Fin 4, pairWronskian Aₐ A_b (w3Sub j) = 0 := by
              intro j; by_cases hj3 : j = 3
              · subst hj3; simp [pairWronskian, Aₐ, A_b, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
                  pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)))]
              · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
                have h1 := congrArg (pderiv (w3Sub 3)) (hW_012 j hj3)
                have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
                    pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
                      pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
                  conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
                  rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
                have hW_sp : pairWronskian B₁ A₁ (w3Sub j) =
                    C (c₀ - c₁) * X (w3Sub 3) * pairWronskian Aₐ A_b (w3Sub j) := by
                  rw [pairWronskian, hpd_sp B₁ hB₁_deg, hpd_sp A₁ hA₁_deg]
                  change (X (w3Sub 3) * pderiv (w3Sub j) B_b + pderiv (w3Sub j) Bₐ) * A₁ -
                      B₁ * (X (w3Sub 3) * pderiv (w3Sub j) A_b + pderiv (w3Sub j) Aₐ) = _
                  rw [hB1_sp, hA1_sp, hc₀, hc₁]
                  simp only [Derivation.leibniz, pderiv_C, zero_mul, mul_zero, zero_add, add_zero, smul_eq_mul, map_sub]
                  unfold pairWronskian; ring
                rw [hW_sp] at h1
                have hnot : w3Sub 3 ∉ (pairWronskian Aₐ A_b (w3Sub j)).vars := by
                  intro hv; unfold pairWronskian at hv
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
                    · exact notMem_vars_evalZeroVar (w3Sub 3) A₁ (vars_pderiv_sub _ _ ha)
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)) hb
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
                    · exact notMem_vars_evalZeroVar (w3Sub 3) A₁ ha
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)) (vars_pderiv_sub _ _ hb)
                rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_X_self,
                  pderiv_eq_zero_of_notMem_vars hnot] at h1
                simp only [smul_eq_mul, zero_mul, zero_add, mul_one, mul_zero, add_zero] at h1
                exact (mul_eq_zero.mp h1).resolve_right (by simpa [sub_eq_zero] using hce)
            have hW_A'aA'b : ∀ j : Fin 4, pairWronskian A'ₐ A'_b (w3Sub j) = 0 := by
              intro j; by_cases hj3 : j = 3
              · subst hj3; simp [pairWronskian, A'ₐ, A'_b, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 3) _),
                  pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)))]
              · have hne : w3Sub 3 ≠ w3Sub j := fun h' ↦ hj3 ((by decide : ∀ j : Fin 4, w3Sub 3 = w3Sub j → j = 3) j h')
                have h1 := congrArg (pderiv (w3Sub 3)) (hW'_012 j hj3)
                have hpd_sp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
                    pderiv (w3Sub j) Q = X (w3Sub 3) * pderiv (w3Sub j) (pderiv (w3Sub 3) Q) +
                      pderiv (w3Sub j) (evalZeroVar (w3Sub 3) Q) := by
                  conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
                  rw [map_add, Derivation.leibniz, pderiv_X_of_ne hne]; simp
                have hW_sp : pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) =
                    C (c₀ - c₁) * X (w3Sub 3) * pairWronskian A'ₐ A'_b (w3Sub j) := by
                  rw [pairWronskian, hpd_sp B₁₀_0 hB₁₀_0_deg, hpd_sp A₁₀_0 hA₁₀_0_deg]
                  change (X (w3Sub 3) * pderiv (w3Sub j) B'_b + pderiv (w3Sub j) B'ₐ) * A₁₀_0 -
                      B₁₀_0 * (X (w3Sub 3) * pderiv (w3Sub j) A'_b + pderiv (w3Sub j) A'ₐ) = _
                  rw [hB'1_sp, hA'1_sp, hB'a_c0, hB'b_c1]
                  simp only [Derivation.leibniz, pderiv_C, zero_mul, mul_zero, zero_add, add_zero, smul_eq_mul, map_sub]
                  unfold pairWronskian; ring
                rw [hW_sp] at h1
                have hnot : w3Sub 3 ∉ (pairWronskian A'ₐ A'_b (w3Sub j)).vars := by
                  intro hv; unfold pairWronskian at hv
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with ha | hb
                    · exact notMem_vars_evalZeroVar (w3Sub 3) A₁₀_0 (vars_pderiv_sub _ _ ha)
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)) hb
                  · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with ha | hb
                    · exact notMem_vars_evalZeroVar (w3Sub 3) A₁₀_0 ha
                    · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁₀_0_deg (w3Sub 3)) (vars_pderiv_sub _ _ hb)
                rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_X_self,
                  pderiv_eq_zero_of_notMem_vars hnot] at h1
                simp only [smul_eq_mul, zero_mul, zero_add, mul_one, mul_zero, add_zero] at h1
                exact (mul_eq_zero.mp h1).resolve_right (by simpa [sub_eq_zero] using hce)
            obtain ⟨k, hk⟩ := ratio_const_of_equal_upper0_1_pair h hAₐ_deg hA_b_deg hA'ₐ_deg hA'_b_deg
              hAb hA'b hW_AaAb hW_A'aA'b (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) Hq hHq
              (fun a ha haA ↦ by
                have h1 := (hq1 a haA).2.1
                simp only [hc₀, hc₁, map_mul, eval_C] at h1
                have hfac : (c₀ - c₁) * (eval (upperProf P a 0) Aₐ * eval (upperProf P a 1) A_b -
                    eval (upperProf P a 1) Aₐ * eval (upperProf P a 0) A_b) = 0 := by linear_combination h1
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hce)))
              (fun a ha haA r hr ↦ by
                have h1 : eval (upperProf P a 0) Bₐ * eval (upperProf P a r) A'_b +
                    eval (upperProf P a 0) B_b * eval (upperProf P a r) A'ₐ =
                  eval (upperProf P a r) B'_b * eval (upperProf P a 0) Aₐ +
                    eval (upperProf P a r) B'ₐ * eval (upperProf P a 0) A_b := by
                  rcases hr with rfl | rfl
                  · exact (hq2 a haA).2.1
                  · exact (hq3 a haA).2.1
                rw [hc₀, hc₁, hB'a_c0, hB'b_c1, map_mul, map_mul, map_mul, map_mul, eval_C, eval_C, eval_C, eval_C] at h1
                have hfac : (c₀ - c₁) * (eval (upperProf P a 0) Aₐ * eval (upperProf P a r) A'_b -
                    eval (upperProf P a r) A'ₐ * eval (upperProf P a 0) A_b) = 0 := by linear_combination h1
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hce)))
            have hAb_s1 : rename s1Collapse4 A_b ≠ 0 := fun h0 ↦ hA₁_s1 (by
              rw [hA1_sp, hk, map_add, map_mul, map_mul, h0, mul_zero, mul_zero, add_zero])
            exact hkill_lin_y3 (c₀ * k) c₁ A_b (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3))) hAb_s1
              (by rw [hB1_sp, hc₀, hc₁, hk, map_mul]; ring)

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B1_Dr_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA100_ne : evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) ≠ 0)
    (hDall : ¬ (pD P 2 ≠ 0 ∧ pD P 3 ≠ 0 ∧ pD P 4 ≠ 0))
    (hcancel_r : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∀ a : InitialData 4 K, eval a (pL01Good P) ≠ 0 → eval a (pD P r) ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) (pB1 P) * eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P))) =
        eval (upperProf P a r) (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P))) * eval (upperProf P a 0) (pA1 P)) :
    ∃ c : K, pB1 P = C c * pA1 P := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  let D (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval P r A₁₀_0 * rename (lowerInitSub 1) A₁ -
      clearedUpperEval P r A₁₁_1 * rename (lowerInitSub 1) G
  have hU01 := branchIIa_U01 h hA0 hGne
  have hWy_transfer := branchIIa_Wy_transfer h hA0 hGne
  have hNotTwoD := branchIIa_not_two_D_zero h hAs1 hBs1 hA0 hGne hA100_ne
  -- Now pick the unique `r₀ ∈ {2, 3, 4}` with `D r₀ = 0`, and the other two `{r₁, r₂}` have `D r₁ ≠ 0 ∧ D r₂ ≠ 0`!
  have hcases : (D 2 = 0 ∧ D 3 ≠ 0 ∧ D 4 ≠ 0) ∨ (D 3 = 0 ∧ D 2 ≠ 0 ∧ D 4 ≠ 0) ∨
      (D 4 = 0 ∧ D 2 ≠ 0 ∧ D 3 ≠ 0) := by
    by_cases h2 : D 2 = 0
    · exact Or.inl ⟨h2, fun h3 ↦ hNotTwoD 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h2, h3⟩,
        fun h4 ↦ hNotTwoD 2 4 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h2, h4⟩⟩
    · by_cases h3 : D 3 = 0
      · exact Or.inr (Or.inl ⟨h3, h2, fun h4 ↦ hNotTwoD 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h3, h4⟩⟩)
      · have h4 : D 4 = 0 := by
          by_contra h4'; exact hDall ⟨h2, h3, h4'⟩
        exact Or.inr (Or.inr ⟨h4, h2, h3⟩)
  -- Helper: once `pairWronskian B₁ A₁ (w3Sub j) = 0` for all `j : Fin 4` and `D r₁ ≠ 0, D r₂ ≠ 0`, conclude!
  have hfinish_pair (r₁ r₂ : Fin 5) (hr₁ : r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4) (hr₂ : r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4)
      (hrne : r₁ ≠ r₂) (hDr₁ : D r₁ ≠ 0) (hDr₂ : D r₂ ≠ 0)
      (hWy : ∀ j : Fin 4, pairWronskian B₁ A₁ (w3Sub j) = 0) : ∃ c : K, B₁ = C c * A₁ :=
    ratio_const_of_equal_upper0_1_pair h hB₁_deg hA₁_deg hB₁₀_0_deg hA₁₀_0_deg hA₁_ne hA100_ne
      hWy (hWy_transfer hWy).2.1 hr₁ hr₂ hrne (L01_good * D r₁ * D r₂)
      (mul_ne_zero (mul_ne_zero hL01_good hDr₁) hDr₂)
      (fun a haG haA ↦ by
        rw [map_mul, map_mul] at haG
        have h1 := hU01 a (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) (fun m _ _ ↦ haA m)
        linear_combination h1)
      (fun a haG haA r hr ↦ by
        rw [map_mul, map_mul] at haG
        have haL := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
        rcases hr with hr | hr
        · rw [hr]; exact hcancel_r r₁ hr₁ a haL (right_ne_zero_of_mul (left_ne_zero_of_mul haG)) haA
        · rw [hr]; exact hcancel_r r₂ hr₂ a haL (right_ne_zero_of_mul haG) haA)
  -- Helper to kill the 3rd `y`-Wronskian `upSlot 0 r₀` using `w2Init 1 k` (`k = 4` for `r₀ ∈ {2,3}`, `k = 3` for `r₀ = 4`)
  -- once the OTHER two `y`-Wronskians of `(B₁, A₁)` (hence ALL `y`-Wronskians of `(B₁₀⁰, A₁₀⁰)`!) are zero!
  have hW_y_of_D (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) (hDr : D r ≠ 0) :
      pairWronskian B₁ A₁ (upSlot 0 r) = 0 :=
    pairWronskian_upSlot0_eq_zero h hB₁_deg hA₁_deg hA₁₀_0_deg hA100_ne
      (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0))
      (by rcases hr with rfl | rfl | rfl <;> decide)
      (L01_good * D r) (mul_ne_zero hL01_good hDr)
      (fun a haG haA ↦ by
        rw [map_mul] at haG
        exact hcancel_r r hr a (left_ne_zero_of_mul haG) (right_ne_zero_of_mul haG) haA)
  have hkill_third_y (r_miss r_use k_bit : Fin 5)
      (hmiss : r_miss = 2 ∨ r_miss = 3 ∨ r_miss = 4)
      (huse : r_use = 2 ∨ r_use = 3 ∨ r_use = 4)
      (hDr_use : D r_use ≠ 0)
      (hk_gt : (1 : Fin 5) < k_bit)
      (hmiss_ne1 : r_miss ≠ 1) (hmiss_nek : r_miss ≠ k_bit)
      (huse_ne1 : r_use ≠ 1) (huse_nek : r_use ≠ k_bit) (hmiss_ne_use : r_miss ≠ r_use)
      (hW_use : pairWronskian B₁ A₁ (upSlot 0 r_use) = 0)
      (hW_slot : pairWronskian B₁₀_0 A₁₀_0 (upSlot r_use r_miss) = 0) :
      pairWronskian B₁ A₁ (upSlot 0 r_miss) = 0 := by
    let e : InitialVertex 4 := w2Init 1 k_bit hk_gt.ne
    have he_bit (m : Fin 5) : e.1 m = decide (m = 1 ∨ m = k_bit) := by
      dsimp only [e, w2Init]
    have he_not_L (m : Fin 5) (hm : m = 1 ∨ m = k_bit) : ∀ u : NonTop4, lowerInitSub m u ≠ e := by
      intro u heq
      have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
      rw [lowerInitSub_val, Fin.insertNth_apply_same, he_bit] at hbit
      simp [hm] at hbit
    let s_e : NonTop4 := ⟨fun i ↦ e.1 (r_miss.succAbove i), fun htop ↦ by
      have hw4 : Cube.weight e.1 ≥ 4 := by
        have h4 : Cube.weight (fun i : Fin 4 ↦ e.1 (r_miss.succAbove i)) = 4 := by
          rw [htop]; decide
        have hsum : Cube.weight e.1 = (if e.1 r_miss then 1 else 0) +
            Cube.weight (fun i : Fin 4 ↦ e.1 (r_miss.succAbove i)) :=
          cube_weight_succAbove r_miss e.1
        omega
      exact absurd e.2 (not_lt.mpr hw4)⟩
    have he_Lm : e = lowerInitSub r_miss s_e := by
      apply Subtype.ext; funext m; rw [lowerInitSub_val]
      by_cases hmr : m = r_miss
      · subst hmr; rw [Fin.insertNth_apply_same, he_bit]; simp [hmiss_ne1, hmiss_nek]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmr
        rw [Fin.insertNth_apply_succAbove]
    have hW_e : rename (lowerInitSub r_miss) (wronskianSub P s_e) ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero h.irreducible h.fullSupport hMA s_e
        (MvPolynomial.rename_injective _ (lowerInitSub_injective r_miss) (h0.trans (map_zero _).symm))
    let Hw : MvPolynomial (InitialVertex 4) K :=
      L01_good * D r_use * clearedUpperEval P r_use A₁₀_0 * clearedUpperEval P 0 A₁ *
        rename (lowerInitSub r_miss) (wronskianSub P s_e)
    have hHw : Hw ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good hDr_use)
        (clearedUpperEval_ne_zero h r_use hA₁₀_0_deg hA100_ne))
        (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) hW_e
    refine eq_zero_of_eval_upperProf_zero h 0 (pairWronskian B₁ A₁ (upSlot 0 r_miss)) Hw hHw fun a haH haA ↦ ?_
    rw [map_mul] at haH
    let Gbad := L01_good * D r_use * clearedUpperEval P r_use A₁₀_0 * clearedUpperEval P 0 A₁ *
      (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have haGbad : eval a Gbad ≠ 0 := by
      dsimp only [Gbad]; rw [map_mul, map_prod]
      exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
    obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
      exists_two_lowerZ_of_wronskian hMA he_Lm a (right_ne_zero_of_mul haH) Gbad haGbad
    have hU0_rel (t : K) :
        eval (upperProf P (update a e t) 0) B₁ *
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) A₁ =
        eval (upperProf P (update a e t) 0) A₁ *
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) B₁ := by
      have hup0_eq : ∀ Q : MvPolynomial NonTop4 K, w3Sub 0 ∉ Q.vars →
          eval (upperProf P (update a e t) 0) Q =
            eval (update (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss))
              (upSlot 0 r_use) (lowerZ P id (update a e t) r_use)) Q := by
        intro Q hQy0
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hu_use : u = upSlot 0 r_use
        · subst hu_use; rw [update_self, upperProf_upSlot P _ (by rcases huse with rfl | rfl | rfl <;> decide)]
        · rw [update_of_ne hu_use]
          by_cases hu_miss : u = upSlot 0 r_miss
          · subst hu_miss; rw [update_self, upperProf_upSlot P _ (by rcases hmiss with rfl | rfl | rfl <;> decide)]
          · rw [update_of_ne hu_miss]
            by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
            · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
              have hne' : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
                dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), he_bit] at h1
                have hk0 : (0 : Fin 5) ≠ k_bit := fun h0 ↦ by omega
                simp [hk0] at h1
              exact update_of_ne hne' t a
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
              set m := missCoord (Fin.insertNth 0 true u.1)
              have hm_mem : m = 1 ∨ m = k_bit := by
                by_contra hnot; push Not at hnot
                have hm_ne_use : m ≠ r_use := fun h' ↦ hu_use (heq_u.trans (by rw [h']))
                have hm_ne_miss : m ≠ r_miss := fun h' ↦ hu_miss (heq_u.trans (by rw [h']))
                have h5 : m = 0 ∨ m = 1 ∨ m = r_miss ∨ m = r_use ∨ m = k_bit :=
                  fin5_cover_third r_miss r_use k_bit m hmiss huse hk_gt hmiss_nek huse_nek hmiss_ne_use
                rcases h5 with h0 | h1 | h2 | h3 | h4
                · exact hne_m h0
                · exact hnot.1 h1
                · exact hm_ne_miss h2
                · exact hm_ne_use h3
                · exact hnot.2 h4
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id a m e t (he_not_L m hm_mem)
      rw [hup0_eq B₁ hB₁_y0, hup0_eq A₁ hA₁_y0]
      have hc := cross_update_of_pairWronskian_zero (hB₁_deg (upSlot 0 r_use)) (hA₁_deg (upSlot 0 r_use)) hW_use
        (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss))
        (lowerZ P id (update a e t) r_use)
      linear_combination hc
    have hUuse_rel (t : K) :
        eval (upperProf P (update a e t) r_use) B₁₀_0 * eval (upperProf P a r_use) A₁₀_0 =
          eval (upperProf P (update a e t) r_use) A₁₀_0 * eval (upperProf P a r_use) B₁₀_0 := by
      have hup_eq : ∀ Q : MvPolynomial NonTop4 K, w3Sub 0 ∉ Q.vars → w3Sub 1 ∉ Q.vars →
          eval (upperProf P (update a e t) r_use) Q =
            eval (update (upperProf P a r_use) (upSlot r_use r_miss) (lowerZ P id (update a e t) r_miss)) Q := by
        intro Q hQy0 hQy1
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hu_m : u = upSlot r_use r_miss
        · subst hu_m; rw [update_self, upperProf_upSlot P _ hmiss_ne_use]
        · rw [update_of_ne hu_m]
          by_cases hw : Cube.weight (Fin.insertNth r_use true u.1) < 4
          · rw [upperProf_of_lt P _ r_use u hw, upperProf_of_lt P _ r_use u hw]
            have hne' : (⟨Fin.insertNth r_use true u.1, hw⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
              have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r_use) heq
              dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), he_bit] at h1
              simp [huse_ne1, huse_nek] at h1
            exact update_of_ne hne' t a
          · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r_use u hw
            set m := missCoord (Fin.insertNth r_use true u.1)
            have hm_mem : m = 1 ∨ m = k_bit := by
              by_contra hnot; push Not at hnot
              have hm_ne_miss : m ≠ r_miss := fun h' ↦ hu_m (heq_u.trans (by rw [h']))
              have hm_ne0 : m ≠ 0 := fun hm0 ↦ hQy0 (by
                have hup0 : upSlot r_use 0 = w3Sub 0 := by rcases huse with rfl | rfl | rfl <;> decide
                rw [← hup0, ← hm0, ← heq_u]; exact hu)
              have h5 : m = 0 ∨ m = 1 ∨ m = r_miss ∨ m = r_use ∨ m = k_bit :=
                fin5_cover_third r_miss r_use k_bit m hmiss huse hk_gt hmiss_nek huse_nek hmiss_ne_use
              rcases h5 with h0 | h1 | h2 | h3 | h4
              · exact hm_ne0 h0
              · exact hnot.1 h1
              · exact hm_ne_miss h2
              · exact hne_m h3
              · exact hnot.2 h4
            rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
            exact lowerZ_update_of_not_mem hMA id a m e t (he_not_L m hm_mem)
      have hny1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 1 ∉ Q.vars) :
          w3Sub 1 ∉ (evalZeroVar w23Sub Q).vars := fun hv ↦ by
        have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
        obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
        · simp at hvw
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
      rw [hup_eq B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) (hny1 B₁₀ (notMem_vars_evalZeroVar (w3Sub 1) B₁)),
        hup_eq A₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)) (hny1 A₁₀ (notMem_vars_evalZeroVar (w3Sub 1) A₁))]
      have hc := cross_update_of_pairWronskian_zero (hB₁₀_0_deg (upSlot r_use r_miss))
        (hA₁₀_0_deg (upSlot r_use r_miss)) hW_slot (upperProf P a r_use)
        (lowerZ P id (update a e t) r_miss)
      linear_combination hc
    have hstep_t (t : K) (ht : eval (update a e t) Gbad ≠ 0) :
        eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) B₁ *
          eval (upperProf P a r_use) A₁₀_0 =
        eval (upperProf P a r_use) B₁₀_0 *
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) A₁ := by
      rw [map_mul, map_mul, map_mul, map_mul, map_prod] at ht
      have htL := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht)))
      have htD := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht)))
      have htA : ∀ m : Fin 5, eval (update a e t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m)
      have htA100 : eval (upperProf P (update a e t) r_use) A₁₀_0 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
        rw [eval_clearedUpperEval r_use hA₁₀_0_deg _ (fun k _ ↦ htA k)] at hcl; exact right_ne_zero_of_mul hcl
      have htA0 : eval (upperProf P (update a e t) 0) A₁ ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
        rw [eval_clearedUpperEval 0 hA₁_deg _ (fun k _ ↦ htA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hc0 := hcancel_r r_use huse (update a e t) htL htD htA
      have h0r := hU0_rel t
      have hur := hUuse_rel t
      have h0_to_a : eval (upperProf P (update a e t) 0) B₁ * eval (upperProf P a r_use) A₁₀_0 =
          eval (upperProf P a r_use) B₁₀_0 * eval (upperProf P (update a e t) 0) A₁ := by
        have hfac : eval (upperProf P (update a e t) r_use) A₁₀_0 *
            (eval (upperProf P (update a e t) 0) B₁ * eval (upperProf P a r_use) A₁₀_0 -
              eval (upperProf P a r_use) B₁₀_0 * eval (upperProf P (update a e t) 0) A₁) = 0 := by
          linear_combination eval (upperProf P a r_use) A₁₀_0 * hc0 +
            eval (upperProf P (update a e t) 0) A₁ * hur
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left htA100)
      have hfac : eval (upperProf P (update a e t) 0) A₁ *
          (eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) B₁ *
            eval (upperProf P a r_use) A₁₀_0 -
          eval (upperProf P a r_use) B₁₀_0 *
            eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) A₁) = 0 := by
        linear_combination eval (upperProf P a r_use) A₁₀_0 * h0r.symm +
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t) r_miss)) A₁ * h0_to_a
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left htA0)
    have h1 := hstep_t t₁ ht₁
    have h2 := hstep_t t₂ ht₂
    have haA100_u : eval (upperProf P a r_use) A₁₀_0 ≠ 0 := by
      have haH' := left_ne_zero_of_mul haH
      rw [map_mul, map_mul, map_mul] at haH'
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haH')
      rw [eval_clearedUpperEval r_use hA₁₀_0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hcross : eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₁) r_miss)) B₁ *
        eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₂) r_miss)) A₁ =
      eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₂) r_miss)) B₁ *
        eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₁) r_miss)) A₁ := by
      have hfac : eval (upperProf P a r_use) A₁₀_0 *
          (eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₁) r_miss)) B₁ *
            eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₂) r_miss)) A₁ -
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₂) r_miss)) B₁ *
            eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₁) r_miss)) A₁) = 0 := by
        linear_combination eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₂) r_miss)) A₁ * h1 -
          eval (update (upperProf P a 0) (upSlot 0 r_miss) (lowerZ P id (update a e t₁) r_miss)) A₁ * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA100_u)
    exact eval_pairWronskian_eq_zero_of_two_points (hB₁_deg (upSlot 0 r_miss)) (hA₁_deg (upSlot 0 r_miss))
      (upperProf P a 0) hzne hcross
  -- Helper: transfer `pairWronskian B₁ A₁ (w3Sub j) = 0` (`j = 2, 3`) directly to `B₁₀⁰, A₁₀⁰` via `evalZeroVar`!
  have hW_B100_of (j : Fin 4) (hj : j = 2 ∨ j = 3) (hWj : pairWronskian B₁ A₁ (w3Sub j) = 0) :
      pairWronskian B₁₀_0 A₁₀_0 (w3Sub j) = 0 := by
    have hne1 : w3Sub 1 ≠ w3Sub j := by rcases hj with rfl | rfl <;> decide
    have hne23 : w23Sub ≠ w3Sub j := by rcases hj with rfl | rfl <;> decide
    have h1 := congrArg (evalZeroVar (w3Sub 1)) hWj
    rw [pairWronskian, map_sub, map_mul, map_mul, map_zero,
      evalZeroVar_pderiv hne1 (hB₁_deg (w3Sub j)),
      evalZeroVar_pderiv hne1 (hA₁_deg (w3Sub j))] at h1
    have h2 := congrArg (evalZeroVar w23Sub) h1
    rw [map_sub, map_mul, map_mul, map_zero,
      evalZeroVar_pderiv hne23 (hB₁₀_deg (w3Sub j)),
      evalZeroVar_pderiv hne23 (hA₁₀_deg (w3Sub j))] at h2
    exact h2
  rcases hcases with ⟨_, hD3, hD4⟩ | ⟨_, hD2, hD4⟩ | ⟨_, hD2, hD3⟩
  · -- `D 2 = 0, D 3 ≠ 0, D 4 ≠ 0`:
    have hW2 : pairWronskian B₁ A₁ (w3Sub 2) = 0 := by
      simpa [show upSlot 0 3 = w3Sub 2 by decide] using hW_y_of_D 3 (Or.inr (Or.inl rfl)) hD3
    have hW3 : pairWronskian B₁ A₁ (w3Sub 3) = 0 := by
      simpa [show upSlot 0 4 = w3Sub 3 by decide] using hW_y_of_D 4 (Or.inr (Or.inr rfl)) hD4
    have hW1 : pairWronskian B₁ A₁ (w3Sub 1) = 0 := by
      simpa [show upSlot 0 2 = w3Sub 1 by decide] using
        hkill_third_y 2 3 4 (Or.inl rfl) (Or.inr (Or.inl rfl)) hD3 (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa [show upSlot 0 3 = w3Sub 2 by decide] using hW2)
          (by simpa [show upSlot 3 2 = w3Sub 2 by decide] using hW_B100_of 2 (Or.inl rfl) hW2)
    exact hfinish_pair 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) hD3 hD4 fun j ↦ by
      fin_cases j
      · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
      · exact hW1
      · exact hW2
      · exact hW3
  · -- `D 3 = 0, D 2 ≠ 0, D 4 ≠ 0`:
    have hW1 : pairWronskian B₁ A₁ (w3Sub 1) = 0 := by
      simpa [show upSlot 0 2 = w3Sub 1 by decide] using hW_y_of_D 2 (Or.inl rfl) hD2
    have hW3 : pairWronskian B₁ A₁ (w3Sub 3) = 0 := by
      simpa [show upSlot 0 4 = w3Sub 3 by decide] using hW_y_of_D 4 (Or.inr (Or.inr rfl)) hD4
    have hW2 : pairWronskian B₁ A₁ (w3Sub 2) = 0 := by
      simpa [show upSlot 0 3 = w3Sub 2 by decide] using
        hkill_third_y 3 4 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hD4 (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa [show upSlot 0 4 = w3Sub 3 by decide] using hW3)
          (by simpa [show upSlot 4 3 = w3Sub 3 by decide] using hW_B100_of 3 (Or.inr rfl) hW3)
    exact hfinish_pair 2 4 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) hD2 hD4 fun j ↦ by
      fin_cases j
      · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB₁_y0, pderiv_eq_zero_of_notMem_vars hA₁_y0]
      · exact hW1
      · exact hW2
      · exact hW3
  · -- `D 4 = 0, D 2 ≠ 0, D 3 ≠ 0`:
    -- Here `y₀, y₁, y₂` are ALL dead in `(B₁, A₁)` and `(B₁₀⁰, A₁₀⁰)`, and `y₃ = Z₄` is SHARED across `U₀, U₁, U₂, U₃`!
    -- Split off `y₃ = w3Sub 3` (`B₁ = Bₐ + y₃ B_b`, `A₁ = Aₐ + y₃ A_b`, `B₁₀⁰ = B'ₐ + y₃ B'_b`, `A₁₀⁰ = A'ₐ + y₃ A'_b`)
    -- and match the `z⁰, z¹, z²` coefficients as `Z₄` varies via `w2Init 2 3` (`r=1`), `w2Init 1 3` (`r=2`), `w2Init 1 2` (`r=3`)!
    have hW1 : pairWronskian B₁ A₁ (w3Sub 1) = 0 := by
      simpa [show upSlot 0 2 = w3Sub 1 by decide] using hW_y_of_D 2 (Or.inl rfl) hD2
    have hW2 : pairWronskian B₁ A₁ (w3Sub 2) = 0 := by
      simpa [show upSlot 0 3 = w3Sub 2 by decide] using hW_y_of_D 3 (Or.inr (Or.inl rfl)) hD3
    have hW_B100_2 : pairWronskian B₁₀_0 A₁₀_0 (w3Sub 2) = 0 := hW_B100_of 2 (Or.inl rfl) hW2
    exact branchIIa_D4_zero h hAs1 hBs1 hA0 hGne hA100_ne hD2 hD3 hcancel_r hW1 hW2 hW_B100_2

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B1_main [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)
    (hB110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0)
    (hG10 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pG P)) = 0)
    (hA1_both : ¬ (evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pA1 P)) = 0 ∧ pderiv w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)) :
    ∃ c : K, pB1 P = C c * pA1 P := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have ht_expand := branchIIa_t_expand h hA0 hGne
  have hWy_transfer := branchIIa_Wy_transfer h hA0 hGne
  have ht1_clean : ∀ (a : InitialData 4 K), eval a L01_good ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        let c₁ := -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁
        eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₁₀_0 + c₁ * eval (upperProf P a r) A₁₁_1) =
          eval (upperProf P a 0) A₁ * (eval (upperProf P a r) B₁₀_0 + c₁ * eval (upperProf P a r) B₁₁_1) := by
    intro a haL haA234 r hr
    have h1 := (ht_expand a haL haA234 r hr).2.1 hA110 hB110
    dsimp only [pA1, pB1, pG] at h1
    change _ * (_ * (_ + _)) = _ * (_ + _ + _ * eval (upperProf P a r) G₁_0) at h1
    rw [hG10, map_zero, mul_zero, add_zero] at h1
    rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
    have hc₀ : -eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁ ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul haL)))
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
    have hfac : (-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) *
        (eval (upperProf P a 0) B₁ * (eval (upperProf P a r) A₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) A₁₁_1) -
          eval (upperProf P a 0) A₁ * (eval (upperProf P a r) B₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) B₁₁_1)) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc₀)
  -- Define the cleared linear combination `D r := A₁₀⁰(U_r) * A₁(L₁) - A₁₁¹(U_r) * G(L₁)` (`r ∈ {2, 3, 4}`).
  let D (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval P r A₁₀_0 * rename (lowerInitSub 1) A₁ -
      clearedUpperEval P r A₁₁_1 * rename (lowerInitSub 1) G
  have heval_D (r : Fin 5) (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval a (D r) = (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        (eval (upperProf P a r) A₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
          eval (upperProf P a r) A₁₁_1 * eval (a ∘ lowerInitSub 1) G) := by
    simp only [D, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval r hA₁₀_0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₁₁_1_deg a (fun k _ ↦ haA k)]
    ring
  -- Step 1: Deduce `hDelta0 : B₁₁¹ * A₁₀⁰ = A₁₁¹ * B₁₀⁰` cleanly (split on `D 2 = 0` vs `D 2 ≠ 0`).
  have hDelta0 : B₁₁_1 * A₁₀_0 = A₁₁_1 * B₁₀_0 := by
    by_cases hD2 : D 2 = 0
    · -- `D 2 = 0`: `A₁₀⁰(U₂) + c₁ A₁₁¹(U₂) = 0` identically, so `ht1_clean ... 2` gives `B₁₀⁰(U₂) + c₁ B₁₁¹(U₂) = 0` too!
      refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 2 (B₁₁_1 * A₁₀_0 - A₁₁_1 * B₁₀_0)
        (L01_good * clearedUpperEval P 0 A₁)
        (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) fun a haH haA ↦ ?_)
      rw [map_mul] at haH
      have haL := left_ne_zero_of_mul haH
      have haA1_0 : eval (upperProf P a 0) A₁ ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 0 hA₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hD2a := congrArg (MvPolynomial.eval a) hD2
      rw [map_zero, heval_D 2 a haA] at hD2a
      have hprod_ne : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k
      have hA_c1 : eval (upperProf P a 2) A₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
          eval (upperProf P a 2) A₁₁_1 * eval (a ∘ lowerInitSub 1) G = 0 :=
        (mul_eq_zero.mp hD2a).resolve_left hprod_ne
      have haL' := haL
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL'
      have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL'))
      have haG_1 := right_ne_zero_of_mul haL'
      have h1 := ht1_clean a haL (fun m _ _ ↦ haA m) 2 (Or.inl rfl)
      have hA0_c1 : eval (upperProf P a 2) A₁₀_0 +
          (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1 = 0 := by
        field_simp [haA1_1]; linear_combination hA_c1
      dsimp only [pA1, pB1, pG] at h1
      change eval (upperProf P a 0) B₁ *
          (eval (upperProf P a 2) A₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) =
        eval (upperProf P a 0) A₁ *
          (eval (upperProf P a 2) B₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) B₁₁_1) at h1
      rw [hA0_c1, mul_zero] at h1
      have hB0_c1 := (mul_eq_zero.mp h1.symm).resolve_left haA1_0
      have hB_c1 : eval (upperProf P a 2) B₁₀_0 * eval (a ∘ lowerInitSub 1) A₁ -
          eval (upperProf P a 2) B₁₁_1 * eval (a ∘ lowerInitSub 1) G = 0 := by
        field_simp [haA1_1] at hB0_c1; linear_combination hB0_c1
      rw [map_sub, map_mul, map_mul]
      have hfac : eval (a ∘ lowerInitSub 1) A₁ *
          (eval (upperProf P a 2) B₁₁_1 * eval (upperProf P a 2) A₁₀_0 -
            eval (upperProf P a 2) A₁₁_1 * eval (upperProf P a 2) B₁₀_0) = 0 := by
        linear_combination eval (upperProf P a 2) B₁₁_1 * hA_c1 - eval (upperProf P a 2) A₁₁_1 * hB_c1
      exact (mul_eq_zero.mp hfac).resolve_left haA1_1
    · -- `D 2 ≠ 0`: move `e_s = edgeY5 0 2` (`L₂.y₀`, moves ONLY `Z₂ = U₀.y₁`!) in `ht1_clean ... 2` to prove `hW1`!
      have hW1 : pairWronskian B₁ A₁ (w3Sub 1) = 0 := by
        let e02 : InitialVertex 4 := edgeY5 0 2 (by decide)
        let s02 : NonTop4 := ⟨lagW3 (dIdx 2 0), lagW3_ne_top4V _⟩
        have he02 : e02 = lowerInitSub 2 s02 := by decide
        have hW02 : rename (lowerInitSub 2) (wronskianSub P s02) ≠ 0 := fun h0 ↦
          wronskianSub_ne_zero h.irreducible h.fullSupport hMA s02
            (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
        let Hw : MvPolynomial (InitialVertex 4) K :=
          L01_good * D 2 * rename (lowerInitSub 2) (wronskianSub P s02)
        have hHw : Hw ≠ 0 := mul_ne_zero (mul_ne_zero hL01_good hD2) hW02
        refine eq_zero_of_eval_upperProf_zero h 0 (pairWronskian B₁ A₁ (w3Sub 1)) Hw hHw fun a haH haA ↦ ?_
        rw [map_mul] at haH
        let Gbad := L01_good * D 2 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
        have haGbad : eval a Gbad ≠ 0 := by
          dsimp only [Gbad]; rw [map_mul, map_prod]
          exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
        obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
          exists_two_lowerZ_of_wronskian hMA he02 a (right_ne_zero_of_mul haH) Gbad haGbad
        have hU0_upd (t : K) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
            eval (upperProf P (update a e02 t) 0) Q =
              eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t) 2)) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hu1 : u = w3Sub 1
          · subst hu1; rw [update_self, show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide)]
          · rw [update_of_ne hu1]
            by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
            · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
              have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e02 := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
                simp only [Fin.insertNth_apply_same, e02, edgeY5_val] at h1; exact Bool.noConfusion h1
              exact update_of_ne hne t a
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
              set m := missCoord (Fin.insertNth 0 true u.1)
              have hm2 : m ≠ 2 := fun hm2' ↦ hu1 (heq_u.trans (by rw [hm2']; decide))
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id a m e02 t (edgeY5_not_in_lower (by decide) hne_m hm2)
        have hU2_const (t : K) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
            eval (upperProf P (update a e02 t) 2) Q = eval (upperProf P a 2) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
          · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
            have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e02 := fun heq ↦ by
              have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
              simp only [Fin.insertNth_apply_same, e02, edgeY5_val] at h1; exact Bool.noConfusion h1
            exact update_of_ne hne t a
          · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
            set m := missCoord (Fin.insertNth 2 true u.1)
            have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
              have hup0 : upSlot 2 0 = w3Sub 0 := by decide
              rw [← hup0, ← hm0', ← heq_u]; exact hu)
            rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
            exact lowerZ_update_of_not_mem hMA id a m e02 t (edgeY5_not_in_lower (by decide) hm0 hne_m)
        have hL1_const (t : K) : (update a e02 t ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
          comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a t
        have h1 := ht1_clean (update a e02 t₁)
          (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ht₁)))
          (fun m _ _ ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₁))) m (Finset.mem_univ m))
          2 (Or.inl rfl)
        have h2 := ht1_clean (update a e02 t₂)
          (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ht₂)))
          (fun m _ _ ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₂))) m (Finset.mem_univ m))
          2 (Or.inl rfl)
        rw [hU0_upd t₁ B₁ hB₁_y0, hU0_upd t₁ A₁ hA₁_y0, hL1_const t₁,
          hU2_const t₁ A₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)),
          hU2_const t₁ A₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0)),
          hU2_const t₁ B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)),
          hU2_const t₁ B₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0))] at h1
        rw [hU0_upd t₂ B₁ hB₁_y0, hU0_upd t₂ A₁ hA₁_y0, hL1_const t₂,
          hU2_const t₂ A₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0)),
          hU2_const t₂ A₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0)),
          hU2_const t₂ B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)),
          hU2_const t₂ B₁₁_1 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0))] at h2
        have haD2 : eval (upperProf P a 2) A₁₀_0 +
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1 ≠ 0 := by
          have hD2a := right_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul] at haH))
          rw [heval_D 2 a haA] at hD2a
          have haL' := left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul] at haH))
          rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL'
          have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL'))
          intro h0; apply right_ne_zero_of_mul hD2a
          field_simp [haA1_1] at h0; linear_combination h0
        have hcross : eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₁) 2)) B₁ *
            eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₂) 2)) A₁ =
          eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₂) 2)) B₁ *
            eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₁) 2)) A₁ := by
          have hfac : (eval (upperProf P a 2) A₁₀_0 +
              (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) *
              (eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₁) 2)) B₁ *
                eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₂) 2)) A₁ -
              eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₂) 2)) B₁ *
                eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₁) 2)) A₁) = 0 := by
            linear_combination eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₂) 2)) A₁ * h1 -
              eval (update (upperProf P a 0) (w3Sub 1) (lowerZ P id (update a e02 t₁) 2)) A₁ * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haD2)
        exact eval_pairWronskian_eq_zero_of_two_points (hB₁_deg (w3Sub 1)) (hA₁_deg (w3Sub 1))
          (upperProf P a 0) hzne hcross
      have h10_rel : B₁₁ * A₁₀ = A₁₁ * B₁₀ := by
        have h1 : B₁₁ * A₁ = A₁₁ * B₁ := by
          have hw := hW1; rw [pairWronskian] at hw; linear_combination hw
        have h2 := congrArg (evalZeroVar (w3Sub 1)) h1
        have hez_pd (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf (w3Sub 1) ≤ 1) :
            evalZeroVar (w3Sub 1) (pderiv (w3Sub 1) Q) = pderiv (w3Sub 1) Q := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
          rw [map_sub, eval_evalZeroVar]
          have heq := eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one hQd) g 0
          rw [heq, sub_self]
        rw [map_mul, map_mul, hez_pd B₁ (hB₁_deg (w3Sub 1)), hez_pd A₁ (hA₁_deg (w3Sub 1))] at h2
        exact h2
      have hA11_eq : A₁₁ = X w23Sub * A₁₁_1 := by
        have h' := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub)
        change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h'; rwa [hA110, add_zero] at h'
      have hB11_eq : B₁₁ = X w23Sub * B₁₁_1 := by
        have h' := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub)
        change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h'; rwa [hB110, add_zero] at h'
      have h1 := h10_rel
      rw [hA11_eq, hB11_eq] at h1
      have hfac : X w23Sub * (B₁₁_1 * A₁₀ - A₁₁_1 * B₁₀) = 0 := by linear_combination h1
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (X_ne_zero w23Sub))
      have h3 := congrArg (evalZeroVar w23Sub) h2
      have hez_pd (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf w23Sub ≤ 1) :
          evalZeroVar w23Sub (pderiv w23Sub Q) = pderiv w23Sub Q := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar]
        have heq := eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one hQd) g 0
        rw [heq, sub_self]
      rw [map_mul, map_mul, hez_pd B₁₁ (hB₁₁_deg w23Sub), hez_pd A₁₁ (hA₁₁_deg w23Sub)] at h3
      exact h3
  -- Now `c₁` cancels from `ht1_clean`!
  by_cases hA100_ne : A₁₀_0 ≠ 0
  · -- Helper: whenever `eval a (D r) ≠ 0`, `B₁(U₀) * A₁₀⁰(U_r) = B₁₀⁰(U_r) * A₁(U₀)`!
    have hcancel_r (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) (a : InitialData 4 K)
        (haL : eval a L01_good ≠ 0) (haDr : eval a (D r) ≠ 0)
        (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
        eval (upperProf P a 0) B₁ * eval (upperProf P a r) A₁₀_0 =
          eval (upperProf P a r) B₁₀_0 * eval (upperProf P a 0) A₁ := by
      have h1 := ht1_clean a haL (fun m _ _ ↦ haA m) r hr
      have haL' := haL
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL'
      have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL'))
      have hc1_ne : eval (upperProf P a r) A₁₀_0 +
          (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) A₁₁_1 ≠ 0 := by
        rw [heval_D r a haA] at haDr
        intro h0; apply right_ne_zero_of_mul haDr
        field_simp [haA1_1] at h0; linear_combination h0
      have hdel := congrArg (MvPolynomial.eval (upperProf P a r)) hDelta0
      simp only [map_mul] at hdel
      have hfac : (eval (upperProf P a r) A₁₀_0 +
          (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) A₁₁_1) *
          (eval (upperProf P a 0) B₁ * eval (upperProf P a r) A₁₀_0 -
            eval (upperProf P a r) B₁₀_0 * eval (upperProf P a 0) A₁) = 0 := by
        linear_combination eval (upperProf P a r) A₁₀_0 * h1 +
          (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 0) A₁ * hdel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc1_ne)
    by_cases hDall : D 2 ≠ 0 ∧ D 3 ≠ 0 ∧ D 4 ≠ 0
    · -- All three `D 2, D 3, D 4` nonzero: `ratio_const_of_equal_upper0_234` applies directly!
      exact ratio_const_of_equal_upper0_234 h hB₁_deg hA₁_deg hB₁₀_0_deg hA₁₀_0_deg
        hB₁_y0 hA₁_y0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0)) (hnot_y0_ez _ _ (hnot_y0_ez _ _ hA₁_y0))
        hA₁_ne hA100_ne (fun hW ↦ (hWy_transfer hW).2.1) (L01_good * D 2 * D 3 * D 4)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good hDall.1) hDall.2.1) hDall.2.2)
        (fun a haG haA r hr ↦ by
          rw [map_mul, map_mul, map_mul] at haG
          have haL := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
          have haDr : eval a (D r) ≠ 0 := by
            rcases hr with rfl | rfl | rfl
            · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
            · exact right_ne_zero_of_mul (left_ne_zero_of_mul haG)
            · exact right_ne_zero_of_mul haG
          exact hcancel_r r hr a haL haDr haA)
    · exact branchIIa_sub3B1_Dr_zero h hAs1 hBs1 hA0 hGne hA100_ne hDall hcancel_r
  · -- `A₁₀⁰ = 0` and `A₁₁¹ ≠ 0`: then `B₁₀⁰ = 0` (from `hDelta0`), so `c₁` cancels directly!
    push Not at hA100_ne
    have hA111_ne : A₁₁_1 ≠ 0 := fun h0 ↦ hA1_both ⟨hA100_ne, h0⟩
    have hB100_z : B₁₀_0 = 0 := by
      rw [hA100_ne, mul_zero] at hDelta0
      exact (mul_eq_zero.mp hDelta0.symm).resolve_left hA111_ne
    exact ratio_const_of_equal_upper0_234 h hB₁_deg hA₁_deg hB₁₁_1_deg hA₁₁_1_deg
      hB₁_y0 hA₁_y0 (hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0)) (hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0))
      hA₁_ne hA111_ne (fun hW ↦ (hWy_transfer hW).2.2.1 hA110 hB110) L01_good hL01_good
      (fun a haL haA r hr ↦ by
        have h1 := ht1_clean a haL (fun m _ _ ↦ haA m) r hr
        simp only [hA100_ne, hB100_z, map_zero, zero_add] at h1
        rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
        have hc₁ : -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁ ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul haL))
            (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
        have hfac : (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) *
            (eval (upperProf P a 0) B₁ * eval (upperProf P a r) A₁₁_1 -
              eval (upperProf P a r) B₁₁_1 * eval (upperProf P a 0) A₁) = 0 := by
          linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc₁))

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B2_B100_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)
    (hB110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0)
    (hA10 : evalZeroVar (w3Sub 1) (pA1 P) = 0) :
    evalZeroVar w23Sub (evalZeroVar (w3Sub 1) (pB1 P)) = 0 := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have hU01 := branchIIa_U01 h hA0 hGne
  have hA11_eq : A₁₁ = X w23Sub * A₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub); change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h; rwa [hA110, add_zero] at h
  have hB11_eq : B₁₁ = X w23Sub * B₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub); change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h; rwa [hB110, add_zero] at h
  have hA1_fac : A₁ = X (w3Sub 1) * (X w23Sub * A₁₁_1) := by
    have h1 : A₁ = X (w3Sub 1) * A₁₁ + A₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1))
    rw [hA10, add_zero, hA11_eq] at h1; exact h1
  have hA111_ne : A₁₁_1 ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA1_fac, h0, mul_zero, mul_zero])
  have hA100_z : A₁₀_0 = 0 := by show evalZeroVar w23Sub A₁₀ = 0; rw [hA10, map_zero]
  let a34 : InitialVertex 4 := w2Init 3 4 (by decide)
  have ha34_L0 : a34 = lowerInitSub 0 w23Sub := by decide
  have ha34_L1 : a34 = lowerInitSub 1 w23Sub := by decide
  have ha34_L2 : a34 = lowerInitSub 2 w23Sub := by decide
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
  have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
  let a034 : InitialVertex 4 := edgeY5 1 2 (by decide)
  have ha034_L1 : a034 = lowerInitSub 1 (w3Sub 1) := by decide
  have ha034_L2 : a034 = lowerInitSub 2 (w3Sub 1) := by decide
  have hw_U0_w23 : Cube.weight (Fin.insertNth (0 : Fin 5) true w23Sub.1) < 4 := by decide
  have ha034_U0 : (⟨Fin.insertNth (0 : Fin 5) true w23Sub.1, hw_U0_w23⟩ : InitialVertex 4) = a034 := Subtype.ext (by dsimp only; decide)
  have hw_U1_w23 : Cube.weight (Fin.insertNth (1 : Fin 5) true w23Sub.1) < 4 := by decide
  have he_s_U1 : (⟨Fin.insertNth (1 : Fin 5) true w23Sub.1, hw_U1_w23⟩ : InitialVertex 4) = e_s := Subtype.ext (by dsimp only; decide)
  have hA111_y1 : w3Sub 1 ∉ A₁₁_1.vars := fun hv ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)
  have hB111_y1 : w3Sub 1 ∉ B₁₁_1.vars := fun hv ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)
  have hA111_w23 : w23Sub ∉ A₁₁_1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₁₁_deg w23Sub)
  have hB111_w23 : w23Sub ∉ B₁₁_1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁₁_deg w23Sub)
  have hA111_y0 : w3Sub 0 ∉ A₁₁_1.vars := hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0)
  have hB111_y0 : w3Sub 0 ∉ B₁₁_1.vars := hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0)
  have hA111_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁₁_1 ≠ 0 := fun h0 ↦
    hA111_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  -- Step 3B2.1: From `hU01` + varying `a34` (`L₂.w₂₃`, moves ONLY `Z₂ = U₀.y₁ = U₁.y₁`!), deduce
  -- `B₁₀(U₀) * A₁₁(U₁) = A₁₁(U₀) * B₁₀(U₁)`, and setting `e_s = a₁₃₄ → 0` immediately forces `B₁₀⁰ = 0`!
  have hB10_rel : ∀ a : InitialData 4 K, eval a (L01_good * (∏ m : Fin 5, lowerA4 (polyFn P) m)) ≠ 0 →
      eval (upperProf P a 0) B₁₀ * eval (upperProf P a 1) A₁₁ =
        eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₀ := by
    have hW23_ne : rename (lowerInitSub 2) (wronskianSub P w23Sub) ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero h.irreducible h.fullSupport hMA w23Sub
        (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
    have hpoly : clearedUpperEval P 0 B₁₀ * clearedUpperEval P 1 A₁₁ =
        clearedUpperEval P 0 A₁₁ * clearedUpperEval P 1 B₁₀ := by
      let Hw := L01_good * rename (lowerInitSub 2) (wronskianSub P w23Sub) * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 2) G
      have hHw : Hw ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hL01_good hW23_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) (hG_L_ne 2)
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hw) hHw fun a haH ↦ ?_)
      rw [map_mul, map_mul, map_mul, map_prod] at haH
      have haW : eval (a ∘ lowerInitSub 2) (wronskianSub P w23Sub) ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)); rwa [eval_rename] at this
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haH))) m (Finset.mem_univ m)
      let Gbad := L01_good * (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 2
      -- Wait: we only need `Z₂(t₁) ≠ 0`, `Z₂(t₂) ≠ 0`, `Z₂(t₁) ≠ Z₂(t₂)`! Put `lowerB4 2` in `Gbad`!
      have hB4_2_ne : lowerB4 (polyFn P) 2 ≠ 0 := by
        rw [lowerB4_eq_rename_topBSub hMA]
        exact fun h0 ↦ topBSub_ne_zero_of_allDeg h
          (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
      -- Actually use `Gbad' := L01_good * (∏ m, lowerA4 m)` and `exists_two_lowerZ_of_wronskian` directly,
      -- and note `Z₂(t₁), Z₂(t₂)` can have at most ONE equal to `0`? Wait: we need BOTH `≠ 0` to cancel `Z₂`, so include `lowerB4 2`!
      -- Wait: at `a`, `lowerB4 2` might be `0` unless `lowerB4 2` is in `Hw`! So use `lowerB4 (polyFn P) 2` in `Hw` instead of `rename (lowerInitSub 2) G`!
      -- Even simpler: without canceling `Z₂`, `z * (c₀ + z * c₁) = 0` at `z₁ ≠ z₂`: if `z₁ ≠ 0` and `z₂ ≠ 0`, `c₀ = c₁ = 0`!
      -- Better yet: check `lowerB4 (polyFn P) 2`! Wait: let's just put `lowerB4 (polyFn P) 2` in `Hw`? We already bound `Hw` above!
      -- Even cleaner: `exists_two_lowerZ_of_wronskian` works with ANY `t` where `Gbad ≠ 0` — we can get `Z₂ ≠ 0` by passing
      -- `Gbad0 := L01_good * (∏ m, lowerA4 m)`? Wait: if `Z₂(t₁) = 0`, then `t₁` doesn't cancel `Z₂`!
      -- So let's just check: at `update a a34 t`, `c₀ * z + c₁ * z² = 0` for ALL `t` outside `badP`!
      -- By `hmob_quad` (which we JUST proved above!! Wait: `hmob_quad` is in the other branch — write the 8-line version here!),
      -- `c₀ * (p + q t)(u + v t) + c₁ * (p + q t)² = 0` with `p v - q u ≠ 0` IMMEDIATELY gives **`c₀ = 0 ∧ c₁ = 0`** WITHOUT needing `Z₂ ≠ 0` at `a`!!
      let g2 := a ∘ lowerInitSub 2
      let u := eval g2 (evalZeroVar w23Sub (topASub P))
      let v := eval g2 (pderiv w23Sub (topASub P))
      let p := -eval g2 (evalZeroVar w23Sub (topBSub P))
      let q := -eval g2 (pderiv w23Sub (topBSub P))
      have hdet : p * v - q * u ≠ 0 := by
        intro h0; apply haW
        have hW0 : eval (update g2 w23Sub 0) (wronskianSub P w23Sub) = eval g2 (wronskianSub P w23Sub) :=
          eval_update_of_notMem (notMem_vars_wronskianSub hMA w23Sub) g2 0
        rw [← hW0, wronskianSub, map_sub, map_mul, map_mul,
          ← eval_evalZeroVar w23Sub (topASub P) g2, ← eval_evalZeroVar w23Sub (topBSub P) g2,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA w23Sub)) g2 0,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA w23Sub)) g2 0]
        dsimp only [p, q, u, v] at h0; linear_combination -h0
      have hZ2_t (t : K) : lowerZ P id (update a a34 t) 2 = (p + q * t) / (u + v * t) := by
        rw [lowerZ_id_eq hMA]
        have hL2 : (update a a34 t ∘ lowerInitSub 2) = update g2 w23Sub t := by
          funext w; dsimp only [Function.comp_apply, g2]; by_cases hw : w = w23Sub
          · subst hw; rw [← ha34_L2, update_self, update_self]
          · rw [Function.update_of_ne (fun heq ↦ hw (lowerInitSub_injective 2 (heq.trans ha34_L2))) t a,
              Function.update_of_ne hw t (a ∘ lowerInitSub 2)]; rfl
        rw [hL2, eval_update_linear (degreeOf_topASub_le_one hMA w23Sub),
          eval_update_linear (degreeOf_topBSub_le_one hMA w23Sub)]
        dsimp only [p, q, u, v]; ring
      have ha34_not_L34 (m : Fin 5) (hm : m = 3 ∨ m = 4) : ∀ w : NonTop4, lowerInitSub m w ≠ a34 := by
        intro w heq; have hbit := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        rw [lowerInitSub_val, Fin.insertNth_apply_same] at hbit
        rcases hm with rfl | rfl <;> (simp only [a34, w2Init] at hbit; exact Bool.noConfusion hbit)
      have hU01_a34 (r : Fin 5) (hr : r = 0 ∨ r = 1) (Q : MvPolynomial NonTop4 K)
          (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (t : K) :
          eval (upperProf P (update a a34 t) r) Q = eval (upperProf P a r) Q := by
        refine eval_congr_vars fun w hw' ↦ ?_
        by_cases hwt : Cube.weight (Fin.insertNth r true w.1) < 4
        · rw [upperProf_of_lt P _ r w hwt, upperProf_of_lt P _ r w hwt]
          have hne' : (⟨Fin.insertNth r true w.1, hwt⟩ : InitialVertex 4) ≠ a34 := fun heq ↦ by
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r) heq
            dsimp only at h1; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
            rcases hr with rfl | rfl <;> (simp only [a34, w2Init] at h1; exact Bool.noConfusion h1)
          exact update_of_ne hne' t a
        · obtain ⟨heq_w, hne_m⟩ := eq_upSlot_of_not_lt r w hwt
          set m := missCoord (Fin.insertNth r true w.1)
          have hm34 : m = 3 ∨ m = 4 := by
            by_contra hnot; push Not at hnot
            rcases hr with rfl | rfl
            · rcases fin5_cases m with hm | hm | hm | hm | hm
              · exact hne_m hm
              · exact hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← hm, ← heq_w]; exact hw')
              · exact hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm, ← heq_w]; exact hw')
              · exact hnot.1 hm
              · exact hnot.2 hm
            · rcases fin5_cases m with hm | hm | hm | hm | hm
              · exact hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm, ← heq_w]; exact hw')
              · exact hne_m hm
              · exact hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← hm, ← heq_w]; exact hw')
              · exact hnot.1 hm
              · exact hnot.2 hm
          rw [heq_w, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a34 t (ha34_not_L34 m hm34)
      let Gbad0 := L01_good * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have haGbad0 : eval a Gbad0 ≠ 0 := by
        dsimp only [Gbad0]; rw [map_mul, map_prod]
        exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
          (right_ne_zero_of_mul (left_ne_zero_of_mul haH))
      let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = a34 then Polynomial.X else Polynomial.C (a w)) Gbad0
      have hbadP_eval (t : K) : Polynomial.eval t badP = eval (update a a34 t) Gbad0 := by
        dsimp only [badP]
        induction Gbad0 using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hw : w = a34 <;> simp [hw]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ haGbad0 (by
        have := congrArg (fun r' : Polynomial K ↦ r'.eval (a a34)) h0
        rw [hbadP_eval, update_eq_self, Polynomial.eval_zero] at this; exact this)
      let c₁ := eval (upperProf P a 0) B₁₀ * eval (upperProf P a 1) A₁₁ -
        eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₀
      let c₂ := eval (upperProf P a 0) B₁₁ * eval (upperProf P a 1) A₁₁ -
        eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₁
      let X₁ : Polynomial K := Polynomial.C u + Polynomial.C v * Polynomial.X
      let X₂ : Polynomial K := Polynomial.C p + Polynomial.C q * Polynomial.X
      have hQ0 : Polynomial.C c₁ * X₂ * X₁ + Polynomial.C c₂ * X₂ ^ 2 = 0 :=
        poly_eq_zero_of_eval_zero_outside _ badP hbadP_ne fun t ht ↦ by
          rw [hbadP_eval] at ht; rw [map_mul, map_prod] at ht
          have htA : ∀ m : Fin 5, eval (update a a34 t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m)
          have huv_ne : u + v * t ≠ 0 := by
            have hA2 := htA 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at hA2
            have hL2 : (update a a34 t ∘ lowerInitSub 2) = update g2 w23Sub t := by
              funext w; dsimp only [Function.comp_apply, g2]; by_cases hw : w = w23Sub
              · subst hw; rw [← ha34_L2, update_self, update_self]
              · rw [Function.update_of_ne (fun heq ↦ hw (lowerInitSub_injective 2 (heq.trans ha34_L2))) t a,
                  Function.update_of_ne hw t (a ∘ lowerInitSub 2)]; rfl
            rw [hL2, eval_update_linear (degreeOf_topASub_le_one hMA w23Sub)] at hA2
            dsimp only [u, v]; rwa [mul_comm v t]
          have hcr := hU01 (update a a34 t) (left_ne_zero_of_mul ht) (fun m _ _ ↦ htA m)
          have hA_exp (r : Fin 5) (hr : r = 0 ∨ r = 1) :
              eval (upperProf P (update a a34 t) r) A₁ =
                ((p + q * t) / (u + v * t)) * eval (upperProf P a r) A₁₁ := by
            have h1 : A₁ = X (w3Sub 1) * A₁₁ + A₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1))
            rw [hA10, add_zero] at h1
            rw [h1, map_mul, eval_X,
              show upperProf P (update a a34 t) r (w3Sub 1) = lowerZ P id (update a a34 t) 2 by
                rw [show w3Sub 1 = upSlot r 2 by rcases hr with rfl | rfl <;> decide,
                  upperProf_upSlot P _ (by rcases hr with rfl | rfl <;> decide)],
              hZ2_t t,
              hU01_a34 r hr A₁₁ (hnot_y0_pd _ _ hA₁_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))) t]
          have hB_exp (r : Fin 5) (hr : r = 0 ∨ r = 1) :
              eval (upperProf P (update a a34 t) r) B₁ =
                ((p + q * t) / (u + v * t)) * eval (upperProf P a r) B₁₁ + eval (upperProf P a r) B₁₀ := by
            have hB1s : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
            rw [hB1s, map_add, map_mul, eval_X,
              show upperProf P (update a a34 t) r (w3Sub 1) = lowerZ P id (update a a34 t) 2 by
                rw [show w3Sub 1 = upSlot r 2 by rcases hr with rfl | rfl <;> decide,
                  upperProf_upSlot P _ (by rcases hr with rfl | rfl <;> decide)],
              hZ2_t t,
              hU01_a34 r hr B₁₁ (hnot_y0_pd _ _ hB₁_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))) t,
              hU01_a34 r hr B₁₀ (hnot_y0_ez _ _ hB₁_y0) (notMem_vars_evalZeroVar (w3Sub 1) B₁) t]
          rw [hA_exp 0 (Or.inl rfl), hA_exp 1 (Or.inr rfl), hB_exp 0 (Or.inl rfl), hB_exp 1 (Or.inr rfl)] at hcr
          simp only [X₁, X₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          have hmul : (u + v * t) ^ 2 *
              (((p + q * t) / (u + v * t) * eval (upperProf P a 0) B₁₁ + eval (upperProf P a 0) B₁₀) *
                ((p + q * t) / (u + v * t) * eval (upperProf P a 1) A₁₁) -
              ((p + q * t) / (u + v * t) * eval (upperProf P a 0) A₁₁) *
                ((p + q * t) / (u + v * t) * eval (upperProf P a 1) B₁₁ + eval (upperProf P a 1) B₁₀)) = 0 := by
            rw [sub_eq_zero.mpr hcr, mul_zero]
          field_simp [huv_ne] at hmul; dsimp only [c₁, c₂]; linear_combination hmul
      have hX₂_ne : X₂ ≠ 0 := fun h0 ↦ hdet (by
        have hp0 : p = 0 := by simpa [X₂] using congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0
        have hq0 : q = 0 := by simpa [X₂] using congrArg (fun r' : Polynomial K ↦ r'.coeff 1) h0
        simp [hp0, hq0])
      have hlin : Polynomial.C c₁ * X₁ + Polynomial.C c₂ * X₂ = 0 :=
        (mul_eq_zero.mp (show X₂ * (Polynomial.C c₁ * X₁ + Polynomial.C c₂ * X₂) = 0 by linear_combination hQ0)).resolve_left hX₂_ne
      have hc1_0 : c₁ = 0 := by
        have h0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hlin
        have h1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hlin
        simp only [X₁, X₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_zero, mul_zero, add_zero] at h0
        have h1' : c₁ * v + c₂ * q = 0 := by
          have : (Polynomial.C c₁ * X₁ + Polynomial.C c₂ * X₂).coeff 1 = c₁ * v + c₂ * q := by
            dsimp only [X₁, X₂]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]; simp
          rwa [this] at h1
        have hfac : (p * v - q * u) * c₁ = 0 := by linear_combination p * h1' - q * h0
        exact (mul_eq_zero.mp hfac).resolve_left hdet
      simp only [map_sub, map_mul, eval_clearedUpperEval 0 hB₁₀_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hA₁₁_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hB₁₀_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hA₁₁_deg a (fun k _ ↦ haA k)]
      linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hc1_0
    intro a ha
    rw [map_mul, map_prod] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_mul, eval_clearedUpperEval 0 hB₁₀_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hA₁₁_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hB₁₀_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hA₁₁_deg a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 0) B₁₀ * eval (upperProf P a 1) A₁₁ -
          eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₀) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
  -- Setting `e_s = a₁₃₄ → 0` in `hB10_rel` immediately forces `B₁₀⁰ = 0`!
  have hB100_z : B₁₀_0 = 0 := by
    have hA11_ne : A₁₁ ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA1_fac, ← hA11_eq, h0, mul_zero])
    refine eq_zero_of_eval_upperProf_zero h 1 B₁₀_0 (rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G *
        rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G * rename (lowerInitSub 2) A₁ *
        (X a34 : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 0 A₁₁)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA111_L_ne 0) (hG_L_ne 0))
        (hA₁_L_ne 1)) (hG_L_ne 1)) (hA₁_L_ne 2)) (X_ne_zero a34))
        (clearedUpperEval_ne_zero h 0 hA₁₁_deg hA11_ne)) fun a haH haA ↦ ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
    have haA111_0 : eval (a ∘ lowerInitSub 0) A₁₁_1 ≠ 0 := by
      have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
      rwa [eval_rename] at this
    have haG_0 : eval (a ∘ lowerInitSub 0) G ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
      rwa [eval_rename] at this
    have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
      rwa [eval_rename] at this
    have haG_1 : eval (a ∘ lowerInitSub 1) G ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
      rwa [eval_rename] at this
    have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
      rwa [eval_rename] at this
    have haa34 : a a34 ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_X] at this
    have haA11_u0 : eval (upperProf P a 0) A₁₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haH
      rw [eval_clearedUpperEval 0 hA₁₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hU0_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
        have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
          simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
        set m := missCoord (Fin.insertNth 0 true u.1)
        have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm2', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
    have hU1_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
        (hQw23 : w23Sub ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
      · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
        have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
          have hu23 : u = w23Sub := Subtype.ext (insertNth_bool_injective 1 true (congrArg Subtype.val (heq.trans he_s_U1.symm)))
          exact hQw23 (hu23 ▸ hu)
        exact update_of_ne hne s a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
        set m := missCoord (Fin.insertNth 1 true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
        have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← hm2', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hm2)
    have hL0s (s : K) : (update a e_s s ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
      funext u; by_cases hu : u = w3Sub 1
      · subst hu; simp [he_s_L0]
      · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 0 (h'.trans he_s_L0)))]
    have hL2s (s : K) : (update a e_s s ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; simp [he_s_L2]
      · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 2 (h'.trans he_s_L2)))]
    have hL1s (s : K) : (update a e_s s ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
      comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
    let g0_0 := eval (a ∘ lowerInitSub 0) G₀
    let g1_0 := eval (a ∘ lowerInitSub 0) G₁
    have hg_bad_ne : Polynomial.X * (Polynomial.C g0_0 + Polynomial.C g1_0 * Polynomial.X) ≠ 0 := by
      refine mul_ne_zero Polynomial.X_ne_zero fun h0 ↦ haG_0 ?_
      have h00 : g0_0 = 0 := by simpa using congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0
      have h01 : g1_0 = 0 := by simpa using congrArg (fun r' : Polynomial K ↦ r'.coeff 1) h0
      have hdec := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) (eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1)))
      rw [map_add, map_mul] at hdec; dsimp only [g0_0, g1_0] at h00 h01
      rw [h00, h01, mul_zero, add_zero] at hdec; exact hdec
    have hlin := lin_coeffs_eq_zero_outside
      (-(eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₀_0))
      (eval (upperProf P a 0) B₁₀ * eval (upperProf P a 1) A₁₁_1 -
        eval (upperProf P a 0) A₁₁ * eval (upperProf P a 1) B₁₀_1)
      (Polynomial.X * (Polynomial.C g0_0 + Polynomial.C g1_0 * Polynomial.X)) hg_bad_ne fun s hs ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at hs
        have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
        have hgs0 : g0_0 + g1_0 * s ≠ 0 := right_ne_zero_of_mul hs
        have hA1L0s : eval (update a e_s s ∘ lowerInitSub 0) A₁ = s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) := by
          rw [hL0s s, hA1_fac, map_mul, map_mul, eval_X, eval_X, update_self,
            Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← ha34_L0]
          rw [eval_update_of_notMem (hA111_y1) _ s]
        have hGL0s : eval (update a e_s s ∘ lowerInitSub 0) G = g0_0 + g1_0 * s := by
          rw [hL0s s]; conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1))]
          rw [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ s,
            eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) G) _ s]
          dsimp only [g0_0, g1_0]; ring
        have hAms : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
          intro m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1L0s, hL0s s, eval_X,
              Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
            have h0 := haA 0; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h0
            exact mul_ne_zero (left_ne_zero_of_mul h0) (mul_ne_zero hs0 (mul_ne_zero haa34 haA111_0))
          · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL1s s]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
          · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2s s, hA_eq, map_mul, eval_X, update_self]
            rw [eval_update_of_notMem (hA₁_y0) _ s]
            exact mul_ne_zero hs0 haA1_2
          all_goals
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s,
              ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
            exact haA _
        have hL01s : eval (update a e_s s) L01_good ≠ 0 := by
          rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, hA1L0s, hGL0s, hL1s s]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (mul_ne_zero haa34 haA111_0)) haA1_1) hgs0) haG_1
        have hrel := hB10_rel (update a e_s s) (by
          rw [map_mul, map_prod]; exact mul_ne_zero hL01s (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAms m))
        rw [hU0_es B₁₀ (hnot_y0_ez _ _ hB₁_y0) (notMem_vars_evalZeroVar (w3Sub 1) B₁) s,
          hU0_es A₁₁ (hnot_y0_pd _ _ hA₁_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))) s] at hrel
        have hA11_u1 : eval (upperProf P (update a e_s s) 1) A₁₁ = s * eval (upperProf P a 1) A₁₁_1 := by
          rw [hA11_eq, map_mul, eval_X, upperProf_of_lt P _ 1 w23Sub hw_U1_w23, he_s_U1, update_self,
            hU1_es A₁₁_1 hA111_y0 hA111_y1 hA111_w23 s]
        have hB10_u1 : eval (upperProf P (update a e_s s) 1) B₁₀ =
            eval (upperProf P a 1) B₁₀_0 + s * eval (upperProf P a 1) B₁₀_1 := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hB₁₀_deg w23Sub)]
          rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w23Sub hw_U1_w23, he_s_U1, update_self,
            hU1_es B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
              (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv))
              (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_deg w23Sub)) s,
            hU1_es B₁₀_0 (hnot_y0_ez _ _ (hnot_y0_ez _ _ hB₁_y0))
              (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (by
                have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                · simp at hvw
                · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw))
              (notMem_vars_evalZeroVar w23Sub _) s]
          ring
        rw [hA11_u1, hB10_u1] at hrel; linear_combination hrel
    exact (mul_eq_zero.mp (neg_eq_zero.mp hlin.1)).resolve_left haA11_u0
  exact hB100_z

set_option maxHeartbeats 1200000 in
private theorem branchIIa_sub3B2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pA1 P)) = 0)
    (hB110 : evalZeroVar w23Sub (pderiv (w3Sub 1) (pB1 P)) = 0)
    (hA10 : evalZeroVar (w3Sub 1) (pA1 P) = 0) :
    ∃ c : K, pB1 P = C c * pA1 P := by
  have hMA := h.multiAffine
  dsimp only [pA1, pB1, pG, pL01Good, pD] at *
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have ht_expand := branchIIa_t_expand h hA0 hGne
  have hWy_transfer := branchIIa_Wy_transfer h hA0 hGne
  have hA11_eq : A₁₁ = X w23Sub * A₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hA₁₁_deg w23Sub); change A₁₁ = X w23Sub * A₁₁_1 + A₁₁_0 at h; rwa [hA110, add_zero] at h
  have hB11_eq : B₁₁ = X w23Sub * B₁₁_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₁_deg w23Sub); change B₁₁ = X w23Sub * B₁₁_1 + B₁₁_0 at h; rwa [hB110, add_zero] at h
  have hA1_fac : A₁ = X (w3Sub 1) * (X w23Sub * A₁₁_1) := by
    have h1 : A₁ = X (w3Sub 1) * A₁₁ + A₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1))
    rw [hA10, add_zero, hA11_eq] at h1; exact h1
  have hA111_ne : A₁₁_1 ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA1_fac, h0, mul_zero, mul_zero])
  have hA100_z : A₁₀_0 = 0 := by show evalZeroVar w23Sub A₁₀ = 0; rw [hA10, map_zero]
  let a34 : InitialVertex 4 := w2Init 3 4 (by decide)
  have ha34_L0 : a34 = lowerInitSub 0 w23Sub := by decide
  have ha34_L1 : a34 = lowerInitSub 1 w23Sub := by decide
  have ha34_L2 : a34 = lowerInitSub 2 w23Sub := by decide
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
  have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
  let a034 : InitialVertex 4 := edgeY5 1 2 (by decide)
  have ha034_L1 : a034 = lowerInitSub 1 (w3Sub 1) := by decide
  have ha034_L2 : a034 = lowerInitSub 2 (w3Sub 1) := by decide
  have hw_U0_w23 : Cube.weight (Fin.insertNth (0 : Fin 5) true w23Sub.1) < 4 := by decide
  have ha034_U0 : (⟨Fin.insertNth (0 : Fin 5) true w23Sub.1, hw_U0_w23⟩ : InitialVertex 4) = a034 := Subtype.ext (by dsimp only; decide)
  have hw_U1_w23 : Cube.weight (Fin.insertNth (1 : Fin 5) true w23Sub.1) < 4 := by decide
  have he_s_U1 : (⟨Fin.insertNth (1 : Fin 5) true w23Sub.1, hw_U1_w23⟩ : InitialVertex 4) = e_s := Subtype.ext (by dsimp only; decide)
  have hA111_y1 : w3Sub 1 ∉ A₁₁_1.vars := fun hv ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)
  have hB111_y1 : w3Sub 1 ∉ B₁₁_1.vars := fun hv ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv)
  have hA111_w23 : w23Sub ∉ A₁₁_1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₁₁_deg w23Sub)
  have hB111_w23 : w23Sub ∉ B₁₁_1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁₁_deg w23Sub)
  have hA111_y0 : w3Sub 0 ∉ A₁₁_1.vars := hnot_y0_pd _ _ (hnot_y0_pd _ _ hA₁_y0)
  have hB111_y0 : w3Sub 0 ∉ B₁₁_1.vars := hnot_y0_pd _ _ (hnot_y0_pd _ _ hB₁_y0)
  have hA111_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁₁_1 ≠ 0 := fun h0 ↦
    hA111_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hB100_z : B₁₀_0 = 0 := branchIIa_sub3B2_B100_eq_zero h hA0 hGne hA110 hB110 hA10
  have hB10_w23 : B₁₀ = X w23Sub * B₁₀_1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁₀_deg w23Sub); change B₁₀ = X w23Sub * B₁₀_1 + B₁₀_0 at h; rwa [hB100_z, add_zero] at h
  -- Step 3B2.2: Expand `ht_expand ... 2` in `s = e_s = edgeY5 0 2`, splitting on `G₀ = 0` vs `G₀ ≠ 0`!
  by_cases hG0 : G₀ = 0
  · -- `G₀ = 0`: `s⁰` substituted into `s¹` gives `B₁₀¹ = 0` ⇒ `X (w3Sub 1) ∣ P`, contradicting `not_X_dvd_of_allDeg`!
    have hG_eq : G = X (w3Sub 1) * G₁ := by
      have h := eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1)); change G = X (w3Sub 1) * G₁ + G₀ at h; rwa [hG0, add_zero] at h
    have hG₁_ne : G₁ ≠ 0 := fun h0 ↦ hGne (by rw [hG_eq, h0, mul_zero])
    have hG₁_L0 : rename (lowerInitSub 0) G₁ ≠ 0 := fun h0 ↦
      hG₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    have hB101_z : B₁₀_1 = 0 := by
      let H_b : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G₁ *
          rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
          rename (lowerInitSub 2) A₁ * rename (lowerInitSub 2) G *
          (X a34 : MvPolynomial (InitialVertex 4) K) * (X a034 : MvPolynomial (InitialVertex 4) K) *
          clearedUpperEval P 2 A₁₁_1
      have hH_b : H_b ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (hA111_L_ne 0) hG₁_L0) (hA₁_L_ne 1)) (hG_L_ne 1)) (hA₁_L_ne 2)) (hG_L_ne 2))
          (X_ne_zero a34)) (X_ne_zero a034)) (clearedUpperEval_ne_zero h 2 hA₁₁_1_deg hA111_ne)
      refine eq_zero_of_eval_upperProf_zero h 0 B₁₀_1 H_b hH_b fun a haH haA ↦ ?_
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
      have haA111_0 : eval (a ∘ lowerInitSub 0) A₁₁_1 ≠ 0 := by
        have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))))
        rwa [eval_rename] at this
      have haG1_0 : eval (a ∘ lowerInitSub 0) G₁ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))))
        rwa [eval_rename] at this
      have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
        rwa [eval_rename] at this
      have haG_1 : eval (a ∘ lowerInitSub 1) G ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
        rwa [eval_rename] at this
      have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
        rwa [eval_rename] at this
      have haG_2 : eval (a ∘ lowerInitSub 2) G ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
        rwa [eval_rename] at this
      have haa34 : a a34 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)); rwa [eval_X] at this
      have haa034 : a a034 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_X] at this
      have haA111_2 : eval (upperProf P a 2) A₁₁_1 ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 2 hA₁₁_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      let c₂ := -eval (a ∘ lowerInitSub 2) G / eval (a ∘ lowerInitSub 2) A₁
      let d₂ := -eval (a ∘ lowerInitSub 2) B₁ / eval (a ∘ lowerInitSub 2) A₁
      have hc₂ : c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_2) haA1_2
      have hU0_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
        · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
          have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
          set m := missCoord (Fin.insertNth 0 true u.1)
          have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm2', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
      have hU2_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
        · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
          have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
          set m := missCoord (Fin.insertNth 2 true u.1)
          have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
      let R2 := -eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 2) B₁₁_1 +
        a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 2) G₁_0
      have hlin := lin_coeffs_eq_zero_outside
        (c₂ * (-eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 0) B₁₁_1 * eval (upperProf P a 2) A₁₁_1 -
          eval (upperProf P a 0) A₁₁_1 * R2))
        (-eval (a ∘ lowerInitSub 0) G₁ * (eval (upperProf P a 0) B₁₀_1 + d₂ * eval (upperProf P a 0) B₁₁_1) *
            eval (upperProf P a 2) A₁₁_1 -
          d₂ * eval (upperProf P a 0) A₁₁_1 * R2)
        Polynomial.X Polynomial.X_ne_zero fun s hs ↦ by
          simp only [Polynomial.eval_X] at hs
          have hL0s : (update a e_s s ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
            funext u; by_cases hu : u = w3Sub 1
            · subst hu; simp [he_s_L0]
            · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 0 (h'.trans he_s_L0)))]
          have hL2s : (update a e_s s ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
            funext u; by_cases hu : u = w3Sub 0
            · subst hu; simp [he_s_L2]
            · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 2 (h'.trans he_s_L2)))]
          have hL1s : (update a e_s s ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
          have hA1L0s : eval (update a e_s s ∘ lowerInitSub 0) A₁ = s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) := by
            rw [hL0s, hA1_fac, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← ha34_L0]
            rw [eval_update_of_notMem (hA111_y1) _ s]
          have hGL0s : eval (update a e_s s ∘ lowerInitSub 0) G = s * eval (a ∘ lowerInitSub 0) G₁ := by
            rw [hL0s, hG_eq, map_mul, eval_X, update_self]; congr 1
            exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ s
          have hL01s : eval (update a e_s s) L01_good ≠ 0 := by
            rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, hA1L0s, hGL0s, hL1s]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs (mul_ne_zero haa34 haA111_0)) haA1_1)
              (mul_ne_zero hs haG1_0)) haG_1
          have hA234s : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hm0
            · exact absurd rfl hm1
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2s, hA_eq, map_mul, eval_X, update_self]
              rw [eval_update_of_notMem (hA₁_y0) _ s]
              exact mul_ne_zero hs haA1_2
            all_goals
              rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s,
                ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
              exact haA _
          have ht1 := (ht_expand (update a e_s s) hL01s hA234s 2 (Or.inl rfl)).2.1 hA110 hB110
          dsimp only [pA1, pB1, pG] at ht1
          change eval (upperProf P (update a e_s s) 0) B₁ *
              ((-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                (eval (upperProf P (update a e_s s) 2) A₁₀_0 +
                  (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                    eval (upperProf P (update a e_s s) 2) A₁₁_1)) =
            eval (upperProf P (update a e_s s) 0) A₁ *
              ((-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                  eval (upperProf P (update a e_s s) 2) B₁₀_0 +
                (-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                  (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                  eval (upperProf P (update a e_s s) 2) B₁₁_1 +
                (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                  eval (upperProf P (update a e_s s) 2) G₁_0) at ht1
          have hZ2s : lowerZ P id (update a e_s s) 2 = (c₂ + d₂ * s) / s := by
            rw [lowerZ_id_eq hMA, hL2s, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
            rw [eval_update_of_notMem (hA₁_y0) _ s,
                eval_update_of_notMem (hB₁_y0) _ s,
                eval_update_of_notMem (hG_y0) _ s]
            dsimp only [c₂, d₂]; field_simp [hs, haA1_2]; ring
          have hBU0 : s * eval (upperProf P (update a e_s s) 0) B₁ =
              a a034 * (s * eval (upperProf P a 0) B₁₀_1 + (c₂ + d₂ * s) * eval (upperProf P a 0) B₁₁_1) := by
            have hB1s : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
            rw [hB1s, hB11_eq, hB10_w23]
            rw [map_add, map_mul, map_mul, map_mul, eval_X, eval_X,
              show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide), hZ2s,
              upperProf_of_lt P _ 0 w23Sub hw_U0_w23, ha034_U0, Function.update_of_ne (by decide : a034 ≠ e_s),
              hU0_es B₁₁_1 hB111_y0 hB111_y1 s,
              hU0_es B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv)) s]
            field_simp [hs]; ring
          have hAU0 : s * eval (upperProf P (update a e_s s) 0) A₁ =
              a a034 * (c₂ + d₂ * s) * eval (upperProf P a 0) A₁₁_1 := by
            rw [hA1_fac, map_mul, map_mul, eval_X, eval_X,
              show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide), hZ2s,
              upperProf_of_lt P _ 0 w23Sub hw_U0_w23, ha034_U0, Function.update_of_ne (by decide : a034 ≠ e_s),
              hU0_es A₁₁_1 hA111_y0 hA111_y1 s]
            field_simp [hs]
          simp only [hA100_z, hB100_z, map_zero, mul_zero, zero_add, hA1L0s, hGL0s, hL1s,
            hU2_es A₁₁_1 hA111_y0 s, hU2_es B₁₁_1 hB111_y0 s,
            hU2_es G₁_0 (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0)) s] at ht1
          have hc₁ : -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁ ≠ 0 :=
            div_ne_zero (neg_ne_zero.mpr haG_1) haA1_1
          have hdenom0 : s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) ≠ 0 :=
            mul_ne_zero hs (mul_ne_zero haa34 haA111_0)
          have hmul : s * eval (upperProf P (update a e_s s) 0) B₁ *
                (-eval (a ∘ lowerInitSub 0) G₁ * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1)) -
              s * eval (upperProf P (update a e_s s) 0) A₁ *
                (-eval (a ∘ lowerInitSub 0) G₁ * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) B₁₁_1 +
                  a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) G₁_0) = 0 := by
            have h1 := congrArg (fun x ↦ s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) * x) ht1
            have h2 : s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) *
                (-(s * eval (a ∘ lowerInitSub 0) G₁) / (s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1))) =
                -(s * eval (a ∘ lowerInitSub 0) G₁) := mul_div_cancel₀ _ hdenom0
            linear_combination h1 -
              (eval (upperProf P (update a e_s s) 0) B₁ * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) -
               eval (upperProf P (update a e_s s) 0) A₁ * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) B₁₁_1)) * h2
          have hfac : a a034 * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) *
              ((c₂ * (-eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 0) B₁₁_1 * eval (upperProf P a 2) A₁₁_1 -
                  eval (upperProf P a 0) A₁₁_1 * R2)) +
                (-eval (a ∘ lowerInitSub 0) G₁ * (eval (upperProf P a 0) B₁₀_1 + d₂ * eval (upperProf P a 0) B₁₁_1) *
                    eval (upperProf P a 2) A₁₁_1 -
                  d₂ * eval (upperProf P a 0) A₁₁_1 * R2) * s) = 0 := by
            dsimp only [R2]
            linear_combination hmul -
              (-eval (a ∘ lowerInitSub 0) G₁ * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) * hBU0 +
              ((-eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 2) B₁₁_1 +
                a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) *
                (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁)) * hAU0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haa034 hc₁)
      have h0_eq : -eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 0) B₁₁_1 * eval (upperProf P a 2) A₁₁_1 -
          eval (upperProf P a 0) A₁₁_1 * R2 = 0 := (mul_eq_zero.mp hlin.1).resolve_left hc₂
      have h1_eq : -eval (a ∘ lowerInitSub 0) G₁ * eval (upperProf P a 2) A₁₁_1 * eval (upperProf P a 0) B₁₀_1 = 0 := by
        linear_combination hlin.2 - d₂ * h0_eq
      exact (mul_eq_zero.mp h1_eq).resolve_left (mul_ne_zero (neg_ne_zero.mpr haG1_0) haA111_2)
    have hB10_z : B₁₀ = 0 := by rw [hB10_w23, hB101_z, mul_zero]
    have hB1_fac : B₁ = X (w3Sub 1) * B₁₁ := by
      have h := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); change B₁ = X (w3Sub 1) * B₁₁ + B₁₀ at h; rwa [hB10_z, add_zero] at h
    exact absurd (not_X_dvd_of_allDeg h (w3Sub 1)
      (Q₁ := X (w3Sub 0) * (X w23Sub * A₁₁_1)) (Q₂ := X (w3Sub 0) * B₁₁ + G₁)
      (by rw [hA_eq, hA1_fac]; ring) (by rw [hB_eq, hB1_fac, hG_eq]; ring)) (fun x ↦ x)
  · -- `G₀ ≠ 0`: `s = 0` kills `B₁₁¹(U₀) A₁₁¹(U₂) - A₁₁¹(U₀) B₁₁¹(U₂)`, `s¹` at `a034 = 0` kills `G₁⁰` and `B₁₀¹`,
    -- then `ht_expand` for `r = 2, 3, 4` gives `B₁₁¹ = C c * A₁₁¹`, hence `B₁ = C c * A₁`!
    have hG0_L_ne (m : Fin 5) : rename (lowerInitSub m) G₀ ≠ 0 := fun h0 ↦
      hG0 (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
    -- Prove `s¹` relation at `s = 0` (eliminating `B₁₁¹`):
    -- `a a034 * G₀(L₀) * A₁₁¹(L₂) * B₁₀¹(U₀) * A₁₁¹(U₂) = G(L₂) * A₁₁¹(L₀) * A₁₁¹(U₀) * G₁⁰(U₂)`!
    have hs1_rel : ∀ a : InitialData 4 K,
        eval a (rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G₀ *
          rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
          rename (lowerInitSub 2) A₁₁_1 * rename (lowerInitSub 2) G *
          (X a34 : MvPolynomial (InitialVertex 4) K) * (X a034 : MvPolynomial (InitialVertex 4) K)) ≠ 0 →
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        a a034 * eval (a ∘ lowerInitSub 0) G₀ * eval (a ∘ lowerInitSub 2) A₁₁_1 *
            eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 =
          eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) A₁₁_1 *
            eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0 := by
      intro a haH haA
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
      have haA111_0 : eval (a ∘ lowerInitSub 0) A₁₁_1 ≠ 0 := by
        have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
        rwa [eval_rename] at this
      have haG0_0 : eval (a ∘ lowerInitSub 0) G₀ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
        rwa [eval_rename] at this
      have haA1_1 : eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
        rwa [eval_rename] at this
      have haG_1 : eval (a ∘ lowerInitSub 1) G ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
        rwa [eval_rename] at this
      have haA111_2 : eval (a ∘ lowerInitSub 2) A₁₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
        rwa [eval_rename] at this
      have haG_2 : eval (a ∘ lowerInitSub 2) G ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
        rwa [eval_rename] at this
      have haa34 : a a34 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_X] at this
      have haa034 : a a034 ≠ 0 := by
        have := right_ne_zero_of_mul haH; rwa [eval_X] at this
      have haA1_2 : eval (a ∘ lowerInitSub 2) A₁ = a a034 * (a a34 * eval (a ∘ lowerInitSub 2) A₁₁_1) := by
        rw [hA1_fac, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply, ← ha034_L2, ← ha34_L2]
      have haA1_2_ne : eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
        rw [haA1_2]; exact mul_ne_zero haa034 (mul_ne_zero haa34 haA111_2)
      let c₂ := -eval (a ∘ lowerInitSub 2) G / eval (a ∘ lowerInitSub 2) A₁
      let d₂ := -eval (a ∘ lowerInitSub 2) B₁ / eval (a ∘ lowerInitSub 2) A₁
      have hc₂ : c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_2) haA1_2_ne
      have hU0_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
        · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
          have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
          set m := missCoord (Fin.insertNth 0 true u.1)
          have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm2', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
      have hU2_es (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
        · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
          have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
          set m := missCoord (Fin.insertNth 2 true u.1)
          have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
      let g0 := eval (a ∘ lowerInitSub 0) G₀
      let g1 := eval (a ∘ lowerInitSub 0) G₁
      let bad_s : Polynomial K := Polynomial.X * (Polynomial.C g0 + Polynomial.C g1 * Polynomial.X)
      have hbad_s : bad_s ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h0 ↦
        haG0_0 (by simpa [g0] using congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0)
      let D0 := eval (upperProf P a 0) B₁₁_1 * eval (upperProf P a 2) A₁₁_1 -
        eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) B₁₁_1
      have hquad := quad_coeffs_eq_zero_outside
        (-g0 * c₂ * D0)
        (-g0 * (eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 + d₂ * D0) -
          g1 * c₂ * D0 - c₂ * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0)
        (-g1 * (eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 + d₂ * D0) -
          d₂ * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0)
        bad_s hbad_s fun s hs ↦ by
          simp only [bad_s, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at hs
          have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
          have hgs0 : g0 + g1 * s ≠ 0 := right_ne_zero_of_mul hs
          have hL0s : (update a e_s s ∘ lowerInitSub 0) = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
            funext u; by_cases hu : u = w3Sub 1
            · subst hu; simp [he_s_L0]
            · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 0 (h'.trans he_s_L0)))]
          have hL2s : (update a e_s s ∘ lowerInitSub 2) = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
            funext u; by_cases hu : u = w3Sub 0
            · subst hu; simp [he_s_L2]
            · simp [hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective 2 (h'.trans he_s_L2)))]
          have hL1s : (update a e_s s ∘ lowerInitSub 1) = (a ∘ lowerInitSub 1) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
          have hA1L0s : eval (update a e_s s ∘ lowerInitSub 0) A₁ = s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) := by
            rw [hL0s, hA1_fac, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← ha34_L0]
            rw [eval_update_of_notMem (hA111_y1) _ s]
          have hGL0s : eval (update a e_s s ∘ lowerInitSub 0) G = g0 + g1 * s := by
            rw [hL0s]; conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1))]
            rw [map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ s,
              eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) G) _ s]
            dsimp only [g0, g1]; ring
          have hL01s : eval (update a e_s s) L01_good ≠ 0 := by
            rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, hA1L0s, hGL0s, hL1s]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (mul_ne_zero haa34 haA111_0)) haA1_1) hgs0) haG_1
          have hA234s : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m hm0 hm1; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hm0
            · exact absurd rfl hm1
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL2s, hA_eq, map_mul, eval_X, update_self]
              rw [eval_update_of_notMem (hA₁_y0) _ s]
              exact mul_ne_zero hs0 haA1_2_ne
            all_goals
              rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s,
                ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
              exact haA _
          have ht1 := (ht_expand (update a e_s s) hL01s hA234s 2 (Or.inl rfl)).2.1 hA110 hB110
          dsimp only [pA1, pB1, pG] at ht1
          change eval (upperProf P (update a e_s s) 0) B₁ *
              ((-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                (eval (upperProf P (update a e_s s) 2) A₁₀_0 +
                  (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                    eval (upperProf P (update a e_s s) 2) A₁₁_1)) =
            eval (upperProf P (update a e_s s) 0) A₁ *
              ((-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                  eval (upperProf P (update a e_s s) 2) B₁₀_0 +
                (-eval (update a e_s s ∘ lowerInitSub 0) G / eval (update a e_s s ∘ lowerInitSub 0) A₁) *
                  (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                  eval (upperProf P (update a e_s s) 2) B₁₁_1 +
                (-eval (update a e_s s ∘ lowerInitSub 1) G / eval (update a e_s s ∘ lowerInitSub 1) A₁) *
                  eval (upperProf P (update a e_s s) 2) G₁_0) at ht1
          have hZ2s : lowerZ P id (update a e_s s) 2 = (c₂ + d₂ * s) / s := by
            rw [lowerZ_id_eq hMA, hL2s, hA_eq, hB_eq, map_add, map_mul, map_mul, eval_X, update_self]
            rw [eval_update_of_notMem (hA₁_y0) _ s,
                eval_update_of_notMem (hB₁_y0) _ s,
                eval_update_of_notMem (hG_y0) _ s]
            dsimp only [c₂, d₂]; field_simp [hs0, haA1_2_ne]; ring
          have hBU0 : s * eval (upperProf P (update a e_s s) 0) B₁ =
              a a034 * (s * eval (upperProf P a 0) B₁₀_1 + (c₂ + d₂ * s) * eval (upperProf P a 0) B₁₁_1) := by
            have hB1s : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
            rw [hB1s, hB11_eq, hB10_w23]
            rw [map_add, map_mul, map_mul, map_mul, eval_X, eval_X,
              show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide), hZ2s,
              upperProf_of_lt P _ 0 w23Sub hw_U0_w23, ha034_U0, Function.update_of_ne (by decide : a034 ≠ e_s),
              hU0_es B₁₁_1 hB111_y0 hB111_y1 s,
              hU0_es B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
                (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv)) s]
            field_simp [hs0]; ring
          have hAU0 : s * eval (upperProf P (update a e_s s) 0) A₁ =
              a a034 * (c₂ + d₂ * s) * eval (upperProf P a 0) A₁₁_1 := by
            rw [hA1_fac, map_mul, map_mul, eval_X, eval_X,
              show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P _ (by decide), hZ2s,
              upperProf_of_lt P _ 0 w23Sub hw_U0_w23, ha034_U0, Function.update_of_ne (by decide : a034 ≠ e_s),
              hU0_es A₁₁_1 hA111_y0 hA111_y1 s]
            field_simp [hs0]
          simp only [hA100_z, hB100_z, map_zero, mul_zero, zero_add, hA1L0s, hGL0s, hL1s,
            hU2_es A₁₁_1 hA111_y0 s, hU2_es B₁₁_1 hB111_y0 s,
            hU2_es G₁_0 (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0)) s] at ht1
          have hc₁ : -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁ ≠ 0 :=
            div_ne_zero (neg_ne_zero.mpr haG_1) haA1_1
          have hdenom0 : s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) ≠ 0 :=
            mul_ne_zero hs0 (mul_ne_zero haa34 haA111_0)
          have hmul : s * eval (upperProf P (update a e_s s) 0) B₁ *
                (-(g0 + g1 * s) * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1)) -
              s * eval (upperProf P (update a e_s s) 0) A₁ *
                (-(g0 + g1 * s) * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) B₁₁_1 +
                  s * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) G₁_0) = 0 := by
            have h1 := congrArg (fun x ↦ s ^ 2 * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) * x) ht1
            have h2 : s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1) *
                (-(g0 + g1 * s) / (s * (a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1))) =
                -(g0 + g1 * s) := mul_div_cancel₀ _ hdenom0
            linear_combination h1 -
              (s * eval (upperProf P (update a e_s s) 0) B₁ * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) -
               s * eval (upperProf P (update a e_s s) 0) A₁ * ((-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) B₁₁_1)) * h2
          have hfac : a a034 * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) *
              ((-g0 * c₂ * D0) +
                (-g0 * (eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 + d₂ * D0) -
                  g1 * c₂ * D0 - c₂ * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) * s +
                (-g1 * (eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 + d₂ * D0) -
                  d₂ * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) * s ^ 2) = 0 := by
            dsimp only [D0]
            linear_combination hmul -
              (-(g0 + g1 * s) * (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a 2) A₁₁_1) * hBU0 +
              ((-(g0 + g1 * s) * eval (upperProf P a 2) B₁₁_1 +
                s * a a34 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) *
                (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁)) * hAU0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haa034 hc₁)
      have hD0_z : D0 = 0 := (mul_eq_zero.mp hquad.1).resolve_left (mul_ne_zero (neg_ne_zero.mpr haG0_0) hc₂)
      have h1 := hquad.2.1
      rw [hD0_z, mul_zero, add_zero, mul_zero, sub_zero] at h1
      dsimp only [c₂, g0] at h1
      rw [haA1_2] at h1
      have hmul : (a a034 * (a a34 * eval (a ∘ lowerInitSub 2) A₁₁_1)) *
          (-eval (a ∘ lowerInitSub 0) G₀ * (eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1) -
            -eval (a ∘ lowerInitSub 2) G / (a a034 * (a a34 * eval (a ∘ lowerInitSub 2) A₁₁_1)) * a a34 *
              eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) = 0 := by
        rw [h1, mul_zero]
      field_simp [haa034, haa34, haA111_2] at hmul
      have hfac : a a34 * (a a034 * eval (a ∘ lowerInitSub 0) G₀ * eval (a ∘ lowerInitSub 2) A₁₁_1 *
          eval (upperProf P a 0) B₁₀_1 * eval (upperProf P a 2) A₁₁_1 -
        eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) A₁₁_1 *
          eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0) = 0 := by linear_combination -hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haa34)
    -- Varying `a034` (`L₂.y₁`, absent from `L₀, U₀, U₂`) at `u = 0` immediately forces `G₁⁰ = 0` and then `B₁₀¹ = 0`!
    have hG10_3B2 : G₁_0 = 0 := by
      let H_g : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G₀ *
          rename (lowerInitSub 1) A₁₁_1 * rename (lowerInitSub 1) G₀ *
          rename (lowerInitSub 2) A₁₁_1 * rename (lowerInitSub 2) G₀ *
          (X a34 : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 0 A₁₁_1
      have hH_g : H_g ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (hA111_L_ne 0) (hG0_L_ne 0)) (hA111_L_ne 1)) (hG0_L_ne 1)) (hA111_L_ne 2)) (hG0_L_ne 2))
          (X_ne_zero a34)) (clearedUpperEval_ne_zero h 0 hA₁₁_1_deg hA111_ne)
      refine eq_zero_of_eval_upperProf_zero h 2 G₁_0 H_g hH_g fun a haH haA ↦ ?_
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH
      have haA111_0 : eval (a ∘ lowerInitSub 0) A₁₁_1 ≠ 0 := by
        have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
        rwa [eval_rename] at this
      have haG0_0 : eval (a ∘ lowerInitSub 0) G₀ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))))
        rwa [eval_rename] at this
      have haA111_1 : eval (a ∘ lowerInitSub 1) A₁₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))))
        rwa [eval_rename] at this
      have haG0_1 : eval (a ∘ lowerInitSub 1) G₀ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))))
        rwa [eval_rename] at this
      have haA111_2 : eval (a ∘ lowerInitSub 2) A₁₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
        rwa [eval_rename] at this
      have haG0_2 : eval (a ∘ lowerInitSub 2) G₀ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH))
        rwa [eval_rename] at this
      have haa34 : a a34 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul haH); rwa [eval_X] at this
      have haA111_u0 : eval (upperProf P a 0) A₁₁_1 ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 0 hA₁₁_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hU0_u (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQw23 : w23Sub ∉ Q.vars) (u : K) :
          eval (upperProf P (update a a034 u) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 0 true v.1) < 4
        · rw [upperProf_of_lt P _ 0 v hw, upperProf_of_lt P _ 0 v hw]
          have hne : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ a034 := fun heq ↦ by
            have hv23 : v = w23Sub := Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val (heq.trans ha034_U0.symm)))
            exact hQw23 (hv23 ▸ hv)
          exact update_of_ne hne u a
        · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt 0 v hw
          set m := missCoord (Fin.insertNth 0 true v.1)
          have hm1 : m ≠ 1 := fun hm1' ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← hm1', ← heq_v]; exact hv)
          have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm2', ← heq_v]; exact hv)
          rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a034 u (edgeY5_not_in_lower (by decide) hm1 hm2)
      have hU2_u (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (u : K) :
          eval (upperProf P (update a a034 u) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 2 true v.1) < 4
        · rw [upperProf_of_lt P _ 2 v hw, upperProf_of_lt P _ 2 v hw]
          have hne : (⟨Fin.insertNth 2 true v.1, hw⟩ : InitialVertex 4) ≠ a034 := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
            simp only [Fin.insertNth_apply_same, a034, edgeY5_val] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne u a
        · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt 2 v hw
          set m := missCoord (Fin.insertNth 2 true v.1)
          have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← hm1', ← heq_v]; exact hv)
          rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m a034 u (edgeY5_not_in_lower (by decide) hm1 hne_m)
      let g0_1 := eval (a ∘ lowerInitSub 1) G₀; let g1_1 := eval (a ∘ lowerInitSub 1) G₁
      let g0_2 := eval (a ∘ lowerInitSub 2) G₀; let g1_2 := eval (a ∘ lowerInitSub 2) G₁
      let bad_u : Polynomial K :=
        Polynomial.X * (Polynomial.C g0_1 + Polynomial.C g1_1 * Polynomial.X) *
          (Polynomial.C g0_2 + Polynomial.C g1_2 * Polynomial.X)
      have hbad_u : bad_u ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero fun h0 ↦
        haG0_1 (by simpa [g0_1] using congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0)) fun h0 ↦
        haG0_2 (by simpa [g0_2] using congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0)
      have hlin := lin_coeffs_eq_zero_outside
        (-(g0_2 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0))
        (eval (a ∘ lowerInitSub 0) G₀ * eval (a ∘ lowerInitSub 2) A₁₁_1 * eval (upperProf P a 0) B₁₀_1 *
            eval (upperProf P a 2) A₁₁_1 -
          g1_2 * eval (a ∘ lowerInitSub 0) A₁₁_1 * eval (upperProf P a 0) A₁₁_1 * eval (upperProf P a 2) G₁_0)
        bad_u hbad_u fun u hu ↦ by
          simp only [bad_u, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at hu
          have hu0 : u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
          have hg1u : g0_1 + g1_1 * u ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
          have hg2u : g0_2 + g1_2 * u ≠ 0 := right_ne_zero_of_mul hu
          have hL0u : (update a a034 u ∘ lowerInitSub 0) = (a ∘ lowerInitSub 0) :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a u
          have hL12u (m : Fin 5) (hm : a034 = lowerInitSub m (w3Sub 1)) :
              (update a a034 u ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) (w3Sub 1) u := by
            funext v; by_cases hv : v = w3Sub 1
            · subst hv; simp [hm]
            · simp [hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective m (h'.trans hm)))]
          have hA111_12 (m : Fin 5) (hm : a034 = lowerInitSub m (w3Sub 1)) :
              eval (update a a034 u ∘ lowerInitSub m) A₁₁_1 = eval (a ∘ lowerInitSub m) A₁₁_1 := by
            rw [hL12u m hm]; exact eval_update_of_notMem (hA111_y1) _ u
          have hA1_12 (m : Fin 5) (hm : a034 = lowerInitSub m (w3Sub 1)) (hm34 : a34 = lowerInitSub m w23Sub) :
              eval (update a a034 u ∘ lowerInitSub m) A₁ = u * (a a34 * eval (a ∘ lowerInitSub m) A₁₁_1) := by
            rw [hL12u m hm, hA1_fac, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w23Sub ≠ w3Sub 1), Function.comp_apply, ← hm34]
            rw [eval_update_of_notMem (hA111_y1) _ u]
          have hG_12 (m : Fin 5) (hm : a034 = lowerInitSub m (w3Sub 1)) :
              eval (update a a034 u ∘ lowerInitSub m) G =
                eval (a ∘ lowerInitSub m) G₀ + eval (a ∘ lowerInitSub m) G₁ * u := by
            rw [hL12u m hm]; conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG_deg (w3Sub 1))]
            rw [map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1))) _ u,
              eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 1) G) _ u]
            ring
          have hAmu : ∀ m : Fin 5, eval (update a a034 u) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL0u]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 0
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1_12 1 ha034_L1 ha34_L1,
                hL12u 1 ha034_L1, eval_X, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
              have h1 := haA 1; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h1
              exact mul_ne_zero (left_ne_zero_of_mul h1) (mul_ne_zero hu0 (mul_ne_zero haa34 haA111_1))
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, hA1_12 2 ha034_L2 ha34_L2,
                hL12u 2 ha034_L2, eval_X, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
              have h2 := haA 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h2
              exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero hu0 (mul_ne_zero haa34 haA111_2))
            all_goals
              rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a u,
                ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
              exact haA _
          have hHu : eval (update a a034 u) (rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G₀ *
              rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
              rename (lowerInitSub 2) A₁₁_1 * rename (lowerInitSub 2) G *
              (X a34 : MvPolynomial (InitialVertex 4) K) * (X a034 : MvPolynomial (InitialVertex 4) K)) ≠ 0 := by
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
              eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, eval_X, eval_X,
              hL0u, hA1_12 1 ha034_L1 ha34_L1, hG_12 1 ha034_L1, hA111_12 2 ha034_L2, hG_12 2 ha034_L2,
              Function.update_of_ne (by decide : a34 ≠ a034), update_self]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              haA111_0 haG0_0) (mul_ne_zero hu0 (mul_ne_zero haa34 haA111_1))) hg1u) haA111_2) hg2u) haa34) hu0
          have hrel := hs1_rel (update a a034 u) hHu hAmu
          rw [update_self, hL0u, hA111_12 2 ha034_L2, hG_12 2 ha034_L2,
            hU0_u B₁₀_1 (hnot_y0_pd _ _ (hnot_y0_ez _ _ hB₁_y0))
              (fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) B₁ (vars_pderiv_sub _ _ hv))
              (notMem_vars_pderiv_of_degreeOf_le_one (hB₁₀_deg w23Sub)) u,
            hU0_u A₁₁_1 hA111_y0 hA111_y1 hA111_w23 u,
            hU2_u A₁₁_1 hA111_y0 hA111_y1 u,
            hU2_u G₁_0 (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0))
              (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hG_deg (w3Sub 1)) (by
                have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
                obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
                · simp at hvw
                · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; subst hvw; exact hw)) u] at hrel
          dsimp only [g0_2, g1_2]; linear_combination hrel
      exact (mul_eq_zero.mp (neg_eq_zero.mp hlin.1)).resolve_left
        (mul_ne_zero (mul_ne_zero haG0_2 haA111_0) haA111_u0)
    have hB101_z : B₁₀_1 = 0 := by
      let H_b : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) A₁₁_1 * rename (lowerInitSub 0) G₀ *
          rename (lowerInitSub 1) A₁ * rename (lowerInitSub 1) G *
          rename (lowerInitSub 2) A₁₁_1 * rename (lowerInitSub 2) G *
          (X a34 : MvPolynomial (InitialVertex 4) K) * (X a034 : MvPolynomial (InitialVertex 4) K) *
          clearedUpperEval P 2 A₁₁_1
      have hH_b : H_b ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (hA111_L_ne 0) (hG0_L_ne 0)) (hA₁_L_ne 1)) (hG_L_ne 1)) (hA111_L_ne 2)) (hG_L_ne 2))
          (X_ne_zero a34)) (X_ne_zero a034)) (clearedUpperEval_ne_zero h 2 hA₁₁_1_deg hA111_ne)
      refine eq_zero_of_eval_upperProf_zero h 0 B₁₀_1 H_b hH_b fun a haH haA ↦ ?_
      rw [map_mul] at haH
      have hrel := hs1_rel a (left_ne_zero_of_mul haH) haA
      rw [hG10_3B2, map_zero, mul_zero] at hrel
      have haH' := left_ne_zero_of_mul haH
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at haH'
      have haG0_0 : eval (a ∘ lowerInitSub 0) G₀ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH'))))))
        rwa [eval_rename] at this
      have haA111_2 : eval (a ∘ lowerInitSub 2) A₁₁_1 ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH')))
        rwa [eval_rename] at this
      have haa034 : a a034 ≠ 0 := by have := right_ne_zero_of_mul haH'; rwa [eval_X] at this
      have haA111_u2 : eval (upperProf P a 2) A₁₁_1 ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 2 hA₁₁_1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hfac : (a a034 * eval (a ∘ lowerInitSub 0) G₀ * eval (a ∘ lowerInitSub 2) A₁₁_1 *
          eval (upperProf P a 2) A₁₁_1) * eval (upperProf P a 0) B₁₀_1 = 0 := by linear_combination hrel
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero haa034 haG0_0) haA111_2) haA111_u2)
    have hB10_z : B₁₀ = 0 := by rw [hB10_w23, hB101_z, mul_zero]
    have hB1_fac : B₁ = X (w3Sub 1) * (X w23Sub * B₁₁_1) := by
      have h1 : B₁ = X (w3Sub 1) * B₁₁ + B₁₀ := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1))
      rw [hB10_z, add_zero, hB11_eq] at h1; exact h1
    -- Now `B₁(U₀) * A₁₁¹(U_r) = A₁(U₀) * B₁₁¹(U_r)` for ALL `r ∈ {2, 3, 4}`, so `ratio_const_of_equal_upper0_234` concludes!
    exact ratio_const_of_equal_upper0_234 h hB₁_deg hA₁_deg hB₁₁_1_deg hA₁₁_1_deg
      hB₁_y0 hA₁_y0 hB111_y0 hA111_y0 hA₁_ne hA111_ne (fun hW ↦ (hWy_transfer hW).2.2.1 hA110 hB110)
      L01_good hL01_good fun a haL haA r hr ↦ by
        have h1 := (ht_expand a haL (fun m _ _ ↦ haA m) r hr).2.1 hA110 hB110
        dsimp only [pA1, pB1, pG] at h1
        change eval (upperProf P a 0) B₁ *
            ((-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) *
              (eval (upperProf P a r) A₁₀_0 +
                (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) A₁₁_1)) =
          eval (upperProf P a 0) A₁ *
            ((-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) * eval (upperProf P a r) B₁₀_0 +
              (-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) *
                (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) B₁₁_1 +
              (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁) * eval (upperProf P a r) G₁_0) at h1
        simp only [hA100_z, hB100_z, hG10_3B2, map_zero, zero_add, mul_zero, add_zero] at h1
        rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
        have hc₀ : -eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁ ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul haL)))
            (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
        have hc₁ : -eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁ ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul haL))
            (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL)))
        have hfac : ((-eval (a ∘ lowerInitSub 0) G / eval (a ∘ lowerInitSub 0) A₁) *
            (-eval (a ∘ lowerInitSub 1) G / eval (a ∘ lowerInitSub 1) A₁)) *
            (eval (upperProf P a 0) B₁ * eval (upperProf P a r) A₁₁_1 -
              eval (upperProf P a r) B₁₁_1 * eval (upperProf P a 0) A₁) = 0 := by linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₀ hc₁))

/-- Step 3.1 of Branch `(II'a)`: If `A|_{y₀=0} = 0`, `G := B|_{y₀=0} ≠ 0`, `A|_{S₁} ≠ 0`, `B|_{S₁} = 0`,
then `B₁ := ∂_{y₀} B = 0`. -/
theorem branchIIa_B1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hGne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) :
    pderiv (w3Sub 0) (topBSub P) = 0 := by
  have hMA := h.multiAffine
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ + G :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; apply topASub_ne_zero_of_allDeg h; rw [hA_eq, h0, mul_zero]
  set A₁₀ := evalZeroVar (w3Sub 1) A₁; set A₁₁ := pderiv (w3Sub 1) A₁
  set B₁₀ := evalZeroVar (w3Sub 1) B₁; set B₁₁ := pderiv (w3Sub 1) B₁
  set G₀ := evalZeroVar (w3Sub 1) G; set G₁ := pderiv (w3Sub 1) G
  set A₁₀_0 := evalZeroVar w23Sub A₁₀; set A₁₀_1 := pderiv w23Sub A₁₀
  set A₁₁_0 := evalZeroVar w23Sub A₁₁; set A₁₁_1 := pderiv w23Sub A₁₁
  set B₁₀_0 := evalZeroVar w23Sub B₁₀; set B₁₀_1 := pderiv w23Sub B₁₀
  set B₁₁_0 := evalZeroVar w23Sub B₁₁; set B₁₁_1 := pderiv w23Sub B₁₁
  set G₀_0 := evalZeroVar w23Sub G₀; set G₀_1 := pderiv w23Sub G₀
  set G₁_0 := evalZeroVar w23Sub G₁; set G₁_1 := pderiv w23Sub G₁
  have hA₁₀_deg : ∀ v, A₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁₁_deg : ∀ v, A₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁_deg v)
  have hB₁₀_deg : ∀ v, B₁₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hB₁₁_deg : ∀ v, B₁₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hG₀_deg : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG_deg v)
  have hG₁_deg : ∀ v, G₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hG_deg v)
  have hA₁₀_0_deg : ∀ v, A₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₀_deg v)
  have hA₁₀_1_deg : ∀ v, A₁₀_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₀_deg v)
  have hA₁₁_0_deg : ∀ v, A₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁₁_deg v)
  have hA₁₁_1_deg : ∀ v, A₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₁₁_deg v)
  have hB₁₀_0_deg : ∀ v, B₁₀_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₀_deg v)
  have hB₁₁_0_deg : ∀ v, B₁₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁₁_deg v)
  have hB₁₁_1_deg : ∀ v, B₁₁_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁₁_deg v)
  have hG₁_0_deg : ∀ v, G₁_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG₁_deg v)
  have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv
    simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub
    split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQ (hvw ▸ hw)
  have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (u : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
      w3Sub 0 ∉ (pderiv u Q).vars := fun hv ↦ hQ (vars_pderiv_sub u Q hv)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_t_U234 : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ hw : Cube.weight (Fin.insertNth r true w23Sub.1) < 4,
        (⟨Fin.insertNth r true w23Sub.1, hw⟩ : InitialVertex 4) = e_t := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hA₁_L_ne (m : Fin 5) : rename (lowerInitSub m) A₁ ≠ 0 := fun h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne (m : Fin 5) : rename (lowerInitSub m) G ≠ 0 := fun h0 ↦
    hGne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let L01_good : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₁ * rename (lowerInitSub 1) A₁ *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G
  have hL01_good : L01_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hA₁_L_ne 1)) (hG_L_ne 0)) (hG_L_ne 1)
  have hA₁_s1 : rename s1Collapse4 A₁ ≠ 0 := by
    intro h0; apply hAs1
    rw [hA_eq, map_mul, h0, mul_zero]
  have hB₁_s1 : rename s1Collapse4 B₁ = 0 := by
    have h1 : rename s1Collapse4 (topBSub P) = X (w3Sub 0) * rename s1Collapse4 B₁ + rename s1Collapse4 G := by
      rw [hB_eq, map_add, map_mul, rename_X, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide]
    rw [hBs1] at h1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    have hev0 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 0)) h1
    have hev1 := congrArg (MvPolynomial.eval (update g (w3Sub 0) 1)) h1
    simp only [map_zero, map_add, map_mul, eval_X, update_self, zero_mul, one_mul, zero_add] at hev0 hev1
    have hnot_s1 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (update g (w3Sub 0) t) (rename s1Collapse4 Q) = eval g (rename s1Collapse4 Q) := by
      rw [eval_rename, eval_rename]
      refine eval_congr_vars fun u hu ↦ ?_
      have hne : s1Collapse4 u ≠ w3Sub 0 := by
        intro heq
        have hu0 : u = w3Sub 0 := (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 0 → u = w3Sub 0) u heq
        exact hQ (hu0 ▸ hu)
      exact Function.update_of_ne hne t g
    rw [hnot_s1 G hG_y0 0] at hev0
    rw [hnot_s1 B₁ hB₁_y0 1, hnot_s1 G hG_y0 1] at hev1
    linear_combination -hev1 + hev0
  suffices hprop : ∃ c : K, B₁ = C c * A₁ by
    obtain ⟨c, hc⟩ := hprop
    have hs1 : C c * rename s1Collapse4 A₁ = 0 := by
      have h1 := congrArg (rename s1Collapse4) hc
      rw [hB₁_s1, map_mul, rename_C] at h1; exact h1.symm
    have hc0 : c = 0 := by
      by_contra hne
      have hCne : (C c : MvPolynomial NonTop4 K) ≠ 0 := by simpa using hne
      exact hA₁_s1 ((mul_eq_zero.mp hs1).resolve_left hCne)
    rw [hc, hc0, map_zero, zero_mul]
  have ht_expand := branchIIa_t_expand h hA0 hGne
  have hWy_transfer := branchIIa_Wy_transfer h hA0 hGne
  by_cases h3A : A₁₁_0 ≠ 0 ∨ B₁₁_0 ≠ 0
  · have hA110_ne : A₁₁_0 ≠ 0 := by
      rcases h3A with hne | hBne
      · exact hne
      · intro hA0'
        apply hBne
        refine eq_zero_of_eval_upperProf_zero h 2 B₁₁_0 (L01_good * clearedUpperEval P 0 A₁)
          (mul_ne_zero hL01_good (clearedUpperEval_ne_zero h 0 hA₁_deg hA₁_ne)) fun a haH haA ↦ ?_
        rw [map_mul] at haH
        have h0 := (ht_expand a (left_ne_zero_of_mul haH) (fun m _ _ ↦ haA m) 2 (Or.inl rfl)).1
        dsimp only [pA1, pB1] at h0
        change eval (upperProf P a 0) B₁ * eval (upperProf P a 2) A₁₁_0 =
          eval (upperProf P a 0) A₁ * eval (upperProf P a 2) B₁₁_0 at h0
        rw [hA0', map_zero, mul_zero] at h0
        have haA1_0 : eval (upperProf P a 0) A₁ ≠ 0 := by
          have hcl := right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval 0 hA₁_deg a (fun k _ ↦ haA k)] at hcl
          exact right_ne_zero_of_mul hcl
        exact (mul_eq_zero.mp h0.symm).resolve_left haA1_0
    exact ratio_const_of_equal_upper0_234 h hB₁_deg hA₁_deg hB₁₁_0_deg hA₁₁_0_deg
      hB₁_y0 hA₁_y0 (hnot_y0_ez _ _ (hnot_y0_pd _ _ hB₁_y0)) (hnot_y0_ez _ _ (hnot_y0_pd _ _ hA₁_y0))
      hA₁_ne hA110_ne (fun hW ↦ (hWy_transfer hW).1) L01_good hL01_good
      (fun a haL haA r hr ↦ by
        have h1 := (ht_expand a haL (fun m _ _ ↦ haA m) r hr).1
        linear_combination h1)
  · push Not at h3A
    obtain ⟨hA110, hB110⟩ := h3A
    by_cases hA10 : A₁₀ ≠ 0
    · have hG10 := branchIIa_sub3B1_G10_eq_zero h hA0 hGne hA110 hB110 hA10
      by_cases hA1_both : A₁₀_0 = 0 ∧ A₁₁_1 = 0
      · exact branchIIa_sub3B1_degen h hAs1 hBs1 hA0 hGne hA110 hB110 hA10 hG10 hA1_both
      · exact branchIIa_sub3B1_main h hAs1 hBs1 hA0 hGne hA110 hB110 hG10 hA1_both
    · push Not at hA10
      exact branchIIa_sub3B2 h hA0 hGne hA110 hB110 hA10

set_option maxHeartbeats 1600000 in
/-- Step 3.2 of Branch `(II'a)`: If `A|_{y₀=0} = 0`, `B₁ := ∂_{y₀} B = 0` (so `A = y₀ A₁`, `B = G`),
and `B|_{S₁} = 0`, `A|_{S₁} ≠ 0`, then `(w₂₃ y₁, w₁₃ y₂, w₁₂ y₃)`-pairing forces `G|_{T₀} = 0` and
hence `W_{y₀}(P)|_{T₀} = 0`, contradicting kernel-checked `tripleAlive_y0`. -/
theorem branchIIa_pairing_kill [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
    (hB1 : pderiv (w3Sub 0) (topBSub P) = 0) : False := by
  have hMA := h.multiAffine
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set G := evalZeroVar (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA0, add_zero] at h1; exact h1
  have hB_eq : topBSub P = G := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
    rw [hB1, mul_zero, zero_add] at h1; exact h1
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le (w3Sub 0) v _).trans (degreeOf_topASub_le_one hMA v)
  have hG_deg : ∀ v, G.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hG_y0 : w3Sub 0 ∉ G.vars := notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ topASub_ne_zero_of_allDeg h (by rw [hA_eq, h0, mul_zero])
  have hG_ne : G ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg h (by rw [hB_eq, h0])
  have hG_s1 : rename s1Collapse4 G = 0 := by rwa [← hB_eq]
  -- For `y₁ = w3Sub 1`, `wronskianSub P (w3Sub 1) = -X (w3Sub 0) * pairWronskian G A₁ (w3Sub 1)`, so `pairWronskian G A₁ (w3Sub 1) ≠ 0`!
  have hWGA_y1_ne : pairWronskian G A₁ (w3Sub 1) ≠ 0 := by
    intro h0
    apply wronskianSub_ne_zero h.irreducible h.fullSupport hMA (w3Sub 1)
    rw [wronskianSub, hA_eq, hB_eq, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
    simp only [smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero]
    have h1 : X (w3Sub 0) * pderiv (w3Sub 1) A₁ * G - X (w3Sub 0) * A₁ * pderiv (w3Sub 1) G =
        -X (w3Sub 0) * pairWronskian G A₁ (w3Sub 1) := by unfold pairWronskian; ring
    rw [h1, h0, mul_zero]
  have hA_L_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA₁_L_ne : ∀ m : Fin 5, rename (lowerInitSub m) A₁ ≠ 0 := fun m h0 ↦
    hA₁_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hG_L_ne : ∀ m : Fin 5, rename (lowerInitSub m) G ≠ 0 := fun m h0 ↦
    hG_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  -- For any `r₁, r₂ ∈ {1, 2, 3, 4}`, `Z₀` cancels from `cross_upperProf h a r₁ r₂`, giving `G(U_{r₁}) * A₁(U_{r₂}) = A₁(U_{r₁}) * G(U_{r₂})`!
  have hcross_GA (r₁ r₂ : Fin 5) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (a : InitialData 4 K)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (haG0 : eval (a ∘ lowerInitSub 0) G ≠ 0) :
      eval (upperProf P a r₁) G * eval (upperProf P a r₂) A₁ =
        eval (upperProf P a r₁) A₁ * eval (upperProf P a r₂) G := by
    have hcr := cross_upperProf h a r₁ r₂ haA
    have hup0 (r : Fin 5) (hr : r ≠ 0) : upSlot r 0 = w3Sub 0 := by
      fin_cases r
      · exact absurd rfl hr
      all_goals decide
    rw [hA_eq, hB_eq, map_mul, map_mul, eval_X, eval_X] at hcr
    have hu1 : upperProf P a r₁ (w3Sub 0) = lowerZ P id a 0 := by
      rw [← hup0 r₁ hr₁, upperProf_upSlot P _ hr₁.symm]
    have hu2 : upperProf P a r₂ (w3Sub 0) = lowerZ P id a 0 := by
      rw [← hup0 r₂ hr₂, upperProf_upSlot P _ hr₂.symm]
    rw [hu1, hu2] at hcr
    have hZ0_ne : lowerZ P id a 0 ≠ 0 := by
      rw [lowerZ_id_eq hMA, hB_eq]
      exact div_ne_zero (neg_ne_zero.mpr haG0) (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 0)
    have hfac : lowerZ P id a 0 * (eval (upperProf P a r₁) G * eval (upperProf P a r₂) A₁ -
        eval (upperProf P a r₁) A₁ * eval (upperProf P a r₂) G) = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hZ0_ne)
  -- Helper: given a pairing setup `(r_fix, r_var, w_slot, y_slot)`, prove `G` is paired in `(w_slot, y_slot)`:
  -- `evalZeroVar w_slot (pderiv y_slot G) = 0 ∧ evalZeroVar y_slot (pderiv w_slot G) = 0`!
  have hpair_one (r_fix r_var : Fin 5) (w_slot y_slot : NonTop4)
      (hr_fix0 : r_fix ≠ 0) (hr_var0 : r_var ≠ 0) (hr_ne : r_fix ≠ r_var)
      (hwy_ne : w_slot ≠ y_slot) (hw_y0 : w_slot ≠ w3Sub 0) (hy_y0 : y_slot ≠ w3Sub 0)
      (hfix_gt : (0 : Fin 5) ≠ r_fix)
      (he_t_L : edgeY5 0 r_fix hfix_gt = lowerInitSub r_fix (w3Sub 0))
      (he_t_L0_ex : ∃ s0 : NonTop4, edgeY5 0 r_fix hfix_gt = lowerInitSub 0 s0)
      (hw_lt : Cube.weight (Fin.insertNth r_var true w_slot.1) < 4)
      (he_t_Uvar : (⟨Fin.insertNth r_var true w_slot.1, hw_lt⟩ : InitialVertex 4) = edgeY5 0 r_fix hfix_gt)
      (hup_y : upSlot r_var r_fix = y_slot)
      (hk_lt : min r_fix r_var ≠ max r_fix r_var)
      (hup_kill : upSlot r_fix r_var = w3Sub 1)
      (he_kill_bit : ∀ m : Fin 5, (edgeY5 (min r_fix r_var) (max r_fix r_var) hk_lt).1 m =
        decide (m ≠ r_fix ∧ m ≠ r_var))
      (he_kill_Lk : ∃ s_k : NonTop4, edgeY5 (min r_fix r_var) (max r_fix r_var) hk_lt = lowerInitSub r_var s_k) :
      evalZeroVar w_slot (pderiv y_slot G) = 0 ∧ evalZeroVar y_slot (pderiv w_slot G) = 0 := by
    let e_t : InitialVertex 4 := edgeY5 0 r_fix hfix_gt
    let e_k : InitialVertex 4 := edgeY5 (min r_fix r_var) (max r_fix r_var) hk_lt
    obtain ⟨s0, he_t_L0⟩ := he_t_L0_ex
    obtain ⟨s_k, he_k_Lk⟩ := he_kill_Lk
    -- Decompose `Q ∈ {G, A₁}` in `(w_slot, y_slot)`:
    -- `Q = Q₀₀ + X w_slot * Q₀₁ + X y_slot * Q₁₀ + X w_slot * X y_slot * Q₁₁`!
    let G₁₀ := evalZeroVar w_slot (pderiv y_slot G)
    let G₀₁ := evalZeroVar y_slot (pderiv w_slot G)
    let A₁₀ := evalZeroVar w_slot (pderiv y_slot A₁)
    let A₀₁ := evalZeroVar y_slot (pderiv w_slot A₁)
    have hnot_y0_ez (Q : MvPolynomial NonTop4 K) (v : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
        w3Sub 0 ∉ (evalZeroVar v Q).vars := fun hv ↦ by
      have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
      obtain ⟨u, hu, hvu⟩ := hsub; split_ifs at hvu with huv
      · simp at hvu
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvu; exact hQ (hvu ▸ hu)
    have hnot_y0_pd (Q : MvPolynomial NonTop4 K) (v : NonTop4) (hQ : w3Sub 0 ∉ Q.vars) :
        w3Sub 0 ∉ (pderiv v Q).vars := fun hv ↦ hQ (vars_pderiv_sub _ _ hv)
    have hnot_var_ez (Q : MvPolynomial NonTop4 K) (v w : NonTop4) (hQ : v ∉ Q.vars) :
        v ∉ (evalZeroVar w Q).vars := fun hv ↦ by
      have hsub := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at hsub
      obtain ⟨u, hu, hvu⟩ := hsub; split_ifs at hvu with huw
      · simp at hvu
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvu; exact hQ (hvu ▸ hu)
    have hnot_var_pd (Q : MvPolynomial NonTop4 K) (v w : NonTop4) (hQ : v ∉ Q.vars) :
        v ∉ (pderiv w Q).vars := fun hv ↦ hQ (vars_pderiv_sub _ _ hv)
    -- Step A: For any `a` with `A₁(L_{r_fix}) ≠ 0, G(L_{r_fix}) ≠ 0, G(L₀) ≠ 0`, and `∀ m ≠ 0, m ≠ r_fix, lowerA4 m ≠ 0`,
    -- expanding `t * (G(U_{r_fix}) * A₁(U_{r_var}) - A₁(U_{r_fix}) * G(U_{r_var}))` in `t = e_t` gives
    -- `t⁰`: `G(U_{r_fix}) * A₁₀(U_{r_var}) = A₁(U_{r_fix}) * G₁₀(U_{r_var})` AND
    -- `t²`: `G(U_{r_fix}) * A₀₁(U_{r_var}) = A₁(U_{r_fix}) * G₀₁(U_{r_var})`!
    let Lgood : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₁ * rename (lowerInitSub 0) G *
        rename (lowerInitSub r_fix) A₁ * rename (lowerInitSub r_fix) G
    have hLgood_ne : Lgood ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hA₁_L_ne 0) (hG_L_ne 0)) (hA₁_L_ne r_fix)) (hG_L_ne r_fix)
    have ht_quad : ∀ a : InitialData 4 K, eval a Lgood ≠ 0 →
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        (eval (upperProf P a r_fix) G * eval (upperProf P a r_var) A₁₀ =
          eval (upperProf P a r_fix) A₁ * eval (upperProf P a r_var) G₁₀) ∧
        (eval (upperProf P a r_fix) G * eval (upperProf P a r_var) A₀₁ =
          eval (upperProf P a r_fix) A₁ * eval (upperProf P a r_var) G₀₁) := by
      intro a haL haA
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at haL
      have haA1_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
      have haG_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haL))
      have haA1_f := right_ne_zero_of_mul (left_ne_zero_of_mul haL)
      have haG_f := right_ne_zero_of_mul haL
      let cf := -eval (a ∘ lowerInitSub r_fix) G / eval (a ∘ lowerInitSub r_fix) A₁
      have hcf : cf ≠ 0 := div_ne_zero (neg_ne_zero.mpr haG_f) haA1_f
      have hUfix_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
          eval (upperProf P (update a e_t t) r_fix) Q = eval (upperProf P a r_fix) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth r_fix true u.1) < 4
        · rw [upperProf_of_lt P _ r_fix u hw, upperProf_of_lt P _ r_fix u hw]
          have hne : (⟨Fin.insertNth r_fix true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r_fix) heq
            simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
            have hf : decide (r_fix ≠ 0 ∧ r_fix ≠ r_fix) = false := by simp
            rw [hf] at h1; exact Bool.noConfusion h1
          exact update_of_ne hne t a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r_fix u hw
          set m := missCoord (Fin.insertNth r_fix true u.1)
          have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
            have hup0 : upSlot r_fix 0 = w3Sub 0 := upSlot_zero_eq_w3Sub_0 r_fix hr_fix0
            rw [← hup0, ← hm0', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower hfix_gt hm0 hne_m)
      have hUvar_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
          (hQw : w_slot ∉ Q.vars) (hQy : y_slot ∉ Q.vars) (t : K) :
          eval (upperProf P (update a e_t t) r_var) Q = eval (upperProf P a r_var) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth r_var true u.1) < 4
        · rw [upperProf_of_lt P _ r_var u hw, upperProf_of_lt P _ r_var u hw]
          have hne : (⟨Fin.insertNth r_var true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
            have huw : u = w_slot := Subtype.ext (insertNth_bool_injective r_var true
              (congrArg Subtype.val (heq.trans he_t_Uvar.symm)))
            exact hQw (huw ▸ hu)
          exact update_of_ne hne t a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r_var u hw
          set m := missCoord (Fin.insertNth r_var true u.1)
          have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
            have hup0 : upSlot r_var 0 = w3Sub 0 := upSlot_zero_eq_w3Sub_0 r_var hr_var0
            rw [← hup0, ← hm0', ← heq_u]; exact hu)
          have hmf : m ≠ r_fix := fun hmf' ↦ hQy (by rw [← hup_y, ← hmf', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower hfix_gt hm0 hmf)
      have he_t_L0' : e_t = lowerInitSub 0 s0 := he_t_L0
      let g0_L0 := a ∘ lowerInitSub 0
      let bad_t : Polynomial K :=
        Polynomial.X *
        (Polynomial.C (MvPolynomial.eval g0_L0 (evalZeroVar s0 A₁)) + Polynomial.C (MvPolynomial.eval g0_L0 (pderiv s0 A₁)) * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval g0_L0 (evalZeroVar s0 G)) + Polynomial.C (MvPolynomial.eval g0_L0 (pderiv s0 G)) * Polynomial.X)
      have hbad_t_ne : bad_t ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
        · intro h0; apply haA1_0
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_t)) h0
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
          have h1 := eval_update_linear (hA₁_deg s0) g0_L0 (a e_t)
          have hu : update g0_L0 s0 (a e_t) = g0_L0 := by
            funext u; by_cases hus : u = s0
            · subst hus; dsimp only [g0_L0, Function.comp_apply]; rw [← he_t_L0', update_self]
            · simp [hus, Function.update_of_ne]
          rw [hu] at h1; rw [h1]; linear_combination hev
        · intro h0; apply haG_0
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_t)) h0
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
          have h1 := eval_update_linear (hG_deg s0) g0_L0 (a e_t)
          have hu : update g0_L0 s0 (a e_t) = g0_L0 := by
            funext u; by_cases hus : u = s0
            · subst hus; dsimp only [g0_L0, Function.comp_apply]; rw [← he_t_L0', update_self]
            · simp [hus, Function.update_of_ne]
          rw [hu] at h1; rw [h1]; linear_combination hev
      let Q00 (Q : MvPolynomial NonTop4 K) := evalZeroVar w_slot (evalZeroVar y_slot Q)
      let Q11 (Q : MvPolynomial NonTop4 K) := pderiv w_slot (pderiv y_slot Q)
      have hQ_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
          Q = Q00 Q + X w_slot * evalZeroVar y_slot (pderiv w_slot Q) +
              X y_slot * evalZeroVar w_slot (pderiv y_slot Q) +
              X w_slot * X y_slot * Q11 Q := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd y_slot)
        have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le y_slot w_slot Q).trans (hQd w_slot))
        have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le y_slot w_slot Q).trans (hQd w_slot))
        rw [← evalZeroVar_pderiv hwy_ne.symm (hQd w_slot)] at h3
        rw [h2, h3] at h1; dsimp only [Q00, Q11]; linear_combination h1
      have hquad := quad_coeffs_eq_zero_outside
        (cf * (eval (upperProf P a r_fix) G * eval (upperProf P a r_var) A₁₀ -
          eval (upperProf P a r_fix) A₁ * eval (upperProf P a r_var) G₁₀))
        (eval (upperProf P a r_fix) G * (eval (upperProf P a r_var) (Q00 A₁) + cf * eval (upperProf P a r_var) (Q11 A₁)) -
          eval (upperProf P a r_fix) A₁ * (eval (upperProf P a r_var) (Q00 G) + cf * eval (upperProf P a r_var) (Q11 G)))
        (eval (upperProf P a r_fix) G * eval (upperProf P a r_var) A₀₁ -
          eval (upperProf P a r_fix) A₁ * eval (upperProf P a r_var) G₀₁)
        bad_t hbad_t_ne fun t ht ↦ by
          simp only [bad_t, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at ht
          have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
          have hA1_L0t_ne : eval g0_L0 (evalZeroVar s0 A₁) + eval g0_L0 (pderiv s0 A₁) * t ≠ 0 :=
            right_ne_zero_of_mul (left_ne_zero_of_mul ht)
          have hG_L0t_ne : eval g0_L0 (evalZeroVar s0 G) + eval g0_L0 (pderiv s0 G) * t ≠ 0 :=
            right_ne_zero_of_mul ht
          have hL0t : (update a e_t t ∘ lowerInitSub 0) = update g0_L0 s0 t := by
            funext u; dsimp only [Function.comp_apply, g0_L0]; by_cases hus : u = s0
            · subst hus; rw [← he_t_L0', update_self, update_self]
            · rw [Function.update_of_ne hus, Function.update_of_ne (fun h' ↦ hus (lowerInitSub_injective 0 (h'.trans he_t_L0')))]
              rfl
          have hLft : (update a e_t t ∘ lowerInitSub r_fix) = update (a ∘ lowerInitSub r_fix) (w3Sub 0) t := by
            funext u; dsimp only [Function.comp_apply]; by_cases hu0 : u = w3Sub 0
            · subst hu0; rw [← he_t_L, update_self, update_self]
            · rw [Function.update_of_ne hu0, Function.update_of_ne (fun h' ↦ hu0 (lowerInitSub_injective r_fix (h'.trans he_t_L)))]
              rfl
          have hG0t : eval (update a e_t t ∘ lowerInitSub 0) G ≠ 0 := fun h0 ↦ by
            rw [hL0t, eval_update_linear (hG_deg s0)] at h0
            exact hG_L0t_ne (by linear_combination h0)
          have hA10t : eval (update a e_t t ∘ lowerInitSub 0) A₁ ≠ 0 := fun h0 ↦ by
            rw [hL0t, eval_update_linear (hA₁_deg s0)] at h0
            exact hA1_L0t_ne (by linear_combination h0)
          have hAmt : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m
            by_cases hm0 : m = 0
            · subst hm0; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul]
              refine mul_ne_zero ?_ hA10t
              rw [hL0t, eval_X]
              by_cases hs : w3Sub 0 = s0
              · rw [hs, update_self]; exact ht0
              · rw [Function.update_of_ne hs]
                have h0 := haA 0; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_eq, map_mul, eval_X] at h0
                exact left_ne_zero_of_mul h0
            · by_cases hmf : m = r_fix
              · rw [hmf, lowerA4_eq_rename_topASub hMA, eval_rename, hLft, hA_eq, map_mul, eval_X, update_self,
                  eval_update_of_notMem hA₁_y0]
                exact mul_ne_zero ht0 haA1_f
              · have hc : eval (update a e_t t) (lowerA4 (polyFn P) m) = eval a (lowerA4 (polyFn P) m) := by
                  rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
                  exact congrArg (fun f ↦ MvPolynomial.eval f (topASub P))
                    (comp_update_lowerInitSub_of_edgeY5 hfix_gt hm0 hmf a t)
                rw [hc]; exact haA m
          have hZft : lowerZ P id (update a e_t t) r_fix = cf / t := by
            rw [lowerZ_id_eq hMA, hLft, hA_eq, hB_eq, map_mul, eval_X, update_self,
              eval_update_of_notMem hA₁_y0, eval_update_of_notMem hG_y0]
            dsimp only [cf]; field_simp [ht0, haA1_f]
          have hUvar_exp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
              t * eval (upperProf P (update a e_t t) r_var) Q =
                cf * eval (upperProf P a r_var) (evalZeroVar w_slot (pderiv y_slot Q)) +
                t * (eval (upperProf P a r_var) (Q00 Q) + cf * eval (upperProf P a r_var) (Q11 Q)) +
                t ^ 2 * eval (upperProf P a r_var) (evalZeroVar y_slot (pderiv w_slot Q)) := by
            conv_lhs => rw [hQ_decomp Q hQd]
            simp only [map_add, map_mul, eval_X]
            have hup_y_ev : upperProf P (update a e_t t) r_var y_slot = cf / t := by
              rw [← hup_y, upperProf_upSlot P _ hr_ne, hZft]
            rw [upperProf_of_lt P _ r_var w_slot hw_lt, he_t_Uvar, update_self, hup_y_ev,
              hUvar_ind (Q00 Q) (hnot_y0_ez _ _ (hnot_y0_ez _ _ hQy0))
                (notMem_vars_evalZeroVar w_slot _) (hnot_var_ez _ _ _ (notMem_vars_evalZeroVar y_slot Q)) t,
              hUvar_ind (evalZeroVar y_slot (pderiv w_slot Q)) (hnot_y0_ez _ _ (hnot_y0_pd _ _ hQy0))
                (hnot_var_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w_slot))) (notMem_vars_evalZeroVar y_slot _) t,
              hUvar_ind (evalZeroVar w_slot (pderiv y_slot Q)) (hnot_y0_ez _ _ (hnot_y0_pd _ _ hQy0))
                (notMem_vars_evalZeroVar w_slot _) (hnot_var_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd y_slot))) t,
              hUvar_ind (Q11 Q) (hnot_y0_pd _ _ (hnot_y0_pd _ _ hQy0))
                (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le y_slot w_slot Q).trans (hQd w_slot)))
                (hnot_var_pd _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd y_slot))) t]
            field_simp [ht0]; ring
          have hcr := hcross_GA r_fix r_var hr_fix0 hr_var0 (update a e_t t) hAmt hG0t
          rw [hUfix_ind G hG_y0 t, hUfix_ind A₁ hA₁_y0 t] at hcr
          have hA_exp := hUvar_exp A₁ hA₁_deg hA₁_y0
          have hG_exp := hUvar_exp G hG_deg hG_y0
          linear_combination t * hcr - eval (upperProf P a r_fix) G * hA_exp + eval (upperProf P a r_fix) A₁ * hG_exp
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hquad.1).resolve_left hcf), sub_eq_zero.mp hquad.2.2⟩
    -- Step B: Kill `G₁₀` and `G₀₁` via `e_k` (`L_{r_var}`, moves ONLY `Z_{r_var} = U_{r_fix}.(w3Sub 1)` and dead `Z_{r_fix} = U_{r_var}.y_slot`)!
    have hkill_pair (Gq Aq : MvPolynomial NonTop4 K) (hGd : ∀ v, Gq.degreeOf v ≤ 1) (hAd : ∀ v, Aq.degreeOf v ≤ 1)
        (hGy0 : w3Sub 0 ∉ Gq.vars) (hAy0 : w3Sub 0 ∉ Aq.vars)
        (hGy : y_slot ∉ Gq.vars) (hAy : y_slot ∉ Aq.vars)
        (hrel : ∀ a : InitialData 4 K, eval a Lgood ≠ 0 →
          (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
          eval (upperProf P a r_fix) G * eval (upperProf P a r_var) Aq =
            eval (upperProf P a r_fix) A₁ * eval (upperProf P a r_var) Gq) : Gq = 0 := by
      by_cases hAq : Aq = 0
      · refine eq_zero_of_eval_upperProf_zero h r_var Gq (Lgood * clearedUpperEval P r_fix A₁)
          (mul_ne_zero hLgood_ne (clearedUpperEval_ne_zero h r_fix hA₁_deg hA₁_ne)) fun a haH haA ↦ ?_
        rw [map_mul] at haH
        have h1 := hrel a (left_ne_zero_of_mul haH) haA
        rw [hAq, map_zero, mul_zero] at h1
        have haA1_f : eval (upperProf P a r_fix) A₁ ≠ 0 := by
          have hcl := right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval r_fix hA₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        exact (mul_eq_zero.mp h1.symm).resolve_left haA1_f
      · exfalso; apply hWGA_y1_ne
        have he_k_not_L (m : Fin 5) (hm1 : m ≠ r_fix) (hm2 : m ≠ r_var) : ∀ u : NonTop4, lowerInitSub m u ≠ e_k := by
          intro u heq; have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
          rw [lowerInitSub_val, Fin.insertNth_apply_same, he_kill_bit] at hbit; simp [hm1, hm2] at hbit
        have hWk_ne : rename (lowerInitSub r_var) (wronskianSub P s_k) ≠ 0 := fun h0 ↦
          wronskianSub_ne_zero h.irreducible h.fullSupport hMA s_k
            (MvPolynomial.rename_injective _ (lowerInitSub_injective r_var) (h0.trans (map_zero _).symm))
        let Hw := Lgood * clearedUpperEval P r_var Aq * rename (lowerInitSub r_var) (wronskianSub P s_k)
        have hHw : Hw ≠ 0 := mul_ne_zero (mul_ne_zero hLgood_ne (clearedUpperEval_ne_zero h r_var hAd hAq)) hWk_ne
        refine eq_zero_of_eval_upperProf_zero h r_fix (pairWronskian G A₁ (w3Sub 1)) Hw hHw fun a haH haA ↦ ?_
        rw [map_mul] at haH
        let Gbad := Lgood * clearedUpperEval P r_var Aq * (∏ m : Fin 5, lowerA4 (polyFn P) m)
        have haGbad : eval a Gbad ≠ 0 := by
          rw [map_mul, map_prod]; exact mul_ne_zero (left_ne_zero_of_mul haH) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
        obtain ⟨t₁, t₂, ht₁, ht₂, _, _, hzne⟩ :=
          exists_two_lowerZ_of_wronskian hMA he_k_Lk a (right_ne_zero_of_mul haH) Gbad haGbad
        have hUfix_upd (t : K) (Q : MvPolynomial NonTop4 K) :
            eval (upperProf P (update a e_k t) r_fix) Q =
              eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t) r_var)) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hu1 : u = w3Sub 1
          · subst hu1; rw [update_self, ← hup_kill, upperProf_upSlot P _ hr_ne.symm]
          · rw [update_of_ne hu1]
            by_cases hw : Cube.weight (Fin.insertNth r_fix true u.1) < 4
            · rw [upperProf_of_lt P _ r_fix u hw, upperProf_of_lt P _ r_fix u hw]
              have hne : (⟨Fin.insertNth r_fix true u.1, hw⟩ : InitialVertex 4) ≠ e_k := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r_fix) heq
                dsimp only at h1; rw [Fin.insertNth_apply_same, he_kill_bit] at h1; simp at h1
              exact update_of_ne hne t a
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r_fix u hw
              set m := missCoord (Fin.insertNth r_fix true u.1)
              have hmv : m ≠ r_var := fun hmv' ↦ hu1 (heq_u.trans (by rw [hmv', hup_kill]))
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id a m e_k t (he_k_not_L m hne_m hmv)
        have hUvar_const (t : K) (Q : MvPolynomial NonTop4 K) (hQy : y_slot ∉ Q.vars) :
            eval (upperProf P (update a e_k t) r_var) Q = eval (upperProf P a r_var) Q := by
          refine eval_congr_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight (Fin.insertNth r_var true u.1) < 4
          · rw [upperProf_of_lt P _ r_var u hw, upperProf_of_lt P _ r_var u hw]
            have hne : (⟨Fin.insertNth r_var true u.1, hw⟩ : InitialVertex 4) ≠ e_k := fun heq ↦ by
              have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r_var) heq
              dsimp only at h1; rw [Fin.insertNth_apply_same, he_kill_bit] at h1; simp at h1
            exact update_of_ne hne t a
          · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r_var u hw
            set m := missCoord (Fin.insertNth r_var true u.1)
            have hmf : m ≠ r_fix := fun hmf' ↦ hQy (by rw [← hup_y, ← hmf', ← heq_u]; exact hu)
            rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
            exact lowerZ_update_of_not_mem hMA id a m e_k t (he_k_not_L m hmf hne_m)
        have h1 := hrel (update a e_k t₁) (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ht₁)))
          (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₁))) m (Finset.mem_univ m))
        have h2 := hrel (update a e_k t₂) (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ht₂)))
          (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (by rwa [map_mul, map_prod] at ht₂))) m (Finset.mem_univ m))
        rw [hUfix_upd t₁ G, hUfix_upd t₁ A₁, hUvar_const t₁ Aq hAy, hUvar_const t₁ Gq hGy] at h1
        rw [hUfix_upd t₂ G, hUfix_upd t₂ A₁, hUvar_const t₂ Aq hAy, hUvar_const t₂ Gq hGy] at h2
        have haAq : eval (upperProf P a r_var) Aq ≠ 0 := by
          have haH' := left_ne_zero_of_mul haH; rw [map_mul] at haH'
          have hcl := right_ne_zero_of_mul haH'
          rw [eval_clearedUpperEval r_var hAd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hcross : eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₁) r_var)) G *
            eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₂) r_var)) A₁ =
          eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₂) r_var)) G *
            eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₁) r_var)) A₁ := by
          have hfac : eval (upperProf P a r_var) Aq *
              (eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₁) r_var)) G *
                eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₂) r_var)) A₁ -
              eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₂) r_var)) G *
                eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₁) r_var)) A₁) = 0 := by
            linear_combination eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₂) r_var)) A₁ * h1 -
              eval (update (upperProf P a r_fix) (w3Sub 1) (lowerZ P id (update a e_k t₁) r_var)) A₁ * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haAq)
        exact eval_pairWronskian_eq_zero_of_two_points (hG_deg (w3Sub 1)) (hA₁_deg (w3Sub 1))
          (upperProf P a r_fix) hzne hcross
    exact ⟨hkill_pair G₁₀ A₁₀ (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hG_deg v)))
        (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁_deg v)))
        (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0)) (hnot_y0_ez _ _ (hnot_y0_pd _ _ hA₁_y0))
        (hnot_var_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hG_deg y_slot)))
        (hnot_var_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg y_slot)))
        (fun a haL haA ↦ (ht_quad a haL haA).1),
      hkill_pair G₀₁ A₀₁ (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hG_deg v)))
        (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁_deg v)))
        (hnot_y0_ez _ _ (hnot_y0_pd _ _ hG_y0)) (hnot_y0_ez _ _ (hnot_y0_pd _ _ hA₁_y0))
        (notMem_vars_evalZeroVar y_slot _) (notMem_vars_evalZeroVar y_slot _)
        (fun a haL haA ↦ (ht_quad a haL haA).2)⟩
  -- Apply `hpair_one` to all three pairs `(w₂₃, y₁)`, `(w₁₃, y₂)`, `(w₁₂, y₃)`!
  have hpair1 : evalZeroVar w23Sub (pderiv (w3Sub 1) G) = 0 ∧ evalZeroVar (w3Sub 1) (pderiv w23Sub G) = 0 :=
    hpair_one 1 2 w23Sub (w3Sub 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ⟨w3Sub 0, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by fin_cases m <;> decide) ⟨w3Sub 1, by decide⟩
  have hpair2 : evalZeroVar w13Sub (pderiv (w3Sub 2) G) = 0 ∧ evalZeroVar (w3Sub 2) (pderiv w13Sub G) = 0 :=
    hpair_one 3 1 w13Sub (w3Sub 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ⟨w3Sub 2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by fin_cases m <;> decide) ⟨w3Sub 2, by decide⟩
  have hpair3 : evalZeroVar w12Sub (pderiv (w3Sub 3) G) = 0 ∧ evalZeroVar (w3Sub 3) (pderiv w12Sub G) = 0 :=
    hpair_one 4 1 w12Sub (w3Sub 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ⟨w3Sub 3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by fin_cases m <;> decide) ⟨w3Sub 3, by decide⟩
  -- Expand `G` into the 8 paired pieces `c b₁ b₂ b₃` (free of `{w12, w13, w23, y1, y2, y3}`):
  let op (b : Bool) (w y : NonTop4) (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    if b then pderiv w (pderiv y Q) else evalZeroVar w (evalZeroVar y Q)
  have hop_deg (b : Bool) (w y : NonTop4) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (v : NonTop4) :
      (op b w y Q).degreeOf v ≤ 1 := by
    cases b
    · exact (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hQd v))
    · exact (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hQd v))
  have hop_not_mem (b : Bool) (w y v : NonTop4) (Q : MvPolynomial NonTop4 K) (hQv : v ∉ Q.vars) :
      v ∉ (op b w y Q).vars := by
    cases b
    · intro hv
      have h1 := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at h1
      obtain ⟨u, hu, hvu⟩ := h1; split_ifs at hvu with huw
      · simp at hvu
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvu; subst hvu
        have h2 := vars_aeval_sub _ _ hu; simp only [Finset.mem_biUnion] at h2
        obtain ⟨z, hz, huz⟩ := h2; split_ifs at huz with hzy
        · simp at huz
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huz; exact hQv (huz ▸ hz)
    · intro hv; exact hQv (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv))
  have hop_not_self (b : Bool) (w y : NonTop4) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      w ∉ (op b w y Q).vars ∧ y ∉ (op b w y Q).vars := by
    cases b
    · refine ⟨notMem_vars_evalZeroVar w _, fun hv ↦ ?_⟩
      have h1 := vars_aeval_sub _ _ hv; simp only [Finset.mem_biUnion] at h1
      obtain ⟨u, hu, hvu⟩ := h1; split_ifs at hvu with huw
      · simp at hvu
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvu; exact notMem_vars_evalZeroVar y Q (hvu ▸ hu)
    · exact ⟨notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le y w Q).trans (hQd w)),
        fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd y) (vars_pderiv_sub _ _ hv)⟩
  have hpair_split (w y : NonTop4) (hwy : w ≠ y) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
      (hp1 : evalZeroVar w (pderiv y Q) = 0) (hp2 : evalZeroVar y (pderiv w Q) = 0) :
      Q = op false w y Q + X w * X y * op true w y Q := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd y)
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le y w Q).trans (hQd w))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le y w Q).trans (hQd w))
    rw [← evalZeroVar_pderiv hwy.symm (hQd w), hp2, mul_zero, zero_add] at h3
    rw [hp1, add_zero] at h2
    rw [h2, h3] at h1; simp only [op, Bool.false_eq_true, ↓reduceIte]; linear_combination h1
  have hpair_comm_op (b : Bool) (w₁ y₁ w₂ y₂ : NonTop4) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
      (hne1 : w₁ ≠ w₂) (hne2 : w₁ ≠ y₂) (hne3 : y₁ ≠ w₂) (hne4 : y₁ ≠ y₂)
      (hp : evalZeroVar w₂ (pderiv y₂ Q) = 0 ∧ evalZeroVar y₂ (pderiv w₂ Q) = 0) :
      evalZeroVar w₂ (pderiv y₂ (op b w₁ y₁ Q)) = 0 ∧ evalZeroVar y₂ (pderiv w₂ (op b w₁ y₁ Q)) = 0 := by
    cases b
    · simp only [op, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [← evalZeroVar_pderiv hne2 ((degreeOf_evalZeroVar_le _ _ _).trans (hQd y₂)),
          ← evalZeroVar_pderiv hne4 (hQd y₂), evalZeroVar_comm w₂ w₁, evalZeroVar_comm w₂ y₁, hp.1, map_zero, map_zero]
      · rw [← evalZeroVar_pderiv hne1 ((degreeOf_evalZeroVar_le _ _ _).trans (hQd w₂)),
          ← evalZeroVar_pderiv hne3 (hQd w₂), evalZeroVar_comm y₂ w₁, evalZeroVar_comm y₂ y₁, hp.2, map_zero, map_zero]
    · simp only [op, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [pderiv_comm_of_le_one y₂ w₁ ((degreeOf_pderiv_le _ _ _).trans (hQd y₂)) ((degreeOf_pderiv_le _ _ _).trans (hQd w₁)),
          pderiv_comm_of_le_one y₂ y₁ (hQd y₂) (hQd y₁),
          evalZeroVar_pderiv hne1.symm ((degreeOf_pderiv_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hQd w₁))),
          evalZeroVar_pderiv hne3.symm ((degreeOf_pderiv_le _ _ _).trans (hQd y₁)), hp.1, map_zero, map_zero]
      · rw [pderiv_comm_of_le_one w₂ w₁ ((degreeOf_pderiv_le _ _ _).trans (hQd w₂)) ((degreeOf_pderiv_le _ _ _).trans (hQd w₁)),
          pderiv_comm_of_le_one w₂ y₁ (hQd w₂) (hQd y₁),
          evalZeroVar_pderiv hne2.symm ((degreeOf_pderiv_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hQd w₁))),
          evalZeroVar_pderiv hne4.symm ((degreeOf_pderiv_le _ _ _).trans (hQd y₁)), hp.2, map_zero, map_zero]
  let c (b₁ b₂ b₃ : Bool) : MvPolynomial NonTop4 K :=
    op b₃ w12Sub (w3Sub 3) (op b₂ w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G))
  have hc_vars (b₁ b₂ b₃ : Bool) :
      w23Sub ∉ (c b₁ b₂ b₃).vars ∧ w3Sub 1 ∉ (c b₁ b₂ b₃).vars ∧
      w13Sub ∉ (c b₁ b₂ b₃).vars ∧ w3Sub 2 ∉ (c b₁ b₂ b₃).vars ∧
      w12Sub ∉ (c b₁ b₂ b₃).vars ∧ w3Sub 3 ∉ (c b₁ b₂ b₃).vars := by
    have h1 := hop_not_self b₁ w23Sub (w3Sub 1) G hG_deg
    have h2 := hop_not_self b₂ w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G) (hop_deg b₁ _ _ _ hG_deg)
    have h3 := hop_not_self b₃ w12Sub (w3Sub 3) (op b₂ w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G))
      (hop_deg b₂ _ _ _ (hop_deg b₁ _ _ _ hG_deg))
    exact ⟨hop_not_mem b₃ _ _ _ _ (hop_not_mem b₂ _ _ _ _ h1.1),
      hop_not_mem b₃ _ _ _ _ (hop_not_mem b₂ _ _ _ _ h1.2),
      hop_not_mem b₃ _ _ _ _ h2.1, hop_not_mem b₃ _ _ _ _ h2.2, h3.1, h3.2⟩
  have hG_8 : G =
      c false false false +
      X w12Sub * X (w3Sub 3) * c false false true +
      X w13Sub * X (w3Sub 2) * (c false true false + X w12Sub * X (w3Sub 3) * c false true true) +
      X w23Sub * X (w3Sub 1) * (c true false false + X w12Sub * X (w3Sub 3) * c true false true +
        X w13Sub * X (w3Sub 2) * (c true true false + X w12Sub * X (w3Sub 3) * c true true true)) := by
    have h1 := hpair_split w23Sub (w3Sub 1) (by decide) G hG_deg hpair1.1 hpair1.2
    have h2 (b₁ : Bool) : op b₁ w23Sub (w3Sub 1) G =
        op false w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G) +
        X w13Sub * X (w3Sub 2) * op true w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G) := by
      have hp := hpair_comm_op b₁ w23Sub (w3Sub 1) w13Sub (w3Sub 2) G hG_deg (by decide) (by decide) (by decide) (by decide) hpair2
      exact hpair_split w13Sub (w3Sub 2) (by decide) _ (hop_deg b₁ _ _ _ hG_deg) hp.1 hp.2
    have h3 (b₁ b₂ : Bool) : op b₂ w13Sub (w3Sub 2) (op b₁ w23Sub (w3Sub 1) G) =
        c b₁ b₂ false + X w12Sub * X (w3Sub 3) * c b₁ b₂ true := by
      have hp1 := hpair_comm_op b₁ w23Sub (w3Sub 1) w12Sub (w3Sub 3) G hG_deg (by decide) (by decide) (by decide) (by decide) hpair3
      have hp2 := hpair_comm_op b₂ w13Sub (w3Sub 2) w12Sub (w3Sub 3) (op b₁ w23Sub (w3Sub 1) G)
        (hop_deg b₁ _ _ _ hG_deg) (by decide) (by decide) (by decide) (by decide) hp1
      exact hpair_split w12Sub (w3Sub 3) (by decide) _ (hop_deg b₂ _ _ _ (hop_deg b₁ _ _ _ hG_deg)) hp2.1 hp2.2
    rw [h2 false, h2 true, h3 false false, h3 false true, h3 true false, h3 true true] at h1
    linear_combination h1
  -- Restrict `hG_8` to `S₁`: `y₁, y₂, y₃` are untouched and absent from every `rename s1Collapse4 (c b₁ b₂ b₃)`,
  -- while `w₁₂, w₁₃, w₂₃ ↦ w₁₂`, so all 8 coefficients `rename s1Collapse4 (c b₁ b₂ b₃)` vanish!
  have hc_s1_zero (b₁ b₂ b₃ : Bool) : rename s1Collapse4 (c b₁ b₂ b₃) = 0 := by
    have hnot_y (a₁ a₂ a₃ : Bool) (k : Fin 4) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
        w3Sub k ∉ (rename s1Collapse4 (c a₁ a₂ a₃)).vars := by
      intro hv
      obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename s1Collapse4 _ hv)
      have hu_eq : u = w3Sub k := by
        rcases hk with rfl | rfl | rfl
        · exact (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 1 → u = w3Sub 1) u hus
        · exact (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 2 → u = w3Sub 2) u hus
        · exact (by decide : ∀ u : NonTop4, s1Collapse4 u = w3Sub 3 → u = w3Sub 3) u hus
      rcases hk with rfl | rfl | rfl
      · exact (hc_vars a₁ a₂ a₃).2.1 (hu_eq ▸ hu)
      · exact (hc_vars a₁ a₂ a₃).2.2.2.1 (hu_eq ▸ hu)
      · exact (hc_vars a₁ a₂ a₃).2.2.2.2.2 (hu_eq ▸ hu)
    have hren0 := congrArg (rename s1Collapse4) hG_8
    rw [hG_s1] at hren0
    simp only [map_add, map_mul, rename_X,
      show s1Collapse4 w12Sub = w12Sub by decide,
      show s1Collapse4 w13Sub = w12Sub by decide,
      show s1Collapse4 w23Sub = w12Sub by decide,
      show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
      show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide,
      show s1Collapse4 (w3Sub 3) = w3Sub 3 by decide] at hren0
    -- Evaluate at `update (update (update g (w3Sub 1) t₁) (w3Sub 2) t₂) (w3Sub 3) t₃` with `t_k ∈ {0, 1}`!
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (X w12Sub : MvPolynomial NonTop4 K))
      (X_ne_zero w12Sub) fun g hg ↦ ?_
    rw [eval_X] at hg
    let f (t₁ t₂ t₃ : K) : NonTop4 → K :=
      update (update (update g (w3Sub 1) t₁) (w3Sub 2) t₂) (w3Sub 3) t₃
    have hcf (a₁ a₂ a₃ : Bool) (t₁ t₂ t₃ : K) :
        eval (f t₁ t₂ t₃) (rename s1Collapse4 (c a₁ a₂ a₃)) = eval g (rename s1Collapse4 (c a₁ a₂ a₃)) := by
      refine eval_congr_vars fun u hu ↦ ?_
      have h1 : u ≠ w3Sub 1 := fun he ↦ hnot_y a₁ a₂ a₃ 1 (Or.inl rfl) (he ▸ hu)
      have h2 : u ≠ w3Sub 2 := fun he ↦ hnot_y a₁ a₂ a₃ 2 (Or.inr (Or.inl rfl)) (he ▸ hu)
      have h3 : u ≠ w3Sub 3 := fun he ↦ hnot_y a₁ a₂ a₃ 3 (Or.inr (Or.inr rfl)) (he ▸ hu)
      simp [f, h1, h2, h3, update_of_ne]
    have hev_f (t₁ t₂ t₃ : K) :
        eval g (rename s1Collapse4 (c false false false)) +
        g w12Sub * t₃ * eval g (rename s1Collapse4 (c false false true)) +
        g w12Sub * t₂ * (eval g (rename s1Collapse4 (c false true false)) +
          g w12Sub * t₃ * eval g (rename s1Collapse4 (c false true true))) +
        g w12Sub * t₁ * (eval g (rename s1Collapse4 (c true false false)) +
          g w12Sub * t₃ * eval g (rename s1Collapse4 (c true false true)) +
          g w12Sub * t₂ * (eval g (rename s1Collapse4 (c true true false)) +
            g w12Sub * t₃ * eval g (rename s1Collapse4 (c true true true)))) = 0 := by
      have h0 := congrArg (MvPolynomial.eval (f t₁ t₂ t₃)) hren0
      simp only [map_zero, map_add, map_mul, eval_X, hcf] at h0
      have hfw : f t₁ t₂ t₃ w12Sub = g w12Sub := by
        simp [f, update_of_ne (by decide : w12Sub ≠ w3Sub 3), update_of_ne (by decide : w12Sub ≠ w3Sub 2),
          update_of_ne (by decide : w12Sub ≠ w3Sub 1)]
      have hfy1 : f t₁ t₂ t₃ (w3Sub 1) = t₁ := by
        simp [f, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]
      have hfy2 : f t₁ t₂ t₃ (w3Sub 2) = t₂ := by
        simp [f, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
      have hfy3 : f t₁ t₂ t₃ (w3Sub 3) = t₃ := by simp [f]
      rw [hfw, hfy1, hfy2, hfy3] at h0; exact h0.symm
    have e000 := hev_f 0 0 0; have e001 := hev_f 0 0 1; have e010 := hev_f 0 1 0; have e011 := hev_f 0 1 1
    have e100 := hev_f 1 0 0; have e101 := hev_f 1 0 1; have e110 := hev_f 1 1 0; have e111 := hev_f 1 1 1
    cases b₁ <;> cases b₂ <;> cases b₃
    · linear_combination e000
    · exact (mul_eq_zero.mp (show g w12Sub * eval g (rename s1Collapse4 (c false false true)) = 0 by
        linear_combination e001 - e000)).resolve_left hg
    · exact (mul_eq_zero.mp (show g w12Sub * eval g (rename s1Collapse4 (c false true false)) = 0 by
        linear_combination e010 - e000)).resolve_left hg
    · exact (mul_eq_zero.mp (show (g w12Sub) ^ 2 * eval g (rename s1Collapse4 (c false true true)) = 0 by
        linear_combination e011 - e010 - e001 + e000)).resolve_left (pow_ne_zero 2 hg)
    · exact (mul_eq_zero.mp (show g w12Sub * eval g (rename s1Collapse4 (c true false false)) = 0 by
        linear_combination e100 - e000)).resolve_left hg
    · exact (mul_eq_zero.mp (show (g w12Sub) ^ 2 * eval g (rename s1Collapse4 (c true false true)) = 0 by
        linear_combination e101 - e100 - e001 + e000)).resolve_left (pow_ne_zero 2 hg)
    · exact (mul_eq_zero.mp (show (g w12Sub) ^ 2 * eval g (rename s1Collapse4 (c true true false)) = 0 by
        linear_combination e110 - e100 - e010 + e000)).resolve_left (pow_ne_zero 2 hg)
    · exact (mul_eq_zero.mp (show (g w12Sub) ^ 3 * eval g (rename s1Collapse4 (c true true true)) = 0 by
        linear_combination e111 - e110 - e101 - e011 + e100 + e010 + e001 - e000)).resolve_left (pow_ne_zero 3 hg)
  -- Since `c b₁ b₂ b₃` contains none of `w12Sub, w13Sub, w23Sub`, `s1Collapse4 = tripleCollapse` on its vars!
  have hc_T0_zero (b₁ b₂ b₃ : Bool) : rename tripleCollapse (c b₁ b₂ b₃) = 0 := by
    rw [← hc_s1_zero b₁ b₂ b₃]
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_rename, eval_rename]
    have hagree : ∀ u ∈ (c b₁ b₂ b₃).vars, g (tripleCollapse u) = g (s1Collapse4 u) := fun u hu ↦ by
      have hne12 : u ≠ w12Sub := fun he ↦ (hc_vars b₁ b₂ b₃).2.2.2.2.1 (he ▸ hu)
      have hne13 : u ≠ w13Sub := fun he ↦ (hc_vars b₁ b₂ b₃).2.2.1 (he ▸ hu)
      have hne23 : u ≠ w23Sub := fun he ↦ (hc_vars b₁ b₂ b₃).1 (he ▸ hu)
      exact congrArg g ((by decide : ∀ u : NonTop4, u ≠ w12Sub → u ≠ w13Sub → u ≠ w23Sub →
        tripleCollapse u = s1Collapse4 u) u hne12 hne13 hne23)
    rw [eval_congr_vars (a := g ∘ tripleCollapse) (b := g ∘ s1Collapse4) hagree, sub_self]
  have hG_T0 : rename tripleCollapse G = 0 := by
    have h1 := congrArg (rename tripleCollapse) hG_8
    simp only [map_add, map_mul, hc_T0_zero, mul_zero, add_zero] at h1; exact h1
  -- Contradicts `tripleAlive_y0 h` (`rename tripleCollapse (wronskianSub P (w3Sub 0)) ≠ 0`)!
  apply tripleAlive_y0 h
  have hWy0 : wronskianSub P (w3Sub 0) = A₁ * G := by
    rw [wronskianSub, hA_eq, hB_eq, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars hA₁_y0, pderiv_eq_zero_of_notMem_vars hG_y0]; simp
  rw [hWy0, map_mul, hG_T0, mul_zero]

/-- **Complete pure-kernel kill of Branch `(II'a)` (`c' ∈ (K \ {0}) ∪ {∞}`)** over every infinite
field `K` of arbitrary characteristic. -/
theorem not_branchIIa_const [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hIIa : (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) ∨
      (evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
        ∃ c' : K, c' ≠ 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P)))) :
    False := by
  rcases hIIa with ⟨hA0, hGne⟩ | ⟨hA0_ne, c', hc', hB0⟩
  · exact branchIIa_pairing_kill h hBs1 hA0 (branchIIa_B1_eq_zero h hAs1 hBs1 hA0 hGne)
  · -- Reduce `c' ∈ K \ {0}` to `c' = ∞` via `Q := diagMobius c' P`!
    let Q := diagMobius c' P
    have hQ : AllDegCandidate Q := allDegCandidate_diagMobius hc' h
    have hMA := h.multiAffine
    have hQBs1 : rename s1Collapse4 (topBSub Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ v : NonTop4, (X v - C (1 : K)))
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
          intro h0
          have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
          simp at h1) fun g hg ↦ ?_
      rw [map_prod] at hg
      have hg1 : ∀ v : NonTop4, g v ≠ 1 := fun v h1 ↦ by
        have hv := (Finset.prod_ne_zero_iff.mp hg) v (Finset.mem_univ v)
        simp [h1] at hv
      dsimp only [Q]; rw [eval_rename]
      change eval (fun v ↦ g (s1Collapse4 v)) (topBSub (diagMobius c' P)) = 0
      rw [(eval_topABSub_diagMobius hc' hMA (fun v ↦ hg1 (s1Collapse4 v))).2]
      have hP0 := congrArg (MvPolynomial.eval (fun v : NonTop4 ↦ c' * g v / (g v - 1))) hBs1
      rw [map_zero, eval_rename] at hP0
      have hcomp : (fun v : NonTop4 ↦ c' * g (s1Collapse4 v) / (g (s1Collapse4 v) - 1)) =
          (fun v : NonTop4 ↦ c' * g v / (g v - 1)) ∘ s1Collapse4 := rfl
      rw [hcomp, hP0, mul_zero]
    have hQAs1 : rename s1Collapse4 (topASub Q) ≠ 0 := by
      intro h0
      have hHne : rename s1Collapse4 (topASub P) * ∏ v : NonTop4, (X v - C c') ≠ 0 :=
        mul_ne_zero hAs1 (Finset.prod_ne_zero_iff.mpr fun v _ h1 ↦ by
          have := congrArg (MvPolynomial.eval (fun _ ↦ c' + 1)) h1; simp at this)
      obtain ⟨f, hf⟩ : ∃ f : NonTop4 → K, eval f (rename s1Collapse4 (topASub P) * ∏ v : NonTop4, (X v - C c')) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hHne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
          one_ne_zero fun g _ ↦ hall g)
      rw [map_mul, map_prod] at hf
      have hfA : eval (f ∘ s1Collapse4) (topASub P) ≠ 0 := by simpa [eval_rename] using left_ne_zero_of_mul hf
      have hfc : ∀ v : NonTop4, f v ≠ c' := fun v h1 ↦ by
        have hv := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hf)) v (Finset.mem_univ v)
        simp [h1] at hv
      let g : NonTop4 → K := fun v ↦ f v / (f v - c')
      have hg1 : ∀ v : NonTop4, g v ≠ 1 := fun v h1 ↦ by
        have hfc' : f v - c' ≠ 0 := sub_ne_zero.mpr (hfc v)
        have h2 : f v = f v - c' := by dsimp only [g] at h1; exact (div_eq_one_iff_eq hfc').mp h1
        exact hc' (by linear_combination h2)
      have hphi : ∀ v : NonTop4, c' * g v / (g v - 1) = f v := fun v ↦ by
        have hfc' : f v - c' ≠ 0 := sub_ne_zero.mpr (hfc v)
        have hgv1 : g v - 1 ≠ 0 := sub_ne_zero.mpr (hg1 v)
        dsimp only [g]; field_simp [hfc', hgv1, hc']; ring
      have hev := congrArg (MvPolynomial.eval g) h0
      dsimp only [Q] at hev; rw [map_zero, eval_rename] at hev
      change eval (fun v ↦ g (s1Collapse4 v)) (topASub (diagMobius c' P)) = 0 at hev
      rw [(eval_topABSub_diagMobius hc' hMA (fun v ↦ hg1 (s1Collapse4 v))).1] at hev
      have hfn : (fun v : NonTop4 ↦ c' * g (s1Collapse4 v) / (g (s1Collapse4 v) - 1)) = f ∘ s1Collapse4 :=
        funext fun v ↦ hphi (s1Collapse4 v)
      have hPB0 : eval (f ∘ s1Collapse4) (topBSub P) = 0 := by
        simpa [eval_rename] using congrArg (MvPolynomial.eval f) hBs1
      rw [hfn, hPB0, add_zero] at hev
      have hprod_ne : (∏ v : NonTop4, (g (s1Collapse4 v) - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ sub_ne_zero.mpr (hg1 (s1Collapse4 v))
      exact mul_ne_zero hprod_ne (mul_ne_zero hc' hfA) hev
    have hQA0 : evalZeroVar (w3Sub 0) (topASub Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ v : NonTop4, (X v - C (1 : K)))
        (Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ by
          have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at this) fun g hg ↦ ?_
      rw [map_prod] at hg
      have hg1 : ∀ v : NonTop4, g v ≠ 1 := fun v h1 ↦ by
        have hv := (Finset.prod_ne_zero_iff.mp hg) v (Finset.mem_univ v); simp [h1] at hv
      have hu1 : ∀ v : NonTop4, update g (w3Sub 0) 0 v ≠ 1 := fun v ↦ by
        by_cases hv : v = w3Sub 0
        · subst hv; simp
        · rw [update_of_ne hv]; exact hg1 v
      dsimp only [Q]; rw [eval_evalZeroVar, (eval_topABSub_diagMobius hc' hMA hu1).1]
      have hfn : (fun v : NonTop4 ↦ c' * update g (w3Sub 0) 0 v / (update g (w3Sub 0) 0 v - 1)) =
          update (fun v ↦ c' * g v / (g v - 1)) (w3Sub 0) 0 := by
        funext v; by_cases hv : v = w3Sub 0
        · subst hv; simp
        · simp [hv, update_of_ne hv]
      rw [hfn]
      have hB0_ev := congrArg (MvPolynomial.eval (fun v : NonTop4 ↦ c' * g v / (g v - 1))) hB0
      simp only [eval_evalZeroVar, map_neg, map_mul, eval_C] at hB0_ev
      rw [hB0_ev]; ring
    have hQGne : evalZeroVar (w3Sub 0) (topBSub Q) ≠ 0 := by
      intro h0
      have hHne : evalZeroVar (w3Sub 0) (topASub P) * ∏ v : NonTop4, (X v - C c') ≠ 0 :=
        mul_ne_zero hA0_ne (Finset.prod_ne_zero_iff.mpr fun v _ h1 ↦ by
          have := congrArg (MvPolynomial.eval (fun _ ↦ c' + 1)) h1; simp at this)
      obtain ⟨f, hf⟩ : ∃ f : NonTop4 → K,
          eval f (evalZeroVar (w3Sub 0) (topASub P) * ∏ v : NonTop4, (X v - C c')) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hHne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
          one_ne_zero fun g _ ↦ hall g)
      rw [map_mul, map_prod] at hf
      have hfA : eval (update f (w3Sub 0) 0) (topASub P) ≠ 0 := by
        simpa [eval_evalZeroVar] using left_ne_zero_of_mul hf
      have hfc : ∀ v : NonTop4, f v ≠ c' := fun v h1 ↦ by
        have hv := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hf)) v (Finset.mem_univ v); simp [h1] at hv
      let g : NonTop4 → K := fun v ↦ f v / (f v - c')
      have hg1 : ∀ v : NonTop4, g v ≠ 1 := fun v h1 ↦ by
        have hfc' : f v - c' ≠ 0 := sub_ne_zero.mpr (hfc v)
        have h2 : f v = f v - c' := by dsimp only [g] at h1; exact (div_eq_one_iff_eq hfc').mp h1
        exact hc' (by linear_combination h2)
      have hu1 : ∀ v : NonTop4, update g (w3Sub 0) 0 v ≠ 1 := fun v ↦ by
        by_cases hv : v = w3Sub 0
        · subst hv; simp
        · rw [update_of_ne hv]; exact hg1 v
      have hphi : ∀ v : NonTop4, c' * g v / (g v - 1) = f v := fun v ↦ by
        have hfc' : f v - c' ≠ 0 := sub_ne_zero.mpr (hfc v)
        have hgv1 : g v - 1 ≠ 0 := sub_ne_zero.mpr (hg1 v)
        dsimp only [g]; field_simp [hfc', hgv1, hc']; ring
      have hev := congrArg (MvPolynomial.eval g) h0
      dsimp only [Q] at hev; rw [map_zero, eval_evalZeroVar, (eval_topABSub_diagMobius hc' hMA hu1).2] at hev
      have hfn : (fun v : NonTop4 ↦ c' * update g (w3Sub 0) 0 v / (update g (w3Sub 0) 0 v - 1)) =
          update f (w3Sub 0) 0 := by
        funext v; by_cases hv : v = w3Sub 0
        · subst hv; simp
        · simp [hv, update_of_ne hv, hphi v]
      have hB0_ev := congrArg (MvPolynomial.eval f) hB0
      simp only [eval_evalZeroVar, map_neg, map_mul, eval_C] at hB0_ev
      rw [hfn, hB0_ev] at hev
      have hprod_ne : (∏ v : NonTop4, (update g (w3Sub 0) 0 v - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ sub_ne_zero.mpr (hu1 v)
      exact mul_ne_zero (neg_ne_zero.mpr hprod_ne) (neg_ne_zero.mpr (mul_ne_zero hc' hfA)) hev
    exact branchIIa_pairing_kill hQ hQBs1 hQA0 (branchIIa_B1_eq_zero hQ hQAs1 hQBs1 hQA0 hQGne)

end BranchIIaKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf



