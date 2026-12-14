module

public import IntegrableSystems.BHCC.GlobalO1Branch2.Branch2DualityAllDeg
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# All-Degree 1-Step Shifted-Product Jet Engine (`OneStepJetAllDeg.lean`, `d ≤ 16`)

This module establishes the **arbitrary-degree (`d ≤ 16`) order-`ε²` and order-`ε³` jet theory**
for the unified 1-step shifted-product branch (`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0 ∧
clearedA1 P = 0 ∧ clearedB1 P = 0`, covering both **World I** `W₀ ≠ 0` and **World II-B / S2**
`W₀ = 0`):

1. **All-Degree Linear Upper-Slope Forms (`ZFormK`, `LFormK`) & Exact Combinatorial Entries:**
   - `coeff_LFormK_sub_singInit`: for every `k : Fin 4` and `m : Fin 5`,
     `(LFormK g h k.castSucc - LFormK g h k.succ).coeff (Finsupp.single (singInit m) 1) =
       (if m = k.castSucc then 1 else if m = k.succ then -1 else 0) * (h bot4V - g (singV k) * h (lagW3 k))`;
   - `coeff_LFormK_wStarInit`: for every `a : Fin 5` and `q : Fin 4` with `b = a.succAbove q`
     and `b.succAbove q' = a`,
     `(LFormK g h a).coeff (Finsupp.single (wStarInit a b) 1) = -g (lagW3 q') * h (lagW3 q)`;
   - `at_most_one_defect_of_rank_le_one`: if every pair `(L_i, L_l)` is linearly dependent
     (`rank ≤ 1`), then AT MOST ONE `k : Fin 4` satisfies `h bot4V - g (singV k) * h (lagW3 k) ≠ 0`!
2. **All-Order Power-Series Cross Identity (`allDeg_oneStep_series_cross_eq`):**
   For ANY multiaffine `Consistent5 (polyFn P)` of arbitrary degree `d ≤ 16` over `[Infinite K]`,
   at every `x : Fin 4 → K` with `α(midTriple x) ≠ 0` and `A(x) ≠ 0` and every perturbation
   `u : Cube.InitialData 4 K`, the cleared upper-face power series satisfy the exact identity
   `sB_up i * sA_up l = sB_up l * sA_up i` in `PowerSeries K` to ALL orders `ε^n`!
3. **All-Degree Order-`ε²` Cross Identity & Rank Dichotomy (`allDeg_oneStep_order2_cross_eq`,
   `allDeg_oneStep_rank_dichotomy`):**
   Under `clearedA1 P = 0 ∧ clearedB1 P = 0`:
   - `LFormK g h0 i * LFormK g h1 l = LFormK g h0 l * LFormK g h1 i` for all `i, l : Fin 5`;
   - **Rank ≥ 2:** there exists a unique `c : K` such that `LFormK g (fun v ↦ eval (oneStepProfY P x c) (pderiv v P)) i = 0`
     for ALL `i : Fin 5`, AND the exact order-`ε³` quadratic cross identity
     `Q2_i * L_l = Q2_l * L_i` holds for all `i, l : Fin 5`!
   - **Rank ≤ 1:** all five `L_i` are pairwise proportional AND at most one `k : Fin 4` has
     `h1 bot4V - g (singV k) * h1 (lagW3 k) ≠ 0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Field-`K` Linear Upper-Slope Forms & Exact Weight-1 / Weight-3 Coefficients -/

section OneStepLinearForms

variable {K : Type*} [Field K]

private theorem weight_insertNth_false' (j : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth j false v : Vertex 5) = weight v := by
  revert j v; decide

private theorem weight_insertNth_true' (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
  revert i v; decide

private theorem weight_insertNth_true_lagW3' (i : Fin 5) (q : Fin 4) :
    weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by
  revert i q; decide

private theorem missCoord_insertNth_true_lagW3' (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by
  revert i q; decide

private theorem singV_ne_top4V (q : Fin 4) : singV q ≠ top4V := by
  revert q; decide

private theorem lagW3_ne_top4V' (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem exists_m_of_ne_fin4 {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) :
    ∃ m : Fin 5, (m = k₁.castSucc ∨ m = k₁.succ) ∧ m ≠ k₂.castSucc ∧ m ≠ k₂.succ := by
  revert k₁ k₂ hk; decide

private theorem succ_ne_castSucc_fin4 (k : Fin 4) : k.succ ≠ k.castSucc := by
  revert k; decide

private theorem coePS_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∑ i ∈ s, f i : Polynomial K) : PowerSeries K) = ∑ i ∈ s, (f i : PowerSeries K) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private theorem coePS_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∏ i ∈ s, f i : Polynomial K) : PowerSeries K) = ∏ i ∈ s, (f i : PowerSeries K) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

private theorem coePS_pow (p : Polynomial K) (n : ℕ) :
    ((p ^ n : Polynomial K) : PowerSeries K) = (p : PowerSeries K) ^ n :=
  map_pow Polynomial.coeToPowerSeries.ringHom p n

private theorem pderiv_degreeOf_le (v w : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    (pderiv v P).degreeOf w ≤ P.degreeOf w := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm : m + Finsupp.single v 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle := monomial_le_degreeOf w hpm
  have hmw : m w ≤ (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w := by
    rw [Finsupp.add_apply]; omega
  exact hmw.trans hle

private def killTop4 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  eval₂ C (update X top4V 0) P

private theorem degreeOf_killTop4_self (P : MvPolynomial (Vertex 4) K) :
    (killTop4 P).degreeOf top4V = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold killTop4
  rw [P.as_sum, eval₂_sum]
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hpos
  have hm_ne := mem_support_iff.mp hm
  rw [coeff_sum] at hm_ne
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
  rw [eval₂_monomial] at hs
  by_cases hst : s top4V = 0
  · have hprod_eq : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v) ^ e) =
        monomial s 1 := by
      rw [Finsupp.prod, monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ top4V := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hv hst
      rw [update_of_ne hvt]
    rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial] at hs
    split_ifs at hs with hsm
    · subst hsm; omega
    · exact hs rfl
  · have hmem : top4V ∈ s.support := Finsupp.mem_support_iff.mpr hst
    have hprod0 : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hmem (by rw [update_self, zero_pow hst])
    rw [hprod0, mul_zero, AddMonoidAlgebra.coeff_zero] at hs
    exact hs rfl

private theorem eq_killTop4_add_X_mul_pderiv [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    P = killTop4 P + X top4V * pderiv top4V P := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [map_add, map_mul, eval_X]
  have hkill : MvPolynomial.eval f (killTop4 P) = MvPolynomial.eval (update f top4V 0) P := by
    unfold killTop4
    rw [eval_eval₂]
    have h1 : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
    have h2 : (fun v ↦ MvPolynomial.eval f (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v)) =
        update f top4V 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv]
    rw [h1, h2]; rfl
  rw [hkill]
  have hlin := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
  rw [update_eq_self] at hlin
  linear_combination hlin

/-- Weight-1 initial vertex `e_m` (`m : Fin 5`) of the 5-cube. -/
def singInitK (m : Fin 5) : Cube.InitialVertex 4 :=
  ⟨fun r ↦ decide (r = m), by revert m; decide⟩

/-- Weight-3 initial vertex `wStar a b` (`a ≠ b`) of the 5-cube (bits `a, b` false, others true). -/
def wStarInitK (a b : Fin 5) (hab : a ≠ b) : Cube.InitialVertex 4 :=
  ⟨fun r ↦ decide (r ≠ a ∧ r ≠ b), by revert a b hab; decide⟩

/-- Layered upper profile `(x₁, x₂, x₃, x4Val P x, c)` on `Vertex 4` with arbitrary top level `c`. -/
def oneStepProfY (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : K) : Vertex 4 → K :=
  fun v ↦ (![x 1, x 2, x 3, x4Val P x, c] : Fin 5 → K) (weightFin5 v)

theorem oneStepProfY_update_top (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c c' : K) :
    update (oneStepProfY P x c) top4V c' = oneStepProfY P x c' := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [oneStepProfY, weightFin5_top4V]
  · rw [update_of_ne hv]
    have hne4 : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
    simp only [oneStepProfY]
    generalize weightFin5 v = k at hne4
    fin_cases k <;> first | rfl | exact absurd rfl hne4

theorem eval_pderiv_top4V_oneStepProfY {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (c : K) :
    eval (oneStepProfY P x c) (pderiv top4V P) = eval (shift4Val P x) (allDegA P) := by
  have h1 := eval_pderiv_top4V_layer_allDeg hMA ![x 1, x 2, x 3, x4Val P x, c]
  have heq : (fun v : Vertex 4 ↦ (![x 1, x 2, x 3, x4Val P x, c] : Fin 5 → K) (weightFin5 v)) =
      oneStepProfY P x c := rfl
  rw [heq] at h1
  rw [h1]
  exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)

theorem eval_oneStepProfY_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (c : K) :
    eval (oneStepProfY P x c) P =
      eval (shift4Val P x) (allDegA P) * c + eval (shift4Val P x) (allDegB P) := by
  have h1 : eval (oneStepProfY P x c) P =
      eval ![x 1, x 2, x 3, x4Val P x, c] (layerPoly P) := by
    rw [eval_layerPoly]; rfl
  rw [h1, layerPoly_eq_allDegA_B hMA]
  have hinit : ((![x 1, x 2, x 3, x4Val P x, c] : Fin 5 → K) ∘ Fin.castSucc) = shift4Val P x := by
    funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, eval_rename, eval_X, hinit]
  rfl

/-- Lower-face first-order perturbation linear form `ZFormK g j ∈ K[InitialVertex 4]`. -/
def ZFormK (g : Vertex 4 → K) (j : Fin 5) : MvPolynomial (Cube.InitialVertex 4) K :=
  -∑ v : Vertex 4, if hv : v ≠ top4V then
    C (g v) * X ⟨Fin.insertNth j false v, by
      have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
      rw [weight_insertNth_false']; exact hlt⟩
  else 0

/-- Upper-face first-order perturbation linear form `LFormK g h i ∈ K[InitialVertex 4]`. -/
def LFormK (g h : Vertex 4 → K) (i : Fin 5) : MvPolynomial (Cube.InitialVertex 4) K :=
  (∑ v : Vertex 4, if hv : weight v ≤ 2 then
    C (h v) * X ⟨Fin.insertNth i true v, by
      rw [weight_insertNth_true']; omega⟩
  else 0) +
  ∑ q : Fin 4, C (h (lagW3 q)) * ZFormK g (i.succAbove q)

/-- Explicit evaluation of `ZFormK g j`. -/
theorem eval_ZFormK (g : Vertex 4 → K) (j : Fin 5) (u : Cube.InitialData 4 K) :
    eval u (ZFormK g j) =
      -∑ v : Vertex 4, if hv : v ≠ top4V then
        g v * u ⟨Fin.insertNth j false v, by
          have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
          rw [weight_insertNth_false']; exact hlt⟩
      else 0 := by
  unfold ZFormK
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Explicit evaluation of `LFormK g h i`. -/
theorem eval_LFormK (g h : Vertex 4 → K) (i : Fin 5) (u : Cube.InitialData 4 K) :
    eval u (LFormK g h i) =
      (∑ v : Vertex 4, if hv : weight v ≤ 2 then
        h v * u ⟨Fin.insertNth i true v, by
          rw [weight_insertNth_true']; omega⟩
      else 0) +
      ∑ q : Fin 4, h (lagW3 q) * eval u (ZFormK g (i.succAbove q)) := by
  unfold LFormK
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun q _ ↦ by simp

theorem LFormK_add (g h₁ h₂ : Vertex 4 → K) (i : Fin 5) :
    LFormK g (fun v ↦ h₁ v + h₂ v) i = LFormK g h₁ i + LFormK g h₂ i := by
  unfold LFormK
  have h1 : (∑ v : Vertex 4, if hv : weight v ≤ 2 then
        C (h₁ v + h₂ v) * X ⟨Fin.insertNth i true v, by rw [weight_insertNth_true']; omega⟩
      else (0 : MvPolynomial (Cube.InitialVertex 4) K)) =
      (∑ v : Vertex 4, if hv : weight v ≤ 2 then
        C (h₁ v) * X ⟨Fin.insertNth i true v, by rw [weight_insertNth_true']; omega⟩ else 0) +
      (∑ v : Vertex 4, if hv : weight v ≤ 2 then
        C (h₂ v) * X ⟨Fin.insertNth i true v, by rw [weight_insertNth_true']; omega⟩ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [map_add, add_mul]
    · simp
  have h2 : (∑ q : Fin 4, C (h₁ (lagW3 q) + h₂ (lagW3 q)) * ZFormK g (i.succAbove q)) =
      (∑ q : Fin 4, C (h₁ (lagW3 q)) * ZFormK g (i.succAbove q)) +
      (∑ q : Fin 4, C (h₂ (lagW3 q)) * ZFormK g (i.succAbove q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [map_add, add_mul]
  rw [h1, h2]; ring

theorem LFormK_smul (g h : Vertex 4 → K) (c : K) (i : Fin 5) :
    LFormK g (fun v ↦ c * h v) i = C c * LFormK g h i := by
  unfold LFormK
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [map_mul, mul_assoc]
    · simp
  · refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, mul_assoc]

theorem LFormK_congr (g h₁ h₂ : Vertex 4 → K) (i : Fin 5)
    (heq : ∀ v : Vertex 4, v ≠ top4V → h₁ v = h₂ v) :
    LFormK g h₁ i = LFormK g h₂ i := by
  unfold LFormK
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hle
    · have hvt : v ≠ top4V := by
        intro ht; subst ht; have : weight (top4V : Vertex 4) = 4 := by decide
        omega
      rw [heq v hvt]
    · rfl
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [heq (lagW3 q) (lagW3_ne_top4V' q)]

theorem LFormK_sub (g h₁ h₂ : Vertex 4 → K) (i : Fin 5) :
    LFormK g (fun v ↦ h₁ v - h₂ v) i = LFormK g h₁ i - LFormK g h₂ i := by
  have hsub : (fun v ↦ h₁ v - h₂ v) = fun v ↦ h₁ v + (-1) * h₂ v := by funext v; ring
  rw [hsub, LFormK_add, LFormK_smul]; simp [sub_eq_add_neg]

/-- Predicate for a homogeneous linear form in `MvPolynomial (Cube.InitialVertex 4) K`. -/
def IsLinearInitForm (p : MvPolynomial (Cube.InitialVertex 4) K) : Prop :=
  ∃ c : Cube.InitialVertex 4 → K, p = ∑ M, C (c M) * X M

theorem IsLinearInitForm.add {p q : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) (hq : IsLinearInitForm q) : IsLinearInitForm (p + q) := by
  obtain ⟨cp, rfl⟩ := hp; obtain ⟨cq, rfl⟩ := hq
  refine ⟨fun M ↦ cp M + cq M, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [map_add, add_mul]

theorem IsLinearInitForm.neg {p : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) : IsLinearInitForm (-p) := by
  obtain ⟨cp, rfl⟩ := hp
  refine ⟨fun M ↦ -cp M, ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [map_neg, neg_mul]

theorem IsLinearInitForm.sub {p q : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) (hq : IsLinearInitForm q) : IsLinearInitForm (p - q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem IsLinearInitForm.C_mul {p : MvPolynomial (Cube.InitialVertex 4) K} (c : K)
    (hp : IsLinearInitForm p) : IsLinearInitForm (C c * p) := by
  obtain ⟨cp, rfl⟩ := hp
  refine ⟨fun M ↦ c * cp M, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]

theorem isLinearInitForm_C_mul_X (c : K) (M : Cube.InitialVertex 4) :
    IsLinearInitForm (C c * X M) := by
  classical
  refine ⟨fun N ↦ if N = M then c else 0, ?_⟩
  rw [Finset.sum_eq_single M]
  · simp
  · intro N _ hNM; simp [hNM]
  · intro h; exact absurd (Finset.mem_univ M) h

theorem isLinearInitForm_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Cube.InitialVertex 4) K) (hf : ∀ i ∈ s, IsLinearInitForm (f i)) :
    IsLinearInitForm (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem ZFormK_isLinear (g : Vertex 4 → K) (j : Fin 5) : IsLinearInitForm (ZFormK g j) := by
  unfold ZFormK
  refine (isLinearInitForm_sum _ _ fun v _ ↦ ?_).neg
  split_ifs
  · exact isLinearInitForm_C_mul_X _ _
  · exact ⟨fun _ ↦ 0, by simp⟩

theorem LFormK_isLinear (g h : Vertex 4 → K) (i : Fin 5) : IsLinearInitForm (LFormK g h i) := by
  unfold LFormK
  refine (isLinearInitForm_sum _ _ fun v _ ↦ ?_).add
    (isLinearInitForm_sum _ _ fun q _ ↦ (ZFormK_isLinear g _).C_mul _)
  split_ifs
  · exact isLinearInitForm_C_mul_X _ _
  · exact ⟨fun _ ↦ 0, by simp⟩

theorem IsLinearInitForm.eq_sum_single {p : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) :
    p = ∑ M : Cube.InitialVertex 4, C (p.coeff (Finsupp.single M 1)) * X M := by
  classical
  obtain ⟨c, rfl⟩ := hp
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  rw [coeff_sum, Finset.sum_eq_single M]
  · simp
  · intro N _ hNM
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
      have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
      rw [Finsupp.single_eq_of_ne (Ne.symm hNM), Finsupp.single_eq_same] at h1
      exact zero_ne_one h1
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ M) hm

theorem IsLinearInitForm.coeff_eq_eval_single {p : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) (M : Cube.InitialVertex 4) :
    p.coeff (Finsupp.single M 1) = eval (Pi.single M 1) p := by
  classical
  conv_rhs => rw [hp.eq_sum_single]
  rw [map_sum, Finset.sum_eq_single M]
  · simp
  · intro N _ hNM; simp [Pi.single_eq_of_ne hNM]
  · intro hm; exact absurd (Finset.mem_univ M) hm

theorem IsLinearInitForm.coeff_mul_single_two {p q : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) (hq : IsLinearInitForm q) (u : Cube.InitialVertex 4) :
    (p * q).coeff (Finsupp.single u 2) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1) := by
  classical
  conv_lhs => rw [hp.eq_sum_single, hq.eq_sum_single, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; simp only [coeff_sum]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single u]
    · have hmon : (C (p.coeff (Finsupp.single u 1)) * X u) *
          (C (q.coeff (Finsupp.single u 1)) * X u : MvPolynomial (Cube.InitialVertex 4) K) =
          monomial (Finsupp.single u 2)
            (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1)) := by
        rw [show (C (p.coeff (Finsupp.single u 1)) * X u) *
              (C (q.coeff (Finsupp.single u 1)) * X u : MvPolynomial (Cube.InitialVertex 4) K) =
              C (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1)) * (X u * X u) by
            rw [map_mul]; ring,
          X, monomial_mul_monomial, mul_one, ← Finsupp.single_add, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]; simp
    · intro w _ hwu
      have hmon : (C (p.coeff (Finsupp.single u 1)) * X u) *
          (C (q.coeff (Finsupp.single w 1)) * X w : MvPolynomial (Cube.InitialVertex 4) K) =
          monomial (Finsupp.single u 1 + Finsupp.single w 1)
            (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single w 1)) := by
        rw [show (C (p.coeff (Finsupp.single u 1)) * X u) *
              (C (q.coeff (Finsupp.single w 1)) * X w : MvPolynomial (Cube.InitialVertex 4) K) =
              C (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single w 1)) * (X u * X w) by
            rw [map_mul]; ring,
          X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
      have hne : Finsupp.single u (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single u 2 := fun h ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f w) h
        simp [Ne.symm hwu] at h1
      simp [hne]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · intro v _ hvu
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hmon : (C (p.coeff (Finsupp.single v 1)) * X v) *
        (C (q.coeff (Finsupp.single w 1)) * X w : MvPolynomial (Cube.InitialVertex 4) K) =
        monomial (Finsupp.single v 1 + Finsupp.single w 1)
          (p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single w 1)) := by
      rw [show (C (p.coeff (Finsupp.single v 1)) * X v) *
            (C (q.coeff (Finsupp.single w 1)) * X w : MvPolynomial (Cube.InitialVertex 4) K) =
            C (p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single w 1)) * (X v * X w) by
          rw [map_mul]; ring,
        X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    have hne : Finsupp.single v (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single u 2 := fun h ↦ by
      have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f v) h
      simp [hvu] at h1
    simp [hne]
  · intro hu; exact absurd (Finset.mem_univ u) hu

theorem IsLinearInitForm.coeff_mul_single_add {p q : MvPolynomial (Cube.InitialVertex 4) K}
    (hp : IsLinearInitForm p) (hq : IsLinearInitForm q)
    {u v : Cube.InitialVertex 4} (huv : u ≠ v) :
    (p * q).coeff (Finsupp.single u 1 + Finsupp.single v 1) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single v 1) +
      p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single u 1) := by
  classical
  conv_lhs => rw [hp.eq_sum_single, hq.eq_sum_single, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; simp only [coeff_sum]
  have hterm (a b : Cube.InitialVertex 4) :
      ((C (p.coeff (Finsupp.single a 1)) * X a) *
        (C (q.coeff (Finsupp.single b 1)) * X b : MvPolynomial (Cube.InitialVertex 4) K)).coeff
          (Finsupp.single u 1 + Finsupp.single v 1) =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then
        p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)
      else 0 := by
    have hmon : (C (p.coeff (Finsupp.single a 1)) * X a) *
        (C (q.coeff (Finsupp.single b 1)) * X b : MvPolynomial (Cube.InitialVertex 4) K) =
        monomial (Finsupp.single a 1 + Finsupp.single b 1)
          (p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)) := by
      rw [show (C (p.coeff (Finsupp.single a 1)) * X a) *
            (C (q.coeff (Finsupp.single b 1)) * X b : MvPolynomial (Cube.InitialVertex 4) K) =
            C (p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)) * (X a * X b) by
          rw [map_mul]; ring,
        X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    have hiff : Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
        Finsupp.single u 1 + Finsupp.single v 1 ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      constructor
      · intro heq
        have ha := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f a) heq
        by_cases hau : a = u
        · subst hau; left; refine ⟨rfl, ?_⟩
          have hv := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f v) heq
          by_contra hbv; simp [huv, hbv] at hv
        · by_cases hav : a = v
          · subst hav; right; refine ⟨rfl, ?_⟩
            have hu' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f u) heq
            by_contra hbu; simp [Ne.symm huv, hbu] at hu'
          · simp [hau, hav] at ha
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    by_cases hcond : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
  have h1 : ∑ b : Cube.InitialVertex 4,
      (if (u = u ∧ b = v) ∨ (u = v ∧ b = u) then
        p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single b 1) else 0) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single v 1) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hbv; simp [hbv, huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have h2 : ∑ b : Cube.InitialVertex 4,
      (if (v = u ∧ b = v) ∨ (v = v ∧ b = u) then
        p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single b 1) else 0) =
      p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single u 1) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hbu; simp [hbu, Ne.symm huv]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have h3 : ∑ a ∈ (Finset.univ.erase u).erase v, ∑ b : Cube.InitialVertex 4,
      (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then
        p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hav : a ≠ v := Finset.ne_of_mem_erase ha
    have hau : a ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    simp [hau, hav]
  rw [h1, h2, h3, add_zero]

/-- Elementary rank-1 dichotomy for linear forms satisfying `L₁ * M₂ = L₂ * M₁` with `L₁ ≠ 0`. -/
theorem linearInit_cross_eq_cases {L₁ L₂ M₁ M₂ : MvPolynomial (Cube.InitialVertex 4) K}
    (hL₁ : IsLinearInitForm L₁) (hL₂ : IsLinearInitForm L₂)
    (hM₁ : IsLinearInitForm M₁) (hM₂ : IsLinearInitForm M₂)
    (hne : L₁ ≠ 0) (hcross : L₁ * M₂ = L₂ * M₁) :
    (∃ t : K, M₁ = C t * L₁ ∧ M₂ = C t * L₂) ∨
    (∃ s : K, L₂ = C s * L₁ ∧ M₂ = C s * M₁) := by
  have hex : ∃ u₀ : Cube.InitialVertex 4, L₁.coeff (Finsupp.single u₀ 1) ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    rw [hL₁.eq_sum_single]; exact Finset.sum_eq_zero fun M _ ↦ by simp [hall M]
  obtain ⟨u₀, hu₀⟩ := hex
  set a₀ := L₁.coeff (Finsupp.single u₀ 1)
  set b₀ := L₂.coeff (Finsupp.single u₀ 1)
  set c₀ := M₁.coeff (Finsupp.single u₀ 1)
  set d₀ := M₂.coeff (Finsupp.single u₀ 1)
  set t : K := c₀ / a₀
  set s : K := b₀ / a₀
  set L₂' := L₂ - C s * L₁
  set M₁' := M₁ - C t * L₁
  set M₂'' := M₂ - C t * L₂ - C s * M₁'
  have hL₂' : IsLinearInitForm L₂' := hL₂.sub (hL₁.C_mul s)
  have hM₁' : IsLinearInitForm M₁' := hM₁.sub (hL₁.C_mul t)
  have hM₂'' : IsLinearInitForm M₂'' := (hM₂.sub (hL₂.C_mul t)).sub (hM₁'.C_mul s)
  have hrel : L₁ * M₂'' = L₂' * M₁' := by dsimp only [L₂', M₁', M₂'']; linear_combination hcross
  have hL₂'_u0 : L₂'.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [L₂', coeff_sub, coeff_C_mul, s]; field_simp [hu₀]; ring
  have hM₁'_u0 : M₁'.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [M₁', coeff_sub, coeff_C_mul, t]; field_simp [hu₀]; ring
  have hsq : a₀ * d₀ = b₀ * c₀ := by
    have h := congrArg (fun p : MvPolynomial (Cube.InitialVertex 4) K ↦ p.coeff (Finsupp.single u₀ 2)) hcross
    rwa [hL₁.coeff_mul_single_two hM₂ u₀, hL₂.coeff_mul_single_two hM₁ u₀] at h
  have hM₂''_u0 : M₂''.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [M₂'', coeff_sub, coeff_C_mul, hM₁'_u0, mul_zero, sub_zero, t]
    have h : a₀ * (d₀ - c₀ / a₀ * b₀) = 0 := by
      have hc : a₀ * (c₀ / a₀) = c₀ := mul_div_cancel₀ c₀ hu₀
      linear_combination hsq - b₀ * hc
    exact (mul_eq_zero.mp h).resolve_left hu₀
  have hM₂''_zero : M₂'' = 0 := by
    rw [hM₂''.eq_sum_single]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv : M₂''.coeff (Finsupp.single v 1) = 0 := by
      by_cases hvu : v = u₀
      · subst hvu; exact hM₂''_u0
      · have h := congrArg (fun p : MvPolynomial (Cube.InitialVertex 4) K ↦
            p.coeff (Finsupp.single u₀ 1 + Finsupp.single v 1)) hrel
        rw [hL₁.coeff_mul_single_add hM₂'' (Ne.symm hvu),
            hL₂'.coeff_mul_single_add hM₁' (Ne.symm hvu),
            hM₂''_u0, hL₂'_u0, hM₁'_u0] at h
        simp only [mul_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀
    simp [hv]
  have hprod0 : L₂' * M₁' = 0 := by rw [← hrel, hM₂''_zero, mul_zero]
  rcases mul_eq_zero.mp hprod0 with hL20 | hM10
  · right
    refine ⟨s, sub_eq_zero.mp hL20, ?_⟩
    have hL2eq : L₂ = C s * L₁ := sub_eq_zero.mp hL20
    have hM2eq : M₂ - C t * L₂ - C s * (M₁ - C t * L₁) = 0 := hM₂''_zero
    linear_combination hM2eq + C t * hL2eq
  · left
    refine ⟨t, sub_eq_zero.mp hM10, ?_⟩
    have hM1eq : M₁ - C t * L₁ = 0 := hM10
    have hM2eq : M₂ - C t * L₂ - C s * (M₁ - C t * L₁) = 0 := hM₂''_zero
    linear_combination hM2eq + C s * hM1eq

/-! ### Exact Weight-1 Adjacent Difference & Weight-3 Single-Monomial Formulas -/

private theorem insertNth_true_eq_singInitK_iff (i m : Fin 5) (v : Vertex 4) :
    (Fin.insertNth i true v : Vertex 5) = (singInitK m).val ↔ i = m ∧ v = bot4V := by
  revert i m v; decide

private theorem insertNth_false_eq_singInitK_iff (j m : Fin 5) (v : Vertex 4) :
    (Fin.insertNth j false v : Vertex 5) = (singInitK m).val ↔
      ∃ q : Fin 4, j.succAbove q = m ∧ v = singV q := by
  revert j m v; decide

private theorem insertNth_true_ne_wStarInitK (a b : Fin 5) (hab : a ≠ b) (v : Vertex 4) :
    (Fin.insertNth a true v : Vertex 5) ≠ (wStarInitK a b hab).val := by
  revert a b hab v; decide

private theorem insertNth_false_eq_wStarInitK_iff (r a b : Fin 5) (hab : a ≠ b) (v : Vertex 4) :
    (Fin.insertNth r false v : Vertex 5) = (wStarInitK a b hab).val ↔
      (r = a ∧ ∃ q : Fin 4, r.succAbove q = b ∧ v = lagW3 q) ∨
      (r = b ∧ ∃ q : Fin 4, r.succAbove q = a ∧ v = lagW3 q) := by
  revert r a b hab v; decide

theorem eval_ZFormK_singInitK (g : Vertex 4 → K) (j m : Fin 5) :
    eval (Pi.single (singInitK m) 1) (ZFormK g j) =
      if h : j = m then 0
      else -g (singV (Fin.exists_succAbove_eq (Ne.symm h)).choose) := by
  classical
  rw [eval_ZFormK]
  by_cases hjm : j = m
  · rw [dite_eq_left hjm, neg_eq_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · have hne : ∀ hlt : weight (Fin.insertNth j false v : Vertex 5) < 4,
          (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) ≠ singInitK m := by
        intro hlt heq
        have hval := congrArg Subtype.val heq
        obtain ⟨q, hq, _⟩ := (insertNth_false_eq_singInitK_iff j m v).mp hval
        exact Fin.succAbove_ne j q (hq.trans hjm.symm)
      rw [Pi.single_eq_of_ne (hne _), mul_zero]
    · rfl
  · rw [dite_eq_right hjm]
    set q := (Fin.exists_succAbove_eq (Ne.symm hjm)).choose
    have hq : j.succAbove q = m := (Fin.exists_succAbove_eq (Ne.symm hjm)).choose_spec
    congr 1
    rw [Finset.sum_eq_single (singV q)]
    · have hnt : singV q ≠ top4V := singV_ne_top4V q
      rw [dite_eq_left hnt]
      have heq : ∀ hlt : weight (Fin.insertNth j false (singV q) : Vertex 5) < 4,
          (⟨Fin.insertNth j false (singV q), hlt⟩ : Cube.InitialVertex 4) = singInitK m := fun _ ↦
        Subtype.ext ((insertNth_false_eq_singInitK_iff j m (singV q)).mpr ⟨q, hq, rfl⟩)
      rw [heq _, Pi.single_eq_same, mul_one]
    · intro v _ hvq
      split_ifs with hv
      · have hne : ∀ hlt : weight (Fin.insertNth j false v : Vertex 5) < 4,
            (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) ≠ singInitK m := by
          intro hlt heq
          obtain ⟨q', hq', rfl⟩ := (insertNth_false_eq_singInitK_iff j m v).mp (congrArg Subtype.val heq)
          exact hvq (congrArg singV (Fin.succAbove_right_injective (hq'.trans hq.symm)))
        rw [Pi.single_eq_of_ne (hne _), mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem eval_ZFormK_singInitK_eq (g : Vertex 4 → K) (j m : Fin 5) (q : Fin 4)
    (hq : j.succAbove q = m) :
    eval (Pi.single (singInitK m) 1) (ZFormK g j) = -g (singV q) := by
  have hne : j ≠ m := fun h ↦ Fin.succAbove_ne j q (hq.trans h.symm)
  rw [eval_ZFormK_singInitK, dite_eq_right hne]
  have hch : (Fin.exists_succAbove_eq (Ne.symm hne)).choose = q :=
    Fin.succAbove_right_injective ((Fin.exists_succAbove_eq (Ne.symm hne)).choose_spec.trans hq.symm)
  rw [hch]

private theorem eval_ZFormK_singInitK_self (g : Vertex 4 → K) (j : Fin 5) :
    eval (Pi.single (singInitK j) 1) (ZFormK g j) = 0 := by
  rw [eval_ZFormK_singInitK, dite_eq_left rfl]

private def predBelow (j m : Fin 5) : Fin 4 :=
  if h : m.val < j.val then ⟨m.val, by omega⟩ else ⟨m.val - 1, by omega⟩

private theorem succAbove_predBelow (j m : Fin 5) (hjm : j ≠ m) :
    j.succAbove (predBelow j m) = m := by
  revert j m hjm; decide

private theorem eval_ZFormK_singInitK_val (g : Vertex 4 → K) (j m : Fin 5) :
    eval (Pi.single (singInitK m) 1) (ZFormK g j) =
      if j = m then 0 else -g (singV (predBelow j m)) := by
  by_cases hjm : j = m
  · subst hjm; rw [eval_ZFormK_singInitK_self, ite_eq_left rfl]
  · rw [ite_eq_right hjm]
    exact eval_ZFormK_singInitK_eq g j m (predBelow j m) (succAbove_predBelow j m hjm)

private theorem succAbove_castSucc_eq_succ_of_ne (k q : Fin 4) (hq : q ≠ k) :
    k.castSucc.succAbove q = k.succ.succAbove q := by
  revert k q hq; decide

private theorem succAbove_castSucc_self (k : Fin 4) :
    k.castSucc.succAbove k = k.succ := by
  revert k; decide

private theorem succAbove_succ_self (k : Fin 4) :
    k.succ.succAbove k = k.castSucc := by
  revert k; decide

private theorem predBelow_succ_eq_castSucc_of_ne (k : Fin 4) (m : Fin 5)
    (h1 : m ≠ k.castSucc) (h2 : m ≠ k.succ) :
    predBelow k.succ m = predBelow k.castSucc m := by
  revert k m h1 h2; decide

/-- **Exact Weight-1 Adjacent Difference Identity (`LFormK g h k.castSucc - LFormK g h k.succ`):**
on the 5 weight-1 initial vertices `singInitK m` (`m : Fin 5`), the difference `L_k - L_{k+1}`
equals `(h bot4V - g (singV k) * h (lagW3 k)) * (e_k - e_{k+1})`! -/
theorem coeff_LFormK_sub_singInitK (g h : Vertex 4 → K) (k : Fin 4) (m : Fin 5) :
    (LFormK g h k.castSucc - LFormK g h k.succ).coeff (Finsupp.single (singInitK m) 1) =
      (if m = k.castSucc then 1 else if m = k.succ then -1 else 0) *
        (h bot4V - g (singV k) * h (lagW3 k)) := by
  classical
  have hlin := (LFormK_isLinear g h k.castSucc).sub (LFormK_isLinear g h k.succ)
  rw [hlin.coeff_eq_eval_single, map_sub, eval_LFormK, eval_LFormK]
  have hup (i : Fin 5) :
      (∑ v : Vertex 4, if hv : weight v ≤ 2 then
          h v * (Pi.single (singInitK m) (1 : K) : Cube.InitialData 4 K)
            ⟨Fin.insertNth i true v, by rw [weight_insertNth_true']; omega⟩
        else 0) = if m = i then h bot4V else 0 := by
    by_cases hmi : m = i
    · rw [ite_eq_left hmi, Finset.sum_eq_single bot4V]
      · have hle : weight (bot4V : Vertex 4) ≤ 2 := by decide
        rw [dite_eq_left hle]
        have heq : ∀ hlt : weight (Fin.insertNth i true bot4V : Vertex 5) < 4,
            (⟨Fin.insertNth i true bot4V, hlt⟩ : Cube.InitialVertex 4) = singInitK m := fun _ ↦
          Subtype.ext ((insertNth_true_eq_singInitK_iff i m bot4V).mpr ⟨hmi.symm, rfl⟩)
        rw [heq _, Pi.single_eq_same, mul_one]
      · intro v _ hvb
        split_ifs with hv
        · have hne : ∀ hlt : weight (Fin.insertNth i true v : Vertex 5) < 4,
              (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) ≠ singInitK m := by
            intro hlt heq
            exact hvb ((insertNth_true_eq_singInitK_iff i m v).mp (congrArg Subtype.val heq)).2
          rw [Pi.single_eq_of_ne (hne _), mul_zero]
        · rfl
      · intro hb; exact absurd (Finset.mem_univ bot4V) hb
    · rw [ite_eq_right hmi]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hv
      · have hne : ∀ hlt : weight (Fin.insertNth i true v : Vertex 5) < 4,
            (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) ≠ singInitK m := by
          intro hlt heq
          exact hmi ((insertNth_true_eq_singInitK_iff i m v).mp (congrArg Subtype.val heq)).1.symm
        rw [Pi.single_eq_of_ne (hne _), mul_zero]
      · rfl
  rw [hup k.castSucc, hup k.succ]
  have hdiffZ :
      (∑ q : Fin 4, h (lagW3 q) * eval (Pi.single (singInitK m) 1) (ZFormK g (k.castSucc.succAbove q))) -
      (∑ q : Fin 4, h (lagW3 q) * eval (Pi.single (singInitK m) 1) (ZFormK g (k.succ.succAbove q))) =
      h (lagW3 k) * (eval (Pi.single (singInitK m) 1) (ZFormK g k.succ) -
        eval (Pi.single (singInitK m) 1) (ZFormK g k.castSucc)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [succAbove_castSucc_self, succAbove_succ_self]; ring
    · intro q _ hqk; rw [succAbove_castSucc_eq_succ_of_ne k q hqk, sub_self]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hrearr :
      ((if m = k.castSucc then h bot4V else 0) +
        ∑ q : Fin 4, h (lagW3 q) * eval (Pi.single (singInitK m) 1) (ZFormK g (k.castSucc.succAbove q))) -
      ((if m = k.succ then h bot4V else 0) +
        ∑ q : Fin 4, h (lagW3 q) * eval (Pi.single (singInitK m) 1) (ZFormK g (k.succ.succAbove q))) =
      (if m = k.castSucc then h bot4V else 0) - (if m = k.succ then h bot4V else 0) +
        h (lagW3 k) * (eval (Pi.single (singInitK m) 1) (ZFormK g k.succ) -
          eval (Pi.single (singInitK m) 1) (ZFormK g k.castSucc)) := by
    linear_combination hdiffZ
  rw [hrearr]
  by_cases hm1 : m = k.castSucc
  · subst hm1
    have hne : k.castSucc ≠ k.succ := (succ_ne_castSucc_fin4 k).symm
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, eval_ZFormK_singInitK_self,
      eval_ZFormK_singInitK_eq g k.succ k.castSucc k (succAbove_succ_self k)]
    ring
  · by_cases hm2 : m = k.succ
    · subst hm2
      rw [ite_eq_right hm1, ite_eq_right hm1, ite_eq_left rfl, ite_eq_left rfl,
        eval_ZFormK_singInitK_self,
        eval_ZFormK_singInitK_eq g k.castSucc k.succ k (succAbove_castSucc_self k)]
      ring
    · rw [ite_eq_right hm1, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm2,
        eval_ZFormK_singInitK_val, eval_ZFormK_singInitK_val,
        ite_eq_right (Ne.symm hm2), ite_eq_right (Ne.symm hm1),
        predBelow_succ_eq_castSucc_of_ne k m hm1 hm2]
      ring

/-- **Exact Weight-3 Coefficient Identity (`wStarInitK a b` in `LFormK g h a`):**
for `a : Fin 5`, `q : Fin 4`, `b = a.succAbove q`, and `q' : Fin 4` with `b.succAbove q' = a`:
`(LFormK g h a).coeff (Finsupp.single (wStarInitK a b hab) 1) = -g (lagW3 q') * h (lagW3 q)`! -/
theorem coeff_LFormK_wStarInitK (g h : Vertex 4 → K) (a : Fin 5) (q q' : Fin 4)
    (hq' : (a.succAbove q).succAbove q' = a) :
    (LFormK g h a).coeff (Finsupp.single (wStarInitK a (a.succAbove q) (Fin.succAbove_ne a q).symm) 1) =
      -g (lagW3 q') * h (lagW3 q) := by
  classical
  set b := a.succAbove q
  have hab : a ≠ b := (Fin.succAbove_ne a q).symm
  rw [(LFormK_isLinear g h a).coeff_eq_eval_single, eval_LFormK]
  have hup0 : (∑ v : Vertex 4, if hv : weight v ≤ 2 then
      h v * (Pi.single (wStarInitK a b hab) (1 : K) : Cube.InitialData 4 K)
        ⟨Fin.insertNth a true v, by rw [weight_insertNth_true']; omega⟩
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · have hne : ∀ hlt : weight (Fin.insertNth a true v : Vertex 5) < 4,
          (⟨Fin.insertNth a true v, hlt⟩ : Cube.InitialVertex 4) ≠ wStarInitK a b hab :=
        fun _ heq ↦ insertNth_true_ne_wStarInitK a b hab v (congrArg Subtype.val heq)
      rw [Pi.single_eq_of_ne (hne _), mul_zero]
    · rfl
  rw [hup0, zero_add, Finset.sum_eq_single q]
  · rw [eval_ZFormK, Finset.sum_eq_single (lagW3 q')]
    · have hnt : lagW3 q' ≠ top4V := lagW3_ne_top4V' q'
      rw [dite_eq_left hnt]
      have heq : ∀ hlt : weight (Fin.insertNth b false (lagW3 q') : Vertex 5) < 4,
          (⟨Fin.insertNth b false (lagW3 q'), hlt⟩ : Cube.InitialVertex 4) = wStarInitK a b hab := fun _ ↦
        Subtype.ext ((insertNth_false_eq_wStarInitK_iff b a b hab (lagW3 q')).mpr (Or.inr ⟨rfl, q', hq', rfl⟩))
      rw [heq _, Pi.single_eq_same, mul_one]; ring
    · intro v _ hvq'
      split_ifs with hv
      · have hne : ∀ hlt : weight (Fin.insertNth b false v : Vertex 5) < 4,
            (⟨Fin.insertNth b false v, hlt⟩ : Cube.InitialVertex 4) ≠ wStarInitK a b hab := by
          intro _ heq
          rcases (insertNth_false_eq_wStarInitK_iff b a b hab v).mp (congrArg Subtype.val heq) with
            ⟨hba, _⟩ | ⟨_, q'', hq'', rfl⟩
          · exact hab hba.symm
          · exact hvq' (congrArg lagW3 (Fin.succAbove_right_injective (hq''.trans hq'.symm)))
        rw [Pi.single_eq_of_ne (hne _), mul_zero]
      · rfl
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro r _ hrq
    have hZ0 : eval (Pi.single (wStarInitK a b hab) 1) (ZFormK g (a.succAbove r)) = 0 := by
      rw [eval_ZFormK, neg_eq_zero]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hv
      · have hne : ∀ hlt : weight (Fin.insertNth (a.succAbove r) false v : Vertex 5) < 4,
            (⟨Fin.insertNth (a.succAbove r) false v, hlt⟩ : Cube.InitialVertex 4) ≠ wStarInitK a b hab := by
          intro _ heq
          rcases (insertNth_false_eq_wStarInitK_iff (a.succAbove r) a b hab v).mp (congrArg Subtype.val heq) with
            ⟨ha', _⟩ | ⟨hb', _⟩
          · exact Fin.succAbove_ne a r ha'
          · exact hrq (Fin.succAbove_right_injective hb')
        rw [Pi.single_eq_of_ne (hne _), mul_zero]
      · rfl
    rw [hZ0, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ q) h'

/-- **Rank-≤1 Single-Defect Theorem (ALL degrees `d ≤ 16`):**
if the five linear forms `LFormK g h i` (`i : Fin 5`) have rank `≤ 1` (every `L_i` is a scalar
multiple of a single `L₀`), then AT MOST ONE `k : Fin 4` satisfies
`h bot4V - g (singV k) * h (lagW3 k) ≠ 0`! -/
theorem at_most_one_defect_of_rank_le_one (g h : Vertex 4 → K)
    (hrank1 : ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK g h i = C (s i) * L₀)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂)
    (hd₁ : h bot4V - g (singV k₁) * h (lagW3 k₁) ≠ 0)
    (hd₂ : h bot4V - g (singV k₂) * h (lagW3 k₂) ≠ 0) : False := by
  obtain ⟨L₀, s, hL⟩ := hrank1
  let d (k : Fin 4) : K := h bot4V - g (singV k) * h (lagW3 k)
  let c (m : Fin 5) : K := L₀.coeff (Finsupp.single (singInitK m) 1)
  have hdiff (k : Fin 4) (m : Fin 5) :
      (s k.castSucc - s k.succ) * c m =
        (if m = k.castSucc then 1 else if m = k.succ then -1 else 0) * d k := by
    have h1 := coeff_LFormK_sub_singInitK g h k m
    rw [hL k.castSucc, hL k.succ, ← sub_mul, ← map_sub, coeff_C_mul] at h1
    exact h1
  have hs_ne (k : Fin 4) (hdk : d k ≠ 0) : s k.castSucc - s k.succ ≠ 0 := by
    intro h0
    have h1 := hdiff k k.castSucc
    rw [h0, zero_mul, ite_eq_left rfl, one_mul] at h1
    exact hdk h1.symm
  have hs₁ := hs_ne k₁ hd₁
  have hs₂ := hs_ne k₂ hd₂
  -- Every `m ∉ {k₁.castSucc, k₁.succ}` has `c m = 0`; similarly for `k₂`!
  have hc_eq (k : Fin 4) (hsk : s k.castSucc - s k.succ ≠ 0) (m : Fin 5) :
      c m = (if m = k.castSucc then 1 else if m = k.succ then -1 else 0) * (d k / (s k.castSucc - s k.succ)) := by
    have h1 := hdiff k m
    field_simp [hsk]
    linear_combination h1
  obtain ⟨m, hm₁, hm₂a, hm₂b⟩ := exists_m_of_ne_fin4 hk
  have hcm0 : c m = 0 := by
    rw [hc_eq k₂ hs₂ m, ite_eq_right hm₂a, ite_eq_right hm₂b, zero_mul]
  have hcm_ne : c m ≠ 0 := by
    rw [hc_eq k₁ hs₁ m]
    rcases hm₁ with rfl | rfl
    · rw [ite_eq_left rfl, one_mul]; exact div_ne_zero hd₁ hs₁
    · have hne : k₁.succ ≠ k₁.castSucc := succ_ne_castSucc_fin4 k₁
      rw [ite_eq_right hne, ite_eq_left rfl, neg_one_mul, neg_ne_zero]
      exact div_ne_zero hd₁ hs₁
  exact hcm_ne hcm0

end OneStepLinearForms

/-! ## 2. All-Order Power-Series Cross Identity & Order-`ε²` / Order-`ε³` Extraction -/

section AllDegOneStepJet

variable {K : Type*} [Field K]

/-- Cleared polynomial evaluation of a multiaffine `Q` at rational inputs `N v / D v` in `Polynomial K`. -/
private def clearedEvalPoly (Q : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → Polynomial K) :
    Polynomial K :=
  ∑ s ∈ Q.support, Polynomial.C (Q.coeff s) *
    ∏ v : Vertex 4, if s v = 1 then N v else D v

private theorem eval_clearedEvalPoly {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (N D : Vertex 4 → Polynomial K) (t : K) (hD : ∀ v : Vertex 4, (D v).eval t ≠ 0) :
    (clearedEvalPoly Q N D).eval t =
      (∏ v : Vertex 4, (D v).eval t) * eval (fun v ↦ (N v).eval t / (D v).eval t) Q := by
  classical
  unfold clearedEvalPoly
  rw [Polynomial.eval_finsetSum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_monomial]
  have hterm : (∏ v : Vertex 4, (if s v = 1 then N v else D v).eval t) =
      (∏ v : Vertex 4, (D v).eval t) * (s.prod fun v e ↦ ((N v).eval t / (D v).eval t) ^ e) := by
    rw [Finsupp.prod]
    have hprod_all : (∏ v ∈ s.support, ((N v).eval t / (D v).eval t) ^ s v) =
        ∏ v : Vertex 4, ((N v).eval t / (D v).eval t) ^ s v := by
      refine Finset.prod_subset (Finset.subset_univ s.support) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hprod_all, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hle : s v ≤ 1 := (monomial_le_degreeOf v hs).trans (hMA v)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, ite_true, pow_one]
      field_simp [hD v]
  rw [hterm]; ring

private theorem coe_clearedEvalPoly_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (N D : Vertex 4 → Polynomial K) (invD : Vertex 4 → PowerSeries K)
    (hinv : ∀ v : Vertex 4, (D v : PowerSeries K) * invD v = 1) :
    (clearedEvalPoly Q N D : PowerSeries K) =
      (∏ v : Vertex 4, (D v : PowerSeries K)) *
        eval₂ PowerSeries.C (fun v ↦ (N v : PowerSeries K) * invD v) Q := by
  classical
  unfold clearedEvalPoly
  rw [coePS_sum]
  conv_rhs => rw [Q.as_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C, coePS_prod, eval₂_monomial]
  have hterm : (∏ v : Vertex 4, ((if s v = 1 then N v else D v : Polynomial K) : PowerSeries K)) =
      (∏ v : Vertex 4, (D v : PowerSeries K)) *
        (s.prod fun v e ↦ ((N v : PowerSeries K) * invD v) ^ e) := by
    rw [Finsupp.prod]
    have hprod_all : (∏ v ∈ s.support, ((N v : PowerSeries K) * invD v) ^ s v) =
        ∏ v : Vertex 4, ((N v : PowerSeries K) * invD v) ^ s v := by
      refine Finset.prod_subset (Finset.subset_univ s.support) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hprod_all, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hle : s v ≤ 1 := (monomial_le_degreeOf v hs).trans (hMA v)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, ite_true, pow_one]
      calc (N v : PowerSeries K) = (N v : PowerSeries K) * ((D v : PowerSeries K) * invD v) := by
            rw [hinv v, mul_one]
        _ = (D v : PowerSeries K) * ((N v : PowerSeries K) * invD v) := by ring
  rw [hterm]; ring

private theorem coeff_zero_eval₂_PS (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C f Q) = eval (fun v ↦ PowerSeries.coeff 0 (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hp]
    simp

private theorem coeff_one_mul_PS (F G : PowerSeries K) :
    PowerSeries.coeff 1 (F * G) =
      PowerSeries.coeff 0 F * PowerSeries.coeff 1 G + PowerSeries.coeff 1 F * PowerSeries.coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private theorem coeff_one_eval₂_PS (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C f Q) =
      ∑ v : Vertex 4, eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v Q) * PowerSeries.coeff 1 (f v) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    rw [eval₂_mul, eval₂_X, coeff_one_mul_PS, coeff_zero_eval₂_PS, hp]
    have hleib : ∀ v : Vertex 4,
        eval (fun u ↦ PowerSeries.coeff 0 (f u)) (pderiv v (p * X w)) * PowerSeries.coeff 1 (f v) =
        eval (fun u ↦ PowerSeries.coeff 0 (f u)) p * (if w = v then 1 else 0) * PowerSeries.coeff 1 (f v) +
        PowerSeries.coeff 0 (f w) * (eval (fun u ↦ PowerSeries.coeff 0 (f u)) (pderiv v p) * PowerSeries.coeff 1 (f v)) := by
      intro v
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
      by_cases hvw : w = v
      · subst hvw; simp; ring
      · simp [hvw]; ring
    simp_rw [hleib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ v : Vertex 4, eval (fun u ↦ PowerSeries.coeff 0 (f u)) p *
        (if w = v then (1 : K) else 0) * PowerSeries.coeff 1 (f v)) =
        eval (fun u ↦ PowerSeries.coeff 0 (f u)) p * PowerSeries.coeff 1 (f w) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [h1]; ring

/-- 5-cube initial background `bg5(v) = ![x 0, x 1, x 2, x 3, x4Val P x](weight v)`. -/
def oneStepBg5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Cube.InitialData 4 K :=
  fun v ↦ (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) ⟨weight v.val, by have := v.prop; omega⟩

/-- Univariate linear curve `cur(v) = bg5(v) + u(v) * t` in `Polynomial K`. -/
def oneStepCur (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Cube.InitialData 4 K) :
    Cube.InitialVertex 4 → Polynomial K :=
  fun v ↦ Polynomial.C (oneStepBg5 P x v) + Polynomial.C (u v) * Polynomial.X

/-- Power-series lower-face solve `z_j(ε) = -lowerB4_j(bg + ε u) / lowerA4_j(bg + ε u)` in `PowerSeries K`. -/
def oneStepLowerZ (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Cube.InitialData 4 K)
    (j : Fin 5) : PowerSeries K :=
  -((aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
    ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K)⁻¹

/-- Power-series upper-face assignment on `Vertex 4` with top value `c : K`. -/
def oneStepUpSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Cube.InitialData 4 K)
    (i : Fin 5) (c : K) (v : Vertex 4) : PowerSeries K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
    ((oneStepCur P x u ⟨Fin.insertNth i true v, h⟩ : Polynomial K) : PowerSeries K)
  else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
    oneStepLowerZ P x u (missCoord (Fin.insertNth i true v))
  else PowerSeries.C c

/-- Cleared upper-face constant-term power series `B_up(i; c)(ε) = P(oneStepUpSer i c)`. -/
def oneStepUpBSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Cube.InitialData 4 K)
    (i : Fin 5) (c : K) : PowerSeries K :=
  eval₂ PowerSeries.C (oneStepUpSer P x u i c) P

/-- Cleared upper-face slope power series `A_up(i)(ε) = (pderiv top4V P)(oneStepUpSer i 0)`. -/
def oneStepUpASer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (u : Cube.InitialData 4 K)
    (i : Fin 5) : PowerSeries K :=
  eval₂ PowerSeries.C (oneStepUpSer P x u i 0) (pderiv top4V P)

private theorem eval_aeval_cur (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialData 4 K) (F : MvPolynomial (Cube.InitialVertex 4) K) (t : K) :
    (aeval (oneStepCur P x u) F).eval t = eval (fun v ↦ oneStepBg5 P x v + u v * t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, oneStepCur]

private theorem lower4_oneStepBg5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) :
    lower4 (oneStepBg5 P x) j = update (splitProfX P x) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
      rw [weight_insertNth_false']; decide
    simp [lower4, ext0, hw4]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
    have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v := weight_insertNth_false' j v
    have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5, splitProfX_eq_weightFin5]
    congr 1; exact Fin.ext hw

private theorem eval_lowerA4_oneStepBg5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (j : Fin 5) :
    eval (oneStepBg5 P x) (lowerA4 (polyFn P) j) = eval x (allDegA P) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA), lower4_oneStepBg5]
  have hs : slope4 (polyFn P) (update (splitProfX P x) top4V 0) =
      eval (splitProfX P x) (pderiv top4V P) := by
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) 1
    have h3 : update (update (splitProfX P x) top4V 0) top4V 1 = update (splitProfX P x) top4V 1 := by simp
    have h4 : update (update (splitProfX P x) top4V 0) top4V 0 = update (splitProfX P x) top4V 0 := by simp
    unfold slope4 polyFn; rw [h3, h4]; linear_combination h1
  rw [hs, eval_pderiv_top4V_splitProfX hMA]

private theorem eval_lowerB4_oneStepBg5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (j : Fin 5) :
    eval (oneStepBg5 P x) (lowerB4 (polyFn P) j) = -(x4Val P x * eval x (allDegA P)) := by
  rw [eval_lowerB4 (multiAffine4_polyFn hMA), lower4_oneStepBg5]
  change eval (update (splitProfX P x) top4V 0) P = _
  have htop : splitProfX P x top4V = x4Val P x := by
    rw [congrFun (splitProfX_eq_weightFin5 P x) top4V, weightFin5_top4V]; rfl
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) (x4Val P x)
  have hself : update (splitProfX P x) top4V (x4Val P x) = splitProfX P x := by
    rw [← htop, update_eq_self]
  rw [hself, eval_splitProfX_eq_zero hMA hΔ hα, eval_pderiv_top4V_splitProfX hMA] at h1
  linear_combination -h1

private theorem lowerA4_cur_isUnit {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x : Fin 4 → K} (hA : eval x (allDegA P) ≠ 0) (u : Cube.InitialData 4 K) (j : Fin 5) :
    IsUnit ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_aeval_cur]
  have h0 : (fun v : Cube.InitialVertex 4 ↦ oneStepBg5 P x v + u v * 0) = oneStepBg5 P x := by
    funext v; ring
  rw [h0, eval_lowerA4_oneStepBg5 hMA]
  exact hA.isUnit

private theorem lowerA4_cur_mul_inv {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x : Fin 4 → K} (hA : eval x (allDegA P) ≠ 0) (u : Cube.InitialData 4 K) (j : Fin 5) :
    ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
      ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, eval_aeval_cur]
    have h0 : (fun v : Cube.InitialVertex 4 ↦ oneStepBg5 P x v + u v * 0) = oneStepBg5 P x := by
      funext v; ring
    rw [h0, eval_lowerA4_oneStepBg5 hMA]; exact hA)

/-- **All-Order Power-Series Cross Identity (ALL degrees `d ≤ 16`, arbitrary top shift `c : K`):**
for ANY multiaffine `Consistent5 (polyFn P)` over `[Infinite K]`, at every `x : Fin 4 → K` with
`α(midTriple x) ≠ 0` and `A(x) ≠ 0`, and every perturbation `u : Cube.InitialData 4 K`,
`oneStepUpBSer P x u i c * oneStepUpASer P x u l = oneStepUpBSer P x u l c * oneStepUpASer P x u i`
in `PowerSeries K`! -/
theorem allDeg_oneStep_series_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    {x : Fin 4 → K} (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (i l : Fin 5) (c : K) :
    oneStepUpBSer P x u i c * oneStepUpASer P x u l =
      oneStepUpBSer P x u l c * oneStepUpASer P x u i := by
  classical
  -- First prove the identity at `c = 0`, then shift by `c` using multiaffineness in `top4V`!
  suffices h0 : oneStepUpBSer P x u i 0 * oneStepUpASer P x u l =
      oneStepUpBSer P x u l 0 * oneStepUpASer P x u i by
    have hshift (j : Fin 5) :
        oneStepUpBSer P x u j c = oneStepUpBSer P x u j 0 + PowerSeries.C c * oneStepUpASer P x u j := by
      unfold oneStepUpBSer oneStepUpASer
      have hdecomp : P = killTop4 P + X top4V * pderiv top4V P := eq_killTop4_add_X_mul_pderiv hMA
      have hkill_eq : eval₂ PowerSeries.C (oneStepUpSer P x u j c) (killTop4 P) =
          eval₂ PowerSeries.C (oneStepUpSer P x u j 0) (killTop4 P) := by
        rw [(killTop4 P).as_sum, eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]; congr 1
        rw [Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvt : v ≠ top4V := by
          intro h; subst h
          have hne := Finsupp.mem_support_iff.mp hv
          have hle := (monomial_le_degreeOf top4V hs).trans_eq (degreeOf_killTop4_self P)
          omega
        congr 1; unfold oneStepUpSer
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hvt
        have hw := weight_insertNth_true' j v
        have hcases : weight (Fin.insertNth j true v : Vertex 5) < 4 ∨
            weight (Fin.insertNth j true v : Vertex 5) = 4 := by omega
        rcases hcases with hlt' | heq
        · simp [hlt']
        · simp [heq]
      have hpd_eq : eval₂ PowerSeries.C (oneStepUpSer P x u j c) (pderiv top4V P) =
          eval₂ PowerSeries.C (oneStepUpSer P x u j 0) (pderiv top4V P) := by
        rw [(pderiv top4V P).as_sum, eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval₂_monomial, eval₂_monomial]; congr 1
        rw [Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvt : v ≠ top4V := by
          intro h; subst h
          have hne := Finsupp.mem_support_iff.mp hv
          have h0' : (pderiv top4V P).degreeOf top4V = 0 := by
            apply Nat.eq_zero_of_le_zero
            rw [degreeOf_eq_sup]
            refine Finset.sup_le fun m hm ↦ ?_
            have hne'' := mem_support_iff.mp hm
            rw [coeff_pderiv] at hne''
            have hpm := left_ne_zero_of_mul hne''
            have hmle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hpm)).trans (hMA top4V)
            simp at hmle; omega
          have hle := (monomial_le_degreeOf top4V hs).trans_eq h0'
          omega
        congr 1; unfold oneStepUpSer
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hvt
        have hw := weight_insertNth_true' j v
        have hcases : weight (Fin.insertNth j true v : Vertex 5) < 4 ∨
            weight (Fin.insertNth j true v : Vertex 5) = 4 := by omega
        rcases hcases with hlt' | heq'
        · simp [hlt']
        · simp [heq']
      have htop_c : oneStepUpSer P x u j c top4V = PowerSeries.C c := by
        unfold oneStepUpSer
        have hw5 : weight (Fin.insertNth j true top4V : Vertex 5) = 5 := by
          rw [weight_insertNth_true']; decide
        simp [hw5]
      have htop_0 : oneStepUpSer P x u j 0 top4V = 0 := by
        unfold oneStepUpSer
        have hw5 : weight (Fin.insertNth j true top4V : Vertex 5) = 5 := by
          rw [weight_insertNth_true']; decide
        simp [hw5]
      have hevP (f : Vertex 4 → PowerSeries K) :
          eval₂ PowerSeries.C f P = eval₂ PowerSeries.C f (killTop4 P) + f top4V * eval₂ PowerSeries.C f (pderiv top4V P) := by
        rw [← eval₂_X PowerSeries.C f top4V, ← eval₂_mul, ← eval₂_add, ← hdecomp]
      rw [hevP (oneStepUpSer P x u j c), hevP (oneStepUpSer P x u j 0),
        hkill_eq, hpd_eq, htop_c, htop_0, zero_mul, add_zero]
    rw [hshift i, hshift l]
    linear_combination h0
  -- Now prove `h0`: match `aeval (oneStepCur P x u) (upperB4 / upperA4)` with `clearedEvalPoly`!
  let N (j : Fin 5) (v : Vertex 4) : Polynomial K := aeval (oneStepCur P x u) (upperN4 (polyFn P) 0 j v)
  let D (j : Fin 5) (v : Vertex 4) : Polynomial K := aeval (oneStepCur P x u) (upperD4 (polyFn P) 1 j v)
  let invD (j : Fin 5) (v : Vertex 4) : PowerSeries K :=
    if weight (Fin.insertNth j true v : Vertex 5) < 4 then 1
    else if weight (Fin.insertNth j true v : Vertex 5) = 4 then
      ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) (missCoord (Fin.insertNth j true v))) : Polynomial K) : PowerSeries K)⁻¹
    else 1
  have hD_inv (j : Fin 5) (v : Vertex 4) : (D j v : PowerSeries K) * invD j v = 1 := by
    dsimp only [D, invD, upperD4]
    split_ifs
    · simp
    · exact lowerA4_cur_mul_inv hMA hA u _
    · simp
  have hN_inv_eq (j : Fin 5) (v : Vertex 4) :
      (N j v : PowerSeries K) * invD j v = oneStepUpSer P x u j 0 v := by
    dsimp only [N, invD, upperN4, oneStepUpSer, oneStepLowerZ]
    split_ifs with h1 h2
    · simp
    · simp [Polynomial.coe_neg]
    · simp
  have hQMA : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
  have hPD_MA : IsMultiAffine (pderiv top4V P) := fun v ↦ (pderiv_degreeOf_le top4V v P).trans (hMA v)
  have hmatch (j : Fin 5) :
      aeval (oneStepCur P x u) (upperB4 (polyFn P) j) = clearedEvalPoly P (N j) (D j) ∧
      aeval (oneStepCur P x u) (upperA4 (polyFn P) j) = clearedEvalPoly (pderiv top4V P) (N j) (D j) := by
    let pProd : Polynomial K := ∏ r : Fin 5, aeval (oneStepCur P x u) (lowerA4 (polyFn P) r)
    have hpProd_ne : pProd ≠ 0 := by
      intro h0'
      have hev := congrArg (Polynomial.eval 0) h0'
      rw [Polynomial.eval_zero, Polynomial.eval_prod] at hev
      have hterm : ∀ r : Fin 5, (aeval (oneStepCur P x u) (lowerA4 (polyFn P) r)).eval 0 = eval x (allDegA P) := by
        intro r; rw [eval_aeval_cur]
        have h0'' : (fun v : Cube.InitialVertex 4 ↦ oneStepBg5 P x v + u v * 0) = oneStepBg5 P x := by
          funext v; ring
        rw [h0'', eval_lowerA4_oneStepBg5 hMA]
      simp_rw [hterm] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ hA) hev
    have hpoly_eq : ∀ p q : Polynomial K,
        (∀ t : K, pProd.eval t ≠ 0 → p.eval t = q.eval t) → p = q := by
      intro p q hagree
      apply sub_eq_zero.mp
      by_contra hne
      have hsub : Set.univ \ (pProd.roots.toFinset : Set K) ⊆ ((p - q).roots.toFinset : Set K) := by
        rintro t ⟨_, htp⟩
        have hpt : pProd.eval t ≠ 0 := fun h0' ↦
          htp (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpProd_ne).mpr h0')))
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
          (by simp [hagree t hpt])))
      have hinf : (Set.univ \ (pProd.roots.toFinset : Set K)).Infinite :=
        Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet _)
      exact hinf ((Finset.finite_toSet _).subset hsub)
    have hD_eval (t : K) (ht : pProd.eval t ≠ 0) :
        (∀ r : Fin 5, slope4 (polyFn P) (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) r) ≠ 0) ∧
        (∀ v : Vertex 4, (D j v).eval t ≠ 0) ∧
        (∏ v : Vertex 4, (D j v).eval t) = upperScale4 (polyFn P) (fun v ↦ oneStepBg5 P x v + u v * t) j ∧
        (fun v : Vertex 4 ↦ (N j v).eval t / (D j v).eval t) =
          upper4 (polyFn P) (fun v ↦ oneStepBg5 P x v + u v * t) j := by
      rw [Polynomial.eval_prod] at ht
      have hlow_ne : ∀ r : Fin 5, eval (fun v ↦ oneStepBg5 P x v + u v * t) (lowerA4 (polyFn P) r) ≠ 0 := by
        intro r
        have := (Finset.prod_ne_zero_iff.mp ht) r (Finset.mem_univ r)
        rwa [eval_aeval_cur] at this
      have hlow : ∀ r : Fin 5, slope4 (polyFn P) (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) r) ≠ 0 := fun r ↦ by
        rw [← eval_lowerA4 hQMA]; exact hlow_ne r
      have hDv : ∀ v : Vertex 4, (D j v).eval t ≠ 0 := by
        intro v; dsimp only [D]; rw [eval_aeval_cur]; unfold upperD4
        split_ifs
        · simp
        · exact hlow_ne _
        · simp
      refine ⟨hlow, hDv, ?_, ?_⟩
      · unfold upperScale4
        refine Finset.prod_congr rfl fun v _ ↦ by dsimp only [D]; rw [eval_aeval_cur]
      · funext v
        dsimp only [N, D]; rw [eval_aeval_cur, eval_aeval_cur]
        unfold upperN4 upperD4 upper4
        split_ifs with h1 h2
        · simp [ext1, h1]
        · simp only [map_neg, eval_lowerB4 hQMA, eval_lowerA4 hQMA]
          rw [ext1, dite_eq_right h1, ite_eq_left h2]
          simp [lowerVal4, solve4, lower4_update_top]
        · simp [ext1, h1, h2]
    refine ⟨hpoly_eq _ _ fun t ht ↦ ?_, hpoly_eq _ _ fun t ht ↦ ?_⟩
    · obtain ⟨hlow, hDv, hscale, hup⟩ := hD_eval t ht
      rw [eval_aeval_cur, eval_upperB4 hQMA _ hlow, eval_clearedEvalPoly hMA (N j) (D j) t hDv, hscale, hup]
      rfl
    · obtain ⟨hlow, hDv, hscale, hup⟩ := hD_eval t ht
      rw [eval_aeval_cur, eval_upperA4 hQMA _ hlow, eval_clearedEvalPoly hPD_MA (N j) (D j) t hDv, hscale, hup]
      congr 1
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) (fun v ↦ oneStepBg5 P x v + u v * t) j) 1
      change eval (update _ top4V 1) P - eval (update _ top4V 0) P = eval _ (pderiv top4V P)
      linear_combination h1
  -- Now map `crossPoly4 (polyFn P) i l = 0` through `aeval (oneStepCur P x u)` into `PowerSeries K`!
  have hcross0 : aeval (oneStepCur P x u) (crossPoly4 (polyFn P) i l) = 0 := by
    rw [crossPoly4_eq_zero_of_consistent5 hQMA hc i l, map_zero]
  simp only [crossPoly4, map_sub, map_mul, (hmatch i).1, (hmatch i).2, (hmatch l).1, (hmatch l).2] at hcross0
  have hps0 : ((clearedEvalPoly P (N i) (D i) * clearedEvalPoly (pderiv top4V P) (N l) (D l) -
      clearedEvalPoly P (N l) (D l) * clearedEvalPoly (pderiv top4V P) (N i) (D i) : Polynomial K) : PowerSeries K) = 0 := by
    rw [hcross0]; simp
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
    coe_clearedEvalPoly_eq hMA (N i) (D i) (invD i) (hD_inv i),
    coe_clearedEvalPoly_eq hPD_MA (N l) (D l) (invD l) (hD_inv l),
    coe_clearedEvalPoly_eq hMA (N l) (D l) (invD l) (hD_inv l),
    coe_clearedEvalPoly_eq hPD_MA (N i) (D i) (invD i) (hD_inv i)] at hps0
  simp_rw [hN_inv_eq] at hps0
  set SDi : PowerSeries K := ∏ v : Vertex 4, (D i v : PowerSeries K)
  set SDl : PowerSeries K := ∏ v : Vertex 4, (D l v : PowerSeries K)
  have hSDi_inv : SDi * (∏ v : Vertex 4, invD i v) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ ↦ hD_inv i v
  have hSDl_inv : SDl * (∏ v : Vertex 4, invD l v) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ ↦ hD_inv l v
  have hfac : (SDi * SDl) * (oneStepUpBSer P x u i 0 * oneStepUpASer P x u l -
      oneStepUpBSer P x u l 0 * oneStepUpASer P x u i) = 0 := by
    unfold oneStepUpBSer oneStepUpASer
    linear_combination hps0
  have hres : oneStepUpBSer P x u i 0 * oneStepUpASer P x u l -
      oneStepUpBSer P x u l 0 * oneStepUpASer P x u i = 0 := by
    calc _ = ((SDi * ∏ v, invD i v) * (SDl * ∏ v, invD l v)) * _ := by rw [hSDi_inv, hSDl_inv, one_mul, one_mul]
      _ = ((∏ v, invD i v) * (∏ v, invD l v)) *
            ((SDi * SDl) * (oneStepUpBSer P x u i 0 * oneStepUpASer P x u l -
              oneStepUpBSer P x u l 0 * oneStepUpASer P x u i)) := by ring
      _ = 0 := by rw [hfac, mul_zero]
  exact sub_eq_zero.mp hres

/-! ### Exact Order-0 and Order-1 Coefficients of `oneStepLowerZ`, `oneStepUpBSer`, `oneStepUpASer` -/

private theorem coeff_zero_oneStepLowerZ {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (j : Fin 5) :
    PowerSeries.coeff 0 (oneStepLowerZ P x u j) = x4Val P x := by
  have hmul : ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
      oneStepLowerZ P x u j =
      -((aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) : Polynomial K) : PowerSeries K) := by
    unfold oneStepLowerZ
    calc _ = -((aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
          (((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
            ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K)⁻¹) := by ring
      _ = _ := by rw [lowerA4_cur_mul_inv hMA hA u j, mul_one]
  have hc0 := congrArg (PowerSeries.coeff 0) hmul
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_neg,
    Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    eval_aeval_cur, eval_aeval_cur] at hc0
  have hbg : (fun v : Cube.InitialVertex 4 ↦ oneStepBg5 P x v + u v * 0) = oneStepBg5 P x := by
    funext v; ring
  rw [hbg, eval_lowerA4_oneStepBg5 hMA, eval_lowerB4_oneStepBg5 hMA hΔ hα] at hc0
  have hdiff : eval x (allDegA P) * (PowerSeries.coeff 0 (oneStepLowerZ P x u j) - x4Val P x) = 0 := by
    linear_combination hc0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hA)

theorem coeff_one_oneStepLowerZ [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (j : Fin 5) :
    PowerSeries.coeff 1 (oneStepLowerZ P x u j) =
      eval u (ZFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)) j) := by
  classical
  let lowSer : Vertex 4 → PowerSeries K := fun v ↦
    if hv : v = top4V then oneStepLowerZ P x u j
    else ((oneStepCur P x u ⟨Fin.insertNth j false v, by
      have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
      rw [weight_insertNth_false']; exact hlt⟩ : Polynomial K) : PowerSeries K)
  have hlow_zero : eval₂ PowerSeries.C lowSer P = 0 := by
    have hdecomp : P = killTop4 P + X top4V * pderiv top4V P := eq_killTop4_add_X_mul_pderiv hMA
    let lowPoly : Vertex 4 → Polynomial K := fun v ↦
      if hv : v = top4V then 0
      else oneStepCur P x u ⟨Fin.insertNth j false v, by
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        rw [weight_insertNth_false']; exact hlt⟩
    have hvec (t : K) : (fun v ↦ (lowPoly v).eval t) = lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j := by
      funext v; dsimp only [lowPoly, lower4]
      by_cases hv : v = top4V
      · subst hv
        have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
          rw [weight_insertNth_false']; decide
        simp [ext0, hw4]
      · have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hw := weight_insertNth_false' j v
        have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        simp [hv, ext0, hlt5, oneStepCur]
    have hlow_B : aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) = aeval lowPoly (killTop4 P) := by
      refine Polynomial.funext fun t ↦ ?_
      rw [eval_aeval_cur, eval_lowerB4 (multiAffine4_polyFn hMA)]
      have hev_lp : (aeval lowPoly (killTop4 P)).eval t =
          eval (fun v ↦ (lowPoly v).eval t) (killTop4 P) := by
        induction (killTop4 P) using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      rw [hev_lp, hvec t]
      change eval (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) P = _
      have hevP : eval (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) P =
          eval (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) (killTop4 P) +
          lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j top4V *
            eval (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) (pderiv top4V P) := by
        rw [← eval_X (f := lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) top4V,
          ← map_mul, ← map_add, ← hdecomp]
      have htop0 : lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j top4V = 0 := by
        have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
          rw [weight_insertNth_false']; decide
        simp [lower4, ext0, hw4]
      rw [hevP, htop0, zero_mul, add_zero]
    have hlow_A : aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) = aeval lowPoly (pderiv top4V P) := by
      refine Polynomial.funext fun t ↦ ?_
      rw [eval_aeval_cur, eval_lowerA4 (multiAffine4_polyFn hMA)]
      have hev_lp : (aeval lowPoly (pderiv top4V P)).eval t =
          eval (fun v ↦ (lowPoly v).eval t) (pderiv top4V P) := by
        induction (pderiv top4V P) using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      rw [hev_lp, hvec t]
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 (fun v ↦ oneStepBg5 P x v + u v * t) j) 1
      change eval (update _ top4V 1) P - eval (update _ top4V 0) P = eval _ (pderiv top4V P)
      linear_combination h1
    have hcoe_eval (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
        ((aeval lowPoly Q : Polynomial K) : PowerSeries K) = eval₂ PowerSeries.C lowSer Q := by
      rw [Q.as_sum, map_sum, coePS_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coe_mul, Polynomial.coe_C, eval₂_monomial]
      congr 1; rw [Finsupp.prod, Finsupp.prod, coePS_prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [coePS_pow]; congr 1
      have hvt : v ≠ top4V := by
        intro h; subst h
        have hne := Finsupp.mem_support_iff.mp hv
        have hle := (monomial_le_degreeOf top4V hs).trans_eq hQt
        omega
      simp [lowPoly, lowSer, hvt]
    have hPD_top : (pderiv top4V P).degreeOf top4V = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne'' := mem_support_iff.mp hm; rw [coeff_pderiv] at hne''
      have hmle := (monomial_le_degreeOf top4V (mem_support_iff.mpr (left_ne_zero_of_mul hne''))).trans (hMA top4V)
      simp at hmle; omega
    conv_lhs => rw [hdecomp]
    rw [eval₂_add, eval₂_mul, eval₂_X, ← hcoe_eval _ (degreeOf_killTop4_self P),
      ← hcoe_eval _ hPD_top, ← hlow_B, ← hlow_A]
    have hlt : lowSer top4V = oneStepLowerZ P x u j := by simp [lowSer]
    rw [hlt]; unfold oneStepLowerZ
    calc _ = ((aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) : Polynomial K) : PowerSeries K) -
          ((aeval (oneStepCur P x u) (lowerB4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
            (((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K) *
              ((aeval (oneStepCur P x u) (lowerA4 (polyFn P) j) : Polynomial K) : PowerSeries K)⁻¹) := by ring
      _ = 0 := by rw [lowerA4_cur_mul_inv hMA hA u j]; ring
  have hc1 := congrArg (PowerSeries.coeff 1) hlow_zero
  rw [coeff_one_eval₂_PS, map_zero] at hc1
  have hlow0 : (fun w : Vertex 4 ↦ PowerSeries.coeff 0 (lowSer w)) = splitProfX P x := by
    funext w; dsimp only [lowSer]
    by_cases hw : w = top4V
    · rw [dite_eq_left hw, coeff_zero_oneStepLowerZ hMA hΔ hα hA u j, hw,
        congrFun (splitProfX_eq_weightFin5 P x) top4V, weightFin5_top4V]; rfl
    · rw [dite_eq_right hw, PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.constantCoeff_coe,
        Polynomial.coeff_zero_eq_eval_zero]
      simp only [oneStepCur, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_zero, add_zero, oneStepBg5, splitProfX_eq_weightFin5]
      congr 1; exact Fin.ext (weight_insertNth_false' j w)
  rw [hlow0] at hc1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at hc1
  have htop_c1 : PowerSeries.coeff 1 (lowSer top4V) = PowerSeries.coeff 1 (oneStepLowerZ P x u j) := by
    simp [lowSer]
  rw [htop_c1, eval_pderiv_top4V_splitProfX hMA] at hc1
  rw [eval_ZFormK]
  have hsum_eq : (∑ v ∈ Finset.univ.erase top4V,
      eval (splitProfX P x) (pderiv v P) * PowerSeries.coeff 1 (lowSer v)) =
      eval x (allDegA P) * ∑ v : Vertex 4, if hv : v ≠ top4V then
        (eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)) *
          u ⟨Fin.insertNth j false v, by
            have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
            rw [weight_insertNth_false']; exact hlt⟩
      else 0 := by
    have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ top4V) = Finset.univ.erase top4V := by
      ext v; simp
    rw [← hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hvt
    · have hc1v : PowerSeries.coeff 1 (lowSer v) = u ⟨Fin.insertNth j false v, by
          have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hvt
          rw [weight_insertNth_false']; exact hlt⟩ := by
        simp [lowSer, hvt, oneStepCur]
      rw [hc1v]; field_simp [hA]
    · simp
  rw [hsum_eq] at hc1
  have hmul : eval x (allDegA P) * (PowerSeries.coeff 1 (oneStepLowerZ P x u j) +
      ∑ v : Vertex 4, if hv : v ≠ top4V then
        (eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)) *
          u ⟨Fin.insertNth j false v, by
            have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
            rw [weight_insertNth_false']; exact hlt⟩
      else 0) = 0 := by linear_combination hc1
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hA)

theorem coeff_zero_oneStepUpSer {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (i : Fin 5) (c : K) :
    (fun v : Vertex 4 ↦ PowerSeries.coeff 0 (oneStepUpSer P x u i c v)) = oneStepProfY P x c := by
  funext v; unfold oneStepUpSer
  split_ifs with h1 h2
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
    simp only [oneStepCur, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, add_zero, oneStepBg5, oneStepProfY]
    have hw := weight_insertNth_true' i v
    have hwf_val : (weightFin5 v).val = weight v := rfl
    have hv_cases : weightFin5 v = 0 ∨ weightFin5 v = 1 ∨ weightFin5 v = 2 := by
      generalize weightFin5 v = k at hwf_val ⊢; fin_cases k <;> omega
    rcases hv_cases with hk | hk | hk
    · have hw1 : weight (Fin.insertNth i true v : Vertex 5) = 1 := by
        have : weight v = 0 := by rw [← hwf_val, hk]; rfl
        omega
      have h5 : (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext hw1
      rw [h5, hk]; rfl
    · have hw2 : weight (Fin.insertNth i true v : Vertex 5) = 2 := by
        have : weight v = 1 := by rw [← hwf_val, hk]; rfl
        omega
      have h5 : (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext hw2
      rw [h5, hk]; rfl
    · have hw3 : weight (Fin.insertNth i true v : Vertex 5) = 3 := by
        have : weight v = 2 := by rw [← hwf_val, hk]; rfl
        omega
      have h5 : (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext hw3
      rw [h5, hk]; rfl
  · rw [coeff_zero_oneStepLowerZ hMA hΔ hα hA u]
    have hw := weight_insertNth_true' i v
    have hwf3 : weightFin5 v = 3 := by ext; change weight v = 3; omega
    simp [oneStepProfY, hwf3]
  · rw [PowerSeries.coeff_zero_C]
    have hw := weight_insertNth_true' i v
    have hle := Cube.CountingCompletion.weight_le v
    have hwf4 : weightFin5 v = 4 := by ext; change weight v = 4; omega
    simp [oneStepProfY, hwf4]

private theorem coeff_one_oneStepUpBSer [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (i : Fin 5) (c : K) :
    PowerSeries.coeff 1 (oneStepUpBSer P x u i c) =
      eval u (LFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P))
        (fun v ↦ eval (oneStepProfY P x c) (pderiv v P)) i) := by
  classical
  unfold oneStepUpBSer
  rw [coeff_one_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u i c, eval_LFormK]
  have htop_c1 : PowerSeries.coeff 1 (oneStepUpSer P x u i c top4V) = 0 := by
    unfold oneStepUpSer
    have hw5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
      rw [weight_insertNth_true']; decide
    simp [hw5]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Vertex 4 ↦ weight v ≤ 2)]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hle
    · have hw := weight_insertNth_true' i v
      have hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      congr 1
      simp [oneStepUpSer, hlt4, oneStepCur]
    · rfl
  · have hrest : Finset.univ.filter (fun v : Vertex 4 ↦ ¬ weight v ≤ 2) =
        insert top4V (Finset.univ.image lagW3) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      revert v; decide
    rw [hrest, Finset.sum_insert (by decide), htop_c1, mul_zero, zero_add,
      Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hw4 := weight_insertNth_true_lagW3' i q
    have hmiss := missCoord_insertNth_true_lagW3' i q
    have hc1q : PowerSeries.coeff 1 (oneStepUpSer P x u i c (lagW3 q)) =
        eval u (ZFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)) (i.succAbove q)) := by
      unfold oneStepUpSer
      rw [dite_eq_right (by omega), ite_eq_left hw4, hmiss]
      exact coeff_one_oneStepLowerZ hMA hΔ hα hA u (i.succAbove q)
    rw [hc1q]

private theorem coeff_one_oneStepUpASer [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (u : Cube.InitialData 4 K) (i : Fin 5) :
    PowerSeries.coeff 1 (oneStepUpASer P x u i) =
      eval u (LFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P))
        (fun v ↦ eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i) := by
  classical
  unfold oneStepUpASer
  rw [coeff_one_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u i 0, eval_LFormK]
  have htop_c1 : PowerSeries.coeff 1 (oneStepUpSer P x u i 0 top4V) = 0 := by
    unfold oneStepUpSer
    have hw5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
      rw [weight_insertNth_true']; decide
    simp [hw5]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Vertex 4 ↦ weight v ≤ 2)]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hle
    · have hw := weight_insertNth_true' i v
      have hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      congr 1
      simp [oneStepUpSer, hlt4, oneStepCur]
    · rfl
  · have hrest : Finset.univ.filter (fun v : Vertex 4 ↦ ¬ weight v ≤ 2) =
        insert top4V (Finset.univ.image lagW3) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      revert v; decide
    rw [hrest, Finset.sum_insert (by decide), htop_c1, mul_zero, zero_add,
      Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hw4 := weight_insertNth_true_lagW3' i q
    have hmiss := missCoord_insertNth_true_lagW3' i q
    have hc1q : PowerSeries.coeff 1 (oneStepUpSer P x u i 0 (lagW3 q)) =
        eval u (ZFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)) (i.succAbove q)) := by
      unfold oneStepUpSer
      rw [dite_eq_right (by omega), ite_eq_left hw4, hmiss]
      exact coeff_one_oneStepLowerZ hMA hΔ hα hA u (i.succAbove q)
    rw [hc1q]

/-- **All-Degree Order-`ε²` Linear-Form Cross Identity (ALL degrees `d ≤ 16`, BOTH World I & S2):**
for ANY multiaffine `Consistent5 (polyFn P)` over `[Infinite K]` with `allDegDisc P = 0`,
`clearedA1 P = 0`, and `clearedB1 P = 0`, at EVERY `x : Fin 4 → K` with
`α(midTriple x) ≠ 0` and `A(x) ≠ 0`, setting
`g v := eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)`,
`h0 v := eval (oneStepProfY P x 0) (pderiv v P)`, and
`h1 v := eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))`,
we have the exact polynomial cross identity in `MvPolynomial (Cube.InitialVertex 4) K`:
`LFormK g h0 i * LFormK g h1 l = LFormK g h0 l * LFormK g h1 i` for all `i, l : Fin 5`! -/
theorem allDeg_oneStep_order2_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (i l : Fin 5) :
    let g : Vertex 4 → K := fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)
    let h0 : Vertex 4 → K := fun v ↦ eval (oneStepProfY P x 0) (pderiv v P)
    let h1 : Vertex 4 → K := fun v ↦ eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    LFormK g h0 i * LFormK g h1 l = LFormK g h0 l * LFormK g h1 i := by
  intro g h0 h1
  have hAx1 : eval (shift4Val P x) (allDegA P) = 0 := by
    have h0' := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
  have hBx1 : eval (shift4Val P x) (allDegB P) = 0 := by
    have h0' := congrArg (MvPolynomial.eval x) hB1
    rw [eval_clearedB1 P x hα, map_zero] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
  refine MvPolynomial.funext fun u ↦ ?_
  rw [map_mul, map_mul]
  have hser := congrArg (PowerSeries.coeff 2) (allDeg_oneStep_series_cross_eq hMA hc hA u i l 0)
  have hc0B (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpBSer P x u j 0) = 0 := by
    unfold oneStepUpBSer
    rw [coeff_zero_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u j 0,
      eval_oneStepProfY_eq hMA, hAx1, hBx1]; ring
  have hc0A (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpASer P x u j) = 0 := by
    unfold oneStepUpASer
    rw [coeff_zero_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u j 0,
      eval_pderiv_top4V_oneStepProfY hMA, hAx1]
  have hmul2 (F G : PowerSeries K) (hF0 : PowerSeries.coeff 0 F = 0) (hG0 : PowerSeries.coeff 0 G = 0) :
      PowerSeries.coeff 2 (F * G) = PowerSeries.coeff 1 F * PowerSeries.coeff 1 G := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [hF0, hG0]
  rw [hmul2 _ _ (hc0B i) (hc0A l), hmul2 _ _ (hc0B l) (hc0A i),
    coeff_one_oneStepUpBSer hMA hΔ hα hA u i 0, coeff_one_oneStepUpBSer hMA hΔ hα hA u l 0,
    coeff_one_oneStepUpASer hMA hΔ hα hA u i, coeff_one_oneStepUpASer hMA hΔ hα hA u l] at hser
  exact hser

/-- **All-Degree 1-Step Shifted-Product Rank Dichotomy (`d ≤ 16`, World I & S2):**
for ANY multiaffine `Consistent5 (polyFn P)` with `allDegDisc P = 0`, `clearedA1 P = 0`,
`clearedB1 P = 0`, at every `x : Fin 4 → K` with `α(midTriple x) ≠ 0` and `A(x) ≠ 0`:
- **Either (Rank ≥ 2):** there exists `c : K` such that ALL FIVE first-order upper linear forms
  at `Y_c = oneStepProfY P x (-c)` vanish (`∀ i, LFormK g (fun v ↦ eval (oneStepProfY P x (-c)) (pderiv v P)) i = 0`),
  AND for every `u : Cube.InitialData 4 K` the exact **order-`ε³` cross identity** holds:
  `PowerSeries.coeff 2 (oneStepUpBSer P x u i (-c)) * eval u (LFormK g h1 l) =
   PowerSeries.coeff 2 (oneStepUpBSer P x u l (-c)) * eval u (LFormK g h1 i)`;
- **Or (Rank ≤ 1):** all five `LFormK g h1 i` lie in a 1-dimensional span AND at most one
  `k : Fin 4` satisfies `h1 bot4V - g (singV k) * h1 (lagW3 k) ≠ 0`! -/
theorem allDeg_oneStep_rank_dichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0) :
    let g : Vertex 4 → K := fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    (∃ c : K,
      (∀ i : Fin 5, LFormK g (fun v ↦ eval (oneStepProfY P x (-c)) (pderiv v P)) i = 0) ∧
      (∀ (u : Cube.InitialData 4 K) (i l : Fin 5),
        PowerSeries.coeff 2 (oneStepUpBSer P x u i (-c)) * eval u (LFormK g h1 l) =
        PowerSeries.coeff 2 (oneStepUpBSer P x u l (-c)) * eval u (LFormK g h1 i))) ∨
    ((∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
        ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀) ∧
     ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ →
       (h1 bot4V - g (singV k₁) * h1 (lagW3 k₁) ≠ 0) →
       (h1 bot4V - g (singV k₂) * h1 (lagW3 k₂) ≠ 0) → False) := by
  intro g h1
  let h0 : Vertex 4 → K := fun v ↦ eval (oneStepProfY P x 0) (pderiv v P)
  have hcross : ∀ i l : Fin 5, LFormK g h0 i * LFormK g h1 l = LFormK g h0 l * LFormK g h1 i :=
    fun i l ↦ allDeg_oneStep_order2_cross_eq hMA hc hΔ hA1 hB1 hα hA i l
  by_cases hrank1 : ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀
  · right
    exact ⟨hrank1, fun k₁ k₂ hk hd₁ hd₂ ↦ at_most_one_defect_of_rank_le_one g h1 hrank1 hk hd₁ hd₂⟩
  · left
    -- Since rank ≥ 2, there exist `i₁, i₂` with `L_{i₁} ≠ 0` and `∀ s, L_{i₂} ≠ C s * L_{i₁}`!
    have hex_i1 : ∃ i₁ : Fin 5, LFormK g h1 i₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrank1 ⟨0, fun _ ↦ 0, fun i ↦ by rw [hall i]; simp⟩
    obtain ⟨i₁, hi₁⟩ := hex_i1
    have hex_i2 : ∃ i₂ : Fin 5, ∀ s : K, LFormK g h1 i₂ ≠ C s * LFormK g h1 i₁ := by
      by_contra hall; push Not at hall
      choose s hs using hall
      exact hrank1 ⟨LFormK g h1 i₁, s, hs⟩
    obtain ⟨i₂, hi₂⟩ := hex_i2
    -- Apply `linearInit_cross_eq_cases` to `(i₁, i₂)` to extract the unique `c : K`!
    have hcr12 : LFormK g h1 i₁ * LFormK g h0 i₂ = LFormK g h1 i₂ * LFormK g h0 i₁ := by
      linear_combination -(hcross i₁ i₂)
    rcases linearInit_cross_eq_cases (LFormK_isLinear g h1 i₁) (LFormK_isLinear g h1 i₂)
        (LFormK_isLinear g h0 i₁) (LFormK_isLinear g h0 i₂) hi₁ hcr12 with ⟨c, hc1, hc2⟩ | ⟨s, hs, _⟩
    · -- Show `LFormK g h0 i = C c * LFormK g h1 i` for ALL `i : Fin 5`!
      have hall_c (i : Fin 5) : LFormK g h0 i = C c * LFormK g h1 i := by
        have h1 : LFormK g h1 i₁ * (LFormK g h0 i - C c * LFormK g h1 i) = 0 := by
          linear_combination -(hcross i₁ i) + LFormK g h1 i * hc1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hi₁)
      have hpderiv_shift (v : Vertex 4) (hv : v ≠ top4V) :
          eval (oneStepProfY P x (-c)) (pderiv v P) = h0 v - c * h1 v := by
        have hlin := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le v top4V P).trans (hMA top4V))
          (oneStepProfY P x 0) (-c)
        rw [oneStepProfY_update_top, oneStepProfY_update_top] at hlin
        have hcomm : pderiv top4V (pderiv v P) = pderiv v (pderiv top4V P) := by
          ext m; rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
          have h1 : (m + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) v = m v := by
            rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hv), add_zero]
          have h2 : (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = m top4V := by
            rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hv, add_zero]
          rw [h1, h2, add_right_comm]; ring
        rw [hcomm] at hlin
        change _ = eval (oneStepProfY P x 0) (pderiv v P) -
          c * eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
        linear_combination hlin
      have hL_zero (i : Fin 5) :
          LFormK g (fun v ↦ eval (oneStepProfY P x (-c)) (pderiv v P)) i = 0 := by
        rw [LFormK_congr g _ (fun v ↦ h0 v - c * h1 v) i hpderiv_shift,
          LFormK_sub, LFormK_smul, hall_c i, sub_self]
      refine ⟨c, hL_zero, fun u i l ↦ ?_⟩
      -- Extract `PowerSeries.coeff 3` of `allDeg_oneStep_series_cross_eq ... (-c)`!
      have hAx1 : eval (shift4Val P x) (allDegA P) = 0 := by
        have h0' := congrArg (MvPolynomial.eval x) hA1
        rw [eval_clearedA1 P x hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
      have hBx1 : eval (shift4Val P x) (allDegB P) = 0 := by
        have h0' := congrArg (MvPolynomial.eval x) hB1
        rw [eval_clearedB1 P x hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
      have hc0B (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpBSer P x u j (-c)) = 0 := by
        unfold oneStepUpBSer
        rw [coeff_zero_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u j (-c),
          eval_oneStepProfY_eq hMA, hAx1, hBx1]; ring
      have hc1B (j : Fin 5) : PowerSeries.coeff 1 (oneStepUpBSer P x u j (-c)) = 0 := by
        rw [coeff_one_oneStepUpBSer hMA hΔ hα hA u j (-c), hL_zero j, map_zero]
      have hc0A (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpASer P x u j) = 0 := by
        unfold oneStepUpASer
        rw [coeff_zero_eval₂_PS, coeff_zero_oneStepUpSer hMA hΔ hα hA u j 0,
          eval_pderiv_top4V_oneStepProfY hMA, hAx1]
      have hmul3 (F G : PowerSeries K) (hF0 : PowerSeries.coeff 0 F = 0)
          (hF1 : PowerSeries.coeff 1 F = 0) (hG0 : PowerSeries.coeff 0 G = 0) :
          PowerSeries.coeff 3 (F * G) = PowerSeries.coeff 2 F * PowerSeries.coeff 1 G := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ]
        simp [hF0, hF1, hG0]
      have hser3 := congrArg (PowerSeries.coeff 3) (allDeg_oneStep_series_cross_eq hMA hc hA u i l (-c))
      rw [hmul3 _ _ (hc0B i) (hc1B i) (hc0A l), hmul3 _ _ (hc0B l) (hc1B l) (hc0A i),
        coeff_one_oneStepUpASer hMA hΔ hα hA u l, coeff_one_oneStepUpASer hMA hΔ hα hA u i] at hser3
      exact hser3
    · exact absurd hs (hi₂ s)

end AllDegOneStepJet

end IntegrableSystems.BHCC.GlobalO1Branch2
