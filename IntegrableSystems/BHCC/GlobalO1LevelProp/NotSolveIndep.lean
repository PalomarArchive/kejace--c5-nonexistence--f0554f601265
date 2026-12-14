module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.LevelIdealMain
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Single-Vertex Solve Non-Independence & Exact Boxed Golden Difference Identity (`d ≤ 16`)

This module establishes the foundational pure-kernel all-degree (`d ≤ 16`) obstructions for
closing the proportional & one-sided vanishing strata (Strata 1, 2, 5a, 5b) of Branch II
Subcase II.1 (`layerPoly P = 0`):

1. **All-degree UFD Single-Vertex Non-Independence (`not_solve_indep_of_vertex`):**
   For ANY irreducible, full-support, multiaffine `P : MvPolynomial (Vertex 4) K` over an
   infinite field `K` and ANY vertex `v₀ ≠ top4V`, the top-vertex rational solve `-B / A`
   CANNOT be independent of `X v₀`! Equivalently, the Wronskian polynomial
   `solveWronskian P v₀ = B * ∂_{v₀} A - ∂_{v₀} B * A` is NONZERO!
2. **Exact Slot-Splitting of `homog4` (`homog4_split_slot`):**
   Over ANY commutative `K`-algebra, `homog4 Q n d` splits affinely in `(d v₀, n v₀)` at any
   single vertex `v₀ : Vertex 4`.
3. **Exact Boxed Golden Difference Identity (`golden_diff_boxed_A`, `golden_diff_boxed_B`):**
   For ANY pair of distinct faces `k₁ ≠ k₂ : Fin 5`, factoring `upperB4 Q k₁, upperA4 Q k₁`
   and `upperB4 Q k₂, upperA4 Q k₂` in the unique shared weight-3 edge `wEdge5 k₁ k₂ hne`
   yields the exact polynomial identities in `MvPolynomial (InitialVertex 4) K`:
   `(W₁ * Ω₂) * (upperA4 Q k₂) ^ 2 = (W₂ * Ω₁) * (upperA4 Q k₁) ^ 2`,
   `(W₁ * Ω₂) * (upperB4 Q k₂) ^ 2 = (W₂ * Ω₁) * (upperB4 Q k₁) ^ 2`,
   where `W₁, W₂, Ω₁, Ω₂` are 100% independent of `X (wEdge5 k₁ k₂ hne)` and ALL FOUR are
   **NONZERO** for every `AllDegCandidate P`!
4. **Unconditional Theorem 1 (`midA_and_midB_eq_zero_of_exactTopProp`):**
   For EVERY `AllDegCandidate P` with `layerPoly P = 0`, `topA P ≢ 0`, and exact weight-3
   proportionality `topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂`:
   BOTH `midA P x₁ x₂ c = 0` AND `midB P x₁ x₂ c = 0` identically on `K⁶`!
5. **Unconditional Stratum-2 `deg1..deg6` Exclusion (`not_deg1_factor_nonconst`):**
   If `topA` and `topB` share a 2-variable linear factor `(X i₀ - X i₁)` with nonconstant
   quotient `F_B / F_A` in the remaining two variables, the exact same Boxed Golden
   Difference engine yields `False` in all degrees `d ≤ 16`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## Section 1: Single-vertex UFD non-independence & Wronskian nonvanishing -/

section SingleVertexUFD

variable {K : Type*} [Field K]

/-- Substituting a single variable `v₀ ≠ top4V` by a constant commutes with `pderiv top4V`. -/
private theorem pderiv_top4V_aeval_single {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V) (c : K)
    (Q : MvPolynomial (Vertex 4) K) :
    pderiv top4V (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c)) Q) =
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c))
        (pderiv top4V Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
    by_cases hw : w = v₀
    · subst hw
      simp [Function.update_self, pderiv_X, Pi.single_eq_of_ne hv₀]
    · rw [Function.update_of_ne hw]
      by_cases ht : w = top4V
      · subst ht; simp [pderiv_X]
      · simp [pderiv_X, Pi.single_eq_of_ne ht]

/-- After replacing `X v₀` by `C c`, the resulting polynomial has `degreeOf v₀ = 0`. -/
private theorem degreeOf_aeval_single_eq_zero (v₀ : Vertex 4) (c : K)
    (Q : MvPolynomial (Vertex 4) K) :
    (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c)) Q).degreeOf v₀ = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hle := degreeOf_add_le v₀
      (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c)) p)
      (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c)) q)
    rw [map_add]
    omega
  | mul_X p w ih =>
    rw [map_mul, aeval_X]
    by_cases hw : w = v₀
    · subst hw
      rw [Function.update_self]
      have hle := degreeOf_mul_le w
        (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) w (C c)) p) (C c)
      rw [degreeOf_C] at hle
      omega
    · rw [Function.update_of_ne hw]
      have hle := degreeOf_mul_le v₀
        (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C c)) p) (X w)
      have hx0 : (X w : MvPolynomial (Vertex 4) K).degreeOf v₀ = 0 :=
        MvPolynomial.degreeOf_X_of_ne (Ne.symm hw)
      omega

private theorem degreeOf_eq_zero_of_forall_support {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {v : σ} (h : ∀ m ∈ p.support, m v = 0) :
    p.degreeOf v = 0 := by
  rw [degreeOf_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by simp [h m hm])

/-- If `P` is multiaffine and `top4V ∈ P.vars`, then `pderiv top4V P ≠ 0`. -/
theorem pderiv_top4V_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    pderiv top4V P ≠ 0 := by
  intro h0
  have hdeg := mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V)
  have hex : ∃ m ∈ P.support, m top4V ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdeg (degreeOf_eq_zero_of_forall_support hall)
  obtain ⟨m, hmP, hm_nz⟩ := hex
  have hm_le : m top4V ≤ 1 := (monomial_le_degreeOf top4V hmP).trans (hMA top4V)
  have hm1 : m top4V = 1 := by omega
  have hc : (pderiv top4V P).coeff (m - Finsupp.single top4V 1) = 0 := by rw [h0]; rfl
  rw [coeff_pderiv] at hc
  have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [hm1]
    · simp [hv]
  rw [hadd] at hc
  have hsub0 : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by simp [hm1]
  rw [hsub0, Nat.cast_zero, zero_add, mul_one] at hc
  exact (mem_support_iff.mp hmP) hc

/-- `pderiv v P` has `degreeOf v = 0` when `P` is multiaffine. -/
theorem degreeOf_pderiv_self_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v : Vertex 4) :
    (pderiv v P).degreeOf v = 0 := by
  apply degreeOf_eq_zero_of_forall_support
  intro m hm
  have hmP : m + Finsupp.single v 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hle := (monomial_le_degreeOf v hmP).trans (hMA v)
  simp at hle
  omega

/-- **All-degree UFD Single-Vertex Non-Independence (`d ≤ 16`)**:
For ANY irreducible, full-support, multiaffine polynomial `P : MvPolynomial (Vertex 4) K`
over an infinite field `K` and ANY vertex `v₀ ≠ top4V`, the top-vertex rational solve `-B / A`
CANNOT be independent of `X v₀`! -/
theorem not_solve_indep_of_vertex [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V)
    (hindep : ∀ f u₀ : Vertex 4 → K, (∀ v : Vertex 4, v ≠ v₀ → u₀ v = f v) →
      eval f (pderiv top4V P) * eval u₀ P = eval u₀ (pderiv top4V P) * eval f P) :
    False := by
  classical
  have hA_ne : pderiv top4V P ≠ 0 := pderiv_top4V_ne_zero hFS hMA
  obtain ⟨u₀, hu₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_ne
  let subOn : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ (C (u₀ v₀)))
  let A_on : MvPolynomial (Vertex 4) K := subOn (pderiv top4V P)
  let P_on : MvPolynomial (Vertex 4) K := subOn P
  have heval_sub (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
      eval f (subOn Q) = eval (Function.update f v₀ (u₀ v₀)) Q := by
    rw [eval_aeval_eq]
    congr 2; funext w
    by_cases hw : w = v₀
    · subst hw; simp
    · simp [hw]
  have hAon_ne : A_on ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval u₀) h0
    rw [heval_sub, map_zero, Function.update_eq_self] at hev
    exact hu₀ hev
  have hPon_ne : P_on ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv top4V) h0
    rw [map_zero] at hpd
    exact hAon_ne (by simpa only [P_on, A_on, subOn, pderiv_top4V_aeval_single hv₀] using hpd)
  have hpoly_eq : pderiv top4V P * P_on = A_on * P := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Vertex 4) K))
      one_ne_zero (fun f _ ↦ ?_) |> sub_eq_zero.mp
    simp only [map_sub, map_mul]
    dsimp only [P_on, A_on]
    rw [heval_sub, heval_sub]
    exact sub_eq_zero.mpr (hindep f (Function.update f v₀ (u₀ v₀)) (fun v hv ↦ Function.update_of_ne hv _ _))
  have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hdvd : P ∣ pderiv top4V P * P_on := ⟨A_on, by rw [hpoly_eq, mul_comm]⟩
  rcases hprime.dvd_or_dvd hdvd with ⟨R, hR⟩ | ⟨R, hR⟩
  · have hR_ne : R ≠ 0 := fun h0 ↦ hA_ne (by rw [hR, h0, mul_zero])
    have hdeg_A : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero hMA top4V
    have hdeg_mul := degreeOf_mul_eq hIrr.ne_zero hR_ne (n := top4V)
    have hdeg_P := mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V)
    rw [← hR, hdeg_A] at hdeg_mul
    omega
  · have hR_ne : R ≠ 0 := fun h0 ↦ hPon_ne (by rw [hR, h0, mul_zero])
    have hdeg_Pon : P_on.degreeOf v₀ = 0 := degreeOf_aeval_single_eq_zero v₀ (u₀ v₀) P
    have hdeg_mul := degreeOf_mul_eq hIrr.ne_zero hR_ne (n := v₀)
    have hdeg_P := mem_vars_iff_degreeOf_ne_zero.mp (hFS v₀)
    rw [← hR, hdeg_Pon] at hdeg_mul
    omega

/-- The top-free polynomial `B = P|_{top4V = 0}` of `P`. -/
noncomputable def topFreeB (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0)) P

theorem eval_topFreeB (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (topFreeB P) = eval (Function.update f top4V 0) P := by
  unfold topFreeB
  rw [eval_aeval_eq]
  congr 2; funext w
  by_cases hw : w = top4V
  · subst hw; simp
  · simp [hw]

theorem eval_top_decomp {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) :
    eval f P = f top4V * eval f (pderiv top4V P) + eval f (topFreeB P) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
  rw [Function.update_eq_self] at h1
  rw [eval_topFreeB]
  linear_combination h1

theorem eval_pderiv_of_isMultiAffine {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : Vertex 4) (f : Vertex 4 → K) :
    eval f (pderiv v Q) = eval (Function.update f v 1) Q - eval (Function.update f v 0) Q := by
  have h1 := eval_update_of_degreeOf_le_one (hMA v) f 1
  linear_combination -h1

theorem isMultiAffine_topFreeB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    IsMultiAffine (topFreeB P) := by
  intro v
  unfold topFreeB
  by_cases hv : v = top4V
  · subst hv
    have h0 := degreeOf_aeval_single_eq_zero top4V (0 : K) P
    simpa using h0.le.trans (Nat.zero_le 1)
  · classical
    rw [eq_sum_sqExp_of_multiaffine hMA, map_sum]
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_C_mul_le _ v _).trans ?_
    let φ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0))
    by_cases hT : top4V ∈ S
    · have hp0 : (∏ u ∈ S, φ (X u)) = 0 :=
        Finset.prod_eq_zero hT (by simp [φ])
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hp0, degreeOf_zero]; exact Nat.zero_le 1
    · have hpeq : (∏ u ∈ S, φ (X u)) = ∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K) :=
        Finset.prod_congr rfl fun u hu ↦ by
          have hun : u ≠ top4V := fun h ↦ hT (h ▸ hu)
          simp [φ, hun]
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hpeq, ← monomial_sqExp, degreeOf_monomial_eq _ _ one_ne_zero, sqExp_apply]
      split_ifs <;> omega

theorem isMultiAffine_pderiv_top4V {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    IsMultiAffine (pderiv top4V P) :=
  fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)

/-- The solve Wronskian `W_{v₀}(P) = B * ∂_{v₀} A - ∂_{v₀} B * A` in `MvPolynomial (Vertex 4) K`. -/
noncomputable def solveWronskian (P : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4) :
    MvPolynomial (Vertex 4) K :=
  topFreeB P * pderiv v₀ (pderiv top4V P) - pderiv v₀ (topFreeB P) * pderiv top4V P

/-- For ANY irreducible, full-support, multiaffine `P` and ANY `v₀ ≠ top4V`,
`solveWronskian P v₀ ≠ 0`! -/
theorem solveWronskian_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V) :
    solveWronskian P v₀ ≠ 0 := by
  intro h0
  apply not_solve_indep_of_vertex hIrr hFS hMA hv₀
  intro f u₀ hagree
  have hBMA := isMultiAffine_topFreeB hMA
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hfeq : u₀ = Function.update f v₀ (u₀ v₀) := by
    funext w; by_cases hw : w = v₀
    · subst hw; simp
    · rw [Function.update_of_ne hw]; exact hagree w hw
  rw [eval_top_decomp hMA f, eval_top_decomp hMA u₀, hfeq, Function.update_of_ne hv₀.symm]
  have hAf := eval_update_of_degreeOf_le_one (hAMA v₀) f (f v₀)
  rw [Function.update_eq_self] at hAf
  have hAu := eval_update_of_degreeOf_le_one (hAMA v₀) f (u₀ v₀)
  have hBf := eval_update_of_degreeOf_le_one (hBMA v₀) f (f v₀)
  rw [Function.update_eq_self] at hBf
  have hBu := eval_update_of_degreeOf_le_one (hBMA v₀) f (u₀ v₀)
  have hW0 : eval (Function.update f v₀ 0) (solveWronskian P v₀) = 0 := by rw [h0, map_zero]
  simp only [solveWronskian, map_sub, map_mul] at hW0
  have hdA0 : eval (Function.update f v₀ 0) (pderiv v₀ (pderiv top4V P)) =
      eval f (pderiv v₀ (pderiv top4V P)) := by
    rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]
    simp only [Function.update_idem]
  rw [hdA0] at hW0
  have hdB0 : eval (Function.update f v₀ 0) (pderiv v₀ (topFreeB P)) =
      eval f (pderiv v₀ (topFreeB P)) := by
    rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]
    simp only [Function.update_idem]
  rw [hdB0] at hW0
  rw [hAf, hAu, hBf, hBu]
  linear_combination (f v₀ - u₀ v₀) * hW0

/-- `eval (update f top4V c) P = 0` cannot hold identically for any scalar `c : K` when `P` is
irreducible, full-support, and multiaffine! -/
theorem not_eval_top4V_const_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) (c : K) :
    ¬ (∀ f : Vertex 4 → K, eval (Function.update f top4V c) P = 0) := by
  intro hall
  apply not_solve_indep_of_vertex hIrr hFS hMA (v₀ := bot4V) (by decide)
  intro f u₀ hagree
  have htop : u₀ top4V = f top4V := hagree top4V (by decide)
  have hf := eval_top_decomp hMA f
  have hu := eval_top_decomp hMA u₀
  have hfc := eval_top_decomp hMA (Function.update f top4V c)
  have huc := eval_top_decomp hMA (Function.update u₀ top4V c)
  rw [hall f] at hfc; rw [hall u₀] at huc
  simp only [Function.update_self, eval_topFreeB, Function.update_idem] at hfc huc
  have hAf : eval (Function.update f top4V c) (pderiv top4V P) = eval f (pderiv top4V P) := by
    rw [eval_pderiv_of_isMultiAffine hMA, eval_pderiv_of_isMultiAffine hMA]; simp
  have hAu : eval (Function.update u₀ top4V c) (pderiv top4V P) = eval u₀ (pderiv top4V P) := by
    rw [eval_pderiv_of_isMultiAffine hMA, eval_pderiv_of_isMultiAffine hMA]; simp
  rw [hAf] at hfc; rw [hAu] at huc
  have hBf : eval f (topFreeB P) = -c * eval f (pderiv top4V P) := by
    rw [eval_topFreeB]; linear_combination -hfc
  have hBu : eval u₀ (topFreeB P) = -c * eval u₀ (pderiv top4V P) := by
    rw [eval_topFreeB]; linear_combination -huc
  rw [hf, hu, hBf, hBu, htop]; ring

end SingleVertexUFD

/-! ## Section 2: Exact slot-splitting of `homog4` & Boxed Golden Difference Identity -/

section BoxedGoldenDiff

variable {K : Type*} [Field K]

/-- **Exact affine slot-splitting of `homog4`** at any single vertex `v₀ : Vertex 4`,
valid over ANY commutative `K`-algebra `A` with ZERO hypotheses on `Q`! -/
theorem homog4_split_slot {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Cube.Vertex 4 → K) → K) (n d : Cube.Vertex 4 → A) (v₀ : Cube.Vertex 4) :
    homog4 Q n d =
      d v₀ * homog4 Q (Function.update n v₀ 0) (Function.update d v₀ 1) +
      n v₀ * homog4 Q (Function.update n v₀ 1) (Function.update d v₀ 0) := by
  classical
  simp only [homog4, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hv : v₀ ∈ S
  · have hvc : v₀ ∉ Sᶜ := by simp [hv]
    have hzero : (∏ v ∈ S, Function.update n v₀ 0 v) = 0 :=
      Finset.prod_eq_zero hv (by simp)
    rw [hzero, zero_mul, mul_zero, mul_zero, zero_add]
    have hS1 : (∏ v ∈ S, n v) = n v₀ * ∏ v ∈ S.erase v₀, n v :=
      (Finset.mul_prod_erase S n hv).symm
    have hS1' : (∏ v ∈ S, Function.update n v₀ 1 v) = ∏ v ∈ S.erase v₀, n v := by
      rw [← Finset.mul_prod_erase S _ hv, Function.update_self, one_mul]
      exact Finset.prod_congr rfl fun v hve ↦ Function.update_of_ne (Finset.mem_erase.mp hve).1 _ _
    have hSc' : (∏ v ∈ Sᶜ, (Function.update d v₀ 0 v - Function.update n v₀ 1 v)) =
        ∏ v ∈ Sᶜ, (d v - n v) :=
      Finset.prod_congr rfl fun v hvm ↦ by
        have hne : v ≠ v₀ := fun h ↦ hvc (by rw [← h]; exact hvm)
        simp [hne]
    rw [hS1, hS1', hSc']; ring
  · have hvc : v₀ ∈ Sᶜ := by simp [hv]
    have hS0 : (∏ v ∈ S, Function.update n v₀ 0 v) = ∏ v ∈ S, n v :=
      Finset.prod_congr rfl fun v hvm ↦ Function.update_of_ne (fun h ↦ hv (by rw [← h]; exact hvm)) _ _
    have hS1 : (∏ v ∈ S, Function.update n v₀ 1 v) = ∏ v ∈ S, n v :=
      Finset.prod_congr rfl fun v hvm ↦ Function.update_of_ne (fun h ↦ hv (by rw [← h]; exact hvm)) _ _
    have hSc : (∏ v ∈ Sᶜ, (d v - n v)) = (d v₀ - n v₀) * ∏ v ∈ Sᶜ.erase v₀, (d v - n v) :=
      (Finset.mul_prod_erase Sᶜ (fun v ↦ d v - n v) hvc).symm
    have hSc0 : (∏ v ∈ Sᶜ, (Function.update d v₀ 1 v - Function.update n v₀ 0 v)) =
        ∏ v ∈ Sᶜ.erase v₀, (d v - n v) := by
      rw [← Finset.mul_prod_erase Sᶜ _ hvc, Function.update_self, Function.update_self, sub_zero, one_mul]
      exact Finset.prod_congr rfl fun v hve ↦ by
        have hne := (Finset.mem_erase.mp hve).1
        simp [hne]
    have hSc1 : (∏ v ∈ Sᶜ, (Function.update d v₀ 0 v - Function.update n v₀ 1 v)) =
        -(∏ v ∈ Sᶜ.erase v₀, (d v - n v)) := by
      rw [← Finset.mul_prod_erase Sᶜ _ hvc, Function.update_self, Function.update_self, zero_sub,
        neg_one_mul]
      congr 1
      exact Finset.prod_congr rfl fun v hve ↦ by
        have hne := (Finset.mem_erase.mp hve).1
        simp [hne]
    rw [hS0, hS1, hSc, hSc0, hSc1]; ring

/-- Index `m : Fin 4` such that `k₁.succAbove m = k₂` (for `k₁ ≠ k₂ : Fin 5`). -/
def slotOfFace (k₁ k₂ : Fin 5) : Fin 4 :=
  if h : k₂.val < k₁.val then ⟨k₂.val, by omega⟩ else ⟨k₂.val - 1, by omega⟩

theorem succAbove_slotOfFace {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    k₁.succAbove (slotOfFace k₁ k₂) = k₂ := by
  revert k₁ k₂ hne; decide

/-- The unique weight-3 initial vertex of the 5-cube having `false` at `k₁` and `k₂` (`k₁ ≠ k₂`)
and `true` at the other three coordinates. -/
def wEdge5 (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) : Cube.InitialVertex 4 :=
  ⟨fun i ↦ decide (i ≠ k₁ ∧ i ≠ k₂), by revert k₁ k₂ hne; decide⟩

theorem wEdge5_symm (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    wEdge5 k₁ k₂ hne = wEdge5 k₂ k₁ hne.symm := by
  apply Subtype.ext; funext i; simp [wEdge5, and_comm]

theorem lowerInit_lagW3_slotOfFace (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    lowerInit k₂ (lagW3 (slotOfFace k₂ k₁)) (lagW3_ne_top4V _) = wEdge5 k₁ k₂ hne := by
  apply Subtype.ext; revert k₁ k₂ hne; decide

theorem insertNth_true_lagW3_slotOfFace_weight (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    Cube.weight (Fin.insertNth k₁ true (lagW3 (slotOfFace k₁ k₂))) = 4 := by
  revert k₁ k₂ hne; decide

theorem missCoord_insertNth_true_lagW3_slotOfFace (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    missCoord (Fin.insertNth k₁ true (lagW3 (slotOfFace k₁ k₂))) = k₂ := by
  revert k₁ k₂ hne; decide

/-- `wEdge5 k₁ k₂ hne` does NOT lie in lower face `j` for any `j ∉ {k₁, k₂}`! -/
theorem wEdge5_ne_lowerInit_of_ne {k₁ k₂ j : Fin 5} (hne : k₁ ≠ k₂)
    (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) (v : Vertex 4) (hv : v ≠ top4V) :
    lowerInit j v hv ≠ wEdge5 k₁ k₂ hne := by
  intro heq
  have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ w.1 j) heq
  simp [lowerInit, wEdge5, hj1, hj2] at h1

/-- `wEdge5 k₁ k₂ hne` does NOT lie in weights 0, 1, 2 of upper face `k₁`! -/
theorem wEdge5_ne_upperInit {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (v : Vertex 4)
    (hw : Cube.weight (Fin.insertNth k₁ true v) < 4) :
    (⟨Fin.insertNth k₁ true v, hw⟩ : Cube.InitialVertex 4) ≠ wEdge5 k₁ k₂ hne := by
  intro heq
  have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ w.1 k₁) heq
  simp [wEdge5] at h1

/-- The 4 upper-face slot-split polynomials `(B₀, B₁, A₀, A₁)` of face `k₁` at slot `v₀ = lagW3 (slotOfFace k₁ k₂)`:
`upperB4 Q k₁ = lowerA4 Q k₂ * upperB0 Q k₁ k₂ - lowerB4 Q k₂ * upperB1 Q k₁ k₂`
and `upperA4 Q k₁ = lowerA4 Q k₂ * upperA0 Q k₁ k₂ - lowerB4 Q k₂ * upperA1 Q k₁ k₂`. -/
noncomputable def upperB0 (Q : (Vertex 4 → K) → K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  homog4 Q (Function.update (upperN4 Q 0 k₁) (lagW3 (slotOfFace k₁ k₂)) 0)
    (Function.update (upperD4 Q 1 k₁) (lagW3 (slotOfFace k₁ k₂)) 1)

noncomputable def upperB1 (Q : (Vertex 4 → K) → K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  homog4 Q (Function.update (upperN4 Q 0 k₁) (lagW3 (slotOfFace k₁ k₂)) 1)
    (Function.update (upperD4 Q 1 k₁) (lagW3 (slotOfFace k₁ k₂)) 0)

noncomputable def upperA0 (Q : (Vertex 4 → K) → K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  homog4 Q (Function.update (upperN4 Q 1 k₁) (lagW3 (slotOfFace k₁ k₂)) 0)
    (Function.update (upperD4 Q 0 k₁) (lagW3 (slotOfFace k₁ k₂)) 1)

noncomputable def upperA1 (Q : (Vertex 4 → K) → K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  homog4 Q (Function.update (upperN4 Q 1 k₁) (lagW3 (slotOfFace k₁ k₂)) 1)
    (Function.update (upperD4 Q 0 k₁) (lagW3 (slotOfFace k₁ k₂)) 0)

theorem upperB4_split_edge (Q : (Vertex 4 → K) → K) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    upperB4 Q k₁ = lowerA4 Q k₂ * upperB0 Q k₁ k₂ - lowerB4 Q k₂ * upperB1 Q k₁ k₂ := by
  unfold upperB4 upperB0 upperB1
  rw [homog4_split_slot Q _ _ (lagW3 (slotOfFace k₁ k₂))]
  have hw4 := insertNth_true_lagW3_slotOfFace_weight k₁ k₂ hne
  have hm := missCoord_insertNth_true_lagW3_slotOfFace k₁ k₂ hne
  have hN : upperN4 Q 0 k₁ (lagW3 (slotOfFace k₁ k₂)) = -lowerB4 Q k₂ := by
    simp [upperN4, hw4, hm]
  have hD : upperD4 Q 1 k₁ (lagW3 (slotOfFace k₁ k₂)) = lowerA4 Q k₂ := by
    simp [upperD4, hw4, hm]
  rw [hN, hD]; ring

theorem upperA4_split_edge (Q : (Vertex 4 → K) → K) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    upperA4 Q k₁ = lowerA4 Q k₂ * upperA0 Q k₁ k₂ - lowerB4 Q k₂ * upperA1 Q k₁ k₂ := by
  unfold upperA4 upperA0 upperA1
  rw [homog4_split_slot Q _ _ (lagW3 (slotOfFace k₁ k₂))]
  have hw4 := insertNth_true_lagW3_slotOfFace_weight k₁ k₂ hne
  have hm := missCoord_insertNth_true_lagW3_slotOfFace k₁ k₂ hne
  have hN : upperN4 Q 1 k₁ (lagW3 (slotOfFace k₁ k₂)) = -lowerB4 Q k₂ := by
    simp [upperN4, hw4, hm]
  have hD : upperD4 Q 0 k₁ (lagW3 (slotOfFace k₁ k₂)) = lowerA4 Q k₂ := by
    simp [upperD4, hw4, hm]
  rw [hN, hD]; ring

/-- The upper-face Wronskian `upperW Q k₁ k₂ = B₀ A₁ - B₁ A₀` (independent of `wEdge5 k₁ k₂ hne`!). -/
noncomputable def upperW (Q : (Vertex 4 → K) → K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  upperB0 Q k₁ k₂ * upperA1 Q k₁ k₂ - upperB1 Q k₁ k₂ * upperA0 Q k₁ k₂

/-- The lower-face Wronskian `lowerOmega P k₁ k₂` = `solveWronskian P (lagW3 (slotOfFace k₂ k₁))`
pulled back to lower face `k₂` (100% independent of `wEdge5 k₁ k₂ hne`!). -/
noncomputable def lowerOmega (P : MvPolynomial (Vertex 4) K) (k₁ k₂ : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  aeval (fun v : Vertex 4 ↦ if hv : v = top4V then (0 : MvPolynomial (Cube.InitialVertex 4) K)
    else X (lowerInit k₂ v hv)) (solveWronskian P (lagW3 (slotOfFace k₂ k₁)))

/-- `eval a (lowerA4 Q j)` is independent of `a (wEdge5 k₁ k₂ hne)` whenever `j ∉ {k₁, k₂}`. -/
theorem eval_lowerA4_update_wEdge5_of_ne {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ j : Fin 5} (hne : k₁ ≠ k₂) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂)
    (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (lowerA4 (polyFn P) j) =
      eval a (lowerA4 (polyFn P) j) := by
  have hQ := multiAffine4_polyFn hMA
  rw [eval_lowerA4 hQ, eval_lowerA4 hQ]
  congr 1; funext v
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
  · have hlt := lower4_of_ne_top j hv
    simp only [lower4, ext0, hlt, dite_true]
    exact Function.update_of_ne (wEdge5_ne_lowerInit_of_ne hne hj1 hj2 v hv) _ _

theorem eval_lowerB4_update_wEdge5_of_ne {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ j : Fin 5} (hne : k₁ ≠ k₂) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂)
    (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (lowerB4 (polyFn P) j) =
      eval a (lowerB4 (polyFn P) j) := by
  have hQ := multiAffine4_polyFn hMA
  rw [eval_lowerB4 hQ, eval_lowerB4 hQ]
  congr 1; funext v
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
  · have hlt := lower4_of_ne_top j hv
    simp only [lower4, ext0, hlt, dite_true]
    exact Function.update_of_ne (wEdge5_ne_lowerInit_of_ne hne hj1 hj2 v hv) _ _

private theorem weight_insertNth_true_eq (k₁ : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k₁ true v) = Cube.weight v + 1 := by
  revert k₁ v; decide

private theorem weight_insertNth_true_top4V (k₁ : Fin 5) :
    Cube.weight (Fin.insertNth k₁ true top4V) = 5 := by
  revert k₁; decide

private theorem missCoord_insertNth_true_ne_self (k₁ : Fin 5) (v : Vertex 4)
    (hw4 : Cube.weight (Fin.insertNth k₁ true v) = 4) :
    missCoord (Fin.insertNth k₁ true v) ≠ k₁ := by
  revert k₁ v hw4; decide

private theorem weight_lagW3' (m : Fin 4) : Cube.weight (lagW3 m) = 3 := by
  revert m; decide

private theorem upperN4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (Cube.InitialVertex 4) K)
    (k : Fin 5) : upperN4 Q c k top4V = c := by
  unfold upperN4
  have hw := weight_insertNth_true_top4V k
  simp [hw]

private theorem upperD4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (Cube.InitialVertex 4) K)
    (k : Fin 5) : upperD4 Q c k top4V = c := by
  unfold upperD4
  have hw := weight_insertNth_true_top4V k
  simp [hw]

private theorem upperN4_of_ne_top4V' (Q : (Vertex 4 → K) → K)
    (c₁ c₂ : MvPolynomial (Cube.InitialVertex 4) K) (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperN4 Q c₁ k v = upperN4 Q c₂ k v := by
  unfold upperN4
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp [hw3]
  · simp [hw4]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private theorem upperD4_of_ne_top4V' (Q : (Vertex 4 → K) → K)
    (c₁ c₂ : MvPolynomial (Cube.InitialVertex 4) K) (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperD4 Q c₁ k v = upperD4 Q c₂ k v := by
  unfold upperD4
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp [hw3]
  · simp [hw4]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private theorem homog4_slope4_of_scaled' {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {n d f : Vertex 4 → K} (hnT : n top4V = 1) (hdT : d top4V = 0)
    (hmatch : ∀ v : Vertex 4, v ≠ top4V → n v = d v * f v) :
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q f := by
  have hsp := homog4_split_slot Q (Function.update n top4V 1) (Function.update d top4V 1) top4V
  simp only [Function.update_self, one_mul, Function.update_idem] at hsp
  have h1 : Function.update n top4V 1 = n := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [hnT]
    · simp [hv]
  have h2 : Function.update d top4V 0 = d := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [hdT]
    · simp [hv]
  rw [h1, h2] at hsp
  have hsc1 := homog4_scaled hQ (n := n) (d := Function.update d top4V 1)
    (f := Function.update f top4V 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [hnT]
      · simp [hv, hmatch v hv])
  have hsc0 := homog4_scaled hQ (n := Function.update n top4V 0) (d := Function.update d top4V 1)
    (f := Function.update f top4V 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hmatch v hv])
  have hprod : (∏ v : Vertex 4, Function.update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  rw [hprod] at hsc1 hsc0
  unfold slope4
  linear_combination -hsp + hsc1 - hsc0

private theorem eval_aeval_poly {σ : Type*} (ε : K) (f : σ → Polynomial K) (Q : MvPolynomial σ K) :
    (aeval f Q).eval ε = eval (fun w ↦ (f w).eval ε) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

private theorem degreeOf_rename_le {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {g : σ → τ} (hg : Function.Injective g) (Q : MvPolynomial σ K) (b : τ)
    (hMA : ∀ a : σ, Q.degreeOf a ≤ 1) :
    (rename g Q).degreeOf b ≤ 1 := by
  classical
  rw [Q.as_sum, map_sum]
  refine (degreeOf_sum_le b _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [rename_monomial]
  by_cases hc : Q.coeff d = 0
  · rw [hc, monomial_zero, degreeOf_zero]; exact Nat.zero_le 1
  · rw [degreeOf_monomial_eq _ _ hc]
    by_cases hex : ∃ a : σ, g a = b
    · obtain ⟨a, rfl⟩ := hex
      have hma : Finsupp.mapDomain g d (g a) = d a := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hg.ne hxa]
        · intro ha; simp [Finsupp.notMem_support_iff.mp ha]
      rw [hma]
      exact (monomial_le_degreeOf a hd).trans (hMA a)
    · rw [Finsupp.mapDomain_of_notMem_range]
      · exact Nat.zero_le 1
      · rintro ⟨a, ha⟩; exact hex ⟨a, ha⟩

private theorem missCoord_insertNth_true_lagW3 (k₁ : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k₁ true (lagW3 m)) = k₁.succAbove m := by
  revert k₁ m; decide

/-- Every slot-split coefficient `upperB0, upperB1, upperA0, upperA1` of face `k₁` is
completely independent of `a (wEdge5 k₁ k₂ hne)`! -/
theorem eval_upper_split_update_wEdge5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperB0 (polyFn P) k₁ k₂) =
      eval a (upperB0 (polyFn P) k₁ k₂) ∧
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperB1 (polyFn P) k₁ k₂) =
      eval a (upperB1 (polyFn P) k₁ k₂) ∧
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperA0 (polyFn P) k₁ k₂) =
      eval a (upperA0 (polyFn P) k₁ k₂) ∧
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperA1 (polyFn P) k₁ k₂) =
      eval a (upperA1 (polyFn P) k₁ k₂) := by
  have hmiss_ne (v : Vertex 4) (hw4 : Cube.weight (Fin.insertNth k₁ true v) = 4)
      (hv : v ≠ lagW3 (slotOfFace k₁ k₂)) :
      missCoord (Fin.insertNth k₁ true v) ≠ k₁ ∧ missCoord (Fin.insertNth k₁ true v) ≠ k₂ := by
    refine ⟨missCoord_insertNth_true_ne_self k₁ v hw4, ?_⟩
    intro h2
    apply hv
    have hv3 : Cube.weight v = 3 := by
      have := weight_insertNth_true_eq k₁ v
      omega
    have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
    rw [hv_eq] at h2 ⊢
    rw [missCoord_insertNth_true_lagW3] at h2
    have hinj := k₁.succAbove_right_injective (h2.trans (succAbove_slotOfFace hne).symm)
    rw [hinj]
  have hN_eq (c : K) (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₁ k₂)) :
      eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperN4 (polyFn P) (C c) k₁ v) =
        eval a (upperN4 (polyFn P) (C c) k₁ v) := by
    unfold upperN4
    rcases weight_cases (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
    · simp only [hw3, ↓reduceDIte, eval_X]
      exact Function.update_of_ne (wEdge5_ne_upperInit hne v hw3) _ _
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
      obtain ⟨h1, h2⟩ := hmiss_ne v hw4 hv
      rw [eval_lowerB4_update_wEdge5_of_ne hMA hne h1 h2]
    · have hw5' : Cube.weight (Fin.insertNth k₁ true v) = 5 := by
        rw [((insertNth_eq_top5_iff k₁ true v).mp hw5).2]; exact weight_insertNth_true_top4V k₁
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte,
        eval_C]
  have hD_eq (c : K) (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₁ k₂)) :
      eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperD4 (polyFn P) (C c) k₁ v) =
        eval a (upperD4 (polyFn P) (C c) k₁ v) := by
    unfold upperD4
    rcases weight_cases (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
    · simp only [hw3, ↓reduceIte, map_one]
    · simp only [hw4, lt_irrefl, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hmiss_ne v hw4 hv
      rw [eval_lowerA4_update_wEdge5_of_ne hMA hne h1 h2]
    · have hw5' : Cube.weight (Fin.insertNth k₁ true v) = 5 := by
        rw [((insertNth_eq_top5_iff k₁ true v).mp hw5).2]; exact weight_insertNth_true_top4V k₁
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, eval_C]
  have hhomog (cN cD uN uD : K) :
      eval (Function.update a (wEdge5 k₁ k₂ hne) t)
        (homog4 (polyFn P)
          (Function.update (upperN4 (polyFn P) (C cN) k₁) (lagW3 (slotOfFace k₁ k₂)) (C uN))
          (Function.update (upperD4 (polyFn P) (C cD) k₁) (lagW3 (slotOfFace k₁ k₂)) (C uD))) =
      eval a
        (homog4 (polyFn P)
          (Function.update (upperN4 (polyFn P) (C cN) k₁) (lagW3 (slotOfFace k₁ k₂)) (C uN))
          (Function.update (upperD4 (polyFn P) (C cD) k₁) (lagW3 (slotOfFace k₁ k₂)) (C uD))) := by
    rw [eval_homog4, eval_homog4]
    congr 1
    · funext v; by_cases hv : v = lagW3 (slotOfFace k₁ k₂)
      · subst hv; simp
      · simp only [Function.update_of_ne hv]; exact hN_eq cN v hv
    · funext v; by_cases hv : v = lagW3 (slotOfFace k₁ k₂)
      · subst hv; simp
      · simp only [Function.update_of_ne hv]; exact hD_eq cD v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [upperB0, map_zero, map_one] using hhomog 0 1 0 1
  · simpa only [upperB1, map_zero, map_one] using hhomog 0 1 1 0
  · simpa only [upperA0, map_zero, map_one] using hhomog 1 0 0 1
  · simpa only [upperA1, map_zero, map_one] using hhomog 1 0 1 0

theorem eval_upperW_update_wEdge5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (upperW (polyFn P) k₁ k₂) =
      eval a (upperW (polyFn P) k₁ k₂) := by
  obtain ⟨hB0, hB1, hA0, hA1⟩ := eval_upper_split_update_wEdge5 hMA hne a t
  simp only [upperW, map_sub, map_mul, hB0, hB1, hA0, hA1]

theorem lowerInit_injective (k₂ : Fin 5) {v₁ v₂ : Vertex 4}
    (hv₁ : v₁ ≠ top4V) (hv₂ : v₂ ≠ top4V)
    (heq : lowerInit k₂ v₁ hv₁ = lowerInit k₂ v₂ hv₂) : v₁ = v₂ := by
  have h1 : (Fin.insertNth k₂ false v₁ : Vertex 5) = Fin.insertNth k₂ false v₂ :=
    congrArg Subtype.val heq
  funext i
  have h2 := congrFun h1 (k₂.succAbove i)
  simpa only [Fin.insertNth_apply_succAbove] using h2

theorem eval_lowerOmega (P : MvPolynomial (Vertex 4) K) (k₁ k₂ : Fin 5)
    (a : Cube.InitialData 4 K) :
    eval a (lowerOmega P k₁ k₂) =
      eval (lower4 a k₂) (solveWronskian P (lagW3 (slotOfFace k₂ k₁))) := by
  unfold lowerOmega
  rw [eval_aeval_eq]
  congr 2; funext v
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
  · simp [hv, lower4, ext0, lower4_of_ne_top k₂ hv, lowerInit]

theorem lower4_update_wEdge5 {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (a : Cube.InitialData 4 K) (t : K) :
    lower4 (Function.update a (wEdge5 k₁ k₂ hne) t) k₂ =
      Function.update (lower4 a k₂) (lagW3 (slotOfFace k₂ k₁)) t := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hneT : (top4V : Vertex 4) ≠ lagW3 (slotOfFace k₂ k₁) := (lagW3_ne_top4V _).symm
    simp [lower4, ext0, weight_insertNth_false_top, hneT]
  · have hlt := lower4_of_ne_top k₂ hv
    simp only [lower4, ext0, hlt, ↓reduceDIte]
    by_cases hvm : v = lagW3 (slotOfFace k₂ k₁)
    · subst hvm
      rw [Function.update_self]
      have heq : (⟨Fin.insertNth k₂ false (lagW3 (slotOfFace k₂ k₁)), hlt⟩ : Cube.InitialVertex 4) =
          wEdge5 k₁ k₂ hne := lowerInit_lagW3_slotOfFace k₁ k₂ hne
      rw [heq, Function.update_self]
    · rw [Function.update_of_ne hvm]
      have hne_e : (⟨Fin.insertNth k₂ false v, hlt⟩ : Cube.InitialVertex 4) ≠ wEdge5 k₁ k₂ hne := by
        intro heq
        have h1 : lowerInit k₂ v hv = lowerInit k₂ (lagW3 (slotOfFace k₂ k₁)) (lagW3_ne_top4V _) :=
          heq.trans (lowerInit_lagW3_slotOfFace k₁ k₂ hne).symm
        exact hvm (lowerInit_injective k₂ hv (lagW3_ne_top4V _) h1)
      rw [Function.update_of_ne hne_e]
      simp [lower4, ext0, hlt]

theorem eval_lowerOmega_update_wEdge5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (lowerOmega P k₁ k₂) =
      eval a (lowerOmega P k₁ k₂) := by
  rw [eval_lowerOmega, eval_lowerOmega, lower4_update_wEdge5 hne]
  have hBMA := isMultiAffine_topFreeB hMA
  have hAMA := isMultiAffine_pderiv_top4V hMA
  set v₀ := lagW3 (slotOfFace k₂ k₁)
  set f := lower4 a k₂
  have hA := eval_update_of_degreeOf_le_one (hAMA v₀) f t
  have hA0 := eval_update_of_degreeOf_le_one (hAMA v₀) f (f v₀)
  rw [Function.update_eq_self] at hA0
  have hB := eval_update_of_degreeOf_le_one (hBMA v₀) f t
  have hB0 := eval_update_of_degreeOf_le_one (hBMA v₀) f (f v₀)
  rw [Function.update_eq_self] at hB0
  have hdA : eval (Function.update f v₀ t) (pderiv v₀ (pderiv top4V P)) =
      eval f (pderiv v₀ (pderiv top4V P)) := by
    rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
  have hdB : eval (Function.update f v₀ t) (pderiv v₀ (topFreeB P)) =
      eval f (pderiv v₀ (topFreeB P)) := by
    rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
  simp only [solveWronskian, map_sub, map_mul, hdA, hdB]
  linear_combination eval f (pderiv v₀ (pderiv top4V P)) * (hB - hB0) -
    eval f (pderiv v₀ (topFreeB P)) * (hA - hA0)

theorem eval_lowerA4_eq_pderiv {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (k₂ : Fin 5) (a : Cube.InitialData 4 K) :
    eval a (lowerA4 (polyFn P) k₂) = eval (lower4 a k₂) (pderiv top4V P) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a k₂) 1
  linear_combination h1

theorem eval_lowerB4_eq_topFreeB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (k₂ : Fin 5) (a : Cube.InitialData 4 K) :
    eval a (lowerB4 (polyFn P) k₂) = eval (lower4 a k₂) (topFreeB P) := by
  rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_topFreeB]
  have htop : lower4 a k₂ top4V = 0 := by simp [lower4, ext0, weight_insertNth_false_top]
  have hup : Function.update (lower4 a k₂) top4V 0 = lower4 a k₂ := by
    rw [← htop, Function.update_eq_self]
  rw [hup]; rfl

/-- The exact lower-face Wronskian difference identity in `t, t'`. -/
theorem lower_det_eq_lowerOmega {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (a : Cube.InitialData 4 K) (t t' : K) :
    eval (Function.update a (wEdge5 k₁ k₂ hne) t) (lowerB4 (polyFn P) k₂) *
      eval (Function.update a (wEdge5 k₁ k₂ hne) t') (lowerA4 (polyFn P) k₂) -
    eval (Function.update a (wEdge5 k₁ k₂ hne) t') (lowerB4 (polyFn P) k₂) *
      eval (Function.update a (wEdge5 k₁ k₂ hne) t) (lowerA4 (polyFn P) k₂) =
    (t' - t) * eval a (lowerOmega P k₁ k₂) := by
  rw [eval_lowerA4_eq_pderiv hMA, eval_lowerA4_eq_pderiv hMA,
      eval_lowerB4_eq_topFreeB hMA, eval_lowerB4_eq_topFreeB hMA,
      lower4_update_wEdge5 hne, lower4_update_wEdge5 hne,
      ← eval_lowerOmega_update_wEdge5 hMA hne a 0, eval_lowerOmega, lower4_update_wEdge5 hne]
  have hBMA := isMultiAffine_topFreeB hMA
  have hAMA := isMultiAffine_pderiv_top4V hMA
  set v₀ := lagW3 (slotOfFace k₂ k₁)
  set f := lower4 a k₂
  have hAt := eval_update_of_degreeOf_le_one (hAMA v₀) f t
  have hAt' := eval_update_of_degreeOf_le_one (hAMA v₀) f t'
  have hBt := eval_update_of_degreeOf_le_one (hBMA v₀) f t
  have hBt' := eval_update_of_degreeOf_le_one (hBMA v₀) f t'
  have hdA0 : eval (Function.update f v₀ 0) (pderiv v₀ (pderiv top4V P)) =
      eval f (pderiv v₀ (pderiv top4V P)) := by
    rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
  have hdB0 : eval (Function.update f v₀ 0) (pderiv v₀ (topFreeB P)) =
      eval f (pderiv v₀ (topFreeB P)) := by
    rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
  simp only [solveWronskian, map_sub, map_mul, hdA0, hdB0]
  linear_combination
    eval (Function.update f v₀ t') (pderiv top4V P) * hBt +
    eval (Function.update f v₀ 0) (topFreeB P) * hAt' +
    (t * eval f (pderiv v₀ (topFreeB P))) * hAt' -
    eval (Function.update f v₀ t) (pderiv top4V P) * hBt' -
    eval (Function.update f v₀ 0) (topFreeB P) * hAt -
    (t' * eval f (pderiv v₀ (topFreeB P))) * hAt

/-- Helper: if an affine expression `p + q * t'` vanishes for all `t' ≠ t` over an infinite field,
it vanishes at `t' = t` as well. -/
private theorem affine_eq_zero_at_of_ne [Infinite K] (p q t : K)
    (h : ∀ t' : K, t' ≠ t → p + q * t' = 0) : p + q * t = 0 := by
  classical
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset ({t} : Finset K)
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset ({t, t₁} : Finset K)
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at ht₁ ht₂
  have h1 := h t₁ ht₁
  have h2 := h t₂ ht₂.1
  have hq : q * (t₁ - t₂) = 0 := by linear_combination h1 - h2
  have hq0 : q = 0 := (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr (Ne.symm ht₂.2))
  subst hq0
  linear_combination h1

/-- **Exact Boxed Golden Difference Identity (`A`-channel)** in `MvPolynomial (InitialVertex 4) K`! -/
theorem golden_diff_boxed_A [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (hcross : crossPoly4 (polyFn P) k₂ k₁ = 0) :
    (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * (upperA4 (polyFn P) k₂) ^ 2 =
    (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * (upperA4 (polyFn P) k₁) ^ 2 := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
  set e := wEdge5 k₁ k₂ hne
  have he_symm : wEdge5 k₂ k₁ hne.symm = e := wEdge5_symm k₂ k₁ hne.symm
  let at_ (u : K) : Cube.InitialData 4 K := Function.update a e u
  have hat_self : at_ (a e) = a := Function.update_eq_self e a
  have hstep (t' : K) (ht' : t' ≠ a e) :
      eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) *
        (eval a (upperA4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₂)) -
      eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) *
        (eval a (upperA4 (polyFn P) k₁) * eval (at_ t') (upperA4 (polyFn P) k₁)) = 0 := by
    have hc1 : eval a (crossPoly4 (polyFn P) k₂ k₁) = 0 := by rw [hcross, map_zero]
    have hc2 : eval (at_ t') (crossPoly4 (polyFn P) k₂ k₁) = 0 := by rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul] at hc1 hc2
    -- Compute Δ₁ = B₁(t) A₁(t') - B₁(t') A₁(t)
    have hD1 : eval a (upperB4 (polyFn P) k₁) * eval (at_ t') (upperA4 (polyFn P) k₁) -
        eval (at_ t') (upperB4 (polyFn P) k₁) * eval a (upperA4 (polyFn P) k₁) =
        (t' - a e) * eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) := by
      have hs := eval_upper_split_update_wEdge5 hMA hne a t'
      have hB1 := congrArg (eval a) (upperB4_split_edge (polyFn P) hne)
      have hB1' := congrArg (eval (at_ t')) (upperB4_split_edge (polyFn P) hne)
      have hA1 := congrArg (eval a) (upperA4_split_edge (polyFn P) hne)
      have hA1' := congrArg (eval (at_ t')) (upperA4_split_edge (polyFn P) hne)
      simp only [map_sub, map_mul, at_, show e = wEdge5 k₁ k₂ hne from rfl] at hB1 hB1' hA1 hA1'
      rw [hs.1, hs.2.1] at hB1'
      rw [hs.2.2.1, hs.2.2.2] at hA1'
      have hdet := lower_det_eq_lowerOmega hMA hne a (a e) t'
      rw [Function.update_eq_self] at hdet
      simp only [map_mul, upperW, map_sub]
      rw [hB1, hB1', hA1, hA1']
      linear_combination (eval a (upperB0 (polyFn P) k₁ k₂) * eval a (upperA1 (polyFn P) k₁ k₂) -
        eval a (upperB1 (polyFn P) k₁ k₂) * eval a (upperA0 (polyFn P) k₁ k₂)) * hdet
    have hD2 : eval a (upperB4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₂) -
        eval (at_ t') (upperB4 (polyFn P) k₂) * eval a (upperA4 (polyFn P) k₂) =
        (t' - a e) * eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) := by
      have hs := eval_upper_split_update_wEdge5 hMA hne.symm a t'
      rw [he_symm] at hs
      have hB2 := congrArg (eval a) (upperB4_split_edge (polyFn P) hne.symm)
      have hB2' := congrArg (eval (at_ t')) (upperB4_split_edge (polyFn P) hne.symm)
      have hA2 := congrArg (eval a) (upperA4_split_edge (polyFn P) hne.symm)
      have hA2' := congrArg (eval (at_ t')) (upperA4_split_edge (polyFn P) hne.symm)
      simp only [map_sub, map_mul, at_] at hB2 hB2' hA2 hA2'
      rw [hs.1, hs.2.1] at hB2'
      rw [hs.2.2.1, hs.2.2.2] at hA2'
      have hdet := lower_det_eq_lowerOmega hMA hne.symm a (a e) t'
      rw [he_symm, Function.update_eq_self] at hdet
      simp only [map_mul, upperW, map_sub]
      rw [hB2, hB2', hA2, hA2']
      linear_combination (eval a (upperB0 (polyFn P) k₂ k₁) * eval a (upperA1 (polyFn P) k₂ k₁) -
        eval a (upperB1 (polyFn P) k₂ k₁) * eval a (upperA0 (polyFn P) k₂ k₁)) * hdet
    have hprod : (t' - a e) *
        (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) *
          (eval a (upperA4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₂)) -
        eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) *
          (eval a (upperA4 (polyFn P) k₁) * eval (at_ t') (upperA4 (polyFn P) k₁))) = 0 := by
      linear_combination
        -(eval a (upperA4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₂)) * hD1 +
        (eval a (upperA4 (polyFn P) k₁) * eval (at_ t') (upperA4 (polyFn P) k₁)) * hD2 -
        (eval (at_ t') (upperA4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₁)) * hc1 +
        (eval a (upperA4 (polyFn P) k₂) * eval a (upperA4 (polyFn P) k₁)) * hc2
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ht')
  -- `eval (at_ t') (upperA4 k₁)` and `eval (at_ t') (upperA4 k₂)` are affine in `t'`:
  have hlin (k₁' k₂' : Fin 5) (hne' : k₁' ≠ k₂') (he' : wEdge5 k₁' k₂' hne' = e) :
      ∃ p q : K, ∀ u : K, eval (at_ u) (upperA4 (polyFn P) k₁') = p + q * u := by
    have hA_sp := upperA4_split_edge (polyFn P) hne'
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    set v₀ := lagW3 (slotOfFace k₂' k₁')
    set f := lower4 a k₂'
    refine ⟨eval (Function.update f v₀ 0) (pderiv top4V P) * eval a (upperA0 (polyFn P) k₁' k₂') -
        eval (Function.update f v₀ 0) (topFreeB P) * eval a (upperA1 (polyFn P) k₁' k₂'),
      eval f (pderiv v₀ (pderiv top4V P)) * eval a (upperA0 (polyFn P) k₁' k₂') -
        eval f (pderiv v₀ (topFreeB P)) * eval a (upperA1 (polyFn P) k₁' k₂'), fun u ↦ ?_⟩
    have hs := eval_upper_split_update_wEdge5 hMA hne' a u
    rw [he'] at hs
    have hEv := congrArg (eval (at_ u)) hA_sp
    simp only [map_sub, map_mul, at_, hs.2.2.1, hs.2.2.2] at hEv
    rw [hEv, eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, ← he',
      lower4_update_wEdge5 hne']
    have h1 := eval_update_of_degreeOf_le_one (hAMA v₀) f u
    have h2 := eval_update_of_degreeOf_le_one (hBMA v₀) f u
    linear_combination eval a (upperA0 (polyFn P) k₁' k₂') * h1 -
      eval a (upperA1 (polyFn P) k₁' k₂') * h2
  obtain ⟨p₁, q₁, hq₁⟩ := hlin k₁ k₂ hne rfl
  obtain ⟨p₂, q₂, hq₂⟩ := hlin k₂ k₁ hne.symm he_symm
  have hres := affine_eq_zero_at_of_ne
    (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * eval a (upperA4 (polyFn P) k₂) * p₂ -
     eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * eval a (upperA4 (polyFn P) k₁) * p₁)
    (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * eval a (upperA4 (polyFn P) k₂) * q₂ -
     eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * eval a (upperA4 (polyFn P) k₁) * q₁)
    (a e) (fun t' ht' ↦ by
      have h0 := hstep t' ht'
      rw [hq₁ t', hq₂ t'] at h0
      linear_combination h0)
  have hself1 := hq₁ (a e); rw [hat_self] at hself1
  have hself2 := hq₂ (a e); rw [hat_self] at hself2
  simp only [map_sub, map_mul, map_pow]
  simp only [map_mul] at hres
  rw [hself1, hself2] at hres ⊢
  linear_combination hres

/-- **Exact Boxed Golden Difference Identity (`B`-channel)** in `MvPolynomial (InitialVertex 4) K`! -/
theorem golden_diff_boxed_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (hcross : crossPoly4 (polyFn P) k₂ k₁ = 0) :
    (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * (upperB4 (polyFn P) k₂) ^ 2 =
    (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * (upperB4 (polyFn P) k₁) ^ 2 := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
  set e := wEdge5 k₁ k₂ hne
  have he_symm : wEdge5 k₂ k₁ hne.symm = e := wEdge5_symm k₂ k₁ hne.symm
  let at_ (u : K) : Cube.InitialData 4 K := Function.update a e u
  have hat_self : at_ (a e) = a := Function.update_eq_self e a
  have hstep (t' : K) (ht' : t' ≠ a e) :
      eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) *
        (eval a (upperB4 (polyFn P) k₂) * eval (at_ t') (upperB4 (polyFn P) k₂)) -
      eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) *
        (eval a (upperB4 (polyFn P) k₁) * eval (at_ t') (upperB4 (polyFn P) k₁)) = 0 := by
    have hc1 : eval a (crossPoly4 (polyFn P) k₂ k₁) = 0 := by rw [hcross, map_zero]
    have hc2 : eval (at_ t') (crossPoly4 (polyFn P) k₂ k₁) = 0 := by rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul] at hc1 hc2
    have hD1 : eval a (upperB4 (polyFn P) k₁) * eval (at_ t') (upperA4 (polyFn P) k₁) -
        eval (at_ t') (upperB4 (polyFn P) k₁) * eval a (upperA4 (polyFn P) k₁) =
        (t' - a e) * eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) := by
      have hs := eval_upper_split_update_wEdge5 hMA hne a t'
      have hB1 := congrArg (eval a) (upperB4_split_edge (polyFn P) hne)
      have hB1' := congrArg (eval (at_ t')) (upperB4_split_edge (polyFn P) hne)
      have hA1 := congrArg (eval a) (upperA4_split_edge (polyFn P) hne)
      have hA1' := congrArg (eval (at_ t')) (upperA4_split_edge (polyFn P) hne)
      simp only [map_sub, map_mul, at_, show e = wEdge5 k₁ k₂ hne from rfl] at hB1 hB1' hA1 hA1'
      rw [hs.1, hs.2.1] at hB1'
      rw [hs.2.2.1, hs.2.2.2] at hA1'
      have hdet := lower_det_eq_lowerOmega hMA hne a (a e) t'
      rw [Function.update_eq_self] at hdet
      simp only [map_mul, upperW, map_sub]
      rw [hB1, hB1', hA1, hA1']
      linear_combination (eval a (upperB0 (polyFn P) k₁ k₂) * eval a (upperA1 (polyFn P) k₁ k₂) -
        eval a (upperB1 (polyFn P) k₁ k₂) * eval a (upperA0 (polyFn P) k₁ k₂)) * hdet
    have hD2 : eval a (upperB4 (polyFn P) k₂) * eval (at_ t') (upperA4 (polyFn P) k₂) -
        eval (at_ t') (upperB4 (polyFn P) k₂) * eval a (upperA4 (polyFn P) k₂) =
        (t' - a e) * eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) := by
      have hs := eval_upper_split_update_wEdge5 hMA hne.symm a t'
      rw [he_symm] at hs
      have hB2 := congrArg (eval a) (upperB4_split_edge (polyFn P) hne.symm)
      have hB2' := congrArg (eval (at_ t')) (upperB4_split_edge (polyFn P) hne.symm)
      have hA2 := congrArg (eval a) (upperA4_split_edge (polyFn P) hne.symm)
      have hA2' := congrArg (eval (at_ t')) (upperA4_split_edge (polyFn P) hne.symm)
      simp only [map_sub, map_mul, at_] at hB2 hB2' hA2 hA2'
      rw [hs.1, hs.2.1] at hB2'
      rw [hs.2.2.1, hs.2.2.2] at hA2'
      have hdet := lower_det_eq_lowerOmega hMA hne.symm a (a e) t'
      rw [he_symm, Function.update_eq_self] at hdet
      simp only [map_mul, upperW, map_sub]
      rw [hB2, hB2', hA2, hA2']
      linear_combination (eval a (upperB0 (polyFn P) k₂ k₁) * eval a (upperA1 (polyFn P) k₂ k₁) -
        eval a (upperB1 (polyFn P) k₂ k₁) * eval a (upperA0 (polyFn P) k₂ k₁)) * hdet
    have hprod : (t' - a e) *
        (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) *
          (eval a (upperB4 (polyFn P) k₂) * eval (at_ t') (upperB4 (polyFn P) k₂)) -
        eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) *
          (eval a (upperB4 (polyFn P) k₁) * eval (at_ t') (upperB4 (polyFn P) k₁))) = 0 := by
      linear_combination
        -(eval a (upperB4 (polyFn P) k₂) * eval (at_ t') (upperB4 (polyFn P) k₂)) * hD1 +
        (eval a (upperB4 (polyFn P) k₁) * eval (at_ t') (upperB4 (polyFn P) k₁)) * hD2 -
        (eval (at_ t') (upperB4 (polyFn P) k₂) * eval (at_ t') (upperB4 (polyFn P) k₁)) * hc1 +
        (eval a (upperB4 (polyFn P) k₂) * eval a (upperB4 (polyFn P) k₁)) * hc2
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ht')
  have hlin (k₁' k₂' : Fin 5) (hne' : k₁' ≠ k₂') (he' : wEdge5 k₁' k₂' hne' = e) :
      ∃ p q : K, ∀ u : K, eval (at_ u) (upperB4 (polyFn P) k₁') = p + q * u := by
    have hB_sp := upperB4_split_edge (polyFn P) hne'
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    set v₀ := lagW3 (slotOfFace k₂' k₁')
    set f := lower4 a k₂'
    refine ⟨eval (Function.update f v₀ 0) (pderiv top4V P) * eval a (upperB0 (polyFn P) k₁' k₂') -
        eval (Function.update f v₀ 0) (topFreeB P) * eval a (upperB1 (polyFn P) k₁' k₂'),
      eval f (pderiv v₀ (pderiv top4V P)) * eval a (upperB0 (polyFn P) k₁' k₂') -
        eval f (pderiv v₀ (topFreeB P)) * eval a (upperB1 (polyFn P) k₁' k₂'), fun u ↦ ?_⟩
    have hs := eval_upper_split_update_wEdge5 hMA hne' a u
    rw [he'] at hs
    have hEv := congrArg (eval (at_ u)) hB_sp
    simp only [map_sub, map_mul, at_, hs.1, hs.2.1] at hEv
    rw [hEv, eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, ← he',
      lower4_update_wEdge5 hne']
    have h1 := eval_update_of_degreeOf_le_one (hAMA v₀) f u
    have h2 := eval_update_of_degreeOf_le_one (hBMA v₀) f u
    linear_combination eval a (upperB0 (polyFn P) k₁' k₂') * h1 -
      eval a (upperB1 (polyFn P) k₁' k₂') * h2
  obtain ⟨p₁, q₁, hq₁⟩ := hlin k₁ k₂ hne rfl
  obtain ⟨p₂, q₂, hq₂⟩ := hlin k₂ k₁ hne.symm he_symm
  have hres := affine_eq_zero_at_of_ne
    (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * eval a (upperB4 (polyFn P) k₂) * p₂ -
     eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * eval a (upperB4 (polyFn P) k₁) * p₁)
    (eval a (upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂) * eval a (upperB4 (polyFn P) k₂) * q₂ -
     eval a (upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁) * eval a (upperB4 (polyFn P) k₁) * q₁)
    (a e) (fun t' ht' ↦ by
      have h0 := hstep t' ht'
      rw [hq₁ t', hq₂ t'] at h0
      linear_combination h0)
  have hself1 := hq₁ (a e); rw [hat_self] at hself1
  have hself2 := hq₂ (a e); rw [hat_self] at hself2
  simp only [map_sub, map_mul, map_pow]
  simp only [map_mul] at hres
  rw [hself1, hself2] at hres ⊢
  linear_combination hres

/-- **Nonvanishing of `lowerOmega`**: for EVERY irreducible, full-support, multiaffine `P`,
`lowerOmega P k₁ k₂ ≠ 0`! -/
theorem lowerOmega_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (k₁ k₂ : Fin 5) :
    lowerOmega P k₁ k₂ ≠ 0 := by
  classical
  have hW := solveWronskian_ne_zero hIrr hFS hMA (v₀ := lagW3 (slotOfFace k₂ k₁)) (lagW3_ne_top4V _)
  obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW
  let a : Cube.InitialData 4 K := fun w ↦
    if h : ∃ v : Vertex 4, ∃ hv : v ≠ top4V, lowerInit k₂ v hv = w
    then f (Classical.choose h) else 0
  have ha_eq (v : Vertex 4) (hv : v ≠ top4V) : a (lowerInit k₂ v hv) = f v := by
    have hex : ∃ u : Vertex 4, ∃ hu : u ≠ top4V, lowerInit k₂ u hu = lowerInit k₂ v hv := ⟨v, hv, rfl⟩
    simp only [a, hex, ↓reduceDIte]
    obtain ⟨hu, hspec⟩ := Classical.choose_spec hex
    rw [lowerInit_injective k₂ hu hv hspec]
  intro h0
  have hev := congrArg (eval a) h0
  rw [map_zero, eval_lowerOmega] at hev
  -- `solveWronskian P v₀` does not depend on `top4V`:
  have htop_free : eval (lower4 a k₂) (solveWronskian P (lagW3 (slotOfFace k₂ k₁))) =
      eval f (solveWronskian P (lagW3 (slotOfFace k₂ k₁))) := by
    have hlow_eq : ∀ v : Vertex 4, v ≠ top4V → lower4 a k₂ v = f v := fun v hv ↦ by
      simp only [lower4, ext0, lower4_of_ne_top k₂ hv, ↓reduceDIte]
      exact ha_eq v hv
    have hupd : lower4 a k₂ = Function.update f top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · rw [Function.update_of_ne hv]; exact hlow_eq v hv
    rw [hupd]
    have hBMA := isMultiAffine_topFreeB hMA
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hdegB : (topFreeB P).degreeOf top4V = 0 := degreeOf_aeval_single_eq_zero top4V 0 P
    have hdegA : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero hMA top4V
    have hev_indep (Q : MvPolynomial (Vertex 4) K) (hd : Q.degreeOf top4V = 0) :
        eval (Function.update f top4V 0) Q = eval f Q := by
      have h1 := eval_update_of_degreeOf_le_one (hd.le.trans (Nat.zero_le 1)) f (f top4V)
      rw [Function.update_eq_self] at h1
      have hpd0 : pderiv top4V Q = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        rw [mem_vars_iff_degreeOf_ne_zero]; omega
      rw [hpd0, map_zero, mul_zero, zero_add] at h1
      exact h1.symm
    have hdegdA : (pderiv (lagW3 (slotOfFace k₂ k₁)) (pderiv top4V P)).degreeOf top4V = 0 := by
      have := degreeOf_pderiv_le' (lagW3 (slotOfFace k₂ k₁)) top4V (pderiv top4V P); omega
    have hdegdB : (pderiv (lagW3 (slotOfFace k₂ k₁)) (topFreeB P)).degreeOf top4V = 0 := by
      have := degreeOf_pderiv_le' (lagW3 (slotOfFace k₂ k₁)) top4V (topFreeB P); omega
    simp only [solveWronskian, map_sub, map_mul,
      hev_indep _ hdegB, hev_indep _ hdegA, hev_indep _ hdegdA, hev_indep _ hdegdB]
  rw [htop_free] at hev
  exact hf hev

/-- **1-line Möbius range lemma**: if `q * r - p * s ≠ 0` (i.e. `b₀ * a₁ - b₁ * a₀ ≠ 0`), then for
EVERY `y : K` except possibly one forbidden value, there exists `t : K` with `a₀ + a₁ * t ≠ 0`
and `-(b₀ + b₁ * t) = y * (a₀ + a₁ * t)`! -/
theorem mobius_range_cofinite {b₀ b₁ a₀ a₁ : K} (hdet : b₀ * a₁ - b₁ * a₀ ≠ 0) :
    ∃ y_bad : K, ∀ y : K, y ≠ y_bad →
      ∃ t : K, a₀ + a₁ * t ≠ 0 ∧ -(b₀ + b₁ * t) = y * (a₀ + a₁ * t) := by
  by_cases ha1 : a₁ = 0
  · subst ha1
    refine ⟨0, fun y _ ↦ ?_⟩
    have hb1a0 : b₁ * a₀ ≠ 0 := by intro h; apply hdet; rw [mul_zero, zero_sub, h, neg_zero]
    have hb1 : b₁ ≠ 0 := left_ne_zero_of_mul hb1a0
    have ha0 : a₀ ≠ 0 := right_ne_zero_of_mul hb1a0
    refine ⟨-(b₀ + y * a₀) / b₁, by simp [ha0], ?_⟩
    field_simp [hb1]; ring
  · refine ⟨-b₁ / a₁, fun y hy ↦ ?_⟩
    have hden : b₁ + y * a₁ ≠ 0 := by
      intro h0; apply hy; field_simp [ha1]; linear_combination h0
    refine ⟨-(b₀ + y * a₀) / (b₁ + y * a₁), ?_, ?_⟩
    · intro h0
      have h1 : (b₁ + y * a₁) * (a₀ + a₁ * (-(b₀ + y * a₀) / (b₁ + y * a₁))) = 0 := by rw [h0, mul_zero]
      have h2 : (b₁ + y * a₁) * (a₀ + a₁ * (-(b₀ + y * a₀) / (b₁ + y * a₁))) = -(b₀ * a₁ - b₁ * a₀) := by
        field_simp [hden]; ring
      rw [h2] at h1
      exact hdet (neg_eq_zero.mp h1)
    · field_simp [hden]; ring

private theorem degreeOf_solveWronskian_top4V {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v₀ : Vertex 4) :
    (solveWronskian P v₀).degreeOf top4V = 0 := by
  have hdegB : (topFreeB P).degreeOf top4V = 0 := degreeOf_aeval_single_eq_zero top4V 0 P
  have hdegA : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero hMA top4V
  have hdegdA : (pderiv v₀ (pderiv top4V P)).degreeOf top4V = 0 := by
    have := degreeOf_pderiv_le' v₀ top4V (pderiv top4V P); omega
  have hdegdB : (pderiv v₀ (topFreeB P)).degreeOf top4V = 0 := by
    have := degreeOf_pderiv_le' v₀ top4V (topFreeB P); omega
  unfold solveWronskian
  have h1 := degreeOf_sub_le top4V (topFreeB P * pderiv v₀ (pderiv top4V P))
    (pderiv v₀ (topFreeB P) * pderiv top4V P)
  have h2 := degreeOf_mul_le top4V (topFreeB P) (pderiv v₀ (pderiv top4V P))
  have h3 := degreeOf_mul_le top4V (pderiv v₀ (topFreeB P)) (pderiv top4V P)
  omega

private theorem degreeOf_solveWronskian_self [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v₀ : Vertex 4) :
    (solveWronskian P v₀).degreeOf v₀ = 0 := by
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hBMA := isMultiAffine_topFreeB hMA
  have hpd0 : pderiv v₀ (solveWronskian P v₀) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun f _ ↦ ?_
    unfold solveWronskian
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    have hddA : pderiv v₀ (pderiv v₀ (pderiv top4V P)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero]; simp [degreeOf_pderiv_self_eq_zero hAMA v₀]
    have hddB : pderiv v₀ (pderiv v₀ (topFreeB P)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero]; simp [degreeOf_pderiv_self_eq_zero hBMA v₀]
    simp only [hddA, hddB, map_add, map_mul, map_zero]; ring
  have hle1 : (solveWronskian P v₀).degreeOf v₀ ≤ 1 := by
    unfold solveWronskian
    have h1 := degreeOf_sub_le v₀ (topFreeB P * pderiv v₀ (pderiv top4V P))
      (pderiv v₀ (topFreeB P) * pderiv top4V P)
    have h2 := degreeOf_mul_le v₀ (topFreeB P) (pderiv v₀ (pderiv top4V P))
    have h3 := degreeOf_mul_le v₀ (pderiv v₀ (topFreeB P)) (pderiv top4V P)
    have hd1 := degreeOf_pderiv_self_eq_zero hAMA v₀
    have hd2 := degreeOf_pderiv_self_eq_zero hBMA v₀
    have hb1 := hBMA v₀
    have ha1 := hAMA v₀
    omega
  apply degreeOf_eq_zero_of_forall_support
  intro m hm
  have hmle : m v₀ ≤ 1 := (monomial_le_degreeOf v₀ hm).trans hle1
  by_contra hne0
  have hm1 : m v₀ = 1 := by omega
  have hc : (pderiv v₀ (solveWronskian P v₀)).coeff (m - Finsupp.single v₀ 1) = 0 := by rw [hpd0]; rfl
  rw [coeff_pderiv] at hc
  have hadd : m - Finsupp.single v₀ 1 + Finsupp.single v₀ 1 = m := by
    ext w; by_cases hw : w = v₀
    · subst hw; simp [hm1]
    · simp [hw]
  rw [hadd] at hc
  have hsub0 : (m - Finsupp.single v₀ 1 : Vertex 4 →₀ ℕ) v₀ = 0 := by simp [hm1]
  rw [hsub0, Nat.cast_zero, zero_add, mul_one] at hc
  exact (mem_support_iff.mp hm) hc

/-- **Nonvanishing of `upperW`**: for EVERY irreducible, full-support, multiaffine `P` and EVERY
`k₁ ≠ k₂ : Fin 5`, `upperW (polyFn P) k₁ k₂ ≠ 0`! -/
theorem upperW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    upperW (polyFn P) k₁ k₂ ≠ 0 := by
  have _ := hne
  classical
  set v₀ := lagW3 (slotOfFace k₁ k₂)
  set W := solveWronskian P v₀
  have hW_ne : W ≠ 0 := solveWronskian_ne_zero hIrr hFS hMA (lagW3_ne_top4V _)
  let remW3 : Finset (Fin 4) := Finset.univ.erase (slotOfFace k₁ k₂)
  have hdeg_W_top : W.degreeOf top4V = 0 := degreeOf_solveWronskian_top4V hMA v₀
  have hdeg_W_v0 : W.degreeOf v₀ = 0 := degreeOf_solveWronskian_self hMA v₀
  obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
  let upperInit (v : Vertex 4) (hv : Cube.weight v < 3) : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth k₁ true v, by have := weight_insertNth_true_eq k₁ v; omega⟩
  let U_nz : MvPolynomial (Cube.InitialVertex 4) K :=
    aeval (fun v : Vertex 4 ↦ if hv : Cube.weight v < 3 then X (upperInit v hv) else C (z₀ v)) W
  have hUnz_ne : U_nz ≠ 0 := by
    intro h0
    let a_test : Cube.InitialData 4 K := fun w ↦
      if h : ∃ v : Vertex 4, ∃ hv : Cube.weight v < 3, upperInit v hv = w
      then z₀ (Classical.choose h) else 0
    have ha_test (v : Vertex 4) (hv : Cube.weight v < 3) : a_test (upperInit v hv) = z₀ v := by
      have hex : ∃ u : Vertex 4, ∃ hu : Cube.weight u < 3, upperInit u hu = upperInit v hv := ⟨v, hv, rfl⟩
      simp only [a_test, hex, ↓reduceDIte]
      obtain ⟨hu, hspec⟩ := Classical.choose_spec hex
      have h1 : (Fin.insertNth k₁ true (Classical.choose hex) : Vertex 5) = Fin.insertNth k₁ true v :=
        congrArg Subtype.val hspec
      have hveq : Classical.choose hex = v := by
        funext i; have h2 := congrFun h1 (k₁.succAbove i); simpa using h2
      rw [hveq]
    have hev := congrArg (eval a_test) h0
    rw [map_zero] at hev
    dsimp only [U_nz] at hev
    rw [eval_aeval_eq] at hev
    have hfun : (fun v ↦ eval a_test (if hv : Cube.weight v < 3 then X (upperInit v hv) else C (z₀ v))) = z₀ := by
      funext v; split_ifs with hv
      · simp [ha_test v hv]
      · simp
    rw [hfun] at hev
    exact hz₀ hev
  -- Now choose `a₀ : Cube.InitialData 4 K` where `eval a₀ U_nz ≠ 0` AND
  -- `∀ m ∈ remW3, eval a₀ (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0`!
  let guard : MvPolynomial (Cube.InitialVertex 4) K :=
    U_nz * ∏ m ∈ remW3, lowerOmega P k₁ (k₁.succAbove m)
  have hguard_ne : guard ≠ 0 :=
    mul_ne_zero hUnz_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ lowerOmega_ne_zero hIrr hFS hMA k₁ _)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hguard_ne
  simp only [guard, map_mul, map_prod] at ha₀
  have ha₀_U : eval a₀ U_nz ≠ 0 := left_ne_zero_of_mul ha₀
  have ha₀_Om : ∀ m ∈ remW3, eval a₀ (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0 :=
    fun m hm ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha₀) m hm
  -- Build the 3-variable polynomial `R : MvPolynomial (Fin 4) K` obtained from `W` by fixing weights 0,1,2
  -- to upper face `k₁` of `a₀`, `v₀` to `0`, `top4V` to `0`, and `lagW3 m` (`m ∈ remW3`) to `X m`:
  let R : MvPolynomial (Fin 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then C (a₀ (upperInit v hv))
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) W
  have hR_ne : R ≠ 0 := by
    intro h0
    have hev := congrArg (eval (fun m : Fin 4 ↦ z₀ (lagW3 m))) h0
    rw [map_zero] at hev
    dsimp only [R] at hev
    rw [eval_aeval_eq] at hev
    -- Compare with `eval a₀ U_nz`! They agree on EVERY vertex except possibly `top4V` (where `W` has `degreeOf = 0`)!
    have heq_U : eval a₀ U_nz =
        eval (fun v ↦ eval (fun m ↦ z₀ (lagW3 m))
          (if hv : Cube.weight v < 3 then C (a₀ (upperInit v hv))
           else if Cube.weight v = 3 then X (lagW3Idx v) else 0)) W := by
      dsimp only [U_nz]; rw [eval_aeval_eq]
      -- The two assignment functions agree everywhere except `top4V`!
      set f1 : Vertex 4 → K := fun v ↦ eval a₀ (if hv : Cube.weight v < 3 then X (upperInit v hv) else C (z₀ v))
      set f2 : Vertex 4 → K := fun v ↦ eval (fun m ↦ z₀ (lagW3 m))
        (if hv : Cube.weight v < 3 then C (a₀ (upperInit v hv))
         else if Cube.weight v = 3 then X (lagW3Idx v) else 0)
      have hf2_eq : f2 = Function.update f1 top4V 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [f2, show Cube.weight top4V = 4 by decide]
        · rw [Function.update_of_ne hv]
          dsimp only [f1, f2]
          by_cases hlt : Cube.weight v < 3
          · simp [hlt]
          · have hle := Cube.CountingCompletion.weight_le v
            have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
            have hw3 : Cube.weight v = 3 := by omega
            simp only [hw3, show ¬(3 < 3) by decide, ↓reduceDIte, ↓reduceIte, eval_X, eval_C, lagW3_lagW3Idx hw3]
      rw [hf2_eq]
      have h1 := eval_update_of_degreeOf_le_one (hdeg_W_top.le.trans (Nat.zero_le 1)) f1 (f1 top4V)
      rw [Function.update_eq_self] at h1
      have hpd0 : pderiv top4V W = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        rw [mem_vars_iff_degreeOf_ne_zero]; omega
      rw [hpd0, map_zero, mul_zero, zero_add] at h1
      exact h1
    rw [← heq_U] at hev
    exact ha₀_U hev
  -- For each `m ∈ remW3`, `j = k₁.succAbove m` satisfies `k₁ ≠ j` and `eval a₀ (lowerOmega P k₁ j) ≠ 0`,
  -- giving a forbidden value `y_bad m` such that every `y ≠ y_bad m` is hit by `-lB_j(t)/lA_j(t)`!
  have hmob (m : Fin 4) (hm : m ∈ remW3) :
      ∃ y_bad : K, ∀ y : K, y ≠ y_bad →
        ∃ t : K,
          eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerA4 (polyFn P) (k₁.succAbove m)) ≠ 0 ∧
          -eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerB4 (polyFn P) (k₁.succAbove m)) =
          y * eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerA4 (polyFn P) (k₁.succAbove m)) := by
    set j := k₁.succAbove m
    have hne_j : k₁ ≠ j := (Fin.succAbove_ne k₁ m).symm
    set v_j := lagW3 (slotOfFace j k₁)
    set f := lower4 a₀ j
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have hOm := ha₀_Om m hm
    rw [← eval_lowerOmega_update_wEdge5 hMA hne_j a₀ 0, eval_lowerOmega, lower4_update_wEdge5 hne_j] at hOm
    have hdA0 : eval (Function.update f v_j 0) (pderiv v_j (pderiv top4V P)) =
        eval f (pderiv v_j (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdB0 : eval (Function.update f v_j 0) (pderiv v_j (topFreeB P)) =
        eval f (pderiv v_j (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
    dsimp only [v_j, f] at hdA0 hdB0
    simp only [solveWronskian, map_sub, map_mul, hdA0, hdB0] at hOm
    obtain ⟨yb, hyb⟩ := mobius_range_cofinite hOm
    refine ⟨yb, fun y hy ↦ ?_⟩
    obtain ⟨t, ht1, ht2⟩ := hyb y hy
    refine ⟨t, ?_, ?_⟩
    · rw [eval_lowerA4_eq_pderiv hMA, lower4_update_wEdge5 hne_j]
      have h1 := eval_update_of_degreeOf_le_one (hAMA v_j) f t
      have heq : eval (Function.update f v_j t) (pderiv top4V P) =
          eval (Function.update f v_j 0) (pderiv top4V P) + eval f (pderiv v_j (pderiv top4V P)) * t := by
        linear_combination h1
      dsimp only [v_j, f] at heq
      rw [heq]; exact ht1
    · rw [eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, lower4_update_wEdge5 hne_j]
      have h1 := eval_update_of_degreeOf_le_one (hAMA v_j) f t
      have h2 := eval_update_of_degreeOf_le_one (hBMA v_j) f t
      dsimp only [v_j, f] at h1 h2
      linear_combination ht2 - h2 - y * h1
  let y_bad : Fin 4 → K := fun m ↦ if hm : m ∈ remW3 then Classical.choose (hmob m hm) else 0
  have hprod_ne : R * ∏ m ∈ remW3, (X m - C (y_bad m)) ≠ 0 :=
    mul_ne_zero hR_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
      intro h0
      have h1 := congrArg (eval (fun _ ↦ y_bad m + 1)) h0
      simp at h1)
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hy
  have hyR : eval y R ≠ 0 := left_ne_zero_of_mul hy
  have hy_ne : ∀ m ∈ remW3, y m ≠ y_bad m := fun m hm ↦
    sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) m hm)
  -- Extract `t_m` for each `m ∈ remW3`:
  have ht_ex (m : Fin 4) (hm : m ∈ remW3) :=
    Classical.choose_spec (hmob m hm) (y m) (by simpa only [y_bad, hm, ↓reduceDIte] using hy_ne m hm)
  let t_val (m : Fin 4) (hm : m ∈ remW3) : K := Classical.choose (ht_ex m hm)
  -- Update `a₀` at the 3 pairwise distinct private edges `e_m = wEdge5 k₁ (k₁.succAbove m)`:
  have he_inj : ∀ m₁ ∈ remW3, ∀ m₂ ∈ remW3,
      wEdge5 k₁ (k₁.succAbove m₁) (Fin.succAbove_ne k₁ m₁).symm =
      wEdge5 k₁ (k₁.succAbove m₂) (Fin.succAbove_ne k₁ m₂).symm → m₁ = m₂ := by
    intro m₁ _ m₂ _ heq
    have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ w.1 (k₁.succAbove m₁)) heq
    simp only [wEdge5, ne_eq, decide_eq_decide] at h1
    have hne1 : k₁.succAbove m₁ ≠ k₁ := Fin.succAbove_ne k₁ m₁
    by_contra hne12
    exact (h1.mpr ⟨hne1, fun h ↦ hne12 (k₁.succAbove_right_injective h)⟩).2 trivial
  let a : Cube.InitialData 4 K := fun w ↦
    if h : ∃ m : Fin 4, ∃ hm : m ∈ remW3,
        wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm = w
    then t_val (Classical.choose h) (Classical.choose_spec h).1
    else a₀ w
  -- Verify `a` agrees with `a₀` on all weights 0,1,2 of upper face `k₁`:
  have ha_upper (v : Vertex 4) (hv : Cube.weight v < 3) : a (upperInit v hv) = a₀ (upperInit v hv) := by
    dsimp only [a]
    split_ifs with h
    · obtain ⟨m, hm, heq⟩ := h
      exact absurd heq.symm (wEdge5_ne_upperInit (Fin.succAbove_ne k₁ m).symm v (upperInit v hv).2)
    · rfl
  -- Verify `lower4 a j` equals `lower4 (update a₀ e_m (t_val m)) j` for each `m ∈ remW3, j = k₁.succAbove m`:
  have ha_lower (m : Fin 4) (hm : m ∈ remW3) :
      lower4 a (k₁.succAbove m) =
        lower4 (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) (t_val m hm))
          (k₁.succAbove m) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
    · have hlt := lower4_of_ne_top (k₁.succAbove m) hv
      simp only [lower4, ext0, hlt, ↓reduceDIte]
      set w := (⟨Fin.insertNth (k₁.succAbove m) false v, hlt⟩ : Cube.InitialVertex 4)
      by_cases hw : w = wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm
      · rw [hw, Function.update_self]
        dsimp only [a]
        have hex : ∃ m' : Fin 4, ∃ hm' : m' ∈ remW3,
            wEdge5 k₁ (k₁.succAbove m') (Fin.succAbove_ne k₁ m').symm =
            wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm := ⟨m, hm, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heqm := he_inj _ (Classical.choose_spec hex).1 m hm (Classical.choose_spec hex).2
        have ht_congr : ∀ {m₁ m₂ : Fin 4} (h₁ : m₁ ∈ remW3) (h₂ : m₂ ∈ remW3), m₁ = m₂ → t_val m₁ h₁ = t_val m₂ h₂ := by
          intro m₁ m₂ h₁ h₂ h; subst h; rfl
        exact ht_congr (Classical.choose_spec hex).1 hm heqm
      · rw [Function.update_of_ne hw]
        dsimp only [a]
        split_ifs with hex
        · obtain ⟨m', hm', heq⟩ := hex
          exfalso
          by_cases hm'm : m' = m
          · subst hm'm; exact hw heq.symm
          · have hjne : k₁.succAbove m ≠ k₁.succAbove m' := fun h ↦ hm'm (k₁.succAbove_right_injective h).symm
            exact wEdge5_ne_lowerInit_of_ne (Fin.succAbove_ne k₁ m').symm
              (Fin.succAbove_ne k₁ m) hjne v hv heq.symm
        · rfl
  -- Therefore on each `m ∈ remW3`, `lA_j ≠ 0` and `-lB_j = y m * lA_j`:
  have hlA_ne (m : Fin 4) (hm : m ∈ remW3) : eval a (lowerA4 (polyFn P) (k₁.succAbove m)) ≠ 0 := by
    rw [eval_lowerA4_eq_pderiv hMA, ha_lower m hm, ← eval_lowerA4_eq_pderiv hMA]
    exact (Classical.choose_spec (ht_ex m hm)).1
  have hlB_eq (m : Fin 4) (hm : m ∈ remW3) :
      -eval a (lowerB4 (polyFn P) (k₁.succAbove m)) =
        y m * eval a (lowerA4 (polyFn P) (k₁.succAbove m)) := by
    rw [eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, ha_lower m hm,
      ← eval_lowerA4_eq_pderiv hMA, ← eval_lowerB4_eq_topFreeB hMA]
    exact (Classical.choose_spec (ht_ex m hm)).2
  -- Now evaluate `upperB0, upperB1, upperA0, upperA1` at `a` using `homog4_scaled`!
  let u_prof : Vertex 4 → K := fun v ↦
    if hv : Cube.weight v < 3 then a₀ (upperInit v hv)
    else if Cube.weight v = 3 then y (lagW3Idx v)
    else 0
  have hD_prod_ne : (∏ v ∈ (Finset.univ.erase top4V).erase v₀,
      eval a (upperD4 (polyFn P) 1 k₁ v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
      have hv_ne0 : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hv_neT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      unfold upperD4
      rcases weight_cases (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceIte, map_one]; exact one_ne_zero
      · simp only [hw4, lt_irrefl, ↓reduceIte]
        have hv3 : Cube.weight v = 3 := by
          have := weight_insertNth_true_eq k₁ v
          omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hm_mem : lagW3Idx v ∈ remW3 := Finset.mem_erase.mpr ⟨fun h ↦ hv_ne0 (by rw [hv_eq, h]), Finset.mem_univ _⟩
        have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]
          exact missCoord_insertNth_true_lagW3 k₁ (lagW3Idx v)
        rw [hmiss]; exact hlA_ne _ hm_mem
      · exact absurd ((insertNth_eq_top5_iff k₁ true v).mp hw5).2 hv_neT
  have hmatch_other (v : Vertex 4) (hvT : v ≠ top4V) (hv0 : v ≠ v₀) :
      eval a (upperN4 (polyFn P) 0 k₁ v) = eval a (upperD4 (polyFn P) 1 k₁ v) * u_prof v := by
    unfold upperN4 upperD4
    rcases weight_cases (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
    · have hlt3 : Cube.weight v < 3 := by
        have := weight_insertNth_true_eq k₁ v
        omega
      simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, u_prof, hlt3]
      exact ha_upper v hlt3
    · have hv3 : Cube.weight v = 3 := by
        have := weight_insertNth_true_eq k₁ v
        omega
      have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
      have hm_mem : lagW3Idx v ∈ remW3 := Finset.mem_erase.mpr ⟨fun h ↦ hv0 (by rw [hv_eq, h]), Finset.mem_univ _⟩
      have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
        conv_lhs => rw [hv_eq]
        exact missCoord_insertNth_true_lagW3 k₁ (lagW3Idx v)
      simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hmiss, u_prof, hv3]
      rw [hlB_eq _ hm_mem]; ring
    · exact absurd ((insertNth_eq_top5_iff k₁ true v).mp hw5).2 hvT
  set D_prod := ∏ v ∈ (Finset.univ.erase top4V).erase v₀, eval a (upperD4 (polyFn P) 1 k₁ v)
  have hQ := multiAffine4_polyFn hMA
  have hD_prod_eq_B (d0 : K) :
      (∏ v : Vertex 4, eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ (C d0) v)) =
        d0 * D_prod := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
    have hT : eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ (C d0) top4V) = 1 := by
      rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_one]
    rw [hT, one_mul]
    have hv0_mem : v₀ ∈ Finset.univ.erase top4V :=
      Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, eval_C]
    congr 1
    exact Finset.prod_congr rfl fun v hv ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
  have hB0_ev : eval a (upperB0 (polyFn P) k₁ k₂) = D_prod * eval (Function.update u_prof v₀ 0) (topFreeB P) := by
    rw [upperB0, eval_homog4]
    have hsc := homog4_scaled hQ
      (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
      (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
      (f := Function.update (Function.update u_prof v₀ 0) top4V 0) (fun v ↦ by
        by_cases hvT : v = top4V
        · subst hvT
          rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
            upperN4_top4V', upperD4_top4V', Function.update_self]; simp
        · by_cases hv0 : v = v₀
          · subst hv0
            rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
              Function.update_self]; simp
          · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]
            exact hmatch_other v hvT hv0)
    rw [hsc, eval_topFreeB]
    have hp := hD_prod_eq_B 1
    simp only [map_one, one_mul] at hp
    rw [hp]; rfl
  have hB1_ev : eval a (upperB1 (polyFn P) k₁ k₂) = D_prod * eval u_prof (pderiv v₀ (topFreeB P)) := by
    rw [upperB1, eval_homog4]
    have hsp := homog4_split_slot (polyFn P)
      (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
      (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀
    simp only [Function.update_self, map_one, one_mul] at hsp
    have hsub : homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 0 v)) =
      homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) -
      homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) := by
      have hfu1 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 0 =
          fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu2 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 0 =
          fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 0 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu3 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 1 =
          fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu4 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 1 =
          fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      rw [hfu1, hfu2, hfu3, hfu4] at hsp
      linear_combination -hsp
    rw [hsub]
    have hsc1 := homog4_scaled hQ
      (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
      (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
      (f := Function.update (Function.update u_prof v₀ 1) top4V 0) (fun v ↦ by
        by_cases hvT : v = top4V
        · subst hvT
          rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
            upperN4_top4V', upperD4_top4V', Function.update_self]; simp
        · by_cases hv0 : v = v₀
          · subst hv0
            rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
              Function.update_self]; simp
          · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]
            exact hmatch_other v hvT hv0)
    have hsc0 := homog4_scaled hQ
      (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
      (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
      (f := Function.update (Function.update u_prof v₀ 0) top4V 0) (fun v ↦ by
        by_cases hvT : v = top4V
        · subst hvT
          rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
            upperN4_top4V', upperD4_top4V', Function.update_self]; simp
        · by_cases hv0 : v = v₀
          · subst hv0
            rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
              Function.update_self]; simp
          · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]
            exact hmatch_other v hvT hv0)
    rw [hsc1, hsc0, eval_pderiv_of_isMultiAffine (isMultiAffine_topFreeB hMA), eval_topFreeB, eval_topFreeB]
    have hp := hD_prod_eq_B 1
    simp only [map_one, one_mul] at hp
    rw [hp]; change D_prod * eval _ P - D_prod * eval _ P = _
    ring
  have hA0_ev : eval a (upperA0 (polyFn P) k₁ k₂) = D_prod * eval (Function.update u_prof v₀ 0) (pderiv top4V P) := by
    rw [upperA0, eval_homog4]
    have hsc := homog4_slope4_of_scaled' hQ
      (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v))
      (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v))
      (f := Function.update u_prof v₀ 0)
      (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperN4_top4V', map_one])
      (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_zero])
      (fun v hvT ↦ by
        by_cases hv0 : v = v₀
        · subst hv0; simp
        · simp only [Function.update_of_ne hv0, upperN4_of_ne_top4V' _ 1 0 k₁ hvT,
            upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
          exact hmatch_other v hvT hv0)
    rw [hsc]
    have hprod : (∏ v ∈ Finset.univ.erase top4V,
        eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) = D_prod := by
      have hv0_mem : v₀ ∈ Finset.univ.erase top4V :=
        Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, map_one, one_mul]
      exact Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hv).1,
          upperD4_of_ne_top4V' _ 0 1 k₁ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1]
    rw [hprod]
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ 0) 1
    linear_combination D_prod * h1
  have hA1_ev : eval a (upperA1 (polyFn P) k₁ k₂) = D_prod * eval u_prof (pderiv v₀ (pderiv top4V P)) := by
    rw [upperA1, eval_homog4]
    have hsp := homog4_split_slot (polyFn P)
      (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
      (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀
    simp only [Function.update_self, map_one, one_mul] at hsp
    have hsub : homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 0 v)) =
      homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) -
      homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) := by
      have hfu1 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 0 =
          fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu2 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 0 =
          fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 0 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu3 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 1 =
          fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      have hfu4 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 1 =
          fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v) := by
        funext v; by_cases hv : v = v₀ <;> simp [hv]
      rw [hfu1, hfu2, hfu3, hfu4] at hsp
      linear_combination -hsp
    rw [hsub]
    have hsc (c0 : K) : homog4 (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ (C c0) v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) =
      D_prod * eval (Function.update u_prof v₀ c0) (pderiv top4V P) := by
      have h1 := homog4_slope4_of_scaled' hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ (C c0) v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v))
        (f := Function.update u_prof v₀ c0)
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperN4_top4V', map_one])
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_zero])
        (fun v hvT ↦ by
          by_cases hv0 : v = v₀
          · subst hv0; simp
          · simp only [Function.update_of_ne hv0, upperN4_of_ne_top4V' _ 1 0 k₁ hvT,
              upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
            exact hmatch_other v hvT hv0)
      rw [h1]
      have hprod : (∏ v ∈ Finset.univ.erase top4V,
          eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) = D_prod := by
        have hv0_mem : v₀ ∈ Finset.univ.erase top4V :=
          Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, map_one, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hv).1,
            upperD4_of_ne_top4V' _ 0 1 k₁ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1]
      rw [hprod]
      unfold slope4 polyFn
      have h2 := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ c0) 1
      linear_combination D_prod * h2
    have hs1 := hsc 1; simp only [map_one] at hs1
    have hs0 := hsc 0; simp only [map_zero] at hs0
    rw [hs1, hs0, eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA)]
    ring
  -- Put it all together: `eval a (upperW Q k₁ k₂) = D_prod ^ 2 * eval y R ≠ 0`!
  intro h0
  have hev := congrArg (eval a) h0
  rw [map_zero] at hev
  simp only [upperW, map_sub, map_mul, hB0_ev, hB1_ev, hA0_ev, hA1_ev] at hev
  -- Compare `eval (Function.update u_prof v₀ 0) W` with `eval y R`!
  have hW_u : eval (Function.update u_prof v₀ 0) (topFreeB P) * eval u_prof (pderiv v₀ (pderiv top4V P)) -
      eval u_prof (pderiv v₀ (topFreeB P)) * eval (Function.update u_prof v₀ 0) (pderiv top4V P) =
      eval y R := by
    have hR_ev : eval y R = eval u_prof W := by
      dsimp only [R]; rw [eval_aeval_eq]
      congr 2; funext v; dsimp only [u_prof]; split_ifs <;> simp
    rw [hR_ev]
    -- `eval u_prof W = eval (Function.update u_prof v₀ 0) W` because `W.degreeOf v₀ = 0`!
    have h1 := eval_update_of_degreeOf_le_one (hdeg_W_v0.le.trans (Nat.zero_le 1)) u_prof (u_prof v₀)
    rw [Function.update_eq_self] at h1
    have hpd0 : pderiv v₀ W = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero]; omega
    rw [hpd0, map_zero, mul_zero, zero_add] at h1
    rw [h1]
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have hdA0 : eval (Function.update u_prof v₀ 0) (pderiv v₀ (pderiv top4V P)) =
        eval u_prof (pderiv v₀ (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdB0 : eval (Function.update u_prof v₀ 0) (pderiv v₀ (topFreeB P)) =
        eval u_prof (pderiv v₀ (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
    simp only [W, solveWronskian, map_sub, map_mul, hdA0, hdB0]
  have hfinal : D_prod ^ 2 * eval y R = 0 := by
    rw [← hW_u]; linear_combination hev
  exact mul_ne_zero (pow_ne_zero 2 hD_prod_ne) hyR hfinal

end BoxedGoldenDiff

/-! ## Section 3: Unconditional Theorem 1 (`midA = 0 ∧ midB = 0` under Exact Weight-3 Proportionality) -/

section TheoremOneMidZero

variable {K : Type*} [Field K]

/-- **10-line `natTrailingDegree` Boxed Contradiction Engine**:
Whenever two nonzero `t`-independent polynomials `P_L, P_R : Polynomial K` satisfy
`P_L * U₂(t)^2 = P_R * U₁(t)^2` at both `t₁` (where `U₁(t₁)(0) ≠ 0` and `U₂(t₁)(0) ≠ 0`)
and `t₀` (where `U₁(t₀)(0) = 0` and `U₂(t₀)(0) ≠ 0`), we obtain `False`! -/
theorem boxed_natTrailingDegree_contra
    {P_L P_R U₁_t₁ U₂_t₁ U₁_t₀ U₂_t₀ : Polynomial K}
    (hPL : P_L ≠ 0) (hPR : P_R ≠ 0)
    (heq₁ : P_L * U₂_t₁ ^ 2 = P_R * U₁_t₁ ^ 2)
    (hU₁_t₁ : U₁_t₁.eval 0 ≠ 0) (hU₂_t₁ : U₂_t₁.eval 0 ≠ 0)
    (heq₀ : P_L * U₂_t₀ ^ 2 = P_R * U₁_t₀ ^ 2)
    (hU₁_t₀ : U₁_t₀.eval 0 = 0) (hU₂_t₀ : U₂_t₀.eval 0 ≠ 0) :
    False := by
  have hne_of_eval {p : Polynomial K} (h : p.eval 0 ≠ 0) : p ≠ 0 :=
    fun h0 ↦ h (by rw [h0, Polynomial.eval_zero])
  have htr_zero {p : Polynomial K} (h : p.eval 0 ≠ 0) : p.natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero.mpr
    right; rwa [Polynomial.coeff_zero_eq_eval_zero]
  have h1 := congrArg Polynomial.natTrailingDegree heq₁
  rw [sq, sq,
      Polynomial.natTrailingDegree_mul hPL (mul_ne_zero (hne_of_eval hU₂_t₁) (hne_of_eval hU₂_t₁)),
      Polynomial.natTrailingDegree_mul hPR (mul_ne_zero (hne_of_eval hU₁_t₁) (hne_of_eval hU₁_t₁)),
      Polynomial.natTrailingDegree_mul (hne_of_eval hU₂_t₁) (hne_of_eval hU₂_t₁),
      Polynomial.natTrailingDegree_mul (hne_of_eval hU₁_t₁) (hne_of_eval hU₁_t₁),
      htr_zero hU₁_t₁, htr_zero hU₂_t₁] at h1
  have htr_eq : P_L.natTrailingDegree = P_R.natTrailingDegree := by omega
  by_cases hU10 : U₁_t₀ = 0
  · rw [hU10, zero_pow (by norm_num), mul_zero] at heq₀
    exact mul_ne_zero hPL (pow_ne_zero 2 (hne_of_eval hU₂_t₀)) heq₀
  · have htr_pos : 1 ≤ U₁_t₀.natTrailingDegree := by
      by_contra hlt
      have h0 : U₁_t₀.natTrailingDegree = 0 := by omega
      have hc0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hU10
      rw [h0, Polynomial.coeff_zero_eq_eval_zero] at hc0
      exact hc0 hU₁_t₀
    have h0 := congrArg Polynomial.natTrailingDegree heq₀
    rw [sq, sq,
        Polynomial.natTrailingDegree_mul hPL (mul_ne_zero (hne_of_eval hU₂_t₀) (hne_of_eval hU₂_t₀)),
        Polynomial.natTrailingDegree_mul hPR (mul_ne_zero hU10 hU10),
        Polynomial.natTrailingDegree_mul (hne_of_eval hU₂_t₀) (hne_of_eval hU₂_t₀),
        Polynomial.natTrailingDegree_mul hU10 hU10,
        htr_zero hU₂_t₀] at h0
    omega

/-- Helper: `m₁ < m₂ : Fin 4` gives `k₁ = m₁.castSucc ≠ m₂.succ = k₂` with exact slot & edge incidence. -/
theorem castSucc_ne_succ_of_lt {m₁ m₂ : Fin 4} (hlt : m₁ < m₂) :
    m₁.castSucc ≠ m₂.succ := by
  revert m₁ m₂ hlt; decide

private theorem edge5Of_castSucc_eq_wEdge5 {m₁ m₂ : Fin 4} (hlt : m₁ < m₂) :
    edge5Of m₁.castSucc m₂ = edge5OfW3 (wEdge5 m₁.castSucc m₂.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert m₁ m₂ hlt; decide

private theorem edge5Of_succ_eq_wEdge5 {m₁ m₂ : Fin 4} (hlt : m₁ < m₂) :
    edge5Of m₂.succ m₁ = edge5OfW3 (wEdge5 m₁.castSucc m₂.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert m₁ m₂ hlt; decide

private theorem faceW2Edge_ne_wEdge5_left {m₁ m₂ : Fin 4} (hlt : m₁ < m₂) (s : Fin 6) :
    faceW2Edge m₁.castSucc s ≠ edge5OfW3 (wEdge5 m₁.castSucc m₂.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert m₁ m₂ hlt s; decide

private theorem faceW2Edge_ne_wEdge5_right {m₁ m₂ : Fin 4} (hlt : m₁ < m₂) (s : Fin 6) :
    faceW2Edge m₂.succ s ≠ edge5OfW3 (wEdge5 m₁.castSucc m₂.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert m₁ m₂ hlt s; decide

private theorem edge5Of_ne_wEdge5_of_ne_faces {m₁ m₂ : Fin 4} (hlt : m₁ < m₂)
    (j : Fin 5) (hj1 : j ≠ m₁.castSucc) (hj2 : j ≠ m₂.succ) (q : Fin 4) :
    edge5Of j q ≠ edge5OfW3 (wEdge5 m₁.castSucc m₂.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert m₁ m₂ hlt j hj1 hj2 q; decide

private theorem edge5Of_disjoint_other {m₁ m₂ : Fin 4} (hlt : m₁ < m₂)
    (q₁ q₂ : Fin 4) (hq1 : q₁ ≠ m₂) (hq2 : q₂ ≠ m₁) :
    edge5Of m₁.castSucc q₁ ≠ edge5Of m₂.succ q₂ := by
  revert m₁ m₂ hlt q₁ q₂ hq1 hq2; decide

private theorem weight_wEdge5 {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    Cube.weight (wEdge5 k₁ k₂ hne).1 = 3 := by
  revert k₁ k₂ hne; decide

/-- For any nonzero multiaffine `F : MvPolynomial (Fin 4) K` vanishing on the diagonal `y = (t,t,t,t)`,
there exist slots `m₁ < m₂` with `pderiv m₁ F ≠ 0`, `pderiv m₂ F ≠ 0`, and **distinct `t`-roots**
on faces `k₁ = m₁.castSucc`, `k₂ = m₂.succ`! -/
theorem exists_distinct_root_slots [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (hFne : F ≠ 0)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0) :
    ∃ (m₁ m₂ : Fin 4) (hlt : m₁ < m₂),
      let k₁ := m₁.castSucc
      let k₂ := m₂.succ
      let eStar := edge5OfW3 (wEdge5 k₁ k₂ (castSucc_ne_succ_of_lt hlt))
      let F₁ := rename (edge5Of k₁) F
      let F₂ := rename (edge5Of k₂) F
      pderiv eStar F₁ ≠ 0 ∧ pderiv eStar F₂ ≠ 0 ∧
      aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) F₁ * pderiv eStar F₂ -
      aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) F₂ * pderiv eStar F₁ ≠ 0 := by
  classical
  -- First, `pderiv m F = 0` iff `F.degreeOf m = 0` (since `F` is multiaffine):
  have hpd_iff (m : Fin 4) : pderiv m F = 0 ↔ F.degreeOf m = 0 := by
    constructor
    · intro h0
      apply degreeOf_eq_zero_of_forall_support
      intro d hd
      have hle : d m ≤ 1 := (monomial_le_degreeOf m hd).trans (hMA m)
      by_contra hne
      have hm1 : d m = 1 := by omega
      have hc : (pderiv m F).coeff (d - Finsupp.single m 1) = 0 := by rw [h0]; rfl
      rw [coeff_pderiv] at hc
      have hadd : d - Finsupp.single m 1 + Finsupp.single m 1 = d := by
        ext q; by_cases hq : q = m
        · subst hq; simp [hm1]
        · simp [hq]
      rw [hadd] at hc
      have hsub0 : (d - Finsupp.single m 1 : Fin 4 →₀ ℕ) m = 0 := by simp [hm1]
      rw [hsub0, Nat.cast_zero, zero_add, mul_one] at hc
      exact (mem_support_iff.mp hd) hc
    · intro h0
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero]; omega
  -- Helper: `eval u (pderiv eStar (rename (edge5Of k) F)) = eval (u ∘ edge5Of k) (pderiv m F)` when `edge5Of k m = eStar`:
  have hren_pderiv (k : Fin 5) (m : Fin 4) (u : Edge5 → K) :
      eval u (pderiv (edge5Of k m) (rename (edge5Of k) F)) = eval (u ∘ edge5Of k) (pderiv m F) := by
    have hMA_ren : (rename (edge5Of k) F).degreeOf (edge5Of k m) ≤ 1 :=
      degreeOf_rename_le (edge5Of_injective_right k) F (edge5Of k m) hMA
    have h1 := eval_update_of_degreeOf_le_one hMA_ren u 1
    have h2 := eval_update_of_degreeOf_le_one (hMA m) (u ∘ edge5Of k) 1
    have hupd (c : K) : eval (Function.update u (edge5Of k m) c) (rename (edge5Of k) F) =
        eval (Function.update (u ∘ edge5Of k) m c) F := by
      rw [eval_rename]; congr 2; funext q
      by_cases hq : q = m
      · subst hq; simp
      · simp [hq, Function.update_of_ne (fun h ↦ hq (edge5Of_injective_right k h))]
    rw [hupd 1, hupd 0] at h1
    linear_combination h2 - h1
  -- Helper: `pderiv m F ≠ 0` implies `pderiv (edge5Of k m) (rename (edge5Of k) F) ≠ 0`:
  have hren_pderiv_ne (k : Fin 5) (m : Fin 4) (h : pderiv m F ≠ 0) :
      pderiv (edge5Of k m) (rename (edge5Of k) F) ≠ 0 := by
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr h
    let u : Edge5 → K := fun e ↦
      if h : ∃ q : Fin 4, edge5Of k q = e then y (Classical.choose h) else 0
    have hu : u ∘ edge5Of k = y := by
      funext q; dsimp only [Function.comp, u]
      have hex : ∃ q' : Fin 4, edge5Of k q' = edge5Of k q := ⟨q, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [edge5Of_injective_right k (Classical.choose_spec hex)]
    intro h0
    have hev := congrArg (eval u) h0
    rw [map_zero, hren_pderiv, hu] at hev
    exact hy hev
  -- Let `S = Finset.univ.filter (fun m ↦ pderiv m F ≠ 0)`. Show `2 ≤ S.card`!
  let S : Finset (Fin 4) := Finset.univ.filter fun m ↦ pderiv m F ≠ 0
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    by_cases h0 : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp h0
      have hall0 : ∀ m : Fin 4, F.degreeOf m = 0 := fun m ↦ (hpd_iff m).mp (by
        by_contra hne; have : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
        rw [hSempty] at this; exact Finset.notMem_empty m this)
      have htot0 : F.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
        have hdm0 : ∀ m : Fin 4, d m = 0 := fun m ↦ Nat.eq_zero_of_le_zero
          ((monomial_le_degreeOf m hd).trans (by rw [hall0 m]))
        simp [Finsupp.sum, hdm0]
      have hFC := totalDegree_eq_zero_iff_eq_C.mp htot0
      have hd0 := hdiag 0
      rw [hFC, eval_C] at hd0
      rw [hd0, map_zero] at hFC
      exact hFne hFC
    · have h1 : S.card = 1 := by omega
      obtain ⟨m₀, hS1⟩ := Finset.card_eq_one.mp h1
      have hother0 : ∀ m : Fin 4, m ≠ m₀ → F.degreeOf m = 0 := fun m hm ↦ (hpd_iff m).mp (by
        by_contra hne; have : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
        rw [hS1, Finset.mem_singleton] at this; exact hm this)
      -- Then `eval y F = eval (fun _ ↦ y m₀) F = 0` for ALL `y`, contradicting `F ≠ 0`!
      have hzero : F = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun y _ ↦ ?_
        have heq_const : eval y F = eval (fun _ ↦ y m₀) F := by
          rw [F.as_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [eval_monomial, eval_monomial]; congr 1
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          by_cases hmeq : m = m₀
          · subst hmeq; rfl
          · have hdm0 : d m = 0 := Nat.eq_zero_of_le_zero
              ((monomial_le_degreeOf m hd).trans (by rw [hother0 m hmeq]))
            simp [hdm0]
        rw [heq_const, hdiag (y m₀)]
      exact hFne hzero
  -- Now prove by contradiction: assume for EVERY `m₁ < m₂` in `S`, `rootDet = 0`!
  by_contra hnone
  push Not at hnone
  have hdet0 : ∀ m₁ m₂ : Fin 4, (hlt : m₁ < m₂) → m₁ ∈ S → m₂ ∈ S →
      let k₁ := m₁.castSucc
      let k₂ := m₂.succ
      let eStar := edge5OfW3 (wEdge5 k₁ k₂ (castSucc_ne_succ_of_lt hlt))
      let F₁ := rename (edge5Of k₁) F
      let F₂ := rename (edge5Of k₂) F
      aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) F₁ * pderiv eStar F₂ -
      aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) F₂ * pderiv eStar F₁ = 0 := by
    intro m₁ m₂ hlt hm1 hm2
    have hp1 : pderiv m₁ F ≠ 0 := (Finset.mem_filter.mp hm1).2
    have hp2 : pderiv m₂ F ≠ 0 := (Finset.mem_filter.mp hm2).2
    have h1 := hren_pderiv_ne m₁.castSucc m₂ hp2
    rw [edge5Of_castSucc_eq_wEdge5 hlt] at h1
    have h2 := hren_pderiv_ne m₂.succ m₁ hp1
    rw [edge5Of_succ_eq_wEdge5 hlt] at h2
    by_contra hne_det
    exact hnone m₁ m₂ hlt ⟨h1, h2, hne_det⟩
  -- From `hdet0`, for any `m₁ < m₂` in `S`, there is a constant `c : K` such that
  -- `eval (update y m₁ 0) F = c * eval y (pderiv m₁ F)` AND `eval (update y m₂ 0) F = c * eval y (pderiv m₂ F)`!
  have hpair_const : ∀ m₁ m₂ : Fin 4, m₁ < m₂ → m₁ ∈ S → m₂ ∈ S →
      ∃ c : K, (∀ y : Fin 4 → K, eval (Function.update y m₁ 0) F = c * eval y (pderiv m₁ F)) ∧
               (∀ y : Fin 4 → K, eval (Function.update y m₂ 0) F = c * eval y (pderiv m₂ F)) := by
    intro m₁ m₂ hlt hm1 hm2
    have hD0 := hdet0 m₁ m₂ hlt hm1 hm2
    set k₁ := m₁.castSucc
    set k₂ := m₂.succ
    set eStar := edge5OfW3 (wEdge5 k₁ k₂ (castSucc_ne_succ_of_lt hlt))
    -- Evaluating `hD0` at any `u` gives `eval (update (u ∘ edge5Of k₁) m₂ 0) F * eval (u ∘ edge5Of k₂) (pderiv m₁ F) =
    -- eval (update (u ∘ edge5Of k₂) m₁ 0) F * eval (u ∘ edge5Of k₁) (pderiv m₂ F)`!
    have hcross_u (y₁ y₂ : Fin 4 → K) :
        eval (Function.update y₁ m₂ 0) F * eval y₂ (pderiv m₁ F) =
        eval (Function.update y₂ m₁ 0) F * eval y₁ (pderiv m₂ F) := by
      let u : Edge5 → K := fun e ↦
        if h1 : ∃ q : Fin 4, q ≠ m₂ ∧ edge5Of k₁ q = e then y₁ (Classical.choose h1)
        else if h2 : ∃ q : Fin 4, q ≠ m₁ ∧ edge5Of k₂ q = e then y₂ (Classical.choose h2)
        else 0
      have hu1 (q : Fin 4) (hq : q ≠ m₂) : u (edge5Of k₁ q) = y₁ q := by
        have hex : ∃ q' : Fin 4, q' ≠ m₂ ∧ edge5Of k₁ q' = edge5Of k₁ q := ⟨q, hq, rfl⟩
        simp only [u, hex, ↓reduceDIte]
        rw [edge5Of_injective_right k₁ (Classical.choose_spec hex).2]
      have hu2 (q : Fin 4) (hq : q ≠ m₁) : u (edge5Of k₂ q) = y₂ q := by
        have hno1 : ¬ ∃ q' : Fin 4, q' ≠ m₂ ∧ edge5Of k₁ q' = edge5Of k₂ q := by
          rintro ⟨q', hq', heq⟩
          exact edge5Of_disjoint_other hlt q' q hq' hq heq
        have hex : ∃ q' : Fin 4, q' ≠ m₁ ∧ edge5Of k₂ q' = edge5Of k₂ q := ⟨q, hq, rfl⟩
        simp only [u, hno1, hex, ↓reduceDIte]
        rw [edge5Of_injective_right k₂ (Classical.choose_spec hex).2]
      have hev := congrArg (eval u) hD0
      simp only [map_sub, map_mul, map_zero, eval_aeval_eq] at hev
      -- Rewrite the 4 terms:
      have hterm1 : eval (fun e ↦ eval u (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0 e))
          (rename (edge5Of k₁) F) = eval (Function.update y₁ m₂ 0) F := by
        rw [eval_rename]; congr 2; funext q
        dsimp only [Function.comp]
        by_cases hq : q = m₂
        · subst hq; dsimp only [k₁, k₂, eStar]
          rw [edge5Of_castSucc_eq_wEdge5 hlt, Function.update_self, Function.update_self, map_zero]
        · have hne_e : edge5Of k₁ q ≠ eStar := by
            dsimp only [k₁, k₂, eStar]
            rw [← edge5Of_castSucc_eq_wEdge5 hlt]; exact fun h ↦ hq (edge5Of_injective_right _ h)
          simp [hq, hne_e, hu1 q hq]
      have hterm2 : eval (fun e ↦ eval u (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0 e))
          (rename (edge5Of k₂) F) = eval (Function.update y₂ m₁ 0) F := by
        rw [eval_rename]; congr 2; funext q
        dsimp only [Function.comp]
        by_cases hq : q = m₁
        · subst hq; dsimp only [k₁, k₂, eStar]
          rw [edge5Of_succ_eq_wEdge5 hlt, Function.update_self, Function.update_self, map_zero]
        · have hne_e : edge5Of k₂ q ≠ eStar := by
            dsimp only [k₁, k₂, eStar]
            rw [← edge5Of_succ_eq_wEdge5 hlt]; exact fun h ↦ hq (edge5Of_injective_right _ h)
          simp [hq, hne_e, hu2 q hq]
      have hterm3 : eval u (pderiv eStar (rename (edge5Of k₂) F)) = eval y₂ (pderiv m₁ F) := by
        rw [show eStar = edge5Of k₂ m₁ from (edge5Of_succ_eq_wEdge5 hlt).symm, hren_pderiv]
        have h1 := eval_update_of_degreeOf_le_one (hMA m₁) (u ∘ edge5Of k₂) 1
        have h2 := eval_update_of_degreeOf_le_one (hMA m₁) y₂ 1
        have hupd (c : K) : Function.update (u ∘ edge5Of k₂) m₁ c = Function.update y₂ m₁ c := by
          funext q; by_cases hq : q = m₁
          · subst hq; simp
          · simp [hq, hu2 q hq]
        rw [hupd 1, hupd 0] at h1
        linear_combination h2 - h1
      have hterm4 : eval u (pderiv eStar (rename (edge5Of k₁) F)) = eval y₁ (pderiv m₂ F) := by
        rw [show eStar = edge5Of k₁ m₂ from (edge5Of_castSucc_eq_wEdge5 hlt).symm, hren_pderiv]
        have h1 := eval_update_of_degreeOf_le_one (hMA m₂) (u ∘ edge5Of k₁) 1
        have h2 := eval_update_of_degreeOf_le_one (hMA m₂) y₁ 1
        have hupd (c : K) : Function.update (u ∘ edge5Of k₁) m₂ c = Function.update y₁ m₂ c := by
          funext q; by_cases hq : q = m₂
          · subst hq; simp
          · simp [hq, hu1 q hq]
        rw [hupd 1, hupd 0] at h1
        linear_combination h2 - h1
      rw [hterm1, hterm2, hterm3, hterm4] at hev
      exact sub_eq_zero.mp hev
    obtain ⟨y₂, hy₂⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp hm1).2
    obtain ⟨y₁, hy₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp hm2).2
    let c := eval (Function.update y₂ m₁ 0) F / eval y₂ (pderiv m₁ F)
    refine ⟨c, fun y ↦ ?_, fun y ↦ ?_⟩
    · have h1 := hcross_u y₁ y₂
      have h2 := hcross_u y₁ y
      have hce : eval (Function.update y₁ m₂ 0) F = c * eval y₁ (pderiv m₂ F) := by
        dsimp only [c]; field_simp [hy₂]; linear_combination h1
      rw [hce] at h2
      have h3 : eval y₁ (pderiv m₂ F) * (eval (Function.update y m₁ 0) F - c * eval y (pderiv m₁ F)) = 0 := by
        linear_combination -h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hy₁)
    · have h2 := hcross_u y y₂
      dsimp only [c]; field_simp [hy₂]; linear_combination h2
  -- Pick one pair `a < b` in `S`, giving a single constant `c` that works for ALL `m ∈ S`!
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
  · obtain ⟨c, hca, hcb⟩ := hpair_const a b hlt_ab haS hbS
    have hcall (m : Fin 4) (hm : m ∈ S) :
        ∀ y : Fin 4 → K, eval (Function.update y m 0) F = c * eval y (pderiv m F) := by
      by_cases hma : m = a
      · subst hma; exact hca
      · rcases lt_or_gt_of_ne hma with hlt | hgt
        · obtain ⟨c', hcm, hca'⟩ := hpair_const m a hlt hm haS
          obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp haS).2
          have hcc' : c' = c := by
            have h1 := hca y0; have h2 := hca' y0
            exact mul_right_cancel₀ hy0 (h2.symm.trans h1)
          rw [← hcc']; exact hcm
        · obtain ⟨c', hca', hcm⟩ := hpair_const a m hgt haS hm
          obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp haS).2
          have hcc' : c' = c := by
            have h1 := hca y0; have h2 := hca' y0
            exact mul_right_cancel₀ hy0 (h2.symm.trans h1)
          rw [← hcc']; exact hcm
    -- Therefore for EVERY `m : Fin 4` and EVERY `y : Fin 4 → K`,
    -- `eval y F = (y m + c) * eval y (pderiv m F)` (for `m ∈ S`) or `eval (update y m (1 - c)) F = eval y F` (for `m ∉ S`)!
    -- Even simpler: `eval (update y m (1 - c)) F = eval y (pderiv m F)` for `m ∈ S`, AND wait:
    -- For ANY `y : Fin 4 → K`, changing coord `m` to `1 - c` multiplies `eval y F` by `1 / (y m + c)` when `y m + c ≠ 0`!
    -- Directly: `eval (update y m (1 - c)) F = (1 - c + c) * eval y (pderiv m F) = eval y (pderiv m F)`,
    -- so `eval y F = (y m + c) * eval (update y m (1 - c)) F` for EVERY `m ∈ S` and EVERY `y`!
    have hshift_S (m : Fin 4) (hm : m ∈ S) (y : Fin 4 → K) :
        eval y F = (y m + c) * eval (Function.update y m (1 - c)) F := by
      have h1 := eval_update_of_degreeOf_le_one (hMA m) y (y m)
      rw [Function.update_eq_self] at h1
      have h2 := eval_update_of_degreeOf_le_one (hMA m) y (1 - c)
      rw [hcall m hm y] at h1 h2
      linear_combination h1 - (y m + c) * h2
    have hshift_notS (m : Fin 4) (hm : m ∉ S) (y : Fin 4 → K) :
        eval y F = eval (Function.update y m (1 - c)) F := by
      have hdeg0 : F.degreeOf m = 0 := (hpd_iff m).mp (by
        by_contra hne; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
      have hpd0 : pderiv m F = 0 := (hpd_iff m).mpr hdeg0
      have h1 := eval_update_of_degreeOf_le_one (hMA m) y (y m)
      rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at h1
      have h2 := eval_update_of_degreeOf_le_one (hMA m) y (1 - c)
      rw [hpd0, map_zero, mul_zero, zero_add] at h2
      exact h1.trans h2.symm
    -- Now step through `m = 0, 1, 2, 3` for ANY `y : Fin 4 → K`: `eval y F = (∏ m ∈ S, (y m + c)) * eval (fun _ ↦ 1 - c) F = 0`!
    have hF_eval0 (y : Fin 4 → K) : eval y F = 0 := by
      have step (m : Fin 4) (g : Fin 4 → K) :
          eval (Function.update g m (1 - c)) F = 0 → eval g F = 0 := fun h0 ↦ by
        by_cases hm : m ∈ S
        · rw [hshift_S m hm g, h0, mul_zero]
        · rw [hshift_notS m hm g, h0]
      apply step 0; apply step 1; apply step 2; apply step 3
      have hall : Function.update (Function.update (Function.update (Function.update y 0 (1 - c)) 1 (1 - c)) 2 (1 - c)) 3 (1 - c) =
          fun _ ↦ 1 - c := by
        funext m; fin_cases m <;> simp
      rw [hall]; exact hdiag (1 - c)
    exact hFne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun y _ ↦ hF_eval0 y)
  · obtain ⟨c, hcb, hca⟩ := hpair_const b a hlt_ba hbS haS
    have hcall (m : Fin 4) (hm : m ∈ S) :
        ∀ y : Fin 4 → K, eval (Function.update y m 0) F = c * eval y (pderiv m F) := by
      by_cases hma : m = a
      · subst hma; exact hca
      · rcases lt_or_gt_of_ne hma with hlt | hgt
        · obtain ⟨c', hcm, hca'⟩ := hpair_const m a hlt hm haS
          obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp haS).2
          have hcc' : c' = c := mul_right_cancel₀ hy0 ((hca' y0).symm.trans (hca y0))
          rw [← hcc']; exact hcm
        · obtain ⟨c', hca', hcm⟩ := hpair_const a m hgt haS hm
          obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (Finset.mem_filter.mp haS).2
          have hcc' : c' = c := mul_right_cancel₀ hy0 ((hca' y0).symm.trans (hca y0))
          rw [← hcc']; exact hcm
    have hshift_S (m : Fin 4) (hm : m ∈ S) (y : Fin 4 → K) :
        eval y F = (y m + c) * eval (Function.update y m (1 - c)) F := by
      have h1 := eval_update_of_degreeOf_le_one (hMA m) y (y m)
      rw [Function.update_eq_self] at h1
      have h2 := eval_update_of_degreeOf_le_one (hMA m) y (1 - c)
      rw [hcall m hm y] at h1 h2
      linear_combination h1 - (y m + c) * h2
    have hshift_notS (m : Fin 4) (hm : m ∉ S) (y : Fin 4 → K) :
        eval y F = eval (Function.update y m (1 - c)) F := by
      have hdeg0 : F.degreeOf m = 0 := (hpd_iff m).mp (by
        by_contra hne; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
      have hpd0 : pderiv m F = 0 := (hpd_iff m).mpr hdeg0
      have h1 := eval_update_of_degreeOf_le_one (hMA m) y (y m)
      rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at h1
      have h2 := eval_update_of_degreeOf_le_one (hMA m) y (1 - c)
      rw [hpd0, map_zero, mul_zero, zero_add] at h2
      exact h1.trans h2.symm
    have hF_eval0 (y : Fin 4 → K) : eval y F = 0 := by
      have step (m : Fin 4) (g : Fin 4 → K) :
          eval (Function.update g m (1 - c)) F = 0 → eval g F = 0 := fun h0 ↦ by
        by_cases hm : m ∈ S
        · rw [hshift_S m hm g, h0, mul_zero]
        · rw [hshift_notS m hm g, h0]
      apply step 0; apply step 1; apply step 2; apply step 3
      have hall : Function.update (Function.update (Function.update (Function.update y 0 (1 - c)) 1 (1 - c)) 2 (1 - c)) 3 (1 - c) =
          fun _ ↦ 1 - c := by
        funext m; fin_cases m <;> simp
      rw [hall]; exact hdiag (1 - c)
    exact hFne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun y _ ↦ hF_eval0 y)

/-- **Unconditional Theorem 1 (`midA_and_midB_eq_zero_of_exactTopProp`)**:
For EVERY `AllDegCandidate P` of arbitrary degree `d ≤ 16` over an infinite field `K` with
`layerPoly P = 0`, if at `(x₀, x₁, x₂) ∈ K³` we have `topA P x₀ x₁ x₂ ≠ 0` and
`topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂`, then BOTH:
`midA P x₁ x₂ c = 0` AND `midB P x₁ x₂ c = 0`! -/
theorem midA_and_midB_eq_zero_of_exactTopProp [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    {x₀ x₁ x₂ c : K} (hAne : topA P x₀ x₁ x₂ ≠ 0)
    (hprop : topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂) :
    midA P x₁ x₂ c = 0 ∧ midB P x₁ x₂ c = 0 := by
  classical
  have hMA := h.multiAffine
  have hQ := multiAffine4_polyFn hMA
  have hcross_all : ∀ k₁ k₂ : Fin 5, crossPoly4 (polyFn P) k₁ k₂ = 0 :=
    fun k₁ k₂ ↦ crossPoly4_eq_zero_of_consistent5 hQ h.consistent k₁ k₂
  obtain ⟨m₁, m₂, hlt, hp1, hp2, hdet⟩ :=
    exists_distinct_root_slots (isMultiAffine_topA hMA x₀ x₁ x₂) hAne (eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂)
  set k₁ := m₁.castSucc
  set k₂ := m₂.succ
  have hne : k₁ ≠ k₂ := castSucc_ne_succ_of_lt hlt
  set eV := wEdge5 k₁ k₂ hne
  set eStar := edge5OfW3 eV
  set topAFace : Fin 5 → MvPolynomial Edge5 K := fun j ↦ rename (edge5Of j) (topA P x₀ x₁ x₂)
  have htopAFace_ne (j : Fin 5) : topAFace j ≠ 0 := fun h0 ↦
    hAne (MvPolynomial.rename_injective (edge5Of j) (edge5Of_injective_right j) (by simpa [topAFace] using h0))
  -- Pick `a₁ : InitialData 4 K` where `W₁ * Ω₂ ≠ 0` and `W₂ * Ω₁ ≠ 0`:
  set W1O2 := upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂
  set W2O1 := upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁
  have hW1O2_ne : W1O2 ≠ 0 :=
    mul_ne_zero (upperW_ne_zero h.irreducible h.fullSupport hMA hne)
      (lowerOmega_ne_zero h.irreducible h.fullSupport hMA k₁ k₂)
  have hW2O1_ne : W2O1 ≠ 0 :=
    mul_ne_zero (upperW_ne_zero h.irreducible h.fullSupport hMA hne.symm)
      (lowerOmega_ne_zero h.irreducible h.fullSupport hMA k₂ k₁)
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hW1O2_ne hW2O1_ne)
  rw [map_mul] at ha₁
  have ha₁_L : eval a₁ W1O2 ≠ 0 := left_ne_zero_of_mul ha₁
  have ha₁_R : eval a₁ W2O1 ≠ 0 := right_ne_zero_of_mul ha₁
  -- Helper: evaluate `upperA4` and `upperB4` at `w3PerturbInit x₀ x₁ x₂ 0 u 1` (just like `InversionAndMidCollapse`):
  have hupper_eval (u : Edge5 → K) (k : Fin 5) :
      eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (upperA4 (polyFn P) k) =
        (∏ v ∈ Finset.univ.erase top4V, eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (upperD4 (polyFn P) 1 k v)) *
          eval (fun s ↦ u (faceW2Edge k s)) (midA P x₁ x₂ c) ∧
      eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (upperB4 (polyFn P) k) =
        (∏ v ∈ Finset.univ.erase top4V, eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (upperD4 (polyFn P) 1 k v)) *
          eval (fun s ↦ u (faceW2Edge k s)) (midB P x₁ x₂ c) ∧
      (∏ v ∈ Finset.univ.erase top4V, eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (upperD4 (polyFn P) 1 k v)) =
        ∏ j ∈ Finset.univ.erase k, eval u (topAFace j) := by
    let a := w3PerturbInit x₀ x₁ x₂ 0 u 1
    have hlow_prof (j : Fin 5) : lower4 a j = topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile_top4V]
      · simpa [a] using lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ 0 u 1 j hv
    have hla (j : Fin 5) : eval a (lowerA4 (polyFn P) j) = eval u (topAFace j) := by
      rw [eval_lowerA4_eq_pderiv hMA, hlow_prof j, ← eval_topA]
      dsimp only [topAFace]; rw [eval_rename]; rfl
    have hlb (j : Fin 5) : eval a (lowerB4 (polyFn P) j) = (-c) * eval u (topAFace j) := by
      rw [eval_lowerB4_eq_topFreeB hMA, hlow_prof j, eval_topFreeB]
      have hup : Function.update (topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0) top4V 0 =
          topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [topProfile_top4V]
        · simp [hv]
      rw [hup, ← eval_topB, hprop, map_mul, eval_C]
      dsimp only [topAFace]; rw [eval_rename]; rfl
    have hupper_match (v : Vertex 4) (hv : v ≠ top4V) :
        eval a (upperN4 (polyFn P) 0 k v) =
          eval a (upperD4 (polyFn P) 1 k v) * midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0 v := by
      dsimp only [upperN4, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · have hws := weight_insertNth_true_eq k v
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, a, w3PerturbInit]
        have hlt3 : Cube.weight v ≤ 2 := by omega
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hcases with h | h | h
        · simp [hws, h, midProfile]
        · simp [hws, h, midProfile]
        · simp only [hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
            show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, midProfile,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
          congr 1; unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
      · have hws := weight_insertNth_true_eq k v
        have hv3 : Cube.weight v = 3 := by omega
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlb, hla, midProfile, hv3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        ring
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
    have hprod_eq : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) =
        ∏ j ∈ Finset.univ.erase k, eval u (topAFace j) := by
      -- Only the 4 weight-3 vertices `lagW3 m` contribute non-`1` factors, mapping bijectively via `k.succAbove`:
      have hfilt : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) =
          ∏ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ Cube.weight v = 3),
            eval a (upperD4 (polyFn P) 1 k v) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase top4V) (fun v ↦ Cube.weight v = 3)]
        have hone : (∏ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ Cube.weight v = 3),
            eval a (upperD4 (polyFn P) 1 k v)) = 1 :=
          Finset.prod_eq_one fun v hv ↦ by
            have hvT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
            have hv3 : Cube.weight v ≠ 3 := (Finset.mem_filter.mp hv).2
            have hle := Cube.CountingCompletion.weight_le v
            have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvT ((weight_eq_four_iff v).mp h4)
            have hw3 : Cube.weight (Fin.insertNth k true v) < 4 := by
              have := weight_insertNth_true_eq k v; omega
            simp [upperD4, hw3]
        rw [hone, mul_one]
      rw [hfilt]
      refine Finset.prod_bij (fun v _ ↦ k.succAbove (lagW3Idx v)) ?_ ?_ ?_ ?_
      · intro v _
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k _, Finset.mem_univ _⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have hi := k.succAbove_right_injective heq
        rw [← lagW3_lagW3Idx h1, ← lagW3_lagW3Idx h2, hi]
      · intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        refine ⟨lagW3 (slotOfFace k j), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩,
            weight_lagW3' (slotOfFace k j)⟩
        · rw [lagW3Idx_lagW3, succAbove_slotOfFace hjk.symm]
      · intro v hv
        have hv3 : Cube.weight v = 3 := (Finset.mem_filter.mp hv).2
        have hw4 : Cube.weight (Fin.insertNth k true v) = 4 := by
          have := weight_insertNth_true_eq k v; omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]
          exact missCoord_insertNth_true_lagW3 k (lagW3Idx v)
        simp only [upperD4, hw4, lt_irrefl, ↓reduceIte, hmiss, hla]
    refine ⟨?_, ?_, hprod_eq⟩
    · rw [upperA4, eval_homog4, eval_midA]
      have hsc := homog4_slope4_of_scaled' hQ
        (n := fun v ↦ eval a (upperN4 (polyFn P) 1 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 0 k v))
        (f := midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0)
        (by simp [upperN4_top4V']) (by simp [upperD4_top4V'])
        (fun v hv ↦ by
          rw [upperN4_of_ne_top4V' _ 1 0 k hv, upperD4_of_ne_top4V' _ 0 1 k hv]
          exact hupper_match v hv)
      rw [hsc]
      have hpe : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 0 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v) :=
        Finset.prod_congr rfl fun v hv ↦ congrArg (eval a) (upperD4_of_ne_top4V' _ 0 1 k (Finset.mem_erase.mp hv).1)
      rw [hpe]
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0) 1
      have hslope : slope4 (polyFn P) (midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0) =
          eval (midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0) (pderiv top4V P) := by
        unfold slope4 polyFn; linear_combination h1
      rw [hslope]
    · rw [upperB4, eval_homog4, eval_midB]
      have hsc := homog4_scaled hQ
        (n := fun v ↦ eval a (upperN4 (polyFn P) 0 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 1 k v))
        (f := midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0) (fun v ↦ by
          by_cases hv : v = top4V
          · subst hv; simp [upperN4_top4V', upperD4_top4V', midProfile_top4V]
          · exact hupper_match v hv)
      rw [hsc]
      have hT : eval a (upperD4 (polyFn P) 1 k top4V) = 1 := by simp [upperD4_top4V']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), hT, one_mul]; rfl
  -- Reusable channel killer: if `M ∈ {midA, midB}` is nonzero and satisfies the boxed identity, `False`!
  have hkill_channel (M : MvPolynomial (Fin 6) K)
      (U : Fin 5 → MvPolynomial (Cube.InitialVertex 4) K)
      (hU_eval : ∀ u k, eval (w3PerturbInit x₀ x₁ x₂ 0 u 1) (U k) =
        (∏ j ∈ Finset.univ.erase k, eval u (topAFace j)) * eval (fun s ↦ u (faceW2Edge k s)) M)
      (hboxed : W1O2 * (U k₂) ^ 2 = W2O1 * (U k₁) ^ 2) :
      M = 0 := by
    by_contra hMne
    -- Pick `u : Edge5 → K` where `M(faceW2Edge k₁)`, `M(faceW2Edge k₂)`, `∏_{j ∉ {k₁,k₂}} topAFace j`,
    -- `∂_{e*} topAFace k₁`, `∂_{e*} topAFace k₂`, and `rootDet` are ALL nonzero!
    have hface_inj (k : Fin 5) : Function.Injective (faceW2Edge k) := by
      intro s₁ s₂ h; revert k s₁ s₂ h; decide
    have hM1 : rename (faceW2Edge k₁) M ≠ 0 := fun h0 ↦
      hMne (MvPolynomial.rename_injective _ (hface_inj k₁) (by simpa using h0))
    have hM2 : rename (faceW2Edge k₂) M ≠ 0 := fun h0 ↦
      hMne (MvPolynomial.rename_injective _ (hface_inj k₂) (by simpa using h0))
    let remFaces : Finset (Fin 5) := (Finset.univ.erase k₁).erase k₂
    let G : MvPolynomial Edge5 K :=
      rename (faceW2Edge k₁) M * rename (faceW2Edge k₂) M *
      (∏ j ∈ remFaces, topAFace j) *
      pderiv eStar (topAFace k₁) * pderiv eStar (topAFace k₂) *
      (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₁) *
         pderiv eStar (topAFace k₂) -
       aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₂) *
         pderiv eStar (topAFace k₁))
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hM1 hM2)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ htopAFace_ne j)) hp1) hp2) hdet
    obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
    simp only [G, map_mul, map_prod, map_sub] at hu
    have huM1 : eval (fun s ↦ u (faceW2Edge k₁ s)) M ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))))
      rw [eval_rename] at h1; exact h1
    have huM2 : eval (fun s ↦ u (faceW2Edge k₂ s)) M ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))))
      rw [eval_rename] at h1; exact h1
    have huRem : ∀ j ∈ remFaces, eval u (topAFace j) ≠ 0 := fun j hj ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))) j hj
    have hup1 : eval u (pderiv eStar (topAFace k₁)) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
    have hup2 : eval u (pderiv eStar (topAFace k₂)) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have huDet : eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₁)) *
        eval u (pderiv eStar (topAFace k₂)) -
        eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₂)) *
        eval u (pderiv eStar (topAFace k₁)) ≠ 0 := right_ne_zero_of_mul hu
    -- Note `topAFace k₁` and `topAFace k₂` are degree ≤ 1 in `eStar`:
    have hdeg_f (k : Fin 5) : (topAFace k).degreeOf eStar ≤ 1 :=
      degreeOf_rename_le (edge5Of_injective_right k) (topA P x₀ x₁ x₂) eStar (isMultiAffine_topA hMA x₀ x₁ x₂)
    have hlin_f (k : Fin 5) (t : K) :
        eval (Function.update u eStar t) (topAFace k) =
          eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k)) +
          t * eval u (pderiv eStar (topAFace k)) := by
      have h1 := eval_update_of_degreeOf_le_one (hdeg_f k) u t
      have h0 : eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k)) =
          eval (Function.update u eStar 0) (topAFace k) := by
        rw [eval_aeval_eq]; congr 2; funext e; by_cases he : e = eStar <;> simp [he]
      rw [h0]; linear_combination h1
    -- Define `t₀` = root of `topAFace k₂` (so `U k₁` vanishes at `t₀`, `U k₂` does NOT!),
    -- and pick `t₁` where BOTH `topAFace k₁` and `topAFace k₂` are nonzero!
    set a10 := eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₁))
    set a20 := eval u (aeval (Function.update (X : Edge5 → MvPolynomial Edge5 K) eStar 0) (topAFace k₂))
    set a11 := eval u (pderiv eStar (topAFace k₁))
    set a21 := eval u (pderiv eStar (topAFace k₂))
    let t₀ : K := -a20 / a21
    have ht0_k2 : eval (Function.update u eStar t₀) (topAFace k₂) = 0 := by
      rw [hlin_f k₂ t₀]; dsimp only [t₀]; field_simp [hup2]; ring
    have ht0_k1 : eval (Function.update u eStar t₀) (topAFace k₁) ≠ 0 := by
      rw [hlin_f k₁ t₀]; dsimp only [t₀]; intro h0
      apply huDet
      have h1 : a21 * (a10 + (-a20 / a21) * a11) = 0 := by rw [h0, mul_zero]
      have h2 : a21 * (a10 + (-a20 / a21) * a11) = a10 * a21 - a20 * a11 := by field_simp [hup2]; ring
      rw [h2] at h1; exact h1
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset ({-a10 / a11, -a20 / a21} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁
    have ht1_k1 : eval (Function.update u eStar t₁) (topAFace k₁) ≠ 0 := by
      rw [hlin_f k₁ t₁]; intro h0; apply ht₁.1; field_simp [hup1]; linear_combination h0
    have ht1_k2 : eval (Function.update u eStar t₁) (topAFace k₂) ≠ 0 := by
      rw [hlin_f k₂ t₁]; intro h0; apply ht₁.2; field_simp [hup2]; linear_combination h0
    -- Build the polynomial line `γ t : InitialVertex 4 → Polynomial K` with `γ t eV = C t`!
    let a₀_u := w3PerturbInit x₀ x₁ x₂ 0 u 1
    let γ (t : K) : Cube.InitialVertex 4 → Polynomial K := fun w ↦
      if w = eV then Polynomial.C t
      else Polynomial.C (a₀_u w) + Polynomial.X * Polynomial.C (a₁ w - a₀_u w)
    have hγ_eval0 (t : K) (w : Cube.InitialVertex 4) :
        (γ t w).eval 0 = w3PerturbInit x₀ x₁ x₂ 0 (Function.update u eStar t) 1 w := by
      by_cases hw : w = eV
      · subst hw
        have hw3 : Cube.weight eV.1 = 3 := weight_wEdge5 hne
        simp only [γ, ↓reduceIte, Polynomial.eval_C, w3PerturbInit, hw3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          zero_add, one_mul, eStar, Function.update_self]
      · simp only [γ, hw, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero, a₀_u, w3PerturbInit]
        split_ifs with h0 h1 h2
        · rfl
        · rfl
        · rfl
        · have hne_e : edge5OfW3 w ≠ eStar := by
            intro heq; apply hw
            have h3w : Cube.weight w.1 = 3 := by have := w.2; omega
            have h3e : Cube.weight eV.1 = 3 := weight_wEdge5 hne
            have hinj : ∀ v₁ v₂ : Cube.InitialVertex 4,
                Cube.weight v₁.1 = 3 → Cube.weight v₂.1 = 3 → edge5OfW3 v₁ = edge5OfW3 v₂ → v₁ = v₂ := by
              intro v₁ v₂ hv1 hv2 he; revert v₁ v₂ hv1 hv2 he; decide
            exact hinj w eV h3w h3e heq
          rw [Function.update_of_ne hne_e]
    have hγ_eval1 (t : K) (w : Cube.InitialVertex 4) :
        (γ t w).eval 1 = Function.update a₁ eV t w := by
      by_cases hw : w = eV
      · subst hw; simp [γ]
      · simp [γ, hw]
    have hP_indep (Q : MvPolynomial (Cube.InitialVertex 4) K)
        (hQ_indep : ∀ a t, eval (Function.update a eV t) Q = eval a Q) (t : K) :
        aeval (γ t) Q = aeval (γ 0) Q := by
      apply Polynomial.funext; intro ε
      rw [eval_aeval_poly, eval_aeval_poly]
      have hfun : (fun w ↦ (γ t w).eval ε) = Function.update (fun w ↦ (γ 0 w).eval ε) eV t := by
        funext w; by_cases hw : w = eV
        · subst hw; simp [γ]
        · simp [γ, hw]
      rw [hfun, hQ_indep]
    have hW1O2_indep : ∀ a t, eval (Function.update a eV t) W1O2 = eval a W1O2 := fun a t ↦ by
      dsimp only [W1O2, eV]
      rw [map_mul, map_mul, eval_upperW_update_wEdge5 hMA hne, eval_lowerOmega_update_wEdge5 hMA hne]
    have hW2O1_indep : ∀ a t, eval (Function.update a eV t) W2O1 = eval a W2O1 := fun a t ↦ by
      have hsym : eV = wEdge5 k₂ k₁ hne.symm := (wEdge5_symm k₂ k₁ hne.symm).symm
      rw [hsym]
      simp only [W2O1, map_mul, eval_upperW_update_wEdge5 hMA hne.symm, eval_lowerOmega_update_wEdge5 hMA hne.symm]
    set P_L := aeval (γ 0) W1O2
    set P_R := aeval (γ 0) W2O1
    have hPL_ne : P_L ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 1) h0
      rw [Polynomial.eval_zero, eval_aeval_poly] at hev
      have hfun : (fun w ↦ (γ 0 w).eval 1) = Function.update a₁ eV 0 := funext (hγ_eval1 0)
      rw [hfun, hW1O2_indep] at hev
      exact ha₁_L hev
    have hPR_ne : P_R ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 1) h0
      rw [Polynomial.eval_zero, eval_aeval_poly] at hev
      have hfun : (fun w ↦ (γ 0 w).eval 1) = Function.update a₁ eV 0 := funext (hγ_eval1 0)
      rw [hfun, hW2O1_indep] at hev
      exact ha₁_R hev
    have hbox_at (t : K) :
        P_L * (aeval (γ t) (U k₂)) ^ 2 = P_R * (aeval (γ t) (U k₁)) ^ 2 := by
      have h1 := congrArg (aeval (γ t)) hboxed
      simp only [map_mul, map_pow, hP_indep W1O2 hW1O2_indep t, hP_indep W2O1 hW2O1_indep t] at h1
      exact h1
    have hU0 (t : K) (k : Fin 5) :
        (aeval (γ t) (U k)).eval 0 =
          (∏ j ∈ Finset.univ.erase k, eval (Function.update u eStar t) (topAFace j)) *
            eval (fun s ↦ Function.update u eStar t (faceW2Edge k s)) M := by
      rw [eval_aeval_poly]
      have hfun : (fun w ↦ (γ t w).eval 0) = w3PerturbInit x₀ x₁ x₂ 0 (Function.update u eStar t) 1 :=
        funext (hγ_eval0 t)
      rw [hfun, hU_eval]
    have hrem_upd (t : K) (j : Fin 5) (hj : j ∈ remFaces) :
        eval (Function.update u eStar t) (topAFace j) = eval u (topAFace j) := by
      have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
      dsimp only [topAFace]; rw [eval_rename, eval_rename]; congr 2; funext q
      exact Function.update_of_ne (edge5Of_ne_wEdge5_of_ne_faces hlt j hj1 hj2 q) _ _
    have hM_upd1 (t : K) : (fun s ↦ Function.update u eStar t (faceW2Edge k₁ s)) = fun s ↦ u (faceW2Edge k₁ s) :=
      funext fun s ↦ Function.update_of_ne (faceW2Edge_ne_wEdge5_left hlt s) _ _
    have hM_upd2 (t : K) : (fun s ↦ Function.update u eStar t (faceW2Edge k₂ s)) = fun s ↦ u (faceW2Edge k₂ s) :=
      funext fun s ↦ Function.update_of_ne (faceW2Edge_ne_wEdge5_right hlt s) _ _
    have hprod_k1 (t : K) :
        (∏ j ∈ Finset.univ.erase k₁, eval (Function.update u eStar t) (topAFace j)) =
          eval (Function.update u eStar t) (topAFace k₂) * ∏ j ∈ remFaces, eval u (topAFace j) := by
      have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase k₁) _ hk2_mem]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ hrem_upd t j hj
    have hprod_k2 (t : K) :
        (∏ j ∈ Finset.univ.erase k₂, eval (Function.update u eStar t) (topAFace j)) =
          eval (Function.update u eStar t) (topAFace k₁) * ∏ j ∈ remFaces, eval u (topAFace j) := by
      have hk1_mem : k₁ ∈ Finset.univ.erase k₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase k₂) _ hk1_mem]
      have hset : (Finset.univ.erase k₂).erase k₁ = remFaces := by ext j; simp [remFaces, and_comm]
      rw [hset]; congr 1; exact Finset.prod_congr rfl fun j hj ↦ hrem_upd t j hj
    have hrem_prod_ne : (∏ j ∈ remFaces, eval u (topAFace j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr huRem
    exact boxed_natTrailingDegree_contra hPL_ne hPR_ne (hbox_at t₁)
      (by rw [hU0 t₁ k₁, hprod_k1 t₁, hM_upd1 t₁]; exact mul_ne_zero (mul_ne_zero ht1_k2 hrem_prod_ne) huM1)
      (by rw [hU0 t₁ k₂, hprod_k2 t₁, hM_upd2 t₁]; exact mul_ne_zero (mul_ne_zero ht1_k1 hrem_prod_ne) huM2)
      (hbox_at t₀)
      (by rw [hU0 t₀ k₁, hprod_k1 t₀, ht0_k2, zero_mul, zero_mul])
      (by rw [hU0 t₀ k₂, hprod_k2 t₀, hM_upd2 t₀]; exact mul_ne_zero (mul_ne_zero ht0_k1 hrem_prod_ne) huM2)
  exact ⟨hkill_channel (midA P x₁ x₂ c) (fun k ↦ upperA4 (polyFn P) k)
      (fun u k ↦ by have := hupper_eval u k; rw [this.1, this.2.2])
      (golden_diff_boxed_A hMA hne (hcross_all k₂ k₁)),
    hkill_channel (midB P x₁ x₂ c) (fun k ↦ upperB4 (polyFn P) k)
      (fun u k ↦ by have := hupper_eval u k; rw [this.2.1, this.2.2])
      (golden_diff_boxed_B hMA hne (hcross_all k₂ k₁))⟩

/-- Profile on upper face `k` with `w₀ = x₁`, `w₁ = x₂`, `w₂ = u ∘ faceW2Edge k`, `w₃ = z ∘ k.succAbove`,
and `top4V = 0`. -/
def deg1UpperProfile (x₁ x₂ : K) (u : Edge5 → K) (z : Fin 5 → K) (k : Fin 5) (v : Vertex 4) : K :=
  if Cube.weight v = 0 then x₁
  else if Cube.weight v = 1 then x₂
  else if Cube.weight v = 2 then u (faceW2Edge k (lagW2Idx v))
  else if Cube.weight v = 3 then z (k.succAbove (lagW3Idx v))
  else 0

private theorem edge5Of_castSucc_i0_ne_wEdge5 {i₀ i₁ : Fin 4} (hlt : i₀ < i₁) :
    edge5Of i₀.castSucc i₀ ≠ edge5OfW3 (wEdge5 i₀.castSucc i₁.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert i₀ i₁ hlt; decide

private theorem edge5Of_succ_i1_ne_wEdge5 {i₀ i₁ : Fin 4} (hlt : i₀ < i₁) :
    edge5Of i₁.succ i₁ ≠ edge5OfW3 (wEdge5 i₀.castSucc i₁.succ (castSucc_ne_succ_of_lt hlt)) := by
  revert i₀ i₁ hlt; decide

/-- **Unconditional Stratum-2 `deg1..deg6` Exclusion (`not_deg1_factor_nonconst`)**:
If at `(x₀, x₁, x₂)` we have `topA = (X i₀ - X i₁) * F_A` and `topB = (X i₀ - X i₁) * F_B`
with `F_A, F_B` independent of `X i₀, X i₁`, and there exists `u : Edge5 → K` where `F_A`
and the remaining differences are nonzero, the two `t`-roots `u (edge5Of k₁ i₀)` and
`u (edge5Of k₂ i₁)` are distinct, and the upper-face `A`-evaluations at `k₁ = i₀.castSucc`
and `k₂ = i₁.succ` are both nonzero, then `False`! -/
theorem not_deg1_factor_nonconst [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {x₀ x₁ x₂ : K} {i₀ i₁ : Fin 4} (hlt : i₀ < i₁)
    {F_A F_B : MvPolynomial (Fin 4) K}
    (hFA_indep0 : F_A.degreeOf i₀ = 0) (hFA_indep1 : F_A.degreeOf i₁ = 0)
    (hFB_indep0 : F_B.degreeOf i₀ = 0) (hFB_indep1 : F_B.degreeOf i₁ = 0)
    (htopA : topA P x₀ x₁ x₂ = (X i₀ - X i₁) * F_A)
    (htopB : topB P x₀ x₁ x₂ = (X i₀ - X i₁) * F_B)
    {u : Edge5 → K}
    (hFA_ne : ∀ j : Fin 5, eval (u ∘ edge5Of j) F_A ≠ 0)
    (hrem_ne : ∀ j : Fin 5, j ≠ i₀.castSucc → j ≠ i₁.succ →
      u (edge5Of j i₀) ≠ u (edge5Of j i₁))
    (hroots_ne : u (edge5Of i₀.castSucc i₀) ≠ u (edge5Of i₁.succ i₁))
    (hup1 : eval (deg1UpperProfile x₁ x₂ u (fun j ↦ -eval (u ∘ edge5Of j) F_B / eval (u ∘ edge5Of j) F_A)
      i₀.castSucc) (pderiv top4V P) ≠ 0)
    (hup2 : eval (deg1UpperProfile x₁ x₂ u (fun j ↦ -eval (u ∘ edge5Of j) F_B / eval (u ∘ edge5Of j) F_A)
      i₁.succ) (pderiv top4V P) ≠ 0) :
    False := by
  classical
  have hMA := h.multiAffine
  have hQ := multiAffine4_polyFn hMA
  have hcross_all : ∀ k₁ k₂ : Fin 5, crossPoly4 (polyFn P) k₁ k₂ = 0 :=
    fun k₁ k₂ ↦ crossPoly4_eq_zero_of_consistent5 hQ h.consistent k₁ k₂
  set k₁ := i₀.castSucc
  set k₂ := i₁.succ
  have hne : k₁ ≠ k₂ := castSucc_ne_succ_of_lt hlt
  set eV := wEdge5 k₁ k₂ hne
  set eStar := edge5OfW3 eV
  set z : Fin 5 → K := fun j ↦ -eval (u ∘ edge5Of j) F_B / eval (u ∘ edge5Of j) F_A
  -- Helper: any polynomial `G` on `Fin 4` with `degreeOf i₀ = 0` and `degreeOf i₁ = 0` has
  -- `eval (Function.update u eStar t ∘ edge5Of j) G = eval (u ∘ edge5Of j) G` for ALL `j, t`!
  have hG_indep (G : MvPolynomial (Fin 4) K) (h0 : G.degreeOf i₀ = 0) (h1 : G.degreeOf i₁ = 0)
      (j : Fin 5) (t : K) :
      eval (Function.update u eStar t ∘ edge5Of j) G = eval (u ∘ edge5Of j) G := by
    rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    dsimp only [Function.comp]
    by_cases hq0 : q = i₀
    · rw [hq0]
      have hd0 : d i₀ = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i₀ hd).trans (by omega))
      simp [hd0]
    · by_cases hq1 : q = i₁
      · rw [hq1]
        have hd1 : d i₁ = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i₁ hd).trans (by omega))
        simp [hd1]
      · have hne_e : edge5Of j q ≠ eStar := by
          by_cases hj1 : j = k₁
          · subst hj1; dsimp only [k₁, k₂, eStar]
            rw [← edge5Of_castSucc_eq_wEdge5 hlt]; exact fun he ↦ hq1 (edge5Of_injective_right _ he)
          · by_cases hj2 : j = k₂
            · subst hj2; dsimp only [k₁, k₂, eStar]
              rw [← edge5Of_succ_eq_wEdge5 hlt]; exact fun he ↦ hq0 (edge5Of_injective_right _ he)
            · exact edge5Of_ne_wEdge5_of_ne_faces hlt j hj1 hj2 q
        rw [Function.update_of_ne hne_e]
  -- Pick `a₁` where `W₁ Ω₂ ≠ 0` and `W₂ Ω₁ ≠ 0`:
  set W1O2 := upperW (polyFn P) k₁ k₂ * lowerOmega P k₁ k₂
  set W2O1 := upperW (polyFn P) k₂ k₁ * lowerOmega P k₂ k₁
  have hW1O2_ne : W1O2 ≠ 0 :=
    mul_ne_zero (upperW_ne_zero h.irreducible h.fullSupport hMA hne)
      (lowerOmega_ne_zero h.irreducible h.fullSupport hMA k₁ k₂)
  have hW2O1_ne : W2O1 ≠ 0 :=
    mul_ne_zero (upperW_ne_zero h.irreducible h.fullSupport hMA hne.symm)
      (lowerOmega_ne_zero h.irreducible h.fullSupport hMA k₂ k₁)
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hW1O2_ne hW2O1_ne)
  rw [map_mul] at ha₁
  have ha₁_L : eval a₁ W1O2 ≠ 0 := left_ne_zero_of_mul ha₁
  have ha₁_R : eval a₁ W2O1 ≠ 0 := right_ne_zero_of_mul ha₁
  -- Build polynomial line `γ t` from `a₀(u_t)` to `a₁`:
  let a₀_u := w3PerturbInit x₀ x₁ x₂ 0 u 1
  let γ (t : K) : Cube.InitialVertex 4 → Polynomial K := fun w ↦
    if w = eV then Polynomial.C t
    else Polynomial.C (a₀_u w) + Polynomial.X * Polynomial.C (a₁ w - a₀_u w)
  have hγ_eval0 (t : K) (w : Cube.InitialVertex 4) :
      (γ t w).eval 0 = w3PerturbInit x₀ x₁ x₂ 0 (Function.update u eStar t) 1 w := by
    by_cases hw : w = eV
    · subst hw
      have hw3 : Cube.weight eV.1 = 3 := weight_wEdge5 hne
      simp only [γ, ↓reduceIte, Polynomial.eval_C, w3PerturbInit, hw3,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        zero_add, one_mul, eStar, Function.update_self]
    · simp only [γ, hw, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul, add_zero, a₀_u, w3PerturbInit]
      split_ifs with h0 h1 h2
      · rfl
      · rfl
      · rfl
      · have hne_e : edge5OfW3 w ≠ eStar := by
          intro heq; apply hw
          have h3w : Cube.weight w.1 = 3 := by have := w.2; omega
          have h3e : Cube.weight eV.1 = 3 := weight_wEdge5 hne
          have hinj : ∀ v₁ v₂ : Cube.InitialVertex 4,
              Cube.weight v₁.1 = 3 → Cube.weight v₂.1 = 3 → edge5OfW3 v₁ = edge5OfW3 v₂ → v₁ = v₂ := by
            intro v₁ v₂ hv1 hv2 he; revert v₁ v₂ hv1 hv2 he; decide
          exact hinj w eV h3w h3e heq
        rw [Function.update_of_ne hne_e]
  have hγ_eval1 (t : K) (w : Cube.InitialVertex 4) :
      (γ t w).eval 1 = Function.update a₁ eV t w := by
    by_cases hw : w = eV
    · subst hw; simp [γ]
    · simp [γ, hw]
  have hP_indep (Q : MvPolynomial (Cube.InitialVertex 4) K)
      (hQ_indep : ∀ a t, eval (Function.update a eV t) Q = eval a Q) (t : K) :
      aeval (γ t) Q = aeval (γ 0) Q := by
    apply Polynomial.funext; intro ε
    rw [eval_aeval_poly, eval_aeval_poly]
    have hfun : (fun w ↦ (γ t w).eval ε) = Function.update (fun w ↦ (γ 0 w).eval ε) eV t := by
      funext w; by_cases hw : w = eV
      · subst hw; simp [γ]
      · simp [γ, hw]
    rw [hfun, hQ_indep]
  have hW1O2_indep : ∀ a t, eval (Function.update a eV t) W1O2 = eval a W1O2 := fun a t ↦ by
    dsimp only [W1O2, eV]
    rw [map_mul, map_mul, eval_upperW_update_wEdge5 hMA hne, eval_lowerOmega_update_wEdge5 hMA hne]
  have hW2O1_indep : ∀ a t, eval (Function.update a eV t) W2O1 = eval a W2O1 := fun a t ↦ by
    have hsym : eV = wEdge5 k₂ k₁ hne.symm := (wEdge5_symm k₂ k₁ hne.symm).symm
    rw [hsym]
    simp only [W2O1, map_mul, eval_upperW_update_wEdge5 hMA hne.symm, eval_lowerOmega_update_wEdge5 hMA hne.symm]
  set P_L := aeval (γ 0) W1O2
  set P_R := aeval (γ 0) W2O1
  have hPL_ne : P_L ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_zero, eval_aeval_poly] at hev
    have hfun : (fun w ↦ (γ 0 w).eval 1) = Function.update a₁ eV 0 := funext (hγ_eval1 0)
    rw [hfun, hW1O2_indep] at hev; exact ha₁_L hev
  have hPR_ne : P_R ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_zero, eval_aeval_poly] at hev
    have hfun : (fun w ↦ (γ 0 w).eval 1) = Function.update a₁ eV 0 := funext (hγ_eval1 0)
    rw [hfun, hW2O1_indep] at hev; exact ha₁_R hev
  have hbox_at (t : K) :
      P_L * (aeval (γ t) (upperA4 (polyFn P) k₂)) ^ 2 =
      P_R * (aeval (γ t) (upperA4 (polyFn P) k₁)) ^ 2 := by
    have h1 := congrArg (aeval (γ t)) (golden_diff_boxed_A hMA hne (hcross_all k₂ k₁))
    simp only [map_mul, map_pow] at h1
    have hL := hP_indep W1O2 hW1O2_indep t
    have hR := hP_indep W2O1 hW2O1_indep t
    dsimp only [W1O2, W2O1] at hL hR
    simp only [map_mul] at hL hR
    dsimp only [P_L, P_R, W1O2, W2O1]
    rw [map_mul, map_mul, ← hL, ← hR]
    exact h1
  -- Evaluate `(aeval (γ t) (upperA4 k)).eval 0` for `k ∈ {k₁, k₂}`:
  have hU0 (t : K) (k : Fin 5) (hk : k = k₁ ∨ k = k₂) :
      (aeval (γ t) (upperA4 (polyFn P) k)).eval 0 =
        (∏ j ∈ Finset.univ.erase k,
          (Function.update u eStar t (edge5Of j i₀) - Function.update u eStar t (edge5Of j i₁)) *
            eval (u ∘ edge5Of j) F_A) *
        eval (deg1UpperProfile x₁ x₂ u z k) (pderiv top4V P) := by
    rw [eval_aeval_poly]
    have hfun : (fun w ↦ (γ t w).eval 0) = w3PerturbInit x₀ x₁ x₂ 0 (Function.update u eStar t) 1 :=
      funext (hγ_eval0 t)
    rw [hfun]
    set u_t := Function.update u eStar t
    set a := w3PerturbInit x₀ x₁ x₂ 0 u_t 1
    have hlow_prof (j : Fin 5) : lower4 a j = topProfile x₀ x₁ x₂ (u_t ∘ edge5Of j) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile_top4V]
      · have h1 := lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ 0 u_t 1 j hv
        change lower4 a j v = topProfile x₀ x₁ x₂ (fun m ↦ u_t (edge5Of j m)) 0 v
        simpa only [a, zero_add, one_mul] using h1
    have hla (j : Fin 5) : eval a (lowerA4 (polyFn P) j) =
        (u_t (edge5Of j i₀) - u_t (edge5Of j i₁)) * eval (u ∘ edge5Of j) F_A := by
      rw [eval_lowerA4_eq_pderiv hMA, hlow_prof j, ← eval_topA, htopA, map_mul, map_sub, eval_X, eval_X,
        hG_indep F_A hFA_indep0 hFA_indep1 j t]; rfl
    have hlb (j : Fin 5) : -eval a (lowerB4 (polyFn P) j) = z j * eval a (lowerA4 (polyFn P) j) := by
      rw [eval_lowerB4_eq_topFreeB hMA, hlow_prof j, eval_topFreeB]
      have hup : Function.update (topProfile x₀ x₁ x₂ (u_t ∘ edge5Of j) 0) top4V 0 =
          topProfile x₀ x₁ x₂ (u_t ∘ edge5Of j) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [topProfile_top4V]
        · simp [hv]
      rw [hup, ← eval_topB, htopB, map_mul, map_sub, eval_X, eval_X,
        hG_indep F_B hFB_indep0 hFB_indep1 j t, hla j]
      dsimp only [z, Function.comp]
      have hneA := hFA_ne j
      field_simp [hneA]
    have hface_ne (s : Fin 6) : faceW2Edge k s ≠ eStar := by
      rcases hk with rfl | rfl
      · exact faceW2Edge_ne_wEdge5_left hlt s
      · exact faceW2Edge_ne_wEdge5_right hlt s
    have hupper_match (v : Vertex 4) (hv : v ≠ top4V) :
        eval a (upperN4 (polyFn P) 0 k v) =
          eval a (upperD4 (polyFn P) 1 k v) * deg1UpperProfile x₁ x₂ u z k v := by
      dsimp only [upperN4, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · have hws := weight_insertNth_true_eq k v
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, a, w3PerturbInit]
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hcases with h | h | h
        · simp [hws, h, deg1UpperProfile]
        · simp [hws, h, deg1UpperProfile]
        · simp only [hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
            show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, deg1UpperProfile,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
          have heq_ed : edge5OfW3 ⟨Fin.insertNth k true v, hw3⟩ = faceW2Edge k (lagW2Idx v) := by
            unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
          rw [heq_ed]
          exact Function.update_of_ne (hface_ne (lagW2Idx v)) _ _
      · have hws := weight_insertNth_true_eq k v
        have hv3 : Cube.weight v = 3 := by omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]; exact missCoord_insertNth_true_lagW3 k (lagW3Idx v)
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hmiss, hlb, deg1UpperProfile, hv3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        ring
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
    rw [upperA4, eval_homog4]
    have hsc := homog4_slope4_of_scaled' hQ
      (n := fun v ↦ eval a (upperN4 (polyFn P) 1 k v))
      (d := fun v ↦ eval a (upperD4 (polyFn P) 0 k v))
      (f := deg1UpperProfile x₁ x₂ u z k)
      (by simp [upperN4_top4V']) (by simp [upperD4_top4V'])
      (fun v hv ↦ by
        rw [upperN4_of_ne_top4V' _ 1 0 k hv, upperD4_of_ne_top4V' _ 0 1 k hv]
        exact hupper_match v hv)
    rw [hsc]
    have hpe : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 0 k v)) =
        ∏ j ∈ Finset.univ.erase k,
          (u_t (edge5Of j i₀) - u_t (edge5Of j i₁)) * eval (u ∘ edge5Of j) F_A := by
      have hpe1 : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 0 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v) :=
        Finset.prod_congr rfl fun v hv ↦ congrArg (eval a) (upperD4_of_ne_top4V' _ 0 1 k (Finset.mem_erase.mp hv).1)
      rw [hpe1]
      have hfilt : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) =
          ∏ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ Cube.weight v = 3),
            eval a (upperD4 (polyFn P) 1 k v) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase top4V) (fun v ↦ Cube.weight v = 3)]
        have hone : (∏ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ Cube.weight v = 3),
            eval a (upperD4 (polyFn P) 1 k v)) = 1 :=
          Finset.prod_eq_one fun v hv ↦ by
            have hvT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
            have hv3 : Cube.weight v ≠ 3 := (Finset.mem_filter.mp hv).2
            have hle := Cube.CountingCompletion.weight_le v
            have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvT ((weight_eq_four_iff v).mp h4)
            have hw3 : Cube.weight (Fin.insertNth k true v) < 4 := by
              have := weight_insertNth_true_eq k v; omega
            simp [upperD4, hw3]
        rw [hone, mul_one]
      rw [hfilt]
      refine Finset.prod_bij (fun v _ ↦ k.succAbove (lagW3Idx v)) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k _, Finset.mem_univ _⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hi := k.succAbove_right_injective heq
        rw [← lagW3_lagW3Idx (Finset.mem_filter.mp hv₁).2, ← lagW3_lagW3Idx (Finset.mem_filter.mp hv₂).2, hi]
      · intro j hj
        refine ⟨lagW3 (slotOfFace k j), Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩, weight_lagW3' _⟩, ?_⟩
        rw [lagW3Idx_lagW3, succAbove_slotOfFace (Finset.mem_erase.mp hj).1.symm]
      · intro v hv
        have hv3 : Cube.weight v = 3 := (Finset.mem_filter.mp hv).2
        have hw4 : Cube.weight (Fin.insertNth k true v) = 4 := by
          have := weight_insertNth_true_eq k v; omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]; exact missCoord_insertNth_true_lagW3 k (lagW3Idx v)
        simp only [upperD4, hw4, lt_irrefl, ↓reduceIte, hmiss, hla]
    rw [hpe]
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (deg1UpperProfile x₁ x₂ u z k) 1
    linear_combination (∏ j ∈ Finset.univ.erase k,
      (u_t (edge5Of j i₀) - u_t (edge5Of j i₁)) * eval (u ∘ edge5Of j) F_A) * h1
  -- Set `t₀ = u (edge5Of k₂ i₁)` and pick `t₁` distinct from both `u (edge5Of k₁ i₀)` and `u (edge5Of k₂ i₁)`:
  let t₀ : K := u (edge5Of k₂ i₁)
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset ({u (edge5Of k₁ i₀), u (edge5Of k₂ i₁)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁
  have hfac_k1 (t : K) :
      Function.update u eStar t (edge5Of k₁ i₀) - Function.update u eStar t (edge5Of k₁ i₁) =
        u (edge5Of k₁ i₀) - t := by
    rw [Function.update_of_ne (edge5Of_castSucc_i0_ne_wEdge5 hlt),
        show edge5Of k₁ i₁ = eStar from edge5Of_castSucc_eq_wEdge5 hlt, Function.update_self]
  have hfac_k2 (t : K) :
      Function.update u eStar t (edge5Of k₂ i₀) - Function.update u eStar t (edge5Of k₂ i₁) =
        t - u (edge5Of k₂ i₁) := by
    rw [show edge5Of k₂ i₀ = eStar from edge5Of_succ_eq_wEdge5 hlt, Function.update_self,
        Function.update_of_ne (edge5Of_succ_i1_ne_wEdge5 hlt)]
  have hfac_rem (t : K) (j : Fin 5) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) :
      Function.update u eStar t (edge5Of j i₀) - Function.update u eStar t (edge5Of j i₁) =
        u (edge5Of j i₀) - u (edge5Of j i₁) := by
    rw [Function.update_of_ne (edge5Of_ne_wEdge5_of_ne_faces hlt j hj1 hj2 i₀),
        Function.update_of_ne (edge5Of_ne_wEdge5_of_ne_faces hlt j hj1 hj2 i₁)]
  have hprod_ne (t : K) (k : Fin 5) (h_k1 : k ≠ k₁ → u (edge5Of k₁ i₀) - t ≠ 0)
      (h_k2 : k ≠ k₂ → t - u (edge5Of k₂ i₁) ≠ 0) :
      (∏ j ∈ Finset.univ.erase k,
        (Function.update u eStar t (edge5Of j i₀) - Function.update u eStar t (edge5Of j i₁)) *
          eval (u ∘ edge5Of j) F_A) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      refine mul_ne_zero ?_ (hFA_ne j)
      by_cases hj1 : j = k₁
      · subst hj1; rw [hfac_k1]; exact h_k1 hjk.symm
      · by_cases hj2 : j = k₂
        · subst hj2; rw [hfac_k2]; exact h_k2 hjk.symm
        · rw [hfac_rem t j hj1 hj2]; exact sub_ne_zero.mpr (hrem_ne j hj1 hj2)
  exact boxed_natTrailingDegree_contra hPL_ne hPR_ne (hbox_at t₁)
    (by
      rw [hU0 t₁ k₁ (Or.inl rfl)]
      exact mul_ne_zero (hprod_ne t₁ k₁ (fun h ↦ absurd rfl h) (fun _ ↦ sub_ne_zero.mpr ht₁.2)) hup1)
    (by
      rw [hU0 t₁ k₂ (Or.inr rfl)]
      exact mul_ne_zero (hprod_ne t₁ k₂ (fun _ ↦ sub_ne_zero.mpr (Ne.symm ht₁.1)) (fun h ↦ absurd rfl h)) hup2)
    (hbox_at t₀)
    (by
      rw [hU0 t₀ k₁ (Or.inl rfl)]
      have h0 : (∏ j ∈ Finset.univ.erase k₁,
          (Function.update u eStar t₀ (edge5Of j i₀) - Function.update u eStar t₀ (edge5Of j i₁)) *
            eval (u ∘ edge5Of j) F_A) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) (by
          rw [hfac_k2]; simp [t₀])
      rw [h0, zero_mul])
    (by
      rw [hU0 t₀ k₂ (Or.inr rfl)]
      exact mul_ne_zero (hprod_ne t₀ k₂ (fun _ ↦ sub_ne_zero.mpr hroots_ne) (fun h ↦ absurd rfl h)) hup2)

end TheoremOneMidZero

end IntegrableSystems.BHCC.GlobalO1LevelProp
