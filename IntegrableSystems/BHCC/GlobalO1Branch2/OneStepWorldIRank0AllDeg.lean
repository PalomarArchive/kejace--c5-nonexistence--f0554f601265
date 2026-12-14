module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank1Zero4AllDeg

/-!
# World I Rank-0 Exclusion & Complete World I Closure (`AllDegCandidate`, `d ≤ 16`)

This module closes **ALL of Rank 0** (`∀ i, LFormK g h1 i = 0`) and thereby proves the
**complete, unconditional World I exclusion theorem** in arbitrary degree `d ≤ 16` over any
characteristic-zero field `K`:

- **`not_worldI_rank0_of_allDegCandidate`**: excludes Rank 0 at a generic same-support point `x`
  via:
  1. `clearShiftMid_ne_zero` (`shiftMid` dominance on `K³` from `wronskian0 P ≠ 0`),
     producing a generic point `x` where `m₀ = midTriple x` and `m₁ = shiftMid P m₀` share
     the exact same minimal vanishing order `r` and exact same nonzero degree-`r` monomial
     support `S_r` of `botTopDisc P`;
  2. Full singularity & exact Hessian at `y = splitProfX P (shift4Val P x)`:
     `∀ v, eval y (pderiv v P) = 0`, `H_y[bot4V, v] = α_y * g_y v`, `2 ≤ r`, and for `r ≥ 3`,
     `H_y[lagW3 q, w] = h1_x (lagW3 q) * g_y w` (from `botTop_grand_identity`);
  3. `SForm` algebra (`Bmat * Cmat = I`, `not_dvd_all_SForm`, `scalar_mul_of_SForm_cross_eq`,
     and the 10-line disjoint-support kill `not_D_y_eq_C_mul_SForm` using the 10 invertible
     `3 × 3` and `2 × 2` principal minors of `Cmat`);
  4. Unified `d = min (m_A + 1) m_B` Grand-Identity + `s = 1` vs `s = 2` pole extraction:
     - `d < r`: `[t^d]` gives `B_{i, d} = Λ_i A_{i, d-1}`, `[t^{2d-1}]` isolates a unique `i₀`,
       and `[t^{d+r}]` (`s = 1` vs `s = 2`) kills `S_j^{(r)} = 0` for all `j ≠ i₀`, forcing
       `embedLow i₀ D_{r, x} = 0`, contradiction!
     - `d = r`: `[t^r]` gives `B_{i, r} - Λ_i A_{i, r-1} = α_y⁻¹ D_{r, y}(U_i)` and `[t^{2r}]`
       (`s = 1` vs `s = 2`) gives `D_{r, y}(U_i) S_j^{(r)} = D_{r, y}(U_j) S_i^{(r)}`, hence
       `D_{r, y}(U_i) = κ S_i^{(r)}`, contradicting `not_D_y_eq_C_mul_SForm`!
- **`not_worldI_of_allDegCandidate`**: master World I exclusion theorem for `AllDegCandidate P`
  (all degrees `d ≤ 16`, `[CharZero K]`).
- **`not_worldI_of_isBHCCPoly`**: immediate specialization to `IsBHCCPoly P`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Dominance of `shiftMid` & Generic Same-Support Minimal Order `r` -/

section GenericRank0Point

variable {K : Type*} [Field K]

private lemma exists_infinite_fiber_of_mapsTo_finite {α β : Type*} {s : Set α} {t : Set β}
    {f : α → β} (ht : t.Finite) (hmap : Set.MapsTo f s t) (hs : s.Infinite) :
    ∃ y ∈ t, (s ∩ f ⁻¹' {y}).Infinite := by
  by_contra hall
  push Not at hall
  have hfin : (⋃ y ∈ t, s ∩ f ⁻¹' {y}).Finite := ht.biUnion hall
  have hsub : s ⊆ ⋃ y ∈ t, s ∩ f ⁻¹' {y} := fun x hx ↦
    Set.mem_biUnion (hmap hx) ⟨hx, rfl⟩
  exact hs (hfin.subset hsub)

private lemma coeff_deg_eq_zero_of_degreeOf_eq_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {v : σ} (h : p.degreeOf v = 0) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    m v = 0 :=
  Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hm).trans_eq h)

private lemma sum_eq_zero_of_le_zero {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ s, f i ≤ 0) : ∑ i ∈ s, f i = 0 :=
  Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (h i hi)

private lemma coeff_zero_at {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := rfl

/-- Middle-triple rational shift `m ↦ (m 1, m 2, -β(m)/α(m))`. -/
def shiftMid (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) : Fin 3 → K :=
  ![m 1, m 2, -(MvPolynomial.eval m (allDegBeta P) / MvPolynomial.eval m (allDegAlpha P))]

theorem midTriple_shift4Val_eq_shiftMid (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    midTriple (shift4Val P x) = shiftMid P (midTriple x) := by
  funext i; fin_cases i <;> simp [midTriple, shift4Val, shiftMid, x4Val, neg_div]

/-- Denominator-cleared pullback of `Q ∈ K[Fin 3]` along `shiftMid P`:
`α^{Q.totalDegree} * Q(X 1, X 2, -β / α) ∈ K[Fin 3]`. -/
def clearShiftMid (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K :=
  ∑ s ∈ Q.support,
    C (Q.coeff s) * X 1 ^ s 0 * X 2 ^ s 1 *
      (-allDegBeta P) ^ s 2 * allDegAlpha P ^ (Q.totalDegree - s 2)

theorem eval_clearShiftMid (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial (Fin 3) K)
    {m : Fin 3 → K} (hα : MvPolynomial.eval m (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval m (clearShiftMid P Q) =
      (MvPolynomial.eval m (allDegAlpha P)) ^ Q.totalDegree *
        MvPolynomial.eval (shiftMid P m) Q := by
  unfold clearShiftMid
  conv_rhs => arg 2; rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs2 : s 2 ≤ Q.totalDegree := by
    have hle := Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
    have h1 : s 2 ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      by_cases h2 : (2 : Fin 3) ∈ s.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2
      · simp [Finsupp.notMem_support_iff.mp h2]
    exact h1.trans hle
  simp only [map_mul, eval_C, eval_pow, eval_X, map_neg, eval_monomial]
  rw [Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [shiftMid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow : (MvPolynomial.eval m (allDegAlpha P)) ^ Q.totalDegree *
      (-(MvPolynomial.eval m (allDegBeta P) / MvPolynomial.eval m (allDegAlpha P))) ^ s 2 =
      (-MvPolynomial.eval m (allDegBeta P)) ^ s 2 *
        (MvPolynomial.eval m (allDegAlpha P)) ^ (Q.totalDegree - s 2) := by
    have h1 : -(MvPolynomial.eval m (allDegBeta P) / MvPolynomial.eval m (allDegAlpha P)) =
        (-MvPolynomial.eval m (allDegBeta P)) / MvPolynomial.eval m (allDegAlpha P) := by ring
    rw [h1, div_pow]
    conv_lhs => rw [show Q.totalDegree = (Q.totalDegree - s 2) + s 2 from (Nat.sub_add_cancel hs2).symm, pow_add]
    field_simp [pow_ne_zero (s 2) hα]
  calc _ = Q.coeff s * m 1 ^ s 0 * m 2 ^ s 1 *
        ((-MvPolynomial.eval m (allDegBeta P)) ^ s 2 *
          (MvPolynomial.eval m (allDegAlpha P)) ^ (Q.totalDegree - s 2)) := by ring
    _ = Q.coeff s * m 1 ^ s 0 * m 2 ^ s 1 *
        ((MvPolynomial.eval m (allDegAlpha P)) ^ Q.totalDegree *
          (-(MvPolynomial.eval m (allDegBeta P) / MvPolynomial.eval m (allDegAlpha P))) ^ s 2) := by rw [← hpow]
    _ = _ := by ring

/-- **Dominance of `shiftMid P`:** if `allDegAlpha P ≠ 0`, `wronskian0 P ≠ 0`, and `Q ≠ 0`,
then `clearShiftMid P Q ≠ 0`! -/
theorem clearShiftMid_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hW0 : wronskian0 P ≠ 0)
    {Q : MvPolynomial (Fin 3) K} (hQ : Q ≠ 0) :
    clearShiftMid P Q ≠ 0 := by
  classical
  -- Choose `(m₁, m₂) ∈ K²` so all 3 univariate specializations `Q(m₁, m₂, T)`, `α(T, m₁, m₂)`, `W₀(T, m₁, m₂)` are nonzero!
  have hex_pair : ∃ a b : K,
      (eval₂ Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] Q ≠ 0) ∧
      (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (allDegAlpha P) ≠ 0) ∧
      (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (wronskian0 P) ≠ 0) := by
    -- Express each nonzero condition via a nonzero polynomial in `K[Fin 2]`!
    let to2_last (R : MvPolynomial (Fin 3) K) (d : ℕ) : MvPolynomial (Fin 2) K :=
      ∑ s ∈ R.support.filter (fun s ↦ s 2 = d),
        monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) (R.coeff s)
    let to2_first (R : MvPolynomial (Fin 3) K) (d : ℕ) : MvPolynomial (Fin 2) K :=
      ∑ s ∈ R.support.filter (fun s ↦ s 0 = d),
        monomial (Finsupp.single 0 (s 1) + Finsupp.single 1 (s 2)) (R.coeff s)
    have hcoeff_last (R : MvPolynomial (Fin 3) K) (a b : K) (d : ℕ) :
        (eval₂ Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] R).coeff d =
          MvPolynomial.eval ![a, b] (to2_last R d) := by
      conv_lhs => rw [R.as_sum]
      rw [eval₂_sum, Polynomial.finsetSum_coeff]
      dsimp only [to2_last]; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [eval₂_monomial, Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcomm : Polynomial.C (R.coeff s) * (Polynomial.C a ^ s 0 * Polynomial.C b ^ s 1 * Polynomial.X ^ s 2) =
          Polynomial.C (R.coeff s * a ^ s 0 * b ^ s 1) * Polynomial.X ^ s 2 := by
        simp only [map_mul, map_pow]; ring
      rw [hcomm, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s 2 = d
      · rw [ite_eq_left hsd.symm, ite_eq_left hsd, eval_monomial,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_assoc]
      · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd]
    have hcoeff_first (R : MvPolynomial (Fin 3) K) (a b : K) (d : ℕ) :
        (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] R).coeff d =
          MvPolynomial.eval ![a, b] (to2_first R d) := by
      conv_lhs => rw [R.as_sum]
      rw [eval₂_sum, Polynomial.finsetSum_coeff]
      dsimp only [to2_first]; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [eval₂_monomial, Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcomm : Polynomial.C (R.coeff s) * (Polynomial.X ^ s 0 * Polynomial.C a ^ s 1 * Polynomial.C b ^ s 2) =
          Polynomial.C (R.coeff s * a ^ s 1 * b ^ s 2) * Polynomial.X ^ s 0 := by
        simp only [map_mul, map_pow]; ring
      rw [hcomm, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s 0 = d
      · rw [ite_eq_left hsd.symm, ite_eq_left hsd, eval_monomial,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_assoc]
      · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd]
    have hex_last {R : MvPolynomial (Fin 3) K} (hR : R ≠ 0) : ∃ d, to2_last R d ≠ 0 := by
      obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hR
      refine ⟨s₀ 2, fun h0 ↦ ?_⟩
      let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (s₀ 0) + Finsupp.single 1 (s₀ 1)
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff m₀) h0
      rw [coeff_zero_at, coeff_sum] at hc
      rw [Finset.sum_eq_single s₀] at hc
      · rw [coeff_monomial, ite_eq_left rfl] at hc
        exact mem_support_iff.mp hs₀ hc
      · intro s hs hss0
        rw [coeff_monomial, ite_eq_right]
        intro heq; apply hss0; ext i; fin_cases i
        · have := congrFun (congrArg DFunLike.coe heq) 0; simpa [m₀] using this
        · have := congrFun (congrArg DFunLike.coe heq) 1; simpa [m₀] using this
        · exact (Finset.mem_filter.mp hs).2
      · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨hs₀, rfl⟩))
    have hex_first {R : MvPolynomial (Fin 3) K} (hR : R ≠ 0) : ∃ d, to2_first R d ≠ 0 := by
      obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hR
      refine ⟨s₀ 0, fun h0 ↦ ?_⟩
      let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (s₀ 1) + Finsupp.single 1 (s₀ 2)
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff m₀) h0
      rw [coeff_zero_at, coeff_sum] at hc
      rw [Finset.sum_eq_single s₀] at hc
      · rw [coeff_monomial, ite_eq_left rfl] at hc
        exact mem_support_iff.mp hs₀ hc
      · intro s hs hss0
        rw [coeff_monomial, ite_eq_right]
        intro heq; apply hss0; ext i; fin_cases i
        · exact (Finset.mem_filter.mp hs).2
        · have := congrFun (congrArg DFunLike.coe heq) 0; simpa [m₀] using this
        · have := congrFun (congrArg DFunLike.coe heq) 1; simpa [m₀] using this
      · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨hs₀, rfl⟩))
    obtain ⟨d1, hd1⟩ := hex_last hQ
    obtain ⟨d2, hd2⟩ := hex_first hα
    obtain ⟨d3, hd3⟩ := hex_first hW0
    have hprod_ne : to2_last Q d1 * to2_first (allDegAlpha P) d2 * to2_first (wronskian0 P) d3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd1 hd2) hd3
    obtain ⟨v, hv⟩ : ∃ v : Fin 2 → K, MvPolynomial.eval v (to2_last Q d1 * to2_first (allDegAlpha P) d2 * to2_first (wronskian0 P) d3) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (MvPolynomial.funext fun v ↦ by rw [hall v, map_zero])
    have hv_eq : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    simp only [map_mul, mul_ne_zero_iff] at hv
    refine ⟨v 0, v 1, ?_, ?_, ?_⟩
    · intro h0; have hc := congrArg (fun p : Polynomial K ↦ p.coeff d1) h0
      rw [hcoeff_last, hv_eq, Polynomial.coeff_zero] at hc; exact hv.1.1 hc
    · intro h0; have hc := congrArg (fun p : Polynomial K ↦ p.coeff d2) h0
      rw [hcoeff_first, hv_eq, Polynomial.coeff_zero] at hc; exact hv.1.2 hc
    · intro h0; have hc := congrArg (fun p : Polynomial K ↦ p.coeff d3) h0
      rw [hcoeff_first, hv_eq, Polynomial.coeff_zero] at hc; exact hv.2 hc
  obtain ⟨a, b, hQp_ne, hαp_ne, hWp_ne⟩ := hex_pair
  intro hclear0
  let Qp : Polynomial K := eval₂ Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] Q
  let αp : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (allDegAlpha P)
  let βp : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (allDegBeta P)
  let Wp : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (wronskian0 P)
  have hev_p (R : MvPolynomial (Fin 3) K) (t : K) :
      (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] R).eval t =
        MvPolynomial.eval ![t, a, b] R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
      fin_cases i <;> simp
  have hev_Q_gen (R : MvPolynomial (Fin 3) K) (t : K) :
      (eval₂ Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] R).eval t =
        MvPolynomial.eval ![a, b, t] R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
      fin_cases i <;> simp
  -- For EVERY `t` with `αp.eval t ≠ 0`, `-(βp.eval t / αp.eval t)` is a root of `Qp`!
  have hroot (t : K) (ht : αp.eval t ≠ 0) : -(βp.eval t / αp.eval t) ∈ Qp.roots := by
    rw [Polynomial.mem_roots hQp_ne, Polynomial.IsRoot.def, hev_Q_gen]
    have hα_t : MvPolynomial.eval ![t, a, b] (allDegAlpha P) ≠ 0 := by rwa [← hev_p]
    have h0 := congrArg (MvPolynomial.eval ![t, a, b]) hclear0
    rw [eval_clearShiftMid P Q hα_t, map_zero] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα_t)
    rw [← h1]
    congr 2; funext i; fin_cases i <;> simp [shiftMid, αp, βp, hev_p]
  -- Infinite set `{t : K | αp.eval t ≠ 0}` maps into finite `Qp.roots.toFinset` → pigeonhole gives constant `c`!
  have hinf : Set.Infinite {t : K | αp.eval t ≠ 0} := by
    have hfin : {t : K | αp.eval t = 0}.Finite := by
      have hsub : {t : K | αp.eval t = 0} ⊆ ↑Qp.roots.toFinset ∪ ↑αp.roots.toFinset := fun t ht ↦
        Set.mem_union_right _ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hαp_ne).mpr ht)))
      exact ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset hsub
    exact Set.infinite_univ.sdiff hfin |>.mono fun t ht ↦ And.right ht
  have hmap : Set.MapsTo (fun t ↦ -(βp.eval t / αp.eval t)) {t : K | αp.eval t ≠ 0} ↑Qp.roots.toFinset :=
    fun t ht ↦ Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (hroot t ht))
  obtain ⟨c, _, hc_inf⟩ := exists_infinite_fiber_of_mapsTo_finite (Finset.finite_toSet Qp.roots.toFinset) hmap hinf
  -- `βp + C c * αp` has infinitely many roots, hence equals `0`!
  have hlin0 : βp + Polynomial.C c * αp = 0 := by
    by_contra hne
    have hsub : ({t : K | αp.eval t ≠ 0} ∩ (fun t ↦ -(βp.eval t / αp.eval t)) ⁻¹' {c}) ⊆ ↑(βp + Polynomial.C c * αp).roots.toFinset := by
      rintro t ⟨ht_ne, ht_eq⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht_eq
      refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_))
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 : βp.eval t = -c * αp.eval t := by
        have h2 := congrArg (· * αp.eval t) ht_eq
        rw [neg_mul, div_mul_cancel₀ _ ht_ne] at h2
        linear_combination -h2
      rw [h1]; ring
    exact hc_inf ((Finset.finite_toSet _).subset hsub)
  -- Differentiating `βp + C c * αp = 0` gives `Wp = αp * βp' - βp * αp' = 0`!
  have hderiv_eq (R : MvPolynomial (Fin 3) K) :
      Polynomial.derivative (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] R) =
        eval₂ Polynomial.C ![Polynomial.X, Polynomial.C a, Polynomial.C b] (pderiv (0 : Fin 3) R) := by
    induction R using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i ih =>
      simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul]
      fin_cases i <;> simp [Polynomial.derivative_X, Polynomial.derivative_C, ih] <;> ring
  have hWp_eq : Wp = αp * Polynomial.derivative βp - βp * Polynomial.derivative αp := by
    dsimp only [Wp, wronskian0]
    rw [eval₂_sub, eval₂_mul, eval₂_mul, hderiv_eq, hderiv_eq]
  have hderiv0 := congrArg Polynomial.derivative hlin0
  rw [map_add, Polynomial.derivative_C_mul, map_zero] at hderiv0
  have hWp0 : Wp = 0 := by
    rw [hWp_eq]
    have hβ_eq : βp = -(Polynomial.C c * αp) := eq_neg_of_add_eq_zero_left hlin0
    have hdβ_eq : Polynomial.derivative βp = -(Polynomial.C c * Polynomial.derivative αp) :=
      eq_neg_of_add_eq_zero_left hderiv0
    rw [hdβ_eq, hβ_eq]; ring
  exact hWp_ne hWp0

/-- Coefficient polynomial `coeffPolyBT P μ ∈ K[Fin 3]` whose evaluation at `m` equals
`(shiftPolyBT (midProf m) (botTopDisc P)).coeff μ`. -/
def coeffPolyBT (P : MvPolynomial (Vertex 4) K) (μ : Vertex 4 →₀ ℕ) : MvPolynomial (Fin 3) K :=
  (eval₂ (MvPolynomial.C.comp MvPolynomial.C)
    (fun v : Vertex 4 ↦ MvPolynomial.X v + MvPolynomial.C
      (if weightFin5 v = 1 then MvPolynomial.X 0
       else if weightFin5 v = 2 then MvPolynomial.X 1
       else if weightFin5 v = 3 then MvPolynomial.X 2
       else 0))
    (botTopDisc P)).coeff μ

theorem eval_coeffPolyBT (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) (μ : Vertex 4 →₀ ℕ) :
    MvPolynomial.eval m (coeffPolyBT P μ) =
      (shiftPolyBT (midProf m) (botTopDisc P)).coeff μ := by
  let φ : MvPolynomial (Vertex 4) (MvPolynomial (Fin 3) K) →+* MvPolynomial (Vertex 4) K :=
    MvPolynomial.map (MvPolynomial.eval m)
  have hmap : φ (eval₂ (MvPolynomial.C.comp MvPolynomial.C)
      (fun v : Vertex 4 ↦ MvPolynomial.X v + MvPolynomial.C
        (if weightFin5 v = 1 then MvPolynomial.X 0
         else if weightFin5 v = 2 then MvPolynomial.X 1
         else if weightFin5 v = 3 then MvPolynomial.X 2
         else 0))
      (botTopDisc P)) = shiftPolyBT (midProf m) (botTopDisc P) := by
    unfold shiftPolyBT
    generalize botTopDisc P = Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, ih, map_add]
      congr 1
      simp only [φ, MvPolynomial.map_X, MvPolynomial.map_C]
      congr 1; unfold midProf
      generalize weightFin5 v = k; fin_cases k <;> simp
  have hc := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff μ) hmap
  rw [MvPolynomial.coeff_map] at hc
  exact hc

/-- Existence of a generic point `x : Fin 4 → K` where `m₀ = midTriple x` and `m₁ = shiftMid P m₀`
share the EXACT SAME minimal vanishing order `r` and EXACT SAME nonzero degree-`r` support `S_r`
of `botTopDisc P`, AND `m₀, m₁, shiftMid P m₁` all have `α ≠ 0` and `W₀ ≠ 0`! -/
theorem exists_generic_rank0_point [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hCand : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hW0 : wronskian0 P ≠ 0) :
    ∃ (x : Fin 4 → K) (r : ℕ) (Sr : Finset (Vertex 4 →₀ ℕ)),
      Sr.Nonempty ∧
      MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 ∧
      MvPolynomial.eval x (allDegA P) ≠ 0 ∧
      MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0 ∧
      MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 ∧
      MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0 ∧
      MvPolynomial.eval (shiftMid P (midTriple (shift4Val P x))) (allDegAlpha P) ≠ 0 ∧
      MvPolynomial.eval (shiftMid P (midTriple (shift4Val P x))) (wronskian0 P) ≠ 0 ∧
      (∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0) ∧
      (∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)) = 0) ∧
      (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).support = Sr ∧
      (homogPartBT r (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))).support = Sr := by
  classical
  let Δ_gen : MvPolynomial (Vertex 4) (MvPolynomial (Fin 3) K) :=
    eval₂ (MvPolynomial.C.comp MvPolynomial.C)
      (fun v : Vertex 4 ↦ MvPolynomial.X v + MvPolynomial.C
        (if weightFin5 v = 1 then MvPolynomial.X 0
         else if weightFin5 v = 2 then MvPolynomial.X 1
         else if weightFin5 v = 3 then MvPolynomial.X 2
         else 0))
      (botTopDisc P)
  have hΔ_gen_ne : Δ_gen ≠ 0 := by
    intro h0
    have hBT_ne : botTopDisc P ≠ 0 := botTopDisc_ne_zero hCand
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hBT_ne
    have h1 := eval_coeffPolyBT P (0 : Fin 3 → K) μ
    change MvPolynomial.eval (0 : Fin 3 → K) (Δ_gen.coeff μ) = _ at h1
    rw [h0, coeff_zero_at, map_zero] at h1
    have hsh0 : shiftPolyBT (midProf (0 : Fin 3 → K)) (botTopDisc P) = botTopDisc P := by
      have hm0 : midProf (0 : Fin 3 → K) = 0 := by
        funext v; unfold midProf; generalize weightFin5 v = k; fin_cases k <;> rfl
      rw [hm0]; simp [shiftPolyBT]
    rw [hsh0] at h1
    exact mem_support_iff.mp hμ h1.symm
  have hex_d : ∃ d : ℕ, (Δ_gen.support.filter (fun μ ↦ μ.sum (fun _ e ↦ e) = d)).Nonempty := by
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hΔ_gen_ne
    exact ⟨μ.sum (fun _ e ↦ e), ⟨μ, Finset.mem_filter.mpr ⟨hμ, rfl⟩⟩⟩
  let r : ℕ := Nat.find hex_d
  let Sr : Finset (Vertex 4 →₀ ℕ) := Δ_gen.support.filter (fun μ ↦ μ.sum (fun _ e ↦ e) = r)
  have hSr_ne : Sr.Nonempty := Nat.find_spec hex_d
  have hlt_empty (k : ℕ) (hk : k < r) (μ : Vertex 4 →₀ ℕ) (hμ : μ.sum (fun _ e ↦ e) = k) :
      coeffPolyBT P μ = 0 := by
    by_contra hne
    have hmem : μ ∈ Δ_gen.support.filter (fun μ ↦ μ.sum (fun _ e ↦ e) = k) :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr hne, hμ⟩
    exact Nat.find_min hex_d hk ⟨μ, hmem⟩
  let G : MvPolynomial (Fin 3) K :=
    allDegAlpha P * wronskian0 P * ∏ μ ∈ Sr, coeffPolyBT P μ
  have hG_ne : G ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hα hW0) (Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ ?_)
    exact mem_support_iff.mp (Finset.mem_filter.mp hμ).1
  let H : MvPolynomial (Fin 3) K :=
    G * clearShiftMid P G * clearShiftMid P (clearShiftMid P (allDegAlpha P * wronskian0 P))
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG_ne (clearShiftMid_ne_zero hα hW0 hG_ne))
      (clearShiftMid_ne_zero hα hW0 (clearShiftMid_ne_zero hα hW0 (mul_ne_zero hα hW0)))
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 3 → K, MvPolynomial.eval m₀ H ≠ 0 := by
    by_contra hall; push Not at hall
    exact hH_ne (MvPolynomial.funext fun m ↦ by rw [hall m, map_zero])
  simp only [H, map_mul, mul_ne_zero_iff] at hm₀
  obtain ⟨⟨hG0, hcG0⟩, hcc0⟩ := hm₀
  have hG0_parts : MvPolynomial.eval m₀ (allDegAlpha P) ≠ 0 ∧ MvPolynomial.eval m₀ (wronskian0 P) ≠ 0 ∧
      ∀ μ ∈ Sr, MvPolynomial.eval m₀ (coeffPolyBT P μ) ≠ 0 := by
    simp only [G, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hG0
    exact ⟨hG0.1.1, hG0.1.2, hG0.2⟩
  let m₁ := shiftMid P m₀
  have hG1 : MvPolynomial.eval m₁ G ≠ 0 := by
    rw [eval_clearShiftMid P G hG0_parts.1] at hcG0
    exact (mul_ne_zero_iff.mp hcG0).2
  have hG1_parts : MvPolynomial.eval m₁ (allDegAlpha P) ≠ 0 ∧ MvPolynomial.eval m₁ (wronskian0 P) ≠ 0 ∧
      ∀ μ ∈ Sr, MvPolynomial.eval m₁ (coeffPolyBT P μ) ≠ 0 := by
    simp only [G, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hG1
    exact ⟨hG1.1.1, hG1.1.2, hG1.2⟩
  let m₂ := shiftMid P m₁
  have hG2_parts : MvPolynomial.eval m₂ (allDegAlpha P) ≠ 0 ∧ MvPolynomial.eval m₂ (wronskian0 P) ≠ 0 := by
    rw [eval_clearShiftMid P _ hG0_parts.1] at hcc0
    have h1 := (mul_ne_zero_iff.mp hcc0).2
    rw [eval_clearShiftMid P _ hG1_parts.1] at h1
    have h2 := (mul_ne_zero_iff.mp h1).2
    simp only [map_mul, mul_ne_zero_iff] at h2
    exact h2
  -- Pick `x₀ : K` so `eval ![x₀, m₀ 0, m₀ 1, m₀ 2] (allDegA P) = α(m₀) * x₀ + γ(m₀) ≠ 0`!
  let x₀ : K := (1 - MvPolynomial.eval m₀ (allDegGamma P)) / MvPolynomial.eval m₀ (allDegAlpha P)
  let x : Fin 4 → K := ![x₀, m₀ 0, m₀ 1, m₀ 2]
  have hmid_x : midTriple x = m₀ := by funext i; fin_cases i <;> rfl
  have hmid_sh : midTriple (shift4Val P x) = m₁ := by
    rw [midTriple_shift4Val_eq_shiftMid, hmid_x]
  have hAx : MvPolynomial.eval x (allDegA P) ≠ 0 := by
    rw [eval_allDegA_eq, hmid_x]
    change MvPolynomial.eval m₀ (allDegAlpha P) * x₀ + MvPolynomial.eval m₀ (allDegGamma P) ≠ 0
    have h1 : MvPolynomial.eval m₀ (allDegAlpha P) * x₀ + MvPolynomial.eval m₀ (allDegGamma P) = 1 := by
      dsimp only [x₀]; field_simp [hG0_parts.1]; ring
    rw [h1]; exact one_ne_zero
  have hvan_m (m : Fin 3 → K) (k : ℕ) (hk : k < r) :
      homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0 := by
    ext μ; rw [coeff_homogPartBT, coeff_zero_at]
    split_ifs with hμk
    · rw [← eval_coeffPolyBT, hlt_empty k hk μ hμk, map_zero]
    · rfl
  have hsupp_m (m : Fin 3 → K) (hm : ∀ μ ∈ Sr, MvPolynomial.eval m (coeffPolyBT P μ) ≠ 0) :
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).support = Sr := by
    ext μ
    rw [mem_support_iff, coeff_homogPartBT, ← eval_coeffPolyBT]
    constructor
    · intro hne
      split_ifs at hne with hμr
      · refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun h0 ↦ hne (by change MvPolynomial.eval m (Δ_gen.coeff μ) = 0; rw [h0, map_zero]), hμr⟩
      · exact absurd rfl hne
    · intro hμ
      rw [ite_eq_left (Finset.mem_filter.mp hμ).2]
      exact hm μ hμ
  refine ⟨x, r, Sr, hSr_ne,
    by rw [hmid_x]; exact hG0_parts.1, hAx,
    by rw [hmid_x]; exact hG0_parts.2.1,
    by rw [hmid_sh]; exact hG1_parts.1,
    by rw [hmid_sh]; exact hG1_parts.2.1,
    by rw [hmid_sh]; exact hG2_parts.1,
    by rw [hmid_sh]; exact hG2_parts.2,
    fun k hk ↦ by rw [hmid_x]; exact hvan_m m₀ k hk,
    fun k hk ↦ by rw [hmid_sh]; exact hvan_m m₁ k hk,
    by rw [hmid_x]; exact hsupp_m m₀ hG0_parts.2.2,
    by rw [hmid_sh]; exact hsupp_m m₁ hG1_parts.2.2⟩

end GenericRank0Point

/-! ## 2. Full Singularity & Exact Hessian `H_y` at a Rank-0 Point -/

section Rank0Hessian

variable {K : Type*} [Field K]

/-- At a Rank-0 point `x` whose shift `shift4Val P x` is also Rank-0-good (`α(m₂) ≠ 0`, `W₀(m₂) ≠ 0`):
1. `y = splitProfX P (shift4Val P x)` is a FULL singular point (`∀ v, eval y (pderiv v P) = 0`),
2. There exists `g_y : Vertex 4 → K` supported ONLY on `singV` (`g_y (singV) = a_y * (1, ζ_y, ζ_y², 1)`,
   `a_y ≠ 0`, `ζ_y² + ζ_y + 1 = 0`) such that `∀ v ≠ top4V, H_y[bot4V, v] = α_y * g_y v`! -/
theorem rank0_fullSingular_and_Hbot [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    (hrank0 : ∀ x' : Fin 4 → K,
      MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x' (allDegA P) ≠ 0 →
      MvPolynomial.eval (midTriple (shift4Val P x')) (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval (midTriple x') (wronskian0 P) ≠ 0 →
      MvPolynomial.eval (midTriple (shift4Val P x')) (wronskian0 P) ≠ 0 →
      let g' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P)
      let h1' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))
      (∀ i : Fin 5, LFormK g' h1' i = 0) ∧
      (∀ k : Fin 4, h1' (singV k) = 0) ∧
      (∀ v : Vertex 4, weight v = 2 → g' v = 0) ∧
      (∀ q : Fin 4, g' (lagW3 q) = 0) ∧
      (∀ v : Vertex 4, weight v = 2 → h1' v = 0) ∧
      singletonBlock (fun q ↦ h1' (lagW3 q) / h1' bot4V) (fun k ↦ g' (singV k)) = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW01 : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0)
    (hα2 : MvPolynomial.eval (shiftMid P (midTriple (shift4Val P x))) (allDegAlpha P) ≠ 0)
    (hW02 : MvPolynomial.eval (shiftMid P (midTriple (shift4Val P x))) (wronskian0 P) ≠ 0) :
    let y := splitProfX P (shift4Val P x)
    let αy := MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P)
    (∀ v : Vertex 4, MvPolynomial.eval y (pderiv v P) = 0) ∧
    ∃ (g_y : Vertex 4 → K) (ay ζy : K),
      ay ≠ 0 ∧ ζy ^ 2 + ζy + 1 = 0 ∧
      g_y bot4V = 0 ∧
      (∀ k : Fin 4, g_y (singV k) = ay * (![1, ζy, ζy ^ 2, 1] : Fin 4 → K) k) ∧
      (∀ v : Vertex 4, weight v = 2 → g_y v = 0) ∧
      (∀ q : Fin 4, g_y (lagW3 q) = 0) ∧
      (∀ v : Vertex 4, v ≠ top4V → MvPolynomial.eval y (pderiv v (pderiv bot4V P)) = αy * g_y v) := by
  classical
  intro y αy
  let x1 := shift4Val P x
  have hA_x1 : MvPolynomial.eval x1 (allDegA P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
  -- For EVERY `s ≠ 0`, `xShift0 P x1 s` is a Rank-0-good point!
  have hs_good (s : K) (hs : s ≠ 0) :
      let x' := xShift0 P x1 s
      let g' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P)
      MvPolynomial.eval x' (allDegA P) = αy * s ∧
      (∀ v : Vertex 4, weight v = 2 → g' v = 0) ∧
      (∀ q : Fin 4, g' (lagW3 q) = 0) ∧
      ∃ (a' ζ' : K), a' ≠ 0 ∧ ζ' ^ 2 + ζ' + 1 = 0 ∧
        (∀ k : Fin 4, g' (singV k) = a' * (![1, ζ', ζ' ^ 2, 1] : Fin 4 → K) k) ∧
        a' = MvPolynomial.eval (midTriple x1) (wronskian0 P) / αy ^ 2 := by
    intro x' g'
    have hmid' : midTriple x' = midTriple x1 := midTriple_xShift0 P x1 s
    have hsh' : midTriple (shift4Val P x') = shiftMid P (midTriple x1) := by
      rw [midTriple_shift4Val_eq_shiftMid, hmid']
    have hA'_eq : MvPolynomial.eval x' (allDegA P) = αy * s := eval_allDegA_xShift0 P hα1 s
    have hA'_ne : MvPolynomial.eval x' (allDegA P) ≠ 0 := by rw [hA'_eq]; exact mul_ne_zero hα1 hs
    have hα' : MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 := by rw [hmid']; exact hα1
    have hW0' : MvPolynomial.eval (midTriple x') (wronskian0 P) ≠ 0 := by rw [hmid']; exact hW01
    obtain ⟨_, _, hg2, hgl, _, hM1⟩ := hrank0 x' hα' hA'_ne (by rw [hsh']; exact hα2) hW0' (by rw [hsh']; exact hW02)
    obtain ⟨ha'_ne, ζ', hζ', hp_eq, _⟩ := singletonBlock_eq_zero_cubeRoot_K hM1
    have hp_all (k : Fin 4) : g' (singV k) = g' (singV 0) * (![1, ζ', ζ' ^ 2, 1] : Fin 4 → K) k := by
      fin_cases k <;> simp [g', hp_eq.1, hp_eq.2.1, hp_eq.2.2]
    have ha'_val : g' (singV 0) = MvPolynomial.eval (midTriple x1) (wronskian0 P) / αy ^ 2 := by
      have hsum := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα'
      rw [Fin.sum_univ_four] at hsum
      have hdiv : g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3) =
          MvPolynomial.eval (midTriple x1) (wronskian0 P) / αy ^ 2 := by
        rw [hmid'] at hsum
        dsimp only [g', αy, x1] at hsum ⊢; field_simp [hA'_ne, hα1] at hsum ⊢; linear_combination hsum
      have hsum_ζ : g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3) = g' (singV 0) := by
        rw [hp_all 0, hp_all 1, hp_all 2, hp_all 3]; simp; linear_combination g' (singV 0) * hζ'
      rw [← hsum_ζ]; exact hdiv
    exact ⟨hA'_eq, hg2, hgl, g' (singV 0), ζ', ha'_ne, hζ', hp_all, ha'_val⟩
  -- For any `s`, `splitProfX P (xShift0 P x1 s) = update y bot4V (y bot4V + s)`!
  have hsplit_lin (s : K) :
      splitProfX P (xShift0 P x1 s) = Function.update y bot4V (y bot4V + s) := by
    funext v
    by_cases hv : v = bot4V
    · subst hv
      rw [Function.update_self]; dsimp only [y]
      rw [splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
      dsimp only
      have hw0 : weightFin5 bot4V = 0 := by decide
      rw [hw0]; simp [xShift0, Matrix.cons_val_zero]
      -- `x1 0 = -γ(midTriple x1) / αy` since `eval x1 (allDegA P) = 0`!
      have hx1_0 : x1 0 = -(MvPolynomial.eval (midTriple x1) (allDegGamma P) / αy) := by
        rw [eval_allDegA_eq] at hA_x1
        dsimp only [αy]
        have h1 : MvPolynomial.eval (midTriple x1) (allDegAlpha P) * x1 0 = -MvPolynomial.eval (midTriple x1) (allDegGamma P) := by
          linear_combination hA_x1
        have h2 := congrArg (· / MvPolynomial.eval (midTriple x1) (allDegAlpha P)) h1
        rw [mul_div_cancel_left₀ _ hα1, neg_div] at h2; exact h2
      dsimp only [x1, αy] at hx1_0 ⊢
      rw [hx1_0]; ring
    · rw [Function.update_of_ne hv]; dsimp only [y]
      rw [splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
      dsimp only
      have hw0 : weightFin5 v ≠ 0 := fun h0 ↦ hv ((weightFin5_eq_zero_iff v).mp h0)
      have hmid : midTriple (xShift0 P x1 s) = midTriple x1 := midTriple_xShift0 P x1 s
      unfold x4Val; rw [hmid]
      generalize hk : weightFin5 v = k; rw [hk] at hw0
      fin_cases k
      · exact absurd rfl hw0
      · exact congrFun hmid 0
      · exact congrFun hmid 1
      · exact congrFun hmid 2
      · rfl
  -- Linear expansion of `pderiv v P` along `s` (for any `v ≠ bot4V`):
  have hpderiv_lin (v : Vertex 4) (s : K) :
      MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv v P) =
        MvPolynomial.eval y (pderiv v P) + s * MvPolynomial.eval y (pderiv v (pderiv bot4V P)) := by
    rw [hsplit_lin s]
    have hdeg1 : (pderiv v P).degreeOf bot4V ≤ 1 := (pderiv_degreeOf_le_bt v bot4V P).trans (hMA bot4V)
    have hdec := eq_killVarBT_add_X_mul_pderiv hdeg1
    have h1 := congrArg (MvPolynomial.eval (Function.update y bot4V (y bot4V + s))) hdec
    have h2 := congrArg (MvPolynomial.eval y) hdec
    have hkill_eq (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf bot4V = 0) :
        MvPolynomial.eval (Function.update y bot4V (y bot4V + s)) Q = MvPolynomial.eval y Q := by
      refine eval₂_eq_of_eq_on_vars _ fun w hw ↦ ?_
      have hne : w ≠ bot4V := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp hw (h ▸ hQ)
      exact Function.update_of_ne hne _ _
    simp only [map_add, map_mul, eval_X, Function.update_self] at h1 h2
    rw [hkill_eq _ (degreeOf_killVarBT_self bot4V _),
      hkill_eq _ (degreeOf_pderiv_self_eq_zero_bt hdeg1), pderiv_comm_bt] at h1
    rw [pderiv_comm_bt] at h2
    linear_combination h1 - h2
  -- Pigeonhole on the finite root set of `T^2 + T + 1` picks ONE `ζy` valid for infinitely many `s ≠ 0`!
  let Qζ : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hQζ_ne : Qζ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    simp [Qζ] at this
  let ay : K := MvPolynomial.eval (midTriple x1) (wronskian0 P) / αy ^ 2
  have hay_ne : ay ≠ 0 := div_ne_zero hW01 (pow_ne_zero 2 hα1)
  have hinf_nz : Set.Infinite {s : K | s ≠ 0} :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun _ hs ↦ And.right hs
  let ζOf (s : K) : K :=
    if hs : s ≠ 0 then (MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv (singV 1) P) / (αy * s)) / ay else 0
  have hmaps : Set.MapsTo ζOf {s : K | s ≠ 0} ↑Qζ.roots.toFinset := by
    intro s hs
    change s ≠ 0 at hs
    obtain ⟨hA_eq, _, _, a', ζ', _, hζ', hp_eq, ha'_eq⟩ := hs_good s hs
    have hζ_eq : ζOf s = ζ' := by
      dsimp only [ζOf]; rw [dite_eq_left hs, ← hA_eq]
      have h1 := hp_eq 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [h1, ha'_eq]; change (ay * ζ') / ay = ζ'; field_simp [hay_ne]
    rw [hζ_eq]
    refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQζ_ne).mpr ?_))
    simp [Qζ, hζ']
  obtain ⟨ζy, hζy_mem, hfib_inf⟩ :=
    exists_infinite_fiber_of_mapsTo_finite (Finset.finite_toSet Qζ.roots.toFinset) hmaps hinf_nz
  have hζy_eq : ζy ^ 2 + ζy + 1 = 0 := by
    have h1 := (Polynomial.mem_roots hQζ_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hζy_mem))
    simpa [Qζ] using h1
  -- Extract TWO distinct `s₁ ≠ s₂` in the fiber (`s₁, s₂ ≠ 0`, `ζOf s₁ = ζOf s₂ = ζy`)!
  obtain ⟨s₁, hs₁⟩ := hfib_inf.nonempty
  obtain ⟨s₂, hs₂, hs₂_ne⟩ := (hfib_inf.sdiff (Set.finite_singleton s₁)).nonempty
  have hs12 : s₁ ≠ s₂ := fun h ↦ hs₂_ne (Set.mem_singleton_iff.mpr h.symm)
  -- Helper: if `c₀ + s * c₁ = s * (αy * target)` for `s ∈ {s₁, s₂}` with `s₁ ≠ s₂`, then `c₀ = 0 ∧ c₁ = αy * target`!
  have hlin_extract (v : Vertex 4) (target : K)
      (h1 : MvPolynomial.eval (splitProfX P (xShift0 P x1 s₁)) (pderiv v P) = αy * s₁ * target)
      (h2 : MvPolynomial.eval (splitProfX P (xShift0 P x1 s₂)) (pderiv v P) = αy * s₂ * target) :
      MvPolynomial.eval y (pderiv v P) = 0 ∧
      MvPolynomial.eval y (pderiv v (pderiv bot4V P)) = αy * target := by
    rw [hpderiv_lin v s₁] at h1; rw [hpderiv_lin v s₂] at h2
    have hsub : (s₁ - s₂) * (MvPolynomial.eval y (pderiv v (pderiv bot4V P)) - αy * target) = 0 := by
      linear_combination h1 - h2
    have hc1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs12))
    rw [hc1] at h1
    exact ⟨by linear_combination h1, hc1⟩
  let g_y : Vertex 4 → K := fun v ↦
    if v = singV 0 then ay
    else if v = singV 1 then ay * ζy
    else if v = singV 2 then ay * ζy ^ 2
    else if v = singV 3 then ay
    else 0
  have hwt_sing : ∀ k : Fin 4, weight (singV k) = 1 := by decide
  have hne_lag_sing : ∀ (q k : Fin 4), lagW3 q ≠ singV k := by decide
  have hmatch (s : K) (hs : s ∈ {s : K | s ≠ 0} ∩ ζOf ⁻¹' {ζy}) (v : Vertex 4) (hvt : v ≠ top4V) :
      MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv v P) = αy * s * g_y v := by
    obtain ⟨hs_ne, hζ_s⟩ := hs
    change s ≠ 0 at hs_ne
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hζ_s
    obtain ⟨hA_eq, hg2, hgl, a', ζ', _, hζ', hp_eq, ha'_eq⟩ := hs_good s hs_ne
    have hA_ne : MvPolynomial.eval (xShift0 P x1 s) (allDegA P) ≠ 0 := by rw [hA_eq]; exact mul_ne_zero hα1 hs_ne
    have hζ'_eq : ζ' = ζy := by
      rw [← hζ_s]; dsimp only [ζOf]; rw [dite_eq_left hs_ne, ← hA_eq]
      have h1 := hp_eq 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [h1, ha'_eq]; change ζ' = (ay * ζ') / ay; field_simp [hay_ne]
    have hlt4 : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
      omega
    interval_cases hw : weight v
    · have hv_eq : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
      rw [hv_eq, eval_pderiv_bot4V_splitProfX_eq_zero hMA (by rw [midTriple_xShift0]; exact hα1)]
      simp [g_y, show bot4V ≠ singV 0 by decide, show bot4V ≠ singV 1 by decide,
        show bot4V ≠ singV 2 by decide, show bot4V ≠ singV 3 by decide]
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, v = singV k := by
        have : ∀ w : Vertex 4, weight w = 1 → ∃ k : Fin 4, w = singV k := by decide
        exact this v hw
      have hk := hp_eq k
      rw [hA_eq, ha'_eq, hζ'_eq] at hk
      have hmul : MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv (singV k) P) =
          αy * s * (ay * (![1, ζy, ζy ^ 2, 1] : Fin 4 → K) k) := by
        have h1 := congrArg (· * (αy * s)) hk
        dsimp only at h1
        rw [div_mul_cancel₀ _ (mul_ne_zero hα1 hs_ne)] at h1
        linear_combination h1
      rw [hmul]; congr 1
      fin_cases k
      · simp [g_y]
      · simp [g_y, show singV 1 ≠ singV 0 by decide]
      · simp [g_y, show singV 2 ≠ singV 0 by decide, show singV 2 ≠ singV 1 by decide]
      · simp [g_y, show singV 3 ≠ singV 0 by decide, show singV 3 ≠ singV 1 by decide,
          show singV 3 ≠ singV 2 by decide]
    · have h0 := hg2 v hw
      rw [hA_eq] at h0
      have hnum : MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv v P) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero hα1 hs_ne)
      rw [hnum]
      have hne_s (k : Fin 4) : v ≠ singV k := fun h ↦ by rw [h, hwt_sing k] at hw; omega
      simp [g_y, hne_s 0, hne_s 1, hne_s 2, hne_s 3]
    · obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by
        have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
        exact this v hw
      have h0 := hgl q; rw [hA_eq] at h0
      have hnum : MvPolynomial.eval (splitProfX P (xShift0 P x1 s)) (pderiv (lagW3 q) P) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero hα1 hs_ne)
      rw [hnum]
      simp [g_y, hne_lag_sing q 0, hne_lag_sing q 1, hne_lag_sing q 2, hne_lag_sing q 3]
  refine ⟨fun v ↦ ?_, g_y, ay, ζy, hay_ne, hζy_eq, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hvt : v = top4V
    · subst hvt; rw [eval_pderiv_top4V_splitProfX hMA, hA_x1]
    · exact (hlin_extract v (g_y v) (hmatch s₁ hs₁ v hvt) (hmatch s₂ hs₂ v hvt)).1
  · simp [g_y, show bot4V ≠ singV 0 by decide, show bot4V ≠ singV 1 by decide,
      show bot4V ≠ singV 2 by decide, show bot4V ≠ singV 3 by decide]
  · intro k; fin_cases k
    · simp [g_y]
    · simp [g_y, show singV 1 ≠ singV 0 by decide]
    · simp [g_y, show singV 2 ≠ singV 0 by decide, show singV 2 ≠ singV 1 by decide]
    · simp [g_y, show singV 3 ≠ singV 0 by decide, show singV 3 ≠ singV 1 by decide,
        show singV 3 ≠ singV 2 by decide]
  · intro v hw
    have hne_s (k : Fin 4) : v ≠ singV k := fun h ↦ by rw [h, hwt_sing k] at hw; omega
    simp [g_y, hne_s 0, hne_s 1, hne_s 2, hne_s 3]
  · intro q
    simp [g_y, hne_lag_sing q 0, hne_lag_sing q 1, hne_lag_sing q 2, hne_lag_sing q 3]
  · intro v hvt
    exact (hlin_extract v (g_y v) (hmatch s₁ hs₁ v hvt) (hmatch s₂ hs₂ v hvt)).2

/-- At any full singular point `y = splitProfX P (shift4Val P x)` (`α_y ≠ 0`),
`homogPartBT 0` and `homogPartBT 1` of `shiftPolyBT (midProf m₁) (botTopDisc P)` BOTH vanish!
And if `homogPartBT 2 = 0` as well, then for ALL `u, w ≠ top4V`:
`H_y[u, w] = h1_x u * g_y w + h1_x w * g_y u`! -/
theorem rank0_grand_identity_derivs {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K}
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hsing : ∀ v : Vertex 4, MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v P) = 0)
    {g_y : Vertex 4 → K}
    (hHbot : ∀ v : Vertex 4, v ≠ top4V →
      MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v (pderiv bot4V P)) =
        MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) * g_y v) :
    let m₁ := midTriple (shift4Val P x)
    let Qy := shiftPolyBT (midProf m₁) (botTopDisc P)
    let y := splitProfX P (shift4Val P x)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    homogPartBT 0 Qy = 0 ∧
    homogPartBT 1 Qy = 0 ∧
    (homogPartBT 2 Qy = 0 → ∀ u w : Vertex 4, u ≠ top4V → w ≠ top4V → u ≠ bot4V → w ≠ bot4V →
      MvPolynomial.eval y (pderiv u (pderiv w P)) = h1 u * g_y w + h1 w * g_y u) := by
  classical
  intro m₁ Qy y h1
  have hPy0 : MvPolynomial.eval y P = 0 := eval_splitProfX_eq_zero hMA hΔ hα1
  have hc11_y : MvPolynomial.eval y (botTopC11 P) = MvPolynomial.eval m₁ (allDegAlpha P) :=
    eval_botTopC11_splitProfX hMA (shift4Val P x)
  have hdeg_bt := botTopDisc_deg_bot_top hMA
  have hmid_eq (Q : MvPolynomial (Vertex 4) K) (hb : Q.degreeOf bot4V = 0) (ht : Q.degreeOf top4V = 0) :
      MvPolynomial.eval (midProf m₁) Q = MvPolynomial.eval y Q := by
    refine eval₂_eq_of_eq_on_vars _ fun v hv ↦ ?_
    have hvb : v ≠ bot4V := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp hv (h ▸ hb)
    have hvt : v ≠ top4V := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp hv (h ▸ ht)
    exact (splitProfX_eq_midProf_of_ne P (shift4Val P x) hvb hvt).symm
  have hcomp0 : (MvPolynomial.eval (0 : Vertex 4 → K)).comp C = RingHom.id K := by ext a; simp
  have hsing_y (v : Vertex 4) : MvPolynomial.eval y (pderiv v P) = 0 := hsing v
  have hp_shift (R : MvPolynomial (Vertex 4) K) (z : Vertex 4) :
      pderiv z (shiftPolyBT (midProf m₁) R) = shiftPolyBT (midProf m₁) (pderiv z R) := by
    unfold shiftPolyBT
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih,
        map_add, pderiv_C, add_zero, eval₂_add]
      congr 1; by_cases hzv : z = v <;> simp [hzv]
  have hQy_ev (u : Vertex 4) : MvPolynomial.eval 0 (pderiv u Qy) = MvPolynomial.eval y (pderiv u (botTopDisc P)) := by
    rw [hp_shift]; dsimp only [shiftPolyBT]; rw [MvPolynomial.eval_eval₂, hcomp0]
    have h0' : (fun v ↦ MvPolynomial.eval (0 : Vertex 4 → K) (X v + C (midProf m₁ v))) = midProf m₁ := by
      funext v; simp
    rw [h0', show eval₂ (RingHom.id K) (midProf m₁) (pderiv u (botTopDisc P)) =
        MvPolynomial.eval (midProf m₁) (pderiv u (botTopDisc P)) from rfl]
    exact hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u bot4V _).trans_eq hdeg_bt.1))
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V _).trans_eq hdeg_bt.2))
  have hQy_ev2 (u w : Vertex 4) :
      MvPolynomial.eval 0 (pderiv u (pderiv w Qy)) = MvPolynomial.eval y (pderiv u (pderiv w (botTopDisc P))) := by
    rw [hp_shift, hp_shift]; dsimp only [shiftPolyBT]; rw [MvPolynomial.eval_eval₂, hcomp0]
    have h0' : (fun v ↦ MvPolynomial.eval (0 : Vertex 4 → K) (X v + C (midProf m₁ v))) = midProf m₁ := by
      funext v; simp
    rw [h0', show eval₂ (RingHom.id K) (midProf m₁) (pderiv u (pderiv w (botTopDisc P))) =
        MvPolynomial.eval (midProf m₁) (pderiv u (pderiv w (botTopDisc P))) from rfl]
    exact hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u bot4V _).trans
        ((pderiv_degreeOf_le_bt w bot4V _).trans_eq hdeg_bt.1)))
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V _).trans
        ((pderiv_degreeOf_le_bt w top4V _).trans_eq hdeg_bt.2)))
  -- `h1 v = eval y (pderiv v (pderiv top4V P))` for all `v` (since `pderiv top4V P` is independent of `top4V`)!
  have hh1_y (v : Vertex 4) : h1 v = MvPolynomial.eval y (pderiv v (pderiv top4V P)) := by
    dsimp only [h1, y]
    refine eval₂_eq_of_eq_on_vars _ fun z hz ↦ ?_
    have hzt : z ≠ top4V := fun h ↦ by
      subst h
      exact mem_vars_iff_degreeOf_ne_zero.mp hz
        (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
    rw [oneStepProfY_eq_weightFin5_bt, splitProfX_eq_weightFin5]
    dsimp only
    have hw4 : weightFin5 z ≠ 4 := fun h4 ↦ hzt ((weightFin5_eq_four_iff z).mp h4)
    generalize hk : weightFin5 z = k; rw [hk] at hw4
    fin_cases k
    · simp [shift4Val]
    · simp [shift4Val]
    · simp [shift4Val]
    · simp [shift4Val]
    · exact absurd rfl hw4
  refine ⟨?_, ?_, ?_⟩
  · -- `homogPartBT 0 Qy = 0`:
    ext μ; rw [coeff_homogPartBT, coeff_zero_at]
    split_ifs with hμ0
    · have hμ_eq : μ = 0 := Finsupp.ext fun v ↦ Nat.eq_zero_of_le_zero (by
        have : μ v ≤ μ.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum]; by_cases hv : v ∈ μ.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          · simp [Finsupp.notMem_support_iff.mp hv]
        omega)
      subst hμ_eq
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      dsimp only [Qy, shiftPolyBT]; rw [MvPolynomial.eval_eval₂, hcomp0]
      have h0' : (fun v ↦ MvPolynomial.eval (0 : Vertex 4 → K) (X v + C (midProf m₁ v))) = midProf m₁ := by funext v; simp
      rw [h0', show eval₂ (RingHom.id K) (midProf m₁) (botTopDisc P) = MvPolynomial.eval (midProf m₁) (botTopDisc P) from rfl,
        hmid_eq _ hdeg_bt.1 hdeg_bt.2]
      exact eval_botTopDisc_splitProfX hMA hΔ hα1
    · rfl
  · -- `homogPartBT 1 Qy = 0`:
    ext μ; rw [coeff_homogPartBT, coeff_zero_at]
    split_ifs with hμ1
    · obtain ⟨u, rfl⟩ : ∃ u : Vertex 4, μ = Finsupp.single u 1 := by
        have hne : μ.support.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [Finsupp.sum, hempty, Finset.sum_empty] at hμ1; omega
        obtain ⟨u, hu⟩ := hne
        have hu1 : μ u = 1 := by
          have hge1 : 1 ≤ μ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have hle1 : μ u ≤ μ.sum (fun _ e ↦ e) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
          omega
        refine ⟨u, Finsupp.ext fun v ↦ ?_⟩
        by_cases hvu : v = u
        · subst hvu; simp [hu1]
        · rw [Finsupp.single_eq_of_ne hvu]
          by_contra hv0
          have hv : v ∈ μ.support := Finsupp.mem_support_iff.mpr hv0
          have hsum_ge : μ u + μ v ≤ μ.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum, ← Finset.sum_pair (Ne.symm hvu)]
            exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
          have : 1 ≤ μ v := Nat.pos_of_ne_zero hv0
          omega
      have hc1 : Qy.coeff (Finsupp.single u 1) = MvPolynomial.eval 0 (pderiv u Qy) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_pderiv]
        simp
      rw [hc1, hQy_ev u]
      have hgid := congrArg (fun R ↦ MvPolynomial.eval y (pderiv u R)) (botTop_grand_identity hMA)
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hPy0, hsing_y top4V, hsing_y bot4V, hsing_y u,
        mul_zero, zero_mul, add_zero, zero_add] at hgid
      exact hgid.symm
    · rfl
  · -- `homogPartBT 2 Qy = 0` ⇒ `H_y[u, w] = h1 u * g_y w + h1 w * g_y u`!
    intro hQ2 u w hut hwt hub hwb
    have hpd2_0 : MvPolynomial.eval y (pderiv u (pderiv w (botTopDisc P))) = 0 := by
      rw [← hQy_ev2 u w, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
        coeff_pderiv, coeff_pderiv]
      have hsum2 : (Finsupp.single w 1 + Finsupp.single u 1 : Vertex 4 →₀ ℕ).sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      have hc0 := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff (Finsupp.single w 1 + Finsupp.single u 1)) hQ2
      rw [coeff_homogPartBT, ite_eq_left hsum2, coeff_zero_at] at hc0
      rw [zero_add, add_comm (Finsupp.single u 1) (Finsupp.single w 1), hc0, zero_mul, zero_mul]
    have hgid := congrArg (fun R ↦ MvPolynomial.eval y (pderiv u (pderiv w R))) (botTop_grand_identity hMA)
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hPy0, hsing_y top4V, hsing_y bot4V, hsing_y u, hsing_y w,
      mul_zero, zero_mul, add_zero, zero_add, hc11_y, hpd2_0] at hgid
    rw [hHbot w hwt, hHbot u hut, ← hh1_y u, ← hh1_y w] at hgid
    have hfac : MvPolynomial.eval m₁ (allDegAlpha P) *
        (MvPolynomial.eval y (pderiv u (pderiv w P)) - (h1 u * g_y w + h1 w * g_y u)) = 0 := by
      dsimp only [m₁] at hgid ⊢; linear_combination hgid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hα1)

end Rank0Hessian

/-! ## 3. `SForm` Algebra — `Bmat * Cmat = I`, Coprimality, and Disjoint-Support Kill -/

section SFormAlgebra

variable {K : Type*} [Field K]

/-- Lower-face embedding `embedLow j Q ∈ K[InitialVertex 4]` (`v ↦ X (insertNth j false v)` for `v ≠ top4V`). -/
def embedLow (j : Fin 5) (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Cube.InitialVertex 4) K :=
  eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) Q

/-- Rank-0 pole polynomial `SForm D h1 i = ∑ q, h1(lagW3 q) * embedLow (i.succAbove q) D`. -/
def SForm (D : MvPolynomial (Vertex 4) K) (h1 : Vertex 4 → K) (i : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  ∑ q : Fin 4, C (h1 (lagW3 q)) * embedLow (i.succAbove q) D

/-- Upper-face linear form `LambdaForm g_y i = ∑ m, g_y(singV m) * X (insertNth i true (singV m))`. -/
def LambdaForm (g_y : Vertex 4 → K) (i : Fin 5) : MvPolynomial (Cube.InitialVertex 4) K :=
  ∑ m : Fin 4, C (g_y (singV m)) *
    X ⟨Fin.insertNth i true (singV m), by revert i m; decide⟩

/-- Pullback of `D` along `UFormK g i` (`v ↦ UFormK g i v` for `v ≠ top4V`). -/
def embedUp (g : Vertex 4 → K) (i : Fin 5) (D : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  eval₂ C (fun v ↦ if v ≠ top4V then UFormK g i v else 0) D

theorem eval_embedLow (j : Fin 5) (Q : MvPolynomial (Vertex 4) K) (u : Cube.InitialVertex 4 → K) :
    MvPolynomial.eval u (embedLow j Q) =
      MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) Q := by
  unfold embedLow
  rw [MvPolynomial.eval_eval₂, show (MvPolynomial.eval u).comp C = RingHom.id K from by ext a; simp]
  change MvPolynomial.eval _ Q = _
  congr 2; funext v; split_ifs <;> simp

theorem eval_SForm (D : MvPolynomial (Vertex 4) K) (h1 : Vertex 4 → K) (i : Fin 5)
    (u : Cube.InitialVertex 4 → K) :
    MvPolynomial.eval u (SForm D h1 i) =
      ∑ q : Fin 4, h1 (lagW3 q) *
        MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then u ⟨Fin.insertNth (i.succAbove q) false v, lower4_of_ne_top _ hv⟩ else 0) D := by
  unfold SForm; rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, eval_C, eval_embedLow]

theorem embedLow_isHomogeneous {d : ℕ} {Q : MvPolynomial (Vertex 4) K}
    (hQ : Q.IsHomogeneous d) (j : Fin 5) :
    (embedLow j Q).IsHomogeneous d := by
  unfold embedLow
  rw [Q.as_sum, eval₂_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [eval₂_monomial]
  have hsd : s.sum (fun _ e ↦ e) = d := by
    have := hQ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  have hprod : (s.prod fun v e ↦ (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ e).IsHomogeneous d := by
    rw [← hsd, Finsupp.prod, Finsupp.sum]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun v _ ↦ ?_
    split_ifs with hv
    · simpa using (MvPolynomial.isHomogeneous_X K _).pow (s v)
    · by_cases hs0 : s v = 0
      · rw [hs0, pow_zero]; exact MvPolynomial.isHomogeneous_one (Cube.InitialVertex 4) K
      · rw [zero_pow hs0]; exact MvPolynomial.isHomogeneous_zero _ _ _
  simpa using (MvPolynomial.isHomogeneous_C _ (Q.coeff s)).mul hprod

theorem SForm_isHomogeneous {d : ℕ} {D : MvPolynomial (Vertex 4) K}
    (hD : D.IsHomogeneous d) (h1 : Vertex 4 → K) (i : Fin 5) :
    (SForm D h1 i).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_C _ (h1 (lagW3 q))).mul (embedLow_isHomogeneous hD _)

theorem embedUp_isHomogeneous {d : ℕ} {D : MvPolynomial (Vertex 4) K}
    (hD : D.IsHomogeneous d) (g : Vertex 4 → K) (i : Fin 5) :
    (embedUp g i D).IsHomogeneous d := by
  unfold embedUp
  rw [D.as_sum, eval₂_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [eval₂_monomial]
  have hsd : s.sum (fun _ e ↦ e) = d := by
    have := hD (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  have hU_hom (v : Vertex 4) : (if v ≠ top4V then UFormK g i v else 0).IsHomogeneous 1 := by
    split_ifs with hvt
    · unfold UFormK; split_ifs with hlt heq
      · exact MvPolynomial.isHomogeneous_X K _
      · unfold ZFormK
        refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ ↦ ?_).neg
        split_ifs with hw
        · simpa using (MvPolynomial.isHomogeneous_C _ (g w)).mul (MvPolynomial.isHomogeneous_X K _)
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hprod : (s.prod fun v e ↦ (if v ≠ top4V then UFormK g i v else 0) ^ e).IsHomogeneous d := by
    rw [← hsd, Finsupp.prod, Finsupp.sum]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun v _ ↦ by simpa using (hU_hom v).pow (s v)
  simpa using (MvPolynomial.isHomogeneous_C _ (D.coeff s)).mul hprod

/-- **Inversion Identity (`Bmat * Cmat = I`):**
when `singletonBlock r p = 0` (`h1 bot4V ≠ 0`), EVERY `embedLow j D` is an explicit `K`-linear
combination of `{SForm D h1 i : i ≠ j}`! -/
theorem embedLow_eq_sum_SForm {g h1 : Vertex 4 → K} (_hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (D : MvPolynomial (Vertex 4) K) (j : Fin 5) :
    embedLow j D =
      C (h1 bot4V)⁻¹ * ∑ i ∈ Finset.univ.erase j, C (g (singV (ell j i))) * SForm D h1 i := by
  set r : Fin 4 → K := fun q ↦ h1 (lagW3 q) / h1 bot4V
  set p : Fin 4 → K := fun k ↦ g (singV k)
  -- `singletonBlock r p = 0` means `1 - Cmat * Bmat = 0`, i.e., `Cmat * Bmat = 1`, hence `Bmat * Cmat = 1`!
  have hCB : zeroDiagMat r * zeroDiagMat p = 1 := sub_eq_zero.mp hM1 |>.symm
  have hBC : zeroDiagMat p * zeroDiagMat r = 1 := mul_eq_one_comm.mp hCB
  have hBC_ent (k : Fin 5) :
      ∑ i ∈ Finset.univ.erase j,
        (if i = k then (0 : K) else g (singV (ell j i)) * (h1 (lagW3 (ell i k)) / h1 bot4V)) =
      if j = k then 1 else 0 := by
    have h := congrFun (congrFun hBC j) k
    rw [Matrix.mul_apply, Matrix.one_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    simp only [zeroDiagMat, ite_true, zero_mul, zero_add] at h
    rw [← h]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi).symm]
    by_cases hik : i = k <;> simp [hik, p, r]
  -- Expand RHS as `∑ k : Fin 5, (coeff k) * embedLow k D`:
  have hS_rew (i : Fin 5) :
      SForm D h1 i = ∑ k ∈ Finset.univ.erase i, C (h1 (lagW3 (ell i k))) * embedLow k D := by
    unfold SForm
    refine Finset.sum_bij (fun q _ ↦ i.succAbove q)
      (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩)
      (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
      (fun k hk ↦ ⟨ell i k, Finset.mem_univ _, by
        have hki := Finset.ne_of_mem_erase hk
        have : ∀ (i' k' : Fin 5), k' ≠ i' → i'.succAbove (ell i' k') = k' := by decide
        exact this i k hki⟩)
      (fun q _ ↦ by
        have : ∀ (i' : Fin 5) (q' : Fin 4), ell i' (i'.succAbove q') = q' := by decide
        rw [this i q])
  simp_rw [hS_rew, Finset.mul_sum]
  have hrew : ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i,
        C (h1 bot4V)⁻¹ * (C (g (singV (ell j i))) * (C (h1 (lagW3 (ell i k))) * embedLow k D)) =
      ∑ k : Fin 5, C (∑ i ∈ Finset.univ.erase j,
        if i = k then (0 : K) else g (singV (ell j i)) * (h1 (lagW3 (ell i k)) / h1 bot4V)) * embedLow k D := by
    have h1' (i : Fin 5) :
        ∑ k ∈ Finset.univ.erase i,
          C (h1 bot4V)⁻¹ * (C (g (singV (ell j i))) * (C (h1 (lagW3 (ell i k))) * embedLow k D)) =
        ∑ k : Fin 5,
          if i = k then 0 else C (g (singV (ell j i)) * (h1 (lagW3 (ell i k)) / h1 bot4V)) * embedLow k D := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2; ring
    simp_rw [h1']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hrew]
  simp_rw [hBC_ent]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; rw [ite_eq_right hkj.symm, map_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-- `embedLow j D ≠ 0` whenever `D ≠ 0` and `D.degreeOf top4V = 0`! -/
theorem embedLow_ne_zero {D : MvPolynomial (Vertex 4) K} (hD : D ≠ 0)
    (htop : D.degreeOf top4V = 0) (j : Fin 5) :
    embedLow j D ≠ 0 := by
  intro h0
  obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hD
  let inj : Vertex 4 → Cube.InitialVertex 4 := fun v ↦
    if hv : v ≠ top4V then ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else singInitK 0
  let μ' : Cube.InitialVertex 4 →₀ ℕ := μ.mapDomain inj
  have hc0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff μ') h0
  rw [coeff_zero_at] at hc0
  unfold embedLow at hc0
  rw [D.as_sum, eval₂_sum, coeff_sum] at hc0
  have hsingle : ∑ s ∈ D.support, (eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0)
      (monomial s (D.coeff s))).coeff μ' = D.coeff μ := by
    rw [Finset.sum_eq_single μ]
    · rw [eval₂_monomial]
      have hpr : (μ.prod fun v e ↦ (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ e) =
          monomial μ' 1 := by
        have hsub : ∀ v ∈ μ.support, v ≠ top4V := fun v hv h ↦ by
          subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by
            have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop hμ; omega)
        rw [Finsupp.prod, show μ' = ∑ v ∈ μ.support, Finsupp.single (inj v) (μ v) from by
          dsimp only [μ']; rw [Finsupp.mapDomain, Finsupp.sum]]
        have hprod_mon : ∀ (t : Finset (Vertex 4)), (∀ v ∈ t, v ≠ top4V) →
            (∏ v ∈ t, (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ μ v) =
            monomial (∑ v ∈ t, Finsupp.single (inj v) (μ v)) 1 := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simp [MvPolynomial.monomial_zero']
          | insert a s ha ih =>
            intro hne
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              ih (fun v hv ↦ hne v (Finset.mem_insert_of_mem hv)),
              dite_eq_left (hne a (Finset.mem_insert_self a s)),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            simp [inj, hne a (Finset.mem_insert_self a s)]
        exact hprod_mon μ.support hsub
      rw [hpr, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
    · intro s hs hsm
      rw [eval₂_monomial]
      have hsub : ∀ v ∈ s.support, v ≠ top4V := fun v hv h ↦ by
        subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by
          have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop hs; omega)
      have hpr : (s.prod fun v e ↦ (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ e) =
          monomial (s.mapDomain inj) 1 := by
        rw [Finsupp.prod, Finsupp.mapDomain, Finsupp.sum]
        have hprod_mon : ∀ (t : Finset (Vertex 4)), (∀ v ∈ t, v ≠ top4V) →
            (∏ v ∈ t, (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ s v) =
            monomial (∑ v ∈ t, Finsupp.single (inj v) (s v)) 1 := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simp [MvPolynomial.monomial_zero']
          | insert a t' ha ih =>
            intro hne
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              ih (fun v hv ↦ hne v (Finset.mem_insert_of_mem hv)),
              dite_eq_left (hne a (Finset.mem_insert_self a t')),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            simp [inj, hne a (Finset.mem_insert_self a t')]
        exact hprod_mon s.support hsub
      rw [hpr, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
      intro heq; apply hsm
      -- `inj` is injective on `{v | v ≠ top4V}`!
      ext v
      by_cases hvt : v = top4V
      · subst hvt
        rw [coeff_deg_eq_zero_of_degreeOf_eq_zero htop hs, coeff_deg_eq_zero_of_degreeOf_eq_zero htop hμ]
      · have h1 := congrFun (congrArg DFunLike.coe heq) (inj v)
        have hdom (t : Vertex 4 →₀ ℕ) (ht : ∀ w ∈ t.support, w ≠ top4V) :
            t.mapDomain inj (inj v) = t v := by
          rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
          by_cases hvm : v ∈ t.support
          · rw [Finset.sum_eq_single v]
            · simp
            · intro w hw hwv
              rw [Finsupp.single_eq_of_ne]
              intro hinj; apply hwv
              have hw_ne := ht w hw
              simp only [inj, dite_eq_left hw_ne, dite_eq_left hvt, Subtype.mk.injEq] at hinj
              have := congrArg (Fin.removeNth j) hinj
              exact (by simpa using this : v = w).symm
            · intro hm; exact absurd hvm hm
          · rw [Finsupp.notMem_support_iff.mp hvm]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            rw [Finsupp.single_eq_of_ne]
            intro hinj
            have hw_ne := ht w hw
            simp only [inj, dite_eq_left hw_ne, dite_eq_left hvt, Subtype.mk.injEq] at hinj
            have hwv : w = v := (by have := congrArg (Fin.removeNth j) hinj; simpa using this : v = w).symm
            exact hvm (hwv ▸ hw)
        have hsubμ : ∀ w ∈ μ.support, w ≠ top4V := fun w hw h ↦ by
          subst h; exact absurd (Finsupp.mem_support_iff.mp hw) (by
            have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop hμ; omega)
        rwa [hdom s hsub, hdom μ hsubμ] at h1
    · intro hm; exact absurd hμ hm
  rw [hsingle] at hc0
  exact mem_support_iff.mp hμ hc0

/-- **Coprimality of `SForm D h1` (`i : Fin 5`):**
no irreducible polynomial `d ∈ K[InitialVertex 4]` divides `SForm D h1 i` for all `i : Fin 5`! -/
theorem not_dvd_all_SForm {g h1 : Vertex 4 → K} (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    {D : MvPolynomial (Vertex 4) K} (hD : D ≠ 0)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    {d : MvPolynomial (Cube.InitialVertex 4) K} (hd_irr : Irreducible d)
    (hdvd : ∀ i : Fin 5, d ∣ SForm D h1 i) :
    False := by
  -- By `embedLow_eq_sum_SForm`, `d ∣ embedLow j D` for ALL `j : Fin 5`!
  have hdvd_low (j : Fin 5) : d ∣ embedLow j D := by
    rw [embedLow_eq_sum_SForm hhb hM1 D j]
    exact dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd i) _) _
  -- Every variable `M` in `d.vars` must satisfy `M.val j = false` AND `M ≠ botInit` — impossible!
  have hdeg0 (M : Cube.InitialVertex 4) : d.degreeOf M = 0 := by
    by_cases hM0 : ∃ j : Fin 5, M.val j = true
    · obtain ⟨j, hMj⟩ := hM0
      obtain ⟨R, hR⟩ := hdvd_low j
      have hlow_ne : embedLow j D ≠ 0 := embedLow_ne_zero hD htop j
      have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hlow_ne)
      have hdeg_low : (embedLow j D).degreeOf M = 0 := by
        unfold embedLow
        rw [D.as_sum, eval₂_sum]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le M _ _).trans (Finset.sup_le fun s _ ↦ ?_))
        rw [eval₂_monomial]
        refine (degreeOf_mul_le M _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        refine (degreeOf_prod_le M _ _).trans_eq (sum_eq_zero_of_le_zero fun v _ ↦ ?_)
        refine (degreeOf_pow_le M _ _).trans ?_
        split_ifs with hv
        · have hne : (⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ : Cube.InitialVertex 4) ≠ M := fun h ↦ by
            have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val j) h
            simp [hMj] at this
          rw [AllMinusAllDeg.degreeOf_X_of_ne hne, mul_zero]
        · rw [degreeOf_zero, mul_zero]
      rw [hR, degreeOf_mul_eq hd_irr.ne_zero hR_ne] at hdeg_low
      exact Nat.eq_zero_of_add_eq_zero_right hdeg_low
    · -- `M.val j = false` for all `j` ⇒ `M = ⟨fun _ ↦ false, _⟩`, which sits at `bot4V` in `embedLow 0 D`!
      push Not at hM0
      obtain ⟨R, hR⟩ := hdvd_low 0
      have hlow_ne : embedLow 0 D ≠ 0 := embedLow_ne_zero hD htop 0
      have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hlow_ne)
      have hdeg_low : (embedLow 0 D).degreeOf M = 0 := by
        unfold embedLow
        rw [D.as_sum, eval₂_sum]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le M _ _).trans (Finset.sup_le fun s hs ↦ ?_))
        rw [eval₂_monomial]
        refine (degreeOf_mul_le M _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        refine (degreeOf_prod_le M _ _).trans_eq (sum_eq_zero_of_le_zero fun v hv ↦ ?_)
        refine (degreeOf_pow_le M _ _).trans ?_
        split_ifs with hvt
        · have hvb : v ≠ bot4V := fun h ↦ by
            subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by
              have := coeff_deg_eq_zero_of_degreeOf_eq_zero hbot hs; omega)
          have hne : (⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hvt⟩ : Cube.InitialVertex 4) ≠ M := fun h ↦ by
            apply hvb; funext k
            have h1 := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val k.succ) h
            have hfalse : M.val k.succ = false := by
              cases hmk : M.val k.succ
              · rfl
              · exact absurd hmk (hM0 k.succ)
            simpa [bot4V, hfalse] using h1
          rw [AllMinusAllDeg.degreeOf_X_of_ne hne, mul_zero]
        · rw [degreeOf_zero, mul_zero]
      rw [hR, degreeOf_mul_eq hd_irr.ne_zero hR_ne] at hdeg_low
      exact Nat.eq_zero_of_add_eq_zero_right hdeg_low
  -- `d.degreeOf M = 0` for all `M` ⇒ `d = C (d.coeff 0)` is a unit, contradicting `Irreducible d`!
  have hd_C : d = C (d.coeff 0) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [coeff_C, ite_eq_right (Ne.symm hm0)]
      by_contra hne
      have hsupp : m ∈ d.support := mem_support_iff.mpr hne
      obtain ⟨M, hM⟩ : ∃ M, m M ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      exact hM (coeff_deg_eq_zero_of_degreeOf_eq_zero (hdeg0 M) hsupp)
  have hc0_ne : d.coeff 0 ≠ 0 := fun h0 ↦ hd_irr.ne_zero (by rw [hd_C, h0, map_zero])
  exact hd_irr.not_isUnit (by rw [hd_C]; exact (isUnit_iff_ne_zero.mpr hc0_ne).map C)

/-- If `Q i` (`i : Fin 5`) are homogeneous of degree `r` and `Q i * SForm D h1 j = Q j * SForm D h1 i`,
then `∃ κ : K, ∀ i, Q i = C κ * SForm D h1 i`! -/
theorem scalar_mul_of_SForm_cross_eq {g h1 : Vertex 4 → K} (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    {r : ℕ} {D : MvPolynomial (Vertex 4) K} (hD : D ≠ 0) (hD_hom : D.IsHomogeneous r)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    {Q : Fin 5 → MvPolynomial (Cube.InitialVertex 4) K}
    (hQ_hom : ∀ i, (Q i).IsHomogeneous r)
    (hcross : ∀ i j : Fin 5, Q i * SForm D h1 j = Q j * SForm D h1 i) :
    ∃ κ : K, ∀ i : Fin 5, Q i = C κ * SForm D h1 i := by
  classical
  -- First show `∃ i₀, SForm D h1 i₀ ≠ 0`:
  have hS_ex : ∃ i₀ : Fin 5, SForm D h1 i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hlow0 := embedLow_eq_sum_SForm hhb hM1 D 0
    have hsum0 : ∑ i ∈ Finset.univ.erase (0 : Fin 5), C (g (singV (ell 0 i))) * SForm D h1 i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero]
    rw [hsum0, mul_zero] at hlow0
    exact embedLow_ne_zero hD htop 0 hlow0
  obtain ⟨i₀, hSi₀_ne⟩ := hS_ex
  -- Show `SForm D h1 i₀ ∣ Q i₀` via UFD factorization!
  have hdvd_i0 : SForm D h1 i₀ ∣ Q i₀ := by
    by_cases hQ0 : Q i₀ = 0
    · rw [hQ0]; exact dvd_zero _
    · -- Every prime `p` dividing `S_i0` to power `k` divides `Q_i0` to power `k`!
      rw [← (UniqueFactorizationMonoid.factors_prod hSi₀_ne).dvd_iff_dvd_left]
      suffices hpow : ∀ (s : Multiset (MvPolynomial (Cube.InitialVertex 4) K)),
          (∀ p ∈ s, Irreducible p) →
          s.prod ∣ SForm D h1 i₀ → s.prod ∣ Q i₀ from
        hpow _ (fun p hp ↦ UniqueFactorizationMonoid.irreducible_of_factor p hp)
          (UniqueFactorizationMonoid.factors_prod hSi₀_ne).dvd
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _ _; simp
      | cons p t ih =>
        intro hirr hpt_dvd
        rw [Multiset.prod_cons] at hpt_dvd ⊢
        have hp_irr : Irreducible p := hirr p (Multiset.mem_cons_self p t)
        have ht_dvd_S : t.prod ∣ SForm D h1 i₀ := dvd_trans (dvd_mul_left _ _) hpt_dvd
        have ht_dvd_Q : t.prod ∣ Q i₀ := ih (fun q hq ↦ hirr q (Multiset.mem_cons_of_mem hq)) ht_dvd_S
        obtain ⟨R, hR⟩ := ht_dvd_Q
        obtain ⟨W, hW⟩ := hpt_dvd
        -- Pick `j` such that `¬ (p ∣ SForm D h1 j)` (by `not_dvd_all_SForm`!)
        have hex_j : ∃ j : Fin 5, ¬ (p ∣ SForm D h1 j) := by
          by_contra hall; push Not at hall
          exact not_dvd_all_SForm hhb hM1 hD hbot htop hp_irr hall
        obtain ⟨j, hnj⟩ := hex_j
        have hcr := hcross i₀ j
        rw [hR, hW] at hcr
        have ht_ne : t.prod ≠ 0 := by intro h0; rw [h0, mul_zero, zero_mul] at hW; exact hSi₀_ne hW
        have hcancel : R * SForm D h1 j = Q j * (p * W) := by
          apply mul_left_cancel₀ ht_ne
          calc t.prod * (R * SForm D h1 j) = (t.prod * R) * SForm D h1 j := by ring
            _ = Q j * (p * t.prod * W) := hcr
            _ = t.prod * (Q j * (p * W)) := by ring
        have hp_dvd_mul : p ∣ R * SForm D h1 j := ⟨Q j * W, by rw [hcancel]; ring⟩
        have hp_dvd_R : p ∣ R := (hp_irr.prime.dvd_or_dvd hp_dvd_mul).resolve_right hnj
        obtain ⟨R', rfl⟩ := hp_dvd_R
        exact ⟨R', by rw [hR]; ring⟩
  obtain ⟨R, hR⟩ := hdvd_i0
  -- Since `Q i₀` and `SForm D h1 i₀` are both homogeneous of degree `r`, `R = C (R.coeff 0)`!
  have hR_hom0 : R.IsHomogeneous 0 := by
    have hS_hom := SForm_isHomogeneous hD_hom h1 i₀
    -- Every monomial `m ∈ R.support` has total degree `0` (otherwise max-deg monomial of `R` × max-deg of `S` has degree > `r`!)
    intro m hm
    by_contra hne0
    have hdeg_pos : 0 < m.sum (fun _ e ↦ e) := by
      have : m.sum (fun _ e ↦ e) ≠ 0 := by
        intro h0; apply hne0; simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h0
      omega
    -- Take a monomial `m_max ∈ R.support` of MAXIMUM total degree `d_max ≥ 1`!
    have hR_ne : R ≠ 0 := fun h0 ↦ hm (by rw [h0, coeff_zero_at])
    let dmax := R.totalDegree
    have hdmax_pos : 0 < dmax := by
      have hle : m.sum (fun _ e ↦ e) ≤ dmax := Finset.le_sup (f := fun t : Cube.InitialVertex 4 →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hm)
      omega
    -- `homogPartBT dmax R ≠ 0` and `(homogPartBT dmax R) * SForm D h1 i₀ = homogPartBT (dmax + r) (Q i₀) = 0`!
    have hRmax_ne : homogPartBT dmax R ≠ 0 := by
      obtain ⟨m1, hm1, hm1_deg⟩ : ∃ m1 ∈ R.support, dmax = m1.sum (fun _ e ↦ e) := by
        have hne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR_ne
        exact Finset.exists_mem_eq_sup R.support hne (fun t ↦ t.sum fun _ e ↦ e)
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff m1) h0
      rw [coeff_homogPartBT, ite_eq_left hm1_deg.symm, coeff_zero_at] at hc
      exact mem_support_iff.mp hm1 hc
    have hmul_ne : homogPartBT dmax R * SForm D h1 i₀ ≠ 0 := mul_ne_zero hRmax_ne hSi₀_ne
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
    have hμ_deg : μ.sum (fun _ e ↦ e) = dmax + r := by
      have hhom := (homogPartBT_isHomogeneous dmax R).mul hS_hom
      have := hhom (mem_support_iff.mp hμ)
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
    -- Show `(SForm D h1 i₀ * R).coeff μ = (homogPartBT dmax R * SForm D h1 i₀).coeff μ ≠ 0`!
    have hcoeff_eq : (SForm D h1 i₀ * R).coeff μ = (SForm D h1 i₀ * homogPartBT dmax R).coeff μ := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [coeff_homogPartBT]
      by_cases ha : (SForm D h1 i₀).coeff ab.1 = 0
      · simp [ha]
      · have ha_deg : ab.1.sum (fun _ e ↦ e) = r := by
          have := hS_hom ha; simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
        have hab_sum : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = dmax + r := by
          rw [← hμ_deg, ← Finset.mem_antidiagonal.mp hab,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hb_deg : ab.2.sum (fun _ e ↦ e) = dmax := by omega
        rw [ite_eq_left hb_deg]
    rw [mul_comm, mem_support_iff, ← hcoeff_eq, ← hR] at hμ
    have hQ_deg : μ.sum (fun _ e ↦ e) = r := by
      have := hQ_hom i₀ hμ
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
    omega
  have hR_C : R = C (R.coeff 0) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [coeff_C, ite_eq_right (Ne.symm hm0)]
      by_contra hne
      have h0 := hR_hom0 hne
      have hsum0 : m.sum (fun _ e ↦ e) = 0 := by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h0
      apply hm0; ext v; apply Nat.eq_zero_of_le_zero
      rw [← hsum0, Finsupp.sum]
      by_cases hv : v ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
      · simp [Finsupp.notMem_support_iff.mp hv]
  refine ⟨R.coeff 0, fun i ↦ ?_⟩
  have hcr := hcross i i₀
  rw [hR, hR_C] at hcr
  have hfac : (Q i - C (R.coeff 0) * SForm D h1 i) * SForm D h1 i₀ = 0 := by linear_combination hcr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hSi₀_ne)

private theorem embedUp_ne_zero {g h1 : Vertex 4 → K} (_hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (hg_bot : g bot4V = 0) (hg_w2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg_w3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    {Dy : MvPolynomial (Vertex 4) K} (hDy_ne : Dy ≠ 0)
    (hbot_y : Dy.degreeOf bot4V = 0) (htop_y : Dy.degreeOf top4V = 0)
    (i : Fin 5) :
    embedUp g i Dy ≠ 0 := by
  classical
  intro hU0
  have hCB : zeroDiagMat (fun q ↦ h1 (lagW3 q) / h1 bot4V) * zeroDiagMat (fun k ↦ g (singV k)) = 1 :=
    sub_eq_zero.mp hM1 |>.symm
  have hBC : zeroDiagMat (fun k ↦ g (singV k)) * zeroDiagMat (fun q ↦ h1 (lagW3 q) / h1 bot4V) = 1 :=
    mul_eq_one_comm.mp hCB
  let ψ_v (M : Cube.InitialVertex 4) : MvPolynomial (Vertex 4) K :=
    if M.val i = true ∧ 2 ≤ weight M.val then X (Fin.removeNth i M.val)
    else ∑ m : Fin 5, if M = singInitK m then
      -∑ p : Fin 4,
        (if m = i.succAbove p then 0 else C (h1 (lagW3 (ell m (i.succAbove p))) / h1 bot4V) * X (lagW3 p))
      else 0
  have hψ_sing (m : Fin 5) :
      ψ_v (singInitK m) = -∑ p : Fin 4,
        if m = i.succAbove p then 0 else C (h1 (lagW3 (ell m (i.succAbove p))) / h1 bot4V) * X (lagW3 p) := by
    dsimp only [ψ_v]
    have hw1 : ∀ m' : Fin 5, weight (singInitK m').val = 1 := by decide
    have hm1 := hw1 m
    rw [ite_eq_right (by omega), Finset.sum_eq_single m]
    · rw [ite_eq_left rfl]
    · intro m' _ hm'm; rw [ite_eq_right (fun h ↦ hm'm (by
        have : ∀ a b : Fin 5, singInitK a = singInitK b → a = b := by decide
        exact (this m m' h).symm))]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hwt_ins : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hmiss_all : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
  have hins_val_all : ∀ (a' : Fin 5) (k' : Fin 4), (Fin.insertNth a' false (singV k') : Vertex 5) = (singInitK (a'.succAbove k')).val := by decide
  have hell_all : ∀ (a' : Fin 5) (k' : Fin 4), ell a' (a'.succAbove k') = k' := by decide
  have hsing_ne_top : ∀ k' : Fin 4, singV k' ≠ top4V := by decide
  have hψ_U (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
      eval₂ C ψ_v (UFormK g i v) = X v := by
    have hlt4 : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
      omega
    have hge1 : 1 ≤ weight v := by
      by_contra h0; push Not at h0
      have hw0 : weight v = 0 := by omega
      exact hvb ((weightFin5_eq_zero_iff v).mp (Fin.ext hw0))
    unfold UFormK
    by_cases hw3 : weight v = 3
    · have hlt' : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [hwt_ins i v, hw3]; omega
      have heq' : weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [hwt_ins i v, hw3]
      rw [dite_eq_right hlt', ite_eq_left heq']
      obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by
        have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
        exact this v hw3
      rw [hmiss_all i q]; unfold ZFormK
      rw [eval₂_neg, eval₂_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
      rw [dite_eq_right (not_not.mpr rfl), eval₂_zero, zero_add]
      have hsum_sing : ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          eval₂ C ψ_v (if hw : w ≠ top4V then C (g w) * X ⟨Fin.insertNth (i.succAbove q) false w, lower4_of_ne_top (i.succAbove q) hw⟩ else 0) =
          ∑ k : Fin 4, C (g (singV k)) * ψ_v (singInitK ((i.succAbove q).succAbove k)) := by
        have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
            Finset.image singV Finset.univ ∪
            ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1) := by
          ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          revert w; decide
        have hdisj : Disjoint (Finset.image singV Finset.univ)
            (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1)) := by decide
        rw [hsplit, Finset.sum_union hdisj]
        have hrest0 : ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1),
            eval₂ C ψ_v (if hw : w ≠ top4V then C (g w) * X ⟨Fin.insertNth (i.succAbove q) false w, lower4_of_ne_top (i.succAbove q) hw⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
          have hw1 := (Finset.mem_filter.mp hw).2
          have hgw0 : g w = 0 := by
            have hltw : weight w < 4 := by
              have := Cube.CountingCompletion.weight_le w
              have hne4 : weight w ≠ 4 := fun h4 ↦ hwt ((weightFin5_eq_four_iff w).mp (Fin.ext h4))
              omega
            interval_cases hww : weight w
            · exact (weightFin5_eq_zero_iff w).mp (Fin.ext hww) ▸ hg_bot
            · exact absurd rfl hw1
            · exact hg_w2 w hww
            · obtain ⟨q', rfl⟩ : ∃ q' : Fin 4, w = lagW3 q' := by
                have : ∀ z : Vertex 4, weight z = 3 → ∃ q' : Fin 4, z = lagW3 q' := by decide
                exact this w hww
              exact hg_w3 q'
          rw [dite_eq_left hwt, hgw0, map_zero, zero_mul, eval₂_zero]
        rw [hrest0, add_zero]
        have hinj : Function.Injective singV := by decide
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkt : singV k ≠ top4V := hsing_ne_top k
        have hins : (⟨Fin.insertNth (i.succAbove q) false (singV k), lower4_of_ne_top (i.succAbove q) hkt⟩ : Cube.InitialVertex 4) =
            singInitK ((i.succAbove q).succAbove k) := Subtype.ext (hins_val_all (i.succAbove q) k)
        rw [dite_eq_left hkt, hins, eval₂_mul, eval₂_C, eval₂_X]
      rw [hsum_sing]
      simp_rw [hψ_sing, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single q]
      · have hdiag : ∑ k : Fin 4, C (g (singV k)) *
            (if (i.succAbove q).succAbove k = i.succAbove q then 0
             else C (h1 (lagW3 (ell ((i.succAbove q).succAbove k) (i.succAbove q))) / h1 bot4V) * X (lagW3 q)) =
            C ((zeroDiagMat (fun k ↦ g (singV k)) * zeroDiagMat (fun q' ↦ h1 (lagW3 q') / h1 bot4V)) (i.succAbove q) (i.succAbove q)) * X (lagW3 q) := by
          rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ (i.succAbove q)]
          simp only [zeroDiagMat, ite_true, zero_mul, zero_add, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hne : (i.succAbove q).succAbove k ≠ i.succAbove q := Fin.succAbove_ne (i.succAbove q) k
          rw [ite_eq_right hne, ite_eq_right hne.symm, ite_eq_right hne, hell_all (i.succAbove q) k, map_mul, mul_assoc]
        rw [hdiag, hBC, Matrix.one_apply_eq, map_one, one_mul]
      · intro p _ hpq
        have hoff : ∑ k : Fin 4, C (g (singV k)) *
            (if (i.succAbove q).succAbove k = i.succAbove p then 0
             else C (h1 (lagW3 (ell ((i.succAbove q).succAbove k) (i.succAbove p))) / h1 bot4V) * X (lagW3 p)) =
            C ((zeroDiagMat (fun k ↦ g (singV k)) * zeroDiagMat (fun q' ↦ h1 (lagW3 q') / h1 bot4V)) (i.succAbove q) (i.succAbove p)) * X (lagW3 p) := by
          rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ (i.succAbove q)]
          simp only [zeroDiagMat, ite_true, zero_mul, zero_add, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hne : (i.succAbove q).succAbove k ≠ i.succAbove q := Fin.succAbove_ne (i.succAbove q) k
          rw [ite_eq_right hne.symm, hell_all (i.succAbove q) k]
          by_cases hkp : (i.succAbove q).succAbove k = i.succAbove p
          · simp [hkp]
          · rw [ite_eq_right hkp, ite_eq_right hkp, map_mul, mul_assoc]
        rw [hoff, hBC, Matrix.one_apply_ne (fun h ↦ hpq (Fin.succAbove_right_injective h).symm), map_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    · have hlt' : weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [hwt_ins i v]; omega
      rw [dite_eq_left hlt', eval₂_X]
      dsimp only [ψ_v]
      rw [ite_eq_left ⟨Fin.insertNth_apply_same _ _ _, by rw [hwt_ins i v]; omega⟩, Fin.removeNth_insertNth]
  have hcomp := congrArg (eval₂ C ψ_v) hU0
  rw [eval₂_zero] at hcomp
  have hrec : eval₂ C ψ_v (embedUp g i Dy) = Dy := by
    unfold embedUp
    rw [Dy.as_sum, eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval₂_monomial, eval₂_mul, eval₂_C]
    have hprod : eval₂ C ψ_v (s.prod fun v e ↦ (if v ≠ top4V then UFormK g i v else 0) ^ e) =
        s.prod fun v e ↦ (X v : MvPolynomial (Vertex 4) K) ^ e := by
      rw [Finsupp.prod, eval₂_prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvb : v ≠ bot4V := fun h ↦ by
        subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero hbot_y hs; omega)
      have hvt : v ≠ top4V := fun h ↦ by
        subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_y hs; omega)
      rw [ite_eq_left hvt, eval₂_pow, hψ_U v hvb hvt]
    rw [hprod, ← monomial_eq]
  rw [hrec] at hcomp
  exact hDy_ne hcomp

private theorem degreeOf_embedUp_eq_zero {g : Vertex 4 → K}
    (hg_bot : g bot4V = 0) (hg_w2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg_w3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    (Dy : MvPolynomial (Vertex 4) K) (i : Fin 5)
    (M : Cube.InitialVertex 4) (hMi : M.val i = false) (hMw : 2 ≤ weight M.val) :
    (embedUp g i Dy).degreeOf M = 0 := by
  unfold embedUp
  rw [Dy.as_sum, eval₂_sum]
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le M _ _).trans (Finset.sup_le fun s _ ↦ ?_))
  rw [eval₂_monomial]
  refine (degreeOf_mul_le M _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le M _ _).trans_eq (sum_eq_zero_of_le_zero fun v _ ↦ ?_)
  refine (degreeOf_pow_le M _ _).trans ?_
  split_ifs with hvt
  · suffices h0 : (UFormK g i v).degreeOf M = 0 by rw [h0, mul_zero]
    unfold UFormK
    split_ifs with hlt heq
    · have hne : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) ≠ M := fun h ↦ by
        have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val i) h
        simp [hMi] at this
      exact AllMinusAllDeg.degreeOf_X_of_ne hne
    · unfold ZFormK
      rw [degreeOf_neg]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le M _ _).trans (Finset.sup_le fun w _ ↦ ?_))
      split_ifs with hwt
      · by_cases hgw : g w = 0
        · rw [hgw, map_zero, zero_mul, degreeOf_zero]
        · have hw1 : weight w = 1 := by
            have hlt4 : weight w < 4 := by
              have hle := Cube.CountingCompletion.weight_le w
              have hne4 : weight w ≠ 4 := fun h4 ↦ hwt ((weightFin5_eq_four_iff w).mp (Fin.ext h4))
              omega
            interval_cases hw' : weight w
            · exact absurd ((weightFin5_eq_zero_iff w).mp (Fin.ext hw') ▸ hg_bot) hgw
            · rfl
            · exact absurd (hg_w2 w hw') hgw
            · obtain ⟨q, rfl⟩ : ∃ q : Fin 4, w = lagW3 q := by
                have : ∀ z : Vertex 4, weight z = 3 → ∃ q : Fin 4, z = lagW3 q := by decide
                exact this w hw'
              exact absurd (hg_w3 q) hgw
          have hne : (⟨Fin.insertNth (missCoord (Fin.insertNth i true v)) false w,
              lower4_of_ne_top _ hwt⟩ : Cube.InitialVertex 4) ≠ M := fun h ↦ by
            have hwf : ∀ (j' : Fin 5) (w' : Vertex 4), weight (Fin.insertNth j' false w' : Vertex 5) = weight w' := by decide
            have h1 := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) h
            rw [hwf, hw1] at h1; omega
          exact (degreeOf_mul_le M _ _).trans (by rw [degreeOf_C, AllMinusAllDeg.degreeOf_X_of_ne hne])
      · exact le_of_eq (degreeOf_zero M)
    · exact degreeOf_zero M
  · rw [degreeOf_zero, mul_zero]

/-- **10-Line Disjoint-Support Exclusion (`not_D_y_eq_C_mul_SForm`):**
when `Dx` and `Dy` share the EXACT SAME nonempty homogeneous degree-`r` support `Sr`,
`embedUp g i Dy = C κ * SForm Dx h1 i` (`∀ i : Fin 5`) is IMPOSSIBLE! -/
theorem not_D_y_eq_C_mul_SForm {g h1 : Vertex 4 → K} (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (hg_bot : g bot4V = 0) (hg_w2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg_w3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    {r : ℕ} (hr : 1 ≤ r)
    {Dx Dy : MvPolynomial (Vertex 4) K} (hDx_hom : Dx.IsHomogeneous r)
    (hSr_ne : Dx.support.Nonempty) (hsupp_eq : Dx.support = Dy.support)
    (hbot_x : Dx.degreeOf bot4V = 0) (htop_x : Dx.degreeOf top4V = 0)
    (hbot_y : Dy.degreeOf bot4V = 0) (htop_y : Dy.degreeOf top4V = 0)
    {κ : K} (heq : ∀ i : Fin 5, embedUp g i Dy = C κ * SForm Dx h1 i) :
    False := by
  classical
  obtain ⟨ha_ne, ζ, hζ, hp_eq, hr_eq⟩ := singletonBlock_eq_zero_cubeRoot_K hM1
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hζ1_ne : ζ + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination hζ - ζ * h0)
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hc_ne : h1 bot4V * (g (singV 0))⁻¹ ≠ 0 := mul_ne_zero hhb (inv_ne_zero ha_ne)
  have hh_lag (q : Fin 4) : h1 (lagW3 q) = (h1 bot4V * (g (singV 0))⁻¹) * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q := by
    have hmul : h1 (lagW3 q) = h1 bot4V * (h1 (lagW3 q) / h1 bot4V) := by field_simp [hhb]
    rw [hmul]
    fin_cases q <;> simp [hr_eq.1, hr_eq.2.1, hr_eq.2.2.1, hr_eq.2.2.2] <;> ring
  have hκ_ne : κ ≠ 0 := by
    intro h0
    have hU0 := heq 0; rw [h0, map_zero, zero_mul] at hU0
    have hDy_ne : Dy ≠ 0 := MvPolynomial.support_nonempty.mp (hsupp_eq ▸ hSr_ne)
    exact embedUp_ne_zero hhb hM1 hg_bot hg_w2 hg_w3 hDy_ne hbot_y htop_y 0 hU0
  -- Step 1: For every `i`, `embedUp g i Dy` has degree 0 in EVERY `M` with `M.val i = false ∧ 2 ≤ weight M.val`!
  have hdeg_up_zero := degreeOf_embedUp_eq_zero hg_bot hg_w2 hg_w3 Dy
  -- Step 2: Therefore `SForm Dx h1 i` has coeff 0 on EVERY monomial `N` containing ANY `M₀` with `M₀.val i = false ∧ 2 ≤ weight M₀.val`!
  have hS_zero_forb (i : Fin 5) (N : Cube.InitialVertex 4 →₀ ℕ) (M₀ : Cube.InitialVertex 4)
      (hM₀_in : M₀ ∈ N.support) (hM₀i : M₀.val i = false) (hM₀w : 2 ≤ weight M₀.val) :
      (SForm Dx h1 i).coeff N = 0 := by
    have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff N) (heq i)
    rw [coeff_C_mul] at h0
    have hup0 : (embedUp g i Dy).coeff N = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hM₀_in (coeff_deg_eq_zero_of_degreeOf_eq_zero (hdeg_up_zero i M₀ hM₀i hM₀w) (mem_support_iff.mpr hne))
    rw [hup0] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hκ_ne
  -- Step 3: Using the 2×2 and 3×3 invertible principal minors of `Cmat`, EVERY `μ ∈ Dx.support` has pure weight-1 support!
  have hDx_wt1 (μ : Vertex 4 →₀ ℕ) (hμ : μ ∈ Dx.support) (v₀ : Vertex 4) (hv₀ : v₀ ∈ μ.support) :
      weight v₀ = 1 := by
    have hv₀_bot : v₀ ≠ bot4V := fun h ↦ by
      subst h; exact absurd (Finsupp.mem_support_iff.mp hv₀) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero hbot_x hμ; omega)
    have hv₀_top : v₀ ≠ top4V := fun h ↦ by
      subst h; exact absurd (Finsupp.mem_support_iff.mp hv₀) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hμ; omega)
    have hv₀_lt4 : weight v₀ < 4 := by
      have hle := Cube.CountingCompletion.weight_le v₀
      have hne4 : weight v₀ ≠ 4 := fun h4 ↦ hv₀_top ((weightFin5_eq_four_iff v₀).mp (Fin.ext h4))
      omega
    have hv₀_ge1 : 1 ≤ weight v₀ := by
      by_contra h0; push Not at h0
      have hw0 : weight v₀ = 0 := by omega
      exact hv₀_bot ((weightFin5_eq_zero_iff v₀).mp (Fin.ext hw0))
    by_contra hne1
    have hv₀_ge2 : 2 ≤ weight v₀ := by omega
    -- Embed `μ` on face `j = 0`: `M₀ := insertNth 0 false v₀` has `weight M₀ = weight v₀ ∈ {2, 3}`!
    let inj0 : Vertex 4 → Cube.InitialVertex 4 := fun v ↦
      if hv : v ≠ top4V then ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv⟩ else singInitK 0
    let N : Cube.InitialVertex 4 →₀ ℕ := μ.mapDomain inj0
    let M₀ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false v₀, lower4_of_ne_top 0 hv₀_top⟩
    have hM₀_in : M₀ ∈ N.support := by
      rw [Finsupp.mem_support_iff]; dsimp only [N]
      have hdom : μ.mapDomain inj0 M₀ = μ v₀ := by
        rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v₀]
        · simp [inj0, hv₀_top, M₀]
        · intro w hw hwv
          have hwt : w ≠ top4V := fun h ↦ by
            subst h; exact absurd (Finsupp.mem_support_iff.mp hw) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hμ; omega)
          rw [Finsupp.single_eq_of_ne]
          intro h1; apply hwv
          simp only [inj0, dite_eq_left hwt, M₀, Subtype.mk.injEq] at h1
          have := congrArg (Fin.removeNth 0) h1
          exact (by simpa using this : v₀ = w).symm
        · intro hm; exact absurd hv₀ hm
      rw [hdom]; exact Finsupp.mem_support_iff.mp hv₀
    have hM₀w : 2 ≤ weight M₀.val := by
      have : ∀ w : Vertex 4, weight (Fin.insertNth 0 false w : Vertex 5) = weight w := by decide
      dsimp only [M₀]; rw [this]; exact hv₀_ge2
    -- Let `val k := (embedLow k Dx).coeff N` (`k : Fin 5`). Notice `val 0 = Dx.coeff μ ≠ 0`!
    let val : Fin 5 → K := fun k ↦ (embedLow k Dx).coeff N
    have hval_zero_of_true (k : Fin 5) (hk : M₀.val k = true) : val k = 0 := by
      by_contra hne
      have hdeg0 : (embedLow k Dx).degreeOf M₀ = 0 := by
        unfold embedLow; rw [Dx.as_sum, eval₂_sum]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le M₀ _ _).trans (Finset.sup_le fun s _ ↦ ?_))
        rw [eval₂_monomial]; refine (degreeOf_mul_le M₀ _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        refine (degreeOf_prod_le M₀ _ _).trans_eq (sum_eq_zero_of_le_zero fun v _ ↦ ?_)
        refine (degreeOf_pow_le M₀ _ _).trans ?_
        split_ifs with hv
        · have hne' : (⟨Fin.insertNth k false v, lower4_of_ne_top k hv⟩ : Cube.InitialVertex 4) ≠ M₀ := fun h ↦ by
            have := congrArg (fun X' : Cube.InitialVertex 4 ↦ X'.val k) h; simp [hk] at this
          rw [AllMinusAllDeg.degreeOf_X_of_ne hne', mul_zero]
        · rw [degreeOf_zero, mul_zero]
      exact Finsupp.mem_support_iff.mp hM₀_in (coeff_deg_eq_zero_of_degreeOf_eq_zero hdeg0 (mem_support_iff.mpr hne))
    -- For EVERY `i` with `M₀.val i = false`, `∑ k ≠ i, r(ell i k) * val k = 0`!
    have hrow_zero (i : Fin 5) (hi : M₀.val i = false) :
        ∑ k ∈ Finset.univ.erase i, (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i k) * val k = 0 := by
      have h0 := hS_zero_forb i N M₀ hM₀_in hi hM₀w
      unfold SForm at h0; rw [coeff_sum] at h0
      have hrew : ∑ q : Fin 4, (C (h1 (lagW3 q)) * embedLow (i.succAbove q) Dx).coeff N =
          (h1 bot4V * (g (singV 0))⁻¹) *
            ∑ k ∈ Finset.univ.erase i, (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i k) * val k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun q _ ↦ i.succAbove q)
          (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩)
          (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
          (fun k hk ↦ ⟨ell i k, Finset.mem_univ _, by
            have hki := Finset.ne_of_mem_erase hk
            have : ∀ (i' k' : Fin 5), k' ≠ i' → i'.succAbove (ell i' k') = k' := by decide
            exact this i k hki⟩)
          (fun q _ ↦ by
            have : ∀ (i' : Fin 5) (q' : Fin 4), ell i' (i'.succAbove q') = q' := by decide
            rw [coeff_C_mul, hh_lag q, this i q]; dsimp only [val]; ring)
      rw [hrew] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    -- Show `val 0 = 0` by checking all possible bit patterns of `v₀` (weight 2 or 3 → 2 or 3 false bits in `M₀`, including `0`)!
    have hval0_zero : val 0 = 0 := by
      have hM0_0 : M₀.val 0 = false := by simp [M₀]
      -- Case-split on the exact 10 vertices `v₀` of weight 2 or 3!
      have hv₀_cases : v₀ = pairV 0 1 ∨ v₀ = pairV 0 2 ∨ v₀ = pairV 0 3 ∨
          v₀ = pairV 1 2 ∨ v₀ = pairV 1 3 ∨ v₀ = pairV 2 3 ∨
          v₀ = lagW3 0 ∨ v₀ = lagW3 1 ∨ v₀ = lagW3 2 ∨ v₀ = lagW3 3 := by
        have : ∀ w : Vertex 4, weight w = 2 ∨ weight w = 3 →
            w = pairV 0 1 ∨ w = pairV 0 2 ∨ w = pairV 0 3 ∨
            w = pairV 1 2 ∨ w = pairV 1 3 ∨ w = pairV 2 3 ∨
            w = lagW3 0 ∨ w = lagW3 1 ∨ w = lagW3 2 ∨ w = lagW3 3 := by decide
        exact this v₀ (by omega)
      -- Helper for a 2-false-bit subset `{0, a}` (`a ≠ 0`):
      have hkill2 (a : Fin 5) (ha0 : a ≠ 0) (hf_a : (Fin.insertNth 0 false v₀ : Vertex 5) a = false)
          (ht_oth : ∀ k : Fin 5, k ≠ 0 → k ≠ a → (Fin.insertNth 0 false v₀ : Vertex 5) k = true) : val 0 = 0 := by
        have hr := hrow_zero a hf_a
        rw [Finset.sum_eq_single 0] at hr
        · have hr_ne : (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell a 0) ≠ 0 := by
            generalize ell a 0 = q; fin_cases q <;> simp [one_ne_zero, hζ_ne, pow_ne_zero 2 hζ_ne]
          exact (mul_eq_zero.mp hr).resolve_left hr_ne
        · intro k hk hk0
          rw [hval_zero_of_true k (ht_oth k hk0 (Finset.ne_of_mem_erase hk)), mul_zero]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨ha0.symm, Finset.mem_univ 0⟩) hm
      -- Helper for a 3-false-bit subset `{0, a, b}` (`0 < a < b`):
      have hkill3 (a b : Fin 5) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
          (hf_a : (Fin.insertNth 0 false v₀ : Vertex 5) a = false)
          (hf_b : (Fin.insertNth 0 false v₀ : Vertex 5) b = false)
          (ht_oth : ∀ k : Fin 5, k ≠ 0 → k ≠ a → k ≠ b → (Fin.insertNth 0 false v₀ : Vertex 5) k = true) : val 0 = 0 := by
        have h0 := hrow_zero 0 hM0_0
        have ha := hrow_zero a hf_a
        have hb := hrow_zero b hf_b
        have hsum_3 (x' y' z' : Fin 5) (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z')
            (hoth : ∀ k : Fin 5, k ≠ x' → k ≠ y' → k ≠ z' → val k = 0)
            (hr : ∑ k ∈ Finset.univ.erase x', (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell x' k) * val k = 0) :
            (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell x' y') * val y' +
            (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell x' z') * val z' = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y'⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z'⟩⟩)] at hr
          have hrest0 : ∑ k ∈ (Finset.univ.erase x').erase y' |>.erase z',
              (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell x' k) * val k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [hoth k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk), mul_zero]
          rw [hrest0, add_zero] at hr; exact hr
        have e0 := hsum_3 0 a b ha0.symm hb0.symm hab (fun k h1 h2 h3 ↦ hval_zero_of_true k (ht_oth k h1 h2 h3)) h0
        have ea := hsum_3 a 0 b ha0 hab hb0.symm (fun k h1 h2 h3 ↦ hval_zero_of_true k (ht_oth k h2 h1 h3)) ha
        have eb := hsum_3 b 0 a hb0 hab.symm ha0.symm (fun k h1 h2 h3 ↦ hval_zero_of_true k (ht_oth k h2 h3 h1)) hb
        -- Determinant of `[[0, c0a, c0b], [ca0, 0, cab], [cb0, cba, 0]]` is `c0a * cab * cb0 + c0b * ca0 * cba`!
        let c (i' j' : Fin 5) : K := (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i' j')
        have hdet_eq' : (c 0 a * c a b * c b 0 + c 0 b * c a 0 * c b a) * val 0 = 0 := by
          linear_combination (c 0 b * c b a) * ea + (c 0 a * c a b) * eb - (c a b * c b a) * e0
        have hdet_ne : c 0 a * c a b * c b 0 + c 0 b * c a 0 * c b a ≠ 0 := by
          fin_cases a <;> fin_cases b <;>
            (try exact absurd rfl ha0) <;> (try exact absurd rfl hb0) <;> (try exact absurd rfl hab) <;>
            (dsimp only [c];
             simp only [Fin.mk_one, Fin.reduceFinMk,
               show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
               show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
               show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
               show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
               show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2];
             intro hdet0
             first
               | exact one_ne_zero (by linear_combination -hdet0)
               | exact one_ne_zero (by linear_combination hζ - hdet0)
               | exact hζ_ne (by linear_combination -hdet0)
               | exact hζ1_ne (by linear_combination hdet0)
               | exact hζ1_ne (by linear_combination hdet0 + hζ))
        exact (mul_eq_zero.mp hdet_eq').resolve_left hdet_ne
      rcases hv₀_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hkill3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkill2 1 (by decide) (by decide) (by decide)
      · exact hkill2 2 (by decide) (by decide) (by decide)
      · exact hkill2 3 (by decide) (by decide) (by decide)
      · exact hkill2 4 (by decide) (by decide) (by decide)
    -- Contradict `val 0 = Dx.coeff μ ≠ 0`!
    have hval0_eq : val 0 = Dx.coeff μ := by
      dsimp only [val, embedLow]
      conv_lhs => rw [Dx.as_sum, eval₂_sum, coeff_sum]
      rw [Finset.sum_eq_single μ]
      · rw [eval₂_monomial]
        have hsub : ∀ v ∈ μ.support, v ≠ top4V := fun v hv h ↦ by
          subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hμ; omega)
        have hpr : (μ.prod fun v e ↦ (if hv : v ≠ top4V then X ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ e) =
            monomial N 1 := by
          rw [Finsupp.prod]; dsimp only [N]; rw [Finsupp.mapDomain, Finsupp.sum]
          have hpm : ∀ (t : Finset (Vertex 4)), (∀ v ∈ t, v ≠ top4V) →
              (∏ v ∈ t, (if hv : v ≠ top4V then X ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ μ v) =
              monomial (∑ v ∈ t, Finsupp.single (inj0 v) (μ v)) 1 := by
            intro t; induction t using Finset.induction_on with
            | empty => intro _; simp [MvPolynomial.monomial_zero']
            | insert a s ha ih =>
              intro hne
              rw [Finset.prod_insert ha, Finset.sum_insert ha,
                ih (fun v hv ↦ hne v (Finset.mem_insert_of_mem hv)),
                dite_eq_left (hne a (Finset.mem_insert_self a s)),
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              simp [inj0, hne a (Finset.mem_insert_self a s)]
          exact hpm μ.support hsub
        rw [hpr, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
      · intro s hs hsm
        rw [eval₂_monomial]
        have hsub : ∀ v ∈ s.support, v ≠ top4V := fun v hv h ↦ by
          subst h; exact absurd (Finsupp.mem_support_iff.mp hv) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hs; omega)
        have hpr : (s.prod fun v e ↦ (if hv : v ≠ top4V then X ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ e) =
            monomial (s.mapDomain inj0) 1 := by
          rw [Finsupp.prod, Finsupp.mapDomain, Finsupp.sum]
          have hpm : ∀ (t : Finset (Vertex 4)), (∀ v ∈ t, v ≠ top4V) →
              (∏ v ∈ t, (if hv : v ≠ top4V then X ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv⟩ else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ s v) =
              monomial (∑ v ∈ t, Finsupp.single (inj0 v) (s v)) 1 := by
            intro t; induction t using Finset.induction_on with
            | empty => intro _; simp [MvPolynomial.monomial_zero']
            | insert a t' ha ih =>
              intro hne
              rw [Finset.prod_insert ha, Finset.sum_insert ha,
                ih (fun v hv ↦ hne v (Finset.mem_insert_of_mem hv)),
                dite_eq_left (hne a (Finset.mem_insert_self a t')),
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              simp [inj0, hne a (Finset.mem_insert_self a t')]
          exact hpm s.support hsub
        rw [hpr, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
        intro heq; apply hsm; ext v
        by_cases hvt : v = top4V
        · subst hvt; rw [coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hs, coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hμ]
        · have h1 := congrFun (congrArg DFunLike.coe heq) (inj0 v)
          have hdom (t : Vertex 4 →₀ ℕ) (ht : ∀ w ∈ t.support, w ≠ top4V) :
              t.mapDomain inj0 (inj0 v) = t v := by
            rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
            by_cases hvm : v ∈ t.support
            · rw [Finset.sum_eq_single v]
              · simp
              · intro w hw hwv; rw [Finsupp.single_eq_of_ne]
                intro hinj; apply hwv
                simp only [inj0, dite_eq_left (ht w hw), dite_eq_left hvt, Subtype.mk.injEq] at hinj
                have := congrArg (Fin.removeNth 0) hinj
                exact (by simpa using this : v = w).symm
              · intro hm; exact absurd hvm hm
            · rw [Finsupp.notMem_support_iff.mp hvm]
              refine Finset.sum_eq_zero fun w hw ↦ ?_; rw [Finsupp.single_eq_of_ne]
              intro hinj
              simp only [inj0, dite_eq_left (ht w hw), dite_eq_left hvt, Subtype.mk.injEq] at hinj
              have hwv : w = v := (by have := congrArg (Fin.removeNth 0) hinj; simpa using this : v = w).symm
              exact hvm (hwv ▸ hw)
          have hsubμ : ∀ w ∈ μ.support, w ≠ top4V := fun w hw h ↦ by
            subst h; exact absurd (Finsupp.mem_support_iff.mp hw) (by have := coeff_deg_eq_zero_of_degreeOf_eq_zero htop_x hμ; omega)
          rwa [hdom s hsub, hdom μ hsubμ] at h1
      · intro hm; exact absurd hμ hm
    rw [hval0_eq] at hval0_zero
    exact mem_support_iff.mp hμ hval0_zero
  -- Step 4: Since `Dx` is supported ONLY on weight-1 (`singV`), `SForm Dx h1 0` has degree 0 in EVERY weight-2 `X M`!
  -- Yet `Dy` has the SAME nonempty support `Sr` (pure weight-1 `singV`!), so `embedUp g 0 Dy` is a nonzero polynomial
  -- in `{X (insertNth 0 true (singV k)) : k : Fin 4}` (ALL weight-2 variables!), CONTRADICTION!
  obtain ⟨μ, hμ_x⟩ := hSr_ne
  have hμ_y : μ ∈ Dy.support := hsupp_eq ▸ hμ_x
  have hμ_ne0 : μ ≠ 0 := by
    intro h0; subst h0
    have hdeg := hDx_hom (mem_support_iff.mp hμ_x)
    have hsum0 : (0 : Vertex 4 →₀ ℕ).sum (fun _ e ↦ e) = r := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hdeg
    simp at hsum0; omega
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ ∈ μ.support := Finsupp.support_nonempty_iff.mpr hμ_ne0
  have hv₁_w1 : weight v₁ = 1 := hDx_wt1 μ hμ_x v₁ hv₁
  -- Since `SForm Dx h1 0` only uses weight-1 `X M`, `embedUp g 0 Dy = C κ * SForm Dx h1 0` has degree 0 in weight-2 `X M`!
  -- Contradiction: `Dy` has pure weight-1 support, so `embedUp g 0 Dy` maps `singV k ↦ X (insertNth 0 true (singV k))` (injective on wt-1)!
  let injUp : Vertex 4 → Cube.InitialVertex 4 := fun v ↦
    if hv : weight v = 1 then ⟨Fin.insertNth 0 true v, by
      have : ∀ w : Vertex 4, weight w = 1 → weight (Fin.insertNth 0 true w : Vertex 5) < 4 := by decide
      exact this v hv⟩ else singInitK 0
  let N_up : Cube.InitialVertex 4 →₀ ℕ := μ.mapDomain injUp
  have hM1_in : injUp v₁ ∈ N_up.support := by
    rw [Finsupp.mem_support_iff]; dsimp only [N_up]
    have hdom : μ.mapDomain injUp (injUp v₁) = μ v₁ := by
      rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v₁]
      · simp
      · intro w hw hwv; rw [Finsupp.single_eq_of_ne]
        intro h1; apply hwv
        simp only [injUp, dite_eq_left (hDx_wt1 μ hμ_x w hw), dite_eq_left hv₁_w1, Subtype.mk.injEq] at h1
        have := congrArg (Fin.removeNth 0) h1
        exact (by simpa using this : v₁ = w).symm
      · intro hm; exact absurd hv₁ hm
    rw [hdom]; exact Finsupp.mem_support_iff.mp hv₁
  have hM1_w2 : weight (injUp v₁).val = 2 := by
    simp only [injUp, dite_eq_left hv₁_w1]
    have : ∀ w : Vertex 4, weight w = 1 → weight (Fin.insertNth 0 true w : Vertex 5) = 2 := by decide
    exact this v₁ hv₁_w1
  -- `(SForm Dx h1 0).coeff N_up = 0` because every variable in `SForm Dx h1 0` has weight 1 (`≠ 2`)!
  have hS_Nup0 : (SForm Dx h1 0).coeff N_up = 0 := by
    have hdegS0 : (SForm Dx h1 0).degreeOf (injUp v₁) = 0 := by
      unfold SForm
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun q _ ↦ ?_))
      refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, zero_add]
      unfold embedLow; rw [Dx.as_sum, eval₂_sum]
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, zero_add, Finsupp.prod]
      refine (degreeOf_prod_le _ _ _).trans_eq (sum_eq_zero_of_le_zero fun v hv ↦ ?_)
      refine (degreeOf_pow_le _ _ _).trans ?_
      split_ifs with hvt
      · have hne : (⟨Fin.insertNth ((0 : Fin 5).succAbove q) false v, lower4_of_ne_top _ hvt⟩ : Cube.InitialVertex 4) ≠ injUp v₁ := fun h ↦ by
          have h1 := congrArg (fun X' : Cube.InitialVertex 4 ↦ weight X'.val) h
          have hwf : ∀ (j' : Fin 5) (w' : Vertex 4), weight (Fin.insertNth j' false w' : Vertex 5) = weight w' := by decide
          rw [hwf, hDx_wt1 s hs v hv, hM1_w2] at h1; omega
        rw [AllMinusAllDeg.degreeOf_X_of_ne hne, mul_zero]
      · rw [degreeOf_zero, mul_zero]
    by_contra hne
    exact Finsupp.mem_support_iff.mp hM1_in (coeff_deg_eq_zero_of_degreeOf_eq_zero hdegS0 (mem_support_iff.mpr hne))
  -- While `(embedUp g 0 Dy).coeff N_up = Dy.coeff μ ≠ 0`!
  have hUp_Nup : (embedUp g 0 Dy).coeff N_up = Dy.coeff μ := by
    unfold embedUp; conv_lhs => rw [Dy.as_sum, eval₂_sum, coeff_sum]
    have hpr_s (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dy.support) :
        eval₂ C (fun v ↦ if v ≠ top4V then UFormK g 0 v else 0) (monomial s (Dy.coeff s)) =
          monomial (s.mapDomain injUp) (Dy.coeff s) := by
      rw [eval₂_monomial, Finsupp.prod, Finsupp.mapDomain, Finsupp.sum]
      have hsw1 (v : Vertex 4) (hv : v ∈ s.support) : weight v = 1 := hDx_wt1 s (hsupp_eq.symm ▸ hs) v hv
      have hpm : ∀ (t : Finset (Vertex 4)), (∀ v ∈ t, weight v = 1) →
          (∏ v ∈ t, (if v ≠ top4V then UFormK g 0 v else (0 : MvPolynomial (Cube.InitialVertex 4) K)) ^ s v) =
          monomial (∑ v ∈ t, Finsupp.single (injUp v) (s v)) 1 := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; simp [MvPolynomial.monomial_zero']
        | insert a t' ha ih =>
          intro hw1'
          have haw1 := hw1' a (Finset.mem_insert_self a t')
          have hat : a ≠ top4V := fun h ↦ by
            rw [h] at haw1
            have ht4 : weight top4V = 4 := by decide
            rw [ht4] at haw1; omega
          have hlt4 : weight (Fin.insertNth 0 true a : Vertex 5) < 4 := by
            have : ∀ w : Vertex 4, weight w = 1 → weight (Fin.insertNth 0 true w : Vertex 5) < 4 := by decide
            exact this a haw1
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            ih (fun v hv ↦ hw1' v (Finset.mem_insert_of_mem hv)),
            ite_eq_left hat, show UFormK g 0 a = X (injUp a) from by
              unfold UFormK; rw [dite_eq_left hlt4]; simp [injUp, haw1],
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hpm s.support hsw1, MvPolynomial.C_mul_monomial, mul_one]
    rw [Finset.sum_eq_single μ]
    · rw [hpr_s μ hμ_y, coeff_monomial, ite_eq_left rfl]
    · intro s hs hsm
      rw [hpr_s s hs, coeff_monomial, ite_eq_right]
      intro heq'; apply hsm; ext v
      by_cases hw1 : weight v = 1
      · have h1 := congrFun (congrArg DFunLike.coe heq') (injUp v)
        have hdom (t : Vertex 4 →₀ ℕ) (ht : t ∈ Dy.support) : t.mapDomain injUp (injUp v) = t v := by
          rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
          by_cases hvm : v ∈ t.support
          · rw [Finset.sum_eq_single v]
            · simp
            · intro w hw hwv; rw [Finsupp.single_eq_of_ne]
              intro hinj; apply hwv
              simp only [injUp, dite_eq_left (hDx_wt1 t (hsupp_eq.symm ▸ ht) w hw), dite_eq_left hw1, Subtype.mk.injEq] at hinj
              have := congrArg (Fin.removeNth 0) hinj
              exact (by simpa using this : v = w).symm
            · intro hm; exact absurd hvm hm
          · rw [Finsupp.notMem_support_iff.mp hvm]
            refine Finset.sum_eq_zero fun w hw ↦ ?_; rw [Finsupp.single_eq_of_ne]
            intro hinj
            simp only [injUp, dite_eq_left (hDx_wt1 t (hsupp_eq.symm ▸ ht) w hw), dite_eq_left hw1, Subtype.mk.injEq] at hinj
            have hwv : w = v := (by have := congrArg (Fin.removeNth 0) hinj; simpa using this : v = w).symm
            exact hvm (hwv ▸ hw)
        rwa [hdom s hs, hdom μ hμ_y] at h1
      · have hs0 : s v = 0 := by
          by_contra hne; exact hw1 (hDx_wt1 s (hsupp_eq.symm ▸ hs) v (Finsupp.mem_support_iff.mpr hne))
        have hμ0 : μ v = 0 := by
          by_contra hne; exact hw1 (hDx_wt1 μ hμ_x v (Finsupp.mem_support_iff.mpr hne))
        rw [hs0, hμ0]
    · intro hm; exact absurd hμ_y hm
  have hc0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff N_up) (heq 0)
  rw [hUp_Nup, coeff_C_mul, hS_Nup0, mul_zero] at hc0
  exact mem_support_iff.mp hμ_y hc0

end SFormAlgebra


/-! ## 4. Unified `d = min (m_A + 1) m_B` Rank-0 Kill & Master World I Theorems -/

section Rank0Main

variable {K : Type*} [Field K]

/-- Symbolic `lowerCurveSer` over `R := MvPolynomial (Cube.InitialVertex 4) K` (`u_sym M = C (X M) * X`)! -/
private def symLowerSer {P : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    (j : Fin 5) (v : Vertex 4) : PowerSeries (MvPolynomial (Cube.InitialVertex 4) K) :=
  if hv : v ≠ top4V then
    PowerSeries.C (MvPolynomial.C (oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩)) +
    PowerSeries.C (MvPolynomial.X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) * PowerSeries.X
  else 0

private lemma coeff_zero_infUpSer [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) (c : K) (v : Vertex 4) :
    PowerSeries.coeff 0 (infUpSer P x u i c v) = oneStepProfY P x c v := by
  unfold infUpSer
  rw [oneStepProfY_eq_weightFin5_bt]
  dsimp only
  have hwt : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hle4 := Cube.CountingCompletion.weight_le v
  split_ifs with hlt heq
  · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5]
    dsimp only
    have hwlt3 : weight v < 3 := by have := hwt i v; omega
    interval_cases hw : weight v
    · rw [show (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 1 from Fin.ext (by simp [hwt, hw]),
        show weightFin5 v = 0 from Fin.ext (by dsimp [weightFin5]; exact hw)]; rfl
    · rw [show (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 2 from Fin.ext (by simp [hwt, hw]),
        show weightFin5 v = 1 from Fin.ext (by dsimp [weightFin5]; exact hw)]; rfl
    · rw [show (⟨weight (Fin.insertNth i true v : Vertex 5), by omega⟩ : Fin 5) = 3 from Fin.ext (by simp [hwt, hw]),
        show weightFin5 v = 2 from Fin.ext (by dsimp [weightFin5]; exact hw)]; rfl
  · rw [coeff_zero_infLowerZ hMA hΔ hα hu0]
    have hw3 : weight v = 3 := by have := hwt i v; omega
    rw [show weightFin5 v = 3 from Fin.ext (by dsimp [weightFin5]; exact hw3)]; rfl
  · rw [PowerSeries.coeff_zero_C]
    have hw4 : weight v = 4 := by have := hwt i v; omega
    rw [show weightFin5 v = 4 from Fin.ext (by dsimp [weightFin5]; exact hw4)]; rfl

private theorem rank0_symbolic_inf_polys [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K} {r : ℕ} (hr_ge2 : 2 ≤ r)
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hvan_x : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    (hvan_y : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)) = 0)
    (hL0_all : ∀ i : Fin 5,
      LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = 0)
    (hsing_y : ∀ v : Vertex 4, MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v P) = 0)
    {g_y : Vertex 4 → K} (hgy_bot : g_y bot4V = 0)
    (hgy_w2 : ∀ v : Vertex 4, weight v = 2 → g_y v = 0)
    (hgy_w3 : ∀ q : Fin 4, g_y (lagW3 q) = 0)
    (hHbot : ∀ v : Vertex 4, v ≠ top4V →
      MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v (pderiv bot4V P)) =
        MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) * g_y v)
    (hHy_formula : homogPartBT 2 (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)) = 0 →
      ∀ u w : Vertex 4, u ≠ top4V → w ≠ top4V → u ≠ bot4V → w ≠ bot4V →
        MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv u (pderiv w P)) =
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv u (pderiv top4V P)) * g_y w +
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv w (pderiv top4V P)) * g_y u) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    let x1 := shift4Val P x
    let c := x4Val P x1
    let Dx := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let Dy := homogPartBT r (shiftPolyBT (midProf (midTriple x1)) (botTopDisc P))
    ∃ (A_poly B_poly : Fin 5 → ℕ → MvPolynomial (Cube.InitialVertex 4) K),
      (∀ u₀ i n, MvPolynomial.eval u₀ (A_poly i n) =
        PowerSeries.coeff n (infUpASer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i)) ∧
      (∀ u₀ i n, MvPolynomial.eval u₀ (B_poly i n) =
        PowerSeries.coeff n (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i c)) ∧
      (∀ i, A_poly i 0 = 0) ∧
      (∀ i, A_poly i 1 = 0) ∧
      (∀ i, B_poly i 0 = 0) ∧
      (∀ i, B_poly i 1 = 0) ∧
      (∀ (i : Fin 5) (m : ℕ), 2 ≤ m → m ≤ r →
        (∀ k < m - 1, A_poly i k = 0) → (∀ k < m, B_poly i k = 0) →
        C (MvPolynomial.eval (midTriple x1) (allDegAlpha P)) *
          (B_poly i m - LambdaForm g_y i * A_poly i (m - 1)) =
          if m = r then embedUp g i Dy else 0) ∧
      (3 ≤ r → ∀ (u₀ : Cube.InitialVertex 4 → K) (s : K), s ≠ 0 → ∀ i : Fin 5,
        PowerSeries.coeff (r + 1) (genUpBSer P (xShift0 P x s) (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i c) =
          PowerSeries.coeff (r + 1) (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i c) -
            s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
              MvPolynomial.eval u₀ (LambdaForm g_y i * SForm Dx h1 i)) := by
  classical
  intro g h1 x1 c Dx Dy
  let y : Vertex 4 → K := splitProfX P x1
  let αx : K := MvPolynomial.eval (midTriple x) (allDegAlpha P)
  let αy : K := MvPolynomial.eval (midTriple x1) (allDegAlpha P)
  have hy_eq : oneStepProfY P x c = y := by
    funext v; dsimp only [y, x1, c]
    rw [oneStepProfY_eq_weightFin5_bt, splitProfX_eq_weightFin5]
    dsimp only; generalize weightFin5 v = k; fin_cases k <;> simp [shift4Val]
  have hbot_y : Dy.degreeOf bot4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).1)
  have htop_y : Dy.degreeOf top4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).2)
  let R := MvPolynomial (Cube.InitialVertex 4) K
  let uLin (u₀ : Cube.InitialVertex 4 → K) : Cube.InitialVertex 4 → PowerSeries K :=
    fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X
  have huLin0 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) :
      PowerSeries.coeff 0 (uLin u₀ M) = 0 := by simp [uLin]
  have huLin1 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) :
      PowerSeries.coeff 1 (uLin u₀ M) = u₀ M := by simp [uLin]
  let s₀ : K := MvPolynomial.eval x (allDegA P) / αx
  have hs₀ : s₀ ≠ 0 := div_ne_zero hA hα
  have hx_eq : xShift0 P x s₀ = x := by
    funext k; fin_cases k
    · simp only [xShift0, s₀, Fin.zero_eta, Function.update_self]
      rw [eval_allDegA_eq]; dsimp only [αx]; field_simp [hα]; ring
    · rfl
    · rfl
    · rfl
  have hwt5_top : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5 := by decide
  have hlt4_sing : ∀ (i' : Fin 5) (k' : Fin 4), weight (Fin.insertNth i' true (singV k') : Vertex 5) < 4 := by decide
  have hsing_ne_top : ∀ k' : Fin 4, singV k' ≠ top4V := by decide
  have hsing_ne_bot : ∀ k' : Fin 4, singV k' ≠ bot4V := by decide
  have hlag_ne_top : ∀ q' : Fin 4, lagW3 q' ≠ top4V := by decide
  have hlag_ne_bot : ∀ q' : Fin 4, lagW3 q' ≠ bot4V := by decide
  let c11_sym (j : Fin 5) : PowerSeries R :=
    eval₂ (PowerSeries.C.comp MvPolynomial.C) (symLowerSer (P := P) x j) (botTopC11 P)
  let c10_sym (j : Fin 5) : PowerSeries R :=
    eval₂ (PowerSeries.C.comp MvPolynomial.C) (symLowerSer (P := P) x j) (botTopC10 P)
  have hc11_sym_0 (j : Fin 5) : PowerSeries.constantCoeff (c11_sym j) = MvPolynomial.C αx := by
    dsimp only [c11_sym]
    have hmap : PowerSeries.constantCoeff (eval₂ (PowerSeries.C.comp MvPolynomial.C) (symLowerSer (P := P) x j) (botTopC11 P)) =
        eval₂ MvPolynomial.C (fun v ↦ PowerSeries.constantCoeff (symLowerSer (P := P) x j v)) (botTopC11 P) := by
      generalize botTopC11 P = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, ih]
    rw [hmap]
    have hconst : (fun v ↦ PowerSeries.constantCoeff (symLowerSer (P := P) x j v)) =
        fun v ↦ MvPolynomial.C (if hv : v ≠ top4V then oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) := by
      funext v; dsimp only [symLowerSer]; split_ifs with hv <;> simp
    rw [hconst]
    have hev : eval₂ (MvPolynomial.C : K →+* R) (fun v ↦ (MvPolynomial.C : K →+* R) (if hv : v ≠ top4V then oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0)) (botTopC11 P) =
        (MvPolynomial.C : K →+* R) (MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) (botTopC11 P)) := by
      generalize botTopC11 P = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
    rw [hev]; congr 1
    have hmid_sp : MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) (botTopC11 P) =
        MvPolynomial.eval (splitProfX P x) (botTopC11 P) := by
      refine eval₂_eq_of_eq_on_vars _ fun v hv ↦ ?_
      have hd := botTopC11_deg_bot_top hMA
      have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hd.2
      rw [dite_eq_left hvt, splitProfX_eq_weightFin5, oneStepBg5]
      dsimp only
      have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
      have hfin : (⟨weight (Fin.insertNth j false v : Vertex 5), by
          have := lower4_of_ne_top j hvt; omega⟩ : Fin 5) = weightFin5 v := Fin.ext (hwf j v)
      rw [hfin]
    rw [hmid_sp, eval_botTopC11_splitProfX hMA x]
  let z_sym (j : Fin 5) : PowerSeries R :=
    -c10_sym j * (((PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [hc11_sym_0 j]; exact (isUnit_iff_ne_zero.mpr hα).map MvPolynomial.C)).unit⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)
  let up_sym (i : Fin 5) (v : Vertex 4) : PowerSeries R :=
    if hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 then
      PowerSeries.C (MvPolynomial.C (oneStepBg5 P x ⟨Fin.insertNth i true v, hlt⟩)) +
      PowerSeries.C (MvPolynomial.X ⟨Fin.insertNth i true v, hlt⟩) * PowerSeries.X
    else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
      z_sym (missCoord (Fin.insertNth i true v))
    else
      PowerSeries.C (MvPolynomial.C c)
  let A_sym (i : Fin 5) : PowerSeries R :=
    eval₂ (PowerSeries.C.comp MvPolynomial.C) (up_sym i) (pderiv top4V P)
  let B_sym (i : Fin 5) : PowerSeries R :=
    eval₂ (PowerSeries.C.comp MvPolynomial.C) (up_sym i) P
  have hmap_eval₂ (u₀ : Cube.InitialVertex 4 → K) (f : Vertex 4 → PowerSeries R) (Q : MvPolynomial (Vertex 4) K) :
      PowerSeries.map (MvPolynomial.eval u₀) (eval₂ (PowerSeries.C.comp MvPolynomial.C) f Q) =
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.map (MvPolynomial.eval u₀) (f v)) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [PowerSeries.map_C]
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, ih]
  have hmap_z (u₀ : Cube.InitialVertex 4 → K) (j : Fin 5) :
      PowerSeries.map (MvPolynomial.eval u₀) (z_sym j) = infLowerZ P x (uLin u₀) j := by
    let φ : PowerSeries R →+* PowerSeries K := PowerSeries.map (MvPolynomial.eval u₀)
    have hlow_map (v : Vertex 4) :
        φ (symLowerSer (P := P) x j v) = lowerCurveSer P x (uLin u₀) j v := by
      dsimp only [symLowerSer, φ, uLin, lowerCurveSer]; split_ifs with hv
      · simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X]
        rw [MvPolynomial.eval_C, MvPolynomial.eval_X]
      · simp
    have h11 : φ (c11_sym j) = eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P) := by
      dsimp only [c11_sym, φ]; rw [hmap_eval₂]; congr 1; funext v; exact hlow_map v
    have h10 : φ (c10_sym j) = eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC10 P) := by
      dsimp only [c10_sym, φ]; rw [hmap_eval₂]; congr 1; funext v; exact hlow_map v
    have hmul : c11_sym j * z_sym j = -c10_sym j := by
      dsimp only [z_sym]
      set u11 : (PowerSeries R)ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [hc11_sym_0 j]; exact (isUnit_iff_ne_zero.mpr hα).map MvPolynomial.C)).unit
      have hu : (u11 : PowerSeries R) = c11_sym j := rfl
      calc c11_sym j * (-c10_sym j * ((u11⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))
          = -c10_sym j * ((u11 : PowerSeries R) * ((u11⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by rw [hu]; ring
        _ = -c10_sym j * 1 := by rw [Units.mul_inv]
        _ = -c10_sym j := mul_one _
    have hmul_K := congrArg φ hmul
    rw [map_mul, map_neg, h11, h10] at hmul_K
    have hc11_K_0 : PowerSeries.constantCoeff (eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P)) ≠ 0 := by
      rw [← h11, ← PowerSeries.coeff_zero_eq_constantCoeff]
      dsimp only [φ]; rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hc11_sym_0 j, eval_C]
      exact hα
    have hinv := PowerSeries.mul_inv_cancel _ hc11_K_0
    unfold infLowerZ
    calc φ (z_sym j)
        = (eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P))⁻¹ *
            (eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P) * φ (z_sym j)) := by
              rw [← mul_assoc, mul_comm _ (eval₂ _ _ _), hinv, one_mul]
      _ = (eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P))⁻¹ *
            (-eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC10 P)) := by rw [hmul_K]
      _ = -eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC10 P) *
            (eval₂ PowerSeries.C (lowerCurveSer P x (uLin u₀) j) (botTopC11 P))⁻¹ := by ring
  let A_poly (i : Fin 5) (n : ℕ) : R := PowerSeries.coeff n (A_sym i)
  let B_poly (i : Fin 5) (n : ℕ) : R := PowerSeries.coeff n (B_sym i)
  have hmap_up (u₀ : Cube.InitialVertex 4 → K) (i : Fin 5) (v : Vertex 4) :
      PowerSeries.map (MvPolynomial.eval u₀) (up_sym i v) = infUpSer P x (uLin u₀) i c v := by
    dsimp only [up_sym, infUpSer, uLin]
    split_ifs with hlt heq
    · simp [PowerSeries.map_C, PowerSeries.map_X]
    · exact hmap_z u₀ _
    · simp [PowerSeries.map_C]
  have hA_eval (u₀ : Cube.InitialVertex 4 → K) (i : Fin 5) (n : ℕ) :
      MvPolynomial.eval u₀ (A_poly i n) = PowerSeries.coeff n (infUpASer P x (uLin u₀) i) := by
    dsimp only [A_poly, A_sym]
    rw [← PowerSeries.coeff_map, hmap_eval₂]
    congr 1; unfold infUpASer
    refine eval₂_PS_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvt : v ≠ top4V := fun h ↦ by
      subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
    rw [hmap_up u₀ i v]
    unfold infUpSer
    have hwt : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
    have hle4 := Cube.CountingCompletion.weight_le v
    have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
    by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left hlt4, dite_eq_left hlt4]
    · have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by have := hwt i v; omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4]
  have hB_eval (u₀ : Cube.InitialVertex 4 → K) (i : Fin 5) (n : ℕ) :
      MvPolynomial.eval u₀ (B_poly i n) = PowerSeries.coeff n (infUpBSer P x (uLin u₀) i c) := by
    dsimp only [B_poly, B_sym]
    rw [← PowerSeries.coeff_map, hmap_eval₂]
    congr 1; unfold infUpBSer; congr 1; funext v; exact hmap_up u₀ i v
  have hA0 (i : Fin 5) : A_poly i 0 = 0 := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    rw [hA_eval u₀ i 0, map_zero, ← (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x one_ne_zero (huLin0 u₀) i).1 0 (by omega)]
    rw [genUpASer, coeff_zero_eval₂_PS_bt]
    have hA1' := (eval_allDegA_xShift0 P hα 1).symm ▸ mul_ne_zero hα one_ne_zero
    have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (genUpSer P (xShift0 P x 1) (uLin u₀) i 0 v)) = oneStepProfY P x 0 := by
      funext v
      rw [coeff_zero_genUpSer hMA hΔ (by rw [midTriple_xShift0]; exact hα) hA1' (huLin0 u₀) i 0 v,
        oneStepProfY_eq_weightFin5_bt, oneStepProfY_eq_weightFin5_bt]
      dsimp only
      have hmid1 : midTriple (xShift0 P x 1) = midTriple x := midTriple_xShift0 P x 1
      have hx4' : x4Val P (xShift0 P x 1) = x4Val P x := by unfold x4Val; rw [hmid1]
      rw [hx4']
      exact congrArg (fun t : Fin 3 → K ↦ ![t 0, t 1, t 2, x4Val P x, 0] (weightFin5 v)) hmid1
    rw [hg0_eq, eval_pderiv_top4V_oneStepProfY hMA]
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
  have hA1_p (i : Fin 5) : A_poly i 1 = 0 := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    rw [hA_eval u₀ i 1, map_zero,
      ← (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs₀ (huLin0 u₀) i).1 1 (by omega),
      hx_eq, coeff_one_genUpASer hMA hΔ hα hA (huLin0 u₀) i,
      show (fun M ↦ PowerSeries.coeff 1 (uLin u₀ M)) = u₀ from funext (huLin1 u₀), hL0_all i, map_zero]
  have hB0 (i : Fin 5) : B_poly i 0 = 0 := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    rw [hB_eval u₀ i 0, map_zero,
      ← (coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs₀ (huLin0 u₀) i).1 0 (by omega),
      hx_eq, genUpBSer, coeff_zero_eval₂_PS_bt]
    have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (genUpSer P x (uLin u₀) i c v)) = y := by
      funext v; rw [coeff_zero_genUpSer hMA hΔ hα hA (huLin0 u₀) i c v, hy_eq]
    rw [hg0_eq]; exact eval_splitProfX_eq_zero hMA hΔ hα1
  have hB1_p (i : Fin 5) : B_poly i 1 = 0 := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    rw [hB_eval u₀ i 1, map_zero,
      ← (coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs₀ (huLin0 u₀) i).1 1 (by omega),
      hx_eq, genUpBSer, coeff_one_eval₂_PS_w1]
    have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (genUpSer P x (uLin u₀) i c v)) = y := by
      funext v; rw [coeff_zero_genUpSer hMA hΔ hα hA (huLin0 u₀) i c v, hy_eq]
    rw [hg0_eq]; exact Finset.sum_eq_zero fun v _ ↦ by rw [hsing_y v, zero_mul]
  have hGI_at (i : Fin 5) (m : ℕ) (hm2 : 2 ≤ m) (hmr : m ≤ r)
      (hAlt : ∀ k < m - 1, A_poly i k = 0) (hBlt : ∀ k < m, B_poly i k = 0) :
      C αy * (B_poly i m - LambdaForm g_y i * A_poly i (m - 1)) =
        if m = r then embedUp g i Dy else 0 := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    let f := infUpSer P x (uLin u₀) i c
    have hf0 : (fun v ↦ PowerSeries.coeff 0 (f v)) = y :=
      funext fun v ↦ by rw [coeff_zero_infUpSer hMA hΔ hα (huLin0 u₀) i c v, hy_eq]
    have hcm : PowerSeries.coeff m (eval₂ PowerSeries.C f (botTopC11 P) * infUpBSer P x (uLin u₀) i c) =
        PowerSeries.coeff m (infUpASer P x (uLin u₀) i * eval₂ PowerSeries.C f (pderiv bot4V P) + eval₂ PowerSeries.C f (botTopDisc P)) := by
      have hg := congrArg (eval₂ PowerSeries.C f) (botTop_grand_identity hMA)
      simp only [eval₂_mul, eval₂_add] at hg
      have hA_c : eval₂ PowerSeries.C f (pderiv top4V P) = infUpASer P x (uLin u₀) i := by
        unfold infUpASer; refine eval₂_PS_eq_of_eq_on_vars fun v hv ↦ ?_
        have hvt : v ≠ top4V := fun h ↦ by
          subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        dsimp only [f, infUpSer]
        have hwt : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
        have hle4 := Cube.CountingCompletion.weight_le v
        have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
        by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
        · rw [dite_eq_left hlt4, dite_eq_left hlt4]
        · have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by have := hwt i v; omega
          rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4]
      rw [hA_c] at hg
      exact congrArg (PowerSeries.coeff m) hg
    rw [PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul] at hcm
    have hLHS : ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 (eval₂ PowerSeries.C f (botTopC11 P)) *
          PowerSeries.coeff p.2 (infUpBSer P x (uLin u₀) i c) =
        αy * MvPolynomial.eval u₀ (B_poly i m) := by
      rw [Finset.sum_eq_single (0, m)]
      · rw [hB_eval u₀ i m, coeff_zero_eval₂_PS_bt, hf0, eval_botTopC11_splitProfX hMA x1]
      · intro p hp hne
        have hp2_lt : p.2 < m := by
          have := Finset.mem_antidiagonal.mp hp
          by_contra hge; push Not at hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [← hB_eval u₀ i p.2, hBlt p.2 hp2_lt, map_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) hm
    have hRHS1 : ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 (infUpASer P x (uLin u₀) i) *
          PowerSeries.coeff p.2 (eval₂ PowerSeries.C f (pderiv bot4V P)) =
        MvPolynomial.eval u₀ (A_poly i (m - 1)) * (αy * MvPolynomial.eval u₀ (LambdaForm g_y i)) := by
      have hbot0 : PowerSeries.coeff 0 (eval₂ PowerSeries.C f (pderiv bot4V P)) = 0 := by
        rw [coeff_zero_eval₂_PS_bt, hf0]; exact hsing_y bot4V
      rw [Finset.sum_eq_single (m - 1, 1)]
      · rw [hA_eval u₀ i (m - 1)]; congr 1
        rw [coeff_one_eval₂_PS_w1, hf0]
        have htop1 : PowerSeries.coeff 1 (f top4V) = 0 := by
          dsimp only [f, infUpSer]
          have hwt5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := hwt5_top i
          rw [dite_eq_right (by omega), ite_eq_right (by omega), PowerSeries.coeff_C]; simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), htop1, mul_zero, zero_add]
        have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
            Finset.image singV Finset.univ ∪
            ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          revert v; decide
        have hdisj : Disjoint (Finset.image singV Finset.univ)
            (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1)) := by decide
        rw [hsplit, Finset.sum_union hdisj]
        have hrest0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1),
            MvPolynomial.eval y (pderiv v (pderiv bot4V P)) * PowerSeries.coeff 1 (f v) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hvt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
          have hw1 := (Finset.mem_filter.mp hv).2
          rw [hHbot v hvt]
          have hgy0 : g_y v = 0 := by
            have hlt4 : weight v < 4 := by
              have := Cube.CountingCompletion.weight_le v
              have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
              omega
            interval_cases hww : weight v
            · exact (weightFin5_eq_zero_iff v).mp (Fin.ext hww) ▸ hgy_bot
            · exact absurd rfl hw1
            · exact hgy_w2 v hww
            · obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by
                have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
                exact this v hww
              exact hgy_w3 q
          rw [hgy0, mul_zero, zero_mul]
        rw [hrest0, add_zero]
        have hinj : Function.Injective singV := by decide
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab), LambdaForm, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkt : singV k ≠ top4V := hsing_ne_top k
        rw [hHbot (singV k) hkt, map_mul, eval_C, eval_X]
        have hf1_k : PowerSeries.coeff 1 (f (singV k)) = u₀ ⟨Fin.insertNth i true (singV k), hlt4_sing i k⟩ := by
          dsimp only [f, infUpSer]
          have hlt4 : weight (Fin.insertNth i true (singV k) : Vertex 5) < 4 := hlt4_sing i k
          rw [dite_eq_left hlt4, map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add, huLin1]
        rw [hf1_k]; ring
      · intro p hp hne
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hbot0, mul_zero]
        · have hp1_lt : p.1 < m - 1 := by
            by_contra hge; push Not at hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [← hA_eval u₀ i p.1, hAlt p.1 hp1_lt, map_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
    have hRHS2 : PowerSeries.coeff m (eval₂ PowerSeries.C f (botTopDisc P)) =
        if m = r then MvPolynomial.eval u₀ (embedUp g i Dy) else 0 := by
      let f_mid : Vertex 4 → PowerSeries K := fun v ↦ if v ≠ bot4V ∧ v ≠ top4V then f v else 0
      have heq_d : eval₂ PowerSeries.C f (botTopDisc P) = eval₂ PowerSeries.C f_mid (botTopDisc P) := by
        refine eval₂_PS_eq_of_eq_on_vars fun v hv ↦ ?_
        have hd := botTopDisc_deg_bot_top hMA
        have hvb : v ≠ bot4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hd.1
        have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hd.2
        simp [f_mid, hvb, hvt]
      rw [heq_d]
      have hf_mid0 : (fun v ↦ PowerSeries.coeff 0 (f_mid v)) = midProf (midTriple x1) := by
        funext v; dsimp only [f_mid]; split_ifs with h
        · rw [congrFun hf0 v]; exact splitProfX_eq_midProf_of_ne P x1 h.1 h.2
        · rw [map_zero, midProf]
          rcases not_and_or.mp h with hvb | hvt
          · push Not at hvb; rw [hvb, show weightFin5 bot4V = 0 by decide]; rfl
          · push Not at hvt; rw [hvt, show weightFin5 top4V = 4 by decide]; rfl
      let δ_mid : Vertex 4 → PowerSeries K := fun v ↦ f_mid v - PowerSeries.C (midProf (midTriple x1) v)
      have hf_eq_add : f_mid = fun v ↦ PowerSeries.C (midProf (midTriple x1) v) + δ_mid v := by
        funext v; dsimp only [δ_mid]; ring
      have hδ0 : ∀ v : Vertex 4, PowerSeries.coeff 0 (δ_mid v) = 0 := fun v ↦ by
        dsimp only [δ_mid]; rw [map_sub, PowerSeries.coeff_zero_C, congrFun hf_mid0 v, sub_self]
      have hδ1 : (fun v ↦ PowerSeries.coeff 1 (δ_mid v)) = fun v ↦ PowerSeries.coeff 1 (f_mid v) := by
        funext v; dsimp only [δ_mid]; rw [map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
      rw [hf_eq_add, eval₂_PS_eq_shiftPolyBT]
      by_cases hmeq : m = r
      · subst hmeq
        rw [ite_eq_left rfl, (coeff_eval₂_PS_of_minOrder hvan_y hδ0).2, hδ1]
        unfold embedUp
        rw [MvPolynomial.eval_eval₂, show (MvPolynomial.eval u₀).comp C = RingHom.id K from by ext a; simp]
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
        have hvb : v ≠ bot4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hbot_y
        have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv htop_y
        dsimp only [f_mid]; rw [ite_eq_left ⟨hvb, hvt⟩, ite_eq_left hvt]
        dsimp only [f, infUpSer]
        have hwt : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
        have hle4 := Cube.CountingCompletion.weight_le v
        have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
        unfold UFormK
        by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
        · rw [dite_eq_left hlt4, dite_eq_left hlt4, map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add, huLin1, eval_X]
        · have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by have := hwt i v; omega
          rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4,
            ← (coeff_genLowerZ_xShift0_le_r hMA hα hvan_x hs₀ (huLin0 u₀) _).1 1 (by omega),
            hx_eq, coeff_one_genLowerZ hMA hΔ hα hA (huLin0 u₀) _,
            show (fun M ↦ PowerSeries.coeff 1 (uLin u₀ M)) = u₀ from funext (huLin1 u₀)]
      · rw [ite_eq_right hmeq]
        exact (coeff_eval₂_PS_of_minOrder hvan_y hδ0).1 m (lt_of_le_of_ne hmr hmeq)
    rw [hLHS, hRHS1, hRHS2] at hcm
    simp only [map_mul, eval_C, map_sub]
    split_ifs with hmeq
    · rw [ite_eq_left hmeq] at hcm; linear_combination hcm
    · rw [ite_eq_right hmeq] at hcm; simp only [map_zero]; linear_combination hcm
  have hB_r1_pole (hr3 : 3 ≤ r) (u₀ : Cube.InitialVertex 4 → K) (s : K) (hs : s ≠ 0) (i : Fin 5) :
      PowerSeries.coeff (r + 1) (genUpBSer P (xShift0 P x s) (uLin u₀) i c) =
        PowerSeries.coeff (r + 1) (infUpBSer P x (uLin u₀) i c) -
          s⁻¹ * (αx ^ 2)⁻¹ * MvPolynomial.eval u₀ (LambdaForm g_y i * SForm Dx h1 i) := by
    have hb := (coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) i).2
    rw [hb, map_mul, eval_SForm]
    congr 1; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only
    have hlow_eq : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (uLin u₀ ⟨Fin.insertNth (i.succAbove q) false v, lower4_of_ne_top _ hv⟩) else 0) =
        (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth (i.succAbove q) false v, lower4_of_ne_top _ hv⟩ else 0) := by
      funext v; split_ifs with hv <;> [exact huLin1 u₀ _; rfl]
    rw [hlow_eq]
    suffices hinner : ∑ w : Vertex 4, MvPolynomial.eval (oneStepProfY P x c) (pderiv w (pderiv (lagW3 q) P)) *
          PowerSeries.coeff 1 (infUpSer P x (uLin u₀) i c w) =
        MvPolynomial.eval u₀ (LambdaForm g_y i) * h1 (lagW3 q) by
      rw [hinner]; ring
    rw [hy_eq]
    have htop1 : PowerSeries.coeff 1 (infUpSer P x (uLin u₀) i c top4V) = 0 := by
      unfold infUpSer
      have hwt5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := hwt5_top i
      rw [dite_eq_right (by omega), ite_eq_right (by omega), PowerSeries.coeff_C]; simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), htop1, mul_zero, zero_add]
    have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
        Finset.image singV Finset.univ ∪
        ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1) := by
      ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      revert w; decide
    have hdisj : Disjoint (Finset.image singV Finset.univ)
        (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1)) := by decide
    rw [hsplit, Finset.sum_union hdisj]
    have hQy2 : homogPartBT 2 (shiftPolyBT (midProf (midTriple x1)) (botTopDisc P)) = 0 := hvan_y 2 (by omega)
    have hrest0 : ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w ≠ 1),
        MvPolynomial.eval y (pderiv w (pderiv (lagW3 q) P)) * PowerSeries.coeff 1 (infUpSer P x (uLin u₀) i c w) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
      have hw1 := (Finset.mem_filter.mp hw).2
      have hH0 : MvPolynomial.eval y (pderiv w (pderiv (lagW3 q) P)) = 0 := by
        by_cases hwb : w = bot4V
        · subst hwb; rw [pderiv_comm_bt, hHbot (lagW3 q) (hlag_ne_top q), hgy_w3 q, mul_zero]
        · rw [hHy_formula hQy2 w (lagW3 q) hwt (hlag_ne_top q) hwb (hlag_ne_bot q), hgy_w3 q, mul_zero, zero_add]
          have hgy0 : g_y w = 0 := by
            have hlt4 : weight w < 4 := by
              have := Cube.CountingCompletion.weight_le w
              have hne4 : weight w ≠ 4 := fun h4 ↦ hwt ((weightFin5_eq_four_iff w).mp (Fin.ext h4))
              omega
            interval_cases hww : weight w
            · exact absurd ((weightFin5_eq_zero_iff w).mp (Fin.ext hww)) hwb
            · exact absurd rfl hw1
            · exact hgy_w2 w hww
            · obtain ⟨q', rfl⟩ : ∃ q' : Fin 4, w = lagW3 q' := by
                have : ∀ z : Vertex 4, weight z = 3 → ∃ q' : Fin 4, z = lagW3 q' := by decide
                exact this w hww
              exact hgy_w3 q'
          rw [hgy0, mul_zero]
      rw [hH0, zero_mul]
    rw [hrest0, add_zero]
    have hinj : Function.Injective singV := by decide
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab), LambdaForm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hH_sk : MvPolynomial.eval y (pderiv (singV k) (pderiv (lagW3 q) P)) = h1 (lagW3 q) * g_y (singV k) := by
      rw [hHy_formula hQy2 (singV k) (lagW3 q) (hsing_ne_top k) (hlag_ne_top q)
        (hsing_ne_bot k) (hlag_ne_bot q), hgy_w3 q, mul_zero, zero_add]
    have hf1_k : PowerSeries.coeff 1 (infUpSer P x (uLin u₀) i c (singV k)) =
        u₀ ⟨Fin.insertNth i true (singV k), hlt4_sing i k⟩ := by
      unfold infUpSer
      have hlt4 : weight (Fin.insertNth i true (singV k) : Vertex 5) < 4 := hlt4_sing i k
      rw [dite_eq_left hlt4, map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add, huLin1]
    rw [hH_sk, hf1_k, map_mul, eval_C, eval_X]; ring
  exact ⟨A_poly, B_poly, hA_eval, hB_eval, hA0, hA1_p, hB0, hB1_p, hGI_at, hB_r1_pole⟩

/-- Helper: `totalDegree (f * g) = totalDegree f + totalDegree g` for nonzero polynomials over a field. -/
private lemma totalDegree_mul_eq_mv {σ : Type*} {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_mul f g) ?_
  have hdeg_le (p : MvPolynomial σ K) (s : σ →₀ ℕ) (hc : p.coeff s ≠ 0) :
      Finsupp.degree s ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  have hcomp_ne (p : MvPolynomial σ K) (hp : p ≠ 0) :
      MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
    have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image p.support Finsupp.degree hsup
    have hdeg_s : Finsupp.degree s = p.totalDegree :=
      le_antisymm (MvPolynomial.le_totalDegree hs)
        (Finset.sup_le fun m hm ↦ hmax m hm)
    intro h0
    have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff s) h0
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_s, coeff_zero_at] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hmul_comp : MvPolynomial.homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      MvPolynomial.homogeneousComponent f.totalDegree f * MvPolynomial.homogeneousComponent g.totalDegree g := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = f.totalDegree + g.totalDegree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp, hs]
      by_cases h1 : Finsupp.degree p.1 = f.totalDegree
      · have h2 : Finsupp.degree p.2 = g.totalDegree := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, zero_mul]
        by_cases hgt : f.totalDegree < Finsupp.degree p.1
        · have hf0 : f.coeff p.1 = 0 := by
            by_contra hne; have := hdeg_le f p.1 hne; omega
          rw [hf0, zero_mul]
        · have hgt2 : g.totalDegree < Finsupp.degree p.2 := by omega
          have hg0 : g.coeff p.2 = 0 := by
            by_contra hne; have := hdeg_le g p.2 hne; omega
          rw [hg0, mul_zero]
    · symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree s := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      by_cases h1 : Finsupp.degree p.1 = f.totalDegree
      · have h2 : Finsupp.degree p.2 ≠ g.totalDegree := by omega
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hne_mul : MvPolynomial.homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) ≠ 0 := by
    rw [hmul_comp]; exact mul_ne_zero (hcomp_ne f hf) (hcomp_ne g hg)
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne_mul
  have hc := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  by_cases hsum : Finsupp.degree s = f.totalDegree + g.totalDegree
  · rw [ite_eq_left hsum] at hc
    exact hsum ▸ hdeg_le (f * g) s hc
  · rw [ite_eq_right hsum] at hc; exact absurd rfl hc

private lemma exists_irreducible_dvd_of_not_isUnit_mv {σ : Type*} {f : MvPolynomial σ K}
    (hf : f ≠ 0) (hnu : ¬IsUnit f) : ∃ p : MvPolynomial σ K, Irreducible p ∧ p ∣ f := by
  classical
  have hprod := UniqueFactorizationMonoid.factors_prod hf
  have hne_fac : UniqueFactorizationMonoid.factors f ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hprod
    exact hnu (associated_one_iff_isUnit.mp hprod.symm)
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne_fac
  exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp,
    dvd_trans (Multiset.dvd_prod hp) hprod.dvd⟩

private lemma one_le_totalDegree_of_not_isUnit_mv {σ : Type*} {f : MvPolynomial σ K}
    (hf : f ≠ 0) (hnu : ¬IsUnit f) : 1 ≤ f.totalDegree := by
  by_contra hlt; push Not at hlt
  have h0 : f.totalDegree = 0 := by omega
  have hC : f = C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf (by rw [hC, hc, map_zero])
  exact hnu (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)

private lemma exists_coprime_quotients_mv {σ : Type*} (a b : MvPolynomial σ K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ G N D : MvPolynomial σ K, a = G * N ∧ b = G * D ∧
      ∀ p : MvPolynomial σ K, Irreducible p → p ∣ N → p ∣ D → False := by
  classical
  suffices h : ∀ n : ℕ, ∀ a b : MvPolynomial σ K, a ≠ 0 → b ≠ 0 → b.totalDegree ≤ n →
      ∃ G N D : MvPolynomial σ K, a = G * N ∧ b = G * D ∧
        ∀ p : MvPolynomial σ K, Irreducible p → p ∣ N → p ∣ D → False from
    h b.totalDegree a b ha hb le_rfl
  intro n
  induction n with
  | zero =>
    intro a b _ hb hdeg
    refine ⟨1, a, b, (one_mul a).symm, (one_mul b).symm, fun p hp _ hpb ↦ ?_⟩
    obtain ⟨q, hq⟩ := hpb
    have hq_ne : q ≠ 0 := fun h0 ↦ hb (by rw [hq, h0, mul_zero])
    have hp_deg := one_le_totalDegree_of_not_isUnit_mv hp.ne_zero hp.not_isUnit
    have hmul := totalDegree_mul_eq_mv hp.ne_zero hq_ne
    rw [← hq] at hmul; omega
  | succ n ih =>
    intro a b ha hb hdeg
    by_cases hcom : ∃ p : MvPolynomial σ K, Irreducible p ∧ p ∣ a ∧ p ∣ b
    · obtain ⟨p, hp, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hcom
      have ha'_ne : a' ≠ 0 := fun h0 ↦ ha (by rw [ha', h0, mul_zero])
      have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [hb', h0, mul_zero])
      have hp_deg := one_le_totalDegree_of_not_isUnit_mv hp.ne_zero hp.not_isUnit
      have hmul := totalDegree_mul_eq_mv hp.ne_zero hb'_ne
      rw [← hb'] at hmul
      obtain ⟨G, N, D, hG1, hG2, hcop⟩ := ih a' b' ha'_ne hb'_ne (by omega)
      exact ⟨p * G, N, D, by rw [ha', hG1]; ring, by rw [hb', hG2]; ring, hcop⟩
    · push Not at hcom
      exact ⟨1, a, b, (one_mul a).symm, (one_mul b).symm, hcom⟩

private lemma dvd_of_relPrime_mul_mv {σ : Type*} {N D A B : MvPolynomial σ K}
    (hD : D ≠ 0) (hcop : ∀ p : MvPolynomial σ K, Irreducible p → p ∣ N → p ∣ D → False)
    (heq : B * D = N * A) : D ∣ A := by
  classical
  by_cases hA0 : A = 0
  · rw [hA0]; exact dvd_zero _
  rw [← (UniqueFactorizationMonoid.factors_prod hD).dvd_iff_dvd_left]
  suffices hpow : ∀ s : Multiset (MvPolynomial σ K),
      (∀ p ∈ s, Irreducible p) → s.prod ∣ D → s.prod ∣ A from
    hpow _ (fun p hp ↦ UniqueFactorizationMonoid.irreducible_of_factor p hp)
      (UniqueFactorizationMonoid.factors_prod hD).dvd
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _ _; simp
  | cons p t ih =>
    intro hirr hpt_dvd
    rw [Multiset.prod_cons] at hpt_dvd ⊢
    have hp_irr : Irreducible p := hirr p (Multiset.mem_cons_self p t)
    have ht_dvd_D : t.prod ∣ D := dvd_trans (dvd_mul_left _ _) hpt_dvd
    have ht_dvd_A : t.prod ∣ A := ih (fun q hq ↦ hirr q (Multiset.mem_cons_of_mem hq)) ht_dvd_D
    obtain ⟨A', hA'⟩ := ht_dvd_A
    obtain ⟨D', hD'⟩ := hpt_dvd
    have ht_ne : t.prod ≠ 0 := fun h0 ↦ hD (by rw [hD', h0, mul_zero, zero_mul])
    have hcancel : B * (p * D') = N * A' := by
      apply mul_left_cancel₀ ht_ne
      calc t.prod * (B * (p * D')) = B * (p * t.prod * D') := by ring
        _ = B * D := by rw [← hD']
        _ = N * A := heq
        _ = t.prod * (N * A') := by rw [hA']; ring
    have hp_dvd_NA' : p ∣ N * A' := ⟨B * D', by rw [← hcancel]; ring⟩
    have hp_not_N : ¬(p ∣ N) := fun hN ↦ hcop p hp_irr hN ⟨t.prod * D', by rw [hD']; ring⟩
    obtain ⟨A'', rfl⟩ := (hp_irr.prime.dvd_or_dvd hp_dvd_NA').resolve_left hp_not_N
    exact ⟨A'', by rw [hA']; ring⟩

private lemma pderiv_eq_zero_of_degreeOf_eq_zero_mv {σ : Type*} (M : σ) {f : MvPolynomial σ K}
    (h0 : f.degreeOf M = 0) : pderiv M f = 0 := by
  classical
  exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm ↦ MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm h0)

/-- Branch `d < r` of `not_worldI_rank0_of_allDegCandidate`. -/
private theorem rank0_branch_d_lt_r [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} {r d : ℕ}
    (hr_ge2 : 2 ≤ r) (hd_ge2 : 2 ≤ d) (hd_lt : d < r)
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hvan_x : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    (hsing_y : ∀ v : Vertex 4, MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v P) = 0)
    {g h1 g_y : Vertex 4 → K}
    (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (hh1_def : h1 = fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)))
    (hLam_ne : ∀ i j : Fin 5, i ≠ j → LambdaForm g_y i ≠ LambdaForm g_y j)
    (hDx_ne : homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) ≠ 0)
    (htop_x : (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).degreeOf top4V = 0)
    {A_poly B_poly : Fin 5 → ℕ → MvPolynomial (Cube.InitialVertex 4) K}
    (hA_eval : ∀ u₀ i n, MvPolynomial.eval u₀ (A_poly i n) =
      PowerSeries.coeff n (infUpASer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i))
    (hB_eval : ∀ u₀ i n, MvPolynomial.eval u₀ (B_poly i n) =
      PowerSeries.coeff n (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))))
    (hAlt_d : ∀ i : Fin 5, ∀ k < d - 1, A_poly i k = 0)
    (hBlt_d : ∀ i : Fin 5, ∀ k < d, B_poly i k = 0)
    (hGI_at : ∀ (i : Fin 5) (m : ℕ), 2 ≤ m → m ≤ r →
      (∀ k < m - 1, A_poly i k = 0) → (∀ k < m, B_poly i k = 0) →
      C (MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P)) *
        (B_poly i m - LambdaForm g_y i * A_poly i (m - 1)) =
        if m = r then embedUp g i (homogPartBT r (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))) else 0)
    (hB_r1_pole : 3 ≤ r → ∀ (u₀ : Cube.InitialVertex 4 → K) (s : K), s ≠ 0 → ∀ i : Fin 5,
      PowerSeries.coeff (r + 1) (genUpBSer P (xShift0 P x s) (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))) =
        PowerSeries.coeff (r + 1) (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))) -
          s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval u₀ (LambdaForm g_y i * SForm (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))) h1 i))
    (hnonzero : ∃ i : Fin 5, A_poly i (d - 1) ≠ 0 ∨ B_poly i d ≠ 0) :
    False := by
  classical
  let x1 := shift4Val P x
  let c : K := x4Val P x1
  let αx : K := MvPolynomial.eval (midTriple x) (allDegAlpha P)
  let Dx := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  let uLin (u₀ : Cube.InitialVertex 4 → K) : Cube.InitialVertex 4 → PowerSeries K :=
    fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X
  have huLin0 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (uLin u₀ M) = 0 := by simp [uLin]
  have huLin1 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 1 (uLin u₀ M) = u₀ M := by simp [uLin]
  have hy_eq : oneStepProfY P x c = splitProfX P x1 := by
    funext v; dsimp only [x1, c]
    rw [oneStepProfY_eq_weightFin5_bt, splitProfX_eq_weightFin5]
    dsimp only; generalize weightFin5 v = k; fin_cases k <;> simp [shift4Val]
  have hhalf_ne : ((1 : K)⁻¹ - (2 : K)⁻¹) * (αx ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ ?_) (inv_ne_zero (pow_ne_zero 2 hα))
    rw [inv_one, sub_eq_zero] at h0
    have h2 : (2 : K) = 1 := by simpa using congrArg Inv.inv h0.symm
    exact one_ne_zero (by linear_combination h2)
  have hr3 : 3 ≤ r := by omega
  have hd_le_r : d ≤ r := le_of_lt hd_lt
  have hB_eq_Lam (i : Fin 5) : B_poly i d = LambdaForm g_y i * A_poly i (d - 1) := by
    have hgi := hGI_at i d hd_ge2 hd_le_r (hAlt_d i) (hBlt_d i)
    rw [ite_eq_right (ne_of_lt hd_lt)] at hgi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hgi).resolve_left (fun h0 ↦ hα1 (MvPolynomial.C_eq_zero.mp h0)))
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin 5, A_poly i₀ (d - 1) ≠ 0 := by
    rcases hnonzero with ⟨i, hAi | hBi⟩
    · exact ⟨i, hAi⟩
    · refine ⟨i, fun h0 ↦ hBi ?_⟩; rw [hB_eq_Lam i, h0, mul_zero]
  have hA_other_0 (j : Fin 5) (hji : j ≠ i₀) : A_poly j (d - 1) = 0 := by
    have hcross_eq : A_poly i₀ (d - 1) * B_poly j d = A_poly j (d - 1) * B_poly i₀ d := by
      refine MvPolynomial.funext fun u₀ ↦ ?_
      have hA1' : MvPolynomial.eval (xShift0 P x 1) (allDegA P) ≠ 0 := by
        rw [eval_allDegA_xShift0 P hα 1]; exact mul_ne_zero hα one_ne_zero
      have hcr := congrArg (PowerSeries.coeff (2 * d - 1))
        (allDeg_oneStep_general_series_cross_eq hMA hc hA1' (uLin u₀) (huLin0 u₀) i₀ j c)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcr
      have hsum_eq (a b : Fin 5) :
          ∑ p ∈ Finset.antidiagonal (2 * d - 1),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x 1) (uLin u₀) a c) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x 1) (uLin u₀) b) =
          MvPolynomial.eval u₀ (B_poly a d) * MvPolynomial.eval u₀ (A_poly b (d - 1)) := by
        rw [Finset.sum_eq_single (d, d - 1)]
        · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x one_ne_zero (huLin0 u₀) a).1 d hd_le_r,
            (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x one_ne_zero (huLin0 u₀) b).1 (d - 1) (by omega),
            ← hB_eval u₀ a d, ← hA_eval u₀ b (d - 1)]
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < d
          · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x one_ne_zero (huLin0 u₀) a).1 p.1 (by omega),
              ← hB_eval u₀ a p.1, hBlt_d a p.1 hp1, map_zero, zero_mul]
          · have hp2 : p.2 < d - 1 := by
              by_contra hge; push Not at hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x one_ne_zero (huLin0 u₀) b).1 p.2 (by omega),
              ← hA_eval u₀ b p.2, hAlt_d b p.2 hp2, map_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      rw [hsum_eq i₀ j, hsum_eq j i₀] at hcr
      simp only [map_mul]; linear_combination -hcr
    rw [hB_eq_Lam j, hB_eq_Lam i₀] at hcross_eq
    have hfac : A_poly i₀ (d - 1) * A_poly j (d - 1) * (LambdaForm g_y j - LambdaForm g_y i₀) = 0 := by
      linear_combination hcross_eq
    have hfac1 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (hLam_ne j i₀ hji))
    exact (mul_eq_zero.mp hfac1).resolve_left hi₀_ne
  have hB_other_0 (j : Fin 5) (hji : j ≠ i₀) : B_poly j d = 0 := by
    rw [hB_eq_Lam j, hA_other_0 j hji, mul_zero]
  have hS_other_0 (j : Fin 5) (hji : j ≠ i₀) : SForm Dx h1 j = 0 := by
    have hfac_eq : A_poly i₀ (d - 1) * SForm Dx h1 j * (LambdaForm g_y j - LambdaForm g_y i₀) = 0 := by
      refine MvPolynomial.funext fun u₀ ↦ ?_
      rw [map_zero]
      have hcr_s (s : K) (hs : s ≠ 0) :
          ∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) i₀ c) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) j) =
          ∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) j c) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) i₀) := by
        have hAs : MvPolynomial.eval (xShift0 P x s) (allDegA P) ≠ 0 := by
          rw [eval_allDegA_xShift0 P hα s]; exact mul_ne_zero hα hs
        have h := congrArg (PowerSeries.coeff (d + r))
          (allDeg_oneStep_general_series_cross_eq hMA hc hAs (uLin u₀) (huLin0 u₀) i₀ j c)
        rwa [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
      have hdiff_s (s : K) (hs : s ≠ 0) :
          (∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) i₀ c) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) j)) -
          (∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (infUpBSer P x (uLin u₀) i₀ c) *
            PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) j)) =
          -(s⁻¹ * (αx ^ 2)⁻¹ * MvPolynomial.eval u₀ (B_poly i₀ d * SForm Dx h1 j)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (d, r)]
        · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) i₀).1 d hd_le_r,
            (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) j).2,
            ← hB_eval u₀ i₀ d, map_mul, eval_SForm]
          have hlow_eq (q : Fin 4) : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (uLin u₀ ⟨Fin.insertNth (j.succAbove q) false v, lower4_of_ne_top _ hv⟩) else 0) =
              (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth (j.succAbove q) false v, lower4_of_ne_top _ hv⟩ else 0) := by
            funext v; split_ifs with hv <;> [exact huLin1 u₀ _; rfl]
          simp_rw [hlow_eq]; rw [hh1_def]; dsimp only [αx, Dx]; ring
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < d
          · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) i₀).1 p.1 (by omega),
              ← hB_eval u₀ i₀ p.1, hBlt_d i₀ p.1 hp1, map_zero, zero_mul, zero_mul, sub_self]
          · by_cases hp2 : p.2 < r
            · by_cases hp1_le : p.1 ≤ r
              · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) i₀).1 p.1 hp1_le,
                  (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) j).1 p.2 hp2, sub_self]
              · have hp2_le : p.2 ≤ d - 1 := by omega
                have hAj0 : PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) j) = 0 := by
                  rw [← hA_eval u₀ j p.2]
                  rcases lt_or_eq_of_le hp2_le with hlt' | heq'
                  · rw [hAlt_d j p.2 hlt', map_zero]
                  · rw [heq', hA_other_0 j hji, map_zero]
                rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) j).1 p.2 hp2,
                  hAj0, mul_zero, mul_zero, sub_self]
            · exact absurd (Prod.ext (by omega) (by omega)) hne
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      have hdiff_s' (s : K) (hs : s ≠ 0) :
          (∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) j c) *
            PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) i₀)) -
          (∑ p ∈ Finset.antidiagonal (d + r),
            PowerSeries.coeff p.1 (infUpBSer P x (uLin u₀) j c) *
            PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) i₀)) =
          -(s⁻¹ * (αx ^ 2)⁻¹ * MvPolynomial.eval u₀ (LambdaForm g_y j * SForm Dx h1 j * A_poly i₀ (d - 1))) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (r + 1, d - 1)]
        · rw [hB_r1_pole hr3 u₀ s hs j,
            (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) i₀).1 (d - 1) (by omega),
            ← hA_eval u₀ i₀ (d - 1)]
          dsimp only [uLin, c, x1, αx, Dx]
          simp only [map_mul]; ring
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp2 : p.2 < d - 1
          · rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) i₀).1 p.2 (by omega),
              ← hA_eval u₀ i₀ p.2, hAlt_d i₀ p.2 hp2, map_zero, mul_zero, mul_zero, sub_self]
          · by_cases hp1 : p.1 ≤ r
            · by_cases hp2_lt : p.2 < r
              · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) j).1 p.1 hp1,
                  (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) i₀).1 p.2 hp2_lt, sub_self]
              · have hp1_le : p.1 ≤ d := by omega
                have hBj0 : PowerSeries.coeff p.1 (infUpBSer P x (uLin u₀) j c) = 0 := by
                  rw [← hB_eval u₀ j p.1]
                  rcases lt_or_eq_of_le hp1_le with hlt' | heq'
                  · rw [hBlt_d j p.1 hlt', map_zero]
                  · rw [heq', hB_other_0 j hji, map_zero]
                rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hr_ge2 hvan_x hs (huLin0 u₀) j).1 p.1 hp1,
                  hBj0, zero_mul, zero_mul, sub_self]
            · exact absurd (Prod.ext (by omega) (by omega)) hne
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      have hcr1 := hcr_s 1 one_ne_zero; have hcr2 := hcr_s 2 (two_ne_zero (α := K))
      have hd1 := hdiff_s 1 one_ne_zero; have hd2 := hdiff_s 2 (two_ne_zero (α := K))
      have hd1' := hdiff_s' 1 one_ne_zero; have hd2' := hdiff_s' 2 (two_ne_zero (α := K))
      have hsub : ((1 : K)⁻¹ - (2 : K)⁻¹) * (αx ^ 2)⁻¹ *
          MvPolynomial.eval u₀ (A_poly i₀ (d - 1) * SForm Dx h1 j * (LambdaForm g_y j - LambdaForm g_y i₀)) = 0 := by
        rw [hB_eq_Lam i₀] at hd1 hd2
        simp only [map_mul, map_sub] at hd1 hd2 hd1' hd2' ⊢
        linear_combination (hcr1 - hcr2) - (hd1 - hd2) + (hd1' - hd2')
      exact (mul_eq_zero.mp hsub).resolve_left hhalf_ne
    have hfac1 := (mul_eq_zero.mp hfac_eq).resolve_right (sub_ne_zero.mpr (hLam_ne j i₀ hji))
    exact (mul_eq_zero.mp hfac1).resolve_left hi₀_ne
  have hlow := embedLow_eq_sum_SForm hhb hM1 Dx i₀
  have hsum0 : ∑ j ∈ Finset.univ.erase i₀, C (g (singV (ell i₀ j))) * SForm Dx h1 j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hS_other_0 j (Finset.ne_of_mem_erase hj), mul_zero]
  rw [hsum0, mul_zero] at hlow
  exact embedLow_ne_zero hDx_ne htop_x i₀ hlow

/-- Pure polynomial contradiction for `d = r` when `∃ i₀, A_poly i₀ (d - 1) ≠ 0`:
from `C αy * (B i - Λ i * A i) = embedUp g i Dy`, `B i * A j = B j * A i`, and
`(B i - Λ j * A i) * S j = (B j - Λ i * A j) * S i`, derive `False` via UFD + `degreeOf (M2 i k)`! -/
private theorem rank0_d_eq_r_nonzero_A_absurd
    {g h1 g_y : Vertex 4 → K}
    (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (hg_bot : g bot4V = 0) (hg_w2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg_w3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    (hgy_s_ne : ∀ k : Fin 4, g_y (singV k) ≠ 0)
    (hLam_ne : ∀ i j : Fin 5, i ≠ j → LambdaForm g_y i ≠ LambdaForm g_y j)
    {d : ℕ} {Dx Dy : MvPolynomial (Vertex 4) K}
    (hDx_ne : Dx ≠ 0) (hDy_ne : Dy ≠ 0)
    (hDx_hom : Dx.IsHomogeneous d) (hDy_hom : Dy.IsHomogeneous d)
    (hbot_x : Dx.degreeOf bot4V = 0) (htop_x : Dx.degreeOf top4V = 0)
    (hbot_y : Dy.degreeOf bot4V = 0) (htop_y : Dy.degreeOf top4V = 0)
    {αy : K} (hαy : αy ≠ 0)
    {A B : Fin 5 → MvPolynomial (Cube.InitialVertex 4) K}
    (hGI : ∀ i : Fin 5, C αy * (B i - LambdaForm g_y i * A i) = embedUp g i Dy)
    (hBA : ∀ i j : Fin 5, B i * A j = B j * A i)
    (hBS : ∀ i j : Fin 5, (B i - LambdaForm g_y j * A i) * SForm Dx h1 j =
      (B j - LambdaForm g_y i * A j) * SForm Dx h1 i)
    (hA_ex : ∃ i₀ : Fin 5, A i₀ ≠ 0) :
    False := by
  classical
  let R := MvPolynomial (Cube.InitialVertex 4) K
  have hE_ne (i : Fin 5) : embedUp g i Dy ≠ 0 :=
    embedUp_ne_zero hhb hM1 hg_bot hg_w2 hg_w3 hDy_ne hbot_y htop_y i
  obtain ⟨i₀, hAi₀⟩ := hA_ex
  have hA_ne (i : Fin 5) : A i ≠ 0 := by
    intro h0
    have hBi0 : B i = 0 := by
      have h := hBA i i₀; rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hAi₀
    have hE0 := hGI i; rw [h0, hBi0, mul_zero, sub_zero, mul_zero] at hE0
    exact hE_ne i hE0.symm
  have hB0_ne_or_eq : B 0 ≠ 0 ∨ B 0 = 0 := ne_or_eq (B 0) 0
  -- Construct coprime `N, D` with `B i = N * Q i`, `A i = D * Q i` for all `i` (works even if `B 0 = 0`!):
  have hex_NDQ : ∃ (N D : R) (Q : Fin 5 → R), D ≠ 0 ∧
      (∀ p : R, Irreducible p → p ∣ N → p ∣ D → False) ∧
      (∀ i : Fin 5, A i = D * Q i ∧ B i = N * Q i ∧ Q i ≠ 0) := by
    by_cases hB0 : B 0 = 0
    · refine ⟨0, 1, A, one_ne_zero, fun p hp _ h1 ↦ hp.not_isUnit (isUnit_of_dvd_one h1), fun i ↦ ?_⟩
      have hBi0 : B i = 0 := by
        have h := hBA i 0; rw [hB0, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_right (hA_ne 0)
      exact ⟨(one_mul _).symm, by rw [hBi0, zero_mul], hA_ne i⟩
    · obtain ⟨G, N, D, hB0_eq, hA0_eq, hcop⟩ := exists_coprime_quotients_mv (B 0) (A 0) hB0 (hA_ne 0)
      have hG_ne : G ≠ 0 := fun h0 ↦ hA_ne 0 (by rw [hA0_eq, h0, zero_mul])
      have hD_ne : D ≠ 0 := fun h0 ↦ hA_ne 0 (by rw [hA0_eq, h0, mul_zero])
      have hdiv (i : Fin 5) : ∃ q : R, A i = D * q ∧ B i = N * q ∧ q ≠ 0 := by
        have hBD : B i * D = N * A i := by
          apply mul_left_cancel₀ hG_ne
          calc G * (B i * D) = B i * (G * D) := by ring
            _ = B i * A 0 := by rw [← hA0_eq]
            _ = B 0 * A i := hBA i 0
            _ = G * (N * A i) := by rw [hB0_eq]; ring
        obtain ⟨q, hq⟩ := dvd_of_relPrime_mul_mv hD_ne hcop hBD
        have hBq : B i = N * q := by
          apply mul_right_cancel₀ hD_ne
          calc B i * D = N * A i := hBD
            _ = N * (D * q) := by rw [hq]
            _ = N * q * D := by ring
        have hq_ne : q ≠ 0 := fun h0 ↦ hA_ne i (by rw [hq, h0, mul_zero])
        exact ⟨q, hq, hBq, hq_ne⟩
      exact ⟨N, D, fun i ↦ (hdiv i).choose, hD_ne, hcop, fun i ↦ (hdiv i).choose_spec⟩
  obtain ⟨N, D, Q, hD_ne, hcop, hQ_spec⟩ := hex_NDQ
  let P_i (i : Fin 5) : R := N - LambdaForm g_y i * D
  have hE_fac (i : Fin 5) : embedUp g i Dy = C αy * P_i i * Q i := by
    rw [← hGI i, (hQ_spec i).1, (hQ_spec i).2.1]; dsimp only [P_i]; ring
  have hP_ne (i : Fin 5) : P_i i ≠ 0 := fun h0 ↦ hE_ne i (by rw [hE_fac i, h0, mul_zero, zero_mul])
  have hPQ_cross (i j : Fin 5) : P_i j * Q i * SForm Dx h1 j = P_i i * Q j * SForm Dx h1 i := by
    have h := hBS i j
    rw [(hQ_spec i).1, (hQ_spec i).2.1, (hQ_spec j).1, (hQ_spec j).2.1] at h
    dsimp only [P_i]; linear_combination h
  -- Weight-2 variable helper `M2 a b`:
  have hw_lt : ∀ (a : Fin 5) (m : Fin 4), weight (Fin.insertNth a true (singV m) : Vertex 5) < 4 := by decide
  let M2 (a b : Fin 5) : Cube.InitialVertex 4 := ⟨Fin.insertNth a true (singV (ell a b)), hw_lt a (ell a b)⟩
  have hM2_val : ∀ (a b : Fin 5), b ≠ a → (M2 a b).val = fun t ↦ decide (t = a ∨ t = b) := by
    have : ∀ (a b : Fin 5), b ≠ a → (Fin.insertNth a true (singV (ell a b)) : Vertex 5) = fun t ↦ decide (t = a ∨ t = b) := by decide
    exact this
  have hM2_wt : ∀ (a b : Fin 5), weight (M2 a b).val = 2 := by
    have : ∀ (a b : Fin 5), weight (Fin.insertNth a true (singV (ell a b)) : Vertex 5) = 2 := by decide
    exact this
  -- For `i ∉ {a, b}`, `(embedUp g i Dy).degreeOf (M2 a b) = 0`, hence `(P_i i).degreeOf (M2 a b) = 0` and `(Q i).degreeOf (M2 a b) = 0`!
  have hPQ_deg0 (i a b : Fin 5) (hab : b ≠ a) (hia : i ≠ a) (hib : i ≠ b) :
      (P_i i).degreeOf (M2 a b) = 0 ∧ (Q i).degreeOf (M2 a b) = 0 := by
    have hMi : (M2 a b).val i = false := by
      rw [hM2_val a b hab]; exact decide_eq_false (not_or.mpr ⟨hia, hib⟩)
    have hE0 := degreeOf_embedUp_eq_zero hg_bot hg_w2 hg_w3 Dy i (M2 a b) hMi (by rw [hM2_wt])
    rw [hE_fac i, degreeOf_mul_eq (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hαy) (hP_ne i)) (hQ_spec i).2.2,
      degreeOf_mul_eq (MvPolynomial.C_ne_zero.mpr hαy) (hP_ne i), degreeOf_C, zero_add] at hE0
    exact ⟨by omega, by omega⟩
  -- Therefore `D` and `N` have degree 0 in EVERY `M2 a b` (`b ≠ a`)!
  have hD_deg0 (a b : Fin 5) (hab : b ≠ a) : D.degreeOf (M2 a b) = 0 := by
    obtain ⟨i, j, hij, hia, hib, hja, hjb⟩ :
        ∃ i j : Fin 5, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
      have : ∀ a' b' : Fin 5, ∃ i j : Fin 5, i ≠ j ∧ i ≠ a' ∧ i ≠ b' ∧ j ≠ a' ∧ j ≠ b' := by decide
      exact this a b
    have hdiff : P_i j - P_i i = (LambdaForm g_y i - LambdaForm g_y j) * D := by dsimp only [P_i]; ring
    have h0 : (P_i j - P_i i).degreeOf (M2 a b) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (M2 a b) _ _).trans ?_)
      rw [(hPQ_deg0 j a b hab hja hjb).1, (hPQ_deg0 i a b hab hia hib).1, max_self]
    rw [hdiff, degreeOf_mul_eq (sub_ne_zero.mpr (hLam_ne i j hij)) hD_ne] at h0
    omega
  have hN_deg0 (a b : Fin 5) (hab : b ≠ a) : N.degreeOf (M2 a b) = 0 := by
    obtain ⟨i, hia, hib⟩ : ∃ i : Fin 5, i ≠ a ∧ i ≠ b := by
      have : ∀ a' b' : Fin 5, ∃ i : Fin 5, i ≠ a' ∧ i ≠ b' := by decide
      exact this a b
    have hNeq : N = P_i i + LambdaForm g_y i * D := by dsimp only [P_i]; ring
    have hLam0 : (LambdaForm g_y i).degreeOf (M2 a b) = 0 := by
      unfold LambdaForm
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le (M2 a b) _ _).trans (Finset.sup_le fun m _ ↦ ?_))
      have hne : (⟨Fin.insertNth i true (singV m), hw_lt i m⟩ : Cube.InitialVertex 4) ≠ M2 a b := fun h ↦ by
        have hbit := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val i) h
        simp only [Fin.insertNth_apply_same, hM2_val a b hab] at hbit
        exact (not_or.mpr ⟨hia, hib⟩) (of_decide_eq_true hbit.symm)
      exact (degreeOf_mul_le (M2 a b) _ _).trans (by rw [degreeOf_C, AllMinusAllDeg.degreeOf_X_of_ne hne])
    rw [hNeq]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le (M2 a b) _ _).trans (max_le (le_of_eq (hPQ_deg0 i a b hab hia hib).1) ?_))
    exact (degreeOf_mul_le (M2 a b) _ _).trans (by rw [hLam0, hD_deg0 a b hab])
  -- Compute `pderiv (M2 i k) (LambdaForm g_y i) = C (g_y (singV (ell i k)))` and `(P_i i).degreeOf (M2 i k) = 1`, `Irreducible (P_i i)`!
  have hpderiv_Lam (i k : Fin 5) (hki : k ≠ i) :
      pderiv (M2 i k) (LambdaForm g_y i) = C (g_y (singV (ell i k))) := by
    unfold LambdaForm
    rw [map_sum, Finset.sum_eq_single (ell i k)]
    · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_X_self, smul_eq_mul, mul_one]
    · intro m _ hm
      have hne : (⟨Fin.insertNth i true (singV m), hw_lt i m⟩ : Cube.InitialVertex 4) ≠ M2 i k := fun h ↦ hm (by
        have hrm := congrArg (fun N : Cube.InitialVertex 4 ↦ Fin.removeNth i N.val) h
        simp only [M2, Fin.removeNth_insertNth] at hrm
        have hinj : Function.Injective singV := by decide
        exact hinj hrm)
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_X, Pi.single_eq_of_ne hne, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_deg1 (i k : Fin 5) (hki : k ≠ i) : (P_i i).degreeOf (M2 i k) = 1 := by
    have hpd : pderiv (M2 i k) (P_i i) = -(C (g_y (singV (ell i k))) * D) := by
      dsimp only [P_i]
      rw [map_sub, pderiv_eq_zero_of_degreeOf_eq_zero_mv (M2 i k) (hN_deg0 i k hki),
        Derivation.leibniz, hpderiv_Lam i k hki,
        pderiv_eq_zero_of_degreeOf_eq_zero_mv (M2 i k) (hD_deg0 i k hki),
        smul_eq_mul, smul_eq_mul]
      ring
    have hge1 : 1 ≤ (P_i i).degreeOf (M2 i k) := by
      by_contra hlt; push Not at hlt
      have h0 : pderiv (M2 i k) (P_i i) = 0 := pderiv_eq_zero_of_degreeOf_eq_zero_mv _ (by omega)
      rw [hpd, neg_eq_zero] at h0
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (hgy_s_ne (ell i k))) hD_ne h0
    have hle1 : (P_i i).degreeOf (M2 i k) ≤ 1 := by
      dsimp only [P_i]
      refine (degreeOf_sub_le (M2 i k) _ _).trans (max_le (by rw [hN_deg0 i k hki]; omega) ?_)
      refine (degreeOf_mul_le (M2 i k) _ _).trans ?_
      rw [hD_deg0 i k hki, add_zero]
      unfold LambdaForm
      refine (degreeOf_sum_le (M2 i k) _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      refine (degreeOf_mul_le (M2 i k) _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; split_ifs <;> omega)
    omega
  have hP_irr (i : Fin 5) : Irreducible (P_i i) := by
    obtain ⟨k, hki⟩ : ∃ k : Fin 5, k ≠ i := by
      have : ∀ i' : Fin 5, ∃ k' : Fin 5, k' ≠ i' := by decide
      exact this i
    have hdeg1 := hP_deg1 i k hki
    have hnu : ¬IsUnit (P_i i) := by
      rintro ⟨u, hu⟩
      have h1 := congrArg (fun q : R ↦ q.degreeOf (M2 i k)) u.mul_inv
      rw [degreeOf_mul_eq (u.isUnit.ne_zero) (u⁻¹.isUnit.ne_zero), degreeOf_one, hu, hdeg1] at h1
      omega
    refine ⟨hnu, fun f g hfg ↦ ?_⟩
    have hf_ne : f ≠ 0 := fun h0 ↦ hP_ne i (by rw [hfg, h0, zero_mul])
    have hg_ne : g ≠ 0 := fun h0 ↦ hP_ne i (by rw [hfg, h0, mul_zero])
    have hsum : f.degreeOf (M2 i k) + g.degreeOf (M2 i k) = 1 := by
      rw [← degreeOf_mul_eq hf_ne hg_ne, ← hfg, hdeg1]
    have hunit_of_deg0 {u v : R} (hu_ne : u ≠ 0) (huv : P_i i = u * v) (hu0 : u.degreeOf (M2 i k) = 0) :
        IsUnit u := by
      have hpd := congrArg (pderiv (M2 i k)) huv
      have hpdL : pderiv (M2 i k) (P_i i) = -(C (g_y (singV (ell i k))) * D) := by
        dsimp only [P_i]
        rw [map_sub, pderiv_eq_zero_of_degreeOf_eq_zero_mv (M2 i k) (hN_deg0 i k hki),
          Derivation.leibniz, hpderiv_Lam i k hki,
          pderiv_eq_zero_of_degreeOf_eq_zero_mv (M2 i k) (hD_deg0 i k hki),
          smul_eq_mul, smul_eq_mul]
        ring
      rw [hpdL, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_eq_zero_mv (M2 i k) hu0,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hpd
      have hu_dvd_D : u ∣ D := by
        refine ⟨C (-(g_y (singV (ell i k)))⁻¹) * pderiv (M2 i k) v, ?_⟩
        have hc := hgy_s_ne (ell i k)
        calc D = C (-(g_y (singV (ell i k)))⁻¹) * (-(C (g_y (singV (ell i k))) * D)) := by
              rw [← mul_neg, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]; ring
          _ = C (-(g_y (singV (ell i k)))⁻¹) * (u * pderiv (M2 i k) v) := by rw [hpd]
          _ = u * (C (-(g_y (singV (ell i k)))⁻¹) * pderiv (M2 i k) v) := by ring
      have hu_dvd_N : u ∣ N := by
        have hNeq : N = u * v + LambdaForm g_y i * D := by rw [← huv]; dsimp only [P_i]; ring
        rw [hNeq]; exact dvd_add (dvd_mul_right u v) (dvd_mul_of_dvd_right hu_dvd_D _)
      by_contra hnu_u
      obtain ⟨p, hp, hpu⟩ := exists_irreducible_dvd_of_not_isUnit_mv hu_ne hnu_u
      exact hcop p hp (dvd_trans hpu hu_dvd_N) (dvd_trans hpu hu_dvd_D)
    by_cases hf0 : f.degreeOf (M2 i k) = 0
    · exact Or.inl (hunit_of_deg0 hf_ne hfg hf0)
    · exact Or.inr (hunit_of_deg0 hg_ne (by rw [hfg, mul_comm]) (by omega))
  have hP_not_dvd_P (i j : Fin 5) (hij : i ≠ j) : ¬(P_i i ∣ P_i j) := by
    rintro ⟨W, hW⟩
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
      have : ∀ a b : Fin 5, ∃ k : Fin 5, k ≠ a ∧ k ≠ b := by decide
      exact this i j
    have hW_ne : W ≠ 0 := fun h0 ↦ hP_ne j (by rw [hW, h0, mul_zero])
    have h0 := (hPQ_deg0 j i k hki hij.symm hkj.symm).1
    rw [hW, degreeOf_mul_eq (hP_ne i) hW_ne, hP_deg1 i k hki] at h0; omega
  -- Case split: `∃ i₁, ¬(P_i i₁ ∣ Q i₁)` vs `∀ i, P_i i ∣ Q i`!
  by_cases hnot_all : ∃ i₁ : Fin 5, ¬(P_i i₁ ∣ Q i₁)
  · obtain ⟨i₁, hndvd⟩ := hnot_all
    have hP_dvd_S (j : Fin 5) (hji : j ≠ i₁) : P_i i₁ ∣ SForm Dx h1 j := by
      have hmul : P_i i₁ ∣ P_i j * (Q i₁ * SForm Dx h1 j) :=
        ⟨Q j * SForm Dx h1 i₁, by rw [← mul_assoc, hPQ_cross i₁ j]; ring⟩
      have h1' := ((hP_irr i₁).prime.dvd_or_dvd hmul).resolve_left (hP_not_dvd_P i₁ j hji.symm)
      exact ((hP_irr i₁).prime.dvd_or_dvd h1').resolve_left hndvd
    have hP_dvd_low : P_i i₁ ∣ embedLow i₁ Dx := by
      have hsum_dvd : P_i i₁ ∣ ∑ j ∈ Finset.univ.erase i₁, C (g (singV (ell i₁ j))) * SForm Dx h1 j :=
        Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (hP_dvd_S j (Finset.ne_of_mem_erase hj)) _
      obtain ⟨W, hW⟩ := hsum_dvd
      refine ⟨C (h1 bot4V)⁻¹ * W, ?_⟩
      have hlow := embedLow_eq_sum_SForm hhb hM1 Dx i₁
      rw [hW] at hlow
      rw [hlow]; ring
    obtain ⟨k, hki⟩ : ∃ k : Fin 5, k ≠ i₁ := by
      have : ∀ i' : Fin 5, ∃ k' : Fin 5, k' ≠ i' := by decide
      exact this i₁
    obtain ⟨W, hW⟩ := hP_dvd_low
    have hW_ne : W ≠ 0 := fun h0 ↦ embedLow_ne_zero hDx_ne htop_x i₁ (by rw [hW, h0, mul_zero])
    have hlow_deg0 : (embedLow i₁ Dx).degreeOf (M2 i₁ k) = 0 := by
      unfold embedLow
      rw [Dx.as_sum, eval₂_sum]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le (M2 i₁ k) _ _).trans (Finset.sup_le fun s _ ↦ ?_))
      rw [eval₂_monomial]
      refine (degreeOf_mul_le (M2 i₁ k) _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      refine (degreeOf_prod_le (M2 i₁ k) _ _).trans_eq (sum_eq_zero_of_le_zero fun v _ ↦ ?_)
      refine (degreeOf_pow_le (M2 i₁ k) _ _).trans ?_
      split_ifs with hvt
      · have hne : (⟨Fin.insertNth i₁ false v, lower4_of_ne_top i₁ hvt⟩ : Cube.InitialVertex 4) ≠ M2 i₁ k := fun h ↦ by
          have hbit := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val i₁) h
          simp only [Fin.insertNth_apply_same, M2] at hbit
          exact Bool.false_ne_true hbit
        rw [AllMinusAllDeg.degreeOf_X_of_ne hne, mul_zero]
      · rw [degreeOf_zero, mul_zero]
    rw [hW, degreeOf_mul_eq (hP_ne i₁) hW_ne, hP_deg1 i₁ k hki] at hlow_deg0
    omega
  · push Not at hnot_all
    let R_i (i : Fin 5) : R := (hnot_all i).choose
    have hQ_eq (i : Fin 5) : Q i = P_i i * R_i i := (hnot_all i).choose_spec
    have hR_ne (i : Fin 5) : R_i i ≠ 0 := fun h0 ↦ (hQ_spec i).2.2 (by rw [hQ_eq i, h0, mul_zero])
    have hRS_cross (i j : Fin 5) : R_i i * SForm Dx h1 j = R_i j * SForm Dx h1 i := by
      apply mul_left_cancel₀ (mul_ne_zero (hP_ne i) (hP_ne j))
      have h := hPQ_cross i j
      rw [hQ_eq i, hQ_eq j] at h
      linear_combination h
    -- Show `SForm Dx h1 0 ≠ 0`:
    have hS0_ne : SForm Dx h1 0 ≠ 0 := by
      intro hS0
      have hall : ∀ j : Fin 5, SForm Dx h1 j = 0 := fun j ↦ by
        have h := hRS_cross 0 j; rw [hS0, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (hR_ne 0)
      have hlow0 := embedLow_eq_sum_SForm hhb hM1 Dx 0
      have hsum0 : ∑ j ∈ Finset.univ.erase (0 : Fin 5), C (g (singV (ell 0 j))) * SForm Dx h1 j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]
      rw [hsum0, mul_zero] at hlow0
      exact embedLow_ne_zero hDx_ne htop_x 0 hlow0
    -- Compare total degrees: `(R_i 0).totalDegree < d = (SForm Dx h1 0).totalDegree`!
    have hS0_deg : (SForm Dx h1 0).totalDegree = d :=
      (SForm_isHomogeneous hDx_hom h1 0).totalDegree hS0_ne
    have hE0_deg : (embedUp g 0 Dy).totalDegree = d :=
      (embedUp_isHomogeneous hDy_hom g 0).totalDegree (hE_ne 0)
    have hP0_deg : 1 ≤ (P_i 0).totalDegree :=
      one_le_totalDegree_of_not_isUnit_mv (hP_ne 0) (hP_irr 0).not_isUnit
    have hR0_lt : (R_i 0).totalDegree < (SForm Dx h1 0).totalDegree := by
      have hE0_eq : embedUp g 0 Dy = (C αy * P_i 0) * (P_i 0 * R_i 0) := by
        rw [hE_fac 0, hQ_eq 0]
      have htd := congrArg MvPolynomial.totalDegree hE0_eq
      rw [hE0_deg, totalDegree_mul_eq_mv (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hαy) (hP_ne 0))
        (mul_ne_zero (hP_ne 0) (hR_ne 0)),
        totalDegree_mul_eq_mv (MvPolynomial.C_ne_zero.mpr hαy) (hP_ne 0),
        totalDegree_mul_eq_mv (hP_ne 0) (hR_ne 0), totalDegree_C, zero_add] at htd
      omega
    -- Factor out common factors of `R_i 0` and `SForm Dx h1 0`:
    obtain ⟨G', R0', S0', hR0_eq, hS0_eq, hcop'⟩ :=
      exists_coprime_quotients_mv (R_i 0) (SForm Dx h1 0) (hR_ne 0) hS0_ne
    have hG'_ne : G' ≠ 0 := fun h0 ↦ hS0_ne (by rw [hS0_eq, h0, zero_mul])
    have hR0'_ne : R0' ≠ 0 := fun h0 ↦ hR_ne 0 (by rw [hR0_eq, h0, mul_zero])
    have hS0'_ne : S0' ≠ 0 := fun h0 ↦ hS0_ne (by rw [hS0_eq, h0, mul_zero])
    have hS0'_deg : 1 ≤ S0'.totalDegree := by
      have h1 := totalDegree_mul_eq_mv hG'_ne hR0'_ne
      have h2 := totalDegree_mul_eq_mv hG'_ne hS0'_ne
      rw [← hR0_eq] at h1; rw [← hS0_eq] at h2; omega
    have hS0'_nu : ¬IsUnit S0' := by
      rintro ⟨u, hu⟩
      have h1 := totalDegree_mul_eq_mv u.isUnit.ne_zero u⁻¹.isUnit.ne_zero
      rw [Units.mul_inv, totalDegree_one, hu] at h1; omega
    obtain ⟨p, hp_irr, hp_dvd_S0'⟩ := exists_irreducible_dvd_of_not_isUnit_mv hS0'_ne hS0'_nu
    have hp_not_R0' : ¬(p ∣ R0') := fun hR ↦ hcop' p hp_irr hR hp_dvd_S0'
    have hp_dvd_all (j : Fin 5) : p ∣ SForm Dx h1 j := by
      have hcancel : R0' * SForm Dx h1 j = R_i j * S0' := by
        apply mul_left_cancel₀ hG'_ne
        calc G' * (R0' * SForm Dx h1 j) = (G' * R0') * SForm Dx h1 j := by ring
          _ = R_i 0 * SForm Dx h1 j := by rw [← hR0_eq]
          _ = R_i j * SForm Dx h1 0 := hRS_cross 0 j
          _ = G' * (R_i j * S0') := by rw [hS0_eq]; ring
      have hp_mul : p ∣ R0' * SForm Dx h1 j := by rw [hcancel]; exact dvd_mul_of_dvd_right hp_dvd_S0' _
      exact (hp_irr.prime.dvd_or_dvd hp_mul).resolve_left hp_not_R0'
    exact not_dvd_all_SForm hhb hM1 hDx_ne hbot_x htop_x hp_irr hp_dvd_all

/-- Branch `d = r` of `not_worldI_rank0_of_allDegCandidate`. -/
private theorem rank0_branch_d_eq_r [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} {d : ℕ} (hd_ge2 : 2 ≤ d)
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hvan_x : ∀ k < d, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    (hsing_y : ∀ v : Vertex 4, MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v P) = 0)
    {g h1 g_y : Vertex 4 → K}
    (hhb : h1 bot4V ≠ 0)
    (hM1 : singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0)
    (hg_bot : g bot4V = 0) (hg_w2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg_w3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    (hh1_def : h1 = fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)))
    (hgy_s_ne : ∀ k : Fin 4, g_y (singV k) ≠ 0)
    (hLam_ne : ∀ i j : Fin 5, i ≠ j → LambdaForm g_y i ≠ LambdaForm g_y j)
    (hDx_ne : homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) ≠ 0)
    (hDy_ne : homogPartBT d (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)) ≠ 0)
    (hSr_ne : (homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).support.Nonempty)
    (hsupp_eq : (homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).support =
      (homogPartBT d (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))).support)
    (hbot_x : (homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).degreeOf bot4V = 0)
    (htop_x : (homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).degreeOf top4V = 0)
    (hbot_y : (homogPartBT d (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))).degreeOf bot4V = 0)
    (htop_y : (homogPartBT d (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))).degreeOf top4V = 0)
    {A_poly B_poly : Fin 5 → ℕ → MvPolynomial (Cube.InitialVertex 4) K}
    (hA_eval : ∀ u₀ i n, MvPolynomial.eval u₀ (A_poly i n) =
      PowerSeries.coeff n (infUpASer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i))
    (hB_eval : ∀ u₀ i n, MvPolynomial.eval u₀ (B_poly i n) =
      PowerSeries.coeff n (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))))
    (hA0 : ∀ i, A_poly i 0 = 0) (hA1_p : ∀ i, A_poly i 1 = 0)
    (hAlt_d : ∀ i : Fin 5, ∀ k < d - 1, A_poly i k = 0)
    (hBlt_d : ∀ i : Fin 5, ∀ k < d, B_poly i k = 0)
    (hGI_r : ∀ i : Fin 5, C (MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P)) *
      (B_poly i d - LambdaForm g_y i * A_poly i (d - 1)) =
      embedUp g i (homogPartBT d (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))))
    (hB_r1_pole : 3 ≤ d → ∀ (u₀ : Cube.InitialVertex 4 → K) (s : K), s ≠ 0 → ∀ i : Fin 5,
      PowerSeries.coeff (d + 1) (genUpBSer P (xShift0 P x s) (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))) =
        PowerSeries.coeff (d + 1) (infUpBSer P x (fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X) i (x4Val P (shift4Val P x))) -
          s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval u₀ (LambdaForm g_y i * SForm (homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))) h1 i)) :
    False := by
  classical
  let x1 := shift4Val P x
  let c : K := x4Val P x1
  let αx : K := MvPolynomial.eval (midTriple x) (allDegAlpha P)
  let αy : K := MvPolynomial.eval (midTriple x1) (allDegAlpha P)
  let Dx := homogPartBT d (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  let Dy := homogPartBT d (shiftPolyBT (midProf (midTriple x1)) (botTopDisc P))
  have hDx_hom : Dx.IsHomogeneous d := homogPartBT_isHomogeneous d _
  have hDy_hom : Dy.IsHomogeneous d := homogPartBT_isHomogeneous d _
  let uLin (u₀ : Cube.InitialVertex 4 → K) : Cube.InitialVertex 4 → PowerSeries K :=
    fun M ↦ PowerSeries.C (u₀ M) * PowerSeries.X
  have huLin0 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (uLin u₀ M) = 0 := by simp [uLin]
  have huLin1 (u₀ : Cube.InitialVertex 4 → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 1 (uLin u₀ M) = u₀ M := by simp [uLin]
  have hy_eq : oneStepProfY P x c = splitProfX P x1 := by
    funext v; dsimp only [x1, c]
    rw [oneStepProfY_eq_weightFin5_bt, splitProfX_eq_weightFin5]
    dsimp only; generalize weightFin5 v = k; fin_cases k <;> simp [shift4Val]
  have hhalf_ne : ((1 : K)⁻¹ - (2 : K)⁻¹) * (αx ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ ?_) (inv_ne_zero (pow_ne_zero 2 hα))
    rw [inv_one, sub_eq_zero] at h0
    have h2 : (2 : K) = 1 := by simpa using congrArg Inv.inv h0.symm
    exact one_ne_zero (by linear_combination h2)
  -- Identity 1 (`[t^{2d - 1}]`): `B_poly i d * A_poly j (d - 1) = B_poly j d * A_poly i (d - 1)`!
  have hBA (i j : Fin 5) : B_poly i d * A_poly j (d - 1) = B_poly j d * A_poly i (d - 1) := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    have hA1' : MvPolynomial.eval (xShift0 P x 1) (allDegA P) ≠ 0 := by
      rw [eval_allDegA_xShift0 P hα 1]; exact mul_ne_zero hα one_ne_zero
    have hcr := congrArg (PowerSeries.coeff (2 * d - 1))
      (allDeg_oneStep_general_series_cross_eq hMA hc hA1' (uLin u₀) (huLin0 u₀) i j c)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcr
    have hsum_eq (a b : Fin 5) :
        ∑ p ∈ Finset.antidiagonal (2 * d - 1),
          PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x 1) (uLin u₀) a c) *
          PowerSeries.coeff p.2 (genUpASer P (xShift0 P x 1) (uLin u₀) b) =
        MvPolynomial.eval u₀ (B_poly a d) * MvPolynomial.eval u₀ (A_poly b (d - 1)) := by
      rw [Finset.sum_eq_single (d, d - 1)]
      · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x one_ne_zero (huLin0 u₀) a).1 d le_rfl,
          (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x one_ne_zero (huLin0 u₀) b).1 (d - 1) (by omega),
          ← hB_eval u₀ a d, ← hA_eval u₀ b (d - 1)]
      · intro p hp hne
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < d
        · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x one_ne_zero (huLin0 u₀) a).1 p.1 (by omega),
            ← hB_eval u₀ a p.1, hBlt_d a p.1 hp1, map_zero, zero_mul]
        · have hp2 : p.2 < d - 1 := by
            by_contra hge; push Not at hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x one_ne_zero (huLin0 u₀) b).1 p.2 (by omega),
            ← hA_eval u₀ b p.2, hAlt_d b p.2 hp2, map_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
    rw [hsum_eq i j, hsum_eq j i] at hcr
    simp only [map_mul]; exact hcr
  -- Identity 2 (`[t^{2d}]` `s⁻¹`-residue): `(B_i - Λ_j A_i) S_j = (B_j - Λ_i A_j) S_i`!
  have hBS (i j : Fin 5) :
      (B_poly i d - LambdaForm g_y j * A_poly i (d - 1)) * SForm Dx h1 j =
      (B_poly j d - LambdaForm g_y i * A_poly j (d - 1)) * SForm Dx h1 i := by
    refine MvPolynomial.funext fun u₀ ↦ ?_
    have hcr_s (s : K) (hs : s ≠ 0) :
        ∑ p ∈ Finset.antidiagonal (2 * d),
          PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) i c) *
          PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) j) =
        ∑ p ∈ Finset.antidiagonal (2 * d),
          PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) j c) *
          PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) i) := by
      have hAs : MvPolynomial.eval (xShift0 P x s) (allDegA P) ≠ 0 := by
        rw [eval_allDegA_xShift0 P hα s]; exact mul_ne_zero hα hs
      have h := congrArg (PowerSeries.coeff (2 * d))
        (allDeg_oneStep_general_series_cross_eq hMA hc hAs (uLin u₀) (huLin0 u₀) i j c)
      rwa [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
    have hdiff_s (a b : Fin 5) (s : K) (hs : s ≠ 0) :
        (∑ p ∈ Finset.antidiagonal (2 * d),
          PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) a c) *
          PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) b)) -
        (∑ p ∈ Finset.antidiagonal (2 * d),
          PowerSeries.coeff p.1 (infUpBSer P x (uLin u₀) a c) *
          PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) b)) =
        -(s⁻¹ * (αx ^ 2)⁻¹ * MvPolynomial.eval u₀ (B_poly a d * SForm Dx h1 b + LambdaForm g_y a * SForm Dx h1 a * A_poly b (d - 1))) := by
      rw [← Finset.sum_sub_distrib]
      by_cases hd2 : d = 2
      · subst hd2
        rw [Finset.sum_eq_single (2, 2)]
        · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x hs (huLin0 u₀) a).1 2 le_rfl,
            (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) b).2,
            ← hB_eval u₀ a 2, hA1_p b, mul_zero, add_zero, map_mul, eval_SForm]
          have hlow_eq (q : Fin 4) : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (uLin u₀ ⟨Fin.insertNth (b.succAbove q) false v, lower4_of_ne_top _ hv⟩) else 0) =
              (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth (b.succAbove q) false v, lower4_of_ne_top _ hv⟩ else 0) := by
            funext v; split_ifs with hv <;> [exact huLin1 u₀ _; rfl]
          simp_rw [hlow_eq]; rw [hh1_def]; dsimp only [αx, Dx]; ring
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < 2
          · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x hs (huLin0 u₀) a).1 p.1 (by omega),
              ← hB_eval u₀ a p.1, hBlt_d a p.1 hp1, map_zero, zero_mul, zero_mul, sub_self]
          · have hp2 : p.2 < 2 := by
              by_contra hge; push Not at hge; exact hne (Prod.ext (by omega) (by omega))
            have hAb0 : PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) b) = 0 := by
              rw [← hA_eval u₀ b p.2]
              interval_cases p.2
              · rw [hA0 b, map_zero]
              · rw [hA1_p b, map_zero]
            rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) b).1 p.2 hp2,
              hAb0, mul_zero, mul_zero, sub_self]
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      · have hd3 : 3 ≤ d := by omega
        have hpair_sub : (d, d) ∈ Finset.antidiagonal (2 * d) ∧ (d + 1, d - 1) ∈ Finset.antidiagonal (2 * d) :=
          ⟨Finset.mem_antidiagonal.mpr (by omega), Finset.mem_antidiagonal.mpr (by omega)⟩
        have hpair_ne : (d, d) ≠ (d + 1, d - 1) := by intro h; have := congrArg Prod.fst h; omega
        rw [← Finset.add_sum_erase _ _ hpair_sub.1,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpair_ne.symm, hpair_sub.2⟩)]
        have hrest0 : ∑ p ∈ (Finset.antidiagonal (2 * d)).erase (d, d) |>.erase (d + 1, d - 1),
            (PowerSeries.coeff p.1 (genUpBSer P (xShift0 P x s) (uLin u₀) a c) *
             PowerSeries.coeff p.2 (genUpASer P (xShift0 P x s) (uLin u₀) b) -
             PowerSeries.coeff p.1 (infUpBSer P x (uLin u₀) a c) *
             PowerSeries.coeff p.2 (infUpASer P x (uLin u₀) b)) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hne1 := Finset.ne_of_mem_erase hp
          have hne2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
          by_cases hp1 : p.1 < d
          · rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x hs (huLin0 u₀) a).1 p.1 (by omega),
              ← hB_eval u₀ a p.1, hBlt_d a p.1 hp1, map_zero, zero_mul, zero_mul, sub_self]
          · have hp2 : p.2 < d - 1 := by
              by_contra hge; push Not at hge
              by_cases h1' : p.1 = d
              · exact hne2 (Prod.ext h1' (by omega))
              · exact hne1 (Prod.ext (by omega) (by omega))
            rw [(coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) b).1 p.2 (by omega),
              ← hA_eval u₀ b p.2, hAlt_d b p.2 hp2, map_zero, mul_zero, mul_zero, sub_self]
        rw [hrest0, add_zero]
        rw [(coeff_genUpBSer_xShift0_le_r_succ hMA hΔ hα (by rw [hy_eq]; exact hsing_y) hd_ge2 hvan_x hs (huLin0 u₀) a).1 d le_rfl,
          (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) b).2,
          hB_r1_pole hd3 u₀ s hs a,
          (coeff_genUpASer_xShift0_le_r hMA hΔ hα (by omega) hvan_x hs (huLin0 u₀) b).1 (d - 1) (by omega),
          ← hB_eval u₀ a d, ← hA_eval u₀ b (d - 1)]
        have hlow_eq (q : Fin 4) : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (uLin u₀ ⟨Fin.insertNth (b.succAbove q) false v, lower4_of_ne_top _ hv⟩) else 0) =
            (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth (b.succAbove q) false v, lower4_of_ne_top _ hv⟩ else 0) := by
          funext v; split_ifs with hv <;> [exact huLin1 u₀ _; rfl]
        simp_rw [hlow_eq]
        dsimp only [uLin, c, x1, αx, Dx]
        simp only [map_add, map_mul, eval_SForm]
        rw [hh1_def]; ring
    have hcr1 := hcr_s 1 one_ne_zero; have hcr2 := hcr_s 2 (two_ne_zero (α := K))
    have hd1 := hdiff_s i j 1 one_ne_zero; have hd2 := hdiff_s i j 2 (two_ne_zero (α := K))
    have hd1' := hdiff_s j i 1 one_ne_zero; have hd2' := hdiff_s j i 2 (two_ne_zero (α := K))
    have hsub : ((1 : K)⁻¹ - (2 : K)⁻¹) * (αx ^ 2)⁻¹ *
        MvPolynomial.eval u₀ ((B_poly i d - LambdaForm g_y j * A_poly i (d - 1)) * SForm Dx h1 j -
          (B_poly j d - LambdaForm g_y i * A_poly j (d - 1)) * SForm Dx h1 i) = 0 := by
      simp only [map_sub, map_mul, map_add] at hd1 hd2 hd1' hd2' ⊢
      linear_combination -(hcr1 - hcr2) + (hd1 - hd2) - (hd1' - hd2')
    have h0 := (mul_eq_zero.mp hsub).resolve_left hhalf_ne
    simp only [map_sub, map_mul] at h0 ⊢
    exact sub_eq_zero.mp h0
  -- Split `∀ i, A_poly i (d - 1) = 0` vs `∃ i₀, A_poly i₀ (d - 1) ≠ 0`!
  by_cases hA_all0 : ∀ i : Fin 5, A_poly i (d - 1) = 0
  · have hcross_Up (i j : Fin 5) : embedUp g i Dy * SForm Dx h1 j = embedUp g j Dy * SForm Dx h1 i := by
      rw [← hGI_r i, ← hGI_r j, hA_all0 i, hA_all0 j, mul_zero, mul_zero, sub_zero, sub_zero]
      have h := hBS i j; rw [hA_all0 i, hA_all0 j, mul_zero, mul_zero, sub_zero, sub_zero] at h
      linear_combination C αy * h
    obtain ⟨κ, hκ⟩ := scalar_mul_of_SForm_cross_eq hhb hM1 hDx_ne hDx_hom hbot_x htop_x
      (fun i ↦ embedUp_isHomogeneous hDy_hom g i) hcross_Up
    exact not_D_y_eq_C_mul_SForm hhb hM1 hg_bot hg_w2 hg_w3 (by omega) hDx_hom
      hSr_ne hsupp_eq hbot_x htop_x hbot_y htop_y hκ
  · push Not at hA_all0
    exact rank0_d_eq_r_nonzero_A_absurd hhb hM1 hg_bot hg_w2 hg_w3 hgy_s_ne hLam_ne
      hDx_ne hDy_ne hDx_hom hDy_hom hbot_x htop_x hbot_y htop_y hα1 hGI_r hBA hBS hA_all0

/-- **Master World I Rank-0 Exclusion (`AllDegCandidate P`, ALL degrees `d ≤ 16`, `[CharZero K]`):**
proves `False` when `P` is a Rank-0 World I `AllDegCandidate`! -/
theorem not_worldI_rank0_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hCand : AllDegCandidate P)
    (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0_ne : wronskian0 P ≠ 0) (hA1 : clearedA1 P = 0) (_hB1 : clearedB1 P = 0)
    (hrank0 : ∀ x' : Fin 4 → K,
      MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x' (allDegA P) ≠ 0 →
      MvPolynomial.eval (midTriple (shift4Val P x')) (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval (midTriple x') (wronskian0 P) ≠ 0 →
      MvPolynomial.eval (midTriple (shift4Val P x')) (wronskian0 P) ≠ 0 →
      let g' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P)
      let h1' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))
      (∀ i : Fin 5, LFormK g' h1' i = 0) ∧
      (∀ k : Fin 4, h1' (singV k) = 0) ∧
      (∀ v : Vertex 4, weight v = 2 → g' v = 0) ∧
      (∀ q : Fin 4, g' (lagW3 q) = 0) ∧
      (∀ v : Vertex 4, weight v = 2 → h1' v = 0) ∧
      singletonBlock (fun q ↦ h1' (lagW3 q) / h1' bot4V) (fun k ↦ g' (singV k)) = 0) :
    False := by
  classical
  have hMA := hCand.multiAffine
  have hc := hCand.consistent
  obtain ⟨x, r, Sr, hSr_ne, hα, hA, hW0, hα1, hW01, hα2, hW02, hvan_x, hvan_y, hsupp_x, hsupp_y⟩ :=
    exists_generic_rank0_point hCand hα_ne hW0_ne
  obtain ⟨hL0_all, _, hg_w2, hg_w3, _, hM1⟩ := hrank0 x hα hA hα1 hW0 hW01
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  change ∀ v : Vertex 4, weight v = 2 → g v = 0 at hg_w2
  change ∀ q : Fin 4, g (lagW3 q) = 0 at hg_w3
  change singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0 at hM1
  let x1 := shift4Val P x
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  have hg_bot : g bot4V = 0 := by dsimp only [g]; rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hα, zero_div]
  obtain ⟨hsing_y, g_y, ay, ζy, hay_ne, hζy, hgy_bot, hgy_s, hgy_w2, hgy_w3, hHbot⟩ :=
    rank0_fullSingular_and_Hbot hMA hΔ hA1 hrank0 hα hα1 hW01 hα2 hW02
  obtain ⟨hQy0, hQy1, hHy_formula⟩ := rank0_grand_identity_derivs hMA hΔ hα1 hsing_y hHbot
  let Dx := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  let Dy := homogPartBT r (shiftPolyBT (midProf (midTriple x1)) (botTopDisc P))
  have hDx_ne : Dx ≠ 0 := MvPolynomial.support_nonempty.mp (hsupp_x.symm ▸ hSr_ne)
  have hDy_ne : Dy ≠ 0 := MvPolynomial.support_nonempty.mp (hsupp_y.symm ▸ hSr_ne)
  have hbot_x : Dx.degreeOf bot4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).1)
  have htop_x : Dx.degreeOf top4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).2)
  have hbot_y : Dy.degreeOf bot4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).1)
  have htop_y : Dy.degreeOf top4V = 0 :=
    degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).2)
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    interval_cases hr : r
    · exact hDy_ne (by dsimp only [Dy]; rw [hr]; exact hQy0)
    · exact hDy_ne (by dsimp only [Dy]; rw [hr]; exact hQy1)
  obtain ⟨A_poly, B_poly, hA_eval, hB_eval, hA0, hA1_p, hB0, hB1_p, hGI_at, hB_r1_pole⟩ :=
    rank0_symbolic_inf_polys hMA hΔ hA1 hr_ge2 hα hA hα1 hvan_x hvan_y hL0_all hsing_y
      hgy_bot hgy_w2 hgy_w3 hHbot hHy_formula
  have hex_d : ∃ m : ℕ, 2 ≤ m ∧ (m = r ∨ ∃ i : Fin 5, A_poly i (m - 1) ≠ 0 ∨ B_poly i m ≠ 0) :=
    ⟨r, hr_ge2, Or.inl rfl⟩
  let d : ℕ := Nat.find hex_d
  have hd_spec := Nat.find_spec hex_d
  have hd_ge2 : 2 ≤ d := hd_spec.1
  have hd_le_r : d ≤ r := Nat.find_min' hex_d ⟨hr_ge2, Or.inl rfl⟩
  have hAlt_d (i : Fin 5) (k : ℕ) (hk : k < d - 1) : A_poly i k = 0 := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact hA0 i
    · by_cases hk1 : k = 1
      · rw [hk1]; exact hA1_p i
      · by_contra hne
        exact Nat.find_min hex_d (show k + 1 < d by omega) ⟨by omega, Or.inr ⟨i, Or.inl (by simpa using hne)⟩⟩
  have hBlt_d (i : Fin 5) (k : ℕ) (hk : k < d) : B_poly i k = 0 := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact hB0 i
    · by_cases hk1 : k = 1
      · rw [hk1]; exact hB1_p i
      · by_contra hne
        exact Nat.find_min hex_d hk ⟨by omega, Or.inr ⟨i, Or.inr hne⟩⟩
  have hgy_s_ne (k : Fin 4) : g_y (singV k) ≠ 0 := by
    rw [hgy_s k]
    have hζy_ne : ζy ≠ 0 := fun h0 ↦ by rw [h0] at hζy; norm_num at hζy
    fin_cases k <;> simp [hay_ne, hζy_ne]
  have hLam_ne (i j : Fin 5) (hij : i ≠ j) : LambdaForm g_y i ≠ LambdaForm g_y j := by
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
      have : ∀ a b : Fin 5, ∃ k : Fin 5, k ≠ a ∧ k ≠ b := by decide
      exact this i j
    let m₀ : Fin 4 := ell i k
    have hM_eq : (Fin.insertNth i true (singV m₀) : Vertex 5) = fun t ↦ decide (t = i ∨ t = k) := by
      have : ∀ (a b : Fin 5), b ≠ a → (Fin.insertNth a true (singV (ell a b)) : Vertex 5) = fun t ↦ decide (t = a ∨ t = b) := by decide
      exact this i k hki
    have hw_lt : ∀ (a : Fin 5) (m : Fin 4), weight (Fin.insertNth a true (singV m) : Vertex 5) < 4 := by decide
    let M₀ : Cube.InitialVertex 4 := ⟨Fin.insertNth i true (singV m₀), hw_lt i m₀⟩
    intro heq
    have hc := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M₀ 1)) heq
    unfold LambdaForm at hc; rw [coeff_sum, coeff_sum] at hc
    have hLHS : ∑ m : Fin 4, (C (g_y (singV m)) * X (⟨Fin.insertNth i true (singV m), hw_lt i m⟩ : Cube.InitialVertex 4)).coeff (Finsupp.single M₀ 1) =
        g_y (singV m₀) := by
      rw [Finset.sum_eq_single m₀]
      · simp [M₀]
      · intro m _ hmm0
        rw [coeff_C_mul, coeff_X, ite_eq_right (fun h1' ↦ hmm0 (by
          have hM := Finsupp.single_left_inj one_ne_zero |>.mp h1'
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ Fin.removeNth i N.val) hM
          simp only [M₀, Fin.removeNth_insertNth] at this
          have hinj : Function.Injective singV := by decide
          exact hinj this)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
    have hRHS : ∑ m : Fin 4, (C (g_y (singV m)) * X (⟨Fin.insertNth j true (singV m), hw_lt j m⟩ : Cube.InitialVertex 4)).coeff (Finsupp.single M₀ 1) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [coeff_C_mul, coeff_X, ite_eq_right (fun h1' ↦ by
        have hM := Finsupp.single_left_inj one_ne_zero |>.mp h1'
        have hbit := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val j) hM
        simp only [Fin.insertNth_apply_same, M₀, hM_eq] at hbit
        have : j = i ∨ j = k := of_decide_eq_true hbit.symm
        rcases this with h | h
        · exact hij h.symm
        · exact hkj h.symm), mul_zero]
    rw [hLHS, hRHS] at hc
    exact hgy_s_ne m₀ hc
  rcases lt_or_eq_of_le hd_le_r with hd_lt | hd_eq
  · exact rank0_branch_d_lt_r hMA hc hΔ hr_ge2 hd_ge2 hd_lt hα hα1 hvan_x hsing_y
      hhb hM1 rfl hLam_ne hDx_ne htop_x hA_eval hB_eval hAlt_d hBlt_d hGI_at hB_r1_pole
      (hd_spec.2.resolve_left (ne_of_lt hd_lt))
  · have hAlt_r : ∀ i : Fin 5, ∀ k < r - 1, A_poly i k = 0 := fun i k hk ↦ hAlt_d i k (by omega)
    have hBlt_r : ∀ i : Fin 5, ∀ k < r, B_poly i k = 0 := fun i k hk ↦ hBlt_d i k (by omega)
    have hGI_r (i : Fin 5) : C (MvPolynomial.eval (midTriple x1) (allDegAlpha P)) *
        (B_poly i r - LambdaForm g_y i * A_poly i (r - 1)) = embedUp g i Dy := by
      have hgi := hGI_at i r hr_ge2 le_rfl (hAlt_r i) (hBlt_r i)
      rwa [ite_eq_left rfl] at hgi
    exact rank0_branch_d_eq_r hMA hc hΔ hr_ge2 hα hα1 hvan_x hsing_y
      hhb hM1 hg_bot hg_w2 hg_w3 rfl hgy_s_ne hLam_ne
      hDx_ne hDy_ne (hsupp_x.symm ▸ hSr_ne) (hsupp_x.trans hsupp_y.symm)
      hbot_x htop_x hbot_y htop_y hA_eval hB_eval hA0 hA1_p hAlt_r hBlt_r hGI_r hB_r1_pole

/-- **MASTER WORLD I CLOSURE THEOREM (`AllDegCandidate`, ALL degrees `d ≤ 16`, `[CharZero K]`):**
NO `AllDegCandidate P` over ANY characteristic-zero field `K` can live in World I
(`allDegAlpha P ≠ 0`, `allDegDisc P = 0`, `wronskian0 P ≠ 0`, `wronskian0 (complementPoly P) ≠ 0`,
`clearedAlpha1 P ≠ 0`, `clearedA1 P = 0`, `clearedB1 P = 0`)! -/
theorem not_worldI_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0 : wronskian0 P ≠ 0) (hW0R : wronskian0 (complementPoly P) ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0) :
    False := by
  obtain ⟨Q, hQ, hαQ, hΔQ, hW0Q, hα1Q, hA1Q, hB1Q, hrankQ⟩ :=
    exists_worldI_rank_le_one_of_worldI h hα hΔ hW0 hW0R hα1 hA1 hB1
  exact not_worldI_rank0_of_allDegCandidate hQ hαQ hΔQ hW0Q hA1Q hB1Q
    (fun x' hα' hA' hα1' hW0' hW0sh' ↦
      all_L_eq_zero_of_worldI_rank_le_one hQ hαQ hΔQ hA1Q hB1Q hrankQ hα' hA' hα1' hW0' hW0sh')

/-- **MASTER WORLD I CLOSURE THEOREM FOR `IsBHCCPoly P` (`d ≤ 16`, `[IsAlgClosed K] [CharZero K]`):** -/
theorem not_worldI_of_isBHCCPoly [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0 : wronskian0 P ≠ 0) (hW0R : wronskian0 (complementPoly P) ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0) :
    False :=
  not_worldI_of_allDegCandidate (allDegCandidate_of_isBHCCPoly h).1 hα hΔ hW0 hW0R hα1 hA1 hB1

end Rank0Main

end IntegrableSystems.BHCC.GlobalO1Branch2

end
