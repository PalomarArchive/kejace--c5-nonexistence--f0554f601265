module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2Main

/-!
# World II pole collapse forces full shifted vanishing

Let `P` be multiaffine with `α ≠ 0`, `Δ = αδ − βγ = 0` and `W₀(REV P) = 0` (equivalently
`α ∂₂γ − γ ∂₂α = 0`). If `P` is in pole collapse, `clearedAlpha1 P = 0`, then all four cleared
shifted coefficients vanish: `clearedBeta1 P = clearedGamma1 P = clearedDelta1 P = 0`
(`vanishAll1_of_clearedAlpha1_eq_zero`), hence `clearedA1 P = clearedB1 P = 0`.

Write `φ = −β/α` and `m* = (x₂, x₃, φ(x₁,x₂,x₃))`; pole collapse says `α(m*) = 0`.
* `W₀(P) = 0` (forced by pole collapse) gives `α(u)β(v) = β(u)α(v)` when `u, v` differ only in
  coordinate 0, and `W₀(REV P) = 0` gives `α(u)γ(v) = γ(u)α(v)` when they differ only in
  coordinate 2.
* `γ(m*) = 0` and, from `δ·α(·,·,b) = β·γ(·,·,b)`, `δ(m*) = 0` once `β(m*) = 0`.
* `β(m*)·α(a, x₃, φ) = 0`. If `α(a, x₃, φ) ≢ 0` this gives `β(m*) = 0`. Otherwise, for fixed `x₃`
  the values `φ(·, x₃)` lie in the finite root set of `α(a, x₃, ·)`, so `W₁ = 0` and
  `φ = f(x₃)` is univariate. Then `f = −b/a` in lowest terms, `β(m)·a(m₂) = α(m)·b(m₂)`, and
  `a(f(x₃)) ≠ 0` for all but finitely many `x₃` (coprimality), so again `β(m*) = 0`.

Consequence: `hypWorldIIRevPole` (the REV pole-escape residue is vacuous), and Subcase S2 is
equivalent to the full-shifted-vanishing case.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section S2Collapse

variable {K : Type*} [Field K]

private theorem eval_aeval_poly_s2c {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem eval_polyAeval_X_s2c {σ : Type*} (q : Polynomial K) (i : σ) (x : σ → K) :
    eval x (Polynomial.aeval (X i : MvPolynomial σ K) q) = q.eval (x i) := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih => simp [pow_succ]

private theorem poly_wronskian_prop_s2c [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial K), q.natDegree ≤ n →
      pα * q.derivative = q * pα.derivative →
      ∃ c : K, q = Polynomial.C c * pα := by
  intro n
  have hcast_sub (m : ℕ) (hm : 1 ≤ m) : (((m - 1 : ℕ) : K) + 1) = (m : K) := by
    exact_mod_cast Nat.sub_add_cancel hm
  induction n with
  | zero =>
    intro q hqn hq
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hqn
    rw [hqC, Polynomial.derivative_C, mul_zero] at hq
    by_cases hc0 : q.coeff 0 = 0
    · exact ⟨0, by rw [hqC, hc0, map_zero, zero_mul]⟩
    · have hpα'0 : pα.derivative = 0 :=
        (mul_eq_zero.mp hq.symm).resolve_left (by simp [hc0])
      have hpα_deg : pα.natDegree = 0 := by
        by_contra hd
        have h0' := congrArg (fun r ↦ r.coeff (pα.natDegree - 1)) hpα'0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), hcast_sub _ (Nat.pos_of_ne_zero hd)] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr hd) h0'
      have hpαC : pα = Polynomial.C (pα.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hpα_deg)
      have hα0ne : pα.coeff 0 ≠ 0 := fun h0 ↦ hpα (by rw [hpαC, h0, map_zero])
      refine ⟨q.coeff 0 / pα.coeff 0, ?_⟩
      conv_lhs => rw [hqC]
      conv_rhs => arg 2; rw [hpαC]
      rw [← map_mul, div_mul_cancel₀ _ hα0ne]
  | succ n ih =>
    intro q hqn hq
    by_cases hle : q.natDegree ≤ n
    · exact ih q hle hq
    · have hqdeg : q.natDegree = n + 1 := by omega
      have hqne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqdeg; omega
      have hqd_ne : q.derivative ≠ 0 := by
        intro h0
        have h0' := congrArg (fun r ↦ r.coeff n) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0'
        have hlc : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
        have hcast : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; rfl
        rw [hlc, hcast] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0'
      have hpα'ne : pα.derivative ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hq
        exact mul_ne_zero hpα hqd_ne hq
      have hpα_pos : 1 ≤ pα.natDegree := by
        by_contra h0
        have hpC := Polynomial.eq_C_of_natDegree_le_zero (by omega : pα.natDegree ≤ 0)
        exact hpα'ne (by rw [hpC, Polynomial.derivative_C])
      have hqd_deg : q.derivative.natDegree = q.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le q)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (by omega : q.natDegree ≠ 0))
      have hpd_deg : pα.derivative.natDegree = pα.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le pα)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr (by omega : pα.natDegree ≠ 0))
      have hlc_qd : q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hqd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        rfl
      have hlc_pd : pα.derivative.leadingCoeff = pα.leadingCoeff * (pα.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hpd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        rfl
      have hsame_deg : pα.natDegree = q.natDegree := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_qd, hlc_pd] at hlc
        have hsub : pα.leadingCoeff * q.leadingCoeff * ((q.natDegree : K) - (pα.natDegree : K)) = 0 := by
          linear_combination hlc
        have hlc_ne := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        exact (Nat.cast_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlc_ne))).symm
      let c₁ : K := q.leadingCoeff / pα.leadingCoeff
      let q₁ : Polynomial K := q - Polynomial.C c₁ * pα
      have hq₁_wr : pα * q₁.derivative = q₁ * pα.derivative := by
        simp only [q₁, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hq
      have hq₁_deg : q₁.natDegree ≤ n := by
        have hle_max : q₁.natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (le_of_eq hqdeg) ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
        by_contra hgt
        have hq₁_eq : q₁.natDegree = n + 1 := by omega
        have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq₁_eq; omega
        have hlc0 : q₁.coeff (n + 1) = 0 := by
          simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c₁]
          have h1 : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
          have h2 : pα.coeff (n + 1) = pα.leadingCoeff := by rw [← hqdeg, ← hsame_deg]; rfl
          rw [h1, h2, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hpα), sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
          (by rw [Polynomial.leadingCoeff, hq₁_eq]; exact hlc0)
      obtain ⟨c₂, hc₂⟩ := ih q₁ hq₁_deg hq₁_wr
      exact ⟨c₁ + c₂, by rw [map_add, add_mul]; linear_combination hc₂⟩

private theorem line_cross_s2c [CharZero K]
    {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (hwr : α * pderiv k β - β * pderiv k α = 0)
    (u v : Fin 3 → K) (huv : ∀ i : Fin 3, i ≠ k → u i = v i) :
    eval u α * eval v β = eval u β * eval v α := by
  let lineMap (x : Fin 3 → K) : Fin 3 → Polynomial K :=
    fun i ↦ if i = k then Polynomial.X else Polynomial.C (x i)
  let pα : Polynomial K := aeval (lineMap u) α
  let pβ : Polynomial K := aeval (lineMap u) β
  have hp_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval (lineMap u) G).eval t = eval (update u k t) G := by
    rw [eval_aeval_poly_s2c]
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    by_cases hik : i = k <;> simp [lineMap, hik, update]
  have hp_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval (lineMap u) G).derivative = aeval (lineMap u) (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hik : i = k
      · subst hik; simp [lineMap]; ring
      · simp [lineMap, hik]; ring
  have hwr_poly : pα * pβ.derivative = pβ * pα.derivative := by
    apply sub_eq_zero.mp
    rw [hp_deriv α, hp_deriv β, ← map_mul, ← map_mul, ← map_sub, hwr, map_zero]
  have hu_eq : update u k (u k) = u := update_eq_self k u
  have hv_eq : update u k (v k) = v := by
    funext i; by_cases hik : i = k
    · subst hik; simp
    · simp [hik, huv i hik]
  by_cases hpα0 : pα = 0
  · have h1 : eval u α = 0 := by rw [← hu_eq, ← hp_eval α (u k)]; change pα.eval (u k) = 0; rw [hpα0, Polynomial.eval_zero]
    have h2 : eval v α = 0 := by rw [← hv_eq, ← hp_eval α (v k)]; change pα.eval (v k) = 0; rw [hpα0, Polynomial.eval_zero]
    simp [h1, h2]
  · obtain ⟨c, hc⟩ := poly_wronskian_prop_s2c hpα0 pβ.natDegree pβ (le_refl _) hwr_poly
    have h1 : eval u β = c * eval u α := by
      have ha := congrArg (Polynomial.eval (u k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hu_eq] at ha
      exact ha
    have h2 : eval v β = c * eval v α := by
      have hb := congrArg (Polynomial.eval (v k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hv_eq] at hb
      exact hb
    rw [h1, h2]; ring


private theorem eval_aeval_mv_s2c {σ τ : Type*} (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K)
    (x : τ → K) : eval x (aeval f p) = eval (fun i ↦ eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- Along the `k`-line through `y`, if the values of `−β/α` lie in the root set of a nonzero
`pR`, then the `k`-Wronskian of `(α, β)` vanishes at `y`. -/
private theorem wronskian_eval_eq_zero_of_finite_values_s2c [Infinite K]
    {α β : MvPolynomial (Fin 3) K} (k : Fin 3) (y : Fin 3 → K) (hy : eval y α ≠ 0)
    (pR : Polynomial K) (hpR : pR ≠ 0)
    (hroots : ∀ t : K, eval (update y k t) α ≠ 0 →
      pR.eval (-(eval (update y k t) β) / eval (update y k t) α) = 0) :
    eval y (α * pderiv k β - β * pderiv k α) = 0 := by
  classical
  let line : Fin 3 → Polynomial K := fun i ↦ if i = k then Polynomial.X else Polynomial.C (y i)
  have hl_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval line G).eval t = eval (update y k t) G := by
    rw [eval_aeval_poly_s2c]
    exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by by_cases h : i = k <;> simp [line, h, update])
  have hl_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval line G).derivative = aeval line (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases h : i = k
      · subst h; simp [line]; ring
      · simp [line, h]; ring
  let pα : Polynomial K := aeval line α
  let pβ : Polynomial K := aeval line β
  have hpα_ne : pα ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (y k)) h0
    rw [hl_eval, update_eq_self, Polynomial.eval_zero] at hev
    exact hy hev
  let good : Set K := Set.univ \ (pα.roots.toFinset : Set K)
  have hgood_inf : good.Infinite :=
    Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet _)
  have hαt : ∀ t ∈ good, eval (update y k t) α ≠ 0 := by
    intro t ht h0
    apply ht.2
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpα_ne, Polynomial.IsRoot.def]
    rw [hl_eval]; exact h0
  let val : K → K := fun t ↦ -(eval (update y k t) β) / eval (update y k t) α
  have hfin : (pR.roots.toFinset : Set K).Finite := Finset.finite_toSet _
  have hcov : good ⊆ ⋃ c ∈ pR.roots.toFinset, {t ∈ good | val t = c} := by
    intro t ht
    have hmem : val t ∈ pR.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpR, Polynomial.IsRoot.def]
      exact hroots t (hαt t ht)
    exact Set.mem_biUnion (Finset.mem_coe.mpr hmem) ⟨ht, rfl⟩
  have hex : ∃ c ∈ pR.roots.toFinset, {t ∈ good | val t = c}.Infinite := by
    by_contra hall
    push Not at hall
    exact hgood_inf ((hfin.biUnion hall).subset hcov)
  obtain ⟨c, _, hinf_c⟩ := hex
  let pLin : Polynomial K := pβ + Polynomial.C c * pα
  have hpLin_zero : pLin = 0 := by
    by_contra hne
    have hsub : {t ∈ good | val t = c} ⊆ (pLin.roots.toFinset : Set K) := by
      rintro t ⟨htg, htc⟩
      have hα' := hαt t htg
      have hval : pLin.eval t = 0 := by
        simp only [pLin, pα, pβ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          hl_eval]
        simp only [val] at htc
        rw [← htc, div_mul_cancel₀ _ hα']; ring
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hval))
    exact hinf_c ((Finset.finite_toSet pLin.roots.toFinset).subset hsub)
  have hwr_poly : pα * pβ.derivative - pβ * pα.derivative = 0 := by
    have hpβ_eq : pβ = -(Polynomial.C c * pα) := eq_neg_of_add_eq_zero_left hpLin_zero
    rw [hpβ_eq, Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]; ring
  have h0 := congrArg (Polynomial.eval (y k)) hwr_poly
  simp only [pα, pβ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero,
    hl_deriv, hl_eval, update_eq_self] at h0
  simpa [map_sub, map_mul] using h0

/-- The shifted value `φ(x) = −β(x₁,x₂,x₃)/α(x₁,x₂,x₃)`. -/
private def phiS2c (α β : MvPolynomial (Fin 3) K) (x : Fin 4 → K) : K :=
  -(eval (midTriple x) β) / eval (midTriple x) α

/-- The shifted triple `m* = (x₂, x₃, φ(x))`. -/
private def msS2c (α β : MvPolynomial (Fin 3) K) (x : Fin 4 → K) : Fin 3 → K :=
  ![x 2, x 3, phiS2c α β x]

private theorem cross_update_s2c [CharZero K] {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (hwr : α * pderiv k β - β * pderiv k α = 0) (u : Fin 3 → K) (t : K) :
    eval u α * eval (update u k t) β = eval u β * eval (update u k t) α :=
  line_cross_s2c k hwr u (update u k t) (fun _ hi ↦ (update_of_ne hi t u).symm)

private theorem exists_point_ne_zero_s2c [Infinite K] {α : MvPolynomial (Fin 3) K}
    (hα : α ≠ 0) : ∃ p : Fin 3 → K, eval p α ≠ 0 :=
  CubeType.exists_eval_ne_zero_iff.mpr hα

private theorem poly_exists_eval_ne_zero_s2c [Infinite K] {q : Polynomial K} (hq : q ≠ 0) :
    ∃ t : K, q.eval t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
  refine ⟨t, fun h0 ↦ ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]; exact h0

/-- **Core: the `β`-part.** Under pole collapse with `W₀ = 0`, `β(m*) = 0` on the nonzero locus
of a nonzero polynomial. -/
private theorem core_beta_s2c [CharZero K] {α β : MvPolynomial (Fin 3) K}
    (hα : α ≠ 0) (hW0 : α * pderiv 0 β - β * pderiv 0 α = 0)
    (hpole : ∀ x : Fin 4 → K, eval (midTriple x) α ≠ 0 → eval (msS2c α β x) α = 0) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ x : Fin 4 → K, eval x g ≠ 0 →
      eval (midTriple x) α ≠ 0 ∧ eval (msS2c α β x) β = 0 := by
  classical
  obtain ⟨p0, hp0⟩ := exists_point_ne_zero_s2c hα
  have hp0e : (![p0 0, p0 1, p0 2] : Fin 3 → K) = p0 := by funext i; fin_cases i <;> rfl
  set a := p0 0
  set s0 := p0 1
  set t0 := p0 2
  have hmidα_ne : rename (Fin.succ : Fin 3 → Fin 4) α ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  have hmid (x : Fin 4 → K) : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by
    funext i; fin_cases i <;> rfl
  have hev_mid (x : Fin 4 → K) (G : MvPolynomial (Fin 3) K) :
      eval x (rename Fin.succ G) = eval (midTriple x) G := by rw [eval_rename, hmid]
  -- `H(x) = α(mid x)^N · α(a, x₃, φ(x))`.
  let F : MvPolynomial (Fin 5) K := aeval (![C a, X 3, X 4] : Fin 3 → MvPolynomial (Fin 5) K) α
  let H : MvPolynomial (Fin 4) K := clearX4 α β F
  have hH_eval (x : Fin 4 → K) (hx : eval (midTriple x) α ≠ 0) :
      eval x H = eval (midTriple x) α ^ F.totalDegree * eval ![a, x 3, phiS2c α β x] α := by
    simp only [H]
    rw [eval_clearX4 α β F x hx, eval_aeval_mv_s2c]
    congr 1
    exact congrArg (fun v ↦ eval v α) (funext fun i ↦ by fin_cases i <;> simp [phiS2c])
  by_cases hH : H ≠ 0
  · -- Good case: `α(a, x₃, φ) ≢ 0`.
    refine ⟨rename Fin.succ α * H, mul_ne_zero hmidα_ne hH, fun x hx ↦ ?_⟩
    rw [map_mul, hev_mid] at hx
    have hx0 := left_ne_zero_of_mul hx
    have hxH := right_ne_zero_of_mul hx
    rw [hH_eval x hx0] at hxH
    have hαa := right_ne_zero_of_mul hxH
    refine ⟨hx0, ?_⟩
    have hcr := cross_update_s2c 0 hW0 (msS2c α β x) a
    have hupd : update (msS2c α β x) 0 a = ![a, x 3, phiS2c α β x] := by
      funext i; fin_cases i <;> simp [msS2c, update]
    rw [hupd, hpole x hx0, zero_mul] at hcr
    exact (mul_eq_zero.mp hcr.symm).resolve_right hαa
  push Not at hH
  have hpoleA : ∀ x : Fin 4 → K, eval (midTriple x) α ≠ 0 →
      eval ![a, x 3, phiS2c α β x] α = 0 := by
    intro x hx
    have h0 := congrArg (MvPolynomial.eval x) hH
    rw [hH_eval x hx, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
  -- Hence `W₁ = 0`: `φ` depends only on `x₃`.
  have hW1 : α * pderiv 1 β - β * pderiv 1 α = 0 := by
    let hA : MvPolynomial (Fin 4) K := aeval (![C a, X 3, C t0] : Fin 3 → MvPolynomial (Fin 4) K) α
    have hA_eval (x : Fin 4 → K) : eval x hA = eval ![a, x 3, t0] α := by
      simp only [hA]; rw [eval_aeval_mv_s2c]
      exact congrArg (fun v ↦ eval v α) (funext fun i ↦ by fin_cases i <;> simp)
    have hA_ne : hA ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval ![0, 0, 0, s0]) h0
      rw [hA_eval, map_zero] at this
      apply hp0; rw [← hp0e]; simpa using this
    have hW1_4 : rename (Fin.succ : Fin 3 → Fin 4) (α * pderiv 1 β - β * pderiv 1 α) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hmidα_ne hA_ne)
        fun x hx ↦ ?_
      rw [map_mul, hev_mid, hA_eval] at hx
      have hx0 := left_ne_zero_of_mul hx
      have hxA := right_ne_zero_of_mul hx
      rw [hev_mid]
      let pR : Polynomial K :=
        aeval (![Polynomial.C a, Polynomial.C (x 3), Polynomial.X] : Fin 3 → Polynomial K) α
      have hpR_eval (t : K) : pR.eval t = eval ![a, x 3, t] α := by
        simp only [pR]; rw [eval_aeval_poly_s2c]
        exact congrArg (fun v ↦ eval v α) (funext fun i ↦ by fin_cases i <;> simp)
      have hpR_ne : pR ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval t0) h0
        rw [hpR_eval, Polynomial.eval_zero] at this
        exact hxA this
      refine wronskian_eval_eq_zero_of_finite_values_s2c 1 (midTriple x) hx0 pR hpR_ne
        fun t ht ↦ ?_
      have hupd : update (midTriple x) 1 t = midTriple (update x 2 t) := by
        funext i; fin_cases i <;> simp [midTriple, update]
      rw [hupd] at ht ⊢
      rw [hpR_eval]
      have := hpoleA (update x 2 t) ht
      simpa [phiS2c] using this
    exact (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3))
      (by rw [hW1_4, map_zero])
  -- Univariate profile `f(t) = −Bp(t)/A(t)` and its reduced form `−b'/a'`.
  let A : Polynomial K :=
    aeval (![Polynomial.C a, Polynomial.C s0, Polynomial.X] : Fin 3 → Polynomial K) α
  let Bp : Polynomial K :=
    aeval (![Polynomial.C a, Polynomial.C s0, Polynomial.X] : Fin 3 → Polynomial K) β
  have hAB_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval (![Polynomial.C a, Polynomial.C s0, Polynomial.X] : Fin 3 → Polynomial K) G).eval t =
        eval ![a, s0, t] G := by
    rw [eval_aeval_poly_s2c]
    exact congrArg (fun v ↦ eval v G) (funext fun i ↦ by fin_cases i <;> simp)
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval t0) h0
    rw [hAB_eval, Polynomial.eval_zero] at this
    exact hp0 (by rw [← hp0e]; exact this)
  let L : Polynomial K →ₐ[K] MvPolynomial (Fin 3) K := Polynomial.aeval (X 2)
  have hL_eval (q : Polynomial K) (m : Fin 3 → K) : eval m (L q) = q.eval (m 2) :=
    eval_polyAeval_X_s2c q 2 m
  have hL_ne {q : Polynomial K} (hq : q ≠ 0) : L q ≠ 0 := by
    obtain ⟨t, ht⟩ := poly_exists_eval_ne_zero_s2c hq
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ t)) h0
    rw [hL_eval, map_zero] at this
    exact ht this
  -- `β · A(m₂) = α · Bp(m₂)` as polynomials.
  have hE : β * L A - α * L Bp = 0 := by
    let αa : MvPolynomial (Fin 3) K :=
      aeval (![C a, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) α
    have hαa_eval (m : Fin 3 → K) : eval m αa = eval (update m 0 a) α := by
      simp only [αa]; rw [eval_aeval_mv_s2c]
      exact congrArg (fun v ↦ eval v α) (funext fun i ↦ by fin_cases i <;> simp [update])
    have hαa_ne : αa ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval p0) h0
      rw [hαa_eval, map_zero] at this
      exact hp0 (by rwa [update_eq_self] at this)
    have hprod : αa * (β * L A - α * L Bp) = 0 := by
      apply MvPolynomial.funext
      intro m
      have hw' : (![a, s0, m 2] : Fin 3 → K) = update (update m 0 a) 1 s0 := by
        funext i; fin_cases i <;> simp [update]
      simp only [map_mul, map_sub, map_zero, hαa_eval, hL_eval, hAB_eval, hw', A, Bp]
      have cr0 := cross_update_s2c 0 hW0 m a
      have cr1 := cross_update_s2c 1 hW1 (update m 0 a) s0
      linear_combination (-(eval m α)) * cr1 + (-(eval (update (update m 0 a) 1 s0) α)) * cr0
    exact (mul_eq_zero.mp hprod).resolve_left hαa_ne
  let g0 : Polynomial K := GCDMonoid.gcd Bp A
  have hg0 : g0 ≠ 0 := gcd_ne_zero_of_right hA_ne
  let a' : Polynomial K := A / g0
  let b' : Polynomial K := Bp / g0
  have hAa : A = g0 * a' :=
    (EuclideanDomain.mul_div_cancel' hg0 (GCDMonoid.gcd_dvd_right Bp A)).symm
  have hBb : Bp = g0 * b' :=
    (EuclideanDomain.mul_div_cancel' hg0 (GCDMonoid.gcd_dvd_left Bp A)).symm
  have hcop : IsCoprime b' a' := isCoprime_div_gcd_div_gcd hA_ne
  have ha'_ne : a' ≠ 0 := fun h0 ↦ hA_ne (by rw [hAa, h0, mul_zero])
  have hE' : β * L a' - α * L b' = 0 := by
    have : L g0 * (β * L a' - α * L b') = 0 := by
      rw [← hE, hAa, hBb, map_mul, map_mul]; ring
    exact (mul_eq_zero.mp this).resolve_left (hL_ne hg0)
  have hI (m : Fin 3 → K) : eval m β * a'.eval (m 2) = eval m α * b'.eval (m 2) := by
    have := congrArg (MvPolynomial.eval m) hE'
    simp only [map_sub, map_mul, map_zero, hL_eval] at this
    exact sub_eq_zero.mp this
  -- `a'(f(x₃)) ≠ 0` off a finite set of `x₃`.
  have hfac_ne : ∀ r ∈ a'.roots.toFinset, b' + Polynomial.C r * a' ≠ 0 := by
    intro r hr h0
    have hdvd : a' ∣ b' := ⟨-Polynomial.C r, by linear_combination h0⟩
    have hunit : IsUnit a' := hcop.isUnit_of_dvd' hdvd (dvd_refl a')
    obtain ⟨c, hc, hca⟩ := Polynomial.isUnit_iff.mp hunit
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ha'_ne, Polynomial.IsRoot.def, ← hca,
      Polynomial.eval_C] at hr
    exact hc.ne_zero hr
  let q : Polynomial K := a' * ∏ r ∈ a'.roots.toFinset, (b' + Polynomial.C r * a')
  have hq_ne : q ≠ 0 := mul_ne_zero ha'_ne (Finset.prod_ne_zero_iff.mpr hfac_ne)
  let gq : MvPolynomial (Fin 4) K := Polynomial.aeval (X 3) q
  have hgq_eval (x : Fin 4 → K) : eval x gq = q.eval (x 3) := eval_polyAeval_X_s2c q 3 x
  have hgq_ne : gq ≠ 0 := by
    obtain ⟨t, ht⟩ := poly_exists_eval_ne_zero_s2c hq_ne
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ t)) h0
    rw [hgq_eval, map_zero] at this
    exact ht this
  refine ⟨rename Fin.succ α * gq, mul_ne_zero hmidα_ne hgq_ne, fun x hx ↦ ?_⟩
  rw [map_mul, hev_mid, hgq_eval] at hx
  have hx0 := left_ne_zero_of_mul hx
  have hxq := right_ne_zero_of_mul hx
  simp only [q, Polynomial.eval_mul, Polynomial.eval_prod] at hxq
  have hxa' := left_ne_zero_of_mul hxq
  have hxprod := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hxq)
  refine ⟨hx0, ?_⟩
  have hmid2 : midTriple x 2 = x 3 := rfl
  have hφ : phiS2c α β x = -(b'.eval (x 3)) / a'.eval (x 3) := by
    have := hI (midTriple x)
    rw [hmid2] at this
    simp only [phiS2c]
    rw [div_eq_div_iff hx0 hxa']
    linear_combination -this
  have hφa : a'.eval (phiS2c α β x) ≠ 0 := by
    intro h0
    have hr : phiS2c α β x ∈ a'.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ha'_ne]; exact h0
    apply hxprod _ hr
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hφ]
    field_simp
    ring
  have h := hI (msS2c α β x)
  have hms2 : msS2c α β x 2 = phiS2c α β x := rfl
  rw [hms2, hpole x hx0, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hφa

/-- **Core.** Under pole collapse with `Δ = 0`, `W₀ = 0` and `W₂(γ) = 0`, the shifted
`β, γ, δ` all vanish on the nonzero locus of a nonzero polynomial. -/
private theorem core_s2c [CharZero K] {α β γ δ : MvPolynomial (Fin 3) K}
    (hα : α ≠ 0) (hΔ : α * δ - β * γ = 0)
    (hW0 : α * pderiv 0 β - β * pderiv 0 α = 0)
    (hW2 : α * pderiv 2 γ - γ * pderiv 2 α = 0)
    (hpole : ∀ x : Fin 4 → K, eval (midTriple x) α ≠ 0 → eval (msS2c α β x) α = 0) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ x : Fin 4 → K, eval x g ≠ 0 →
      eval (midTriple x) α ≠ 0 ∧ eval (msS2c α β x) β = 0 ∧
      eval (msS2c α β x) γ = 0 ∧ eval (msS2c α β x) δ = 0 := by
  classical
  obtain ⟨gβ, hgβ, hβ⟩ := core_beta_s2c hα hW0 hpole
  obtain ⟨p0, hp0⟩ := exists_point_ne_zero_s2c hα
  have hp0e : (![p0 0, p0 1, p0 2] : Fin 3 → K) = p0 := by funext i; fin_cases i <;> rfl
  set t0 := p0 2
  let gΓ : MvPolynomial (Fin 4) K := aeval (![X 2, X 3, C t0] : Fin 3 → MvPolynomial (Fin 4) K) α
  have hgΓ_eval (x : Fin 4 → K) : eval x gΓ = eval ![x 2, x 3, t0] α := by
    simp only [gΓ]; rw [eval_aeval_mv_s2c]
    exact congrArg (fun v ↦ eval v α) (funext fun i ↦ by fin_cases i <;> simp)
  have hgΓ_ne : gΓ ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![0, 0, p0 0, p0 1]) h0
    rw [hgΓ_eval, map_zero] at this
    apply hp0; rw [← hp0e]; simpa using this
  -- `δ · α(·,·,t₀) = β · γ(·,·,t₀)` as polynomials.
  have hD (u : Fin 3 → K) :
      eval u δ * eval (update u 2 t0) α = eval u β * eval (update u 2 t0) γ := by
    let Γ3 : MvPolynomial (Fin 3) K := aeval (![X 0, X 1, C t0] : Fin 3 → MvPolynomial (Fin 3) K) α
    let G3 : MvPolynomial (Fin 3) K := aeval (![X 0, X 1, C t0] : Fin 3 → MvPolynomial (Fin 3) K) γ
    have h3 (G : MvPolynomial (Fin 3) K) (m : Fin 3 → K) :
        eval m (aeval (![X 0, X 1, C t0] : Fin 3 → MvPolynomial (Fin 3) K) G) =
          eval (update m 2 t0) G := by
      rw [eval_aeval_mv_s2c]
      exact congrArg (fun v ↦ eval v G) (funext fun i ↦ by fin_cases i <;> simp [update])
    have hpoly : α * (δ * Γ3 - β * G3) = 0 := by
      apply MvPolynomial.funext
      intro m
      simp only [map_mul, map_sub, map_zero, Γ3, G3, h3]
      have hΔm := congrArg (MvPolynomial.eval m) hΔ
      simp only [map_sub, map_mul, map_zero] at hΔm
      have cr2 := cross_update_s2c 2 hW2 m t0
      linear_combination (eval (update m 2 t0) α) * hΔm - (eval m β) * cr2
    have hpoly' := (mul_eq_zero.mp hpoly).resolve_left hα
    have := congrArg (MvPolynomial.eval u) hpoly'
    simp only [map_mul, map_sub, map_zero, Γ3, G3, h3] at this
    exact sub_eq_zero.mp this
  refine ⟨gβ * gΓ, mul_ne_zero hgβ hgΓ_ne, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  obtain ⟨hx0, hβx⟩ := hβ x (left_ne_zero_of_mul hx)
  have hxΓ := right_ne_zero_of_mul hx
  rw [hgΓ_eval] at hxΓ
  have hupd : update (msS2c α β x) 2 t0 = ![x 2, x 3, t0] := by
    funext i; fin_cases i <;> simp [msS2c, update]
  have hαms := hpole x hx0
  refine ⟨hx0, hβx, ?_, ?_⟩
  · have cr2 := cross_update_s2c 2 hW2 (msS2c α β x) t0
    rw [hupd, hαms, zero_mul] at cr2
    exact (mul_eq_zero.mp cr2.symm).resolve_right hxΓ
  · have h := hD (msS2c α β x)
    rw [hupd, hβx, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hxΓ

private theorem wronskian2_gamma_of_rev_s2c {P : MvPolynomial (Vertex 4) K}
    (hW0R : wronskian0 (complementPoly P) = 0) :
    allDegAlpha P * pderiv 2 (allDegGamma P) - allDegGamma P * pderiv 2 (allDegAlpha P) = 0 := by
  have hpderiv_rev (G : MvPolynomial (Fin 3) K) :
      pderiv (0 : Fin 3) (rename Fin.rev G) = rename Fin.rev (pderiv 2 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
      fin_cases i <;> simp
  unfold wronskian0 at hW0R
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, hpderiv_rev, hpderiv_rev,
    ← map_mul, ← map_mul, ← map_sub] at hW0R
  exact (MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using hW0R)

/-- **World II pole collapse forces full shifted vanishing.** If `α ≠ 0`, `Δ = 0`,
`W₀(REV P) = 0` and `clearedAlpha1 P = 0`, then `clearedBeta1 P = clearedGamma1 P =
clearedDelta1 P = 0`. -/
theorem vanishAll1_of_clearedAlpha1_eq_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) (hα1 : clearedAlpha1 P = 0) :
    clearedBeta1 P = 0 ∧ clearedGamma1 P = 0 ∧ clearedDelta1 P = 0 := by
  have hW0 := wronskian0_eq_zero_of_clearedAlpha1_eq_zero hα hα1
  have hW2 := wronskian2_gamma_of_rev_s2c hW0R
  have hsh (x : Fin 4 → K) :
      midTriple (shift4Val P x) = msS2c (allDegAlpha P) (allDegBeta P) x := by
    funext i; fin_cases i <;> rfl
  have hpole : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
      eval (msS2c (allDegAlpha P) (allDegBeta P) x) (allDegAlpha P) = 0 := by
    intro x hx
    have h0 := congrArg (MvPolynomial.eval x) hα1
    rw [eval_clearedAlpha1 P x hx, map_zero, hsh] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx)
  have hΔ' : allDegAlpha P * allDegDelta P - allDegBeta P * allDegGamma P = 0 := hΔ
  obtain ⟨g, hg, hprop⟩ := core_s2c hα hΔ' hW0 hW2 hpole
  refine ⟨?_, ?_, ?_⟩
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    obtain ⟨hx0, hb, _, _⟩ := hprop x hx
    rw [eval_clearedBeta1 P x hx0, hsh, hb, mul_zero]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    obtain ⟨hx0, _, hc, _⟩ := hprop x hx
    rw [eval_clearedGamma1 P x hx0, hsh, hc, mul_zero]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    obtain ⟨hx0, _, _, hd⟩ := hprop x hx
    rw [eval_clearedDelta1 P x hx0, hsh, hd, mul_zero]

/-- **World II pole collapse lies in the shifted-product stratum:** under the hypotheses of
`vanishAll1_of_clearedAlpha1_eq_zero`, `clearedA1 P = 0 ∧ clearedB1 P = 0`. -/
theorem clearedA1_clearedB1_eq_zero_of_clearedAlpha1_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) (hα1 : clearedAlpha1 P = 0) :
    clearedA1 P = 0 ∧ clearedB1 P = 0 := by
  obtain ⟨hb, hg, hd⟩ := vanishAll1_of_clearedAlpha1_eq_zero hα hΔ hW0R hα1
  exact clearedA1_clearedB1_eq_zero_of_vanishAll1 hα hα1 hb hg hd

end S2Collapse

end IntegrableSystems.BHCC.GlobalO1Branch2W2
