module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2PoleBlowup

/-!
# World II: the independent pole stratum is empty at generic pole triples (lane L7g)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`.

Let `P` be multiaffine with vanishing cross polynomials, `allDegDisc P = 0` and
`wronskian0 (complementPoly P) = 0` (the hypotheses of World II; `P` need not be in S2). Write the
layer polynomial as `F = α (x₀ − ψ(x₁, x₂)) (x₄ − φ)`.

* `GenericPoleTriple P x₀ x₁ x₂`: `x₀ = ψ(x₁, x₂)`, computed at some `t₀` with `α(x₁, x₂, t₀) ≠ 0`.
* `poleTriple_of_genericPoleTriple`: a generic pole triple is a pole triple (`PoleTriple`).
* `topPropAt_all_or_eval_eq_zero_of_genericPole` (density step): if a polynomial condition
  `M(x₀, x₁, x₂, x₃) ≠ 0` at generic pole triples implies `TopPropAt P x₁ x₂ x₃`, then `M` vanishes
  at all generic pole triples, or `TopPropAt` holds at every triple.
* `diagTaylor1Vec_minor_eq_zero_of_genericPoleTriple`: **at every generic pole triple and every
  `x₃`, the order-1 diagonal derivative vectors of `topA` and `topB` are proportional.**

Proof of the last statement. If a minor is nonzero at one generic pole triple, the order-1
blow-up (`topPropAt_of_poleTriple_of_minor_ne_zero`) gives `TopPropAt P x₁ x₂ x₃` on a dense set
of triples `(x₁, x₂, x₃)`, hence at every triple, in particular at the pole triple
`(x₀, x₁, x₂)` itself. Differentiating the proportionality of `topA P x₀ x₁ x₂` and
`topB P x₀ x₁ x₂` at the diagonal gives that the minor is zero.

Consequence for the split of lane L7f (`hypWorldIIS2_of_pole_split`): the residual
`HypWorldIIS2PoleIndep` is needed only at pole triples `(x₀, x₁, x₂)` with
`α(x₁, x₂, ·) ≡ 0` (`HypWorldIIS2PoleIndepExc`, `hypWorldIIS2_of_pole_split_exc`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section GenericPole

variable {K : Type*} [Field K]

/-! ### Private copies of the line cross identity of `World2S2Collapse` -/

private theorem eval_aeval_poly_pg {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem poly_wronskian_prop_pg [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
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

private theorem line_cross_pg [CharZero K]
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
    rw [eval_aeval_poly_pg]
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
  · obtain ⟨c, hc⟩ := poly_wronskian_prop_pg hpα0 pβ.natDegree pβ (le_refl _) hwr_poly
    have h1 : eval u β = c * eval u α := by
      have ha := congrArg (Polynomial.eval (u k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hu_eq] at ha
      exact ha
    have h2 : eval v β = c * eval v α := by
      have hb := congrArg (Polynomial.eval (v k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hv_eq] at hb
      exact hb
    rw [h1, h2]; ring


private theorem wronskian2_gamma_of_rev_pg {P : MvPolynomial (Vertex 4) K}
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


/-! ### Generic pole triples -/

private theorem eval_allDegA_pg (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_pg (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- `(x₀, x₁, x₂)` is a generic pole triple of `P`: for some `t₀` with `α(x₁, x₂, t₀) ≠ 0`, the
layer slope `A(x₀, x₁, x₂, t₀) = α(x₁, x₂, t₀) x₀ + γ(x₁, x₂, t₀)` vanishes. In World II this
says `x₀ = ψ(x₁, x₂)`. -/
def GenericPoleTriple (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) : Prop :=
  ∃ t₀ : K, eval ![x₁, x₂, t₀] (allDegAlpha P) ≠ 0 ∧
    x₀ * eval ![x₁, x₂, t₀] (allDegAlpha P) + eval ![x₁, x₂, t₀] (allDegGamma P) = 0

/-- The layer slope and the layer constant term vanish along a generic pole triple, for every
weight-3 value. Uses `Δ = 0` and the `γ` cross identity of `W₀(REV P) = 0`. -/
theorem allDegA_allDegB_eq_zero_of_genericPoleTriple [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (h : GenericPoleTriple P x₀ x₁ x₂) (t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) = 0 ∧ eval ![x₀, x₁, x₂, t] (allDegB P) = 0 := by
  obtain ⟨t₀, hα0, hx0⟩ := h
  have hW2 := wronskian2_gamma_of_rev_pg hW0R
  have hcr (s : K) : eval ![x₁, x₂, t₀] (allDegAlpha P) * eval ![x₁, x₂, s] (allDegGamma P) =
      eval ![x₁, x₂, t₀] (allDegGamma P) * eval ![x₁, x₂, s] (allDegAlpha P) :=
    line_cross_pg 2 hW2 _ _ (by intro i hi; fin_cases i <;> simp_all)
  have hA (s : K) : eval ![x₁, x₂, s] (allDegAlpha P) * x₀ + eval ![x₁, x₂, s] (allDegGamma P) = 0 := by
    have h0 : eval ![x₁, x₂, t₀] (allDegAlpha P) *
        (eval ![x₁, x₂, s] (allDegAlpha P) * x₀ + eval ![x₁, x₂, s] (allDegGamma P)) = 0 := by
      linear_combination hcr s + eval ![x₁, x₂, s] (allDegAlpha P) * hx0
    exact (mul_eq_zero.mp h0).resolve_left hα0
  refine ⟨by rw [eval_allDegA_pg]; exact hA t, ?_⟩
  rw [eval_allDegB_pg]
  -- univariate polynomials along the line `s ↦ (x₁, x₂, s)`
  let lineMap : Fin 3 → Polynomial K := ![Polynomial.C x₁, Polynomial.C x₂, Polynomial.X]
  have hp_eval (G : MvPolynomial (Fin 3) K) (s : K) :
      (aeval lineMap G).eval s = eval ![x₁, x₂, s] G := by
    rw [eval_aeval_poly_pg]
    exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp [lineMap])
  let pα : Polynomial K := aeval lineMap (allDegAlpha P)
  let pB : Polynomial K :=
    aeval lineMap (allDegBeta P) * Polynomial.C x₀ + aeval lineMap (allDegDelta P)
  have hprod : pα * pB = 0 := by
    apply Polynomial.funext
    intro s
    have hΔs := congrArg (MvPolynomial.eval ![x₁, x₂, s]) hΔ
    simp only [allDegDisc, map_sub, map_mul, map_zero] at hΔs
    simp only [pα, pB, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, hp_eval,
      Polynomial.eval_zero]
    linear_combination hΔs + eval ![x₁, x₂, s] (allDegBeta P) * hA s
  have hpα : pα ≠ 0 := by
    intro h0
    apply hα0
    rw [← hp_eval (allDegAlpha P) t₀]
    change pα.eval t₀ = 0
    rw [h0, Polynomial.eval_zero]
  have hpB : pB = 0 := (mul_eq_zero.mp hprod).resolve_left hpα
  have := congrArg (Polynomial.eval t) hpB
  simpa only [pB, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, hp_eval,
    Polynomial.eval_zero] using this

/-- A generic pole triple is a pole triple. -/
theorem poleTriple_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (h : GenericPoleTriple P x₀ x₁ x₂) : PoleTriple P x₀ x₁ x₂ :=
  poleTriple_of_allDegA_allDegB hMA
    (fun t ↦ (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R h t).1)
    (fun t ↦ (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R h t).2)

/-! ### Density over the generic pole family -/

/-- Clearing the denominator of the substitution `x₀ = num / den` in a polynomial in
`(x₀, x₁, x₂, x₃)`; the new variables are `p = (x₁, x₂, x₃, t₀)`. -/
private theorem exists_clear_den_pg (M num den : MvPolynomial (Fin 4) K) :
    ∃ (N : MvPolynomial (Fin 4) K) (D : ℕ), ∀ p : Fin 4 → K, eval p den ≠ 0 →
      eval p N = eval p den ^ D * eval ![eval p num / eval p den, p 0, p 1, p 2] M := by
  induction M using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun p _ ↦ by simp⟩
  | add M₁ M₂ h₁ h₂ =>
    obtain ⟨N₁, D₁, h₁⟩ := h₁
    obtain ⟨N₂, D₂, h₂⟩ := h₂
    refine ⟨N₁ * den ^ D₂ + N₂ * den ^ D₁, D₁ + D₂, fun p hp ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, h₁ p hp, h₂ p hp]
    ring
  | mul_X M i ih =>
    obtain ⟨N, D, h⟩ := ih
    refine ⟨N * (![num, X 0 * den, X 1 * den, X 2 * den] : Fin 4 → MvPolynomial (Fin 4) K) i,
      D + 1, fun p hp ↦ ?_⟩
    rw [map_mul, h p hp, map_mul, eval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring

/-- A polynomial in `(m₀, m₁, m₂)`, read at `(p 0, p 1, p 3)`. -/
private def liftT_pg (G : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  aeval (![X 0, X 1, X 3] : Fin 3 → MvPolynomial (Fin 4) K) G

private theorem eval_liftT_pg (G : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (liftT_pg G) = eval ![p 0, p 1, p 3] G := by
  rw [liftT_pg, GlobalO1LevelIdeal.eval_aeval_eq]
  exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)

/-- `topB P x₁ x₂ x₃ (y) · topA P x₁ x₂ x₃ (w) − topB (w) · topA (y)` as a polynomial in
`p = (x₁, x₂, x₃, t₀)` (it does not involve `t₀`). -/
private def topPropPoly_pg (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) :
    MvPolynomial (Fin 4) K :=
  let s (v : Fin 4 → K) : Fin 3 ⊕ Fin 4 → MvPolynomial (Fin 4) K :=
    Sum.elim (fun j : Fin 3 ↦ X j.castSucc) (fun m ↦ C (v m))
  aeval (s y) (GlobalO1LevelIdeal.topBPoly P) * aeval (s w) (GlobalO1LevelIdeal.topAPoly P) -
    aeval (s w) (GlobalO1LevelIdeal.topBPoly P) * aeval (s y) (GlobalO1LevelIdeal.topAPoly P)

private theorem eval_topPropPoly_pg (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K)
    (p : Fin 4 → K) :
    eval p (topPropPoly_pg P y w) =
      eval y (GlobalO1LevelIdeal.topB P (p 0) (p 1) (p 2)) *
        eval w (GlobalO1LevelIdeal.topA P (p 0) (p 1) (p 2)) -
      eval w (GlobalO1LevelIdeal.topB P (p 0) (p 1) (p 2)) *
        eval y (GlobalO1LevelIdeal.topA P (p 0) (p 1) (p 2)) := by
  have hs (v : Fin 4 → K) (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) :
      eval p (aeval (Sum.elim (fun j : Fin 3 ↦ (X j.castSucc : MvPolynomial (Fin 4) K))
        (fun m ↦ C (v m))) R) = eval (Sum.elim ![p 0, p 1, p 2] v) R := by
    rw [GlobalO1LevelIdeal.eval_aeval_eq]
    refine congrArg (fun f ↦ eval f R) (funext fun i ↦ ?_)
    cases i with
    | inl j => fin_cases j <;> simp
    | inr m => simp
  simp only [topPropPoly_pg, map_sub, map_mul, hs, GlobalO1LevelIdeal.eval_topAPoly,
    GlobalO1LevelIdeal.eval_topBPoly]
  rfl

/-- **Density step.** Let `M` be a polynomial in `(x₀, x₁, x₂, x₃)` such that at every generic
pole triple `(x₀, x₁, x₂)` and every `x₃` with `M(x₀, x₁, x₂, x₃) ≠ 0`, `TopPropAt P x₁ x₂ x₃`
holds. Then `M` vanishes at all generic pole triples, or `TopPropAt` holds at every triple. -/
theorem topPropAt_all_or_eval_eq_zero_of_genericPole [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (M : MvPolynomial (Fin 4) K)
    (hM : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopPropAt P x₁ x₂ x₃) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M = 0) ∨
      ∀ p q r : K, TopPropAt P p q r := by
  by_cases hall : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M = 0
  · exact Or.inl hall
  refine Or.inr ?_
  push Not at hall
  obtain ⟨x₀, x₁, x₂, x₃, ⟨t₀, hα0, hx0⟩, hne⟩ := hall
  set den : MvPolynomial (Fin 4) K := liftT_pg (allDegAlpha P) with hden
  set num : MvPolynomial (Fin 4) K := -liftT_pg (allDegGamma P) with hnum
  obtain ⟨N, D, hN⟩ := exists_clear_den_pg M num den
  have hg : N * den ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![x₁, x₂, x₃, t₀]) h0
    have hd : eval ![x₁, x₂, x₃, t₀] den = eval ![x₁, x₂, t₀] (allDegAlpha P) := by
      rw [hden, eval_liftT_pg]; rfl
    have hn : eval ![x₁, x₂, x₃, t₀] num = -eval ![x₁, x₂, t₀] (allDegGamma P) := by
      rw [hnum, map_neg, eval_liftT_pg]; rfl
    have hx : eval ![x₁, x₂, x₃, t₀] num / eval ![x₁, x₂, x₃, t₀] den = x₀ := by
      rw [hn, hd, div_eq_iff hα0]
      linear_combination -hx0
    rw [map_mul, map_zero, hN _ (by rw [hd]; exact hα0), hx, hd] at hev
    have h3 : (![x₀, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 0, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 1,
        (![x₁, x₂, x₃, t₀] : Fin 4 → K) 2] : Fin 4 → K) = ![x₀, x₁, x₂, x₃] := rfl
    rw [h3] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero D hα0) hne) hα0 hev
  intro p q r y w
  have hT : topPropPoly_pg P y w = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun a ha ↦ ?_
    rw [map_mul] at ha
    have hda : eval a den ≠ 0 := right_ne_zero_of_mul ha
    have hNa : eval a N ≠ 0 := left_ne_zero_of_mul ha
    rw [hN a hda] at hNa
    have hMa := right_ne_zero_of_mul hNa
    have hd : eval a den = eval ![a 0, a 1, a 3] (allDegAlpha P) := by rw [hden, eval_liftT_pg]
    have hn : eval a num = -eval ![a 0, a 1, a 3] (allDegGamma P) := by
      rw [hnum, map_neg, eval_liftT_pg]
    have hgen : GenericPoleTriple P (eval a num / eval a den) (a 0) (a 1) := by
      refine ⟨a 3, by rw [← hd]; exact hda, ?_⟩
      rw [← hd, div_mul_cancel₀ _ hda, hn]
      ring
    have hprop := hM _ _ _ _ hgen hMa y w
    rw [eval_topPropPoly_pg]
    exact sub_eq_zero.mpr hprop
  have hev := congrArg (MvPolynomial.eval ![p, q, r, 0]) hT
  rw [eval_topPropPoly_pg, map_zero] at hev
  exact sub_eq_zero.mp hev

/-! ### The independent pole stratum is empty at generic pole triples -/

/-- If `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` are proportional and vanish at the diagonal point
`x₃`, their order-1 diagonal derivative vectors at `x₃` are proportional. -/
theorem diagTaylor1Vec_minor_eq_zero_of_topPropAt {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ x₃ : K}
    (hA0 : eval (fun _ ↦ x₃) (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) = 0)
    (hB0 : eval (fun _ ↦ x₃) (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) = 0)
    (hprop : TopPropAt P x₀ x₁ x₂) (m₁ m₂ : Fin 4) :
    GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₂ =
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₁ := by
  classical
  have hstep (F : MvPolynomial (Fin 4) K) (hFMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
      (hF0 : eval (fun _ ↦ x₃) F = 0) (m : Fin 4) :
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ F m =
        eval (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1)) F := by
    have ha := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) (x₃ + 1)
    have hb := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) x₃
    have hupd : update (fun _ : Fin 4 ↦ x₃) m x₃ = fun _ ↦ x₃ := by
      funext k; by_cases hk : k = m <;> simp [hk]
    rw [hupd, hF0] at hb
    unfold GlobalO1LevelIdeal.diagTaylor1Vec
    linear_combination hb - ha
  have hAMA := GlobalO1LevelIdeal.isMultiAffine_topA hMA x₀ x₁ x₂
  have hBMA := GlobalO1LevelIdeal.isMultiAffine_topB hMA x₀ x₁ x₂
  have h1 := hprop (update (fun _ : Fin 4 ↦ x₃) m₁ (x₃ + 1)) (update (fun _ : Fin 4 ↦ x₃) m₂ (x₃ + 1))
  rw [hstep _ hAMA hA0 m₁, hstep _ hBMA hB0 m₂, hstep _ hAMA hA0 m₂, hstep _ hBMA hB0 m₁]
  linear_combination -h1

/-- **The independent pole stratum is empty at generic pole triples.** Let `P` be multiaffine
with vanishing cross polynomials, `Δ = 0` and `W₀(REV P) = 0`. At every generic pole triple
`(x₀, x₁, x₂)` and every `x₃`, the order-1 diagonal derivative vectors of `topA P x₀ x₁ x₂` and
`topB P x₀ x₁ x₂` at `x₃` are proportional. -/
theorem diagTaylor1Vec_minor_eq_zero_of_genericPoleTriple [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0) (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) (m₁ m₂ : Fin 4) :
    GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₂ =
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₁ := by
  let M : MvPolynomial (Fin 4) K :=
    GlobalO1LevelIdeal.topADiagDerivPoly P m₁ * GlobalO1LevelIdeal.topBDiagDerivPoly P m₂ -
      GlobalO1LevelIdeal.topADiagDerivPoly P m₂ * GlobalO1LevelIdeal.topBDiagDerivPoly P m₁
  have hMev (y₀ y₁ y₂ y₃ : K) : eval ![y₀, y₁, y₂, y₃] M =
      GlobalO1LevelIdeal.diagTaylor1Vec y₃ (GlobalO1LevelIdeal.topA P y₀ y₁ y₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec y₃ (GlobalO1LevelIdeal.topB P y₀ y₁ y₂) m₂ -
      GlobalO1LevelIdeal.diagTaylor1Vec y₃ (GlobalO1LevelIdeal.topA P y₀ y₁ y₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec y₃ (GlobalO1LevelIdeal.topB P y₀ y₁ y₂) m₁ := by
    simp only [M, map_sub, map_mul, GlobalO1LevelIdeal.eval_topADiagDerivPoly,
      GlobalO1LevelIdeal.eval_topBDiagDerivPoly]
    rfl
  have hpoleOf {y₀ y₁ y₂ : K} (h : GenericPoleTriple P y₀ y₁ y₂) : PoleTriple P y₀ y₁ y₂ :=
    poleTriple_of_genericPoleTriple hMA hΔ hW0R h
  rcases topPropAt_all_or_eval_eq_zero_of_genericPole (P := P) M (fun y₀ y₁ y₂ y₃ hg hne ↦
      topPropAt_of_poleTriple_of_minor_ne_zero hMA hcross (hpoleOf hg)
        (m₁ := m₁) (m₂ := m₂) (by rw [hMev] at hne; exact sub_ne_zero.mp hne)) with h0 | hall
  · have := h0 x₀ x₁ x₂ x₃ hgen
    rw [hMev] at this
    exact sub_eq_zero.mp this
  · have hpole := hpoleOf hgen
    exact diagTaylor1Vec_minor_eq_zero_of_topPropAt hMA (hpole.1 x₃) (hpole.2 x₃)
      (hall x₀ x₁ x₂) m₁ m₂

end GenericPole

section S2PoleSplitExc

variable {K : Type*} [Field K]

/-- **OPEN residual of S2 (independent pole stratum at exceptional triples).** As
`HypWorldIIS2PoleIndep`, with the extra hypothesis that the pole triple is exceptional:
`α(x₁, x₂, t) = 0` for every `t`. -/
def HypWorldIIS2PoleIndepExc (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    ∀ x₀ x₁ x₂ x₃ : K, PoleTriple Q x₀ x₁ x₂ → TopPropAt Q x₁ x₂ x₃ →
      (∀ t : K, eval ![x₁, x₂, t] (allDegAlpha Q) = 0) →
      ∀ m₁ m₂ : Fin 4,
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₁ *
          GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₂ ≠
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₂ *
          GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₁ →
        False

/-- A pole triple with `α(x₁, x₂, t₀) ≠ 0` for some `t₀` is a generic pole triple. -/
theorem genericPoleTriple_of_poleTriple {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ t₀ : K} (hpole : PoleTriple P x₀ x₁ x₂)
    (hα0 : eval ![x₁, x₂, t₀] (allDegAlpha P) ≠ 0) : GenericPoleTriple P x₀ x₁ x₂ := by
  refine ⟨t₀, hα0, ?_⟩
  have hlayer (z : K) :
      eval (GlobalO1LevelIdeal.topProfile x₀ x₁ x₂ (fun _ ↦ t₀) z) P =
        eval ![x₀, x₁, x₂, t₀] (allDegA P) * z + eval ![x₀, x₁, x₂, t₀] (allDegB P) := by
    rw [GlobalO1LevelIdeal.topProfile_diag, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
    have hcs : ((![x₀, x₁, x₂, t₀, z] : Fin 5 → K) ∘ Fin.castSucc) = ![x₀, x₁, x₂, t₀] := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hcs]
    rfl
  have h1 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t₀) 1
  have h0 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t₀) 0
  rw [hlayer 1, hpole.1 t₀, hpole.2 t₀] at h1
  rw [hlayer 0, hpole.1 t₀, hpole.2 t₀] at h0
  have hA : eval ![x₀, x₁, x₂, t₀] (allDegA P) = 0 := by linear_combination h1 - h0
  rw [eval_allDegA_pg] at hA
  linear_combination hA

/-- The independent pole residual of lane L7f follows from its exceptional part. -/
theorem hypWorldIIS2PoleIndep_of_exc [IsAlgClosed K] [CharZero K]
    (hE : HypWorldIIS2PoleIndepExc K) : HypWorldIIS2PoleIndep K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x₀ x₁ x₂ x₃ hpole hprop m₁ m₂ hne
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i 0
  by_cases hexc : ∀ t : K, eval ![x₁, x₂, t] (allDegAlpha Q) = 0
  · exact hE Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x₀ x₁ x₂ x₃ hpole hprop hexc m₁ m₂ hne
  · push Not at hexc
    obtain ⟨t₀, hα0⟩ := hexc
    exact hne (diagTaylor1Vec_minor_eq_zero_of_genericPoleTriple hC.multiAffine hcross hΔ hW0R
      (genericPoleTriple_of_poleTriple hC.multiAffine hpole hα0) x₃ m₁ m₂)

/-- **Conditional S2, third split, sharpened.** `HypWorldIIS2` follows from the independent pole
stratum at exceptional triples and the proportional pole stratum. -/
theorem hypWorldIIS2_of_pole_split_exc [IsAlgClosed K] [CharZero K]
    (hE : HypWorldIIS2PoleIndepExc K) (hP : HypWorldIIS2PoleProp K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_pole_split (hypWorldIIS2PoleIndep_of_exc hE) hP

end S2PoleSplitExc

end IntegrableSystems.BHCC.GlobalO1Branch2W2
