module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Split
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaKill

/-!
# Unconditional `Ω₆`-Factor Kill on `B|_D` (`LeafBetaH2Omega6Kill`)

Proves the unconditional, characteristic-free, zero-Jacobian theorems
**`not_omega6_dvd_topB_diag`** and **`not_four_s1_blocks_topB_zero`** over **every infinite
field `K`**:

> For every `AllDegCandidate P`, the constant term `B|_D` (`topBSub P` on the weight-1 diagonal
> `D = {u₀ = u₁ = u₂ = u₃}`) **cannot** vanish identically on all four `S₁`-blocks of `D`
> (equivalently `Ω₆(w) ∤ B|_D`). In particular, `P` cannot have constant solve `0` (nor, via
> `commonTranslate`/`invertPoly`, any common constant solve `c ∈ K ∪ {∞}`) on all four `S₁`-type
> loci `S₁, S₁^{(1)}, S₁^{(2)}, S₁^{(3)}`.

## Proof architecture (arbitrary characteristic, zero Jacobians)

1. By `LeafAlphaKill.w1Diag_eq_mul_omega6`, `B|_D = β_D(b, U; y) · Ω₆(w)` with `β_D ≠ 0`
   (by `diagAlive_y0`), while `A|_{D ∩ S₁} ≠ 0` (by `not_block0Zero`), so `Ω₆ ∤ A|_D`.
2. On the weight-1 diagonal 5-cube collapse `dAllCollapse5` (`a₀=a₁=a₂=a₃=a₄=U`) restricted to
   the rational hypersurface `{O₀ = 0}` (`O_k := Ω₆(w(L_k))`), lower `0` has `B(L₀) = 0, A(L₀) ≠ 0`,
   hence `Z₀ = 0`. Moving the vertex `e₂₃₄ = edgeY5 0 1` leaves upper `1` fixed while moving upper `0`
   nontrivially at `y₀ = Z₁` (since `W_{y₀}(U₀) ≠ 0` by `clearedUpperW_ne_zero_of_skip3` on the
   `block0` specialization `φ_D0`). By `crossPoly4_eq_zero_of_consistent5` and `eq_zero_of_two_point`,
   **upper `1` is degenerate** on `D ∩ {O₀ = 0}`: for both `R ∈ {topASub P, topBSub P}`, the
   8-term multiaffine expansion `masterPoly P R` of `R|_{y₀ = 0}` at `(d₁; Z₂, Z₃, Z₄)` satisfies
   `clearSlot w34 c01 c00 (masterPoly P R) = 0`, hence **`O_init 0 ∣ masterPoly P R`** by
   `dvd_of_clearSlot_eq_zero`!
3. Restricting `masterPoly P R` to `{O₀ = O_m = 0}` (`m ∈ {2, 3, 4}`) and cancelling `A_m` via
   `prime_O_init m`, `not_O_init_dvd_A_init`, and `dvd_of_clearSlot_eq_zero` gives exact vanishing
   of the 4-term cofactor `M_m` on `{O₀ = O_m = 0, ∂_{v₀} O₀ ≠ 0}`.
4. Specializing `M₂` at `(a₂₃ = a₁₂, a₃₄ = a₁₄, a₀₃ = a₀₁)` forces `O₄ = 0` and yields
   `A₄|_{w₂₃=w₁₂, w₀₃=w₀₁} · (f₀ A₃ - f₂ β₃ O₃) = 0`: either `A|_{D ∩ S₁}` vanishes on `w₀₁ = w₀₃`,
   or `f₀ = f₂ = 0`. Symmetrically, `M₃` at `(a₂₃ = a₁₃, a₂₄ = a₁₄, a₀₂ = a₀₁)` gives either
   `A|_{D ∩ S₁}` vanishes on `w₀₁ = w₀₂`, or `f₀ = f₁ = 0`.
5. Since `A|_{D ∩ S₁} ≠ 0` has degree `≤ 1` in `w₀₁`, `eval_update_eq_zero_of_two_zeros` rules out
   vanishing on both `w₀₁ = w₀₃` and `w₀₁ = w₀₂`. Thus `f₀ = 0` and (`f₂ = 0 ∨ f₁ = 0`).
6. Cascading through `{O₀ = O₂ = 0}`, `{O₀ = O₃ = 0}`, `{O₀ = O₄ = 0}` via the unified
   `eq_zero_of_O0_Om_block0_cancel` lemma and `prime_O_init` kills all seven coefficients
   `f₀, f₁, f₂, f₃, f₁₂, f₁₃, f₂₃`; divisibility `O_init 0 ∣ masterPoly P R` immediately kills
   `f₁₂₃`. Hence `evalZeroVar (w3Sub 0) R = 0` for `R ∈ {topASub P, topBSub P}`, so `X (w3Sub 0)`
   divides both `topASub P` and `topBSub P`, contradicting `coprime_topABSub`.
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

section LeafBetaH2Omega6Kill

variable {K : Type*} [Field K]

/-! ## 1. Cleared rational substitution `clearSlot` and basic `omega6Poly` helpers -/

/-- Cleared rational substitution of `w₀ := -c0 / c1` into `Q : MvPolynomial σ K`:
evaluates to `(eval a c1) ^ (Q.degreeOf w₀) * eval (update a w₀ (-eval a c0 / eval a c1)) Q`
whenever `eval a c1 ≠ 0`. -/
noncomputable def clearSlot {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 Q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ d ∈ Q.support,
    C (Q.coeff d) *
      ((d.erase w₀).prod fun v e ↦ (X v : MvPolynomial σ K) ^ e) *
      (-c0) ^ (d w₀) * c1 ^ (Q.degreeOf w₀ - d w₀)

theorem eval_clearSlot {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 Q : MvPolynomial σ K) (a : σ → K) (hc1 : eval a c1 ≠ 0) :
    eval a (clearSlot w₀ c1 c0 Q) =
      (eval a c1) ^ (Q.degreeOf w₀) * eval (update a w₀ (-eval a c0 / eval a c1)) Q := by
  classical
  unfold clearSlot
  rw [map_sum]
  conv_rhs => enter [2]; rw [Q.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d w₀ ≤ Q.degreeOf w₀ := monomial_le_degreeOf w₀ hd
  simp only [map_mul, eval_C, map_pow, map_neg, eval_monomial]
  have hprod : d.prod (fun v e ↦ (update a w₀ (-eval a c0 / eval a c1) v) ^ e) =
      ((d.erase w₀).prod fun v e ↦ (a v) ^ e) * (-eval a c0 / eval a c1) ^ (d w₀) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hw : w₀ ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hw, update_self, mul_comm]
      congr 1
      have hsupp : (d.erase w₀).support = d.support.erase w₀ := Finsupp.support_erase
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ w₀ := (Finset.mem_erase.mp hv).1
      rw [update_of_ne hne, Finsupp.erase_ne hne]
    · have h0 : d w₀ = 0 := Finsupp.notMem_support_iff.mp hw
      rw [h0, pow_zero, mul_one]
      have hsupp : (d.erase w₀).support = d.support := by
        rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hw]
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ w₀ := fun heq ↦ hw (heq ▸ hv)
      rw [update_of_ne hne, Finsupp.erase_ne hne]
  rw [hprod]
  have hmap_prod : eval a ((d.erase w₀).prod fun v e ↦ (X v : MvPolynomial σ K) ^ e) =
      (d.erase w₀).prod fun v e ↦ (a v) ^ e := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ by simp
  rw [hmap_prod]
  have hdiv : (eval a c1) ^ (Q.degreeOf w₀) * (-eval a c0 / eval a c1) ^ (d w₀) =
      (-eval a c0) ^ (d w₀) * (eval a c1) ^ (Q.degreeOf w₀ - d w₀) := by
    rw [div_pow]
    have hpow : (eval a c1) ^ (Q.degreeOf w₀) =
        (eval a c1) ^ (d w₀) * (eval a c1) ^ (Q.degreeOf w₀ - d w₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hd_le]
    rw [hpow]
    field_simp [pow_ne_zero (d w₀) hc1]
  calc Q.coeff d * ((d.erase w₀).prod fun v e ↦ a v ^ e) *
        (-eval a c0) ^ (d w₀) * eval a c1 ^ (Q.degreeOf w₀ - d w₀)
      = Q.coeff d * ((d.erase w₀).prod fun v e ↦ a v ^ e) *
        ((-eval a c0) ^ (d w₀) * eval a c1 ^ (Q.degreeOf w₀ - d w₀)) := by ring
    _ = Q.coeff d * ((d.erase w₀).prod fun v e ↦ a v ^ e) *
        (eval a c1 ^ (Q.degreeOf w₀) * (-eval a c0 / eval a c1) ^ (d w₀)) := by rw [← hdiv]
    _ = eval a c1 ^ (Q.degreeOf w₀) * (Q.coeff d *
        (((d.erase w₀).prod fun v e ↦ a v ^ e) * (-eval a c0 / eval a c1) ^ (d w₀))) := by ring

theorem eval_clearSlot_of_linear_zero {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 Q : MvPolynomial σ K) (a : σ → K)
    (hc1 : eval a c1 ≠ 0) (hlin : eval a c1 * a w₀ + eval a c0 = 0) :
    eval a (clearSlot w₀ c1 c0 Q) = (eval a c1) ^ (Q.degreeOf w₀) * eval a Q := by
  have hval : -eval a c0 / eval a c1 = a w₀ := by
    rw [div_eq_iff hc1]; linear_combination -hlin
  rw [eval_clearSlot w₀ c1 c0 Q a hc1, hval, update_eq_self]

theorem clearSlot_ne_zero_of_exists {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 Q : MvPolynomial σ K) (a : σ → K)
    (hc1 : eval a c1 ≠ 0) (hlin : eval a c1 * a w₀ + eval a c0 = 0) (hQ : eval a Q ≠ 0) :
    clearSlot w₀ c1 c0 Q ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_clearSlot_of_linear_zero w₀ c1 c0 Q a hc1 hlin] at hev
  exact mul_ne_zero (pow_ne_zero _ hc1) hQ hev

theorem eval_eq_zero_of_clearSlot_eq_zero {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 Q : MvPolynomial σ K) (h0 : clearSlot w₀ c1 c0 Q = 0) (a : σ → K)
    (hc1 : eval a c1 ≠ 0) (hlin : eval a c1 * a w₀ + eval a c0 = 0) :
    eval a Q = 0 := by
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_clearSlot_of_linear_zero w₀ c1 c0 Q a hc1 hlin] at hev
  exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hc1)

/-- Algebraic remainder identity for `clearSlot`: `X w₀ * c1 + c0` always divides
`c1 ^ (F.degreeOf w₀) * F - clearSlot w₀ c1 c0 F`. -/
theorem linear_dvd_pow_mul_sub_clearSlot {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (c1 c0 F : MvPolynomial σ K) :
    X w₀ * c1 + c0 ∣ c1 ^ (F.degreeOf w₀) * F - clearSlot w₀ c1 c0 F := by
  classical
  have hdiff : c1 ^ (F.degreeOf w₀) * F - clearSlot w₀ c1 c0 F =
      ∑ d ∈ F.support,
        C (F.coeff d) * ((d.erase w₀).prod fun v e ↦ (X v : MvPolynomial σ K) ^ e) *
          c1 ^ (F.degreeOf w₀ - d w₀) * ((X w₀ * c1) ^ (d w₀) - (-c0) ^ (d w₀)) := by
    conv_lhs => enter [1, 2]; rw [F.as_sum]
    unfold clearSlot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d w₀ ≤ F.degreeOf w₀ := monomial_le_degreeOf w₀ hd
    have hmon : monomial d (F.coeff d) =
        C (F.coeff d) * ((d.erase w₀).prod fun v e ↦ (X v : MvPolynomial σ K) ^ e) *
          (X w₀ : MvPolynomial σ K) ^ (d w₀) := by
      rw [monomial_eq, mul_assoc]
      congr 1
      rw [Finsupp.prod, Finsupp.prod]
      by_cases hw : w₀ ∈ d.support
      · rw [← Finset.mul_prod_erase _ _ hw, mul_comm]
        congr 1
        rw [Finsupp.support_erase]
        refine Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.erase_ne (Finset.mem_erase.mp hv).1]
      · have h0 : d w₀ = 0 := Finsupp.notMem_support_iff.mp hw
        rw [h0, pow_zero, mul_one, Finsupp.support_erase, Finset.erase_eq_of_notMem hw]
        refine Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.erase_ne (fun he : v = w₀ ↦ hw (he ▸ hv))]
    have hpow : c1 ^ (F.degreeOf w₀) = c1 ^ (d w₀) * c1 ^ (F.degreeOf w₀ - d w₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hd_le]
    rw [hmon, hpow, mul_pow]
    ring
  rw [hdiff]
  refine Finset.dvd_sum fun d _ ↦ ?_
  have hdvd : X w₀ * c1 - (-c0) ∣ (X w₀ * c1) ^ (d w₀) - (-c0) ^ (d w₀) :=
    sub_dvd_pow_sub_pow (X w₀ * c1) (-c0) (d w₀)
  rw [sub_neg_eq_add] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

/-- Evaluate `pderiv i F` for a degree-`≤ 1` polynomial as `F(i := 1) - F(i := 0)`. -/
theorem eval_pderiv_eq_sub_one_zero {σ : Type*} [DecidableEq σ] {i : σ}
    {F : MvPolynomial σ K} (hF : F.degreeOf i ≤ 1) (a : σ → K) :
    eval a (pderiv i F) = eval (update a i 1) F - eval (update a i 0) F := by
  have h1 := eval_update_of_degreeOf_le_one hF a 1
  simp only [one_mul] at h1
  linear_combination -h1

/-- If a polynomial `Q` of degree `≤ 1` in `v` has `pderiv v Q ≠ 0` and divides `F` with `v ∉ F.vars`,
then `F = 0`. -/
theorem eq_zero_of_dvd_of_notMem_vars [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {Q F : MvPolynomial σ K} (hQ1 : Q.degreeOf v ≤ 1) (hQd : pderiv v Q ≠ 0)
    (hvF : v ∉ F.vars) (hdvd : Q ∣ F) : F = 0 := by
  by_contra hFne
  obtain ⟨R, hR⟩ := hdvd
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hFne hQd)
  rw [map_mul] at ha
  have haF : eval a F ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have haD : eval a (pderiv v Q) ≠ 0 := (mul_ne_zero_iff.mp ha).2
  set t : K := -eval (update a v 0) Q / eval a (pderiv v Q)
  have hQt : eval (update a v t) Q = 0 := by
    rw [eval_update_of_degreeOf_le_one hQ1 a t]
    dsimp only [t]; field_simp [haD]; ring
  have hFt : eval (update a v t) F = 0 := by
    rw [hR, map_mul, hQt, zero_mul]
  have hFeq : eval (update a v t) F = eval a F :=
    eval_congr_vars fun u hu ↦ update_of_ne (fun he : u = v ↦ hvF (he ▸ hu)) _ _
  exact haF (hFeq.symm.trans hFt)

/-- For a prime polynomial `Q` of degree `≤ 1` in `w₀` with `pderiv w₀ Q ≠ 0`,
`clearSlot w₀ (pderiv w₀ Q) (evalZeroVar w₀ Q) F = 0` implies `Q ∣ F`! -/
theorem dvd_of_clearSlot_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w₀ : σ} {Q F : MvPolynomial σ K} (hQprime : Prime Q) (hQ1 : Q.degreeOf w₀ ≤ 1)
    (hQd : pderiv w₀ Q ≠ 0) (hcl : clearSlot w₀ (pderiv w₀ Q) (evalZeroVar w₀ Q) F = 0) :
    Q ∣ F := by
  have hrem := linear_dvd_pow_mul_sub_clearSlot w₀ (pderiv w₀ Q) (evalZeroVar w₀ Q) F
  rw [← eq_X_mul_pderiv_add_evalZeroVar hQ1, hcl, sub_zero] at hrem
  rcases hQprime.dvd_or_dvd hrem with hpow | hF
  · exfalso
    have hc1 : Q ∣ pderiv w₀ Q := hQprime.dvd_of_dvd_pow hpow
    exact hQd (eq_zero_of_dvd_of_notMem_vars hQ1 hQd (notMem_vars_pderiv_of_degreeOf_le_one hQ1) hc1)
  · exact hF

/-- Explicit formulas for all 6 partial derivatives of `omega6Poly`. -/
theorem eval_pderiv_omega6Poly_0 (w : Fin 6 → K) :
    eval w (pderiv 0 (omega6Poly (K := K))) =
      w 1 * w 4 - w 1 * w 5 + w 2 * w 5 - w 2 * w 3 + w 3 * w 5 - w 4 * w 5 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 0), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (1 : Fin 6) ≠ 0),
    update_of_ne (by decide : (2 : Fin 6) ≠ 0), update_of_ne (by decide : (3 : Fin 6) ≠ 0),
    update_of_ne (by decide : (4 : Fin 6) ≠ 0), update_of_ne (by decide : (5 : Fin 6) ≠ 0)]
  ring

theorem eval_pderiv_omega6Poly_1 (w : Fin 6 → K) :
    eval w (pderiv 1 (omega6Poly (K := K))) =
      w 0 * w 4 - w 0 * w 5 + w 2 * w 3 - w 2 * w 4 - w 3 * w 4 + w 4 * w 5 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 1), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (0 : Fin 6) ≠ 1),
    update_of_ne (by decide : (2 : Fin 6) ≠ 1), update_of_ne (by decide : (3 : Fin 6) ≠ 1),
    update_of_ne (by decide : (4 : Fin 6) ≠ 1), update_of_ne (by decide : (5 : Fin 6) ≠ 1)]
  ring

theorem eval_pderiv_omega6Poly_2 (w : Fin 6 → K) :
    eval w (pderiv 2 (omega6Poly (K := K))) =
      w 0 * w 5 - w 0 * w 3 + w 1 * w 3 - w 1 * w 4 + w 3 * w 4 - w 3 * w 5 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 2), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (0 : Fin 6) ≠ 2),
    update_of_ne (by decide : (1 : Fin 6) ≠ 2), update_of_ne (by decide : (3 : Fin 6) ≠ 2),
    update_of_ne (by decide : (4 : Fin 6) ≠ 2), update_of_ne (by decide : (5 : Fin 6) ≠ 2)]
  ring

theorem eval_pderiv_omega6Poly_3 (w : Fin 6 → K) :
    eval w (pderiv 3 (omega6Poly (K := K))) =
      -w 0 * w 2 + w 0 * w 5 + w 1 * w 2 - w 1 * w 4 + w 2 * w 4 - w 2 * w 5 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 3), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (0 : Fin 6) ≠ 3),
    update_of_ne (by decide : (1 : Fin 6) ≠ 3), update_of_ne (by decide : (2 : Fin 6) ≠ 3),
    update_of_ne (by decide : (4 : Fin 6) ≠ 3), update_of_ne (by decide : (5 : Fin 6) ≠ 3)]
  ring

theorem eval_pderiv_omega6Poly_4 (w : Fin 6 → K) :
    eval w (pderiv 4 (omega6Poly (K := K))) =
      w 0 * w 1 - w 0 * w 5 - w 1 * w 2 - w 1 * w 3 + w 1 * w 5 + w 2 * w 3 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 4), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (0 : Fin 6) ≠ 4),
    update_of_ne (by decide : (1 : Fin 6) ≠ 4), update_of_ne (by decide : (2 : Fin 6) ≠ 4),
    update_of_ne (by decide : (3 : Fin 6) ≠ 4), update_of_ne (by decide : (5 : Fin 6) ≠ 4)]
  ring

theorem eval_pderiv_omega6Poly_5 (w : Fin 6 → K) :
    eval w (pderiv 5 (omega6Poly (K := K))) =
      -w 0 * w 1 + w 0 * w 2 + w 0 * w 3 - w 0 * w 4 + w 1 * w 4 - w 2 * w 3 := by
  rw [eval_pderiv_eq_sub_one_zero (degreeOf_omega6Poly_le_one 5), eval_omega6Poly, eval_omega6Poly]
  simp only [update_self, update_of_ne (by decide : (0 : Fin 6) ≠ 5),
    update_of_ne (by decide : (1 : Fin 6) ≠ 5), update_of_ne (by decide : (2 : Fin 6) ≠ 5),
    update_of_ne (by decide : (3 : Fin 6) ≠ 5), update_of_ne (by decide : (4 : Fin 6) ≠ 5)]
  ring

/-- Every partial derivative of `omega6Poly` is nonzero over every field `K`. -/
theorem pderiv_omega6Poly_ne_zero (i : Fin 6) : pderiv i (omega6Poly (K := K)) ≠ 0 := by
  intro h0
  fin_cases i
  · change pderiv 0 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 1, 0] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_0] at h; simp at h
  · change pderiv 1 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 1, 0] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_1] at h; simp at h
  · change pderiv 2 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_2] at h; simp at h
  · change pderiv 3 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_3] at h; simp at h
  · change pderiv 4 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![1, 1, 0, 0, 0, 0] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_4] at h; simp at h
  · change pderiv 5 omega6Poly = 0 at h0
    have h := congrArg (MvPolynomial.eval (![1, 0, 1, 0, 0, 0] : Fin 6 → K)) h0
    rw [map_zero, eval_pderiv_omega6Poly_5] at h; simp at h

/-! ## 2. Weight-1 diagonal 5-cube placement `dAllCollapse5` and `O_init`, `A_init`, `β_init` -/

/-- The bottom initial vertex `a_∅` of the 5-cube. -/
def botInit5 : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- The full weight-1 diagonal collapse on the 5-cube: collapses all five `w1Init k ↦ w1Init 0`. -/
def dAllCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if Cube.weight w.1 = 1 then w1Init 0 else w

/-- The 6 weight-2 coordinates of lower face `k` of `a : InitialData 4 K`. -/
def wLower (a : InitialData 4 K) (k : Fin 5) (i : Fin 6) : K :=
  a (lowerInitSub k (lagW2Sub i))

/-- The 4 weight-3 coordinates of lower face `k` of `a : InitialData 4 K`. -/
def yLower (a : InitialData 4 K) (k : Fin 5) (m : Fin 4) : K :=
  a (lowerInitSub k (w3Sub m))

/-- Lower `k` of `a ∘ dAllCollapse5` is `w1DiagProfile (a botInit5) (a (w1Init 0)) (wLower a k) (yLower a k)`. -/
theorem dAllCollapse5_lower_eq (a : InitialData 4 K) (k : Fin 5) :
    (a ∘ dAllCollapse5) ∘ lowerInitSub k =
      w1DiagProfile (a botInit5) (a (w1Init 0)) (wLower a k) (yLower a k) := by
  funext u
  have hcase : ∀ (k : Fin 5) (u : NonTop4),
      (Cube.weight u.1 = 0 ∧ dAllCollapse5 (lowerInitSub k u) = botInit5) ∨
      (Cube.weight u.1 = 1 ∧ dAllCollapse5 (lowerInitSub k u) = w1Init 0) ∨
      (Cube.weight u.1 = 2 ∧ dAllCollapse5 (lowerInitSub k u) = lowerInitSub k (lagW2Sub (lagW2Idx u.1))) ∨
      (Cube.weight u.1 = 3 ∧ dAllCollapse5 (lowerInitSub k u) = lowerInitSub k (w3Sub (lagW3Idx u.1))) := by
    decide
  rcases hcase k u with ⟨hw, heq⟩ | ⟨hw, heq⟩ | ⟨hw, heq⟩ | ⟨hw, heq⟩
  · simp [Function.comp_apply, w1DiagProfile, hw, heq]
  · simp [Function.comp_apply, w1DiagProfile, hw, heq]
  · simp [Function.comp_apply, w1DiagProfile, hw, heq, wLower]
  · simp [Function.comp_apply, w1DiagProfile, hw, heq, yLower]

/-- `Ω₆` lifted to the 6 weight-2 vertices of lower face `k` in `MvPolynomial (InitialVertex 4) K`. -/
noncomputable def O_init (k : Fin 5) : MvPolynomial (InitialVertex 4) K :=
  rename (lowerInitSub k ∘ lagW2Sub) omega6Poly

/-- Lower-face `A` on `dAllCollapse5`. -/
noncomputable def A_init (P : MvPolynomial (Vertex 4) K) (k : Fin 5) :
    MvPolynomial (InitialVertex 4) K :=
  rename dAllCollapse5 (lowerA4 (polyFn P) k)

/-- Index embedding for `w1DiagBeta P` on lower face `k` of `dAllCollapse5`. -/
def betaInitMap (k : Fin 5) : Fin 2 ⊕ Fin 4 → InitialVertex 4
  | Sum.inl 0 => botInit5
  | Sum.inl 1 => w1Init 0
  | Sum.inr m => lowerInitSub k (w3Sub m)

theorem betaInitMap_injective (k : Fin 5) : Injective (betaInitMap k) := by
  revert k; decide

/-- `β_D` lifted to lower face `k` of `dAllCollapse5`. -/
noncomputable def β_init (P : MvPolynomial (Vertex 4) K) (k : Fin 5) :
    MvPolynomial (InitialVertex 4) K :=
  rename (betaInitMap k) (w1DiagBeta P)

theorem eval_O_init (k : Fin 5) (a : InitialData 4 K) :
    eval a (O_init k) = eval (wLower a k) omega6Poly := by
  rw [O_init, eval_rename]; rfl

theorem eval_A_init [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (k : Fin 5) (a : InitialData 4 K) :
    eval a (A_init P k) =
      eval (w1DiagProfile (a botInit5) (a (w1Init 0)) (wLower a k) (yLower a k)) (topASub P) := by
  rw [A_init, eval_rename, lowerA4_eq_rename_topASub hMA, eval_rename, dAllCollapse5_lower_eq]

theorem eval_β_init (P : MvPolynomial (Vertex 4) K) (k : Fin 5) (a : InitialData 4 K) :
    eval a (β_init P k) = eval (Sum.elim ![a botInit5, a (w1Init 0)] (yLower a k)) (w1DiagBeta P) := by
  rw [β_init, eval_rename]
  refine congrArg (fun g ↦ eval g (w1DiagBeta P)) (funext fun s ↦ ?_)
  rcases s with i | m
  · fin_cases i <;> rfl
  · rfl

theorem prime_O_init (k : Fin 5) : Prime (O_init (K := K) k) := by
  have hinj : Injective (lowerInitSub k ∘ lagW2Sub) :=
    fun a b hab ↦ lagW2Sub_injective (lowerInitSub_injective k hab)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_rename_of_injective hinj irreducible_omega6Poly)

theorem O_init_ne_zero (k : Fin 5) : (O_init (K := K) k) ≠ 0 :=
  (prime_O_init k).ne_zero

private theorem wLower_comp_eq (a : InitialData 4 K) (φ : InitialVertex 4 → InitialVertex 4)
    (k : Fin 5) (vs : Fin 6 → InitialVertex 4)
    (hvs : ∀ i : Fin 6, φ (lowerInitSub k (lagW2Sub i)) = vs i) :
    wLower (a ∘ φ) k = fun i ↦ a (vs i) := by
  funext i; simp only [wLower, Function.comp_apply, hvs i]

theorem degreeOf_O_init_le_one (k : Fin 5) (i : Fin 6) :
    (O_init (K := K) k).degreeOf (lowerInitSub k (lagW2Sub i)) ≤ 1 := by
  have hinj : Injective (lowerInitSub k ∘ lagW2Sub) :=
    fun a b hab ↦ lagW2Sub_injective (lowerInitSub_injective k hab)
  change (rename (lowerInitSub k ∘ lagW2Sub) omega6Poly).degreeOf
    ((lowerInitSub k ∘ lagW2Sub) i) ≤ 1
  rw [degreeOf_rename_of_injective hinj]
  exact degreeOf_omega6Poly_le_one i

theorem pderiv_O_init_eq (k : Fin 5) (i : Fin 6) :
    pderiv (lowerInitSub k (lagW2Sub i)) (O_init (K := K) k) =
      rename (lowerInitSub k ∘ lagW2Sub) (pderiv i omega6Poly) := by
  have hinj : Injective (lowerInitSub k ∘ lagW2Sub) :=
    fun a b hab ↦ lagW2Sub_injective (lowerInitSub_injective k hab)
  change pderiv ((lowerInitSub k ∘ lagW2Sub) i)
    (rename (lowerInitSub k ∘ lagW2Sub) (omega6Poly (K := K))) = _
  exact MvPolynomial.pderiv_rename (R := K) hinj i (omega6Poly (K := K))

theorem pderiv_O_init_ne_zero (k : Fin 5) (i : Fin 6) :
    pderiv (lowerInitSub k (lagW2Sub i)) (O_init (K := K) k) ≠ 0 := by
  rw [pderiv_O_init_eq]
  have hinj : Injective (lowerInitSub k ∘ lagW2Sub) :=
    fun a b hab ↦ lagW2Sub_injective (lowerInitSub_injective k hab)
  exact (map_ne_zero_iff _ (rename_injective _ hinj)).mpr (pderiv_omega6Poly_ne_zero i)

/-! ## 3. Exact multiaffine expansion of `R|_{y₀ = 0}` along `(y₁, y₂, y₃)` -/

private theorem weight_eq_three_of_not_lt_three (u : NonTop4) (h : ¬ Cube.weight u.1 < 3) :
    Cube.weight u.1 = 3 := by
  revert u h; decide

private theorem weight_eq_three_of_up1_not_lt_four (u : NonTop4)
    (h : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
    Cube.weight u.1 = 3 := by
  revert u h; decide

/-- The 8 coefficient polynomials of `evalZeroVar (w3Sub 0) R` in `(y₁, y₂, y₃)`. -/
noncomputable def coeffY123 (R : MvPolynomial NonTop4 K) (b1 b2 b3 : Bool) :
    MvPolynomial NonTop4 K :=
  let R0 := evalZeroVar (w3Sub 0) R
  let R1 := if b1 then pderiv (w3Sub 1) R0 else evalZeroVar (w3Sub 1) R0
  let R2 := if b2 then pderiv (w3Sub 2) R1 else evalZeroVar (w3Sub 2) R1
  if b3 then pderiv (w3Sub 3) R2 else evalZeroVar (w3Sub 3) R2

private theorem degreeOf_evalZeroVar_le {σ : Type*} [DecidableEq σ] (w₀ v : σ)
    (F : MvPolynomial σ K) : (evalZeroVar w₀ F).degreeOf v ≤ F.degreeOf v := by
  classical
  by_cases hvw : v = w₀
  · subst hvw
    have h0 : (evalZeroVar v F).degreeOf v = 0 :=
      (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_evalZeroVar v F)) |> not_not.mp
    omega
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hc := mem_support_iff.mp hm
    rw [F.as_sum, map_sum, coeff_sum] at hc
    obtain ⟨d, hd, hdm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hdm' : d = m := by
      unfold evalZeroVar at hdm
      rw [aeval_monomial] at hdm
      by_cases hdw : d w₀ = 0
      · have hprod : (d.prod fun u k ↦ (if u = w₀ then (0 : MvPolynomial σ K) else X u) ^ k) =
            monomial d 1 := by
          rw [monomial_eq, C_1, one_mul]
          refine Finsupp.prod_congr fun u hu ↦ ?_
          have hne : u ≠ w₀ := fun he ↦ (Finsupp.mem_support_iff.mp hu) (he ▸ hdw)
          simp [hne]
        rw [MvPolynomial.algebraMap_eq, hprod, C_mul_monomial, mul_one, coeff_monomial] at hdm
        by_contra hne; exact hdm (if_neg hne)
      · have hmem : w₀ ∈ d.support := Finsupp.mem_support_iff.mpr hdw
        have hprod0 : (d.prod fun u k ↦ (if u = w₀ then (0 : MvPolynomial σ K) else X u) ^ k) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero hmem ?_
          simp [zero_pow hdw]
        rw [hprod0, mul_zero, MvPolynomial.coeff_zero] at hdm
        exact absurd rfl hdm
    rw [← hdm']
    exact monomial_le_degreeOf v hd

private theorem degreeOf_pderiv_le_self {σ : Type*} [DecidableEq σ] (w₀ v : σ)
    (F : MvPolynomial σ K) : (pderiv w₀ F).degreeOf v ≤ F.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single w₀ 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle := monomial_le_degreeOf v hm'
  rw [Finsupp.add_apply] at hle
  omega

theorem notMem_vars_coeffY123 {R : MvPolynomial NonTop4 K} (hR : ∀ v, R.degreeOf v ≤ 1)
    (b1 b2 b3 : Bool) (m : Fin 4) : w3Sub m ∉ (coeffY123 R b1 b2 b3).vars := by
  have hdeg0 (v : NonTop4) : (evalZeroVar (w3Sub 0) R).degreeOf v ≤ 1 :=
    (degreeOf_evalZeroVar_le _ v R).trans (hR v)
  have hdeg1 (v : NonTop4) :
      (if b1 then pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) R)
       else evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) R)).degreeOf v ≤ 1 := by
    cases b1
    · exact (degreeOf_evalZeroVar_le _ v _).trans (hdeg0 v)
    · exact (degreeOf_pderiv_le_self _ v _).trans (hdeg0 v)
  have hdeg2 (v : NonTop4) :
      (if b2 then pderiv (w3Sub 2)
        (if b1 then pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) R)
         else evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) R))
       else evalZeroVar (w3Sub 2)
        (if b1 then pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) R)
         else evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) R))).degreeOf v ≤ 1 := by
    cases b2
    · exact (degreeOf_evalZeroVar_le _ v _).trans (hdeg1 v)
    · exact (degreeOf_pderiv_le_self _ v _).trans (hdeg1 v)
  have hnot_step {F : MvPolynomial NonTop4 K} {u v : NonTop4} (h : u ∉ F.vars) (b : Bool) :
      u ∉ (if b then pderiv v F else evalZeroVar v F).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, not_not]
    have h0 : F.degreeOf u = 0 := not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp h)
    cases b
    · exact Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le v u F).trans h0.le)
    · exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_self v u F).trans h0.le)
  have hnot_self {F : MvPolynomial NonTop4 K} {v : NonTop4} (hF : F.degreeOf v ≤ 1) (b : Bool) :
      v ∉ (if b then pderiv v F else evalZeroVar v F).vars := by
    cases b
    · exact notMem_vars_evalZeroVar v F
    · exact notMem_vars_pderiv_of_degreeOf_le_one hF
  dsimp only [coeffY123]
  fin_cases m
  · exact hnot_step (hnot_step (hnot_step (notMem_vars_evalZeroVar (w3Sub 0) R) b1) b2) b3
  · exact hnot_step (hnot_step (hnot_self (hdeg0 (w3Sub 1)) b1) b2) b3
  · exact hnot_step (hnot_self (hdeg1 (w3Sub 2)) b2) b3
  · exact hnot_self (hdeg2 (w3Sub 3)) b3

theorem evalZeroVar_y0_eq_sum_coeffY123 [Infinite K] {R : MvPolynomial NonTop4 K}
    (hR : ∀ v, R.degreeOf v ≤ 1) :
    evalZeroVar (w3Sub 0) R =
      coeffY123 R false false false
      + X (w3Sub 1) * coeffY123 R true false false
      + X (w3Sub 2) * coeffY123 R false true false
      + X (w3Sub 3) * coeffY123 R false false true
      + X (w3Sub 1) * X (w3Sub 2) * coeffY123 R true true false
      + X (w3Sub 1) * X (w3Sub 3) * coeffY123 R true false true
      + X (w3Sub 2) * X (w3Sub 3) * coeffY123 R false true true
      + X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * coeffY123 R true true true := by
  set R0 := evalZeroVar (w3Sub 0) R
  have hd0 (v : NonTop4) : R0.degreeOf v ≤ 1 := (degreeOf_evalZeroVar_le _ v R).trans (hR v)
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hd0 (w3Sub 1))
  set R1t := pderiv (w3Sub 1) R0
  set R1f := evalZeroVar (w3Sub 1) R0
  have hd1t (v : NonTop4) : R1t.degreeOf v ≤ 1 := (degreeOf_pderiv_le_self _ v R0).trans (hd0 v)
  have hd1f (v : NonTop4) : R1f.degreeOf v ≤ 1 := (degreeOf_evalZeroVar_le _ v R0).trans (hd0 v)
  have h2t := eq_X_mul_pderiv_add_evalZeroVar (hd1t (w3Sub 2))
  have h2f := eq_X_mul_pderiv_add_evalZeroVar (hd1f (w3Sub 2))
  set R2tt := pderiv (w3Sub 2) R1t
  set R2tf := evalZeroVar (w3Sub 2) R1t
  set R2ft := pderiv (w3Sub 2) R1f
  set R2ff := evalZeroVar (w3Sub 2) R1f
  have hd2tt : R2tt.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_pderiv_le_self _ _ _).trans (hd1t _)
  have hd2tf : R2tf.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_evalZeroVar_le _ _ _).trans (hd1t _)
  have hd2ft : R2ft.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_pderiv_le_self _ _ _).trans (hd1f _)
  have hd2ff : R2ff.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_evalZeroVar_le _ _ _).trans (hd1f _)
  have h3tt := eq_X_mul_pderiv_add_evalZeroVar hd2tt
  have h3tf := eq_X_mul_pderiv_add_evalZeroVar hd2tf
  have h3ft := eq_X_mul_pderiv_add_evalZeroVar hd2ft
  have h3ff := eq_X_mul_pderiv_add_evalZeroVar hd2ff
  dsimp only [coeffY123]
  change R0 =
    evalZeroVar (w3Sub 3) R2ff
    + X (w3Sub 1) * evalZeroVar (w3Sub 3) R2tf
    + X (w3Sub 2) * evalZeroVar (w3Sub 3) R2ft
    + X (w3Sub 3) * pderiv (w3Sub 3) R2ff
    + X (w3Sub 1) * X (w3Sub 2) * evalZeroVar (w3Sub 3) R2tt
    + X (w3Sub 1) * X (w3Sub 3) * pderiv (w3Sub 3) R2tf
    + X (w3Sub 2) * X (w3Sub 3) * pderiv (w3Sub 3) R2ft
    + X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * pderiv (w3Sub 3) R2tt
  conv_lhs => rw [h1, h2t, h2f, h3tt, h3tf, h3ft, h3ff]
  ring

/-- Direct-coordinate map of upper face `1` on `dAllCollapse5` (sends weight-`< 3` vertices to their
upper-`1` initial vertex under `dAllCollapse5`, and weight-`3` vertices to `botInit5`). -/
def up1DirInit (v : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
    dAllCollapse5 ⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩
  else botInit5

theorem up1DirInit_injective_on_lt3 :
    ∀ u v : NonTop4, Cube.weight u.1 < 3 → Cube.weight v.1 < 3 →
      up1DirInit u = up1DirInit v → u = v := by
  have hchar : ∀ u : NonTop4, Cube.weight u.1 < 3 →
      (u = bSub ∧ up1DirInit u = w1Init 0) ∨
      (u ≠ bSub ∧ (up1DirInit u).1 = Fin.insertNth (1 : Fin 5) true u.1 ∧ up1DirInit u ≠ w1Init 0) := by
    decide
  intro u v hu hv heq
  rcases hchar u hu with ⟨rfl, hu0⟩ | ⟨_, hu1, hune⟩
  · rcases hchar v hv with ⟨rfl, _⟩ | ⟨_, _, hvne⟩
    · rfl
    · exact absurd (heq.symm.trans hu0) hvne
  · rcases hchar v hv with ⟨rfl, hv0⟩ | ⟨_, hv1, _⟩
    · exact absurd (heq.trans hv0) hune
    · have hval : (Fin.insertNth (1 : Fin 5) true u.1 : Vertex 5) =
          (Fin.insertNth (1 : Fin 5) true v.1 : Vertex 5) := by
        rw [← hu1, ← hv1, heq]
      exact Subtype.ext (funext fun i ↦ by
        simpa [Fin.insertNth_apply_succAbove] using congrFun hval ((1 : Fin 5).succAbove i))

theorem notMem_vars_rename_up1DirInit {F : MvPolynomial NonTop4 K}
    (hF : ∀ m : Fin 4, w3Sub m ∉ F.vars) {w : InitialVertex 4}
    (hw : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w) :
    w ∉ (rename up1DirInit F).vars := by
  intro hmem
  obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (vars_rename up1DirInit F hmem)
  have hlt : Cube.weight u.1 < 3 := by
    by_contra hge
    have hw3 : Cube.weight u.1 = 3 := weight_eq_three_of_not_lt_three u hge
    have hu_eq : u = w3Sub (lagW3Idx u.1) := Subtype.ext (lagW3_lagW3Idx hw3).symm
    exact hF (lagW3Idx u.1) (hu_eq ▸ hu)
  exact hw u hlt huw

theorem eq_zero_of_rename_up1DirInit_eq_zero [Infinite K] {F : MvPolynomial NonTop4 K}
    (hF : ∀ m : Fin 4, w3Sub m ∉ F.vars) (h0 : rename up1DirInit F = 0) : F = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
    one_ne_zero fun g _ ↦ ?_
  let a : InitialData 4 K := fun w ↦
    if hex : ∃ u : NonTop4, Cube.weight u.1 < 3 ∧ up1DirInit u = w then g hex.choose else 0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_rename] at hev
  rw [← hev]
  refine eval_congr_vars fun u hu ↦ ?_
  have hlt : Cube.weight u.1 < 3 := by
    by_contra hge
    have hw3 : Cube.weight u.1 = 3 := weight_eq_three_of_not_lt_three u hge
    exact hF (lagW3Idx u.1) ((Subtype.ext (lagW3_lagW3Idx hw3).symm : u = w3Sub (lagW3Idx u.1)) ▸ hu)
  have hex : ∃ u' : NonTop4, Cube.weight u'.1 < 3 ∧ up1DirInit u' = up1DirInit u := ⟨u, hlt, rfl⟩
  have hch := hex.choose_spec
  have heq : hex.choose = u := up1DirInit_injective_on_lt3 hex.choose u hch.1 hlt hch.2
  simp only [Function.comp_apply, a, dif_pos hex, heq]

/-- The cleared 8-term master polynomial of `R|_{y₀ = 0}` at upper `1` of `dAllCollapse5`. -/
noncomputable def masterPoly (P : MvPolynomial (Vertex 4) K) (R : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  let f (b1 b2 b3 : Bool) := rename up1DirInit (coeffY123 R b1 b2 b3)
  let A2 := A_init P 2
  let A3 := A_init P 3
  let A4 := A_init P 4
  let BO2 := β_init P 2 * O_init 2
  let BO3 := β_init P 3 * O_init 3
  let BO4 := β_init P 4 * O_init 4
  f false false false * A2 * A3 * A4
    - f true false false * BO2 * A3 * A4
    - f false true false * BO3 * A2 * A4
    - f false false true * BO4 * A2 * A3
    + f true true false * BO2 * BO3 * A4
    + f true false true * BO2 * BO4 * A3
    + f false true true * BO3 * BO4 * A2
    - f true true true * BO2 * BO3 * BO4

private theorem eval_masterPoly_gen (a : InitialData 4 K)
    (f : Bool → Bool → Bool → MvPolynomial (InitialVertex 4) K)
    (A BO : Fin 5 → MvPolynomial (InitialVertex 4) K)
    {j2 j3 j4 : Fin 5} (hj2 : j2 = 2) (hj3 : j3 = 3) (hj4 : j4 = 4) :
    eval a (f false false false * A j2 * A j3 * A j4
      - f true false false * BO j2 * A j3 * A j4
      - f false true false * BO j3 * A j2 * A j4
      - f false false true * BO j4 * A j2 * A j3
      + f true true false * BO j2 * BO j3 * A j4
      + f true false true * BO j2 * BO j4 * A j3
      + f false true true * BO j3 * BO j4 * A j2
      - f true true true * BO j2 * BO j3 * BO j4) =
    eval a (f false false false) * eval a (A 2) * eval a (A 3) * eval a (A 4)
      - eval a (f true false false) * eval a (BO 2) * eval a (A 3) * eval a (A 4)
      - eval a (f false true false) * eval a (BO 3) * eval a (A 2) * eval a (A 4)
      - eval a (f false false true) * eval a (BO 4) * eval a (A 2) * eval a (A 3)
      + eval a (f true true false) * eval a (BO 2) * eval a (BO 3) * eval a (A 4)
      + eval a (f true false true) * eval a (BO 2) * eval a (BO 4) * eval a (A 3)
      + eval a (f false true true) * eval a (BO 3) * eval a (BO 4) * eval a (A 2)
      - eval a (f true true true) * eval a (BO 2) * eval a (BO 3) * eval a (BO 4) := by
  subst hj2; subst hj3; subst hj4
  simp only [map_add, map_sub, map_mul]

private theorem eval_masterPoly_eq (P : MvPolynomial (Vertex 4) K) (R : MvPolynomial NonTop4 K)
    (a : InitialData 4 K) :
    eval a (masterPoly P R) =
      eval a (rename up1DirInit (coeffY123 R false false false)) * eval a (A_init P 2) * eval a (A_init P 3) * eval a (A_init P 4)
      - eval a (rename up1DirInit (coeffY123 R true false false)) * eval a (β_init P 2 * O_init 2) * eval a (A_init P 3) * eval a (A_init P 4)
      - eval a (rename up1DirInit (coeffY123 R false true false)) * eval a (β_init P 3 * O_init 3) * eval a (A_init P 2) * eval a (A_init P 4)
      - eval a (rename up1DirInit (coeffY123 R false false true)) * eval a (β_init P 4 * O_init 4) * eval a (A_init P 2) * eval a (A_init P 3)
      + eval a (rename up1DirInit (coeffY123 R true true false)) * eval a (β_init P 2 * O_init 2) * eval a (β_init P 3 * O_init 3) * eval a (A_init P 4)
      + eval a (rename up1DirInit (coeffY123 R true false true)) * eval a (β_init P 2 * O_init 2) * eval a (β_init P 4 * O_init 4) * eval a (A_init P 3)
      + eval a (rename up1DirInit (coeffY123 R false true true)) * eval a (β_init P 3 * O_init 3) * eval a (β_init P 4 * O_init 4) * eval a (A_init P 2)
      - eval a (rename up1DirInit (coeffY123 R true true true)) * eval a (β_init P 2 * O_init 2) * eval a (β_init P 3 * O_init 3) * eval a (β_init P 4 * O_init 4) := by
  unfold masterPoly
  refine eval_masterPoly_gen a (fun b1 b2 b3 ↦ rename up1DirInit (coeffY123 R b1 b2 b3))
    (A_init P) (fun k ↦ β_init P k * O_init k) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl

private theorem eval_fourTerm_gen (a : InitialData 4 K)
    (c00 c10 c01 c11 x y u v : MvPolynomial (InitialVertex 4) K) :
    eval a (c00 * x * y - c10 * u * y - c01 * v * x + c11 * u * v) =
      eval a c00 * eval a x * eval a y - eval a c10 * eval a u * eval a y -
        eval a c01 * eval a v * eval a x + eval a c11 * eval a u * eval a v := by
  simp only [map_add, map_sub, map_mul]

private theorem masterPoly_of_seven_zero
    (f : Bool → Bool → Bool → MvPolynomial (InitialVertex 4) K)
    (A BO : Fin 5 → MvPolynomial (InitialVertex 4) K)
    {j2 j3 j4 : Fin 5} (hj2 : j2 = 2) (hj3 : j3 = 3) (hj4 : j4 = 4)
    (h0 : f false false false = 0) (h1 : f true false false = 0)
    (h2 : f false true false = 0) (h3 : f false false true = 0)
    (h12 : f true true false = 0) (h13 : f true false true = 0)
    (h23 : f false true true = 0) :
    f false false false * A j2 * A j3 * A j4
      - f true false false * BO j2 * A j3 * A j4
      - f false true false * BO j3 * A j2 * A j4
      - f false false true * BO j4 * A j2 * A j3
      + f true true false * BO j2 * BO j3 * A j4
      + f true false true * BO j2 * BO j4 * A j3
      + f false true true * BO j3 * BO j4 * A j2
      - f true true true * BO j2 * BO j3 * BO j4 =
    -(f true true true * BO 2 * BO 3 * BO 4) := by
  subst hj2; subst hj3; subst hj4
  rw [h0, h1, h2, h3, h12, h13, h23]
  ring

theorem eval_masterPoly_of_O0_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly)
    {R : MvPolynomial NonTop4 K} (hR : ∀ v, R.degreeOf v ≤ 1)
    (a : InitialData 4 K) (hO0 : eval a (O_init 0) = 0)
    (hA0 : eval a (A_init P 0) ≠ 0) (hA2 : eval a (A_init P 2) ≠ 0)
    (hA3 : eval a (A_init P 3) ≠ 0) (hA4 : eval a (A_init P 4) ≠ 0) :
    eval a (masterPoly P R) =
      eval a (A_init P 2) * eval a (A_init P 3) * eval a (A_init P 4) *
        eval (collapseUpperProf P dAllCollapse5 a 1) R := by
  set p := collapseUpperProf P dAllCollapse5 a 1
  have hB_eq (k : Fin 5) :
      eval (a ∘ dAllCollapse5) (lowerB4 (polyFn P) k) =
        eval a (β_init P k) * eval a (O_init k) := by
    rw [lowerB4_eq_rename_topBSub hMA, eval_rename, dAllCollapse5_lower_eq, hBfac,
      eval_β_init, eval_O_init]
  have hA_eq (k : Fin 5) :
      eval (a ∘ dAllCollapse5) (lowerA4 (polyFn P) k) = eval a (A_init P k) := by
    rw [A_init, eval_rename]
  have hp0 : p (w3Sub 0) = 0 := by
    change collapseUpperProf P dAllCollapse5 a 1 (w3Sub 0) = 0
    unfold collapseUpperProf
    have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
    rw [dif_neg hnw, hmc, hB_eq 0, hO0, mul_zero, neg_zero, zero_div]
  have hp1 : p (w3Sub 1) = -(eval a (β_init P 2) * eval a (O_init 2)) / eval a (A_init P 2) := by
    change collapseUpperProf P dAllCollapse5 a 1 (w3Sub 1) = _
    unfold collapseUpperProf
    have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
    rw [dif_neg hnw, hmc, hB_eq 2, hA_eq 2]
  have hp2 : p (w3Sub 2) = -(eval a (β_init P 3) * eval a (O_init 3)) / eval a (A_init P 3) := by
    change collapseUpperProf P dAllCollapse5 a 1 (w3Sub 2) = _
    unfold collapseUpperProf
    have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
    rw [dif_neg hnw, hmc, hB_eq 3, hA_eq 3]
  have hp3 : p (w3Sub 3) = -(eval a (β_init P 4) * eval a (O_init 4)) / eval a (A_init P 4) := by
    change collapseUpperProf P dAllCollapse5 a 1 (w3Sub 3) = _
    unfold collapseUpperProf
    have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
    rw [dif_neg hnw, hmc, hB_eq 4, hA_eq 4]
  have hf_eq (b1 b2 b3 : Bool) :
      eval a (rename up1DirInit (coeffY123 R b1 b2 b3)) = eval p (coeffY123 R b1 b2 b3) := by
    rw [eval_rename]
    refine eval_congr_vars fun v hv ↦ ?_
    have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
      by_contra hge
      have hw3 : Cube.weight v.1 = 3 := weight_eq_three_of_up1_not_lt_four v hge
      exact notMem_vars_coeffY123 hR b1 b2 b3 (lagW3Idx v.1)
        ((Subtype.ext (lagW3_lagW3Idx hw3).symm : v = w3Sub (lagW3Idx v.1)) ▸ hv)
    simp only [Function.comp_apply, up1DirInit, dif_pos hlt, p, collapseUpperProf]
  have hRp : eval p R = eval p (evalZeroVar (w3Sub 0) R) := by
    rw [eval_evalZeroVar, ← hp0, update_eq_self]
  rw [hRp, evalZeroVar_y0_eq_sum_coeffY123 hR, eval_masterPoly_eq]
  simp only [map_add, map_sub, map_mul, eval_X, hf_eq, hp1, hp2, hp3]
  field_simp [hA2, hA3, hA4]
  ring

/-! ## 4. Upper-`1` degeneracy on `D ∩ {O₀ = 0}`: `O_init 0 ∣ masterPoly P R` -/

/-- The specialization `φ_D0` (`dAllCollapse5` + `a₂₄, a₃₄ ↦ a₂₃`): lower `0` and lower `1` on
`block0`, lowers `2, 3, 4` on `D` with free `w`-slots, upper `0` direct coordinates free! -/
def phiD0Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if Cube.weight w.1 = 1 then w1Init 0
  else if w = w2Init 2 4 (by decide) ∨ w = w2Init 3 4 (by decide) then w2Init 2 3 (by decide)
  else w

private theorem phiD0_lower_facD (k : Fin 5) (hk : 2 ≤ k.val) :
    ∀ u : NonTop4, phiD0Collapse5 (lowerInitSub k u) =
      collEmb phiD0Collapse5 diagCollapse k (diagCollapse u) := by
  revert k hk; decide

private theorem phiD0_lower_injD (k : Fin 5) (hk : 2 ≤ k.val) :
    Injective (collEmb phiD0Collapse5 diagCollapse k) := by
  revert k hk; decide

private theorem phiD0_lower1_facB0 :
    ∀ u : NonTop4, phiD0Collapse5 (lowerInitSub 1 u) =
      collEmb phiD0Collapse5 block0Collapse 1 (block0Collapse u) := by
  decide

private theorem phiD0_lower1_injB0 :
    Injective (collEmb phiD0Collapse5 block0Collapse 1) := by
  decide

private theorem phiD0_upper0_W_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAb0 : rename block0Collapse (topASub P) ≠ 0) :
    clearedUpperW P phiD0Collapse5 0 (upSlot 0 1) ≠ 0 := by
  have hMA := h.multiAffine
  have hAD : rename diagCollapse (topASub P) ≠ 0 := fun h0 ↦
    diagAlive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hk2 : ∀ j : Fin 3, 2 ≤ ((![2, 3, 4] : Fin 3 → Fin 5) j).val := by decide
  refine clearedUpperW_ne_zero_of_skip3 h phiD0Collapse5 0 1 ![2, 3, 4]
    (by decide) (by decide) (by decide)
    ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
    (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide)
    (lower_rename_ne_zero_of_fac phiD0_lower1_facB0 phiD0_lower1_injB0 hAb0 |> fun hne ↦ by
      rwa [rename_lowerA4_eq hMA])
    (fun j ↦ by
      rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (phiD0_lower_facD _ (hk2 j))
        (phiD0_lower_injD _ (hk2 j)) hAD)
    (fun j ↦ lower_rename_ne_zero_of_fac (phiD0_lower_facD _ (hk2 j))
      (phiD0_lower_injD _ (hk2 j)) (by fin_cases j <;> exact diagAlive_y0 h))

/-- Two-point Wronskian identity for a multiaffine polynomial in slot `σ`. -/
private theorem eval_wronskianSub_two_point_diff {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ : NonTop4) (p : NonTop4 → K) (t₁ t₂ : K) :
    eval (update p σ t₁) (topASub P) * eval (update p σ t₂) (topBSub P) -
      eval (update p σ t₂) (topASub P) * eval (update p σ t₁) (topBSub P) =
      (t₁ - t₂) * eval p (wronskianSub P σ) := by
  have hA : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
  have hB : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
  have hA1 := eval_update_of_degreeOf_le_one hA p t₁
  have hA2 := eval_update_of_degreeOf_le_one hA p t₂
  have hB1 := eval_update_of_degreeOf_le_one hB p t₁
  have hB2 := eval_update_of_degreeOf_le_one hB p t₂
  have hAp := eval_update_of_degreeOf_le_one hA p (p σ)
  have hBp := eval_update_of_degreeOf_le_one hB p (p σ)
  rw [update_eq_self] at hAp hBp
  rw [wronskianSub, map_sub, map_mul, map_mul, hA1, hA2, hB1, hB2, hAp, hBp]
  ring

/-- Moving `w := edgeY5 0 1` changes `lowerZ` of lower `1` whenever `W_{y₀}(L₁) ≠ 0`. -/
private theorem lowerZ_ne_of_wronskian_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) {t₁ t₂ : K} (hne : t₁ ≠ t₂)
    (hW : eval ((a ∘ dAllCollapse5) ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0)
    (hA1 : eval (update a (edgeY5 0 1 (by decide)) t₁ ∘ dAllCollapse5) (lowerA4 (polyFn P) 1) ≠ 0)
    (hA2 : eval (update a (edgeY5 0 1 (by decide)) t₂ ∘ dAllCollapse5) (lowerA4 (polyFn P) 1) ≠ 0) :
    lowerZ P dAllCollapse5 (update a (edgeY5 0 1 (by decide)) t₁) 1 ≠
      lowerZ P dAllCollapse5 (update a (edgeY5 0 1 (by decide)) t₂) 1 := by
  set e := edgeY5 0 1 (by decide)
  have hiff : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub 1 u) = e ↔ u = w3Sub 0 := by decide
  set x := (a ∘ dAllCollapse5) ∘ lowerInitSub 1
  have hcomp (t : K) : (update a e t ∘ dAllCollapse5) ∘ lowerInitSub 1 = update x (w3Sub 0) t := by
    funext u
    simp only [Function.comp_apply]
    by_cases hu : u = w3Sub 0
    · subst hu; rw [update_self, (hiff _).mpr rfl, update_self]
    · rw [update_of_ne hu, update_of_ne (fun h' ↦ hu ((hiff u).mp h'))]; rfl
  intro heq
  unfold lowerZ at heq
  simp only [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp] at hA1 hA2 heq
  have hcross : eval (update x (w3Sub 0) t₁) (topASub P) * eval (update x (w3Sub 0) t₂) (topBSub P) -
      eval (update x (w3Sub 0) t₂) (topASub P) * eval (update x (w3Sub 0) t₁) (topBSub P) = 0 := by
    have hmul : (-eval (update x (w3Sub 0) t₁) (topBSub P)) * eval (update x (w3Sub 0) t₂) (topASub P) =
        (-eval (update x (w3Sub 0) t₂) (topBSub P)) * eval (update x (w3Sub 0) t₁) (topASub P) := by
      exact (div_eq_div_iff hA1 hA2).mp heq
    linear_combination hmul
  rw [eval_wronskianSub_two_point_diff hMA (w3Sub 0) x t₁ t₂] at hcross
  exact mul_ne_zero (sub_ne_zero.mpr hne) hW hcross

/-- **Core Degeneracy Theorem:** When `B|_D = β_D · Ω₆(w)`, for both `R ∈ {topASub P, topBSub P}`,
`O_init 0` divides `masterPoly P R`! -/
private theorem O0_dvd_masterPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly)
    (hAb0 : rename block0Collapse (topASub P) ≠ 0)
    (R : MvPolynomial NonTop4 K) (hR_mem : R = topASub P ∨ R = topBSub P) :
    O_init 0 ∣ masterPoly P R := by
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hRdeg (v : NonTop4) : R.degreeOf v ≤ 1 := by rcases hR_mem with rfl | rfl; exact hAdeg v; exact hBdeg v
  set w34 : InitialVertex 4 := lowerInitSub 0 (lagW2Sub 0)
  set c01 : MvPolynomial (InitialVertex 4) K := pderiv w34 (O_init 0)
  set c00 : MvPolynomial (InitialVertex 4) K := evalZeroVar w34 (O_init 0)
  have hO0_decomp : O_init (K := K) 0 = X w34 * c01 + c00 :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_O_init_le_one 0 0)
  have hO0_eval_param (a : InitialData 4 K) (hc : eval a c01 ≠ 0) :
      eval (update a w34 (-eval a c00 / eval a c01)) (O_init 0) = 0 := by
    have hc1_eq : eval (update a w34 (-eval a c00 / eval a c01)) c01 = eval a c01 :=
      eval_congr_vars fun u hu ↦ update_of_ne (fun he : u = w34 ↦
        notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_O_init_le_one 0 0) (he ▸ hu)) _ _
    have hc0_eq : eval (update a w34 (-eval a c00 / eval a c01)) c00 = eval a c00 :=
      eval_congr_vars fun u hu ↦ update_of_ne (fun he : u = w34 ↦
        notMem_vars_evalZeroVar w34 (O_init 0) (he ▸ hu)) _ _
    rw [hO0_decomp, map_add, map_mul, eval_X, update_self, hc1_eq, hc0_eq]
    field_simp [hc]; ring
  have hc01_ne : c01 ≠ 0 := pderiv_O_init_ne_zero 0 0
  have hphiD0_c01_ne : rename phiD0Collapse5 c01 ≠ 0 := by
    intro h0
    let aw : InitialData 4 K := fun w ↦
      if w = w2Init 2 3 (by decide) ∨ w = w2Init 1 3 (by decide) then 1 else 0
    have hev := congrArg (MvPolynomial.eval aw) h0
    dsimp only [c01] at hev
    rw [map_zero, eval_rename, pderiv_O_init_eq 0 0, eval_rename] at hev
    have hw : (aw ∘ phiD0Collapse5) ∘ (lowerInitSub 0 ∘ lagW2Sub) = ![1, 1, 1, 0, 1, 0] := by
      funext i; fin_cases i
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 0))) = 1
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 0)) = w2Init 2 3 (by decide) := by decide
        simp [aw, this]
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 1))) = 1
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 1)) = w2Init 2 3 (by decide) := by decide
        simp [aw, this]
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 2))) = 1
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 2)) = w2Init 2 3 (by decide) := by decide
        simp [aw, this]
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 3))) = 0
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 3)) ≠ w2Init 2 3 (by decide) ∧
            phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 3)) ≠ w2Init 1 3 (by decide) := by decide
        simp [aw, this.1, this.2]
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 4))) = 1
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 4)) = w2Init 1 3 (by decide) := by decide
        simp [aw, this]
      · change aw (phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 5))) = 0
        have : phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 5)) ≠ w2Init 2 3 (by decide) ∧
            phiD0Collapse5 (lowerInitSub 0 (lagW2Sub 5)) ≠ w2Init 1 3 (by decide) := by decide
        simp [aw, this.1, this.2]
    rw [hw, eval_pderiv_omega6Poly_0] at hev
    simp at hev
  have hphiD0_O0 (a : InitialData 4 K) : eval (a ∘ phiD0Collapse5) (O_init 0) = 0 := by
    rw [eval_O_init, wLower_comp_eq a phiD0Collapse5 0
      ![w2Init 2 3 (by decide), w2Init 2 3 (by decide), w2Init 2 3 (by decide),
        w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
    have heq : (fun i : Fin 6 ↦ a ((![w2Init 2 3 (by decide), w2Init 2 3 (by decide),
        w2Init 2 3 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
        w2Init 1 2 (by decide)] : Fin 6 → InitialVertex 4) i)) =
        ![a (w2Init 2 3 (by decide)), a (w2Init 2 3 (by decide)), a (w2Init 2 3 (by decide)),
          a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)), a (w2Init 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact eval_omega6Poly_block0 _ _ _ _
  have hphiD0_lin (a : InitialData 4 K) :
      eval (a ∘ phiD0Collapse5) c01 * (a ∘ phiD0Collapse5) w34 + eval (a ∘ phiD0Collapse5) c00 = 0 := by
    have h0 := hphiD0_O0 a
    rw [hO0_decomp, map_add, map_mul, eval_X] at h0
    linear_combination h0
  have hclear_ne_of_phiD0 {Q : MvPolynomial (InitialVertex 4) K}
      (hQ : rename phiD0Collapse5 Q ≠ 0) : clearSlot w34 c01 c00 Q ≠ 0 := by
    obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hphiD0_c01_ne hQ)
    rw [map_mul, eval_rename, eval_rename] at hb
    exact clearSlot_ne_zero_of_exists w34 c01 c00 Q (b ∘ phiD0Collapse5)
      (mul_ne_zero_iff.mp hb).1 (hphiD0_lin b) (mul_ne_zero_iff.mp hb).2
  have hphiD0_comp_dAll : phiD0Collapse5 ∘ dAllCollapse5 = phiD0Collapse5 := by
    funext w; revert w; decide
  have hAD : rename diagCollapse (topASub P) ≠ 0 := fun h0 ↦
    diagAlive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hphiD0_lower0_facB0 : ∀ u : NonTop4, phiD0Collapse5 (lowerInitSub 0 u) =
      collEmb phiD0Collapse5 block0Collapse 0 (block0Collapse u) := by decide
  have hphiD0_lower0_injB0 : Injective (collEmb phiD0Collapse5 block0Collapse 0) := by decide
  have hA_clear_ne (k : Fin 5) : clearSlot w34 c01 c00 (A_init P k) ≠ 0 := by
    refine hclear_ne_of_phiD0 ?_
    rw [A_init, rename_rename, hphiD0_comp_dAll, rename_lowerA4_eq hMA]
    fin_cases k
    · exact lower_rename_ne_zero_of_fac hphiD0_lower0_facB0 hphiD0_lower0_injB0 hAb0
    · exact lower_rename_ne_zero_of_fac phiD0_lower1_facB0 phiD0_lower1_injB0 hAb0
    · exact lower_rename_ne_zero_of_fac (phiD0_lower_facD 2 (by decide)) (phiD0_lower_injD 2 (by decide)) hAD
    · exact lower_rename_ne_zero_of_fac (phiD0_lower_facD 3 (by decide)) (phiD0_lower_injD 3 (by decide)) hAD
    · exact lower_rename_ne_zero_of_fac (phiD0_lower_facD 4 (by decide)) (phiD0_lower_injD 4 (by decide)) hAD
  have hWU0_clear_ne : clearSlot w34 c01 c00 (clearedUpperW P dAllCollapse5 0 (w3Sub 0)) ≠ 0 := by
    refine hclear_ne_of_phiD0 ?_
    have hren1 (Q : MvPolynomial NonTop4 K) :
        rename phiD0Collapse5 (clearedCollapseUpper P dAllCollapse5 0 Q) =
          clearedCollapseUpper P phiD0Collapse5 0 Q := by
      rw [← rename_clearedCollapseUpper P dAllCollapse5 0 Q, rename_rename, hphiD0_comp_dAll,
        rename_clearedCollapseUpper]
    have hren : rename phiD0Collapse5 (clearedUpperW P dAllCollapse5 0 (w3Sub 0)) =
        clearedUpperW P phiD0Collapse5 0 (upSlot 0 1) := by
      have hus : (w3Sub 0 : NonTop4) = upSlot 0 1 := by decide
      rw [hus]
      unfold clearedUpperW
      rw [map_sub, map_mul, map_mul, hren1, hren1, hren1, hren1]
    rw [hren]
    exact phiD0_upper0_W_ne_zero h hAb0
  set W1_init : MvPolynomial (InitialVertex 4) K :=
    rename (dAllCollapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0))
  have hW1_clear_ne : clearSlot w34 c01 c00 W1_init ≠ 0 := by
    have hWdiag : rename diagCollapse (wronskianSub P (w3Sub 0)) ≠ 0 := diagAlive_y0 h
    have hdiff_ne : (X (lagW2Sub 1) - X (lagW2Sub 2) : MvPolynomial NonTop4 K) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun v : NonTop4 ↦ if v = lagW2Sub 1 then (1 : K) else 0)) h0
      simp only [map_sub, eval_X, map_zero, ↓reduceIte,
        show lagW2Sub 2 ≠ lagW2Sub 1 by decide, sub_zero] at hev
      exact one_ne_zero hev
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hWdiag hdiff_ne)
    rw [map_mul, eval_rename, map_sub, eval_X, eval_X] at hg
    have hgW : eval (g ∘ diagCollapse) (wronskianSub P (w3Sub 0)) ≠ 0 := (mul_ne_zero_iff.mp hg).1
    have hg12 : g (lagW2Sub 1) ≠ g (lagW2Sub 2) := sub_ne_zero.mp (mul_ne_zero_iff.mp hg).2
    obtain ⟨a12_val, ha12_ne⟩ := Infinite.exists_notMem_finset ({g (lagW2Sub 0)} : Finset K)
    have ha12 : g (lagW2Sub 0) ≠ a12_val := fun he ↦ ha12_ne (Finset.mem_singleton.mpr he.symm)
    let a : InitialData 4 K := fun w ↦
      if hex : ∃ u : NonTop4, lowerInitSub 1 u = w then (g ∘ diagCollapse) hex.choose
      else if w = w2Init 1 4 (by decide) ∨ w = w2Init 1 3 (by decide) then g (lagW2Sub 0)
      else if w = w2Init 1 2 (by decide) then a12_val
      else 0
    have ha_L1 (u : NonTop4) : a (lowerInitSub 1 u) = (g ∘ diagCollapse) u := by
      have hex : ∃ u' : NonTop4, lowerInitSub 1 u' = lowerInitSub 1 u := ⟨u, rfl⟩
      have heq : hex.choose = u := lowerInitSub_injective 1 hex.choose_spec
      simp only [a, dif_pos hex, heq]
    have ha_L1_dAll : (a ∘ dAllCollapse5) ∘ lowerInitSub 1 = g ∘ diagCollapse := by
      funext u
      rw [dAllCollapse5_lower_eq]
      have hbot : a botInit5 = g bSub := by
        have h := ha_L1 bSub
        have hb : lowerInitSub 1 bSub = botInit5 := by decide
        have hd : diagCollapse bSub = bSub := by decide
        rwa [hb, Function.comp_apply, hd] at h
      have hu0 : a (w1Init 0) = g (w1Sub 0) := by
        have h := ha_L1 (w1Sub 0)
        have hw : lowerInitSub 1 (w1Sub 0) = w1Init 0 := by decide
        have hd : diagCollapse (w1Sub 0) = w1Sub 0 := by decide
        rwa [hw, Function.comp_apply, hd] at h
      have hw (i : Fin 6) : wLower a 1 i = g (lagW2Sub i) := by
        unfold wLower; rw [ha_L1]
        have hd : diagCollapse (lagW2Sub i) = lagW2Sub i := by revert i; decide
        rw [Function.comp_apply, hd]
      have hy (m : Fin 4) : yLower a 1 m = g (w3Sub m) := by
        unfold yLower; rw [ha_L1]
        have hd : diagCollapse (w3Sub m) = w3Sub m := by revert m; decide
        rw [Function.comp_apply, hd]
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ u = bSub ∧ diagCollapse u = bSub) ∨
          (Cube.weight u.1 = 1 ∧ diagCollapse u = w1Sub 0) ∨
          (Cube.weight u.1 = 2 ∧ diagCollapse u = lagW2Sub (lagW2Idx u.1)) ∨
          (Cube.weight u.1 = 3 ∧ diagCollapse u = w3Sub (lagW3Idx u.1)) := by decide
      rcases hcase u with ⟨hw0, _, hd⟩ | ⟨hw1, hd⟩ | ⟨hw2, hd⟩ | ⟨hw3, hd⟩
      · simp [w1DiagProfile, hw0, hbot, Function.comp_apply, hd]
      · simp [w1DiagProfile, hw1, hu0, Function.comp_apply, hd]
      · simp [w1DiagProfile, hw2, hw, Function.comp_apply, hd]
      · simp [w1DiagProfile, hw3, hy, Function.comp_apply, hd]
    have ha_w0 : wLower a 0 = ![g (lagW2Sub 0), g (lagW2Sub 1), g (lagW2Sub 2),
        g (lagW2Sub 0), g (lagW2Sub 0), a12_val] := by
      funext i; fin_cases i
      · change a (lowerInitSub 0 (lagW2Sub 0)) = _
        have h : lowerInitSub 0 (lagW2Sub 0) = lowerInitSub 1 (lagW2Sub 0) := by decide
        rw [h, ha_L1]; simp [Function.comp_apply, show diagCollapse (lagW2Sub 0) = lagW2Sub 0 by decide]
      · change a (lowerInitSub 0 (lagW2Sub 1)) = _
        have h : lowerInitSub 0 (lagW2Sub 1) = lowerInitSub 1 (lagW2Sub 1) := by decide
        rw [h, ha_L1]; simp [Function.comp_apply, show diagCollapse (lagW2Sub 1) = lagW2Sub 1 by decide]
      · change a (lowerInitSub 0 (lagW2Sub 2)) = _
        have h : lowerInitSub 0 (lagW2Sub 2) = lowerInitSub 1 (lagW2Sub 2) := by decide
        rw [h, ha_L1]; simp [Function.comp_apply, show diagCollapse (lagW2Sub 2) = lagW2Sub 2 by decide]
      · change a (lowerInitSub 0 (lagW2Sub 3)) = g (lagW2Sub 0)
        have heq : lowerInitSub 0 (lagW2Sub 3) = w2Init 1 4 (by decide) := by decide
        have hno : ¬ ∃ u : NonTop4, lowerInitSub 1 u = w2Init 1 4 (by decide) := by decide
        rw [heq]; dsimp only [a]; rw [dif_neg hno]; simp
      · change a (lowerInitSub 0 (lagW2Sub 4)) = g (lagW2Sub 0)
        have heq : lowerInitSub 0 (lagW2Sub 4) = w2Init 1 3 (by decide) := by decide
        have hno : ¬ ∃ u : NonTop4, lowerInitSub 1 u = w2Init 1 3 (by decide) := by decide
        rw [heq]; dsimp only [a]; rw [dif_neg hno]; simp
      · change a (lowerInitSub 0 (lagW2Sub 5)) = a12_val
        have heq : lowerInitSub 0 (lagW2Sub 5) = w2Init 1 2 (by decide) := by decide
        have hno : ¬ ∃ u : NonTop4, lowerInitSub 1 u = w2Init 1 2 (by decide) := by decide
        have hne1 : w2Init 1 2 (by decide) ≠ w2Init 1 4 (by decide) := by decide
        have hne2 : w2Init 1 2 (by decide) ≠ w2Init 1 3 (by decide) := by decide
        rw [heq]; dsimp only [a]; rw [dif_neg hno]; simp [hne1, hne2]
    have ha_O0 : eval a (O_init 0) = 0 := by
      rw [eval_O_init, ha_w0]; exact eval_omega6Poly_block1 _ _ _ _
    have ha_c01 : eval a c01 ≠ 0 := by
      dsimp only [c01]
      rw [pderiv_O_init_eq 0 0, eval_rename]
      change eval (wLower a 0) (pderiv 0 omega6Poly) ≠ 0
      rw [ha_w0, eval_pderiv_omega6Poly_0]
      have hfac : g (lagW2Sub 1) * g (lagW2Sub 0) - g (lagW2Sub 1) * a12_val +
          g (lagW2Sub 2) * a12_val - g (lagW2Sub 2) * g (lagW2Sub 0) +
          g (lagW2Sub 0) * a12_val - g (lagW2Sub 0) * a12_val =
          (g (lagW2Sub 1) - g (lagW2Sub 2)) * (g (lagW2Sub 0) - a12_val) := by ring
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfac] using
        mul_ne_zero (sub_ne_zero.mpr hg12) (sub_ne_zero.mpr ha12)
    have ha_lin : eval a c01 * a w34 + eval a c00 = 0 := by
      rw [hO0_decomp, map_add, map_mul, eval_X] at ha_O0; linear_combination ha_O0
    have ha_W1 : eval a W1_init ≠ 0 := by
      dsimp only [W1_init]
      rw [eval_rename, ← Function.comp_assoc, ha_L1_dAll]; exact hgW
    exact clearSlot_ne_zero_of_exists w34 c01 c00 W1_init a ha_c01 ha_lin ha_W1
  set G_good : MvPolynomial (InitialVertex 4) K :=
    c01 * (∏ k : Fin 5, clearSlot w34 c01 c00 (A_init P k)) *
      clearSlot w34 c01 c00 W1_init *
      clearSlot w34 c01 c00 (clearedUpperW P dAllCollapse5 0 (w3Sub 0))
  have hG_good_ne : G_good ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hc01_ne
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_clear_ne k)) hW1_clear_ne) hWU0_clear_ne
  have hclear_master_0 : clearSlot w34 c01 c00 (masterPoly P R) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_good_ne fun a ha ↦ ?_
    simp only [G_good, map_mul, map_prod] at ha
    have hc1 : eval a c01 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
    have hA_cl (k : Fin 5) : eval a (clearSlot w34 c01 c00 (A_init P k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2 k (Finset.mem_univ k)
    have hW1_cl : eval a (clearSlot w34 c01 c00 W1_init) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hWU0_cl : eval a (clearSlot w34 c01 c00 (clearedUpperW P dAllCollapse5 0 (w3Sub 0))) ≠ 0 :=
      (mul_ne_zero_iff.mp ha).2
    set a' : InitialData 4 K := update a w34 (-eval a c00 / eval a c01)
    have hA_a' (k : Fin 5) : eval a' (A_init P k) ≠ 0 := by
      have h1 := hA_cl k; rw [eval_clearSlot w34 c01 c00 _ a hc1] at h1
      exact (mul_ne_zero_iff.mp h1).2
    have hW1_a' : eval ((a' ∘ dAllCollapse5) ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 := by
      rw [eval_clearSlot w34 c01 c00 W1_init a hc1] at hW1_cl
      have h1 := (mul_ne_zero_iff.mp hW1_cl).2
      dsimp only [W1_init] at h1
      rw [eval_rename, ← Function.comp_assoc] at h1
      exact h1
    have hWU0_a' : eval (collapseUpperProf P dAllCollapse5 a' 0) (wronskianSub P (w3Sub 0)) ≠ 0 := by
      rw [eval_clearSlot w34 c01 c00 _ a hc1] at hWU0_cl
      have h1 := (mul_ne_zero_iff.mp hWU0_cl).2
      have hlow0 (m : Fin 5) (hm : m ≠ 0) : eval (a' ∘ dAllCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
        rw [← eval_rename]; exact hA_a' m
      rw [eval_clearedUpperW hMA dAllCollapse5 0 (w3Sub 0) a' hlow0] at h1
      exact (mul_ne_zero_iff.mp h1).2
    have hO0_a' : eval a' (O_init 0) = 0 := hO0_eval_param a hc1
    set e := edgeY5 0 1 (by decide)
    have hA_deg_e (k : Fin 5) : (A_init P k).degreeOf e ≤ 1 := by
      have h1 : (A_init P k).degreeOf e ≤ (topASub P).degreeOf (w3Sub 0) ∨ (A_init P k).degreeOf e = 0 := by
        by_cases hk : k = 0 ∨ k = 1
        · left
          have hiff : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub k u) = e ↔ u = w3Sub 0 := by
            rcases hk with rfl | rfl <;> decide
          rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename, degreeOf_eq_sup]
          refine Finset.sup_le fun m hm ↦ ?_
          have hc := mem_support_iff.mp hm
          rw [(topASub P).as_sum, map_sum, coeff_sum] at hc
          obtain ⟨d, hd, hdm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
          rw [rename_monomial, coeff_monomial] at hdm
          have hmd : Finsupp.mapDomain (dAllCollapse5 ∘ lowerInitSub k) d = m := by
            by_contra hne; exact hdm (if_neg hne)
          rw [← hmd, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
            Finset.sum_eq_single (w3Sub 0)]
          · rw [Function.comp_apply, (hiff _).mpr rfl, Finsupp.single_eq_same]
            exact monomial_le_degreeOf (w3Sub 0) hd
          · intro u _ hune
            rw [Finsupp.single_apply, Function.comp_apply,
              ite_eq_right_iff.mpr fun h' ↦ absurd ((hiff u).mp h') hune]
          · intro h0; simp [Finsupp.notMem_support_iff.mp h0]
        · right
          have hno : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub k u) ≠ e := by
            fin_cases k <;> simp_all <;> decide
          have hnot : e ∉ (A_init P k).vars := by
            rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename]
            intro hmem
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
            exact hno u hu
          exact not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp hnot)
      rcases h1 with hle | h0
      · exact hle.trans (hAdeg (w3Sub 0))
      · omega
    have exists_good_t2 : ∃ t₂ : K, t₂ ≠ a' e ∧
        eval (update a' e t₂) (A_init P 0) ≠ 0 ∧ eval (update a' e t₂) (A_init P 1) ≠ 0 := by
      classical
      let bad0 : Finset K :=
        if h0 : eval a' (pderiv e (A_init P 0)) = 0 then ∅
        else {-eval (update a' e 0) (A_init P 0) / eval a' (pderiv e (A_init P 0))}
      let bad1 : Finset K :=
        if h1 : eval a' (pderiv e (A_init P 1)) = 0 then ∅
        else {-eval (update a' e 0) (A_init P 1) / eval a' (pderiv e (A_init P 1))}
      obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset ({a' e} ∪ bad0 ∪ bad1)
      have hne : t₂ ≠ a' e := fun he ↦ ht₂ (by simp [he])
      have hnot0 : t₂ ∉ bad0 := fun hm ↦ ht₂ (by simp [hm])
      have hnot1 : t₂ ∉ bad1 := fun hm ↦ ht₂ (by simp [hm])
      have hgood (k : Fin 5) (hAk : eval a' (A_init P k) ≠ 0) (hdeg : (A_init P k).degreeOf e ≤ 1)
          (hnb : t₂ ∉ (if eval a' (pderiv e (A_init P k)) = 0 then (∅ : Finset K)
            else {-eval (update a' e 0) (A_init P k) / eval a' (pderiv e (A_init P k))})) :
          eval (update a' e t₂) (A_init P k) ≠ 0 := by
        rw [eval_update_of_degreeOf_le_one hdeg a' t₂]
        by_cases hd : eval a' (pderiv e (A_init P k)) = 0
        · rw [hd, mul_zero, zero_add]
          have ha' := eval_update_of_degreeOf_le_one hdeg a' (a' e)
          rw [update_eq_self, hd, mul_zero, zero_add] at ha'
          rwa [← ha']
        · rw [if_neg hd, Finset.mem_singleton] at hnb
          intro h0; apply hnb; rw [eq_div_iff hd]; linear_combination h0
      exact ⟨t₂, hne, hgood 0 (hA_a' 0) (hA_deg_e 0) hnot0, hgood 1 (hA_a' 1) (hA_deg_e 1) hnot1⟩
    obtain ⟨t₂, ht₂_ne, hA0_t2, hA1_t2⟩ := exists_good_t2
    set a₂ : InitialData 4 K := update a' e t₂
    have he_not_w (k : Fin 5) (i : Fin 6) : lowerInitSub k (lagW2Sub i) ≠ e := by
      revert k i; decide
    have he_not_L234 (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) (u : NonTop4) :
        dAllCollapse5 (lowerInitSub k u) ≠ e := by
      have hall : ∀ (k' : Fin 5) (u' : NonTop4), (k' = 2 ∨ k' = 3 ∨ k' = 4) →
          dAllCollapse5 (lowerInitSub k' u') ≠ edgeY5 0 1 (by decide) := by decide
      exact hall k u hk
    have hO0_a2 : eval a₂ (O_init 0) = 0 := by
      rw [eval_O_init]
      have hw : wLower a₂ 0 = wLower a' 0 := by
        funext i; exact update_of_ne (he_not_w 0 i) _ _
      rw [hw, ← eval_O_init]; exact hO0_a'
    have hA_a2_234 (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) : eval a₂ (A_init P k) = eval a' (A_init P k) := by
      rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename, eval_rename, eval_rename]
      refine eval_congr_vars fun u _ ↦ update_of_ne (he_not_L234 k hk u) _ _
    have hB_a2_234 (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
        eval (a₂ ∘ dAllCollapse5) (lowerB4 (polyFn P) k) =
          eval (a' ∘ dAllCollapse5) (lowerB4 (polyFn P) k) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
      refine eval_congr_vars fun u _ ↦ update_of_ne (he_not_L234 k hk u) _ _
    have hprof1_eq : collapseUpperProf P dAllCollapse5 a₂ 1 = collapseUpperProf P dAllCollapse5 a' 1 := by
      have hm_all : ∀ v' : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v'.1) < 4 →
          missCoord (Fin.insertNth (1 : Fin 5) true v'.1) = 0 ∨
          missCoord (Fin.insertNth (1 : Fin 5) true v'.1) = 2 ∨
          missCoord (Fin.insertNth (1 : Fin 5) true v'.1) = 3 ∨
          missCoord (Fin.insertNth (1 : Fin 5) true v'.1) = 4 := by decide
      funext v; unfold collapseUpperProf
      split_ifs with hw
      · exact update_of_ne (by revert v hw; decide) _ _
      · rcases hm_all v hw with hm0 | hm234
        · simp only [hm0, lowerB4_eq_rename_topBSub hMA, eval_rename, dAllCollapse5_lower_eq, hBfac,
            ← eval_O_init, hO0_a2, hO0_a', mul_zero, neg_zero, zero_div]
        · set m := missCoord (Fin.insertNth (1 : Fin 5) true v.1)
          rw [hB_a2_234 m hm234]
          have hAeq : eval (a₂ ∘ dAllCollapse5) (lowerA4 (polyFn P) m) =
              eval (a' ∘ dAllCollapse5) (lowerA4 (polyFn P) m) := by
            rw [← eval_rename, ← eval_rename]; exact hA_a2_234 m hm234
          rw [hAeq]
    have hprof0_eq : collapseUpperProf P dAllCollapse5 a₂ 0 =
        update (collapseUpperProf P dAllCollapse5 a' 0) (w3Sub 0) (lowerZ P dAllCollapse5 a₂ 1) := by
      funext v
      by_cases hv : v = w3Sub 0
      · subst hv; rw [update_self]
        unfold collapseUpperProf lowerZ
        have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
        have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
        rw [dif_neg hnw, hmc]
      · rw [update_of_ne hv]; unfold collapseUpperProf
        split_ifs with hw
        · exact update_of_ne (by revert v hw; decide) _ _
        · set m := missCoord (Fin.insertNth (0 : Fin 5) true v.1)
          have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by revert v hv hw; decide
          rw [hB_a2_234 m hm234]
          have hAeq : eval (a₂ ∘ dAllCollapse5) (lowerA4 (polyFn P) m) =
              eval (a' ∘ dAllCollapse5) (lowerA4 (polyFn P) m) := by
            rw [← eval_rename, ← eval_rename]; exact hA_a2_234 m hm234
          rw [hAeq]
    have hcross_at (b : InitialData 4 K) (hAb : ∀ k : Fin 5, eval b (A_init P k) ≠ 0) :
        eval (collapseUpperProf P dAllCollapse5 b 1) (topBSub P) *
            eval (collapseUpperProf P dAllCollapse5 b 0) (topASub P) =
          eval (collapseUpperProf P dAllCollapse5 b 0) (topBSub P) *
            eval (collapseUpperProf P dAllCollapse5 b 1) (topASub P) := by
      have hc := congrArg (MvPolynomial.eval (b ∘ dAllCollapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
      have hlow (r : Fin 5) (j : Fin 5) (_ : j ≠ r) : eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j) ≠ 0 := by
        rw [← eval_rename]; exact hAb j
      rw [map_zero, crossPoly4, map_sub, map_mul, map_mul,
        eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ dAllCollapse5) 0 (hlow 0),
        eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ dAllCollapse5) 0 (hlow 0),
        eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ dAllCollapse5) 1 (hlow 1),
        eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ dAllCollapse5) 1 (hlow 1)] at hc
      have hsc0 : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow 0 j (Finset.mem_erase.mp hj).1
      have hsc1 : (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow 1 j (Finset.mem_erase.mp hj).1
      have hfac : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
          (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
          (eval (collapseUpperProf P dAllCollapse5 b 1) (topBSub P) *
              eval (collapseUpperProf P dAllCollapse5 b 0) (topASub P) -
            eval (collapseUpperProf P dAllCollapse5 b 0) (topBSub P) *
              eval (collapseUpperProf P dAllCollapse5 b 1) (topASub P)) = 0 := by
        change ((∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P dAllCollapse5 b 0) (topBSub P)) *
          ((∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P dAllCollapse5 b 1) (topASub P)) -
          ((∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P dAllCollapse5 b 1) (topBSub P)) *
          ((∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (b ∘ dAllCollapse5) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P dAllCollapse5 b 0) (topASub P)) = 0 at hc
        linear_combination -hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hsc0 hsc1))
    have hAb2 : ∀ k : Fin 5, eval a₂ (A_init P k) ≠ 0 := by
      intro k; fin_cases k
      · exact hA0_t2
      · exact hA1_t2
      · change eval a₂ (A_init P 2) ≠ 0; rw [hA_a2_234 2 (Or.inl rfl)]; exact hA_a' 2
      · change eval a₂ (A_init P 3) ≠ 0; rw [hA_a2_234 3 (Or.inr (Or.inl rfl))]; exact hA_a' 3
      · change eval a₂ (A_init P 4) ≠ 0; rw [hA_a2_234 4 (Or.inr (Or.inr rfl))]; exact hA_a' 4
    have hc1' := hcross_at a' hA_a'
    have hc2' := hcross_at a₂ hAb2
    rw [hprof1_eq, hprof0_eq] at hc2'
    have hZ1_ne : lowerZ P dAllCollapse5 a' 1 ≠ lowerZ P dAllCollapse5 a₂ 1 := by
      have ha'_eq : update a' e (a' e) = a' := update_eq_self e a'
      rw [← ha'_eq]
      exact lowerZ_ne_of_wronskian_ne_zero hMA a' ht₂_ne.symm hW1_a'
        (by rw [ha'_eq, ← eval_rename]; exact hA_a' 1)
        (by rw [← eval_rename]; exact hA1_t2)
    have hp0_val : collapseUpperProf P dAllCollapse5 a' 0 (w3Sub 0) = lowerZ P dAllCollapse5 a' 1 := by
      unfold collapseUpperProf lowerZ
      have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
      rw [dif_neg hnw, hmc]
    have hdet : eval (collapseUpperProf P dAllCollapse5 a' 0) (topASub P) *
          eval (update (collapseUpperProf P dAllCollapse5 a' 0) (w3Sub 0) (lowerZ P dAllCollapse5 a₂ 1)) (topBSub P) -
        eval (update (collapseUpperProf P dAllCollapse5 a' 0) (w3Sub 0) (lowerZ P dAllCollapse5 a₂ 1)) (topASub P) *
          eval (collapseUpperProf P dAllCollapse5 a' 0) (topBSub P) ≠ 0 := by
      have hself : update (collapseUpperProf P dAllCollapse5 a' 0) (w3Sub 0) (lowerZ P dAllCollapse5 a' 1) =
          collapseUpperProf P dAllCollapse5 a' 0 := by
        rw [← hp0_val, update_eq_self]
      have hdiff := eval_wronskianSub_two_point_diff hMA (w3Sub 0) (collapseUpperProf P dAllCollapse5 a' 0)
        (lowerZ P dAllCollapse5 a' 1) (lowerZ P dAllCollapse5 a₂ 1)
      rw [hself] at hdiff
      rw [hdiff]
      exact mul_ne_zero (sub_ne_zero.mpr hZ1_ne) hWU0_a'
    have hU1_deg := eq_zero_of_two_point hc1' hc2' hdet
    have hR0 : eval (collapseUpperProf P dAllCollapse5 a' 1) R = 0 := by
      rcases hR_mem with rfl | rfl; exact hU1_deg.1; exact hU1_deg.2
    rw [eval_clearSlot w34 c01 c00 (masterPoly P R) a hc1]
    change (eval a c01) ^ ((masterPoly P R).degreeOf w34) * eval a' (masterPoly P R) = 0
    rw [eval_masterPoly_of_O0_zero hMA hBfac hRdeg a' hO0_a' (hA_a' 0) (hA_a' 2) (hA_a' 3) (hA_a' 4),
      hR0, mul_zero, mul_zero]
  exact dvd_of_clearSlot_eq_zero (prime_O_init 0) (degreeOf_O_init_le_one 0 0) hc01_ne hclear_master_0

/-! ## 5. Prime divisibility helpers and vanishing of all 8 `coeffY123` -/

/-- `O_init k ∤ A_init P k` because `A|_{D ∩ S₁} ≠ 0` (`not_block0Zero`). -/
private theorem not_O_init_dvd_A_init [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hAb0 : rename block0Collapse (topASub P) ≠ 0) (k : Fin 5) :
    ¬ O_init k ∣ A_init P k := by
  rintro ⟨Q, hQ⟩
  apply hAb0
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
    one_ne_zero fun g _ ↦ ?_
  rw [eval_rename]
  let a : InitialData 4 K := fun w ↦
    if hex : ∃ u : NonTop4, lowerInitSub k u = w then (g ∘ block0Collapse) hex.choose
    else if w = w1Init 0 then g (w1Sub 0)
    else 0
  have ha_Lk (u : NonTop4) : a (lowerInitSub k u) = (g ∘ block0Collapse) u := by
    have hex : ∃ u' : NonTop4, lowerInitSub k u' = lowerInitSub k u := ⟨u, rfl⟩
    have heq : hex.choose = u := lowerInitSub_injective k hex.choose_spec
    simp only [a, dif_pos hex, heq]
  have ha_w : wLower a k = ![g (w2Sub 1 2 (by decide)), g (w2Sub 1 2 (by decide)),
      g (w2Sub 1 2 (by decide)), g (w2Sub 0 3 (by decide)), g (w2Sub 0 2 (by decide)),
      g (w2Sub 0 1 (by decide))] := by
    funext i; fin_cases i
    · change a (lowerInitSub k (lagW2Sub 0)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 0) = w2Sub 1 2 (by decide) by decide]
    · change a (lowerInitSub k (lagW2Sub 1)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 1) = w2Sub 1 2 (by decide) by decide]
    · change a (lowerInitSub k (lagW2Sub 2)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 2) = w2Sub 1 2 (by decide) by decide]
    · change a (lowerInitSub k (lagW2Sub 3)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 3) = w2Sub 0 3 (by decide) by decide]
    · change a (lowerInitSub k (lagW2Sub 4)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 4) = w2Sub 0 2 (by decide) by decide]
    · change a (lowerInitSub k (lagW2Sub 5)) = _; rw [ha_Lk]
      simp [Function.comp_apply, show block0Collapse (lagW2Sub 5) = w2Sub 0 1 (by decide) by decide]
  have ha_O : eval a (O_init k) = 0 := by
    rw [eval_O_init, ha_w]; exact eval_omega6Poly_block0 _ _ _ _
  have ha_A : eval a (A_init P k) = 0 := by
    rw [hQ, map_mul, ha_O, zero_mul]
  have ha_prof : (a ∘ dAllCollapse5) ∘ lowerInitSub k = g ∘ block0Collapse := by
    funext u
    rw [dAllCollapse5_lower_eq]
    have hbot : a botInit5 = g bSub := by
      have h := ha_Lk bSub
      have hb_all : ∀ m : Fin 5, lowerInitSub m bSub = botInit5 := by decide
      have hd : block0Collapse bSub = bSub := by decide
      rwa [hb_all k, Function.comp_apply, hd] at h
    have hu0 : a (w1Init 0) = g (w1Sub 0) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hno : ¬ ∃ u : NonTop4, lowerInitSub 0 u = w1Init 0 := by decide
        dsimp only [a]; rw [dif_neg hno, if_pos rfl]
      · have h := ha_Lk (w1Sub 0)
        have hw_all : ∀ m : Fin 5, m ≠ 0 → lowerInitSub m (w1Sub 0) = w1Init 0 := by decide
        have hd : block0Collapse (w1Sub 0) = w1Sub 0 := by decide
        rwa [hw_all k hk0, Function.comp_apply, hd] at h
    have hw (i : Fin 6) : wLower a k i = g (block0Collapse (lagW2Sub i)) := ha_Lk (lagW2Sub i)
    have hy (m : Fin 4) : yLower a k m = g (block0Collapse (w3Sub m)) := ha_Lk (w3Sub m)
    have hcase : ∀ u : NonTop4,
        (Cube.weight u.1 = 0 ∧ u = bSub ∧ block0Collapse u = bSub) ∨
        (Cube.weight u.1 = 1 ∧ block0Collapse u = w1Sub 0) ∨
        (Cube.weight u.1 = 2 ∧ u = lagW2Sub (lagW2Idx u.1)) ∨
        (Cube.weight u.1 = 3 ∧ u = w3Sub (lagW3Idx u.1)) := by decide
    rcases hcase u with ⟨hw0, _, hd⟩ | ⟨hw1, hd⟩ | ⟨hw2, hu2⟩ | ⟨hw3, hu3⟩
    · simp [w1DiagProfile, hw0, hbot, Function.comp_apply, hd]
    · simp [w1DiagProfile, hw1, hu0, Function.comp_apply, hd]
    · simp only [w1DiagProfile, hw2, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
        ↓reduceIte, hw, Function.comp_apply, ← hu2]
    · simp only [w1DiagProfile, hw3, show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide,
        show ¬ (3 = 2) by decide, ↓reduceIte, hy, Function.comp_apply, ← hu3]
  have hAe : eval a (A_init P k) = eval (g ∘ block0Collapse) (topASub P) := by
    rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename, eval_rename, ← Function.comp_assoc, ha_prof]
  rwa [hAe] at ha_A

/-- `β_init P k ≠ 0` because `diagAlive_y0 h` forces `B|_D ≠ 0`. -/
private theorem β_init_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly)
    (k : Fin 5) : β_init P k ≠ 0 := by
  have hβ_ne : w1DiagBeta P ≠ 0 := by
    intro h0
    apply diagAlive_y0 h
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    rw [eval_rename]
    have hBg (t : K) : eval (update (g ∘ diagCollapse) (w3Sub 0) t) (topBSub P) = 0 := by
      have hprof : update (g ∘ diagCollapse) (w3Sub 0) t =
          w1DiagProfile (g bSub) (g (w1Sub 0))
            (fun i ↦ g (lagW2Sub i)) (update (fun m ↦ g (w3Sub m)) 0 t) := by
        funext u
        have hcase : ∀ u : NonTop4,
            (Cube.weight u.1 = 0 ∧ u ≠ w3Sub 0 ∧ diagCollapse u = bSub) ∨
            (Cube.weight u.1 = 1 ∧ u ≠ w3Sub 0 ∧ diagCollapse u = w1Sub 0) ∨
            (Cube.weight u.1 = 2 ∧ u ≠ w3Sub 0 ∧ diagCollapse u = lagW2Sub (lagW2Idx u.1)) ∨
            (Cube.weight u.1 = 3 ∧ diagCollapse u = w3Sub (lagW3Idx u.1) ∧ (u = w3Sub 0 ↔ lagW3Idx u.1 = 0)) := by
          decide
        rcases hcase u with ⟨hw0, hne, hd⟩ | ⟨hw1, hne, hd⟩ | ⟨hw2, hne, hd⟩ | ⟨hw3, hd, hiff⟩
        · simp [w1DiagProfile, hw0, update_of_ne hne, hd]
        · simp [w1DiagProfile, hw1, update_of_ne hne, hd]
        · simp [w1DiagProfile, hw2, update_of_ne hne, hd]
        · by_cases hu : u = w3Sub 0
          · rw [hu, update_self]
            have h0i : lagW3Idx (w3Sub 0).1 = 0 := by decide
            have hw : Cube.weight (w3Sub 0).1 = 3 := by decide
            simp [w1DiagProfile, hw, h0i]
          · have hne0 : lagW3Idx u.1 ≠ 0 := fun h' ↦ hu (hiff.mpr h')
            simp [w1DiagProfile, hw3, update_of_ne hu, update_of_ne hne0, hd]
      rw [hprof, hBfac, h0, map_zero, zero_mul]
    have hB0 : eval (g ∘ diagCollapse) (topBSub P) = 0 := by
      have := hBg (g (w3Sub 0))
      have hself : (g ∘ diagCollapse) (w3Sub 0) = g (w3Sub 0) := by
        simp [Function.comp_apply, show diagCollapse (w3Sub 0) = w3Sub 0 by decide]
      rwa [← hself, update_eq_self] at this
    have hBdeg : (topBSub P).degreeOf (w3Sub 0) ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine (w3Sub 0)
    have hpdB : eval (g ∘ diagCollapse) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
      rw [eval_pderiv_eq_sub_one_zero hBdeg, hBg 1, hBg 0, sub_self]
    rw [wronskianSub, map_sub, map_mul, map_mul, hB0, hpdB, mul_zero, mul_zero, sub_self]
  exact (map_ne_zero_iff _ (rename_injective _ (betaInitMap_injective k))).mpr hβ_ne

/-- If `F * A_init P k = G * β_init P k * O_init k` and `F` misses `lowerInitSub k (lagW2Sub i)`,
then `F = 0 ∧ G = 0`. -/
private theorem eq_zero_of_mul_A_eq_mul_O [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly)
    (hAb0 : rename block0Collapse (topASub P) ≠ 0)
    {k : Fin 5} {i : Fin 6} {F G : MvPolynomial (InitialVertex 4) K}
    (hnot : lowerInitSub k (lagW2Sub i) ∉ F.vars)
    (heq : F * A_init P k = G * (β_init P k * O_init k)) : F = 0 ∧ G = 0 := by
  have hdvd : O_init k ∣ F * A_init P k := ⟨G * β_init P k, by rw [heq]; ring⟩
  rcases (prime_O_init k).dvd_or_dvd hdvd with hF | hA
  · have hF0 : F = 0 :=
      eq_zero_of_dvd_of_notMem_vars (degreeOf_O_init_le_one k i) (pderiv_O_init_ne_zero k i) hnot hF
    rw [hF0, zero_mul] at heq
    have hG0 : G = 0 :=
      (mul_eq_zero.mp heq.symm).resolve_right (mul_ne_zero (β_init_ne_zero h hBfac k) (O_init_ne_zero k))
    exact ⟨hF0, hG0⟩
  · exact absurd hA (not_O_init_dvd_A_init h.multiAffine hAb0 k)

/-- For `m ∈ {2, 3, 4}`, `M_m` vanishes at every point `a` where `O₀(a) = O_m(a) = 0` and
`pderiv v0 (O_init 0) (a) ≠ 0` (whenever `v0` is a weight-2 slot of `O₀` not in `L_m`). -/
private theorem cancel_Am_on_O0_Om [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAb0 : rename block0Collapse (topASub P) ≠ 0)
    {m : Fin 5} {i0 im : Fin 6}
    (hv0_not_Lm : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub m u) ≠ lowerInitSub 0 (lagW2Sub i0))
    (hvm_not_L0 : ∀ j : Fin 6, lowerInitSub 0 (lagW2Sub j) ≠ lowerInitSub m (lagW2Sub im))
    {M_tot M_m : MvPolynomial (InitialVertex 4) K}
    (hO0_dvd : O_init 0 ∣ M_tot)
    (hfac_m : ∀ a : InitialData 4 K, eval a (O_init m) = 0 →
      eval a M_tot = eval a (A_init P m) * eval a M_m) :
    ∀ a : InitialData 4 K,
      eval a (O_init 0) = 0 → eval a (O_init m) = 0 →
      eval a (pderiv (lowerInitSub 0 (lagW2Sub i0)) (O_init 0)) ≠ 0 →
      eval a M_m = 0 := by
  have hMA := h.multiAffine
  set v0 := lowerInitSub 0 (lagW2Sub i0)
  set c01 := pderiv v0 (O_init (K := K) 0)
  set c00 := evalZeroVar v0 (O_init (K := K) 0)
  set vm := lowerInitSub m (lagW2Sub im)
  set cm1 := pderiv vm (O_init (K := K) m)
  set cm0 := evalZeroVar vm (O_init (K := K) m)
  have hO0_dec : O_init (K := K) 0 = X v0 * c01 + c00 :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_O_init_le_one 0 i0)
  have hOm_dec : O_init (K := K) m = X vm * cm1 + cm0 :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_O_init_le_one m im)
  have hv0_not_Om : v0 ∉ (O_init (K := K) m).vars := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    have hdw : dAllCollapse5 (lowerInitSub m (lagW2Sub j)) = lowerInitSub m (lagW2Sub j) := by
      have hw2 : ∀ (m' : Fin 5) (j' : Fin 6), Cube.weight (lowerInitSub m' (lagW2Sub j')).1 = 2 := by decide
      simp [dAllCollapse5, hw2 m j]
    exact hv0_not_Lm (lagW2Sub j) (hdw.trans hj)
  have hv0_not_Am : v0 ∉ (A_init P m).vars := by
    rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename]
    intro hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hv0_not_Lm u hu
  have hvm_not_c01 : vm ∉ c01.vars := by
    dsimp only [c01]
    rw [pderiv_O_init_eq 0 i0]
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hvm_not_L0 j hj
  have hcm1_ne : cm1 ≠ 0 := pderiv_O_init_ne_zero m im
  have hc01_ne : c01 ≠ 0 := pderiv_O_init_ne_zero 0 i0
  have hcl_c01_ne : clearSlot vm cm1 cm0 c01 ≠ 0 := fun hcl0 ↦
    hc01_ne (eq_zero_of_dvd_of_notMem_vars (degreeOf_O_init_le_one m im) hcm1_ne hvm_not_c01
      (dvd_of_clearSlot_eq_zero (prime_O_init m) (degreeOf_O_init_le_one m im) hcm1_ne hcl0))
  have hcl_Am_ne : clearSlot vm cm1 cm0 (A_init P m) ≠ 0 := fun hcl0 ↦
    not_O_init_dvd_A_init hMA hAb0 m
      (dvd_of_clearSlot_eq_zero (prime_O_init m) (degreeOf_O_init_le_one m im) hcm1_ne hcl0)
  -- Show `clearSlot vm cm1 cm0 (clearSlot v0 c01 c00 M_m) = 0`:
  have hcl_Mm_0 : clearSlot vm cm1 cm0 (clearSlot v0 c01 c00 M_m) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hcm1_ne hcl_c01_ne) hcl_Am_ne) fun b hb ↦ ?_
    simp only [map_mul] at hb
    have hbm1 : eval b cm1 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).1
    have hbc01 : eval b (clearSlot vm cm1 cm0 c01) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2
    have hbAm : eval b (clearSlot vm cm1 cm0 (A_init P m)) ≠ 0 := (mul_ne_zero_iff.mp hb).2
    set b1 : InitialData 4 K := update b vm (-eval b cm0 / eval b cm1)
    have hOm_b1 : eval b1 (O_init m) = 0 := by
      have h1 : eval b1 cm1 = eval b cm1 := eval_congr_vars fun u hu ↦
        update_of_ne (fun he : u = vm ↦ notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_O_init_le_one m im) (he ▸ hu)) _ _
      have h0 : eval b1 cm0 = eval b cm0 := eval_congr_vars fun u hu ↦
        update_of_ne (fun he : u = vm ↦ notMem_vars_evalZeroVar vm (O_init m) (he ▸ hu)) _ _
      rw [hOm_dec, map_add, map_mul, eval_X, h1, h0]
      dsimp only [b1]
      rw [update_self]; field_simp [hbm1]; ring
    have hc01_b1 : eval b1 c01 ≠ 0 := by
      rw [eval_clearSlot vm cm1 cm0 c01 b hbm1] at hbc01; exact (mul_ne_zero_iff.mp hbc01).2
    have hAm_b1 : eval b1 (A_init P m) ≠ 0 := by
      rw [eval_clearSlot vm cm1 cm0 (A_init P m) b hbm1] at hbAm; exact (mul_ne_zero_iff.mp hbAm).2
    set b2 : InitialData 4 K := update b1 v0 (-eval b1 c00 / eval b1 c01)
    have hO0_b2 : eval b2 (O_init 0) = 0 := by
      have h1 : eval b2 c01 = eval b1 c01 := eval_congr_vars fun u hu ↦
        update_of_ne (fun he : u = v0 ↦ notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_O_init_le_one 0 i0) (he ▸ hu)) _ _
      have h0 : eval b2 c00 = eval b1 c00 := eval_congr_vars fun u hu ↦
        update_of_ne (fun he : u = v0 ↦ notMem_vars_evalZeroVar v0 (O_init 0) (he ▸ hu)) _ _
      rw [hO0_dec, map_add, map_mul, eval_X, h1, h0]
      dsimp only [b2]
      rw [update_self]; field_simp [hc01_b1]; ring
    have hOm_b2 : eval b2 (O_init m) = 0 := by
      rw [eval_congr_vars (a := b2) (b := b1) fun u hu ↦
        update_of_ne (fun he : u = v0 ↦ hv0_not_Om (he ▸ hu)) _ _]
      exact hOm_b1
    have hAm_b2 : eval b2 (A_init P m) ≠ 0 := by
      rw [eval_congr_vars (a := b2) (b := b1) fun u hu ↦
        update_of_ne (fun he : u = v0 ↦ hv0_not_Am (he ▸ hu)) _ _]
      exact hAm_b1
    have hMtot_0 : eval b2 M_tot = 0 := by
      obtain ⟨Q, hQ⟩ := hO0_dvd; rw [hQ, map_mul, hO0_b2, zero_mul]
    rw [hfac_m b2 hOm_b2] at hMtot_0
    have hMm_b2 : eval b2 M_m = 0 := (mul_eq_zero.mp hMtot_0).resolve_left hAm_b2
    rw [eval_clearSlot vm cm1 cm0 _ b hbm1]
    change (eval b cm1) ^ _ * eval b1 (clearSlot v0 c01 c00 M_m) = 0
    rw [eval_clearSlot v0 c01 c00 M_m b1 hc01_b1, hMm_b2, mul_zero, mul_zero]
  have hOm_dvd : O_init m ∣ clearSlot v0 c01 c00 M_m :=
    dvd_of_clearSlot_eq_zero (prime_O_init m) (degreeOf_O_init_le_one m im) hcm1_ne hcl_Mm_0
  intro a hO0 hOm hc01
  have hcl_a : eval a (clearSlot v0 c01 c00 M_m) = 0 := by
    obtain ⟨Q, hQ⟩ := hOm_dvd; rw [hQ, map_mul, hOm, zero_mul]
  have hlin : eval a c01 * a v0 + eval a c00 = 0 := by
    rw [hO0_dec, map_add, map_mul, eval_X] at hO0; linear_combination hO0
  rw [eval_clearSlot_of_linear_zero v0 c01 c00 M_m a hc01 hlin] at hcl_a
  exact (mul_eq_zero.mp hcl_a).resolve_left (pow_ne_zero _ hc01)

/-- Unified `block0`-collapse cancellation on `{O₀ = O_m = 0}` for Steps D1–D5. -/
private theorem eq_zero_of_O0_Om_block0_cancel [Infinite K]
    {m : Fin 5} {i0 im : Fin 6}
    (φ : InitialVertex 4 → InitialVertex 4)
    {H B_fac O_fac : MvPolynomial (InitialVertex 4) K}
    (hB_ne : B_fac ≠ 0)
    (hφ_H : ∀ u ∈ H.vars, φ u = u)
    (hvm_H : lowerInitSub m (lagW2Sub im) ∉ H.vars)
    (hφ_B : ∀ u ∈ B_fac.vars, φ u = u)
    (hvm_B : lowerInitSub m (lagW2Sub im) ∉ B_fac.vars)
    (hvm_not_O0 : ∀ j : Fin 6, lowerInitSub 0 (lagW2Sub j) ≠ lowerInitSub m (lagW2Sub im))
    (hφ_O0 : ∀ a : InitialData 4 K, eval (a ∘ φ) (O_init 0) = 0)
    (hφ_vm : ∀ w : InitialVertex 4, φ w = lowerInitSub m (lagW2Sub im) ↔ w = lowerInitSub m (lagW2Sub im))
    (hvan : ∀ a : InitialData 4 K,
      eval a (O_init 0) = 0 → eval a (O_init m) = 0 →
      eval a (pderiv (lowerInitSub 0 (lagW2Sub i0)) (O_init 0)) ≠ 0 →
      eval a (B_fac * O_fac * H) = 0)
    (aw : InitialData 4 K)
    (haw_Om : eval (aw ∘ φ) (O_init m) = 0)
    (haw_dm : eval (aw ∘ φ) (pderiv (lowerInitSub m (lagW2Sub im)) (O_init m)) ≠ 0)
    (haw_d0 : eval (aw ∘ φ) (pderiv (lowerInitSub 0 (lagW2Sub i0)) (O_init 0)) ≠ 0)
    (haw_Ofac : eval (aw ∘ φ) O_fac ≠ 0) :
    H = 0 := by
  set v0 := lowerInitSub 0 (lagW2Sub i0)
  set vm := lowerInitSub m (lagW2Sub im)
  set cm1 := rename φ (pderiv vm (O_init (K := K) m))
  set cm0 := rename φ (evalZeroVar vm (O_init (K := K) m))
  set D0 := rename φ (pderiv v0 (O_init (K := K) 0))
  set O_φ := rename φ O_fac
  have hOm_φ : rename φ (O_init (K := K) m) = X vm * cm1 + cm0 := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_O_init_le_one (K := K) m im)
    have hren := congrArg (rename φ) hdec
    rw [map_add, map_mul, rename_X, (hφ_vm vm).mpr rfl] at hren
    exact hren
  have hvm_not_cm1 : vm ∉ cm1.vars := by
    intro hmem
    obtain ⟨u, hu, huf⟩ := Finset.mem_image.mp (vars_rename φ _ hmem)
    exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_O_init_le_one m im)
      (((hφ_vm u).mp huf) ▸ hu)
  have hvm_not_cm0 : vm ∉ cm0.vars := by
    intro hmem
    obtain ⟨u, hu, huf⟩ := Finset.mem_image.mp (vars_rename φ _ hmem)
    exact notMem_vars_evalZeroVar vm (O_init m) (((hφ_vm u).mp huf) ▸ hu)
  have haw_cm1 : eval aw cm1 ≠ 0 := by rwa [eval_rename]
  have hcm1_ne : cm1 ≠ 0 := fun h0 ↦ haw_cm1 (by rw [h0, map_zero])
  have haw_lin : eval aw cm1 * aw vm + eval aw cm0 = 0 := by
    have h0 : eval aw (rename φ (O_init m)) = 0 := by rwa [eval_rename]
    rw [hOm_φ, map_add, map_mul, eval_X] at h0; linear_combination h0
  have hcl_D0_ne : clearSlot vm cm1 cm0 D0 ≠ 0 :=
    clearSlot_ne_zero_of_exists vm cm1 cm0 D0 aw haw_cm1 haw_lin (by rwa [eval_rename])
  have hcl_O_ne : clearSlot vm cm1 cm0 O_φ ≠ 0 :=
    clearSlot_ne_zero_of_exists vm cm1 cm0 O_φ aw haw_cm1 haw_lin (by rwa [eval_rename])
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hcm1_ne hcl_D0_ne) hcl_O_ne) hB_ne) fun a ha ↦ ?_
  simp only [map_mul] at ha
  have ham1 : eval a cm1 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
  have haD0 : eval a (clearSlot vm cm1 cm0 D0) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
  have haOf : eval a (clearSlot vm cm1 cm0 O_φ) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
  have haB : eval a B_fac ≠ 0 := (mul_ne_zero_iff.mp ha).2
  set t : K := -eval a cm0 / eval a cm1
  set a₁ : InitialData 4 K := update a vm t
  set a' : InitialData 4 K := a₁ ∘ φ
  have ha'_eq : a' = update (a ∘ φ) vm t := by
    funext w
    by_cases hw : w = vm
    · subst hw; simp [a', a₁, (hφ_vm vm).mpr rfl]
    · have hne : φ w ≠ vm := fun h' ↦ hw ((hφ_vm w).mp h')
      simp [a', a₁, update_of_ne hw, update_of_ne hne]
  have hO0_a' : eval a' (O_init 0) = 0 := by
    rw [ha'_eq, eval_congr_vars (b := a ∘ φ) fun u hu ↦ ?_]
    · exact hφ_O0 a
    · refine update_of_ne (fun he : u = vm ↦ ?_) _ _
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ _ (he ▸ hu))
      exact hvm_not_O0 j hj
  have hOm_a' : eval a' (O_init m) = 0 := by
    dsimp only [a']
    rw [← eval_rename]
    have h1 : eval a₁ cm1 = eval a cm1 :=
      eval_congr_vars fun u hu ↦ update_of_ne (fun he : u = vm ↦ hvm_not_cm1 (he ▸ hu)) _ _
    have h0 : eval a₁ cm0 = eval a cm0 :=
      eval_congr_vars fun u hu ↦ update_of_ne (fun he : u = vm ↦ hvm_not_cm0 (he ▸ hu)) _ _
    rw [hOm_φ, map_add, map_mul, eval_X, h1, h0]
    dsimp only [a₁, t]; rw [update_self]; field_simp [ham1]; ring
  have hD0_a' : eval a' (pderiv v0 (O_init 0)) ≠ 0 := by
    rw [eval_clearSlot vm cm1 cm0 D0 a ham1] at haD0
    have h1 := (mul_ne_zero_iff.mp haD0).2
    dsimp only [D0] at h1
    rwa [eval_rename] at h1
  have hOf_a' : eval a' O_fac ≠ 0 := by
    rw [eval_clearSlot vm cm1 cm0 O_φ a ham1] at haOf
    have h1 := (mul_ne_zero_iff.mp haOf).2
    dsimp only [O_φ] at h1
    rwa [eval_rename] at h1
  have hB_a' : eval a' B_fac = eval a B_fac :=
    eval_congr_vars fun u hu ↦ by
      simp only [a', a₁, Function.comp_apply, hφ_B u hu]
      exact update_of_ne (fun he : u = vm ↦ hvm_B (he ▸ hu)) _ _
  have hH_a' : eval a' H = eval a H :=
    eval_congr_vars fun u hu ↦ by
      simp only [a', a₁, Function.comp_apply, hφ_H u hu]
      exact update_of_ne (fun he : u = vm ↦ hvm_H (he ▸ hu)) _ _
  have hv := hvan a' hO0_a' hOm_a' hD0_a'
  rw [map_mul, map_mul, hB_a', hH_a'] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero haB hOf_a')

/-- Step C (two-zero kill on `w₀₁`): `A|_{D ∩ S₁} ≠ 0` cannot vanish on both `w₀₁ = w₀₃` and
`w₀₁ = w₀₂`. -/
private theorem not_block0_vanish_both_w01 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hAb0 : rename block0Collapse (topASub P) ≠ 0)
    (h03 : ∀ g : NonTop4 → K,
      eval (update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 3 (by decide)))) (topASub P) = 0)
    (h02 : ∀ g : NonTop4 → K,
      eval (update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 2 (by decide)))) (topASub P) = 0) :
    False := by
  apply hAb0
  have hdiff_ne : (X (w2Sub 0 3 (by decide)) - X (w2Sub 0 2 (by decide)) : MvPolynomial NonTop4 K) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun v : NonTop4 ↦ if v = w2Sub 0 3 (by decide) then (1 : K) else 0)) h0
    simp only [map_sub, eval_X, map_zero, ↓reduceIte,
      show w2Sub 0 2 (by decide) ≠ w2Sub 0 3 (by decide) by decide, sub_zero] at hev
    exact one_ne_zero hev
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hdiff_ne fun g hg ↦ ?_
  rw [map_sub, eval_X, eval_X] at hg
  have hne : g (w2Sub 0 3 (by decide)) ≠ g (w2Sub 0 2 (by decide)) := sub_ne_zero.mp hg
  have hdeg : (topASub P).degreeOf (w2Sub 0 1 (by decide)) ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
  have h0 := eval_update_eq_zero_of_two_zeros hdeg (g ∘ block0Collapse) hne (h03 g) (h02 g)
    ((g ∘ block0Collapse) (w2Sub 0 1 (by decide)))
  rw [update_eq_self] at h0
  rwa [eval_rename]

private def specA_map (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 2 3 (by decide) then w2Init 1 2 (by decide)
  else if w = w2Init 3 4 (by decide) then w2Init 1 4 (by decide)
  else if w = w2Init 0 3 (by decide) then w2Init 0 1 (by decide)
  else w

private def specB_map (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 2 3 (by decide) then w2Init 1 3 (by decide)
  else if w = w2Init 2 4 (by decide) then w2Init 1 4 (by decide)
  else if w = w2Init 0 2 (by decide) then w2Init 0 1 (by decide)
  else w

private theorem specA_L4_eq : ∀ u : NonTop4,
    specA_map (dAllCollapse5 (lowerInitSub 4 u)) =
      if u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 3 (by decide) then w2Init 0 1 (by decide)
      else if u = w2Sub 2 3 (by decide) then lowerInitSub 4 (w2Sub 1 2 (by decide))
      else if Cube.weight u.1 = 1 then lowerInitSub 4 (w1Sub 0)
      else lowerInitSub 4 u := by decide

private theorem specB_L4_eq : ∀ u : NonTop4,
    specB_map (dAllCollapse5 (lowerInitSub 4 u)) =
      if u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 2 (by decide) then w2Init 0 1 (by decide)
      else if u = w2Sub 2 3 (by decide) then lowerInitSub 4 (w2Sub 1 3 (by decide))
      else if Cube.weight u.1 = 1 then lowerInitSub 4 (w1Sub 0)
      else lowerInitSub 4 u := by decide

set_option maxHeartbeats 1200000 in
/-- **All 8 coefficients `coeffY123 R b1 b2 b3` vanish** for `R ∈ {topASub P, topBSub P}` when
`B|_D = β_D · Ω₆(w)` and `A|_{D ∩ S₁} ≠ 0`! -/
private theorem all_coeffY123_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly)
    (hAb0 : rename block0Collapse (topASub P) ≠ 0)
    (R : MvPolynomial NonTop4 K) (hR_mem : R = topASub P ∨ R = topBSub P) :
    ∀ b1 b2 b3 : Bool, coeffY123 R b1 b2 b3 = 0 := by
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hRdeg (v : NonTop4) : R.degreeOf v ≤ 1 := by rcases hR_mem with rfl | rfl; exact hAdeg v; exact hBdeg v
  have hO0_dvd : O_init 0 ∣ masterPoly P R := O0_dvd_masterPoly h hBfac hAb0 R hR_mem
  let f (b1 b2 b3 : Bool) : MvPolynomial (InitialVertex 4) K :=
    rename up1DirInit (coeffY123 R b1 b2 b3)
  set A2 := A_init P 2; set A3 := A_init P 3; set A4 := A_init P 4
  set BO2 := β_init P 2 * O_init 2; set BO3 := β_init P 3 * O_init 3; set BO4 := β_init P 4 * O_init 4
  set M2 : MvPolynomial (InitialVertex 4) K :=
    f false false false * A3 * A4 - f false true false * BO3 * A4 -
      f false false true * BO4 * A3 + f false true true * BO3 * BO4
  set M3 : MvPolynomial (InitialVertex 4) K :=
    f false false false * A2 * A4 - f true false false * BO2 * A4 -
      f false false true * BO4 * A2 + f true false true * BO2 * BO4
  set M4 : MvPolynomial (InitialVertex 4) K :=
    f false false false * A2 * A3 - f true false false * BO2 * A3 -
      f false true false * BO3 * A2 + f true true false * BO2 * BO3
  -- Algebraic factorizations of `masterPoly P R` when `O_m = 0`:
  have hfac2 (a : InitialData 4 K) (hO : eval a (O_init 2) = 0) :
      eval a (masterPoly P R) = eval a A2 * eval a M2 := by
    rw [eval_masterPoly_eq, show eval a M2 = _ from eval_fourTerm_gen a _ _ _ _ A3 A4 BO3 BO4]
    simp only [f, A2, A3, A4, BO2, BO3, BO4, map_mul, hO, mul_zero]
    ring
  have hfac3 (a : InitialData 4 K) (hO : eval a (O_init 3) = 0) :
      eval a (masterPoly P R) = eval a A3 * eval a M3 := by
    rw [eval_masterPoly_eq, show eval a M3 = _ from eval_fourTerm_gen a _ _ _ _ A2 A4 BO2 BO4]
    simp only [f, A2, A3, A4, BO2, BO3, BO4, map_mul, hO, mul_zero]
    ring
  have hfac4 (a : InitialData 4 K) (hO : eval a (O_init 4) = 0) :
      eval a (masterPoly P R) = eval a A4 * eval a M4 := by
    rw [eval_masterPoly_eq, show eval a M4 = _ from eval_fourTerm_gen a _ _ _ _ A2 A3 BO2 BO3]
    simp only [f, A2, A3, A4, BO2, BO3, BO4, map_mul, hO, mul_zero]
    ring
  -- `M_m = 0` on `{O₀ = O_m = 0, ∂_{v₀} O₀ ≠ 0}` for the exact `(m, i0)` pairs we use:
  have hM2_v23 := cancel_Am_on_O0_Om h hAb0 (m := 2) (i0 := 2) (im := 4)
    (by decide) (by decide) hO0_dvd hfac2
  have hM2_v24 := cancel_Am_on_O0_Om h hAb0 (m := 2) (i0 := 1) (im := 3)
    (by decide) (by decide) hO0_dvd hfac2
  have hM3_v23 := cancel_Am_on_O0_Om h hAb0 (m := 3) (i0 := 2) (im := 4)
    (by decide) (by decide) hO0_dvd hfac3
  have hM3_v34 := cancel_Am_on_O0_Om h hAb0 (m := 3) (i0 := 0) (im := 3)
    (by decide) (by decide) hO0_dvd hfac3
  have hM4_v34 := cancel_Am_on_O0_Om h hAb0 (m := 4) (i0 := 0) (im := 4)
    (by decide) (by decide) hO0_dvd hfac4
  -- Variable exclusion helper for `f b1 b2 b3`:
  have hf_not (b1 b2 b3 : Bool) {w : InitialVertex 4}
      (hw : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w) :
      w ∉ (f b1 b2 b3).vars :=
    notMem_vars_rename_up1DirInit (notMem_vars_coeffY123 hRdeg b1 b2 b3) hw
  have hβ_not (k : Fin 5) {w : InitialVertex 4} (hw : ∀ s, betaInitMap k s ≠ w) :
      w ∉ (β_init P k).vars := by
    intro hmem
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hw s hs
  have hA_not (k : Fin 5) {w : InitialVertex 4}
      (hw : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub k u) ≠ w) :
      w ∉ (A_init P k).vars := by
    rw [A_init, lowerA4_eq_rename_topASub hMA, rename_rename]
    intro hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hw u hu
  have hO_not (k : Fin 5) {w : InitialVertex 4}
      (hw : ∀ j : Fin 6, lowerInitSub k (lagW2Sub j) ≠ w) :
      w ∉ (O_init (K := K) k).vars := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hw j hj
  -- Step A: on `{O₀ = O₂ = 0}`, specialize `specA_map` (`a₂₃ ↦ a₁₂, a₃₄ ↦ a₁₄, a₀₃ ↦ a₀₁`).
  have hStepA :
      (∀ g : NonTop4 → K,
        eval (update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 3 (by decide)))) (topASub P) = 0) ∨
      (f false false false = 0 ∧ f false true false = 0) := by
    have hprod_0 : rename specA_map A4 * (f false false false * A3 - f false true false * BO3) = 0 := by
      have hne_d0 : (X (w2Init 1 4 (by decide)) - X (w2Init 1 3 (by decide))) *
          (X (w2Init 2 4 (by decide)) - X (w2Init 1 4 (by decide))) ≠ (0 : MvPolynomial (InitialVertex 4) K) := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun w : InitialVertex 4 ↦
          if w = w2Init 1 4 (by decide) then (1 : K) else 0)) h0
        simp only [map_mul, map_sub, eval_X, map_zero, ↓reduceIte,
          show w2Init 1 3 (by decide) ≠ w2Init 1 4 (by decide) by decide,
          show w2Init 2 4 (by decide) ≠ w2Init 1 4 (by decide) by decide,
          sub_zero, zero_sub, mul_neg, mul_one, neg_eq_zero] at hev
        exact one_ne_zero hev
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hne_d0 fun a ha ↦ ?_
      simp only [map_mul, map_sub, eval_X] at ha
      set b : InitialData 4 K := a ∘ specA_map
      have hwA0 : wLower b 0 = ![a (w2Init 1 4 (by decide)), a (w2Init 2 4 (by decide)),
          a (w2Init 1 2 (by decide)), a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)),
          a (w2Init 1 2 (by decide))] := by
        dsimp only [b]
        rw [wLower_comp_eq a specA_map 0
          ![w2Init 1 4 (by decide), w2Init 2 4 (by decide), w2Init 1 2 (by decide),
            w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
        funext i; fin_cases i <;> rfl
      have hb_O0 : eval b (O_init 0) = 0 := by
        rw [eval_O_init, eval_omega6Poly, hwA0]; simp; ring
      have hb_O2 : eval b (O_init 2) = 0 := by
        rw [eval_O_init, eval_omega6Poly]
        have hw : wLower b 2 = ![a (w2Init 1 4 (by decide)), a (w2Init 1 4 (by decide)),
            a (w2Init 1 3 (by decide)), a (w2Init 0 4 (by decide)), a (w2Init 0 1 (by decide)),
            a (w2Init 0 1 (by decide))] := by
          dsimp only [b]
          rw [wLower_comp_eq a specA_map 2
            ![w2Init 1 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
              w2Init 0 4 (by decide), w2Init 0 1 (by decide), w2Init 0 1 (by decide)] (by decide)]
          funext i; fin_cases i <;> rfl
        rw [hw]; simp; ring
      have hb_O4 : eval b (O_init 4) = 0 := by
        rw [eval_O_init, eval_omega6Poly]
        have hw : wLower b 4 = ![a (w2Init 1 2 (by decide)), a (w2Init 1 3 (by decide)),
            a (w2Init 1 2 (by decide)), a (w2Init 0 1 (by decide)), a (w2Init 0 2 (by decide)),
            a (w2Init 0 1 (by decide))] := by
          dsimp only [b]
          rw [wLower_comp_eq a specA_map 4
            ![w2Init 1 2 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide),
              w2Init 0 1 (by decide), w2Init 0 2 (by decide), w2Init 0 1 (by decide)] (by decide)]
          funext i; fin_cases i <;> rfl
        rw [hw]; simp; ring
      have hb_d0 : eval b (pderiv (lowerInitSub 0 (lagW2Sub 2)) (O_init 0)) ≠ 0 := by
        rw [pderiv_O_init_eq 0 2, eval_rename]
        change eval (wLower b 0) (pderiv 2 omega6Poly) ≠ 0
        rw [hwA0, eval_pderiv_omega6Poly_2]
        have hfac : a (w2Init 1 4 (by decide)) * a (w2Init 1 2 (by decide)) -
            a (w2Init 1 4 (by decide)) * a (w2Init 1 4 (by decide)) +
            a (w2Init 2 4 (by decide)) * a (w2Init 1 4 (by decide)) -
            a (w2Init 2 4 (by decide)) * a (w2Init 1 3 (by decide)) +
            a (w2Init 1 4 (by decide)) * a (w2Init 1 3 (by decide)) -
            a (w2Init 1 4 (by decide)) * a (w2Init 1 2 (by decide)) =
            (a (w2Init 1 4 (by decide)) - a (w2Init 1 3 (by decide))) *
              (a (w2Init 2 4 (by decide)) - a (w2Init 1 4 (by decide))) := by ring
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfac] using ha
      have hM2_0 := hM2_v23 b hb_O0 hb_O2 hb_d0
      have hfix {Q : MvPolynomial (InitialVertex 4) K}
          (h1 : w2Init 2 3 (by decide) ∉ Q.vars) (h2 : w2Init 3 4 (by decide) ∉ Q.vars)
          (h3 : w2Init 0 3 (by decide) ∉ Q.vars) : eval b Q = eval a Q :=
        eval_congr_vars fun u hu ↦ by
          have hn1 : u ≠ w2Init 2 3 (by decide) := fun he ↦ h1 (he ▸ hu)
          have hn2 : u ≠ w2Init 3 4 (by decide) := fun he ↦ h2 (he ▸ hu)
          have hn3 : u ≠ w2Init 0 3 (by decide) := fun he ↦ h3 (he ▸ hu)
          simp [b, specA_map, hn1, hn2, hn3]
      have hfb0 := hfix (hf_not false false false (by decide)) (hf_not false false false (by decide))
        (hf_not false false false (by decide))
      have hfb2 := hfix (hf_not false true false (by decide)) (hf_not false true false (by decide))
        (hf_not false true false (by decide))
      have hA3_b := hfix (hA_not 3 (by decide)) (hA_not 3 (by decide)) (hA_not 3 (by decide))
      have hβ3_b := hfix (hβ_not 3 (by decide)) (hβ_not 3 (by decide)) (hβ_not 3 (by decide))
      have hO3_b := hfix (hO_not 3 (by decide)) (hO_not 3 (by decide)) (hO_not 3 (by decide))
      simp only [M2, BO4, BO3, A3, map_add, map_sub, map_mul, hb_O4, mul_zero, sub_zero, add_zero,
        hfb0, hfb2, hA3_b, hβ3_b, hO3_b] at hM2_0
      simp only [BO3, A3, map_mul, map_sub, eval_rename]
      change eval b A4 * _ = 0
      linear_combination hM2_0
    rcases mul_eq_zero.mp hprod_0 with hA4_0 | hlin_0
    · left
      intro g
      let a : InitialData 4 K := fun w ↦
        if w = w2Init 0 1 (by decide) then g (w2Sub 0 3 (by decide))
        else if hex : ∃ u : NonTop4, lowerInitSub 4 u = w then (g ∘ block0Collapse) hex.choose
        else 0
      have ha_L4_ne (u : NonTop4) (hne : lowerInitSub 4 u ≠ w2Init 0 1 (by decide)) :
          a (lowerInitSub 4 u) = (g ∘ block0Collapse) u := by
        have hex : ∃ u' : NonTop4, lowerInitSub 4 u' = lowerInitSub 4 u := ⟨u, rfl⟩
        simp only [a, if_neg hne, dif_pos hex, lowerInitSub_injective 4 hex.choose_spec]
      have hprof : ((a ∘ specA_map) ∘ dAllCollapse5) ∘ lowerInitSub 4 =
          update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 3 (by decide))) := by
        funext u
        simp only [Function.comp_apply, specA_L4_eq u]
        by_cases hu01 : u = w2Sub 0 1 (by decide)
        · subst hu01; simp [a, update_self]
        · rw [update_of_ne hu01]
          by_cases hu03 : u = w2Sub 0 3 (by decide)
          · subst hu03
            have hb : block0Collapse (w2Sub 0 3 (by decide)) = w2Sub 0 3 (by decide) := by decide
            simp [a, hb]
          · rw [if_neg (not_or.mpr ⟨hu01, hu03⟩)]
            by_cases hu23 : u = w2Sub 2 3 (by decide)
            · subst hu23; rw [if_pos rfl, ha_L4_ne (w2Sub 1 2 (by decide)) (by decide)]
              have hb1 : block0Collapse (w2Sub 1 2 (by decide)) = w2Sub 1 2 (by decide) := by decide
              have hb2 : block0Collapse (w2Sub 2 3 (by decide)) = w2Sub 1 2 (by decide) := by decide
              simp [Function.comp_apply, hb1, hb2]
            · rw [if_neg hu23]
              by_cases hw1 : Cube.weight u.1 = 1
              · rw [if_pos hw1, ha_L4_ne (w1Sub 0) (by decide)]
                have hb1 : block0Collapse (w1Sub 0) = w1Sub 0 := by decide
                have hb2 : block0Collapse u = w1Sub 0 :=
                  (by decide : ∀ u' : NonTop4, Cube.weight u'.1 = 1 → block0Collapse u' = w1Sub 0) u hw1
                simp [Function.comp_apply, hb1, hb2]
              · rw [if_neg hw1]
                have hne : lowerInitSub 4 u ≠ w2Init 0 1 (by decide) :=
                  (by decide : ∀ u' : NonTop4, u' ≠ w2Sub 0 1 (by decide) →
                    lowerInitSub 4 u' ≠ w2Init 0 1 (by decide)) u hu01
                exact ha_L4_ne u hne
      have hev := congrArg (MvPolynomial.eval a) hA4_0
      dsimp only [A4] at hev
      rw [map_zero, eval_rename, A_init, lowerA4_eq_rename_topASub hMA, rename_rename, eval_rename,
        ← Function.comp_assoc, hprof] at hev
      exact hev
    · right
      exact eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 3) (i := 4)
        (hf_not false false false (by decide)) (sub_eq_zero.mp hlin_0)
  -- Step B: on `{O₀ = O₃ = 0}`, specialize `specB_map` (`a₂₃ ↦ a₁₃, a₂₄ ↦ a₁₄, a₀₂ ↦ a₀₁`).
  have hStepB :
      (∀ g : NonTop4 → K,
        eval (update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 2 (by decide)))) (topASub P) = 0) ∨
      (f false false false = 0 ∧ f true false false = 0) := by
    have hprod_0 : rename specB_map A4 * (f false false false * A2 - f true false false * BO2) = 0 := by
      have hne_d0 : (X (w2Init 3 4 (by decide)) - X (w2Init 1 4 (by decide))) *
          (X (w2Init 1 2 (by decide)) - X (w2Init 1 4 (by decide))) ≠ (0 : MvPolynomial (InitialVertex 4) K) := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun w : InitialVertex 4 ↦
          if w = w2Init 1 4 (by decide) then (1 : K) else 0)) h0
        simp only [map_mul, map_sub, eval_X, map_zero, ↓reduceIte,
          show w2Init 3 4 (by decide) ≠ w2Init 1 4 (by decide) by decide,
          show w2Init 1 2 (by decide) ≠ w2Init 1 4 (by decide) by decide,
          zero_sub, mul_neg, neg_mul, neg_neg, mul_one] at hev
        exact one_ne_zero hev
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hne_d0 fun a ha ↦ ?_
      simp only [map_mul, map_sub, eval_X] at ha
      set b : InitialData 4 K := a ∘ specB_map
      have hwB0 : wLower b 0 = ![a (w2Init 3 4 (by decide)), a (w2Init 1 4 (by decide)),
          a (w2Init 1 3 (by decide)), a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)),
          a (w2Init 1 2 (by decide))] := by
        dsimp only [b]
        rw [wLower_comp_eq a specB_map 0
          ![w2Init 3 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
            w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
        funext i; fin_cases i <;> rfl
      have hb_O0 : eval b (O_init 0) = 0 := by
        rw [eval_O_init, eval_omega6Poly, hwB0]; simp; ring
      have hb_O3 : eval b (O_init 3) = 0 := by
        rw [eval_O_init, eval_omega6Poly]
        have hw : wLower b 3 = ![a (w2Init 1 4 (by decide)), a (w2Init 1 4 (by decide)),
            a (w2Init 1 2 (by decide)), a (w2Init 0 4 (by decide)), a (w2Init 0 1 (by decide)),
            a (w2Init 0 1 (by decide))] := by
          dsimp only [b]
          rw [wLower_comp_eq a specB_map 3
            ![w2Init 1 4 (by decide), w2Init 1 4 (by decide), w2Init 1 2 (by decide),
              w2Init 0 4 (by decide), w2Init 0 1 (by decide), w2Init 0 1 (by decide)] (by decide)]
          funext i; fin_cases i <;> rfl
        rw [hw]; simp; ring
      have hb_O4 : eval b (O_init 4) = 0 := by
        rw [eval_O_init, eval_omega6Poly]
        have hw : wLower b 4 = ![a (w2Init 1 3 (by decide)), a (w2Init 1 3 (by decide)),
            a (w2Init 1 2 (by decide)), a (w2Init 0 3 (by decide)), a (w2Init 0 1 (by decide)),
            a (w2Init 0 1 (by decide))] := by
          dsimp only [b]
          rw [wLower_comp_eq a specB_map 4
            ![w2Init 1 3 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide),
              w2Init 0 3 (by decide), w2Init 0 1 (by decide), w2Init 0 1 (by decide)] (by decide)]
          funext i; fin_cases i <;> rfl
        rw [hw]; simp; ring
      have hb_d0 : eval b (pderiv (lowerInitSub 0 (lagW2Sub 2)) (O_init 0)) ≠ 0 := by
        rw [pderiv_O_init_eq 0 2, eval_rename]
        change eval (wLower b 0) (pderiv 2 omega6Poly) ≠ 0
        rw [hwB0, eval_pderiv_omega6Poly_2]
        have hfac : a (w2Init 3 4 (by decide)) * a (w2Init 1 2 (by decide)) -
            a (w2Init 3 4 (by decide)) * a (w2Init 1 4 (by decide)) +
            a (w2Init 1 4 (by decide)) * a (w2Init 1 4 (by decide)) -
            a (w2Init 1 4 (by decide)) * a (w2Init 1 3 (by decide)) +
            a (w2Init 1 4 (by decide)) * a (w2Init 1 3 (by decide)) -
            a (w2Init 1 4 (by decide)) * a (w2Init 1 2 (by decide)) =
            (a (w2Init 3 4 (by decide)) - a (w2Init 1 4 (by decide))) *
              (a (w2Init 1 2 (by decide)) - a (w2Init 1 4 (by decide))) := by ring
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfac] using ha
      have hM3_0 := hM3_v23 b hb_O0 hb_O3 hb_d0
      have hfix {Q : MvPolynomial (InitialVertex 4) K}
          (h1 : w2Init 2 3 (by decide) ∉ Q.vars) (h2 : w2Init 2 4 (by decide) ∉ Q.vars)
          (h3 : w2Init 0 2 (by decide) ∉ Q.vars) : eval b Q = eval a Q :=
        eval_congr_vars fun u hu ↦ by
          have hn1 : u ≠ w2Init 2 3 (by decide) := fun he ↦ h1 (he ▸ hu)
          have hn2 : u ≠ w2Init 2 4 (by decide) := fun he ↦ h2 (he ▸ hu)
          have hn3 : u ≠ w2Init 0 2 (by decide) := fun he ↦ h3 (he ▸ hu)
          simp [b, specB_map, hn1, hn2, hn3]
      have hfb0 := hfix (hf_not false false false (by decide)) (hf_not false false false (by decide))
        (hf_not false false false (by decide))
      have hfb1 := hfix (hf_not true false false (by decide)) (hf_not true false false (by decide))
        (hf_not true false false (by decide))
      have hA2_b := hfix (hA_not 2 (by decide)) (hA_not 2 (by decide)) (hA_not 2 (by decide))
      have hβ2_b := hfix (hβ_not 2 (by decide)) (hβ_not 2 (by decide)) (hβ_not 2 (by decide))
      have hO2_b := hfix (hO_not 2 (by decide)) (hO_not 2 (by decide)) (hO_not 2 (by decide))
      simp only [M3, BO4, BO2, A2, map_add, map_sub, map_mul, hb_O4, mul_zero, sub_zero, add_zero,
        hfb0, hfb1, hA2_b, hβ2_b, hO2_b] at hM3_0
      simp only [BO2, A2, map_mul, map_sub, eval_rename]
      change eval b A4 * _ = 0
      linear_combination hM3_0
    rcases mul_eq_zero.mp hprod_0 with hA4_0 | hlin_0
    · left
      intro g
      let a : InitialData 4 K := fun w ↦
        if w = w2Init 0 1 (by decide) then g (w2Sub 0 2 (by decide))
        else if hex : ∃ u : NonTop4, lowerInitSub 4 u = w then (g ∘ block0Collapse) hex.choose
        else 0
      have ha_L4_ne (u : NonTop4) (hne : lowerInitSub 4 u ≠ w2Init 0 1 (by decide)) :
          a (lowerInitSub 4 u) = (g ∘ block0Collapse) u := by
        have hex : ∃ u' : NonTop4, lowerInitSub 4 u' = lowerInitSub 4 u := ⟨u, rfl⟩
        simp only [a, if_neg hne, dif_pos hex, lowerInitSub_injective 4 hex.choose_spec]
      have hprof : ((a ∘ specB_map) ∘ dAllCollapse5) ∘ lowerInitSub 4 =
          update (g ∘ block0Collapse) (w2Sub 0 1 (by decide)) (g (w2Sub 0 2 (by decide))) := by
        funext u
        simp only [Function.comp_apply, specB_L4_eq u]
        by_cases hu01 : u = w2Sub 0 1 (by decide)
        · subst hu01; simp [a, update_self]
        · rw [update_of_ne hu01]
          by_cases hu02 : u = w2Sub 0 2 (by decide)
          · subst hu02
            have hb : block0Collapse (w2Sub 0 2 (by decide)) = w2Sub 0 2 (by decide) := by decide
            simp [a, hb]
          · rw [if_neg (not_or.mpr ⟨hu01, hu02⟩)]
            by_cases hu23 : u = w2Sub 2 3 (by decide)
            · subst hu23; rw [if_pos rfl, ha_L4_ne (w2Sub 1 3 (by decide)) (by decide)]
              have hb1 : block0Collapse (w2Sub 1 3 (by decide)) = w2Sub 1 2 (by decide) := by decide
              have hb2 : block0Collapse (w2Sub 2 3 (by decide)) = w2Sub 1 2 (by decide) := by decide
              simp [Function.comp_apply, hb1, hb2]
            · rw [if_neg hu23]
              by_cases hw1 : Cube.weight u.1 = 1
              · rw [if_pos hw1, ha_L4_ne (w1Sub 0) (by decide)]
                have hb1 : block0Collapse (w1Sub 0) = w1Sub 0 := by decide
                have hb2 : block0Collapse u = w1Sub 0 :=
                  (by decide : ∀ u' : NonTop4, Cube.weight u'.1 = 1 → block0Collapse u' = w1Sub 0) u hw1
                simp [Function.comp_apply, hb1, hb2]
              · rw [if_neg hw1]
                have hne : lowerInitSub 4 u ≠ w2Init 0 1 (by decide) :=
                  (by decide : ∀ u' : NonTop4, u' ≠ w2Sub 0 1 (by decide) →
                    lowerInitSub 4 u' ≠ w2Init 0 1 (by decide)) u hu01
                exact ha_L4_ne u hne
      have hev := congrArg (MvPolynomial.eval a) hA4_0
      dsimp only [A4] at hev
      rw [map_zero, eval_rename, A_init, lowerA4_eq_rename_topASub hMA, rename_rename, eval_rename,
        ← Function.comp_assoc, hprof] at hev
      exact hev
    · right
      exact eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 2) (i := 4)
        (hf_not false false false (by decide)) (sub_eq_zero.mp hlin_0)
  -- Step C: combine Steps A & B with `not_block0_vanish_both_w01`.
  have hAB : (f false false false = 0 ∧ f false true false = 0) ∨
      (f false false false = 0 ∧ f true false false = 0) := by
    rcases hStepA with h03 | hA
    · rcases hStepB with h02 | hB
      · exact absurd (not_block0_vanish_both_w01 hMA hAb0 h03 h02) id
      · exact Or.inr hB
    · exact Or.inl hA
  -- Step D: cascade through `{O₀ = O₂ = 0}`, `{O₀ = O₃ = 0}`, `{O₀ = O₄ = 0}` to kill the 7 lower `f`s.
  let φ24 : InitialVertex 4 → InitialVertex 4 := fun w ↦
    if w = w2Init 3 4 (by decide) ∨ w = w2Init 2 3 (by decide) then w2Init 2 4 (by decide) else w
  let φ23 : InitialVertex 4 → InitialVertex 4 := fun w ↦
    if w = w2Init 3 4 (by decide) ∨ w = w2Init 2 4 (by decide) then w2Init 2 3 (by decide) else w
  let φ34 : InitialVertex 4 → InitialVertex 4 := fun w ↦
    if w = w2Init 2 4 (by decide) ∨ w = w2Init 2 3 (by decide) then w2Init 3 4 (by decide) else w
  have hφ24_O0 (a : InitialData 4 K) : eval (a ∘ φ24) (O_init 0) = 0 := by
    rw [eval_O_init, wLower_comp_eq a φ24 0
      ![w2Init 2 4 (by decide), w2Init 2 4 (by decide), w2Init 2 4 (by decide),
        w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
    have heq : (fun i : Fin 6 ↦ a ((![w2Init 2 4 (by decide), w2Init 2 4 (by decide),
        w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
        w2Init 1 2 (by decide)] : Fin 6 → InitialVertex 4) i)) =
        ![a (w2Init 2 4 (by decide)), a (w2Init 2 4 (by decide)), a (w2Init 2 4 (by decide)),
          a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)), a (w2Init 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact eval_omega6Poly_block0 _ _ _ _
  have hφ23_O0 (a : InitialData 4 K) : eval (a ∘ φ23) (O_init 0) = 0 := by
    rw [eval_O_init, wLower_comp_eq a φ23 0
      ![w2Init 2 3 (by decide), w2Init 2 3 (by decide), w2Init 2 3 (by decide),
        w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
    have heq : (fun i : Fin 6 ↦ a ((![w2Init 2 3 (by decide), w2Init 2 3 (by decide),
        w2Init 2 3 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
        w2Init 1 2 (by decide)] : Fin 6 → InitialVertex 4) i)) =
        ![a (w2Init 2 3 (by decide)), a (w2Init 2 3 (by decide)), a (w2Init 2 3 (by decide)),
          a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)), a (w2Init 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact eval_omega6Poly_block0 _ _ _ _
  have hφ34_O0 (a : InitialData 4 K) : eval (a ∘ φ34) (O_init 0) = 0 := by
    rw [eval_O_init, wLower_comp_eq a φ34 0
      ![w2Init 3 4 (by decide), w2Init 3 4 (by decide), w2Init 3 4 (by decide),
        w2Init 1 4 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)] (by decide)]
    have heq : (fun i : Fin 6 ↦ a ((![w2Init 3 4 (by decide), w2Init 3 4 (by decide),
        w2Init 3 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide),
        w2Init 1 2 (by decide)] : Fin 6 → InitialVertex 4) i)) =
        ![a (w2Init 3 4 (by decide)), a (w2Init 3 4 (by decide)), a (w2Init 3 4 (by decide)),
          a (w2Init 1 4 (by decide)), a (w2Init 1 3 (by decide)), a (w2Init 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact eval_omega6Poly_block0 _ _ _ _
  have hnot_vars_sub {P1 P2 : MvPolynomial (InitialVertex 4) K} {w : InitialVertex 4}
      (h1 : w ∉ P1.vars) (h2 : w ∉ P2.vars) : w ∉ (P1 - P2).vars := fun hm ↦
    (Finset.mem_union.mp (vars_sub_subset (p := P1) (q := P2) hm)).elim h1 h2
  have hnot_vars_mul {P1 P2 : MvPolynomial (InitialVertex 4) K} {w : InitialVertex 4}
      (h1 : w ∉ P1.vars) (h2 : w ∉ P2.vars) : w ∉ (P1 * P2).vars := fun hm ↦
    (Finset.mem_union.mp (vars_mul P1 P2 hm)).elim h1 h2
  have hfix_of_not2 {φ : InitialVertex 4 → InitialVertex 4} {v1 v2 : InitialVertex 4}
      (hφ : ∀ u, u ≠ v1 → u ≠ v2 → φ u = u) {Q : MvPolynomial (InitialVertex 4) K}
      (h1 : v1 ∉ Q.vars) (h2 : v2 ∉ Q.vars) : ∀ u ∈ Q.vars, φ u = u := fun u hu ↦
    hφ u (fun he ↦ h1 (he ▸ hu)) (fun he ↦ h2 (he ▸ hu))
  let boolData (fB : InitialVertex 4 → Bool) : InitialData 4 K := fun w ↦ if fB w then 1 else 0
  have hwLower_bool (fB : InitialVertex 4 → Bool) (φ : InitialVertex 4 → InitialVertex 4)
      (k : Fin 5) (vB : Fin 6 → Bool)
      (hv : ∀ i : Fin 6, fB (φ (lowerInitSub k (lagW2Sub i))) = vB i) :
      wLower (boolData fB ∘ φ) k = fun i ↦ if vB i then (1 : K) else 0 := by
    funext i; simp only [wLower, Function.comp_apply, boolData, hv i]
  have h7_zero :
      f false false false = 0 ∧ f true false false = 0 ∧ f false true false = 0 ∧
      f false false true = 0 ∧ f true false true = 0 ∧ f false true true = 0 := by
    rcases hAB with ⟨hf0, hf2⟩ | ⟨hf0, hf1⟩
    · -- Case A (`f₀ = f₂ = 0`): D1 (`M₂ → f₃ = f₂₃ = 0`), then D2 (`M₃ → f₁ = f₁₃ = 0`).
      set H3 : MvPolynomial (InitialVertex 4) K := f false false true * A3 - f false true true * BO3
      have hH3_not (w : InitialVertex 4)
          (hwf : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w)
          (hwA : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub 3 u) ≠ w)
          (hwβ : ∀ s, betaInitMap 3 s ≠ w)
          (hwO : ∀ j : Fin 6, lowerInitSub 3 (lagW2Sub j) ≠ w) : w ∉ H3.vars :=
        hnot_vars_sub (hnot_vars_mul (hf_not false false true hwf) (hA_not 3 hwA))
          (hnot_vars_mul (hf_not false true true hwf) (hnot_vars_mul (hβ_not 3 hwβ) (hO_not 3 hwO)))
      let aw1B : InitialVertex 4 → Bool := fun w ↦
        decide (w = w2Init 1 4 (by decide) ∨ w = w2Init 1 3 (by decide) ∨
          w = w2Init 0 4 (by decide) ∨ w = w2Init 0 2 (by decide) ∨
          w = w2Init 0 3 (by decide))
      have hH3_0 : H3 = 0 := by
        refine eq_zero_of_O0_Om_block0_cancel (m := 2) (i0 := 2) (im := 4) φ24
          (B_fac := β_init P 4) (O_fac := O_init 4) (β_init_ne_zero h hBfac 4)
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 3 (by decide))
            (fun u h1 h2 ↦ by simp [φ24, h1, h2])
            (hH3_not _ (by decide) (by decide) (by decide) (by decide))
            (hH3_not _ (by decide) (by decide) (by decide) (by decide)))
          (hH3_not _ (by decide) (by decide) (by decide) (by decide))
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 3 (by decide))
            (fun u h1 h2 ↦ by simp [φ24, h1, h2])
            (hβ_not 4 (by decide)) (hβ_not 4 (by decide)))
          (hβ_not 4 (by decide))
          (by decide) hφ24_O0 (by decide)
          (fun a hO0 hO2 hd0 ↦ by
            have h0 := hM2_v23 a hO0 hO2 hd0
            simp only [M2, BO4, hf0, hf2, zero_mul, sub_zero, zero_sub, map_add, map_sub, map_neg,
              map_mul] at h0
            simp only [H3, map_mul, map_sub]
            linear_combination -h0)
          (boolData aw1B)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw1B φ24 2 ![false, true, true, true, true, false] (by decide)]
            simp)
          (by
            rw [pderiv_O_init_eq 2 4, eval_rename]
            change eval (wLower (boolData aw1B ∘ φ24) 2) (pderiv 4 omega6Poly) ≠ 0
            rw [hwLower_bool aw1B φ24 2 ![false, true, true, true, true, false] (by decide),
              eval_pderiv_omega6Poly_4]
            simp)
          (by
            rw [pderiv_O_init_eq 0 2, eval_rename]
            change eval (wLower (boolData aw1B ∘ φ24) 0) (pderiv 2 omega6Poly) ≠ 0
            rw [hwLower_bool aw1B φ24 0 ![false, false, false, true, true, false] (by decide),
              eval_pderiv_omega6Poly_2]
            simp)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw1B φ24 4 ![false, true, false, true, true, false] (by decide)]
            simp)
      obtain ⟨hf3, hf23⟩ := eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 3) (i := 4)
        (hf_not false false true (by decide)) (sub_eq_zero.mp hH3_0)
      -- Now D2 (`M₃ → H4 = f₁ A₄ - f₁₃ BO₄ = 0`):
      set H4 : MvPolynomial (InitialVertex 4) K := f true false false * A4 - f true false true * BO4
      have hH4_not (w : InitialVertex 4)
          (hwf : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w)
          (hwA : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub 4 u) ≠ w)
          (hwβ : ∀ s, betaInitMap 4 s ≠ w)
          (hwO : ∀ j : Fin 6, lowerInitSub 4 (lagW2Sub j) ≠ w) : w ∉ H4.vars :=
        hnot_vars_sub (hnot_vars_mul (hf_not true false false hwf) (hA_not 4 hwA))
          (hnot_vars_mul (hf_not true false true hwf) (hnot_vars_mul (hβ_not 4 hwβ) (hO_not 4 hwO)))
      let aw2B : InitialVertex 4 → Bool := fun w ↦
        decide (w = w2Init 1 4 (by decide) ∨ w = w2Init 1 2 (by decide) ∨
          w = w2Init 0 3 (by decide) ∨ w = w2Init 0 2 (by decide) ∨
          w = w2Init 0 4 (by decide))
      have hH4_0 : H4 = 0 := by
        refine eq_zero_of_O0_Om_block0_cancel (m := 3) (i0 := 0) (im := 3) φ23
          (B_fac := β_init P 2) (O_fac := O_init 2) (β_init_ne_zero h hBfac 2)
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
            (fun u h1 h2 ↦ by simp [φ23, h1, h2])
            (hH4_not _ (by decide) (by decide) (by decide) (by decide))
            (hH4_not _ (by decide) (by decide) (by decide) (by decide)))
          (hH4_not _ (by decide) (by decide) (by decide) (by decide))
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
            (fun u h1 h2 ↦ by simp [φ23, h1, h2])
            (hβ_not 2 (by decide)) (hβ_not 2 (by decide)))
          (hβ_not 2 (by decide))
          (by decide) hφ23_O0 (by decide)
          (fun a hO0 hO3 hd0 ↦ by
            have h0 := hM3_v34 a hO0 hO3 hd0
            simp only [M3, BO2, hf0, hf3, zero_mul, sub_zero, zero_sub, map_add, map_sub, map_neg,
              map_mul] at h0
            simp only [H4, map_mul, map_sub]
            linear_combination -h0)
          (boolData aw2B)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw2B φ23 3 ![false, true, true, true, true, false] (by decide)]
            simp)
          (by
            rw [pderiv_O_init_eq 3 3, eval_rename]
            change eval (wLower (boolData aw2B ∘ φ23) 3) (pderiv 3 omega6Poly) ≠ 0
            rw [hwLower_bool aw2B φ23 3 ![false, true, true, true, true, false] (by decide),
              eval_pderiv_omega6Poly_3]
            simp)
          (by
            rw [pderiv_O_init_eq 0 0, eval_rename]
            change eval (wLower (boolData aw2B ∘ φ23) 0) (pderiv 0 omega6Poly) ≠ 0
            rw [hwLower_bool aw2B φ23 0 ![false, false, false, true, false, true] (by decide),
              eval_pderiv_omega6Poly_0]
            simp)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw2B φ23 2 ![false, true, false, true, true, false] (by decide)]
            simp)
      obtain ⟨hf1, hf13⟩ := eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 4) (i := 4)
        (hf_not true false false (by decide)) (sub_eq_zero.mp hH4_0)
      exact ⟨hf0, hf1, hf2, hf3, hf13, hf23⟩
    · -- Case B (`f₀ = f₁ = 0`): D3 (`M₃ → f₃ = f₁₃ = 0`), then D4 (`M₂ → f₂ = f₂₃ = 0`).
      set H2 : MvPolynomial (InitialVertex 4) K := f false false true * A2 - f true false true * BO2
      have hH2_not (w : InitialVertex 4)
          (hwf : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w)
          (hwA : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub 2 u) ≠ w)
          (hwβ : ∀ s, betaInitMap 2 s ≠ w)
          (hwO : ∀ j : Fin 6, lowerInitSub 2 (lagW2Sub j) ≠ w) : w ∉ H2.vars :=
        hnot_vars_sub (hnot_vars_mul (hf_not false false true hwf) (hA_not 2 hwA))
          (hnot_vars_mul (hf_not true false true hwf) (hnot_vars_mul (hβ_not 2 hwβ) (hO_not 2 hwO)))
      let aw3B : InitialVertex 4 → Bool := fun w ↦
        decide (w = w2Init 1 4 (by decide) ∨ w = w2Init 1 2 (by decide) ∨
          w = w2Init 0 4 (by decide) ∨ w = w2Init 0 3 (by decide) ∨
          w = w2Init 0 2 (by decide))
      have hH2_0 : H2 = 0 := by
        refine eq_zero_of_O0_Om_block0_cancel (m := 3) (i0 := 2) (im := 4) φ34
          (B_fac := β_init P 4) (O_fac := O_init 4) (β_init_ne_zero h hBfac 4)
          (hfix_of_not2 (v1 := w2Init 2 4 (by decide)) (v2 := w2Init 2 3 (by decide))
            (fun u h1 h2 ↦ by simp [φ34, h1, h2])
            (hH2_not _ (by decide) (by decide) (by decide) (by decide))
            (hH2_not _ (by decide) (by decide) (by decide) (by decide)))
          (hH2_not _ (by decide) (by decide) (by decide) (by decide))
          (hfix_of_not2 (v1 := w2Init 2 4 (by decide)) (v2 := w2Init 2 3 (by decide))
            (fun u h1 h2 ↦ by simp [φ34, h1, h2])
            (hβ_not 4 (by decide)) (hβ_not 4 (by decide)))
          (hβ_not 4 (by decide))
          (by decide) hφ34_O0 (by decide)
          (fun a hO0 hO3 hd0 ↦ by
            have h0 := hM3_v23 a hO0 hO3 hd0
            simp only [M3, BO4, hf0, hf1, zero_mul, sub_zero, zero_sub, map_add, map_sub, map_neg,
              map_mul] at h0
            simp only [H2, map_mul, map_sub]
            linear_combination -h0)
          (boolData aw3B)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw3B φ34 3 ![false, true, true, true, true, false] (by decide)]
            simp)
          (by
            rw [pderiv_O_init_eq 3 4, eval_rename]
            change eval (wLower (boolData aw3B ∘ φ34) 3) (pderiv 4 omega6Poly) ≠ 0
            rw [hwLower_bool aw3B φ34 3 ![false, true, true, true, true, false] (by decide),
              eval_pderiv_omega6Poly_4]
            simp)
          (by
            rw [pderiv_O_init_eq 0 2, eval_rename]
            change eval (wLower (boolData aw3B ∘ φ34) 0) (pderiv 2 omega6Poly) ≠ 0
            rw [hwLower_bool aw3B φ34 0 ![false, false, false, true, false, true] (by decide),
              eval_pderiv_omega6Poly_2]
            simp)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw3B φ34 4 ![false, false, true, true, true, false] (by decide)]
            simp)
      obtain ⟨hf3, hf13⟩ := eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 2) (i := 4)
        (hf_not false false true (by decide)) (sub_eq_zero.mp hH2_0)
      -- Now D4 (`M₂ → H4' = f₂ A₄ - f₂₃ BO₄ = 0`):
      set H4' : MvPolynomial (InitialVertex 4) K := f false true false * A4 - f false true true * BO4
      have hH4'_not (w : InitialVertex 4)
          (hwf : ∀ u : NonTop4, Cube.weight u.1 < 3 → up1DirInit u ≠ w)
          (hwA : ∀ u : NonTop4, dAllCollapse5 (lowerInitSub 4 u) ≠ w)
          (hwβ : ∀ s, betaInitMap 4 s ≠ w)
          (hwO : ∀ j : Fin 6, lowerInitSub 4 (lagW2Sub j) ≠ w) : w ∉ H4'.vars :=
        hnot_vars_sub (hnot_vars_mul (hf_not false true false hwf) (hA_not 4 hwA))
          (hnot_vars_mul (hf_not false true true hwf) (hnot_vars_mul (hβ_not 4 hwβ) (hO_not 4 hwO)))
      let aw4B : InitialVertex 4 → Bool := fun w ↦
        decide (w = w2Init 1 4 (by decide) ∨ w = w2Init 1 3 (by decide) ∨
          w = w2Init 0 3 (by decide) ∨ w = w2Init 0 2 (by decide) ∨
          w = w2Init 0 4 (by decide))
      have hH4'_0 : H4' = 0 := by
        refine eq_zero_of_O0_Om_block0_cancel (m := 2) (i0 := 1) (im := 3) φ23
          (B_fac := β_init P 3) (O_fac := O_init 3) (β_init_ne_zero h hBfac 3)
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
            (fun u h1 h2 ↦ by simp [φ23, h1, h2])
            (hH4'_not _ (by decide) (by decide) (by decide) (by decide))
            (hH4'_not _ (by decide) (by decide) (by decide) (by decide)))
          (hH4'_not _ (by decide) (by decide) (by decide) (by decide))
          (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
            (fun u h1 h2 ↦ by simp [φ23, h1, h2])
            (hβ_not 3 (by decide)) (hβ_not 3 (by decide)))
          (hβ_not 3 (by decide))
          (by decide) hφ23_O0 (by decide)
          (fun a hO0 hO2 hd0 ↦ by
            have h0 := hM2_v24 a hO0 hO2 hd0
            simp only [M2, BO3, hf0, hf3, zero_mul, sub_zero, zero_sub, map_add, map_sub, map_neg,
              map_mul] at h0
            simp only [H4', map_mul, map_sub]
            linear_combination -h0)
          (boolData aw4B)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw4B φ23 2 ![false, true, true, true, true, false] (by decide)]
            simp)
          (by
            rw [pderiv_O_init_eq 2 3, eval_rename]
            change eval (wLower (boolData aw4B ∘ φ23) 2) (pderiv 3 omega6Poly) ≠ 0
            rw [hwLower_bool aw4B φ23 2 ![false, true, true, true, true, false] (by decide),
              eval_pderiv_omega6Poly_3]
            simp)
          (by
            rw [pderiv_O_init_eq 0 1, eval_rename]
            change eval (wLower (boolData aw4B ∘ φ23) 0) (pderiv 1 omega6Poly) ≠ 0
            rw [hwLower_bool aw4B φ23 0 ![false, false, false, true, true, false] (by decide),
              eval_pderiv_omega6Poly_1]
            simp)
          (by
            rw [eval_O_init, eval_omega6Poly,
              hwLower_bool aw4B φ23 3 ![false, true, false, true, true, false] (by decide)]
            simp)
      obtain ⟨hf2, hf23⟩ := eq_zero_of_mul_A_eq_mul_O h hBfac hAb0 (k := 4) (i := 4)
        (hf_not false true false (by decide)) (sub_eq_zero.mp hH4'_0)
      exact ⟨hf0, hf1, hf2, hf3, hf13, hf23⟩
  obtain ⟨hf0, hf1, hf2, hf3, hf13, hf23⟩ := h7_zero
  -- Step D5: kill `f₁₂` via `M₄` on `{O₀ = O₄ = 0}`.
  let aw5B : InitialVertex 4 → Bool := fun w ↦
    decide (w = w2Init 1 3 (by decide) ∨ w = w2Init 1 2 (by decide) ∨
      w = w2Init 0 4 (by decide) ∨ w = w2Init 0 3 (by decide) ∨
      w = w2Init 0 2 (by decide))
  have hf12 : f true true false = 0 := by
    refine eq_zero_of_O0_Om_block0_cancel (m := 4) (i0 := 0) (im := 4) φ23
      (B_fac := β_init P 2 * β_init P 3) (O_fac := O_init 2 * O_init 3)
      (mul_ne_zero (β_init_ne_zero h hBfac 2) (β_init_ne_zero h hBfac 3))
      (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
        (fun u h1 h2 ↦ by simp [φ23, h1, h2])
        (hf_not true true false (by decide)) (hf_not true true false (by decide)))
      (hf_not true true false (by decide))
      (hfix_of_not2 (v1 := w2Init 3 4 (by decide)) (v2 := w2Init 2 4 (by decide))
        (fun u h1 h2 ↦ by simp [φ23, h1, h2])
        (hnot_vars_mul (hβ_not 2 (by decide)) (hβ_not 3 (by decide)))
        (hnot_vars_mul (hβ_not 2 (by decide)) (hβ_not 3 (by decide))))
      (hnot_vars_mul (hβ_not 2 (by decide)) (hβ_not 3 (by decide)))
      (by decide) hφ23_O0 (by decide)
      (fun a hO0 hO4 hd0 ↦ by
        have h0 := hM4_v34 a hO0 hO4 hd0
        simp only [M4, hf0, hf1, hf2, zero_mul, sub_zero, zero_sub, zero_add, BO2, BO3,
          map_add, map_sub, map_mul] at h0 ⊢
        linear_combination h0)
      (boolData aw5B)
      (by
        rw [eval_O_init, eval_omega6Poly,
          hwLower_bool aw5B φ23 4 ![false, true, true, true, true, false] (by decide)]
        simp)
      (by
        rw [pderiv_O_init_eq 4 4, eval_rename]
        change eval (wLower (boolData aw5B ∘ φ23) 4) (pderiv 4 omega6Poly) ≠ 0
        rw [hwLower_bool aw5B φ23 4 ![false, true, true, true, true, false] (by decide),
          eval_pderiv_omega6Poly_4]
        simp)
      (by
        rw [pderiv_O_init_eq 0 0, eval_rename]
        change eval (wLower (boolData aw5B ∘ φ23) 0) (pderiv 0 omega6Poly) ≠ 0
        rw [hwLower_bool aw5B φ23 0 ![false, false, false, false, true, true] (by decide),
          eval_pderiv_omega6Poly_0]
        simp)
      (by
        rw [map_mul, eval_O_init, eval_O_init, eval_omega6Poly, eval_omega6Poly,
          hwLower_bool aw5B φ23 2 ![false, false, true, true, true, false] (by decide),
          hwLower_bool aw5B φ23 3 ![false, false, true, true, true, false] (by decide)]
        simp)
  -- Step D6: kill `f₁₂₃` directly from `O_init 0 ∣ masterPoly P R`!
  have hf123 : f true true true = 0 := by
    have hM_eq : masterPoly P R = -(f true true true * BO2 * BO3 * BO4) := by
      unfold masterPoly
      refine masterPoly_of_seven_zero f (A_init P) (fun k ↦ β_init P k * O_init k)
        ?_ ?_ ?_ hf0 hf1 hf2 hf3 hf12 hf13 hf23
      · rfl
      · rfl
      · rfl
    rw [hM_eq, dvd_neg] at hO0_dvd
    have hnot_dvd {Q : MvPolynomial (InitialVertex 4) K} (hQne : Q ≠ 0) (i : Fin 6)
        (hnot : lowerInitSub 0 (lagW2Sub i) ∉ Q.vars) : ¬ O_init 0 ∣ Q := fun hdvd ↦
      hQne (eq_zero_of_dvd_of_notMem_vars (degreeOf_O_init_le_one 0 i) (pderiv_O_init_ne_zero 0 i) hnot hdvd)
    have hO0_not_BO2 : ¬ O_init 0 ∣ BO2 := fun hdvd ↦ by
      rcases (prime_O_init 0).dvd_or_dvd hdvd with h1 | h2
      · exact hnot_dvd (β_init_ne_zero h hBfac 2) 2 (hβ_not 2 (by decide)) h1
      · exact hnot_dvd (O_init_ne_zero 2) 2 (hO_not 2 (by decide)) h2
    have hO0_not_BO3 : ¬ O_init 0 ∣ BO3 := fun hdvd ↦ by
      rcases (prime_O_init 0).dvd_or_dvd hdvd with h1 | h2
      · exact hnot_dvd (β_init_ne_zero h hBfac 3) 2 (hβ_not 3 (by decide)) h1
      · exact hnot_dvd (O_init_ne_zero 3) 2 (hO_not 3 (by decide)) h2
    have hO0_not_BO4 : ¬ O_init 0 ∣ BO4 := fun hdvd ↦ by
      rcases (prime_O_init 0).dvd_or_dvd hdvd with h1 | h2
      · exact hnot_dvd (β_init_ne_zero h hBfac 4) 0 (hβ_not 4 (by decide)) h1
      · exact hnot_dvd (O_init_ne_zero 4) 0 (hO_not 4 (by decide)) h2
    have hdvd_f : O_init 0 ∣ f true true true := by
      rcases (prime_O_init 0).dvd_or_dvd hO0_dvd with h1 | h4
      · rcases (prime_O_init 0).dvd_or_dvd h1 with h2 | h3
        · rcases (prime_O_init 0).dvd_or_dvd h2 with h5 | h6
          · exact h5
          · exact absurd h6 hO0_not_BO2
        · exact absurd h3 hO0_not_BO3
      · exact absurd h4 hO0_not_BO4
    exact eq_zero_of_dvd_of_notMem_vars (degreeOf_O_init_le_one 0 2) (pderiv_O_init_ne_zero 0 2)
      (hf_not true true true (by decide)) hdvd_f
  -- Unrename all 8 `f b1 b2 b3 = 0` back to `coeffY123 R b1 b2 b3 = 0`!
  intro b1 b2 b3
  refine eq_zero_of_rename_up1DirInit_eq_zero (notMem_vars_coeffY123 hRdeg b1 b2 b3) ?_
  cases b1 <;> cases b2 <;> cases b3
  · exact hf0
  · exact hf3
  · exact hf2
  · exact hf23
  · exact hf1
  · exact hf13
  · exact hf12
  · exact hf123

/-! ## 6. Main unconditional theorems: `not_omega6_dvd_topB_diag` and `not_four_s1_blocks_topB_zero` -/

/-- **Unconditional `Ω₆`-Factor Kill on `B|_D` (`not_omega6_dvd_topB_diag`):**
Over EVERY infinite field `K` (arbitrary characteristic, zero Jacobians), no `AllDegCandidate P`
has `topBSub P` vanishing identically on all four `S₁`-blocks of the weight-1 diagonal `D`. -/
theorem not_omega6_dvd_topB_diag [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (h0 : ∀ x₀ x₁ t w3 w4 w5 y, eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (h1 : ∀ x₀ x₁ t w1 w2 w5 y, eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (h2 : ∀ x₀ x₁ t w0 w2 w4 y, eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (h3 : ∀ x₀ x₁ t w0 w1 w3 y, eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0) :
    False := by
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hBfac : ∀ x₀ x₁ w y, eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly := fun x₀ x₁ w y ↦ by
    rw [eval_w1DiagBeta]
    exact w1Diag_eq_mul_omega6 hBdeg x₀ x₁ y (h0 x₀ x₁ · · · · y) (h1 x₀ x₁ · · · · y)
      (h2 x₀ x₁ · · · · y) (h3 x₀ x₁ · · · · y) w
  have hBb0 : rename block0Collapse (topBSub P) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    rw [eval_rename]
    have hprof : g ∘ block0Collapse = w1DiagProfile (g bSub) (g (w1Sub 0))
        ![g (w2Sub 1 2 (by decide)), g (w2Sub 1 2 (by decide)), g (w2Sub 1 2 (by decide)),
          g (w2Sub 0 3 (by decide)), g (w2Sub 0 2 (by decide)), g (w2Sub 0 1 (by decide))]
        (fun m ↦ g (w3Sub m)) := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ block0Collapse u = bSub) ∨
          (Cube.weight u.1 = 1 ∧ block0Collapse u = w1Sub 0) ∨
          (Cube.weight u.1 = 2 ∧
            ((lagW2Idx u.1 = 0 ∧ block0Collapse u = w2Sub 1 2 (by decide)) ∨
             (lagW2Idx u.1 = 1 ∧ block0Collapse u = w2Sub 1 2 (by decide)) ∨
             (lagW2Idx u.1 = 2 ∧ block0Collapse u = w2Sub 1 2 (by decide)) ∨
             (lagW2Idx u.1 = 3 ∧ block0Collapse u = w2Sub 0 3 (by decide)) ∨
             (lagW2Idx u.1 = 4 ∧ block0Collapse u = w2Sub 0 2 (by decide)) ∨
             (lagW2Idx u.1 = 5 ∧ block0Collapse u = w2Sub 0 1 (by decide)))) ∨
          (Cube.weight u.1 = 3 ∧ block0Collapse u = w3Sub (lagW3Idx u.1)) := by decide
      rcases hcase u with ⟨hw0, hd⟩ | ⟨hw1, hd⟩ | ⟨hw2, hc2⟩ | ⟨hw3, hd⟩
      · simp [w1DiagProfile, hw0, hd]
      · simp [w1DiagProfile, hw1, hd]
      · rcases hc2 with ⟨hi, hd⟩ | ⟨hi, hd⟩ | ⟨hi, hd⟩ | ⟨hi, hd⟩ | ⟨hi, hd⟩ | ⟨hi, hd⟩ <;>
          simp [w1DiagProfile, hw2, hi, hd]
      · simp [w1DiagProfile, hw3, hd]
    rw [hprof]; exact h0 _ _ _ _ _ _ _
  have hAb0 : rename block0Collapse (topASub P) ≠ 0 := fun hA0 ↦ not_block0Zero h hA0 hBb0
  have hEvA : evalZeroVar (w3Sub 0) (topASub P) = 0 := by
    rw [evalZeroVar_y0_eq_sum_coeffY123 hAdeg]
    simp only [all_coeffY123_eq_zero h hBfac hAb0 (topASub P) (Or.inl rfl), mul_zero, add_zero]
  have hEvB : evalZeroVar (w3Sub 0) (topBSub P) = 0 := by
    rw [evalZeroVar_y0_eq_sum_coeffY123 hBdeg]
    simp only [all_coeffY123_eq_zero h hBfac hAb0 (topBSub P) (Or.inr rfl), mul_zero, add_zero]
  have hX_dvd_A : X (w3Sub 0) ∣ topASub P :=
    ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0))
      rwa [hEvA, add_zero] at h1⟩
  have hX_dvd_B : X (w3Sub 0) ∣ topBSub P :=
    ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0))
      rwa [hEvB, add_zero] at h1⟩
  have hunit : IsUnit (X (w3Sub 0) : MvPolynomial NonTop4 K) :=
    (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hX_dvd_A hX_dvd_B
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) hu
  simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
  exact zero_ne_one h01

/-- **Corollary (`not_four_s1_blocks_topB_zero`):**
No `AllDegCandidate P` over an infinite field `K` can have `topBSub P = 0` on all four `S₁`-type
loci `s1Collapse4`, `s1c1`, `s1c2`, `s1c3`. -/
theorem not_four_s1_blocks_topB_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (h0 : rename s1Collapse4 (topBSub P) = 0)
    (h1 : rename s1c1 (topBSub P) = 0)
    (h2 : rename s1c2 (topBSub P) = 0)
    (h3 : rename s1c3 (topBSub P) = 0) : False := by
  refine not_omega6_dvd_topB_diag h ?_ ?_ ?_ ?_
  · intro x₀ x₁ t w3 w4 w5 y
    let g := w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y
    have hg : g ∘ s1Collapse4 = g := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1Collapse4 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1Collapse4 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            ((lagW2Idx u.1 ≤ 2 ∧ Cube.weight (s1Collapse4 u).1 = 2 ∧ lagW2Idx (s1Collapse4 u).1 ≤ 2) ∨
             s1Collapse4 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1Collapse4 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, g, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨hle1, hws, hle2⟩ | hs
        · simp only [Function.comp_apply, g, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i ≤ 2) : (![t, t, t, w3, w4, w5] : Fin 6 → K) i = t := by
            fin_cases i <;> simp_all
          rw [hval _ hle1, hval _ hle2]
        · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, hs]
    have hev := congrArg (MvPolynomial.eval g) h0
    rwa [map_zero, eval_rename, hg] at hev
  · intro x₀ x₁ t w1 w2 w5 y
    let g := w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y
    have hg : g ∘ s1c1 = g := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1c1 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1c1 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 0 ∨ lagW2Idx u.1 = 3 ∨ lagW2Idx u.1 = 4) ∧
              Cube.weight (s1c1 u).1 = 2 ∧
              (lagW2Idx (s1c1 u).1 = 0 ∨ lagW2Idx (s1c1 u).1 = 3 ∨ lagW2Idx (s1c1 u).1 = 4)) ∨
             s1c1 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1c1 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, g, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [Function.comp_apply, g, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 0 ∨ i = 3 ∨ i = 4) :
              (![t, w1, w2, t, t, w5] : Fin 6 → K) i = t := by
            rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, hs]
    have hev := congrArg (MvPolynomial.eval g) h1
    rwa [map_zero, eval_rename, hg] at hev
  · intro x₀ x₁ t w0 w2 w4 y
    let g := w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y
    have hg : g ∘ s1c2 = g := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1c2 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1c2 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 1 ∨ lagW2Idx u.1 = 3 ∨ lagW2Idx u.1 = 5) ∧
              Cube.weight (s1c2 u).1 = 2 ∧
              (lagW2Idx (s1c2 u).1 = 1 ∨ lagW2Idx (s1c2 u).1 = 3 ∨ lagW2Idx (s1c2 u).1 = 5)) ∨
             s1c2 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1c2 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, g, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [Function.comp_apply, g, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 5) :
              (![w0, t, w2, t, w4, t] : Fin 6 → K) i = t := by
            rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, hs]
    have hev := congrArg (MvPolynomial.eval g) h2
    rwa [map_zero, eval_rename, hg] at hev
  · intro x₀ x₁ t w0 w1 w3 y
    let g := w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y
    have hg : g ∘ s1c3 = g := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1c3 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1c3 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 2 ∨ lagW2Idx u.1 = 4 ∨ lagW2Idx u.1 = 5) ∧
              Cube.weight (s1c3 u).1 = 2 ∧
              (lagW2Idx (s1c3 u).1 = 2 ∨ lagW2Idx (s1c3 u).1 = 4 ∨ lagW2Idx (s1c3 u).1 = 5)) ∨
             s1c3 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1c3 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, g, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [Function.comp_apply, g, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 2 ∨ i = 4 ∨ i = 5) :
              (![w0, w1, t, w3, t, t] : Fin 6 → K) i = t := by
            rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [Function.comp_apply, hs]
      · simp [Function.comp_apply, hs]
    have hev := congrArg (MvPolynomial.eval g) h3
    rwa [map_zero, eval_rename, hg] at hev

end LeafBetaH2Omega6Kill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
