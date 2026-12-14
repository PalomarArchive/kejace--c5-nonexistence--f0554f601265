module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.NotSolveIndep

/-!
# All-Degree Reduction of Stratum 2 (`(1,1)`-prop) to Exact Weight-3 Proportionality (`d ≤ 16`)

This module proves that EVERY `AllDegCandidate P` of arbitrary degree `d ≤ 16` over a
characteristic-zero field `K` satisfying `layerPoly P = 0` and lying in Stratum 2 (`(1,1)`-prop:
`diagTaylor1Vec(topA) ≢ 0`, `diagTaylor1Vec(topB) ≢ 0`, and all `2 × 2` minors of
`(diagTaylor1Vec topA, diagTaylor1Vec topB)` vanish identically) MUST satisfy
**Exact Weight-3 Proportionality $(\star)$**:
`∀ x₀ x₁ x₂ y w, eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =`
`  eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂)`.

## Proof Architecture
1. **4-Variable Diagonal Wronskian Theorem (`exactTopProp_of_quadTaylor_proportional`):**
   Using the exact multiaffine identity `d/dt [diagTaylor1Vec t F m] = ∑_{j ≠ m} (∂_j ∂_m F)(t,t,t,t)`
   and the characteristic-zero polynomial Wronskian lemma (`p' * q = p * q' ⇒ p = C c * q`),
   proportionality of both the 1st-order and 2nd-order diagonal Taylor parts of `topA, topB`
   forces `λ` to be independent of `x₃` and `H = topB - C λ * topA = 0` identically!
2. **Order `ε²`, `ε³`, `ε⁴` Perturbation along `w₃ = x₃ + ε u`:**
   - Case A (`L_A ∤ Q_H`): pole residues along `L_A(u_j) = 0` kill `L_diff` at `ε²`,
     all 45 coefficients of `H'^{(2)}` at `ε³`, and all 4 cubic coefficients of `H'^{(3)}` at `ε⁴`,
     directly forcing `topB(x₁, x₂, x₃) = C λ' * topA(x₁, x₂, x₃)`!
   - Case B (`L_A ∣ Q_H`, `|supp(L_A)| = 2`): splits cleanly into
     - `L_{A,2} ≠ 0` or `supp(a') ≠ {i₀, i₁}` (full rank 45/45 at `ε³`),
     - `L_{A,2} = 0`, `supp(a') = {i₀, i₁}`, `(b_A, b_B) ≠ (0, 0)` (1-line pole residue of `z_j^{(2)}` at `ε⁴`),
     - `L_{A,2} = 0`, `supp(a') = {i₀, i₁}`, `b_A = b_B = 0` (excluded directly by `not_deg1_factor_nonconst`!).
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

/-! ## Section 1: 4-variable diagonal Taylor-2 proportionality & Wronskian theorem -/

section DiagTaylor2AndWronskian

variable {K : Type*} [Field K]

/-- Univariate polynomial `t ↦ eval (fun _ ↦ t) G` for `G : MvPolynomial (Fin 4) K`. -/
noncomputable def diagPoly4 (G : MvPolynomial (Fin 4) K) : Polynomial K :=
  aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial K)) G

theorem eval_diagPoly4 (G : MvPolynomial (Fin 4) K) (t : K) :
    (diagPoly4 G).eval t = eval (fun _ : Fin 4 ↦ t) G := by
  simpa only [diagPoly4, Polynomial.coe_aeval_eq_eval, Polynomial.aeval_X, aeval_eq_eval] using
    (comp_aeval_apply (f := fun _ : Fin 4 ↦ (Polynomial.X : Polynomial K))
      (Polynomial.aeval t) G)

/-- **Exact chain rule along the 4-variable diagonal**:
For ANY `G : MvPolynomial (Fin 4) K`, `(diagPoly4 G).derivative = ∑ j : Fin 4, diagPoly4 (pderiv j G)`. -/
theorem derivative_diagPoly4 (G : MvPolynomial (Fin 4) K) :
    (diagPoly4 G).derivative = ∑ j : Fin 4, diagPoly4 (pderiv j G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [diagPoly4]
  | add p q hp hq =>
    simp only [diagPoly4, map_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p m ih =>
    have hL : (diagPoly4 (p * X m)).derivative =
        (∑ j : Fin 4, diagPoly4 (pderiv j p)) * Polynomial.X + diagPoly4 p := by
      rw [show diagPoly4 (p * X m) = diagPoly4 p * Polynomial.X by simp [diagPoly4],
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, ih]
    have hR : (∑ j : Fin 4, diagPoly4 (pderiv j (p * X m))) =
        (∑ j : Fin 4, diagPoly4 (pderiv j p)) * Polynomial.X + diagPoly4 p := by
      have hterm (j : Fin 4) : diagPoly4 (pderiv j (p * X m)) =
          diagPoly4 (pderiv j p) * Polynomial.X + if j = m then diagPoly4 p else 0 := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
        by_cases hjm : j = m
        · subst hjm
          simp only [Pi.single_eq_same, mul_one, diagPoly4, map_add, map_mul, aeval_X, ↓reduceIte]
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hjm), mul_zero, zero_add, diagPoly4, map_mul,
            aeval_X, hjm, ↓reduceIte, add_zero]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [hL, hR]

/-- **Diagonal Taylor-1 derivative identity**:
For ANY multiaffine `F : MvPolynomial (Fin 4) K` and any `m : Fin 4`,
`((diagPoly4 (pderiv m F)).derivative).eval t = ∑ j ∈ Finset.univ.erase m, eval (fun _ ↦ t) (pderiv j (pderiv m F))`! -/
theorem eval_derivative_diagTaylor1 {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ q : Fin 4, F.degreeOf q ≤ 1) (m : Fin 4) (t : K) :
    ((diagPoly4 (pderiv m F)).derivative).eval t =
      ∑ j ∈ Finset.univ.erase m, eval (fun _ ↦ t) (pderiv j (pderiv m F)) := by
  rw [derivative_diagPoly4, Polynomial.eval_finsetSum]
  have hself : pderiv m (pderiv m F) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    push Not
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    have hmF : d + Finsupp.single m 1 ∈ F.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf m hmF).trans (hMA m)
    simp at hle; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hself, diagPoly4, map_zero,
    Polynomial.eval_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ eval_diagPoly4 _ t

/-- **Characteristic-zero polynomial Wronskian lemma**:
If `p.derivative * q = p * q.derivative` and `q ≠ 0` over a characteristic-zero field `K`,
then `∃ c : K, p = Polynomial.C c * q`! -/
theorem eq_C_mul_of_wronskian_eq_zero [CharZero K] {p q : Polynomial K}
    (hq : q ≠ 0) (hw : p.derivative * q = p * q.derivative) :
    ∃ c : K, p = Polynomial.C c * q := by
  have hdeg_eq : ∀ {r : Polynomial K}, r ≠ 0 → r.derivative * q = r * q.derivative →
      r.natDegree = q.natDegree := by
    intro r hr hrw
    by_cases h0 : r.natDegree = 0 ∧ q.natDegree = 0
    · omega
    · have hpos : 1 ≤ r.natDegree + q.natDegree := by omega
      have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (r.natDegree + q.natDegree - 1)) hrw
      -- Compute coeff of `X^(dr + dq - 1)` in `r.derivative * q` and `r * q.derivative`:
      have hmul_c (a b : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) (hp : 1 ≤ a.natDegree + b.natDegree) :
          (a.derivative * b).coeff (a.natDegree + b.natDegree - 1) =
            (a.natDegree : K) * a.leadingCoeff * b.leadingCoeff := by
        by_cases hda : a.natDegree = 0
        · have haC := Polynomial.eq_C_of_natDegree_eq_zero hda
          rw [haC]; simp
        · have hda1 : 1 ≤ a.natDegree := Nat.pos_of_ne_zero hda
          have hderiv_top : a.derivative.coeff (a.natDegree - 1) = a.leadingCoeff * (a.natDegree : K) := by
            rw [Polynomial.coeff_derivative]
            have hsub : a.natDegree - 1 + 1 = a.natDegree := by omega
            rw [hsub, ← Nat.cast_add_one, hsub]; rfl
          have hderiv_top_ne : a.derivative.coeff (a.natDegree - 1) ≠ 0 := by
            rw [hderiv_top]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hda)
          have hderiv_ne : a.derivative ≠ 0 := fun h0 ↦ hderiv_top_ne (by simp [h0])
          have hdeg_d : a.derivative.natDegree = a.natDegree - 1 :=
            le_antisymm (Polynomial.natDegree_derivative_le a)
              (Polynomial.le_natDegree_of_ne_zero hderiv_top_ne)
          have hdeg_mul : (a.derivative * b).natDegree = a.natDegree + b.natDegree - 1 := by
            rw [Polynomial.natDegree_mul hderiv_ne hb, hdeg_d]; omega
          rw [← hdeg_mul, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
          have hlc_d : a.derivative.leadingCoeff = a.leadingCoeff * (a.natDegree : K) := by
            rw [Polynomial.leadingCoeff, hdeg_d, hderiv_top]
          rw [hlc_d]; ring
      have hL := hmul_c r q hr hq hpos
      have hR := hmul_c q r hq hr (by omega)
      rw [mul_comm r q.derivative] at hcoeff
      have hpos2 : q.natDegree + r.natDegree - 1 = r.natDegree + q.natDegree - 1 := by omega
      rw [← hpos2] at hcoeff
      rw [hpos2, hL] at hcoeff
      rw [hpos2] at hR
      rw [hR] at hcoeff
      have hlc : r.leadingCoeff * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr) (Polynomial.leadingCoeff_ne_zero.mpr hq)
      have hdiff : ((r.natDegree : K) - (q.natDegree : K)) * (r.leadingCoeff * q.leadingCoeff) = 0 := by
        linear_combination hcoeff
      have hcast_eq : (r.natDegree : K) = (q.natDegree : K) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hlc)
      exact Nat.cast_injective hcast_eq
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  · have hd := hdeg_eq hp hw
    let c : K := p.leadingCoeff / q.leadingCoeff
    let r : Polynomial K := p - Polynomial.C c * q
    have hrw : r.derivative * q = r * q.derivative := by
      dsimp only [r]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hw
    by_cases hr : r = 0
    · exact ⟨c, sub_eq_zero.mp hr⟩
    · exfalso
      have hdr := hdeg_eq hr hrw
      -- Show `r.coeff q.natDegree = 0` AND `r.natDegree ≤ q.natDegree`, contradicting `r.natDegree = q.natDegree`!
      have hcoeff_top : r.coeff q.natDegree = 0 := by
        dsimp only [r, c]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hd, Polynomial.coeff_natDegree, hd,
          Polynomial.coeff_natDegree]
        have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
        field_simp [hqlc]; ring
      rw [← hdr] at hcoeff_top
      exact Polynomial.leadingCoeff_ne_zero.mpr hr hcoeff_top

/-- **4-Variable Diagonal Taylor-2 Proportionality ⇒ Exact Proportionality**:
Over a characteristic-zero field `K`, if multiaffine `F_A, F_B : MvPolynomial (Fin 4) K` both
vanish on the diagonal `y = (t,t,t,t)`, `diagTaylor1Vec(F_A) ≢ 0`, all `2×2` minors of
`(diagTaylor1Vec F_A, diagTaylor1Vec F_B)` vanish, AND all `2×2` minors of
`((∂_i ∂_j F_B)(t), (∂_i ∂_j F_A)(t))` against `(diagTaylor1Vec F_B, diagTaylor1Vec F_A)` vanish,
then `∃ c : K, F_B = C c * F_A`! -/
theorem exactTopProp_of_quadTaylor_proportional [CharZero K]
    {F_A F_B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, F_B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) F_A = 0)
    (hdiagB : ∀ t : K, eval (fun _ ↦ t) F_B = 0)
    (hAne : ∃ (t : K) (m : Fin 4), diagTaylor1Vec t F_A m ≠ 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t F_A m₁ * diagTaylor1Vec t F_B m₂ =
      diagTaylor1Vec t F_A m₂ * diagTaylor1Vec t F_B m₁)
    (hprop2 : ∀ (t : K) (i j m : Fin 4), i ≠ j →
      eval (fun _ ↦ t) (pderiv i (pderiv j F_B)) * diagTaylor1Vec t F_A m =
      eval (fun _ ↦ t) (pderiv i (pderiv j F_A)) * diagTaylor1Vec t F_B m) :
    ∃ c : K, F_B = C c * F_A := by
  obtain ⟨t₀, m₀, hm₀⟩ := hAne
  set p := diagPoly4 (pderiv m₀ F_B)
  set q := diagPoly4 (pderiv m₀ F_A)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval t₀) h0
    rw [Polynomial.eval_zero, eval_diagPoly4] at hev
    exact hm₀ hev
  have hwr : p.derivative * q = p * q.derivative := by
    apply Polynomial.funext; intro t
    dsimp only [p, q]
    simp only [Polynomial.eval_mul, eval_derivative_diagTaylor1 hMA_B, eval_derivative_diagTaylor1 hMA_A,
      eval_diagPoly4, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_comm (eval (fun _ ↦ t) (pderiv m₀ F_B))]
    exact hprop2 t j m₀ m₀ (Finset.mem_erase.mp hj).1
  obtain ⟨c, hc⟩ := eq_C_mul_of_wronskian_eq_zero hq_ne hwr
  refine ⟨c, ?_⟩
  let H := F_B - C c * F_A
  have hH_MA : ∀ m : Fin 4, H.degreeOf m ≤ 1 := fun m ↦ by
    dsimp only [H]
    have h1 := degreeOf_sub_le m F_B (C c * F_A)
    have h2 : (C c * F_A).degreeOf m ≤ F_A.degreeOf m := by
      have hm := degreeOf_mul_le m (C c) F_A
      rw [degreeOf_C, zero_add] at hm; exact hm
    have ha := hMA_A m; have hb := hMA_B m; omega
  have hH_diag : ∀ t : K, eval (fun _ ↦ t) H = 0 := fun t ↦ by
    simp [H, hdiagA t, hdiagB t]
  have hH_d1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t H m = 0 := by
    intro t m
    -- Show `diagPoly4 (pderiv m H) = 0` by checking at all `t` where `q.eval t ≠ 0`!
    have hpoly0 : diagPoly4 (pderiv m H) * q = 0 := by
      apply Polynomial.funext; intro s
      rw [Polynomial.eval_mul, Polynomial.eval_zero, eval_diagPoly4, eval_diagPoly4]
      change diagTaylor1Vec s H m * diagTaylor1Vec s F_A m₀ = 0
      have hH_ev : diagTaylor1Vec s H m = diagTaylor1Vec s F_B m - c * diagTaylor1Vec s F_A m := by
        unfold diagTaylor1Vec H
        rw [map_sub, pderiv_C_mul, map_sub, map_mul, eval_C]
      have hcm0 : diagTaylor1Vec s F_B m₀ = c * diagTaylor1Vec s F_A m₀ := by
        have hev := congrArg (Polynomial.eval s) hc
        simpa [p, q, eval_diagPoly4, diagTaylor1Vec] using hev
      rw [hH_ev]
      linear_combination hprop1 s m₀ m + diagTaylor1Vec s F_A m * hcm0
    have hHm0 : diagPoly4 (pderiv m H) = 0 := (mul_eq_zero.mp hpoly0).resolve_right hq_ne
    have hev := congrArg (Polynomial.eval t) hHm0
    simpa [eval_diagPoly4, diagTaylor1Vec] using hev
  -- By `eq_span_b1_b2_of_diagTaylor1_eq_zero`, `H = C a₁ * b1Poly + C a₂ * b2Poly`!
  have hspan := eq_span_b1_b2_of_diagTaylor1_eq_zero hH_MA hH_diag hH_d1
  -- Show both `H.coeff (sqExp4 {0, 2}) = 0` and `H.coeff (sqExp4 {0, 1}) = 0` from `hprop2` at `t₀`!
  have hH_d2 (i j : Fin 4) (hij : i ≠ j) : eval (fun _ ↦ t₀) (pderiv i (pderiv j H)) = 0 := by
    have h1 := hprop2 t₀ i j m₀ hij
    have hcm0 : diagTaylor1Vec t₀ F_B m₀ = c * diagTaylor1Vec t₀ F_A m₀ := by
      have hev := congrArg (Polynomial.eval t₀) hc
      simpa [p, q, eval_diagPoly4, diagTaylor1Vec] using hev
    have hH2 : eval (fun _ ↦ t₀) (pderiv i (pderiv j H)) =
        eval (fun _ ↦ t₀) (pderiv i (pderiv j F_B)) - c * eval (fun _ ↦ t₀) (pderiv i (pderiv j F_A)) := by
      dsimp only [H]; rw [map_sub, pderiv_C_mul, map_sub, pderiv_C_mul, map_sub, map_mul, eval_C]
    have hprod : eval (fun _ ↦ t₀) (pderiv i (pderiv j H)) * diagTaylor1Vec t₀ F_A m₀ = 0 := by
      rw [hH2]; linear_combination h1 + eval (fun _ ↦ t₀) (pderiv i (pderiv j F_A)) * hcm0
    exact (mul_eq_zero.mp hprod).resolve_right hm₀
  have h01 := hH_d2 0 1 (by decide)
  have h02 := hH_d2 0 2 (by decide)
  rw [hspan] at h01 h02
  have hpd_b1_01 : pderiv (0 : Fin 4) (pderiv 1 (b1Poly : MvPolynomial (Fin 4) K)) = 0 := by
    simp [b1Poly, Derivation.leibniz, pderiv_X]
  have hpd_b2_01 : pderiv (0 : Fin 4) (pderiv 1 (b2Poly : MvPolynomial (Fin 4) K)) = 1 := by
    simp [b2Poly, Derivation.leibniz, pderiv_X]
  have hpd_b1_02 : pderiv (0 : Fin 4) (pderiv 2 (b1Poly : MvPolynomial (Fin 4) K)) = 1 := by
    simp [b1Poly, Derivation.leibniz, pderiv_X]
  have hpd_b2_02 : pderiv (0 : Fin 4) (pderiv 2 (b2Poly : MvPolynomial (Fin 4) K)) = 0 := by
    simp [b2Poly, Derivation.leibniz, pderiv_X]
  simp only [map_add, pderiv_C_mul, hpd_b1_01, hpd_b2_01, hpd_b1_02, hpd_b2_02,
    mul_zero, mul_one, zero_add, add_zero, eval_C] at h01 h02
  rw [h01, h02, map_zero, zero_mul, zero_mul, add_zero] at hspan
  exact sub_eq_zero.mp hspan

end DiagTaylor2AndWronskian

/-! ## Section 2: General Weight-3 Polynomial-Curve Limit, Two-Zero-Slot Proportionality, and Translation Transport -/

section CurveLimitAndTransport

variable {K : Type*} [Field K]

private theorem mv_eq_of_eval_eq {σ : Type*} [Fintype σ] [DecidableEq σ] [Infinite K]
    {P Q : MvPolynomial σ K} (h : ∀ x : σ → K, eval x P = eval x Q) : P = Q :=
  sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero
    fun x _ ↦ by simpa only [map_sub] using sub_eq_zero.mpr (h x))

/-- Weight-3 polynomial-curve initial data: weights `0, 1, 2` are fixed at `x₀, x₁, x₂`,
and weight `3` is `(γ (edge5OfW3 w)).eval ε`. -/
def w3CurveInit (x₀ x₁ x₂ : K) (γ : Edge5 → Polynomial K) (ε : K)
    (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 0 then x₀
  else if Cube.weight w.1 = 1 then x₁
  else if Cube.weight w.1 = 2 then x₂
  else (γ (edge5OfW3 w)).eval ε

private theorem lower4_w3CurveInit_of_ne_top
    (x₀ x₁ x₂ : K) (γ : Edge5 → Polynomial K) (ε : K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lower4 (w3CurveInit x₀ x₁ x₂ γ ε) j v =
      topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) 0 v := by
  have hlt := lower4_of_ne_top j hv
  have hw_eq : Cube.weight (Fin.insertNth j false v : Vertex 5) = Cube.weight v :=
    weight_lowerInit j v hv
  simp only [lower4, ext0, hlt, dite_true]
  simp only [w3CurveInit, hw_eq, topProfile]
  have hle : Cube.weight v ≤ 3 := by
    have := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
    omega
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  rcases hcases with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hv3 : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h).symm
    have hinit : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) =
        lowerInit j (lagW3 (lagW3Idx v)) (lagW3_ne_top4V _) := by
      apply Subtype.ext; simp [lowerInit, ← hv3]
    rw [hinit, edge5OfW3_lowerInit_lagW3]

private noncomputable def homog4U' (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Polynomial.C (Q (boolVec4 S)) *
    ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

private theorem eval_homog4U' (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) (ε : K) :
    (homog4U' Q n d).eval ε = homog4 Q (fun v ↦ (n v).eval ε) (fun v ↦ (d v).eval ε) := by
  simp only [homog4U', homog4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_C]

private theorem homog4_smul_slots' (Q : (Vertex 4 → K) → K)
    (s n d : Vertex 4 → K) :
    homog4 Q (fun v ↦ s v * n v) (fun v ↦ s v * d v) =
      (∏ v : Vertex 4, s v) * homog4 Q n d := by
  simp only [homog4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub : ∀ v : Vertex 4, s v * d v - s v * n v = s v * (d v - n v) :=
    fun v ↦ (mul_sub (s v) (d v) (n v)).symm
  simp only [hsub, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm (∏ v ∈ S, s v), Finset.prod_mul_prod_compl S s, mul_left_comm]

private theorem weight_insertNth_true_eq_four_iff' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by
  revert k v; decide

private theorem weight_insertNth_true_eq_succ' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem weight_insertNth_true_top4V' (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

private theorem missCoord_insertNth_true_lagW3' (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem weight_insertNth_false_top4V' (j : Fin 5) :
    Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
  revert j; decide

/-- **General Weight-3 Polynomial-Curve Limit (`crossPoly4_w3_curve_limit`)**:
For ANY multiaffine `P` over an infinite field `K` with `∀ i k, crossPoly4 (polyFn P) i k = 0`,
ANY polynomial curve `γ : Edge5 → Polynomial K` with `∀ e, (γ e).eval 0 = x₃`, and ANY
per-face vanishing orders `r : Fin 5 → ℕ`: if `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` evaluated
along `γ ∘ edge5Of j` factor as `ε ^ (r j) * qA j (ε)` (`(qA j).eval 0 = α j ≠ 0`) and
`ε ^ (r j) * qB j (ε)` (`(qB j).eval 0 = β j`), then `z j := -β j / α j` satisfies the exact
upper-face cross-equation for `topA P x₁ x₂ x₃, topB P x₁ x₂ x₃` for EVERY pair `(i, k) : Fin 5`! -/
theorem crossPoly4_w3_curve_limit [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (x₀ x₁ x₂ x₃ : K) (γ : Edge5 → Polynomial K) (hγ0 : ∀ e : Edge5, (γ e).eval 0 = x₃)
    (r : Fin 5 → ℕ) (α β : Fin 5 → K) (hα : ∀ j, α j ≠ 0)
    (hA_exp : ∀ j : Fin 5, ∃ qA : Polynomial K, qA.eval 0 = α j ∧
      ∀ ε : K, eval (fun m ↦ (γ (edge5Of j m)).eval ε) (topA P x₀ x₁ x₂) =
        ε ^ (r j) * qA.eval ε)
    (hB_exp : ∀ j : Fin 5, ∃ qB : Polynomial K, qB.eval 0 = β j ∧
      ∀ ε : K, eval (fun m ↦ (γ (edge5Of j m)).eval ε) (topB P x₀ x₁ x₂) =
        ε ^ (r j) * qB.eval ε)
    (i k : Fin 5) :
    let z : Fin 5 → K := fun j ↦ -β j / α j
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  dsimp only
  set Q := polyFn P
  have hQ : MultiAffine4 Q := multiAffine4_polyFn hMA
  choose qA hqA0 hqA_ev using hA_exp
  choose qB hqB0 hqB_ev using hB_exp
  -- Per-face slot scaling: `X ^ (r (missCoord (insertNth f true v)))` on weight-3 slots, `1` elsewhere!
  let slotS (f : Fin 5) : Vertex 4 → Polynomial K := fun v ↦
    if Cube.weight (Fin.insertNth f true v) = 4 then
      Polynomial.X ^ (r (missCoord (Fin.insertNth f true v)))
    else 1
  let uNQ (c : Polynomial K) (f : Fin 5) (v : Vertex 4) : Polynomial K :=
    if hw : Cube.weight (Fin.insertNth f true v) < 4 then
      let w : InitialVertex 4 := ⟨Fin.insertNth f true v, hw⟩
      if Cube.weight w.1 = 0 then Polynomial.C x₀
      else if Cube.weight w.1 = 1 then Polynomial.C x₁
      else if Cube.weight w.1 = 2 then Polynomial.C x₂
      else γ (edge5OfW3 w)
    else if Cube.weight (Fin.insertNth f true v) = 4 then
      -qB (missCoord (Fin.insertNth f true v))
    else c
  let uDQ (c : Polynomial K) (f : Fin 5) (v : Vertex 4) : Polynomial K :=
    if Cube.weight (Fin.insertNth f true v) < 4 then 1
    else if Cube.weight (Fin.insertNth f true v) = 4 then
      qA (missCoord (Fin.insertNth f true v))
    else c
  let ubQ (f : Fin 5) : Polynomial K := homog4U' Q (uNQ 0 f) (uDQ 1 f)
  let uaQ (f : Fin 5) : Polynomial K := homog4U' Q (uNQ 1 f) (uDQ 0 f)
  let crossQ : Polynomial K := ubQ i * uaQ k - ubQ k * uaQ i
  have hlb_ev (j : Fin 5) (ε : K) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (lowerB4 Q j) = ε ^ (r j) * (qB j).eval ε := by
    rw [eval_lowerB4 hQ]
    have hprof : lower4 (w3CurveInit x₀ x₁ x₂ γ ε) j =
        topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V' j, topProfile_top4V]
      · exact lower4_w3CurveInit_of_ne_top x₀ x₁ x₂ γ ε j hv
    rw [hprof]
    change eval (topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) 0) P = _
    rw [← eval_topB, hqB_ev j ε]
  have hla_ev (j : Fin 5) (ε : K) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (lowerA4 Q j) = ε ^ (r j) * (qA j).eval ε := by
    rw [eval_lowerA4 hQ, slope4]
    have hprof (c : K) : Function.update (lower4 (w3CurveInit x₀ x₁ x₂ γ ε) j) top4V c =
        topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) c := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [topProfile_top4V]
      · rw [Function.update_of_ne hv, lower4_w3CurveInit_of_ne_top x₀ x₁ x₂ γ ε j hv]
        have hlt : Cube.weight v < 4 := by
          have := Cube.CountingCompletion.weight_le v
          have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
          omega
        unfold topProfile
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
    rw [hprof 1, hprof 0]
    change eval (topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) 1) P -
      eval (topProfile x₀ x₁ x₂ (fun m ↦ (γ (edge5Of j m)).eval ε) 0) P = _
    rw [eval_topProfile_eq hMA, eval_topProfile_eq hMA, one_mul, zero_mul, zero_add, add_sub_cancel_right]
    exact hqA_ev j ε
  have huN_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (f : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (upperN4 Q (C c) f v) =
        (slotS f v).eval ε * (uNQ cP f v).eval ε := by
    simp only [upperN4, slotS, uNQ]
    rcases weight_cases (Fin.insertNth f true v) with hw3 | hw4 | hw5
    · have hne4 : Cube.weight (Fin.insertNth f true v) ≠ 4 := by omega
      simp only [hw3, hne4, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, eval_X, w3CurveInit]
      split_ifs <;> simp only [Polynomial.eval_C]
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, map_neg, hlb_ev]
      ring
    · have hw5' : Cube.weight (Fin.insertNth f true v) = 5 := by
        rw [((insertNth_eq_top5_iff f true v).mp hw5).2]; exact weight_insertNth_true_top4V' f
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have huD_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (f : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (upperD4 Q (C c) f v) =
        (slotS f v).eval ε * (uDQ cP f v).eval ε := by
    simp only [upperD4, slotS, uDQ]
    rcases weight_cases (Fin.insertNth f true v) with hw3 | hw4 | hw5
    · have hne4 : Cube.weight (Fin.insertNth f true v) ≠ 4 := by omega
      simp [hw3, hne4]
    · simp only [hw4, lt_irrefl, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X, hla_ev]
    · have hw5' : Cube.weight (Fin.insertNth f true v) = 5 := by
        rw [((insertNth_eq_top5_iff f true v).mp hw5).2]; exact weight_insertNth_true_top4V' f
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (f : Fin 5) (ε : K) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (upperB4 Q f) =
        (∏ v : Vertex 4, (slotS f v).eval ε) * (ubQ f).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U', ← homog4_smul_slots' Q (fun v ↦ (slotS f v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) f ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) f ε v
  have hua_ev (f : Fin 5) (ε : K) :
      eval (w3CurveInit x₀ x₁ x₂ γ ε) (upperA4 Q f) =
        (∏ v : Vertex 4, (slotS f v).eval ε) * (uaQ f).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U', ← homog4_smul_slots' Q (fun v ↦ (slotS f v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) f ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) f ε v
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (w3CurveInit x₀ x₁ x₂ γ ε) (crossPoly4 Q i k) = 0 := by
      rw [hcross i k, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_ev, hua_ev] at hc0
    set Si := ∏ v : Vertex 4, (slotS i v).eval ε
    set Sk := ∏ v : Vertex 4, (slotS k v).eval ε
    have hSne (f : Fin 5) : (∏ v : Vertex 4, (slotS f v).eval ε) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
        dsimp only [slotS]; split_ifs
        · simp [pow_ne_zero _ hε]
        · simp
    have hfac : Si * Sk * crossQ.eval ε = 0 := by
      simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination hc0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hSne i) (hSne k))
  have hcrossQ0 : crossQ = 0 := by
    by_contra hne
    have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hsub : ({0}ᶜ : Set K) ⊆ (crossQ.roots.toFinset : Set K) := fun ε hε ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hcrossQ_nz ε hε
    exact hinf ((crossQ.roots.toFinset.finite_toSet).subset hsub)
  let z : Fin 5 → K := fun j ↦ -β j / α j
  have hscale_ne (f : Fin 5) : (∏ v : Vertex 4, (uDQ 1 f v).eval 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      simp only [uDQ]; split_ifs with h1 h2
      · simp
      · rw [hqA0]; exact hα _
      · simp
  have hmatch0 (f : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
      (uNQ 0 f v).eval 0 =
        (uDQ 1 f v).eval 0 * topProfile x₁ x₂ x₃ (fun m ↦ z (f.succAbove m)) 0 v := by
    simp only [uNQ, uDQ]
    rcases weight_cases (Fin.insertNth f true v) with hw3 | hw4 | hw5
    · have hv_w := weight_insertNth_true_eq_succ' f v
      simp only [hw3, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul]
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
      rcases hcases with h | h | h
      · simp [hv_w, h, topProfile]
      · simp [hv_w, h, topProfile]
      · simp [hv_w, h, topProfile, hγ0]
    · have hv3 : Cube.weight v = 3 := (weight_insertNth_true_eq_four_iff' f v).mp hw4
      have hmiss : missCoord (Fin.insertNth f true v) = f.succAbove (lagW3Idx v) := by
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        conv_lhs => rw [hv_eq]
        exact missCoord_insertNth_true_lagW3' f (lagW3Idx v)
      simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_neg, hqB0, hqA0, hmiss]
      have htop : topProfile x₁ x₂ x₃ (fun m ↦ z (f.succAbove m)) 0 v =
          z (f.succAbove (lagW3Idx v)) := by simp [topProfile, hv3]
      rw [htop]
      have hαne := hα (f.succAbove (lagW3Idx v))
      dsimp only [z]
      exact (mul_div_cancel₀ _ hαne).symm
    · exact absurd ((insertNth_eq_top5_iff f true v).mp hw5).2 hv
  have hubQ0 (f : Fin 5) :
      (ubQ f).eval 0 = (∏ v : Vertex 4, (uDQ 1 f v).eval 0) *
        eval (fun m ↦ z (f.succAbove m)) (topB P x₁ x₂ x₃) := by
    rw [eval_homog4U', eval_topB]
    exact homog4_scaled hQ (n := fun v ↦ (uNQ 0 f v).eval 0) (d := fun v ↦ (uDQ 1 f v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (f.succAbove m)) 0) (fun v ↦ by
        by_cases hv : v = top4V
        · subst hv; simp [uNQ, uDQ, weight_insertNth_true_top4V' f, topProfile_top4V]
        · exact hmatch0 f v hv)
  have huaQ0 (f : Fin 5) :
      (uaQ f).eval 0 = (∏ v : Vertex 4, (uDQ 1 f v).eval 0) *
        eval (fun m ↦ z (f.succAbove m)) (topA P x₁ x₂ x₃) := by
    rw [eval_homog4U']
    have hsplit : homog4 Q (fun v ↦ (uNQ 1 f v).eval 0) (fun v ↦ (uDQ 0 f v).eval 0) =
        homog4 Q (Function.update (fun v ↦ (uNQ 0 f v).eval 0) top4V 1) (fun v ↦ (uDQ 1 f v).eval 0) -
        (ubQ f).eval 0 := by
      rw [eval_homog4U']
      unfold homog4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← mul_sub]; apply congrArg (algebraMap K K (Q (boolVec4 S)) * ·)
      have hne_top_N (v : Vertex 4) (hv : v ≠ top4V) : (uNQ 1 f v).eval 0 = (uNQ 0 f v).eval 0 := by
        simp only [uNQ]
        rcases weight_cases (Fin.insertNth f true v) with hw3 | hw4 | hw5
        · simp [hw3]
        · simp [hw4]
        · exact absurd ((insertNth_eq_top5_iff f true v).mp hw5).2 hv
      have hne_top_D (v : Vertex 4) (hv : v ≠ top4V) : (uDQ 0 f v).eval 0 = (uDQ 1 f v).eval 0 := by
        simp only [uDQ]
        rcases weight_cases (Fin.insertNth f true v) with hw3 | hw4 | hw5
        · simp [hw3]
        · simp [hw4]
        · exact absurd ((insertNth_eq_top5_iff f true v).mp hw5).2 hv
      have hN1T : (uNQ 1 f top4V).eval 0 = 1 := by simp [uNQ, weight_insertNth_true_top4V' f]
      have hN0T : (uNQ 0 f top4V).eval 0 = 0 := by simp [uNQ, weight_insertNth_true_top4V' f]
      have hD0T : (uDQ 0 f top4V).eval 0 = 0 := by simp [uDQ, weight_insertNth_true_top4V' f]
      have hD1T : (uDQ 1 f top4V).eval 0 = 1 := by simp [uDQ, weight_insertNth_true_top4V' f]
      by_cases hT : top4V ∈ S
      · have hS1 : (∏ v ∈ S, (uNQ 1 f v).eval 0) = ∏ v ∈ S, Function.update (fun v ↦ (uNQ 0 f v).eval 0) top4V 1 v :=
          Finset.prod_congr rfl fun v _ ↦ by
            by_cases hv : v = top4V
            · subst hv; simp [hN1T]
            · simp [hv, hne_top_N v hv]
        have hS0 : (∏ v ∈ S, (uNQ 0 f v).eval 0) = 0 := Finset.prod_eq_zero hT hN0T
        have hC : (∏ v ∈ Sᶜ, ((uDQ 0 f v).eval 0 - (uNQ 1 f v).eval 0)) =
            ∏ v ∈ Sᶜ, ((uDQ 1 f v).eval 0 - Function.update (fun v ↦ (uNQ 0 f v).eval 0) top4V 1 v) :=
          Finset.prod_congr rfl fun v hv ↦ by
            have hne : v ≠ top4V := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hT)
            simp [hne, hne_top_N v hne, hne_top_D v hne]
        rw [hS1, hS0, hC, zero_mul, sub_zero]
      · have hTc : top4V ∈ Sᶜ := Finset.mem_compl.mpr hT
        have hS1 : (∏ v ∈ S, (uNQ 1 f v).eval 0) = ∏ v ∈ S, (uNQ 0 f v).eval 0 :=
          Finset.prod_congr rfl fun v hv ↦ hne_top_N v (fun h ↦ hT (h ▸ hv))
        have hC1 : (∏ v ∈ Sᶜ, ((uDQ 1 f v).eval 0 - Function.update (fun v ↦ (uNQ 0 f v).eval 0) top4V 1 v)) = 0 :=
          Finset.prod_eq_zero hTc (by simp [hD1T])
        have hC_lhs : (∏ v ∈ Sᶜ, ((uDQ 0 f v).eval 0 - (uNQ 1 f v).eval 0)) =
            -(∏ v ∈ Sᶜ, ((uDQ 1 f v).eval 0 - (uNQ 0 f v).eval 0)) := by
          rw [← Finset.mul_prod_erase Sᶜ _ hTc, ← Finset.mul_prod_erase Sᶜ _ hTc,
            hD0T, hN1T, hD1T, hN0T]
          have hrest : (∏ v ∈ Sᶜ.erase top4V, ((uDQ 0 f v).eval 0 - (uNQ 1 f v).eval 0)) =
              ∏ v ∈ Sᶜ.erase top4V, ((uDQ 1 f v).eval 0 - (uNQ 0 f v).eval 0) :=
            Finset.prod_congr rfl fun v hv ↦ by
              have hne := (Finset.mem_erase.mp hv).1
              rw [hne_top_D v hne, hne_top_N v hne]
          rw [hrest]; ring
        rw [hS1, hC1, mul_zero, zero_sub, hC_lhs, mul_neg]
    rw [hsplit, hubQ0 f]
    have hsc1 := homog4_scaled hQ
      (n := Function.update (fun v ↦ (uNQ 0 f v).eval 0) top4V 1)
      (d := fun v ↦ (uDQ 1 f v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (f.succAbove m)) 1) (fun v ↦ by
        by_cases hv : v = top4V
        · subst hv; simp [uDQ, weight_insertNth_true_top4V' f, topProfile_top4V]
        · rw [Function.update_of_ne hv, hmatch0 f v hv]
          apply congrArg (_ * ·); unfold topProfile
          have hlt : Cube.weight v < 4 := by
            have := Cube.CountingCompletion.weight_le v
            have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
            omega
          have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
          rcases hcases with h | h | h | h <;> simp [h])
    rw [hsc1]
    change (∏ v, (uDQ 1 f v).eval 0) * eval (topProfile x₁ x₂ x₃ (fun m ↦ z (f.succAbove m)) 1) P -
      (∏ v, (uDQ 1 f v).eval 0) * eval (fun m ↦ z (f.succAbove m)) (topB P x₁ x₂ x₃) = _
    rw [eval_topProfile_eq hMA, one_mul]; ring
  have hev0 := congrArg (Polynomial.eval 0) hcrossQ0
  simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hubQ0, huaQ0] at hev0
  have hfac : ((∏ v : Vertex 4, (uDQ 1 i v).eval 0) * (∏ v : Vertex 4, (uDQ 1 k v).eval 0)) *
      (eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) -
       eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃)) = 0 := by
    linear_combination hev0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne i) (hscale_ne k)))

private theorem exists_compl_pair_fin4 (p q : Fin 4) (hpq : p ≠ q) :
    ∃ r s : Fin 4, r ≠ s ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧
      ∀ m : Fin 4, m = p ∨ m = q ∨ m = r ∨ m = s := by
  revert p q hpq; decide

/-- **1D Lemma**: If two multiaffine polynomials `A, B : MvPolynomial (Fin 4) K` both vanish on the
diagonal `y = (t,t,t,t)` AND both vanish on `{y_p = 0}` and `{y_q = 0}` for two distinct `p ≠ q`,
then `B ∥ A` (the subspace is 1-dimensional, spanned by `X p * X q * (X r - X s)`)! -/
theorem proportional_of_two_coord_vanish [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    {p q : Fin 4} (hpq : p ≠ q)
    (hAp : ∀ y : Fin 4 → K, y p = 0 → eval y A = 0)
    (hBp : ∀ y : Fin 4 → K, y p = 0 → eval y B = 0)
    (hAq : ∀ y : Fin 4 → K, y q = 0 → eval y A = 0)
    (hBq : ∀ y : Fin 4 → K, y q = 0 → eval y B = 0) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  obtain ⟨r, s, hrs, hrp, hrq, hsp, hsq, hall⟩ := exists_compl_pair_fin4 p q hpq
  have hform (F : MvPolynomial (Fin 4) K) (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
      (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
      (hFp : ∀ y : Fin 4 → K, y p = 0 → eval y F = 0)
      (hFq : ∀ y : Fin 4 → K, y q = 0 → eval y F = 0) :
      ∃ c : K, F = C c * (X p * X q * (X r - X s)) := by
    have hcoeff0 (S : Finset (Fin 4)) (hnot : p ∉ S ∨ q ∉ S) : F.coeff (sqExp4 S) = 0 := by
      revert S hnot; intro S
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | _ n ih =>
        intro hnot
        let indS : Fin 4 → K := fun m ↦ if m ∈ S then 1 else 0
        have hev0 : eval indS F = 0 := by
          rcases hnot with hp | hq
          · exact hFp indS (by simp [indS, hp])
          · exact hFq indS (by simp [indS, hq])
        rw [eq_sum_sqExp4_of_multiaffine hMA, map_sum] at hev0
        have heval_term (T : Finset (Fin 4)) :
            eval indS (C (F.coeff (sqExp4 T)) * ∏ m ∈ T, X m) =
              if T ⊆ S then F.coeff (sqExp4 T) else 0 := by
          simp only [map_mul, eval_C, map_prod, eval_X]
          by_cases hTS : T ⊆ S
          · rw [ite_eq_left hTS, Finset.prod_eq_one (fun m hm ↦ by simp [indS, hTS hm]), mul_one]
          · rw [ite_eq_right hTS]
            obtain ⟨m, hmT, hmS⟩ := Finset.not_subset.mp hTS
            rw [Finset.prod_eq_zero hmT (by simp [indS, hmS]), mul_zero]
        simp_rw [heval_term] at hev0
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S), ite_eq_left Finset.Subset.rfl] at hev0
        have hrest0 : ∑ T ∈ Finset.univ.erase S, (if T ⊆ S then F.coeff (sqExp4 T) else 0) = 0 := by
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          split_ifs with hTS
          · have hss : T ⊂ S := lt_of_le_of_ne hTS (Finset.mem_erase.mp hT).1
            have hlt : T.card < n := hcard ▸ Finset.card_lt_card hss
            have hnotT : p ∉ T ∨ q ∉ T := by
              rcases hnot with hp | hq
              · exact Or.inl (fun h ↦ hp (hTS h))
              · exact Or.inr (fun h ↦ hq (hTS h))
            exact ih T.card hlt T rfl hnotT
          · rfl
        rw [hrest0, add_zero] at hev0
        exact hev0
    let c0 := F.coeff (sqExp4 {p, q})
    let cr := F.coeff (sqExp4 {p, q, r})
    let cs := F.coeff (sqExp4 {p, q, s})
    let crs := F.coeff (sqExp4 {p, q, r, s})
    have hF_eq : F = C c0 * (X p * X q) + C cr * (X p * X q * X r) +
        C cs * (X p * X q * X s) + C crs * (X p * X q * X r * X s) := by
      rw [eq_sum_sqExp4_of_multiaffine hMA]
      let four : Finset (Finset (Fin 4)) := {{p, q}, {p, q, r}, {p, q, s}, {p, q, r, s}}
      have hsub_zero : ∀ T ∈ Finset.univ, T ∉ four →
          C (F.coeff (sqExp4 T)) * ∏ m ∈ T, (X m : MvPolynomial (Fin 4) K) = 0 := by
        intro T _ hT
        have hnot : p ∉ T ∨ q ∉ T := by
          by_contra hall_pq; push Not at hall_pq; obtain ⟨hpT, hqT⟩ := hall_pq
          apply hT
          simp only [four, Finset.mem_insert, Finset.mem_singleton]
          by_cases hrT : r ∈ T <;> by_cases hsT : s ∈ T
          · right; right; right; ext m; rcases hall m with rfl | rfl | rfl | rfl <;>
              simp [hpT, hqT, hrT, hsT]
          · right; left; ext m; rcases hall m with rfl | rfl | rfl | rfl <;>
              simp [hpT, hqT, hrT, hsT, hsp, hsq, hrs.symm]
          · right; right; left; ext m; rcases hall m with rfl | rfl | rfl | rfl <;>
              simp [hpT, hqT, hrT, hsT, hrp, hrq, hrs]
          · left; ext m; rcases hall m with rfl | rfl | rfl | rfl <;>
              simp [hpT, hqT, hrT, hsT, hrp, hrq, hsp, hsq]
        rw [hcoeff0 T hnot, map_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ four) hsub_zero]
      have hne1 : ({p, q} : Finset (Fin 4)) ∉ ({({p, q, r} : Finset (Fin 4)), {p, q, s}, {p, q, r, s}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have : r ∈ ({p, q} : Finset (Fin 4)) := h ▸ by simp
          simp [hrp, hrq] at this
        · have : s ∈ ({p, q} : Finset (Fin 4)) := h ▸ by simp
          simp [hsp, hsq] at this
        · have : r ∈ ({p, q} : Finset (Fin 4)) := h ▸ by simp
          simp [hrp, hrq] at this
      have hne2 : ({p, q, r} : Finset (Fin 4)) ∉ ({({p, q, s} : Finset (Fin 4)), {p, q, r, s}} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have : s ∈ ({p, q, r} : Finset (Fin 4)) := h ▸ by simp
          simp [hsp, hsq, hrs.symm] at this
        · have : s ∈ ({p, q, r} : Finset (Fin 4)) := h ▸ by simp
          simp [hsp, hsq, hrs.symm] at this
      have hne3 : ({p, q, s} : Finset (Fin 4)) ≠ ({p, q, r, s} : Finset (Fin 4)) := fun h ↦ by
        have : r ∈ ({p, q, s} : Finset (Fin 4)) := h ▸ by simp
        simp [hrp, hrq, hrs] at this
      simp only [four, Finset.sum_insert hne1, Finset.sum_insert hne2,
        Finset.sum_pair hne3]
      have hp1 : (∏ m ∈ ({p, q} : Finset (Fin 4)), (X m : MvPolynomial (Fin 4) K)) = X p * X q := by
        rw [Finset.prod_pair hpq]
      have hp2 : (∏ m ∈ ({p, q, r} : Finset (Fin 4)), (X m : MvPolynomial (Fin 4) K)) = X p * X q * X r := by
        rw [Finset.prod_insert (by simp [hpq, hrp.symm]), Finset.prod_pair (Ne.symm hrq)]; ring
      have hp3 : (∏ m ∈ ({p, q, s} : Finset (Fin 4)), (X m : MvPolynomial (Fin 4) K)) = X p * X q * X s := by
        rw [Finset.prod_insert (by simp [hpq, hsp.symm]), Finset.prod_pair (Ne.symm hsq)]; ring
      have hp4 : (∏ m ∈ ({p, q, r, s} : Finset (Fin 4)), (X m : MvPolynomial (Fin 4) K)) = X p * X q * X r * X s := by
        rw [Finset.prod_insert (by simp [hpq, hrp.symm, hsp.symm]),
          Finset.prod_insert (by simp [hrq.symm, hsq.symm]), Finset.prod_pair hrs]; ring
      rw [hp1, hp2, hp3, hp4]; ring
    have hpoly0 : Polynomial.C c0 * Polynomial.X ^ 2 + Polynomial.C (cr + cs) * Polynomial.X ^ 3 +
        Polynomial.C crs * Polynomial.X ^ 4 = (0 : Polynomial K) := by
      apply Polynomial.funext; intro t
      have ht := hdiag t
      rw [hF_eq] at ht
      simp only [map_add, map_mul, eval_C, eval_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at ht ⊢
      linear_combination ht
    have hc0 : c0 = 0 := by
      have h := congrArg (fun f : Polynomial K ↦ f.coeff 2) hpoly0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
        ↓reduceIte, show ¬(2 = 3) by decide, show ¬(2 = 4) by decide, add_zero] at h
      exact h
    have hcrs : crs = 0 := by
      have h := congrArg (fun f : Polynomial K ↦ f.coeff 4) hpoly0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
        ↓reduceIte, show ¬(4 = 2) by decide, show ¬(4 = 3) by decide, zero_add] at h
      exact h
    have hcs : cs = -cr := by
      have h := congrArg (fun f : Polynomial K ↦ f.coeff 3) hpoly0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
        ↓reduceIte, show ¬(3 = 2) by decide, show ¬(3 = 4) by decide, zero_add, add_zero] at h
      linear_combination h
    refine ⟨cr, ?_⟩
    rw [hF_eq, hc0, hcrs, hcs, map_zero, zero_mul, zero_add, zero_mul, add_zero, map_neg]
    ring
  obtain ⟨cA, hA⟩ := hform A hMA_A hdiagA hAp hAq
  obtain ⟨cB, hB⟩ := hform B hMA_B hdiagB hBp hBq
  intro y w
  rw [hA, hB]
  simp only [map_mul, map_sub, eval_C, eval_X]
  ring

/-- **Zero-Slot Proportionality for `j₀ = 0`**: If `A, B` satisfy the `j₀ = 0` (`z_0 = 0`)
cross-equation for all `(z_1, z_2, z_3, z_4) ∈ (K \ {0})⁴`, AND NOT `(A|_{y_0=0} ≡ 0 ∧ B|_{y_0=0} ≡ 0)`,
then `∀ y w, eval y B * eval w A = eval w B * eval y A`! -/
theorem proportional_of_zero_slot0 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hcross : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hnot0 : (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y B ≠ 0)) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  have hmain : ∀ {A' B' : MvPolynomial (Fin 4) K},
      (∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) B' * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A' =
          eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B' * eval (fun m ↦ z (i.succAbove m)) A') →
      (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y A' ≠ 0) →
      ∀ y w : Fin 4 → K, eval y B' * eval w A' = eval w B' * eval y A' := by
    intro A' B' hc ⟨y0, hy0_0, hy0A⟩
    -- Define the 3-variable slices `A0, B0` setting `X 0 ↦ 0`:
    let sub0 : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 0, X 1, X 2]
    let A0 : MvPolynomial (Fin 3) K := aeval sub0 A'
    let B0 : MvPolynomial (Fin 3) K := aeval sub0 B'
    have hA0_eval (u : Fin 3 → K) : eval u A0 = eval ![0, u 0, u 1, u 2] A' := by
      rw [show A0 = aeval sub0 A' from rfl, eval_aeval_eq]
      congr 2; funext m; fin_cases m <;> simp [sub0]
    have hB0_eval (u : Fin 3 → K) : eval u B0 = eval ![0, u 0, u 1, u 2] B' := by
      rw [show B0 = aeval sub0 B' from rfl, eval_aeval_eq]
      congr 2; funext m; fin_cases m <;> simp [sub0]
    have hA0_ne : A0 ≠ 0 := by
      intro h0
      have hev := congrArg (eval ![y0 1, y0 2, y0 3]) h0
      rw [map_zero, hA0_eval] at hev
      have hy0_eq : (![0, (![y0 1, y0 2, y0 3] : Fin 3 → K) 0, (![y0 1, y0 2, y0 3] : Fin 3 → K) 1,
          (![y0 1, y0 2, y0 3] : Fin 3 → K) 2] : Fin 4 → K) = y0 := by
        funext m; fin_cases m <;> simp [hy0_0]
      rw [hy0_eq] at hev; exact hy0A hev
    have hA'_ne : A' ≠ 0 := fun h0 ↦ hy0A (by simp [h0])
    -- Lift the 4 face cross-equations `i ∈ {1, 2, 3, 4}` from `(K \ {0})⁴` to all of `K⁴`:
    have hstep_i (i : Fin 5) (hi : i ≠ 0) (v : Fin 4 → K) :
        let z : Fin 5 → K := ![0, v 0, v 1, v 2, v 3]
        eval (fun m ↦ z (i.succAbove m)) B' * eval v A' =
          eval v B' * eval (fun m ↦ z (i.succAbove m)) A' := by
      dsimp only
      let f : Fin 4 → MvPolynomial (Fin 4) K := fun m ↦
        if h0 : i.succAbove m = 0 then 0 else X ((i.succAbove m).pred h0)
      let P_i : MvPolynomial (Fin 4) K := aeval f B' * A' - B' * aeval f A'
      have hP0 : P_i = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := ∏ m : Fin 4, X m) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ X_ne_zero m) fun w hw ↦ ?_
        simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hw
        let z : Fin 5 → K := ![0, w 0, w 1, w 2, w 3]
        have hz0 : z 0 = 0 := rfl
        have hznz : ∀ j ≠ 0, z j ≠ 0 := fun j hj ↦ by
          fin_cases j
          · exact absurd rfl hj
          · exact hw 0 (Finset.mem_univ _)
          · exact hw 1 (Finset.mem_univ _)
          · exact hw 2 (Finset.mem_univ _)
          · exact hw 3 (Finset.mem_univ _)
        have hc_i := hc z hz0 hznz i
        have h0s : (fun m ↦ z ((0 : Fin 5).succAbove m)) = w := by
          funext m; fin_cases m <;> rfl
        have hpred : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
            (if h0 : j.succAbove m = 0 then (0 : K) else u ((j.succAbove m).pred h0)) =
              (![0, u 0, u 1, u 2, u 3] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
          fin_cases j <;> fin_cases m <;> rfl
        have hfev (Q : MvPolynomial (Fin 4) K) : eval w (aeval f Q) = eval (fun m ↦ z (i.succAbove m)) Q := by
          rw [eval_aeval_eq]; congr 2; funext m
          dsimp only [f]; split_ifs with h0
          · simp [h0, z]
          · simp only [eval_X]
            have hp := hpred i m w
            rw [dite_eq_right h0] at hp
            exact hp
        simp only [P_i, map_sub, map_mul, hfev]
        rw [h0s] at hc_i; exact sub_eq_zero.mpr hc_i
      have hev := congrArg (eval v) hP0
      have hpred : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
          (if h0 : j.succAbove m = 0 then (0 : K) else u ((j.succAbove m).pred h0)) =
            (![0, u 0, u 1, u 2, u 3] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
        fin_cases j <;> fin_cases m <;> rfl
      have hfev (Q : MvPolynomial (Fin 4) K) : eval v (aeval f Q) =
          eval (fun m ↦ (![0, v 0, v 1, v 2, v 3] : Fin 5 → K) (i.succAbove m)) Q := by
        rw [eval_aeval_eq]; congr 2; funext m
        dsimp only [f]; split_ifs with h0
        · simp [h0]
        · simp only [eval_X]
          have hp := hpred i m v
          rw [dite_eq_right h0] at hp
          exact hp
      simp only [P_i, map_sub, map_mul, map_zero, hfev] at hev
      exact sub_eq_zero.mp hev
    have h1 (a b c d : K) : eval ![b, c, d] B0 * eval ![a, b, c, d] A' =
        eval ![a, b, c, d] B' * eval ![b, c, d] A0 := by
      have h := hstep_i 1 (by decide) ![a, b, c, d]
      rw [hB0_eval, hA0_eval]
      have hf : (![0, b, c, d] : Fin 4 → K) =
          (fun m ↦ (![0, a, b, c, d] : Fin 5 → K) ((1 : Fin 5).succAbove m)) := by
        funext m; fin_cases m <;> rfl
      simpa [hf] using h
    have h2 (a b c d : K) : eval ![a, c, d] B0 * eval ![a, b, c, d] A' =
        eval ![a, b, c, d] B' * eval ![a, c, d] A0 := by
      have h := hstep_i 2 (by decide) ![a, b, c, d]
      rw [hB0_eval, hA0_eval]
      have hf : (![0, a, c, d] : Fin 4 → K) =
          (fun m ↦ (![0, a, b, c, d] : Fin 5 → K) ((2 : Fin 5).succAbove m)) := by
        funext m; fin_cases m <;> rfl
      simpa [hf] using h
    have h3 (a b c d : K) : eval ![a, b, d] B0 * eval ![a, b, c, d] A' =
        eval ![a, b, c, d] B' * eval ![a, b, d] A0 := by
      have h := hstep_i 3 (by decide) ![a, b, c, d]
      rw [hB0_eval, hA0_eval]
      have hf : (![0, a, b, d] : Fin 4 → K) =
          (fun m ↦ (![0, a, b, c, d] : Fin 5 → K) ((3 : Fin 5).succAbove m)) := by
        funext m; fin_cases m <;> rfl
      simpa [hf] using h
    have h4 (a b c d : K) : eval ![a, b, c] B0 * eval ![a, b, c, d] A' =
        eval ![a, b, c, d] B' * eval ![a, b, c] A0 := by
      have h := hstep_i 4 (by decide) ![a, b, c, d]
      rw [hB0_eval, hA0_eval]
      have hf : (![0, a, b, c] : Fin 4 → K) =
          (fun m ↦ (![0, a, b, c, d] : Fin 5 → K) ((4 : Fin 5).succAbove m)) := by
        funext m; fin_cases m <;> rfl
      simpa [hf] using h
    -- Eliminate `A', B'` between consecutive faces on the nonempty Zariski-open locus `A' ≠ 0`:
    have helim (f1 f2 : Fin 3 → Fin 4)
        (hf : ∀ v : Fin 4 → K,
          eval (v ∘ f1) B0 * eval v A' = eval v B' * eval (v ∘ f1) A0 ∧
          eval (v ∘ f2) B0 * eval v A' = eval v B' * eval (v ∘ f2) A0) :
        ∀ v : Fin 4 → K, eval (v ∘ f1) B0 * eval (v ∘ f2) A0 = eval (v ∘ f2) B0 * eval (v ∘ f1) A0 := by
      let D : MvPolynomial (Fin 4) K := rename f1 B0 * rename f2 A0 - rename f2 B0 * rename f1 A0
      have hD0 : D = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA'_ne fun v hv ↦ ?_
        obtain ⟨e1, e2⟩ := hf v
        have hprod : eval v A' * (eval (v ∘ f1) B0 * eval (v ∘ f2) A0 -
            eval (v ∘ f2) B0 * eval (v ∘ f1) A0) = 0 := by
          linear_combination eval (v ∘ f2) A0 * e1 - eval (v ∘ f1) A0 * e2
        have hres := (mul_eq_zero.mp hprod).resolve_left hv
        simpa only [D, map_sub, map_mul, eval_rename] using hres
      intro v
      have hev := congrArg (eval v) hD0
      simp only [D, map_sub, map_mul, eval_rename, map_zero] at hev
      exact sub_eq_zero.mp hev
    have hc0 (a b c d : K) : eval ![b, c, d] B0 * eval ![a, c, d] A0 =
        eval ![a, c, d] B0 * eval ![b, c, d] A0 := by
      have h := helim ![1, 2, 3] ![0, 2, 3] (fun v ↦ by
        have h1' := h1 (v 0) (v 1) (v 2) (v 3)
        have h2' := h2 (v 0) (v 1) (v 2) (v 3)
        have hv : ![v 0, v 1, v 2, v 3] = v := by funext m; fin_cases m <;> rfl
        have hvf1 : (v ∘ ![1, 2, 3]) = ![v 1, v 2, v 3] := by funext m; fin_cases m <;> rfl
        have hvf2 : (v ∘ ![0, 2, 3]) = ![v 0, v 2, v 3] := by funext m; fin_cases m <;> rfl
        rw [hv] at h1' h2'; rw [hvf1, hvf2]; exact ⟨h1', h2'⟩) ![a, b, c, d]
      have hf1 : ((![a, b, c, d] : Fin 4 → K) ∘ ![1, 2, 3]) = ![b, c, d] := by funext m; fin_cases m <;> rfl
      have hf2 : ((![a, b, c, d] : Fin 4 → K) ∘ ![0, 2, 3]) = ![a, c, d] := by funext m; fin_cases m <;> rfl
      rwa [hf1, hf2] at h
    have hc1 (a b c d : K) : eval ![a, c, d] B0 * eval ![a, b, d] A0 =
        eval ![a, b, d] B0 * eval ![a, c, d] A0 := by
      have h := helim ![0, 2, 3] ![0, 1, 3] (fun v ↦ by
        have h2' := h2 (v 0) (v 1) (v 2) (v 3)
        have h3' := h3 (v 0) (v 1) (v 2) (v 3)
        have hv : ![v 0, v 1, v 2, v 3] = v := by funext m; fin_cases m <;> rfl
        have hvf1 : (v ∘ ![0, 2, 3]) = ![v 0, v 2, v 3] := by funext m; fin_cases m <;> rfl
        have hvf2 : (v ∘ ![0, 1, 3]) = ![v 0, v 1, v 3] := by funext m; fin_cases m <;> rfl
        rw [hv] at h2' h3'; rw [hvf1, hvf2]; exact ⟨h2', h3'⟩) ![a, b, c, d]
      have hf1 : ((![a, b, c, d] : Fin 4 → K) ∘ ![0, 2, 3]) = ![a, c, d] := by funext m; fin_cases m <;> rfl
      have hf2 : ((![a, b, c, d] : Fin 4 → K) ∘ ![0, 1, 3]) = ![a, b, d] := by funext m; fin_cases m <;> rfl
      rwa [hf1, hf2] at h
    have hc2 (a b c d : K) : eval ![a, b, d] B0 * eval ![a, b, c] A0 =
        eval ![a, b, c] B0 * eval ![a, b, d] A0 := by
      have h := helim ![0, 1, 3] ![0, 1, 2] (fun v ↦ by
        have h3' := h3 (v 0) (v 1) (v 2) (v 3)
        have h4' := h4 (v 0) (v 1) (v 2) (v 3)
        have hv : ![v 0, v 1, v 2, v 3] = v := by funext m; fin_cases m <;> rfl
        have hvf1 : (v ∘ ![0, 1, 3]) = ![v 0, v 1, v 3] := by funext m; fin_cases m <;> rfl
        have hvf2 : (v ∘ ![0, 1, 2]) = ![v 0, v 1, v 2] := by funext m; fin_cases m <;> rfl
        rw [hv] at h3' h4'; rw [hvf1, hvf2]; exact ⟨h3', h4'⟩) ![a, b, c, d]
      have hf1 : ((![a, b, c, d] : Fin 4 → K) ∘ ![0, 1, 3]) = ![a, b, d] := by funext m; fin_cases m <;> rfl
      have hf2 : ((![a, b, c, d] : Fin 4 → K) ∘ ![0, 1, 2]) = ![a, b, c] := by funext m; fin_cases m <;> rfl
      rwa [hf1, hf2] at h
    -- Chain the 3 coordinate steps on `Fin 3 ⊕ Fin 3` to get `B0 ∥ A0` globally!
    have hB0_prop : ∀ u v : Fin 3 → K, eval u B0 * eval v A0 = eval v B0 * eval u A0 := by
      let g1 : Fin 3 → Fin 3 ⊕ Fin 3 := ![Sum.inr 0, Sum.inl 1, Sum.inl 2]
      let g2 : Fin 3 → Fin 3 ⊕ Fin 3 := ![Sum.inr 0, Sum.inr 1, Sum.inl 2]
      let guard : MvPolynomial (Fin 3 ⊕ Fin 3) K := rename g1 A0 * rename g2 A0
      have hren_ne (f : Fin 3 → Fin 3 ⊕ Fin 3) (hf : Function.Injective f) : rename f A0 ≠ 0 := fun h0 ↦
        hA0_ne (MvPolynomial.rename_injective f hf (by simpa using h0))
      have hguard_ne : guard ≠ 0 :=
        mul_ne_zero (hren_ne g1 (by intro a b h; revert a b h; decide))
          (hren_ne g2 (by intro a b h; revert a b h; decide))
      let diff : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
        rename Sum.inl B0 * rename Sum.inr A0 - rename Sum.inr B0 * rename Sum.inl A0
      have hdiff0 : diff = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun p hp ↦ ?_
        let u : Fin 3 → K := fun m ↦ p (Sum.inl m)
        let v : Fin 3 → K := fun m ↦ p (Sum.inr m)
        let u1 : Fin 3 → K := ![v 0, u 1, u 2]
        let u2 : Fin 3 → K := ![v 0, v 1, u 2]
        have hs1 : eval p (rename g1 A0) = eval u1 A0 := by
          rw [eval_rename]; congr 2; funext m; fin_cases m <;> rfl
        have hs2 : eval p (rename g2 A0) = eval u2 A0 := by
          rw [eval_rename]; congr 2; funext m; fin_cases m <;> rfl
        simp only [guard, map_mul, hs1, hs2] at hp
        have hA1 : eval u1 A0 ≠ 0 := left_ne_zero_of_mul hp
        have hA2 : eval u2 A0 ≠ 0 := right_ne_zero_of_mul hp
        have hu_eq : ![u 0, u 1, u 2] = u := by funext m; fin_cases m <;> rfl
        have hv_eq : ![v 0, v 1, v 2] = v := by funext m; fin_cases m <;> rfl
        have e1 := hc0 (v 0) (u 0) (u 1) (u 2); rw [hu_eq] at e1
        have e2 := hc1 (v 0) (v 1) (u 1) (u 2)
        have e3 := hc2 (v 0) (v 1) (v 2) (u 2); rw [hv_eq] at e3
        have hprod : (eval u1 A0 * eval u2 A0) * (eval u B0 * eval v A0 - eval v B0 * eval u A0) = 0 := by
          linear_combination eval u2 A0 * eval v A0 * e1 + eval u A0 * eval v A0 * e2 +
            eval u A0 * eval u1 A0 * e3
        have hres := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hA1 hA2)
        change eval (p ∘ Sum.inl) B0 * eval (p ∘ Sum.inr) A0 -
          eval (p ∘ Sum.inr) B0 * eval (p ∘ Sum.inl) A0 = 0 at hres
        simpa only [diff, map_sub, map_mul, eval_rename] using hres
      intro u v
      have hev := congrArg (eval (Sum.elim u v)) hdiff0
      simp only [diff, map_sub, map_mul, eval_rename, map_zero] at hev
      exact sub_eq_zero.mp hev
    -- Fix `u0 = ![y0 1, y0 2, y0 3]` where `eval u0 A0 ≠ 0`, get `c` with `B0 = c * A0`, hence `B' = c * A'`!
    let u0 : Fin 3 → K := ![y0 1, y0 2, y0 3]
    have hu0A : eval u0 A0 ≠ 0 := by
      rw [hA0_eval]
      have hy0_eq : (![0, u0 0, u0 1, u0 2] : Fin 4 → K) = y0 := by
        funext m; fin_cases m <;> simp [u0, hy0_0]
      rwa [hy0_eq]
    let c : K := eval u0 B0 / eval u0 A0
    have hB0_eq (u : Fin 3 → K) : eval u B0 = c * eval u A0 := by
      have h := hB0_prop u u0
      dsimp only [c]; field_simp [hu0A]; linear_combination h
    have hBA' : B' - C c * A' = 0 := by
      have hren_ne : rename (![1, 2, 3] : Fin 3 → Fin 4) A0 ≠ 0 := fun h0 ↦
        hA0_ne (MvPolynomial.rename_injective (![1, 2, 3] : Fin 3 → Fin 4)
          (by intro a b h; revert a b h; decide) (by simpa using h0))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hren_ne fun v hv ↦ ?_
      have h1' := h1 (v 0) (v 1) (v 2) (v 3)
      have hv_eq : ![v 0, v 1, v 2, v 3] = v := by funext m; fin_cases m <;> rfl
      rw [hv_eq, hB0_eq ![v 1, v 2, v 3]] at h1'
      have hvA0 : eval ![v 1, v 2, v 3] A0 ≠ 0 := by
        rw [eval_rename] at hv
        have hvf : (v ∘ (![1, 2, 3] : Fin 3 → Fin 4)) = ![v 1, v 2, v 3] := by funext m; fin_cases m <;> rfl
        rwa [hvf] at hv
      have hprod : eval ![v 1, v 2, v 3] A0 * (eval v B' - c * eval v A') = 0 := by
        linear_combination -h1'
      have hres := (mul_eq_zero.mp hprod).resolve_left hvA0
      simpa only [map_sub, map_mul, eval_C] using hres
    have hBeq : B' = C c * A' := sub_eq_zero.mp hBA'
    intro y w; rw [hBeq]; simp only [map_mul, eval_C]; ring
  rcases hnot0 with hA | hB
  · exact hmain hcross hA
  · intro y w
    have hsym : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) A * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B =
          eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A * eval (fun m ↦ z (i.succAbove m)) B := by
      intro z hz0 hznz i; have h := hcross z hz0 hznz i; linear_combination -h
    have h := hmain hsym hB y w; linear_combination -h

private theorem succAbove_rev_fin5 (i : Fin 5) (m : Fin 4) :
    (i.rev.succAbove m).rev = i.succAbove m.rev := by
  revert i m; decide

/-- **Zero-Slot Proportionality for `j₀ = 4`** (`Fin.rev` mirror of `proportional_of_zero_slot0`). -/
theorem proportional_of_zero_slot4 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hcross : ∀ z : Fin 5 → K, z 4 = 0 → (∀ j ≠ 4, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((4 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hnot3 : (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y B ≠ 0)) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  let Ar := rename Fin.rev A
  let Br := rename Fin.rev B
  have hrev_cross : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) Br * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) Ar =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) Br * eval (fun m ↦ z (i.succAbove m)) Ar := by
    intro z hz0 hznz i
    let zr : Fin 5 → K := fun j ↦ z j.rev
    have hzr4 : zr 4 = 0 := hz0
    have hzrn : ∀ j ≠ 4, zr j ≠ 0 := fun j hj ↦ hznz j.rev (fun h ↦ hj (by revert j h; decide))
    have h := hcross zr hzr4 hzrn i.rev
    simp only [Ar, Br, eval_rename]
    have h1 : ∀ f : Fin 5, ((fun m ↦ z (f.succAbove m)) ∘ Fin.rev) = (fun m ↦ zr (f.rev.succAbove m)) :=
      fun f ↦ funext fun m ↦ by dsimp only [Function.comp, zr]; rw [succAbove_rev_fin5]
    rw [h1 i, h1 0]; exact h
  have hrr : Fin.rev ∘ Fin.rev = (id : Fin 4 → Fin 4) := funext Fin.rev_rev
  have hnot0 : (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y Ar ≠ 0) ∨ (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y Br ≠ 0) := by
    rcases hnot3 with ⟨y, hy3, hA⟩ | ⟨y, hy3, hB⟩
    · left; refine ⟨y ∘ Fin.rev, hy3, ?_⟩
      simpa [Ar, eval_rename, Function.comp_assoc, hrr] using hA
    · right; refine ⟨y ∘ Fin.rev, hy3, ?_⟩
      simpa [Br, eval_rename, Function.comp_assoc, hrr] using hB
  have hprop := proportional_of_zero_slot0 hrev_cross hnot0
  intro y w
  have h := hprop (y ∘ Fin.rev) (w ∘ Fin.rev)
  simpa [Ar, Br, eval_rename, Function.comp_assoc, hrr] using h

/-- **Bulletproof Two-Zero-Slot Proportionality (`j₀ = 0` & `j₀' = 4`)**:
For ANY two multiaffine diagonal-vanishing `A, B : MvPolynomial (Fin 4) K`, if the cross-equation
holds on BOTH `{z 0 = 0}` (for all `z_1, z_2, z_3, z_4 ≠ 0`) AND `{z 4 = 0}` (for all `z_0, z_1, z_2, z_3 ≠ 0`),
then `∀ y w, eval y B * eval w A = eval w B * eval y A` UNCONDITIONALLY! -/
theorem proportional_of_two_zero_slot_04 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    (hc0 : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hc4 : ∀ z : Fin 5 → K, z 4 = 0 → (∀ j ≠ 4, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((4 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  by_cases h0 : (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y B ≠ 0)
  · exact proportional_of_zero_slot0 hc0 h0
  · by_cases h3 : (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y B ≠ 0)
    · exact proportional_of_zero_slot4 hc4 h3
    · push Not at h0 h3
      exact proportional_of_two_coord_vanish hMA_A hMA_B hdiagA hdiagB (by decide)
        h0.1 h0.2 h3.1 h3.2

/-- **Bulletproof Two-Zero-Slot Proportionality (`j₀ = 0` & `j₀' = 3`)**:
Used for non-adjacent 2-supp pair `(0, 2)`! -/
theorem proportional_of_two_zero_slot_03 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    (hc0 : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hc3 : ∀ z : Fin 5 → K, z 3 = 0 → (∀ j ≠ 3, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((3 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((3 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  by_cases h0 : (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y B ≠ 0)
  · exact proportional_of_zero_slot0 hc0 h0
  · push Not at h0
    obtain ⟨hA0, hB0⟩ := h0
    by_cases h2 : (∃ y : Fin 4 → K, y 2 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 2 = 0 ∧ eval y B ≠ 0)
    · by_cases h3 : (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 3 = 0 ∧ eval y B ≠ 0)
      · -- Both `y 0 = 0` kills `A` and `B`, so `A = X 0 * A'`, `B = X 0 * B'` where `A', B'` are independent of `X 0`!
        have hfac (F : MvPolynomial (Fin 4) K) (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
            (hF0 : ∀ y : Fin 4 → K, y 0 = 0 → eval y F = 0) :
            F = X 0 * pderiv 0 F ∧ (pderiv 0 F).degreeOf 0 = 0 := by
          have hdeg0 : (pderiv (0 : Fin 4) F).degreeOf 0 = 0 := by
            rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
            have hmF : d + Finsupp.single 0 1 ∈ F.support := by
              rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
            have hle := (monomial_le_degreeOf 0 hmF).trans (hMA 0); simp at hle; omega
          refine ⟨?_, hdeg0⟩
          apply mv_eq_of_eval_eq; intro y
          have hu := eval_update_of_degreeOf_le_one (hMA 0) y (y 0)
          rw [Function.update_eq_self, hF0 (Function.update y 0 0) (Function.update_self 0 0 y),
            add_zero] at hu
          simpa only [map_mul, eval_X] using hu
        obtain ⟨hA_fac, hA'_deg0⟩ := hfac A hMA_A hA0
        obtain ⟨hB_fac, hB'_deg0⟩ := hfac B hMA_B hB0
        let A' : MvPolynomial (Fin 3) K := aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 A)
        let B' : MvPolynomial (Fin 3) K := aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 B)
        have hA'_eval (y : Fin 4 → K) : eval y A = y 0 * eval ![y 1, y 2, y 3] A' := by
          rw [hA_fac, map_mul, eval_X]; congr 1
          rw [show A' = aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 A) from rfl,
            eval_aeval_eq]
          have hu := eval_update_of_degreeOf_le_one (hA'_deg0.le.trans (Nat.zero_le 1)) y (y 0)
          have hpd0 : pderiv (0 : Fin 4) (pderiv 0 A) = 0 :=
            pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; push Not; exact hA'_deg0)
          rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at hu
          rw [hu]; congr 2; funext m; fin_cases m <;> simp
        have hB'_eval (y : Fin 4 → K) : eval y B = y 0 * eval ![y 1, y 2, y 3] B' := by
          rw [hB_fac, map_mul, eval_X]; congr 1
          rw [show B' = aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 B) from rfl,
            eval_aeval_eq]
          have hu := eval_update_of_degreeOf_le_one (hB'_deg0.le.trans (Nat.zero_le 1)) y (y 0)
          have hpd0 : pderiv (0 : Fin 4) (pderiv 0 B) = 0 :=
            pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; push Not; exact hB'_deg0)
          rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at hu
          rw [hu]; congr 2; funext m; fin_cases m <;> simp
        -- From `hc3` on faces `i = 2, 1, 4` (all have `z_0` in slot 0!), cancel `z_0^2 ≠ 0` to get `B' ∥ A'`!
        have hstep3 (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
            (eval ![a, 0, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![a, 0, c] A') ∧
            (eval ![b, 0, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![b, 0, c] A') ∧
            (eval ![a, b, 0] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![a, b, 0] A') := by
          let z : Fin 5 → K := ![1, a, b, 0, c]
          have hz3 : z 3 = 0 := rfl
          have hznz : ∀ j ≠ 3, z j ≠ 0 := fun j hj ↦ by
            fin_cases j
            · exact one_ne_zero
            · exact ha
            · exact hb
            · exact absurd rfl hj
            · exact hc
          have h2' := hc3 z hz3 hznz 2
          have h1' := hc3 z hz3 hznz 1
          have h4' := hc3 z hz3 hznz 4
          simp only [hA'_eval, hB'_eval] at h2' h1' h4'
          refine ⟨?_, ?_, ?_⟩
          · simpa [z] using h2'
          · simpa [z] using h1'
          · simpa [z] using h4'
        -- Lift the 3 identities to all of `K³`!
        have hl123 (a b c : K) :
            (eval ![a, 0, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![a, 0, c] A') ∧
            (eval ![b, 0, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![b, 0, c] A') ∧
            (eval ![a, b, 0] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![a, b, 0] A') := by
          have hl (s : Fin 3 → MvPolynomial (Fin 3) K)
              (hs : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
                eval ![a, b, c] (aeval s B' * A' - B' * aeval s A') = 0) :
              eval ![a, b, c] (aeval s B' * A' - B' * aeval s A') = 0 := by
            have h0 : aeval s B' * A' - B' * aeval s A' = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                (g := ∏ m : Fin 3, X m) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ X_ne_zero m) fun w hw ↦ ?_
              simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hw
              have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
              rw [← hw_eq]
              exact hs (w 0) (w 1) (w 2) (hw 0 (Finset.mem_univ _)) (hw 1 (Finset.mem_univ _))
                (hw 2 (Finset.mem_univ _))
            rw [h0, map_zero]
          refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
          · have h := hl ![X 0, 0, X 2] fun x y z hx hy hz ↦ by
              simp only [map_sub, map_mul, eval_aeval_eq]
              have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![X 0, 0, X 2] m)) Q =
                  eval ![x, 0, z] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
              rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep3 x y z hx hy hz).1
            simp only [map_sub, map_mul, eval_aeval_eq] at h
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![X 0, 0, X 2] m)) Q =
                eval ![a, 0, c] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rwa [hq B', hq A'] at h
          · have h := hl ![X 1, 0, X 2] fun x y z hx hy hz ↦ by
              simp only [map_sub, map_mul, eval_aeval_eq]
              have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![X 1, 0, X 2] m)) Q =
                  eval ![y, 0, z] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
              rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep3 x y z hx hy hz).2.1
            simp only [map_sub, map_mul, eval_aeval_eq] at h
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![X 1, 0, X 2] m)) Q =
                eval ![b, 0, c] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rwa [hq B', hq A'] at h
          · have h := hl ![X 0, X 1, 0] fun x y z hx hy hz ↦ by
              simp only [map_sub, map_mul, eval_aeval_eq]
              have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![X 0, X 1, 0] m)) Q =
                  eval ![x, y, 0] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
              rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep3 x y z hx hy hz).2.2
            simp only [map_sub, map_mul, eval_aeval_eq] at h
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![X 0, X 1, 0] m)) Q =
                eval ![a, b, 0] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rwa [hq B', hq A'] at h
        -- From `h2` and `h3`: `∃ u_1, eval ![u_1 0, 0, u_1 2] A' ≠ 0 ∨ ...` and `eval ![u_2 0, u_2 1, 0] A' ≠ 0 ∨ ...`!
        -- Show `∀ u v : Fin 3 → K, eval u B' * eval v A' = eval v B' * eval u A'`!
        have hprop3 : ∀ u v : Fin 3 → K, eval u B' * eval v A' = eval v B' * eval u A' := by
          -- First check if `A' = 0` or `B' = 0`:
          by_cases hA'0 : A' = 0
          · intro u v; simp [hA'0]
          by_cases hB'0 : B' = 0
          · intro u v; simp [hB'0]
          -- Define the 2-var slices `A_20 := A'(X 0, 0, X 1)` and `B_20 := B'(X 0, 0, X 1)`:
          let A20 : MvPolynomial (Fin 2) K := aeval ![X 0, 0, X 1] A'
          let B20 : MvPolynomial (Fin 2) K := aeval ![X 0, 0, X 1] B'
          have hA20_ev (x z : K) : eval ![x, z] A20 = eval ![x, 0, z] A' := by
            rw [show A20 = aeval ![X 0, 0, X 1] A' from rfl, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
          have hB20_ev (x z : K) : eval ![x, z] B20 = eval ![x, 0, z] B' := by
            rw [show B20 = aeval ![X 0, 0, X 1] B' from rfl, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
          have hnot20 : A20 ≠ 0 ∨ B20 ≠ 0 := by
            rcases h2 with ⟨y, hy2, hyA⟩ | ⟨y, hy2, hyB⟩
            · left; intro h0
              have hev := congrArg (eval ![y 1, y 3]) h0
              rw [map_zero, hA20_ev] at hev
              rw [hA'_eval y, hy2, hev, mul_zero] at hyA; exact hyA rfl
            · right; intro h0
              have hev := congrArg (eval ![y 1, y 3]) h0
              rw [map_zero, hB20_ev] at hev
              rw [hB'_eval y, hy2, hev, mul_zero] at hyB; exact hyB rfl
          -- From `hl123`: eliminate `A', B'` between `.1` and `.2.1` to get `B20(a, c) * A20(b, c) = B20(b, c) * A20(a, c)`!
          have h20_x (a b c : K) : eval ![a, c] B20 * eval ![b, c] A20 = eval ![b, c] B20 * eval ![a, c] A20 := by
            let D : MvPolynomial (Fin 3) K :=
              aeval ![X 0, X 2] B20 * aeval ![X 1, X 2] A20 - aeval ![X 1, X 2] B20 * aeval ![X 0, X 2] A20
            have hD0 : D = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA'0 fun w hw ↦ ?_
              have e1 := (hl123 (w 0) (w 1) (w 2)).1
              have e2 := (hl123 (w 0) (w 1) (w 2)).2.1
              have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
              rw [hw_eq] at e1 e2
              have hprod : eval w A' * (eval ![w 0, 0, w 2] B' * eval ![w 1, 0, w 2] A' -
                  eval ![w 1, 0, w 2] B' * eval ![w 0, 0, w 2] A') = 0 := by
                linear_combination eval ![w 1, 0, w 2] A' * e1 - eval ![w 0, 0, w 2] A' * e2
              have hres := (mul_eq_zero.mp hprod).resolve_left hw
              simp only [D, map_sub, map_mul, eval_aeval_eq]
              have hq1 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval w (![X 0, X 2] m)) Q = eval ![w 0, w 2] Q := by
                congr 2; funext m; fin_cases m <;> simp
              have hq2 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval w (![X 1, X 2] m)) Q = eval ![w 1, w 2] Q := by
                congr 2; funext m; fin_cases m <;> simp
              rw [hq1 B20, hq2 A20, hq2 B20, hq1 A20, hA20_ev, hA20_ev, hB20_ev, hB20_ev]
              exact hres
            have hev := congrArg (eval ![a, b, c]) hD0
            simp only [D, map_sub, map_mul, eval_aeval_eq, map_zero] at hev
            have hq1 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval ![a, b, c] (![X 0, X 2] m)) Q = eval ![a, c] Q := by
              congr 2; funext m; fin_cases m <;> simp
            have hq2 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval ![a, b, c] (![X 1, X 2] m)) Q = eval ![b, c] Q := by
              congr 2; funext m; fin_cases m <;> simp
            rw [hq1 B20, hq2 A20, hq2 B20, hq1 A20] at hev; exact sub_eq_zero.mp hev
          -- Also eliminate between `.1` and `.2.2` to get `B20(a, c) * A'(a, b, 0) = B'(a, b, 0) * A20(a, c)`!
          have h20_z (a b c : K) : eval ![a, c] B20 * eval ![a, b, 0] A' = eval ![a, b, 0] B' * eval ![a, c] A20 := by
            let D : MvPolynomial (Fin 3) K :=
              aeval ![X 0, X 2] B20 * aeval ![X 0, X 1, 0] A' - aeval ![X 0, X 1, 0] B' * aeval ![X 0, X 2] A20
            have hD0 : D = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA'0 fun w hw ↦ ?_
              have e1 := (hl123 (w 0) (w 1) (w 2)).1
              have e3 := (hl123 (w 0) (w 1) (w 2)).2.2
              have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
              rw [hw_eq] at e1 e3
              have hprod : eval w A' * (eval ![w 0, 0, w 2] B' * eval ![w 0, w 1, 0] A' -
                  eval ![w 0, w 1, 0] B' * eval ![w 0, 0, w 2] A') = 0 := by
                linear_combination eval ![w 0, w 1, 0] A' * e1 - eval ![w 0, 0, w 2] A' * e3
              have hres := (mul_eq_zero.mp hprod).resolve_left hw
              simp only [D, map_sub, map_mul, eval_aeval_eq]
              have hq1 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval w (![X 0, X 2] m)) Q = eval ![w 0, w 2] Q := by
                congr 2; funext m; fin_cases m <;> simp
              have hq3 (Q : MvPolynomial (Fin 3) K) : eval (fun m ↦ eval w (![X 0, X 1, 0] m)) Q = eval ![w 0, w 1, 0] Q := by
                congr 2; funext m; fin_cases m <;> simp
              rw [hq1 B20, hq3 A', hq3 B', hq1 A20, hA20_ev, hB20_ev]
              exact hres
            have hev := congrArg (eval ![a, b, c]) hD0
            simp only [D, map_sub, map_mul, eval_aeval_eq, map_zero] at hev
            have hq1 (Q : MvPolynomial (Fin 2) K) : eval (fun m ↦ eval ![a, b, c] (![X 0, X 2] m)) Q = eval ![a, c] Q := by
              congr 2; funext m; fin_cases m <;> simp
            have hq3 (Q : MvPolynomial (Fin 3) K) : eval (fun m ↦ eval ![a, b, c] (![X 0, X 1, 0] m)) Q = eval ![a, b, 0] Q := by
              congr 2; funext m; fin_cases m <;> simp
            rw [hq1 B20, hq3 A', hq3 B', hq1 A20] at hev; exact sub_eq_zero.mp hev
          -- From `h3`, pick `(a₀, b₀)` with `eval ![a₀, b₀, 0] A' ≠ 0` (or `B' ≠ 0`):
          have hnot3' : (∃ a₀ b₀ : K, eval ![a₀, b₀, 0] A' ≠ 0) ∨ (∃ a₀ b₀ : K, eval ![a₀, b₀, 0] B' ≠ 0) := by
            rcases h3 with ⟨y, hy3, hyA⟩ | ⟨y, hy3, hyB⟩
            · left; refine ⟨y 1, y 2, fun h0 ↦ hyA ?_⟩; rw [hA'_eval y, hy3, h0, mul_zero]
            · right; refine ⟨y 1, y 2, fun h0 ↦ hyB ?_⟩; rw [hB'_eval y, hy3, h0, mul_zero]
          -- Helper: if `eval ![a₀, b₀, 0] A' ≠ 0`, `B20(a₀, c) = c₀ * A20(a₀, c)` for all `c`,
          -- hence `B20(x, c) = c₀ * A20(x, c)` for all `x, c`, hence `B' = C c₀ * A'`!
          have hfin (A1 B1 : MvPolynomial (Fin 3) K) (A2 B2 : MvPolynomial (Fin 2) K)
              (hA2 : ∀ x z, eval ![x, z] A2 = eval ![x, 0, z] A1)
              (hB2 : ∀ x z, eval ![x, z] B2 = eval ![x, 0, z] B1)
              (h1 : ∀ a b c, eval ![a, 0, c] B1 * eval ![a, b, c] A1 = eval ![a, b, c] B1 * eval ![a, 0, c] A1)
              (hx : ∀ a b c, eval ![a, c] B2 * eval ![b, c] A2 = eval ![b, c] B2 * eval ![a, c] A2)
              (hz : ∀ a b c, eval ![a, c] B2 * eval ![a, b, 0] A1 = eval ![a, b, 0] B1 * eval ![a, c] A2)
              (ha0 : ∃ a₀ b₀ : K, eval ![a₀, b₀, 0] A1 ≠ 0)
              (hne2 : A2 ≠ 0 ∨ B2 ≠ 0) :
              ∀ u v : Fin 3 → K, eval u B1 * eval v A1 = eval v B1 * eval u A1 := by
            classical
            obtain ⟨a₀, b₀, hne⟩ := ha0
            let c₀ : K := eval ![a₀, b₀, 0] B1 / eval ![a₀, b₀, 0] A1
            have hB2_a0 (z : K) : eval ![a₀, z] B2 = c₀ * eval ![a₀, z] A2 := by
              have h := hz a₀ b₀ z; dsimp only [c₀]; field_simp [hne]; linear_combination h
            -- If `A2(a₀, z)` is not identically 0 in `z`:
            by_cases hA2_0 : ∀ z : K, eval ![a₀, z] A2 = 0
            · -- Then `B2(a₀, z) = 0` for all `z`, wait: `A2(x, z)` could still be nonzero if `A2 = (X 0 - a₀) * ...`!
              -- Pick ANY `(a₁, b₁)` with `eval ![a₁, b₁, 0] A1 ≠ 0` AND `eval ![a₁, z₁] A2 ≠ 0` (or `B2 ≠ 0`)!
              have hA3_ne : (aeval ![X 0, X 1, 0] A1 : MvPolynomial (Fin 2) K) ≠ 0 := by
                intro h0; have hev := congrArg (eval ![a₀, b₀]) h0
                simp only [map_zero, eval_aeval_eq] at hev
                have hq : eval (fun m ↦ eval ![a₀, b₀] (![X 0, X 1, 0] m)) A1 = eval ![a₀, b₀, 0] A1 := by
                  congr 2; funext m; fin_cases m <;> simp
                rw [hq] at hev; exact hne hev
              -- Lift `A2` or `B2` to `Fin 3` (`x, b, z`)!
              let G3 : MvPolynomial (Fin 3) K :=
                aeval ![X 0, X 1, 0] A1 * (if A2 ≠ 0 then aeval ![X 0, X 2] A2 else aeval ![X 0, X 2] B2)
              have hG3_ne : G3 ≠ 0 := by
                dsimp only [G3]
                refine mul_ne_zero ?_ ?_
                · intro h0; apply hA3_ne
                  have := congrArg (aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K)) h0
                  have heq : aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K)
                      (aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 3) K) A1) =
                      (aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) A1) := by
                    apply mv_eq_of_eval_eq; intro w
                    simp only [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
                  rwa [heq, map_zero] at this
                · split_ifs with hA2ne
                  · intro h0; apply hA2ne
                    apply mv_eq_of_eval_eq; intro w
                    have hev := congrArg (eval ![w 0, 0, w 1]) h0
                    simp only [map_zero, eval_aeval_eq] at hev
                    have hq : eval (fun m ↦ eval ![w 0, 0, w 1] (![X 0, X 2] m)) A2 = eval w A2 := by
                      congr 2; funext m; fin_cases m <;> simp
                    rwa [hq] at hev
                  · have hB2ne := hne2.resolve_left hA2ne
                    intro h0; apply hB2ne
                    apply mv_eq_of_eval_eq; intro w
                    have hev := congrArg (eval ![w 0, 0, w 1]) h0
                    simp only [map_zero, eval_aeval_eq] at hev
                    have hq : eval (fun m ↦ eval ![w 0, 0, w 1] (![X 0, X 2] m)) B2 = eval w B2 := by
                      congr 2; funext m; fin_cases m <;> simp
                    rwa [hq] at hev
              obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG3_ne
              simp only [G3, map_mul, eval_aeval_eq] at hp
              have hp1 : eval ![p 0, p 1, 0] A1 ≠ 0 := by
                have h := left_ne_zero_of_mul hp
                have hf : (fun m ↦ eval p (![X 0, X 1, 0] m)) = ![p 0, p 1, 0] := by funext m; fin_cases m <;> simp
                rwa [hf] at h
              let c₁ : K := eval ![p 0, p 1, 0] B1 / eval ![p 0, p 1, 0] A1
              have hB2_p0 (z : K) : eval ![p 0, z] B2 = c₁ * eval ![p 0, z] A2 := by
                have h := hz (p 0) (p 1) z; dsimp only [c₁]; field_simp [hp1]; linear_combination h
              have hA2_p0_ne : eval ![p 0, p 2] A2 ≠ 0 := by
                have h := right_ne_zero_of_mul hp
                have hf : (fun m ↦ eval p (![X 0, X 2] m)) = ![p 0, p 2] := by funext m; fin_cases m <;> simp
                split_ifs at h with hA2ne
                · rw [eval_aeval_eq, hf] at h; exact h
                · exfalso
                  have hB2p : eval ![p 0, p 2] B2 ≠ 0 := by rw [eval_aeval_eq, hf] at h; exact h
                  have hA2p : eval ![p 0, p 2] A2 = 0 := by
                    have h0 := not_not.mp hA2ne; simp [h0]
                  rw [hB2_p0 (p 2), hA2p, mul_zero] at hB2p; exact hB2p rfl
              -- Now `B2(x, z) = c₁ * A2(x, z)` for all `x, z` (by `hx` at `a = p 0` on `A2(p 0, z) ≠ 0`)!
              have hB2_all : B2 - C c₁ * A2 = 0 := by
                have hA2p_poly_ne : (aeval ![C (p 0), X 1] A2 : MvPolynomial (Fin 2) K) ≠ 0 := by
                  intro h0; have hev := congrArg (eval ![0, p 2]) h0
                  simp only [map_zero, eval_aeval_eq] at hev
                  have hq : eval (fun m ↦ eval ![0, p 2] (![C (p 0), X 1] m)) A2 = eval ![p 0, p 2] A2 := by
                    congr 2; funext m; fin_cases m <;> simp
                  rw [hq] at hev; exact hA2_p0_ne hev
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA2p_poly_ne fun w hw ↦ ?_
                have hwA : eval ![p 0, w 1] A2 ≠ 0 := by
                  rw [eval_aeval_eq] at hw
                  have hf : (fun m ↦ eval w (![C (p 0), X 1] m)) = ![p 0, w 1] := by funext m; fin_cases m <;> simp
                  rwa [hf] at hw
                have h := hx (w 0) (p 0) (w 1)
                rw [hB2_p0 (w 1)] at h
                have hprod : eval ![p 0, w 1] A2 * (eval ![w 0, w 1] B2 - c₁ * eval ![w 0, w 1] A2) = 0 := by
                  linear_combination h
                have hres := (mul_eq_zero.mp hprod).resolve_left hwA
                have hw_eq : ![w 0, w 1] = w := by funext m; fin_cases m <;> rfl
                rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
              have hB2_eq : B2 = C c₁ * A2 := sub_eq_zero.mp hB2_all
              have hA2_ne' : A2 ≠ 0 := fun h0 ↦ hA2_p0_ne (by simp [h0])
              have hB1_eq : B1 - C c₁ * A1 = 0 := by
                have hA2_3_ne : (aeval ![X 0, X 2] A2 : MvPolynomial (Fin 3) K) ≠ 0 := by
                  intro h0; apply hA2_ne'; apply mv_eq_of_eval_eq; intro w
                  have hev := congrArg (eval ![w 0, 0, w 1]) h0
                  simp only [map_zero, eval_aeval_eq] at hev
                  have hq : eval (fun m ↦ eval ![w 0, 0, w 1] (![X 0, X 2] m)) A2 = eval w A2 := by
                    congr 2; funext m; fin_cases m <;> simp
                  rwa [hq] at hev
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA2_3_ne fun w hw ↦ ?_
                have hwA2 : eval ![w 0, 0, w 2] A1 ≠ 0 := by
                  rw [← hA2]; rw [eval_aeval_eq] at hw
                  have hf : (fun m ↦ eval w (![X 0, X 2] m)) = ![w 0, w 2] := by funext m; fin_cases m <;> simp
                  rwa [hf] at hw
                have h := h1 (w 0) (w 1) (w 2)
                have hB2w : eval ![w 0, 0, w 2] B1 = c₁ * eval ![w 0, 0, w 2] A1 := by
                  rw [← hB2, ← hA2, hB2_eq, map_mul, eval_C]
                rw [hB2w] at h
                have hprod : eval ![w 0, 0, w 2] A1 * (eval ![w 0, w 1, w 2] B1 - c₁ * eval ![w 0, w 1, w 2] A1) = 0 := by
                  linear_combination -h
                have hres := (mul_eq_zero.mp hprod).resolve_left hwA2
                have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
                rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
              have hB1e : B1 = C c₁ * A1 := sub_eq_zero.mp hB1_eq
              intro u v; rw [hB1e]; simp only [map_mul, eval_C]; ring
            · push Not at hA2_0
              obtain ⟨z₀, hz₀⟩ := hA2_0
              have hB2_all : B2 - C c₀ * A2 = 0 := by
                have hA2p_poly_ne : (aeval ![C a₀, X 1] A2 : MvPolynomial (Fin 2) K) ≠ 0 := by
                  intro h0; have hev := congrArg (eval ![0, z₀]) h0
                  simp only [map_zero, eval_aeval_eq] at hev
                  have hq : eval (fun m ↦ eval ![0, z₀] (![C a₀, X 1] m)) A2 = eval ![a₀, z₀] A2 := by
                    congr 2; funext m; fin_cases m <;> simp
                  rw [hq] at hev; exact hz₀ hev
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA2p_poly_ne fun w hw ↦ ?_
                have hwA : eval ![a₀, w 1] A2 ≠ 0 := by
                  rw [eval_aeval_eq] at hw
                  have hf : (fun m ↦ eval w (![C a₀, X 1] m)) = ![a₀, w 1] := by funext m; fin_cases m <;> simp
                  rwa [hf] at hw
                have h := hx (w 0) a₀ (w 1)
                rw [hB2_a0 (w 1)] at h
                have hprod : eval ![a₀, w 1] A2 * (eval ![w 0, w 1] B2 - c₀ * eval ![w 0, w 1] A2) = 0 := by
                  linear_combination h
                have hres := (mul_eq_zero.mp hprod).resolve_left hwA
                have hw_eq : ![w 0, w 1] = w := by funext m; fin_cases m <;> rfl
                rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
              have hB2_eq : B2 = C c₀ * A2 := sub_eq_zero.mp hB2_all
              have hA2_ne' : A2 ≠ 0 := fun h0 ↦ hz₀ (by simp [h0])
              have hB1_eq : B1 - C c₀ * A1 = 0 := by
                have hA2_3_ne : (aeval ![X 0, X 2] A2 : MvPolynomial (Fin 3) K) ≠ 0 := by
                  intro h0; apply hA2_ne'; apply mv_eq_of_eval_eq; intro w
                  have hev := congrArg (eval ![w 0, 0, w 1]) h0
                  simp only [map_zero, eval_aeval_eq] at hev
                  have hq : eval (fun m ↦ eval ![w 0, 0, w 1] (![X 0, X 2] m)) A2 = eval w A2 := by
                    congr 2; funext m; fin_cases m <;> simp
                  rwa [hq] at hev
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA2_3_ne fun w hw ↦ ?_
                have hwA2 : eval ![w 0, 0, w 2] A1 ≠ 0 := by
                  rw [← hA2]; rw [eval_aeval_eq] at hw
                  have hf : (fun m ↦ eval w (![X 0, X 2] m)) = ![w 0, w 2] := by funext m; fin_cases m <;> simp
                  rwa [hf] at hw
                have h := h1 (w 0) (w 1) (w 2)
                have hB2w : eval ![w 0, 0, w 2] B1 = c₀ * eval ![w 0, 0, w 2] A1 := by
                  rw [← hB2, ← hA2, hB2_eq, map_mul, eval_C]
                rw [hB2w] at h
                have hprod : eval ![w 0, 0, w 2] A1 * (eval ![w 0, w 1, w 2] B1 - c₀ * eval ![w 0, w 1, w 2] A1) = 0 := by
                  linear_combination -h
                have hres := (mul_eq_zero.mp hprod).resolve_left hwA2
                have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
                rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
              have hB1e : B1 = C c₀ * A1 := sub_eq_zero.mp hB1_eq
              intro u v; rw [hB1e]; simp only [map_mul, eval_C]; ring
          rcases hnot3' with hA3 | hB3
          · exact hfin A' B' A20 B20 hA20_ev hB20_ev (fun a b c ↦ (hl123 a b c).1) h20_x h20_z hA3 hnot20
          · intro u v
            have h := hfin B' A' B20 A20 hB20_ev hA20_ev
              (fun a b c ↦ by linear_combination -(hl123 a b c).1)
              (fun a b c ↦ by linear_combination -(h20_x a b c))
              (fun a b c ↦ by linear_combination -(h20_z a b c))
              hB3 hnot20.symm u v
            linear_combination -h
        intro y w
        rw [hA'_eval y, hA'_eval w, hB'_eval y, hB'_eval w]
        have h := hprop3 ![y 1, y 2, y 3] ![w 1, w 2, w 3]
        linear_combination y 0 * w 0 * h
      · push Not at h3
        exact proportional_of_two_coord_vanish hMA_A hMA_B hdiagA hdiagB (by decide)
          hA0 hB0 h3.1 h3.2
    · push Not at h2
      exact proportional_of_two_coord_vanish hMA_A hMA_B hdiagA hdiagB (by decide)
        hA0 hB0 h2.1 h2.2

/-- **Bulletproof Two-Zero-Slot Proportionality (`j₀ = 1` & `j₀' = 4`)** (`Fin.rev` mirror of `03`):
Used for non-adjacent 2-supp pair `(1, 3)`! -/
theorem proportional_of_two_zero_slot_14 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    (hc1 : ∀ z : Fin 5 → K, z 1 = 0 → (∀ j ≠ 1, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((1 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((1 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hc4 : ∀ z : Fin 5 → K, z 4 = 0 → (∀ j ≠ 4, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((4 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  let Ar := rename Fin.rev A
  let Br := rename Fin.rev B
  have hMA_rev (F : MvPolynomial (Fin 4) K) (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (m : Fin 4) :
      (rename Fin.rev F).degreeOf m ≤ 1 := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    have hcoeff : (rename Fin.rev F).coeff d ≠ 0 := mem_support_iff.mp hd
    have hpre : F.coeff (Finsupp.mapDomain Fin.rev d) ≠ 0 := by
      rw [← coeff_rename_mapDomain Fin.rev Fin.rev_injective]
      rwa [← Finsupp.mapDomain_comp, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev,
        Finsupp.mapDomain_id]
    have hle := (monomial_le_degreeOf m.rev (mem_support_iff.mpr hpre)).trans (hMA m.rev)
    have hma : Finsupp.mapDomain Fin.rev d m.rev = d m := by
      have h1 := Finsupp.mapDomain_apply_of_injective Fin.rev_injective d m
      simpa using h1
    omega
  have hdiag_rev (F : MvPolynomial (Fin 4) K) (hd : ∀ t : K, eval (fun _ ↦ t) F = 0) (t : K) :
      eval (fun _ ↦ t) (rename Fin.rev F) = 0 := by
    rw [eval_rename]; exact hd t
  have hrev (j0 : Fin 5)
      (hc : ∀ z : Fin 5 → K, z j0 = 0 → (∀ j ≠ j0, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z (j0.succAbove m)) A =
          eval (fun m ↦ z (j0.succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
      ∀ z : Fin 5 → K, z j0.rev = 0 → (∀ j ≠ j0.rev, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) Br * eval (fun m ↦ z (j0.rev.succAbove m)) Ar =
          eval (fun m ↦ z (j0.rev.succAbove m)) Br * eval (fun m ↦ z (i.succAbove m)) Ar := by
    intro z hzr hznz i
    let zr : Fin 5 → K := fun j ↦ z j.rev
    have h := hc zr hzr (fun j hj ↦ hznz j.rev (fun heq ↦ hj (by
      have := congrArg Fin.rev heq; simpa using this))) i.rev
    simp only [Ar, Br, eval_rename]
    have h1 : ∀ f : Fin 5, ((fun m ↦ z (f.succAbove m)) ∘ Fin.rev) = (fun m ↦ zr (f.rev.succAbove m)) :=
      fun f ↦ funext fun m ↦ by dsimp only [Function.comp, zr]; rw [succAbove_rev_fin5]
    rw [h1 i, h1 j0.rev, Fin.rev_rev]; exact h
  have hprop := proportional_of_two_zero_slot_03 (hMA_rev A hMA_A) (hMA_rev B hMA_B)
    (hdiag_rev A hdiagA) (hdiag_rev B hdiagB) (hrev 4 hc4) (hrev 1 hc1)
  have hrr : Fin.rev ∘ Fin.rev = (id : Fin 4 → Fin 4) := funext Fin.rev_rev
  intro y w
  have h := hprop (y ∘ Fin.rev) (w ∘ Fin.rev)
  simpa [Ar, Br, eval_rename, Function.comp_assoc, hrr] using h

/-! ### Exact `commonTranslate` transport for `layerPoly`, `topA`, `topB`, `diagTaylor1Vec` -/

theorem layerPoly_commonTranslate_eq_zero [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hL : layerPoly P = 0) :
    layerPoly (commonTranslate c P) = 0 := by
  apply mv_eq_of_eval_eq; intro x
  rw [eval_layerPoly_commonTranslate, hL, map_zero, map_zero]

theorem eval_topA_commonTranslate {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (c x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topA (commonTranslate c P) x₀ x₁ x₂) =
      eval (fun m ↦ y m + c) (topA P (x₀ + c) (x₁ + c) (x₂ + c)) := by
  have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  have h1 := eval_topProfile_eq hQMA x₀ x₁ x₂ y 1
  have h0 := eval_topProfile_eq hQMA x₀ x₁ x₂ y 0
  have hp (z : K) : eval (topProfile x₀ x₁ x₂ y z) (commonTranslate c P) =
      eval (topProfile (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) (z + c)) P := by
    rw [commonTranslate, AffineCubeConjugacy.eval_substitute]
    congr 2; funext v; unfold topProfile; split_ifs <;> simp
  have hp1 := eval_topProfile_eq hMA (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) (1 + c)
  have hp0 := eval_topProfile_eq hMA (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) (0 + c)
  rw [hp 1] at h1; rw [hp 0] at h0
  linear_combination -h1 + h0 + hp1 - hp0

theorem eval_topB_commonTranslate {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (c x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topB (commonTranslate c P) x₀ x₁ x₂) =
      eval (fun m ↦ y m + c) (topB P (x₀ + c) (x₁ + c) (x₂ + c)) +
        c * eval (fun m ↦ y m + c) (topA P (x₀ + c) (x₁ + c) (x₂ + c)) := by
  rw [eval_topB, commonTranslate, AffineCubeConjugacy.eval_substitute]
  have hprof : (fun v ↦ 1 * topProfile x₀ x₁ x₂ y 0 v + c) =
      topProfile (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) c := by
    funext v; unfold topProfile; split_ifs <;> simp
  rw [hprof, eval_topProfile_eq hMA]; ring

end CurveLimitAndTransport

end IntegrableSystems.BHCC.GlobalO1LevelProp
