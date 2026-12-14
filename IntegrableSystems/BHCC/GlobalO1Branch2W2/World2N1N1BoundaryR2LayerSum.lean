module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2R1

/-!
# World II, stratum `(1,1)`: layer sums of `DA` and the full shape (R1) (lane N11H, step 3)

Lemma 15.1 of `docs/conjectures/o1-branch2-world2.md` for `r = 2`, completed:
`∇b*(midProf) = ψ′ e_s + β′ (e_{v₁} − e_{v₂})`, in the form of the gradient `DA = −α ∇b*` of the
slope at a layered pole point.

* `layeredGradA_layer_sums` (kernel-checked): at a generic pole point with `α(x₁, x₂, x₃) ≠ 0`,
  the weight-2 and weight-3 entries of `DA` sum to zero (the slope vanishes along the pole family
  when the weight-2 or weight-3 value moves; for weight 2 this uses `W₁(REV P) = 0`, i.e. the pole
  value `ψ` does not depend on `x₂`).
* **`layeredGradA_R1_shape_of_degHyp`** (kernel-checked): under the extra hypothesis of
  `HypN11PiFacetDegAt`, on a dense part of the generic pole family, `DA` vanishes off
  `{bot, s, v, b}` (`s = singV n₀'`, `{v, b}` the weight-2 pair) and `DA v = −DA b`: this is
  (R1) with `β′ = −DA v / α` and `ψ′ = −DA s / α`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2LayerSum

variable {K : Type*} [Field K]

/-! ### Private copies of the line cross identity (`World2S2PoleGeneric`) -/

private theorem eval_aeval_poly_ls {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem poly_wronskian_prop_ls [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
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

private theorem line_cross_ls [CharZero K]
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
    rw [eval_aeval_poly_ls]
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
  · obtain ⟨c, hc⟩ := poly_wronskian_prop_ls hpα0 pβ.natDegree pβ (le_refl _) hwr_poly
    have h1 : eval u β = c * eval u α := by
      have ha := congrArg (Polynomial.eval (u k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hu_eq] at ha
      exact ha
    have h2 : eval v β = c * eval v α := by
      have hb := congrArg (Polynomial.eval (v k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hv_eq] at hb
      exact hb
    rw [h1, h2]; ring

/-- `W₁(REV P) = 0` gives the `x₂`-Wronskian of `(α, γ)`. -/
private theorem wronskian1_gamma_of_rev_ls {P : MvPolynomial (Vertex 4) K}
    (hW1R : allDegAlpha (complementPoly P) * pderiv 1 (allDegBeta (complementPoly P)) -
      allDegBeta (complementPoly P) * pderiv 1 (allDegAlpha (complementPoly P)) = 0) :
    allDegAlpha P * pderiv 1 (allDegGamma P) - allDegGamma P * pderiv 1 (allDegAlpha P) = 0 := by
  have hpderiv_rev (G : MvPolynomial (Fin 3) K) :
      pderiv (1 : Fin 3) (rename Fin.rev G) = rename Fin.rev (pderiv 1 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
      fin_cases i <;> simp
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, hpderiv_rev, hpderiv_rev,
    ← map_mul, ← map_mul, ← map_sub] at hW1R
  exact (MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using hW1R)

private theorem eval_allDegA_ls (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- A path coefficient of a polynomial that vanishes along the whole line is zero. -/
private theorem sum_grad_eq_zero_of_line_ls [Infinite K] (F : MvPolynomial (Vertex 4) K)
    (W e : Vertex 4 → K) (h : ∀ ε : K, eval (fun v ↦ W v + ε * e v) F = 0) :
    ∑ v, e v * eval W (pderiv v F) = 0 := by
  have hp : path2R2 F W e 0 = 0 := by
    apply Polynomial.funext; intro ε
    rw [eval_path2R2, Polynomial.eval_zero]
    simpa using h ε
  rw [← (coeff_zero_one_path2R2 F W e 0).2, hp, Polynomial.coeff_zero]

/-- **Layer sums of `DA` at a generic pole point.** -/
theorem layeredGradA_layer_sums [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hW1R : allDegAlpha (complementPoly P) * pderiv 1 (allDegBeta (complementPoly P)) -
      allDegBeta (complementPoly P) * pderiv 1 (allDegAlpha (complementPoly P)) = 0)
    {x₀ x₁ x₂ x₃ : K} (hg : GenericPoleTriple P x₀ x₁ x₂)
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha P) ≠ 0) :
    (∑ v, (if Cube.weight v = 3 then (1 : K) else 0) * layeredGradA P x₀ x₁ x₂ x₃ v = 0) ∧
      ∑ v, (if Cube.weight v = 2 then (1 : K) else 0) * layeredGradA P x₀ x₁ x₂ x₃ v = 0 := by
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
  constructor
  · refine sum_grad_eq_zero_of_line_ls (pderiv top4V P) _ _ fun ε ↦ ?_
    have h := hpole.1 (x₃ + ε)
    rw [eval_topA] at h
    convert h using 2
    congr 1
    funext v
    by_cases h3 : Cube.weight v = 3
    · simp [topProfile, h3]
    · simp [topProfile, h3]
  · refine sum_grad_eq_zero_of_line_ls (pderiv top4V P) _ _ fun ε ↦ ?_
    -- the slope vanishes when the weight-2 value moves
    have hW1 := wronskian1_gamma_of_rev_ls hW1R
    have hcr := line_cross_ls 1 hW1 ![x₁, x₂, x₃] ![x₁, x₂ + ε, x₃]
      (by intro i hi; fin_cases i <;> simp_all)
    have hA0 := (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hg x₃).1
    rw [eval_allDegA_ls] at hA0
    have hA : eval ![x₀, x₁, x₂ + ε, x₃] (allDegA P) = 0 := by
      rw [eval_allDegA_ls]
      have h0 : eval ![x₁, x₂, x₃] (allDegAlpha P) *
          (eval ![x₁, x₂ + ε, x₃] (allDegAlpha P) * x₀ + eval ![x₁, x₂ + ε, x₃] (allDegGamma P)) =
          0 := by
        linear_combination hcr + eval ![x₁, x₂ + ε, x₃] (allDegAlpha P) * hA0
      exact (mul_eq_zero.mp h0).resolve_left hα
    rw [← (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ (x₂ + ε) x₃).1, eval_topA] at hA
    convert hA using 2
    congr 1
    funext v
    by_cases h2 : Cube.weight v = 2
    · simp [topProfile, h2]
    · simp [topProfile, h2]

private theorem eq_singV_ls : ∀ (n : Fin 4) (w : Vertex 4), Cube.weight w = 1 → w n = true →
    w = singV n := by
  decide

private theorem eq_lagW3_ls : ∀ (n : Fin 4) (w : Vertex 4), Cube.weight w = 3 → w n = false →
    w = lagW3 n := by
  decide

private theorem wt_lagW3_ls (n : Fin 4) : Cube.weight (lagW3 n) = 3 := by revert n; decide

private theorem lagW3_self_ls (n : Fin 4) : lagW3 n n = false := by revert n; decide

private theorem weight_cases_ls (w : Vertex 4) (hb : w ≠ bot4V) (ht : w ≠ top4V) :
    Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 := by
  revert w; decide

/-- **(R1) with layer sums on the generic pole family.** Under the extra hypothesis of
`HypN11PiFacetDegAt`, on a dense part of the generic pole family (`M ≠ 0`), `DA` vanishes at every
vertex outside `{bot, singV n₀', v, b}` and `DA v + DA b = 0`. -/
theorem layeredGradA_R1_shape_of_degHyp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hWR : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0) {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {v : Vertex 4} (hv : Cube.weight v = 2) (hv0 : v n₀ = false) (hv1 : v n₀' = true)
    (hGv : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ v = 0) :
    ∃ (b : Vertex 4) (c : MvPolynomial (Fin 3) K) (M : MvPolynomial (Fin 4) K),
      b ≠ v ∧ Cube.weight b = 2 ∧ b n₀ = false ∧ b n₀' = true ∧
      (∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = v ∨ u = b) ∧
      (∀ m : Fin 3 → K, homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc Q)) =
        C (MvPolynomial.eval m c) * (X v - X b) ^ 2) ∧
      (¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M = 0) ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = 0 ∧
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) Q = 0 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 ∧
        (∀ u, layeredGradG Q x₀ x₁ x₂ x₃ u = 0) ∧
        MvPolynomial.eval ![x₁, x₂, x₃] c ≠ 0 ∧
        (let φ := -layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V;
          eval (update (fun _ ↦ φ) n₀ 1) (topB Q x₁ x₂ x₃) *
              eval (update (fun _ ↦ φ) n₀ 0) (topA Q x₁ x₂ x₃) -
            eval (update (fun _ ↦ φ) n₀ 0) (topB Q x₁ x₂ x₃) *
              eval (update (fun _ ↦ φ) n₀ 1) (topA Q x₁ x₂ x₃) ≠ 0) ∧
        (∀ w : Vertex 4, w ≠ bot4V → w ≠ singV n₀' → w ≠ v → w ≠ b →
          layeredGradA Q x₀ x₁ x₂ x₃ w = 0) ∧
        layeredGradA Q x₀ x₁ x₂ x₃ v + layeredGradA Q x₀ x₁ x₂ x₃ b = 0 := by
  classical
  obtain ⟨b, c, M, hbv, hb2, hb0, hb1, hpair, hc, hM, hpt⟩ :=
    layeredGradA_R1_of_degHyp hQ hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' hv hv0 hv1 hGv
  refine ⟨b, c, M, hbv, hb2, hb0, hb1, hpair, hc, hM, fun x₀ x₁ x₂ x₃ hg hMx ↦ ?_⟩
  obtain ⟨hA0, hB0, hDA, hG, hcx, hW, hR1⟩ := hpt x₀ x₁ x₂ x₃ hg hMx
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcandR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hΔR : allDegDisc (complementPoly Q) = 0 := by
    rw [allDegDisc_complementPoly, hΔ, map_zero]
  have hW1R := (wronskian01_eq_zero_of_card_N_le_one hcandR.multiAffine hcandR.consistent hΔR
    hregR n₀' hother').2
  -- `α(x₁, x₂, x₃) ≠ 0`: `DA bot = α` at a generic pole point
  have hαx : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 := by
    rw [← (layeredGrad_bot_eq_of_genericPole hcand.multiAffine hΔ hWR hg).1]; exact hDA
  obtain ⟨h3, h2⟩ := layeredGradA_layer_sums hcand.multiAffine hΔ hWR hW1R hg hαx
  set DA := layeredGradA Q x₀ x₁ x₂ x₃
  -- off `V₀ ∩ V₁'` the entries vanish
  have hoff (w : Vertex 4) (hwb : w ≠ bot4V) (hw : ¬ (w n₀ = false ∧ w n₀' = true)) : DA w = 0 := by
    refine hR1 w hwb ?_
    by_cases h0 : w n₀ = true
    · exact Or.inl h0
    · right
      cases h1 : w n₀'
      · rfl
      · exact absurd ⟨by simpa using h0, h1⟩ hw
  -- the weight-3 entry at `lagW3 n₀`
  have hq : DA (lagW3 n₀) = 0 := by
    rw [Finset.sum_eq_single (lagW3 n₀)] at h3
    · simpa [wt_lagW3_ls] using h3
    · intro w _ hwq
      by_cases hw3 : Cube.weight w = 3
      · rw [if_pos hw3, one_mul]
        exact hoff w (fun h ↦ by rw [h] at hw3; exact absurd hw3 (by decide))
          (fun hh ↦ hwq (eq_lagW3_ls n₀ w hw3 hh.1))
      · rw [if_neg hw3, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hvb : DA v + DA b = 0 := by
    rw [Finset.sum_eq_add v b (Ne.symm hbv)] at h2
    · simpa [hv, hb2] using h2
    · intro w _ ⟨hwv, hwb⟩
      by_cases hw2 : Cube.weight w = 2
      · rw [if_pos hw2, one_mul]
        exact hoff w (fun h ↦ by rw [h] at hw2; exact absurd hw2 (by decide))
          (fun hh ↦ (hpair w hw2 hh.1 hh.2).elim hwv hwb)
      · rw [if_neg hw2, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hA0, hB0, hDA, hG, hcx, hW, fun w hwb hws hwv hwbb ↦ ?_, hvb⟩
  by_cases hin : w n₀ = false ∧ w n₀' = true
  · by_cases hwt : w = top4V
    · exact hR1 w hwb (Or.inl (by rw [hwt]))
    rcases weight_cases_ls w hwb hwt with h1 | h2' | h3'
    · exact absurd (eq_singV_ls n₀' w h1 hin.2) hws
    · rcases hpair w h2' hin.1 hin.2 with h | h
      · exact absurd h hwv
      · exact absurd h hwbb
    · rw [eq_lagW3_ls n₀ w h3' hin.1]; exact hq
  · exact hoff w hwb hin

end R2LayerSum

end IntegrableSystems.BHCC.GlobalO1Branch2W2
