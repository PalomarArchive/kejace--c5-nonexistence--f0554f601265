module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Hess

/-!
# World II, stratum `(1,1)`: second-order paths (lane N11H, step 2)

Step (2) of the plan for `HypN11PiFacetDegAt` (`World2N1N1BoundaryR1Main`), §15.2 of
`docs/conjectures/o1-branch2-world2.md`.

* `path2R2 F W σ τ`: the polynomial `ε ↦ F(W + ε σ + ε² τ)`; `coeff_zero_path2R2`,
  `coeff_one_path2R2`, `coeff_two_path2R2`: its coefficients of order `0, 1, 2` (value, gradient,
  gradient against `τ` plus the order-2 part along `σ`).
* `coeff_path2R2_eq_eval_homogPartBT`: the order-`k` coefficient along a line is the degree-`k`
  part of the shifted polynomial at `σ`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Path

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `ε ↦ F(W + ε σ + ε² τ)`. -/
def path2R2 (F : MvPolynomial ι K) (W σ τ : ι → K) : Polynomial K :=
  aeval (fun v ↦ Polynomial.C (W v) + Polynomial.C (σ v) * Polynomial.X +
    Polynomial.C (τ v) * Polynomial.X ^ 2) F

theorem eval_path2R2 (F : MvPolynomial ι K) (W σ τ : ι → K) (ε : K) :
    (path2R2 F W σ τ).eval ε = eval (fun v ↦ W v + ε * σ v + ε ^ 2 * τ v) F := by
  unfold path2R2
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, Polynomial.eval_mul, ih, aeval_X, eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring

private theorem path2R2_mul_X (p : MvPolynomial ι K) (v : ι) (W σ τ : ι → K) :
    path2R2 (p * X v) W σ τ = path2R2 p W σ τ *
      (Polynomial.C (W v) + Polynomial.C (σ v) * Polynomial.X ^ 1 +
        Polynomial.C (τ v) * Polynomial.X ^ 2) := by
  simp [path2R2, map_mul, aeval_X]

private theorem coeff_mul_quad (q : Polynomial K) (w s t : K) :
    (q * (Polynomial.C w + Polynomial.C s * Polynomial.X ^ 1 +
        Polynomial.C t * Polynomial.X ^ 2)).coeff 0 = q.coeff 0 * w ∧
    (q * (Polynomial.C w + Polynomial.C s * Polynomial.X ^ 1 +
        Polynomial.C t * Polynomial.X ^ 2)).coeff 1 = q.coeff 1 * w + q.coeff 0 * s ∧
    (q * (Polynomial.C w + Polynomial.C s * Polynomial.X ^ 1 +
        Polynomial.C t * Polynomial.X ^ 2)).coeff 2 =
      q.coeff 2 * w + q.coeff 1 * s + q.coeff 0 * t := by
  have e : q * (Polynomial.C w + Polynomial.C s * Polynomial.X ^ 1 +
      Polynomial.C t * Polynomial.X ^ 2) =
      q * Polynomial.C w + q * Polynomial.C s * Polynomial.X ^ 1 +
        q * Polynomial.C t * Polynomial.X ^ 2 := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] <;>
    norm_num

/-- Order `0` and `1` of `F(W + ε σ + ε² τ)`. -/
theorem coeff_zero_one_path2R2 (F : MvPolynomial ι K) (W σ τ : ι → K) :
    (path2R2 F W σ τ).coeff 0 = eval W F ∧
      (path2R2 F W σ τ).coeff 1 = ∑ v, σ v * eval W (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [path2R2, Polynomial.coeff_C]
  | add p q hp hq =>
    simp only [path2R2, map_add, Polynomial.coeff_add] at hp hq ⊢
    rw [hp.1, hq.1, hp.2, hq.2, ← Finset.sum_add_distrib]
    refine ⟨rfl, Finset.sum_congr rfl fun v _ ↦ by ring⟩
  | mul_X p v ih =>
    rw [path2R2_mul_X]
    obtain ⟨c0, c1, -⟩ := coeff_mul_quad (path2R2 p W σ τ) (W v) (σ v) (τ v)
    rw [c0, c1, ih.1, ih.2]
    refine ⟨by simp, ?_⟩
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
    rw [Finset.sum_mul]
    have hs : ∑ u, σ u * (eval W p * eval W (Pi.single (M := fun _ ↦ MvPolynomial ι K) u 1 v)) =
        eval W p * σ v := by
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro u _ hu; simp [Pi.single_apply, Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [← hs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Order `2` of `F(W + ε σ + ε² τ)`: the gradient against `τ` plus the order-2 part along `σ`. -/
theorem coeff_two_path2R2 (F : MvPolynomial ι K) (W σ τ : ι → K) :
    (path2R2 F W σ τ).coeff 2 = ∑ v, τ v * eval W (pderiv v F) + (path2R2 F W σ 0).coeff 2 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [path2R2, Polynomial.coeff_C]
  | add p q hp hq =>
    simp only [path2R2, map_add, Polynomial.coeff_add] at hp hq ⊢
    rw [hp, hq]
    simp only [Derivation.map_add, map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p v ih =>
    rw [path2R2_mul_X, path2R2_mul_X]
    obtain ⟨-, -, c2⟩ := coeff_mul_quad (path2R2 p W σ τ) (W v) (σ v) (τ v)
    obtain ⟨-, -, c2'⟩ := coeff_mul_quad (path2R2 p W σ 0) (W v) (σ v) ((0 : ι → K) v)
    rw [c2, c2', ih, (coeff_zero_one_path2R2 p W σ τ).1, (coeff_zero_one_path2R2 p W σ τ).2,
      (coeff_zero_one_path2R2 p W σ 0).1, (coeff_zero_one_path2R2 p W σ 0).2]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
    have hs : ∑ u, τ u * (eval W p * eval W (Pi.single (M := fun _ ↦ MvPolynomial ι K) u 1 v)) =
        eval W p * τ v := by
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hsplit : ∑ u, τ u * (eval W p * eval W (Pi.single (M := fun _ ↦ MvPolynomial ι K) u 1 v) +
        W v * eval W (pderiv u p)) = eval W p * τ v + (∑ u, τ u * eval W (pderiv u p)) * W v := by
      rw [← hs, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsplit]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    ring

/-! ### Along a line: degree-`k` parts of the shifted polynomial -/

private theorem path2R2_zero_eq_aeval_shift (F : MvPolynomial ι K) (W σ : ι → K) :
    path2R2 F W σ 0 = aeval (fun v ↦ Polynomial.C (σ v) * Polynomial.X) (shiftPolyBT W F) := by
  unfold path2R2 shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p v ih =>
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero] at ih ⊢
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, map_add, aeval_C, ih]
    simp only [Polynomial.algebraMap_eq]
    ring

private theorem homogPartBT_add_h (k : ℕ) (p q : MvPolynomial ι K) :
    homogPartBT k (p + q) = homogPartBT k p + homogPartBT k q := by
  ext s
  simp only [coeff_homogPartBT, MvPolynomial.coeff_add]
  split_ifs <;> simp

private theorem homogPartBT_monomial_h (k : ℕ) (s : ι →₀ ℕ) (c : K) :
    homogPartBT k (monomial s c) = if s.sum (fun _ e ↦ e) = k then monomial s c else 0 := by
  ext t
  rw [coeff_homogPartBT, coeff_monomial]
  by_cases hst : s = t
  · subst hst; split_ifs <;> simp_all
  · split_ifs <;> simp_all [coeff_monomial]

private theorem coeff_aeval_line_h (G : MvPolynomial ι K) (σ : ι → K) (k : ℕ) :
    (aeval (fun v ↦ Polynomial.C (σ v) * Polynomial.X) G).coeff k =
      eval σ (homogPartBT k G) := by
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [aeval_monomial, homogPartBT_monomial_h]
    have hprod : (s.prod fun v e ↦ (Polynomial.C (σ v) * Polynomial.X) ^ e) =
        Polynomial.C (s.prod fun v e ↦ σ v ^ e) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
      simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow,
        map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rw [eval_monomial]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, homogPartBT_add_h, map_add]

/-- Along a line, the order-`k` coefficient of `F(W + ε σ)` is the degree-`k` part of
`F(X + W)` evaluated at `σ`. -/
theorem coeff_path2R2_eq_eval_homogPartBT (F : MvPolynomial ι K) (W σ : ι → K) (k : ℕ) :
    (path2R2 F W σ 0).coeff k = eval σ (homogPartBT k (shiftPolyBT W F)) := by
  rw [path2R2_zero_eq_aeval_shift, coeff_aeval_line_h]

end R2Path

section R2HessId

variable {K : Type*} [Field K]

private theorem coeff_two_mul_h (p q : Polynomial K) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ]
  ring

private theorem path2R2_mul_h (p q : MvPolynomial (Vertex 4) K) (W σ τ : Vertex 4 → K) :
    path2R2 (p * q) W σ τ = path2R2 p W σ τ * path2R2 q W σ τ := by
  simp [path2R2, map_mul]

private theorem path2R2_add_h (p q : MvPolynomial (Vertex 4) K) (W σ τ : Vertex 4 → K) :
    path2R2 (p + q) W σ τ = path2R2 p W σ τ + path2R2 q W σ τ := by
  simp [path2R2, map_add]

private theorem eq_bot4V_of_weight_zero_p (v : Vertex 4) (h0 : Cube.weight v = 0) :
    v = bot4V := by
  revert v h0; decide

private theorem eq_top4V_of_weight_four_p (v : Vertex 4) (h4 : Cube.weight v = 4) :
    v = top4V := by
  revert v h4; decide

theorem topProfile_eq_midProf_of_ne (x₀ x₁ x₂ x₃ t : K) {v : Vertex 4} (hb : v ≠ bot4V)
    (ht : v ≠ top4V) : topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t v = midProf ![x₁, x₂, x₃] v := by
  have hle := Cube.CountingCompletion.weight_le v
  have hw0 : Cube.weight v ≠ 0 := fun h0 ↦ hb (eq_bot4V_of_weight_zero_p v h0)
  have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ ht (eq_top4V_of_weight_four_p v h4)
  have hcases : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  unfold midProf weightFin5
  rcases hcases with h | h | h <;> simp [topProfile, h]

/-- The shift of a polynomial free of the bottom and top variables depends only on the base point
off those two vertices. -/
theorem shiftPolyBT_eq_of_bot_top {F : MvPolynomial (Vertex 4) K}
    (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0) {f g : Vertex 4 → K}
    (hfg : ∀ v, v ≠ bot4V → v ≠ top4V → f v = g v) : shiftPolyBT f F = shiftPolyBT g F := by
  unfold shiftPolyBT
  have h1 := eval₂_eq_of_degreeOf_zero_bt (C : K →+* MvPolynomial (Vertex 4) K) hb
    (f := fun v ↦ X v + C (f v)) (g := update (fun v ↦ X v + C (f v)) bot4V (X bot4V + C (g bot4V)))
    (fun w hw ↦ by rw [update_of_ne hw])
  have h2 := eval₂_eq_of_degreeOf_zero_bt (C : K →+* MvPolynomial (Vertex 4) K) ht
    (f := update (fun v ↦ X v + C (f v)) bot4V (X bot4V + C (g bot4V)))
    (g := fun v ↦ X v + C (g v)) (fun w hw ↦ by
      by_cases hwb : w = bot4V
      · subst hwb; simp
      · rw [update_of_ne hwb, hfg w hwb hw])
  exact h1.trans h2

/-- **The second derivative of the grand identity (Hessian identity).** At a layered zero
`W = (x₀, x₁, x₂, x₃)` of the top pair at which `G = layeredGradG P` vanishes at every vertex and
`α = DA bot ≠ 0`, put `φ = −DB bot / DA bot` and `W_φ = W` with top value `φ`. For every direction
`σ` with no top component and `DA · σ = 0`, the order-2 coefficient of `P(W_φ + ε σ)`, times `α`,
is the order-2 part of `botTopDisc P` at `midProf (x₁, x₂, x₃)` evaluated at `σ`:
`α · ½ σᵀ Hess P(W_φ) σ = ½ σᵀ Hess(botTopDisc P) σ`. -/
theorem layered_hessian_identity {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hG : ∀ v, layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (σ : Vertex 4 → K) (hσt : σ top4V = 0)
    (hσA : ∑ v, σ v * layeredGradA P x₀ x₁ x₂ x₃ v = 0) :
    layeredGradA P x₀ x₁ x₂ x₃ bot4V *
        (path2R2 P (update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) top4V
          (-layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V)) σ 0).coeff 2 =
      eval σ (homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P))) := by
  classical
  set W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hαdef
  set φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / α with hφ
  set Wφ := update W top4V φ with hWφ
  have hWt : W top4V = 0 := by rw [hW, topProfile_top4V]
  have hupd0 : update W top4V 0 = W := by rw [← hWt, update_eq_self]
  -- evaluation at `W_φ` of a polynomial of degree at most one in the top variable
  have hevφ (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V ≤ 1) :
      eval Wφ F = φ * eval W (pderiv top4V F) + eval W F := by
    have := eval_update_of_degreeOf_le_one hF W φ
    rw [hupd0] at this; exact this
  have hevφ0 (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
      eval Wφ F = eval W F := by
    rw [hevφ F (by omega), pderiv_eq_zero_of_notMem_vars (fun hm ↦
      mem_vars_iff_degreeOf_ne_zero.mp hm hF), map_zero, mul_zero, zero_add]
  have hAtop : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hAv (v : Vertex 4) : (pderiv v (pderiv top4V P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq hAtop)
  -- `∇P(W_φ) = 0`
  have hgrad (v : Vertex 4) : eval Wφ (pderiv v P) = 0 := by
    rw [hevφ _ ((pderiv_degreeOf_le_bt _ _ _).trans (hMA top4V)), pderiv_comm_bt]
    have hGv := hG v
    unfold layeredGradG at hGv
    change φ * layeredGradA P x₀ x₁ x₂ x₃ v + layeredGradB P x₀ x₁ x₂ x₃ v = 0
    rw [hφ]
    field_simp
    linear_combination hGv
  have hP0 : eval Wφ P = 0 := by
    rw [hevφ P (hMA top4V), hA0, hB0, mul_zero, add_zero]
  -- the grand identity along the path
  have hgi := congrArg (fun F ↦ (path2R2 F Wφ σ 0).coeff 2) (botTop_grand_identity hMA)
  simp only [path2R2_mul_h, path2R2_add_h, Polynomial.coeff_add, coeff_two_mul_h] at hgi
  have c0 := fun F ↦ (coeff_zero_one_path2R2 F Wφ σ 0).1
  have c1 := fun F ↦ (coeff_zero_one_path2R2 F Wφ σ 0).2
  rw [c0, c1, c0 P, c1 P, c0, c1, c0, c1] at hgi
  -- the terms
  have hP1 : ∑ v, σ v * eval Wφ (pderiv v P) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hgrad, mul_zero]
  have hA0' : eval Wφ (pderiv top4V P) = 0 := by rw [hevφ0 _ hAtop, hA0]
  have hA1 : ∑ v, σ v * eval Wφ (pderiv v (pderiv top4V P)) = 0 := by
    rw [← hσA]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hevφ0 _ (hAv v)]; rfl
  have hc11 : eval Wφ (botTopC11 P) = α := by
    unfold botTopC11
    rw [hevφ0 _ (hAv bot4V)]; rfl
  rw [hP0, hP1, hA0', hA1, hgrad bot4V, hc11] at hgi
  rw [coeff_path2R2_eq_eval_homogPartBT (botTopDisc P)] at hgi
  have hshift : shiftPolyBT Wφ (botTopDisc P) = shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P) :=
    shiftPolyBT_eq_of_bot_top (botTopDisc_deg_bot_top hMA).1 (botTopDisc_deg_bot_top hMA).2
      fun v hb ht ↦ by rw [hWφ, update_of_ne ht, hW, topProfile_eq_midProf_of_ne x₀ x₁ x₂ x₃ 0 hb ht]
  rw [hshift] at hgi
  linear_combination hgi

end R2HessId

end IntegrableSystems.BHCC.GlobalO1Branch2W2
