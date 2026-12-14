module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N1

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Unified All-Degree `r ≥ 2` Rigidity (`World2S2FlatBotRevN1R2Rigid`)

Pure algebraic rigidity for ANY homogeneous polynomial `H : MvPolynomial (Vertex 4) K` (of ANY
degree `k : ℕ`, with `H.degreeOf top4V = 0`, `∀ v ≠ lagW3 n₀, H.degreeOf v ≤ 1`, and
`barMap (lagW3 n₀) H = 0`) satisfying the three unified `r ≥ 2` identities from `xShift0 R x s`:

1. **Same-group linear invariance `(1)`:** `eval (phiE1 n₀ φ₀ a b j η) H = eval (phiE1 n₀ φ₀ a b j' η) H`
   whenever `j.succAbove n₀ = j'.succAbove n₀`.
2. **Different-group 2nd-difference invariance `(2)`:** `Δ_{va} Δ_{vb} [H(phiE1 j) - H(phiE1 k)] = 0`
   whenever `m₁ := j.succAbove n₀ ≠ k.succAbove n₀ =: m₂`, `va` is supported on `{M | M m₁ = true}`,
   and `vb` is supported on `{M | M m₂ = true}`.
3. **`λ¹` (`s → ∞`) derivative identity `(3')`:**
   `∑ q, eval (phiE1 j η) (pderiv (lagW3 q) H) * eval (lowEta η (j.succAbove q)) Dr`
   is invariant across same-group faces `j, j'`, for a nonzero `Dr` supported on
   `{v | v n₀ = false ∧ (Cube.weight v = 1 ∨ Cube.weight v = 2)}`, invariant under weight-2
   translation, and vanishing when all weight-2 coordinates vanish.

Both **`rigid_revN1_r2_n0_zero`** (`n₀ = 0`) and **`rigid_revN1_r2_n0_one`** (`n₀ = 1`) conclude
`H = 0` for ALL `(φ₀ ≠ 0, a, b)`, ALL `Dr ≠ 0`, and ALL degrees `k : ℕ` without any case split on
`r = 2` vs `r ≥ 3` or `(a, b)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Definitions & Elementary Polynomial Helpers -/

/-- The three weight-2 vertices `v` with `v n₀ = false`, ordered explicitly. -/
def w2Triple (n₀ : Fin 4) : V4 × V4 × V4 :=
  if n₀ = 0 then (vx4 [1,2], vx4 [1,3], vx4 [2,3])
  else if n₀ = 1 then (vx4 [0,2], vx4 [0,3], vx4 [2,3])
  else if n₀ = 2 then (vx4 [0,1], vx4 [0,3], vx4 [1,3])
  else (vx4 [0,1], vx4 [0,2], vx4 [1,2])

/-- The linear `E₁` first-order lower solve on face `m : Fin 5`. -/
def thE1 (n₀ : Fin 4) (φ₀ a b : K) (m : Fin 5) (η : V5 → K) : K :=
  let (u₀, u₁, u₂) := w2Triple n₀
  φ₀ * η (lo m (lagW3 n₀)) + a * η (lo m u₀) + b * η (lo m u₁) - (a + b) * η (lo m u₂)

/-- The upper-face linear evaluation map `phiE1 n₀ φ₀ a b j η : V4 → K`. -/
def phiE1 (n₀ : Fin 4) (φ₀ a b : K) (j : Fin 5) (η : V5 → K) : V4 → K :=
  PoleJetGood.mt (fun e ↦ e) (thE1 n₀ φ₀ a b) j η

/-- The 2nd finite difference `Δ_{va} Δ_{vb} f(η)` on `V5 → K`. -/
def diff2V5 (f : (V5 → K) → K) (η va vb : V5 → K) : K :=
  f (fun M ↦ η M + va M + vb M) - f (fun M ↦ η M + va M) - f (fun M ↦ η M + vb M) + f η

private theorem degreeOf_eq_zero_of_pderiv_eq_zero_r2 [CharZero K]
    {F : MvPolynomial V4 K} {u : V4} (h : pderiv u F = 0) : F.degreeOf u = 0 := by
  classical
  by_contra hne
  have hpos : 0 < F.degreeOf u := Nat.pos_of_ne_zero hne
  rw [degreeOf_eq_sup] at hpos
  obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ F.support, 0 < m u := by
    by_contra hall; push Not at hall
    have hle : F.support.sup (fun m ↦ m u) ≤ 0 := Finset.sup_le fun m hm ↦ hall m hm
    omega
  have hcoef := congrArg (fun p : MvPolynomial V4 K ↦ p.coeff (m - Finsupp.single u 1)) h
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_pderiv] at hcoef
  have hadd : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
    ext v; by_cases hv : v = u
    · subst hv; simp; omega
    · simp [hv]
  rw [hadd] at hcoef
  have hmu : (m u : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : F.coeff m ≠ 0 := mem_support_iff.mp hm
  have hnat : ((m - Finsupp.single u 1 : V4 →₀ ℕ) u) + 1 = m u := by simp; omega
  rw [show (((m - Finsupp.single u 1 : V4 →₀ ℕ) u : K) + 1) = (m u : K) by exact_mod_cast hnat] at hcoef
  exact mul_ne_zero hm_ne hmu hcoef

private theorem eval_pderiv_eq_zero_of_shift_const_r2 [Infinite K]
    {F : MvPolynomial V4 K} {base : V4 → K} {v : V4}
    (hconst : ∀ t : K, eval (update base v (base v + t)) F = eval base F) :
    eval base (pderiv v F) = 0 := by
  let G : MvPolynomial V4 K := F - C (eval base F)
  have hG : ∀ t : K, eval (update base v t) G = 0 := fun t ↦ by
    dsimp only [G]; rw [map_sub, eval_C, sub_eq_zero]
    have h := hconst (t - base v)
    rwa [add_sub_cancel] at h
  have hpd := eval_pderiv_eq_zero_of_line_zero hG
  dsimp only [G] at hpd
  rwa [map_sub, pderiv_C, sub_zero] at hpd

private theorem eval_pderiv_pderiv_eq_zero_of_diff2 [Infinite K]
    {F : MvPolynomial V4 K} {y : V4 → K} {u v : V4} (huv : u ≠ v) (hdu : F.degreeOf u ≤ 1)
    {c : K} (hc : c ≠ 0)
    (hdiff : ∀ ta tb : K,
      eval (update (update y u (y u + c * ta)) v (y v + tb)) F -
      eval (update y u (y u + c * ta)) F -
      eval (update y v (y v + tb)) F +
      eval y F = 0) :
    eval y (pderiv v (pderiv u F)) = 0 := by
  have hline : ∀ tb : K, eval (update y v (y v + tb)) (pderiv u F) = eval y (pderiv u F) := by
    intro tb
    have hd := hdiff (1 / c) tb
    rw [mul_div_cancel₀ 1 hc] at hd
    have h1 := eval_update_of_degreeOf_le_one hdu (update y v (y v + tb)) (y u + 1)
    have h2 := eval_update_of_degreeOf_le_one hdu (update y v (y v + tb)) (y u)
    have hupd_comm : update (update y u (y u + 1)) v (y v + tb) =
        update (update y v (y v + tb)) u (y u + 1) := update_comm huv _ _ y
    have hupd_self : update (update y v (y v + tb)) u (y u) = update y v (y v + tb) := by
      rw [← update_of_ne huv (y v + tb) y, update_eq_self]
    rw [hupd_comm] at hd
    rw [hupd_self] at h2
    have h3 := eval_update_of_degreeOf_le_one hdu y (y u + 1)
    have h4 := eval_update_of_degreeOf_le_one hdu y (y u)
    rw [update_eq_self] at h4
    linear_combination hd - (h1 - h2) + (h3 - h4)
  exact eval_pderiv_eq_zero_of_shift_const_r2 hline

private theorem eval_eq_of_deg0_outside_r2 {F : MvPolynomial V4 K} {S : Finset V4}
    (hdeg : ∀ v, v ∉ S → F.degreeOf v = 0) {y₁ y₂ : V4 → K}
    (hagree : ∀ v ∈ S, y₁ v = y₂ v) : eval y₁ F = eval y₂ F := by
  rw [F.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  have hvS : v ∈ S := by
    by_contra hn
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf v hm).trans_eq (hdeg v hn)
    omega
  rw [hagree v hvS]

private theorem eval_eq_zero_of_eval_on_top0 [Infinite K] {F : MvPolynomial V4 K}
    (htop : F.degreeOf top4V = 0) (h0 : ∀ y : V4 → K, y top4V = 0 → eval y F = 0) : F = 0 := by
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  have heq : eval y F = eval (update y top4V 0) F :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop fun u hu ↦ (update_of_ne hu _ _).symm
  rw [heq]
  exact h0 _ (update_self _ _ _)

private theorem eval_Dr_eq_zero_of_w2_n0_false_zero {n₀ : Fin 4} {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0)
    {y : V4 → K} (hy : ∀ v : V4, Cube.weight v = 2 → v n₀ = false → y v = 0) :
    eval y Dr = 0 := by
  let y' : V4 → K := fun v ↦ if v n₀ = false then y v else 0
  have heq : eval y Dr = eval y' Dr := by
    refine eval_eq_of_deg0_outside_r2 (S := Finset.univ.filter fun v : V4 ↦ v n₀ = false) ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine hDr_deg v (Or.inl ?_)
      cases h : v n₀
      · exact absurd h hv
      · rfl
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [y', hv]
  rw [heq]
  refine hDr_w2 y' fun v hv ↦ ?_
  dsimp only [y']
  by_cases hn : v n₀ = false
  · rw [ite_eq_left hn]; exact hy v hv hn
  · rw [ite_eq_right hn]

/-! ### 2. Weight-3 Scaling Lemma for `(3')` -/

private def scaleWt3 (η : V5 → K) (t : K) : V5 → K :=
  fun M ↦ if Cube.weight M = 3 then t * η M else η M

private theorem coeff_homog_lin_top {G : MvPolynomial V4 K} {d : ℕ}
    (hhom : G.IsHomogeneous d) (a b : V4 → K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) G).coeff d =
      eval a G := by
  have hsum : G = ∑ m ∈ G.support, monomial m (G.coeff m) := G.as_sum
  conv_lhs => rw [hsum, eval₂_sum, Polynomial.finsetSum_coeff]
  conv_rhs => rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdegm : m.sum (fun _ e ↦ e) = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval_monomial, Polynomial.coeff_C_mul]
  congr 1
  have hprod : ∀ (s : Finset V4),
      (∏ v ∈ s, (Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) ^ (m v)).natDegree ≤
        ∑ v ∈ s, m v ∧
      (∏ v ∈ s, (Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) ^ (m v)).coeff
        (∑ v ∈ s, m v) = ∏ v ∈ s, a v ^ m v := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hvs ih =>
      rw [Finset.prod_insert hvs, Finset.sum_insert hvs, Finset.prod_insert hvs]
      have hpow : ∀ n : ℕ,
          ((Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) ^ n).natDegree ≤ n ∧
          ((Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) ^ n).coeff n = a v ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, pow_succ]
          have hlin : (Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hlc : (Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)).coeff 1 = a v := by
            simp [Polynomial.coeff_C, Polynomial.coeff_X]
          constructor
          · exact (Polynomial.natDegree_mul_le).trans (add_le_add ihn.1 hlin)
          · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ihn.1 hlin, ihn.2, hlc]
      obtain ⟨h1, h2⟩ := hpow (m v)
      constructor
      · exact (Polynomial.natDegree_mul_le).trans (add_le_add h1 ih.1)
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, h2, ih.2]
  have h := (hprod m.support).2
  have hsum_eq : ∑ v ∈ m.support, m v = d := hdegm
  rw [hsum_eq] at h
  exact h

private theorem eval_poly_lin (G : MvPolynomial V4 K) (a b : V4 → K) (t : K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (a v) * Polynomial.X + Polynomial.C (b v)) G).eval t =
      eval (fun v ↦ t * a v + b v) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, map_mul, eval_X, ih]
    ring

private theorem pderiv_isHomogeneous_r2 {F : MvPolynomial V4 K} {k : ℕ}
    (hhom : F.IsHomogeneous k) (u : V4) : (pderiv u F).IsHomogeneous (k - 1) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hne : F.coeff (s + Finsupp.single u 1) ≠ 0 := left_ne_zero_of_mul hs
  have hsum : (s + Finsupp.single u 1).sum (fun _ e ↦ e) = k := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom hne
  have hadd : (s + Finsupp.single u 1).sum (fun _ e ↦ e) =
      s.sum (fun _ e ↦ e) + (Finsupp.single u 1).sum (fun _ e ↦ e) :=
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [hadd, Finsupp.sum_single_index rfl] at hsum
  simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
    (show s.sum (fun _ e ↦ e) = k - 1 by omega)

private def phiE1Wt3 (n₀ : Fin 4) (φ₀ : K) (j : Fin 5) (η : V5 → K) : V4 → K :=
  fun v ↦
    if v = top4V then 0
    else if Cube.weight v = 3 then φ₀ * η (lo (j.succAbove (lagIdx v)) (lagW3 n₀))
    else if Cube.weight v = 2 then η (up j v)
    else 0

private def phiE1Low (n₀ : Fin 4) (a b : K) (j : Fin 5) (η : V5 → K) : V4 → K :=
  fun v ↦
    let (u₀, u₁, u₂) := w2Triple n₀
    if v = top4V then 0
    else if Cube.weight v = 3 then
      a * η (lo (j.succAbove (lagIdx v)) u₀) + b * η (lo (j.succAbove (lagIdx v)) u₁) -
        (a + b) * η (lo (j.succAbove (lagIdx v)) u₂)
    else if Cube.weight v = 2 then 0
    else η (up j v)

private theorem wt_lo_lagW3_r2 (m : Fin 5) (n₀ : Fin 4) :
    Cube.weight (lo m (lagW3 n₀)) = 3 := by revert m n₀; decide

private theorem wt_lo_w2Triple_r2 (n₀ : Fin 4) (m : Fin 5) :
    Cube.weight (lo m (w2Triple n₀).1) = 2 ∧
    Cube.weight (lo m (w2Triple n₀).2.1) = 2 ∧
    Cube.weight (lo m (w2Triple n₀).2.2) = 2 := by
  revert n₀ m; decide

private theorem wt_up_r2 (j : Fin 5) (v : V4) :
    Cube.weight (up j v) = Cube.weight v + 1 := by revert j v; decide

private theorem wt_lo_eq_r2 (m : Fin 5) (v : V4) :
    Cube.weight (Fin.insertNth m false v : V5) = Cube.weight v := by revert m v; decide

private theorem eq_bot4V_of_wt0_r2 (v : V4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_r2 (v : V4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem phiE1_scaleWt3 (n₀ : Fin 4) (φ₀ a b : K) (j : Fin 5) (η : V5 → K) (t : K) :
    phiE1 n₀ φ₀ a b j (scaleWt3 η t) =
      fun v ↦ t * phiE1Wt3 n₀ φ₀ j η v + phiE1Low n₀ a b j η v := by
  funext v
  unfold phiE1 PoleJetGood.mt thE1 phiE1Wt3 phiE1Low scaleWt3
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases htop : v = top4V
  · subst htop; simp
  · simp only [htop, ite_false]
    by_cases hw3 : Cube.weight v = 3
    · simp only [hw3, ite_true]
      obtain ⟨hw0, hw1, hw2⟩ := wt_lo_w2Triple_r2 n₀ (j.succAbove (lagIdx v))
      have hw3' := wt_lo_lagW3_r2 (j.succAbove (lagIdx v)) n₀
      rw [ite_eq_left hw3', ite_eq_right (by omega : Cube.weight (lo _ (w2Triple n₀).1) ≠ 3),
        ite_eq_right (by omega : Cube.weight (lo _ (w2Triple n₀).2.1) ≠ 3),
        ite_eq_right (by omega : Cube.weight (lo _ (w2Triple n₀).2.2) ≠ 3)]
      ring
    · simp only [hw3, ite_false]
      by_cases hw2 : Cube.weight v = 2
      · simp only [hw2, ite_true]
        have hup3 : Cube.weight (up j v) = 3 := by rw [wt_up_r2, hw2]
        rw [ite_eq_left hup3]; ring
      · simp only [hw2, ite_false]
        have hupne : Cube.weight (up j v) ≠ 3 := by rw [wt_up_r2]; omega
        rw [ite_eq_right hupne]; ring

private theorem eval_lowEta_scaleWt3_eq {n₀ : Fin 4} {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (η : V5 → K) (m : Fin 5) (t : K) :
    eval (lowEta (scaleWt3 η t) m) Dr = eval (lowEta η m) Dr := by
  refine eval_eq_of_deg0_outside_r2
    (S := Finset.univ.filter fun v : V4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
    have hle := Cube.CountingCompletion.weight_le v
    refine hDr_deg v ?_
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h0 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl (eq_bot4V_of_wt0_r2 v h0)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (eq_top4V_of_wt4_r2 v h4)))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvt : v ≠ top4V := by rintro rfl; rcases hv with h | h <;> revert h <;> decide
    unfold lowEta scaleWt3
    rw [ite_eq_right hvt, ite_eq_right hvt]
    rw [ite_eq_right (by rw [wt_lo_eq_r2]; omega)]

private theorem dt_wt3_of_dt [Infinite K]
    {n₀ : Fin 4} {φ₀ a b : K} {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    {H : MvPolynomial V4 K} {k : ℕ} (hHhom : H.IsHomogeneous k)
    (hdt : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove n₀ = j'.succAbove n₀ →
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j.succAbove q)) Dr =
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j' η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j'.succAbove q)) Dr)
    (η : V5 → K) (j j' : Fin 5) (hjj : j.succAbove n₀ = j'.succAbove n₀) :
    ∑ q : Fin 4, eval (phiE1Wt3 n₀ φ₀ j η) (pderiv (lagW3 q) H) *
        eval (lowEta η (j.succAbove q)) Dr =
    ∑ q : Fin 4, eval (phiE1Wt3 n₀ φ₀ j' η) (pderiv (lagW3 q) H) *
        eval (lowEta η (j'.succAbove q)) Dr := by
  let polyOf (i : Fin 5) : Polynomial K :=
    ∑ q : Fin 4,
      eval₂ Polynomial.C (fun v ↦
        Polynomial.C (phiE1Wt3 n₀ φ₀ i η v) * Polynomial.X +
          Polynomial.C (phiE1Low n₀ a b i η v)) (pderiv (lagW3 q) H) *
        Polynomial.C (eval (lowEta η (i.succAbove q)) Dr)
  have hpeq : polyOf j = polyOf j' := by
    apply Polynomial.funext; intro t
    have h1 := hdt (scaleWt3 η t) j j' hjj
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      eval_poly_lin]
    simp only [phiE1_scaleWt3, eval_lowEta_scaleWt3_eq hDr_deg] at h1
    exact h1
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff (k - 1)) hpeq
  simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C] at hc
  refine Eq.trans ?_ (hc.trans ?_)
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_homog_lin_top (pderiv_isHomogeneous_r2 hHhom (lagW3 q))]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_homog_lin_top (pderiv_isHomogeneous_r2 hHhom (lagW3 q))]

/-! ### 3. `n₀ = 0` All-Degree Rigidity (`rigid_revN1_r2_n0_zero`) -/

private def lift0_n0 (φ₀ : K) (y : V4 → K) (M : V5) : K :=
  if M 0 = true then y (Fin.removeNth 0 M)
  else if M = vx5 [2,3,4] then y (vx4 [1,2,3]) / φ₀
  else if M = vx5 [1,3,4] then y (vx4 [0,2,3]) / φ₀
  else if M = vx5 [1,2,4] then y (vx4 [0,1,3]) / φ₀
  else if M = vx5 [1,2,3] then y (vx4 [0,1,2]) / φ₀
  else 0

private theorem phiE1_lift0_n0 {φ₀ : K} (hφ : φ₀ ≠ 0) (a b : K) (y : V4 → K) (htop : y top4V = 0) :
    phiE1 0 φ₀ a b 0 (lift0_n0 φ₀ y) = y := by
  funext v
  unfold phiE1 PoleJetGood.mt thE1 w2Triple
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases hvtop : v = top4V
  · subst hvtop; simp [htop]
  · rw [ite_eq_right hvtop]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3, ite_eq_left rfl]; dsimp only
      have hcases : v = vx4 [1,2,3] ∨ v = vx4 [0,2,3] ∨ v = vx4 [0,1,3] ∨ v = vx4 [0,1,2] := by
        revert v hw3; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h1 : (0 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 1 := by decide
        rw [h1, show lo 1 (lagW3 0) = vx5 [2,3,4] by decide,
          show lo 1 (vx4 [1,2]) = vx5 [2,3] by decide,
          show lo 1 (vx4 [1,3]) = vx5 [2,4] by decide,
          show lo 1 (vx4 [2,3]) = vx5 [3,4] by decide]
        unfold lift0_n0
        rw [ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
      · have h1 : (0 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 2 := by decide
        rw [h1, show lo 2 (lagW3 0) = vx5 [1,3,4] by decide,
          show lo 2 (vx4 [1,2]) = vx5 [1,3] by decide,
          show lo 2 (vx4 [1,3]) = vx5 [1,4] by decide,
          show lo 2 (vx4 [2,3]) = vx5 [3,4] by decide]
        unfold lift0_n0
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
      · have h1 : (0 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 := by decide
        rw [h1, show lo 3 (lagW3 0) = vx5 [1,2,4] by decide,
          show lo 3 (vx4 [1,2]) = vx5 [1,2] by decide,
          show lo 3 (vx4 [1,3]) = vx5 [1,4] by decide,
          show lo 3 (vx4 [2,3]) = vx5 [2,4] by decide]
        unfold lift0_n0
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
      · have h1 : (0 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 := by decide
        rw [h1, show lo 4 (lagW3 0) = vx5 [1,2,3] by decide,
          show lo 4 (vx4 [1,2]) = vx5 [1,2] by decide,
          show lo 4 (vx4 [1,3]) = vx5 [1,3] by decide,
          show lo 4 (vx4 [2,3]) = vx5 [2,3] by decide]
        unfold lift0_n0
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
    · rw [ite_eq_right hw3]; dsimp only
      unfold lift0_n0 up
      have hsame : (Fin.insertNth 0 true v : V5) 0 = true := by simp
      rw [ite_eq_left hsame, Fin.removeNth_insertNth]

private theorem n0_zero_ma_fixes_k :
    ∀ (u : V4) (Ma : V5) (l : Fin 5),
      ((u, Ma, l) = (vx4 [0,2,3], vx5 [1,3,4], (2 : Fin 5)) ∨
       (u, Ma, l) = (vx4 [0,1,3], vx5 [1,2,4], (3 : Fin 5)) ∨
       (u, Ma, l) = (vx4 [0,1,2], vx5 [1,2,3], (4 : Fin 5))) →
      Ma 1 = true ∧
      (0 : Fin 5).succAbove 0 ≠ l.succAbove 0 ∧
      (∀ v : V4, Cube.weight v ≠ 3 → v ≠ top4V → up l v ≠ Ma) ∧
      (∀ q : Fin 4, lo (l.succAbove q) (lagW3 0) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [1,2]) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [1,3]) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [2,3]) ≠ Ma) ∧
      (∀ v : V4, Cube.weight v ≠ 3 → v ≠ top4V → up 0 v ≠ Ma) ∧
      (∀ q : Fin 4, lo ((0 : Fin 5).succAbove q) (lagW3 0) = Ma ↔ lagW3 q = u) ∧
      (∀ q : Fin 4, lo ((0 : Fin 5).succAbove q) (vx4 [1,2]) ≠ Ma ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [1,3]) ≠ Ma ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [2,3]) ≠ Ma) := by
  rintro u Ma l (h | h | h) <;> cases h <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem n0_zero_mb_hits_only_v :
    ∀ v : V4, Cube.weight v ≤ 2 →
      up 0 v 0 = true ∧
      (∀ q : Fin 4, lo ((0 : Fin 5).succAbove q) (lagW3 0) ≠ up 0 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [1,2]) ≠ up 0 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [1,3]) ≠ up 0 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [2,3]) ≠ up 0 v) := by
  decide

private theorem n0_zero_step3_faces :
    ∀ v : V4, Cube.weight v ≤ 2 →
      ∃ j' : Fin 5, (1 : Fin 5).succAbove 0 = j'.succAbove 0 ∧
        (∀ w : V4, Cube.weight w ≤ 2 → up j' w ≠ up 1 v) ∧
        lo 0 (lagW3 0) ≠ up 1 v ∧ lo 0 (vx4 [1,2]) ≠ up 1 v ∧
        lo 0 (vx4 [1,3]) ≠ up 1 v ∧ lo 0 (vx4 [2,3]) ≠ up 1 v := by
  decide

private theorem lagW3_lagIdx_r2 (v : V4) (hw : Cube.weight v = 3) :
    lagW3 (lagIdx v) = v := by revert v hw; decide

private theorem up_inj_r2 (j : Fin 5) {v w : V4} (h : up j v = up j w) : v = w := by
  have := congrArg (Fin.removeNth j) h
  unfold up at this
  rwa [Fin.removeNth_insertNth, Fin.removeNth_insertNth] at this

private theorem exists_Dr_diff_n0_zero [Infinite K] {Dr : MvPolynomial V4 K} (hDr : Dr ≠ 0)
    (hDr_deg : ∀ v : V4, v 0 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr)
    (hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0) :
    (∃ η₀ : V5 → K, (∀ M : V5, Cube.weight M = 3 → η₀ M = 0) ∧
      eval (lowEta η₀ 2) Dr ≠ 0 ∧ eval (lowEta η₀ 0) Dr = 0) ∧
    (∃ η₀ : V5 → K, (∀ M : V5, Cube.weight M = 3 → η₀ M = 0) ∧
      eval (lowEta η₀ 3) Dr ≠ 0 ∧ eval (lowEta η₀ 2) Dr = 0) ∧
    (∃ η₀ : V5 → K, (∀ M : V5, Cube.weight M = 3 → η₀ M = 0) ∧
      eval (lowEta η₀ 4) Dr ≠ 0 ∧ eval (lowEta η₀ 3) Dr = 0) := by
  obtain ⟨y, hy⟩ : ∃ y : V4 → K, eval y Dr ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hDr (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  have hS_out : ∀ v : V4, v ∉ ({vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4) →
      Dr.degreeOf v = 0 := fun v hv ↦ hDr_deg v (by revert v hv; decide)
  refine ⟨?_, ?_, ?_⟩
  · -- `(2, 0)`: shift `y` by `-y [2,3]` on wt 2!
    let y' : V4 → K := fun v ↦ y v + if Cube.weight v = 2 then -y (vx4 [2,3]) else 0
    have hy' : eval y' Dr ≠ 0 := by rwa [hDr_tr]
    let η₀ : V5 → K := fun M ↦
      if M = vx5 [1] then y' (vx4 [1])
      else if M = vx5 [3] then y' (vx4 [2])
      else if M = vx5 [4] then y' (vx4 [3])
      else if M = vx5 [1,3] then y' (vx4 [1,2])
      else if M = vx5 [1,4] then y' (vx4 [1,3])
      else 0
    refine ⟨η₀, fun M hM ↦ ?_, ?_, ?_⟩
    · dsimp only [η₀]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    · have heq : eval (lowEta η₀ 2) Dr = eval y' Dr := by
        refine eval_eq_of_deg0_outside_r2 hS_out fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, η₀, show Fin.insertNth 2 false (vx4 [1]) = vx5 [1] by decide,
            show (vx4 [1] : V4) ≠ top4V by decide]
        · simp [lowEta, η₀, show Fin.insertNth 2 false (vx4 [2]) = vx5 [3] by decide,
            show (vx4 [2] : V4) ≠ top4V by decide, show (vx5 [3] : V5) ≠ vx5 [1] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 2 false (vx4 [3]) = vx5 [4] by decide,
            show (vx4 [3] : V4) ≠ top4V by decide, show (vx5 [4] : V5) ≠ vx5 [1] by decide,
            show (vx5 [4] : V5) ≠ vx5 [3] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 2 false (vx4 [1,2]) = vx5 [1,3] by decide,
            show (vx4 [1,2] : V4) ≠ top4V by decide, show (vx5 [1,3] : V5) ≠ vx5 [1] by decide,
            show (vx5 [1,3] : V5) ≠ vx5 [3] by decide, show (vx5 [1,3] : V5) ≠ vx5 [4] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 2 false (vx4 [1,3]) = vx5 [1,4] by decide,
            show (vx4 [1,3] : V4) ≠ top4V by decide, show (vx5 [1,4] : V5) ≠ vx5 [1] by decide,
            show (vx5 [1,4] : V5) ≠ vx5 [3] by decide, show (vx5 [1,4] : V5) ≠ vx5 [4] by decide,
            show (vx5 [1,4] : V5) ≠ vx5 [1,3] by decide]
        · simp only [lowEta, η₀, show (vx4 [2,3] : V4) ≠ top4V by decide, ite_false,
            show Fin.insertNth 2 false (vx4 [2,3]) = vx5 [3,4] by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [1] by decide, show (vx5 [3,4] : V5) ≠ vx5 [3] by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [4] by decide, show (vx5 [3,4] : V5) ≠ vx5 [1,3] by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [1,4] by decide, y',
            show Cube.weight (vx4 [2,3]) = 2 by decide, ite_true, add_neg_cancel]
      rwa [heq]
    · refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
      have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
      have hne : Fin.insertNth 0 false v ≠ vx5 [1] ∧ Fin.insertNth 0 false v ≠ vx5 [3] ∧
          Fin.insertNth 0 false v ≠ vx5 [4] ∧ Fin.insertNth 0 false v ≠ vx5 [1,3] ∧
          Fin.insertNth 0 false v ≠ vx5 [1,4] := by revert v hv hvn; decide
      obtain ⟨h1, h2, h3, h4, h5⟩ := hne
      simp only [lowEta, hvt, ite_false, η₀, h1, h2, h3, h4, h5]
  · -- `(3, 2)`: shift `y` by `-y [1,3]` on wt 2!
    let y' : V4 → K := fun v ↦ y v + if Cube.weight v = 2 then -y (vx4 [1,3]) else 0
    have hy' : eval y' Dr ≠ 0 := by rwa [hDr_tr]
    let η₀ : V5 → K := fun M ↦
      if M = vx5 [1] then y' (vx4 [1])
      else if M = vx5 [2] then y' (vx4 [2])
      else if M = vx5 [4] then y' (vx4 [3])
      else if M = vx5 [1,2] then y' (vx4 [1,2])
      else if M = vx5 [2,4] then y' (vx4 [2,3])
      else 0
    refine ⟨η₀, fun M hM ↦ ?_, ?_, ?_⟩
    · dsimp only [η₀]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    · have heq : eval (lowEta η₀ 3) Dr = eval y' Dr := by
        refine eval_eq_of_deg0_outside_r2 hS_out fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [1]) = vx5 [1] by decide,
            show (vx4 [1] : V4) ≠ top4V by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [2]) = vx5 [2] by decide,
            show (vx4 [2] : V4) ≠ top4V by decide, show (vx5 [2] : V5) ≠ vx5 [1] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [3]) = vx5 [4] by decide,
            show (vx4 [3] : V4) ≠ top4V by decide, show (vx5 [4] : V5) ≠ vx5 [1] by decide,
            show (vx5 [4] : V5) ≠ vx5 [2] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [1,2]) = vx5 [1,2] by decide,
            show (vx4 [1,2] : V4) ≠ top4V by decide, show (vx5 [1,2] : V5) ≠ vx5 [1] by decide,
            show (vx5 [1,2] : V5) ≠ vx5 [2] by decide, show (vx5 [1,2] : V5) ≠ vx5 [4] by decide]
        · simp only [lowEta, η₀, show (vx4 [1,3] : V4) ≠ top4V by decide, ite_false,
            show Fin.insertNth 3 false (vx4 [1,3]) = vx5 [1,4] by decide,
            show (vx5 [1,4] : V5) ≠ vx5 [1] by decide, show (vx5 [1,4] : V5) ≠ vx5 [2] by decide,
            show (vx5 [1,4] : V5) ≠ vx5 [4] by decide, show (vx5 [1,4] : V5) ≠ vx5 [1,2] by decide,
            show (vx5 [1,4] : V5) ≠ vx5 [2,4] by decide, y',
            show Cube.weight (vx4 [1,3]) = 2 by decide, ite_true, add_neg_cancel]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [2,3]) = vx5 [2,4] by decide,
            show (vx4 [2,3] : V4) ≠ top4V by decide, show (vx5 [2,4] : V5) ≠ vx5 [1] by decide,
            show (vx5 [2,4] : V5) ≠ vx5 [2] by decide, show (vx5 [2,4] : V5) ≠ vx5 [4] by decide,
            show (vx5 [2,4] : V5) ≠ vx5 [1,2] by decide]
      rwa [heq]
    · refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
      have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
      have hne : Fin.insertNth 2 false v ≠ vx5 [1] ∧ Fin.insertNth 2 false v ≠ vx5 [2] ∧
          Fin.insertNth 2 false v ≠ vx5 [4] ∧ Fin.insertNth 2 false v ≠ vx5 [1,2] ∧
          Fin.insertNth 2 false v ≠ vx5 [2,4] := by revert v hv hvn; decide
      simp [lowEta, hvt, η₀, hne]
  · -- `(4, 3)`: shift `y` by `-y [1,2]` on wt 2!
    let y' : V4 → K := fun v ↦ y v + if Cube.weight v = 2 then -y (vx4 [1,2]) else 0
    have hy' : eval y' Dr ≠ 0 := by rwa [hDr_tr]
    let η₀ : V5 → K := fun M ↦
      if M = vx5 [1] then y' (vx4 [1])
      else if M = vx5 [2] then y' (vx4 [2])
      else if M = vx5 [3] then y' (vx4 [3])
      else if M = vx5 [1,3] then y' (vx4 [1,3])
      else if M = vx5 [2,3] then y' (vx4 [2,3])
      else 0
    refine ⟨η₀, fun M hM ↦ ?_, ?_, ?_⟩
    · dsimp only [η₀]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    · have heq : eval (lowEta η₀ 4) Dr = eval y' Dr := by
        refine eval_eq_of_deg0_outside_r2 hS_out fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [1]) = vx5 [1] by decide,
            show (vx4 [1] : V4) ≠ top4V by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [2]) = vx5 [2] by decide,
            show (vx4 [2] : V4) ≠ top4V by decide, show (vx5 [2] : V5) ≠ vx5 [1] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [3]) = vx5 [3] by decide,
            show (vx4 [3] : V4) ≠ top4V by decide, show (vx5 [3] : V5) ≠ vx5 [1] by decide,
            show (vx5 [3] : V5) ≠ vx5 [2] by decide]
        · simp only [lowEta, η₀, show (vx4 [1,2] : V4) ≠ top4V by decide, ite_false,
            show Fin.insertNth 4 false (vx4 [1,2]) = vx5 [1,2] by decide,
            show (vx5 [1,2] : V5) ≠ vx5 [1] by decide, show (vx5 [1,2] : V5) ≠ vx5 [2] by decide,
            show (vx5 [1,2] : V5) ≠ vx5 [3] by decide, show (vx5 [1,2] : V5) ≠ vx5 [1,3] by decide,
            show (vx5 [1,2] : V5) ≠ vx5 [2,3] by decide, y',
            show Cube.weight (vx4 [1,2]) = 2 by decide, ite_true, add_neg_cancel]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [1,3]) = vx5 [1,3] by decide,
            show (vx4 [1,3] : V4) ≠ top4V by decide, show (vx5 [1,3] : V5) ≠ vx5 [1] by decide,
            show (vx5 [1,3] : V5) ≠ vx5 [2] by decide, show (vx5 [1,3] : V5) ≠ vx5 [3] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [2,3]) = vx5 [2,3] by decide,
            show (vx4 [2,3] : V4) ≠ top4V by decide, show (vx5 [2,3] : V5) ≠ vx5 [1] by decide,
            show (vx5 [2,3] : V5) ≠ vx5 [2] by decide, show (vx5 [2,3] : V5) ≠ vx5 [3] by decide,
            show (vx5 [2,3] : V5) ≠ vx5 [1,3] by decide]
      rwa [heq]
    · refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
      have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
      have hne : Fin.insertNth 3 false v ≠ vx5 [1] ∧ Fin.insertNth 3 false v ≠ vx5 [2] ∧
          Fin.insertNth 3 false v ≠ vx5 [3] ∧ Fin.insertNth 3 false v ≠ vx5 [1,3] ∧
          Fin.insertNth 3 false v ≠ vx5 [2,3] := by revert v hv hvn; decide
      simp [lowEta, hvt, η₀, hne]

private theorem lowEta_add_wt3_eq {n₀ : Fin 4} {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (η₀ η₃ : V5 → K) (hη₃ : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0) (m : Fin 5) :
    eval (lowEta (fun M ↦ η₀ M + η₃ M) m) Dr = eval (lowEta η₀ m) Dr := by
  refine eval_eq_of_deg0_outside_r2
    (S := Finset.univ.filter fun v : V4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
    have hle := Cube.CountingCompletion.weight_le v
    refine hDr_deg v ?_
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h0 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl (eq_bot4V_of_wt0_r2 v h0)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (eq_top4V_of_wt4_r2 v h4)))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvt : v ≠ top4V := by rintro rfl; rcases hv with h | h <;> revert h <;> decide
    unfold lowEta
    rw [ite_eq_right hvt, ite_eq_right hvt]; dsimp only
    rw [hη₃ _ (by rw [wt_lo_eq_r2]; rcases hv with h | h <;> omega), add_zero]

private theorem phiE1Wt3_add_wt3_eq (n₀ : Fin 4) (φ₀ : K) (j : Fin 5)
    (η₀ η₃ : V5 → K) (hη₀ : ∀ M : V5, Cube.weight M = 3 → η₀ M = 0) :
    phiE1Wt3 n₀ φ₀ j (fun M ↦ η₀ M + η₃ M) = phiE1Wt3 n₀ φ₀ j η₃ := by
  funext v
  unfold phiE1Wt3
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only; rw [hη₀ _ (wt_lo_lagW3_r2 _ _), zero_add]
  · dsimp only; rw [hη₀ _ (by rw [wt_up_r2, h3]), zero_add]
  · rfl

private theorem lowEta_0_eq_1_n0_zero {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v 0 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (η : V5 → K) : eval (lowEta η 1) Dr = eval (lowEta η 0) Dr := by
  refine eval_eq_of_deg0_outside_r2
    (S := Finset.univ.filter fun v : V4 ↦ v 0 = false ∧ v ≠ top4V) ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv
    by_cases h0 : v 0 = false
    · exact hDr_deg v (Or.inr (Or.inr (Or.inr (hv h0))))
    · refine hDr_deg v (Or.inl ?_)
      cases h : v 0
      · exact absurd h h0
      · rfl
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold lowEta
    rw [ite_eq_right hv.2, ite_eq_right hv.2]
    have hlo : (Fin.insertNth 1 false v : V5) = Fin.insertNth 0 false v := by
      have : ∀ w : V4, w 0 = false → (Fin.insertNth 1 false w : V5) = Fin.insertNth 0 false w := by decide
      exact this v hv.1
    rw [hlo]

/-- **Kernel-checked:** All-degree `r ≥ 2` rigidity for `n₀ = 0`! -/
theorem rigid_revN1_r2_n0_zero [CharZero K]
    {φ₀ a b : K} (hφ : φ₀ ≠ 0) {Dr : MvPolynomial V4 K} (hDr : Dr ≠ 0)
    (hDr_deg : ∀ v : V4, v 0 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr)
    (hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0)
    {H : MvPolynomial V4 K} {k : ℕ} (hHhom : H.IsHomogeneous k)
    (htop : H.degreeOf top4V = 0) (hMA : ∀ v : V4, v ≠ lagW3 0 → H.degreeOf v ≤ 1)
    (hbar : barMap (lagW3 0) H = 0)
    (hsame : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove 0 = j'.succAbove 0 →
      eval (phiE1 0 φ₀ a b j η) H = eval (phiE1 0 φ₀ a b j' η) H)
    (hdiff2 : ∀ (η va vb : V5 → K) (j l : Fin 5), j.succAbove 0 ≠ l.succAbove 0 →
      (∀ M : V5, M (j.succAbove 0) = false → va M = 0) →
      (∀ M : V5, M (l.succAbove 0) = false → vb M = 0) →
      diff2V5 (fun e ↦ eval (phiE1 0 φ₀ a b j e) H - eval (phiE1 0 φ₀ a b l e) H) η va vb = 0)
    (hdt : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove 0 = j'.succAbove 0 →
      ∑ q : Fin 4, eval (phiE1 0 φ₀ a b j η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j.succAbove q)) Dr =
      ∑ q : Fin 4, eval (phiE1 0 φ₀ a b j' η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j'.succAbove q)) Dr) :
    H = 0 := by
  -- Step 1: Kill `pderiv v (pderiv u H) = 0` for all `u ∈ {023, 013, 012}` and all `wt v ≤ 2`!
  have hstep1 : ∀ u ∈ ({vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4),
      ∀ v : V4, Cube.weight v ≤ 2 → pderiv v (pderiv u H) = 0 := by
    intro u hu v hv
    have htri : ∃ (Ma : V5) (l : Fin 5),
        ((u, Ma, l) = (vx4 [0,2,3], vx5 [1,3,4], (2 : Fin 5)) ∨
         (u, Ma, l) = (vx4 [0,1,3], vx5 [1,2,4], (3 : Fin 5)) ∨
         (u, Ma, l) = (vx4 [0,1,2], vx5 [1,2,3], (4 : Fin 5))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨vx5 [1,3,4], 2, Or.inl rfl⟩
      · exact ⟨vx5 [1,2,4], 3, Or.inr (Or.inl rfl)⟩
      · exact ⟨vx5 [1,2,3], 4, Or.inr (Or.inr rfl)⟩
    obtain ⟨Ma, l, hmem⟩ := htri
    obtain ⟨hMa1, hne_grp, hl_dat, hl_th, h0_dat, h0_th_iff, h0_w2⟩ := n0_zero_ma_fixes_k u Ma l hmem
    obtain ⟨hMb0, h0_mb_th⟩ := n0_zero_mb_hits_only_v v hv
    have hu_ne_lag0 : u ≠ lagW3 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> decide
    have huv : u ≠ v := by
      intro heq; subst heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> revert hv <;> decide
    have htop_uv : (pderiv v (pderiv u H)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans
        ((pderiv_degreeOf_le_bt u top4V H).trans_eq htop))
    refine eval_eq_zero_of_eval_on_top0 htop_uv fun y hy ↦ ?_
    refine eval_pderiv_pderiv_eq_zero_of_diff2 huv (hMA u hu_ne_lag0) hφ fun ta tb ↦ ?_
    let η := lift0_n0 φ₀ y
    let va : V5 → K := fun M ↦ if M = Ma then ta else 0
    let vb : V5 → K := fun M ↦ if M = up 0 v then tb else 0
    have hva_supp : ∀ M : V5, M ((0 : Fin 5).succAbove 0) = false → va M = 0 := fun M hM ↦ by
      have h1 : (0 : Fin 5).succAbove 0 = 1 := by decide
      rw [h1] at hM
      have hne : M ≠ Ma := fun h ↦ by rw [h, hMa1] at hM; exact Bool.noConfusion hM
      simp [va, hne]
    have hvb_supp : ∀ M : V5, M (l.succAbove 0) = false → vb M = 0 := fun M hM ↦ by
      have hl0 : l.succAbove 0 = 0 := by
        have h0s : (0 : Fin 5).succAbove 0 = 1 := by decide
        have : ∀ l' : Fin 5, l'.succAbove 0 ≠ 1 → l'.succAbove 0 = 0 := by decide
        exact this l (by rw [← h0s]; exact hne_grp.symm)
      rw [hl0] at hM
      have hne : M ≠ up 0 v := fun h ↦ by rw [h, hMb0] at hM; exact Bool.noConfusion hM
      simp [vb, hne]
    -- `phiE1 0 φ₀ a b l` is invariant under adding `va`!
    have hl_fix : ∀ e : V5 → K, phiE1 0 φ₀ a b l (fun M ↦ e M + va M) = phiE1 0 φ₀ a b l e := by
      intro e; funext w
      unfold phiE1 PoleJetGood.mt thE1 w2Triple
      rw [show PoleJetGood.top4 = top4V from rfl]
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_left rfl]; dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hl_th (lagIdx w)
          simp [va, h1, h2, h3, h4]
        · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
          simp [va, hl_dat w hw3 hwt]
    -- On `j = 0`, adding `va` updates ONLY `u` by `φ₀ * ta`, and adding `vb` updates ONLY `v` by `tb`!
    have h0_va : ∀ e : V5 → K, phiE1 0 φ₀ a b 0 (fun M ↦ e M + va M) =
        update (phiE1 0 φ₀ a b 0 e) u (phiE1 0 φ₀ a b 0 e u + φ₀ * ta) := by
      intro e; funext w
      by_cases hwu : w = u
      · subst w; rw [update_self]
        have huw3 : Cube.weight u = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> decide
        have hutop : u ≠ top4V := by rintro rfl; revert huw3; decide
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hutop, ite_eq_right hutop,
          ite_eq_left huw3, ite_eq_left huw3, ite_eq_left rfl]; dsimp only
        have hhit : lo ((0 : Fin 5).succAbove (lagIdx u)) (lagW3 0) = Ma :=
          (h0_th_iff (lagIdx u)).mpr (lagW3_lagIdx_r2 u huw3)
        obtain ⟨h2, h3, h4⟩ := h0_w2 (lagIdx u)
        simp only [va, hhit, ite_true, h2, h3, h4, ite_false, add_zero]
        ring
      · rw [update_of_ne hwu]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl]
        by_cases hwt : w = top4V
        · simp [hwt]
        · rw [ite_eq_right hwt, ite_eq_right hwt]
          by_cases hw3 : Cube.weight w = 3
          · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_left rfl]; dsimp only
            have hne : lo ((0 : Fin 5).succAbove (lagIdx w)) (lagW3 0) ≠ Ma := fun hc ↦
              hwu ((lagW3_lagIdx_r2 w hw3).symm.trans ((h0_th_iff (lagIdx w)).mp hc))
            obtain ⟨h2, h3, h4⟩ := h0_w2 (lagIdx w)
            simp only [va, hne, h2, h3, h4, ite_false, add_zero]
          · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
            simp only [va, h0_dat w hw3 hwt, ite_false, add_zero]
    have h0_vb : ∀ e : V5 → K, phiE1 0 φ₀ a b 0 (fun M ↦ e M + vb M) =
        update (phiE1 0 φ₀ a b 0 e) v (phiE1 0 φ₀ a b 0 e v + tb) := by
      intro e; funext w
      by_cases hwv : w = v
      · subst w; rw [update_self]
        have hvtop : v ≠ top4V := by rintro rfl; revert hv; decide
        have hvw3 : Cube.weight v ≠ 3 := by omega
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hvtop, ite_eq_right hvtop,
          ite_eq_right hvw3, ite_eq_right hvw3]; dsimp only
        simp [vb]
      · rw [update_of_ne hwv]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl]
        by_cases hwt : w = top4V
        · simp [hwt]
        · rw [ite_eq_right hwt, ite_eq_right hwt]
          by_cases hw3 : Cube.weight w = 3
          · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_left rfl]; dsimp only
            obtain ⟨h1, h2, h3, h4⟩ := h0_mb_th (lagIdx w)
            simp only [vb, h1, h2, h3, h4, ite_false, add_zero]
          · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
            have hne : up 0 w ≠ up 0 v := fun hc ↦ hwv (up_inj_r2 0 hc)
            simp only [vb, hne, ite_false, add_zero]
    have hd := hdiff2 η va vb 0 l hne_grp hva_supp hvb_supp
    unfold diff2V5 at hd; dsimp only at hd
    have hfun : (fun M ↦ η M + va M + vb M) = (fun M ↦ (fun M' ↦ η M' + va M') M + vb M) := rfl
    have hl1 : phiE1 0 φ₀ a b l (fun M ↦ η M + va M + vb M) =
        phiE1 0 φ₀ a b l (fun M ↦ η M + vb M) := by
      have : (fun M ↦ η M + va M + vb M) = (fun M ↦ (η M + vb M) + va M) := by
        funext M; ring
      rw [this, hl_fix]
    rw [hl1, hl_fix, hfun, h0_vb, h0_va, h0_vb, phiE1_lift0_n0 hφ a b y hy] at hd
    rw [update_of_ne huv.symm] at hd
    linear_combination hd
  -- Step 2: Using `dt_wt3_of_dt` on `(1, 2)`, `(2, 3)`, `(3, 4)`, kill `023`, `013`, `012`!
  have hwt3_dep : ∀ u ∈ ({vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4),
      ∀ v : V4, v ∉ ({vx4 [1,2,3], vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) →
        (pderiv u H).degreeOf v = 0 := by
    intro u hu v hv
    by_cases hvt : v = top4V
    · subst hvt
      exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V H).trans_eq htop)
    · have hwle : Cube.weight v ≤ 2 := by revert v hv hvt; decide
      exact degreeOf_eq_zero_of_pderiv_eq_zero_r2 (hstep1 u hu v hwle)
  obtain ⟨⟨η20, hη20_3, hD20_ne, hD20_0⟩,
          ⟨η32, hη32_3, hD32_ne, hD32_0⟩,
          ⟨η43, hη43_3, hD43_ne, hD43_0⟩⟩ :=
    exists_Dr_diff_n0_zero hDr hDr_deg hDr_tr hDr_w2
  -- Helper: build a pure wt-3 `η₃` from `(y₀, y₂, y₃)` agreeing on `(1, 2)`!
  have hpd_023 : pderiv (vx4 [0,2,3]) H = 0 := by
    have hdeg_023 : (pderiv (vx4 [0,2,3]) H).degreeOf (vx4 [0,2,3]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [0,2,3]) (by decide))
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    let η₃ : V5 → K := fun M ↦
      if M = vx5 [2,3,4] then z (vx4 [1,2,3]) / φ₀
      else if M = vx5 [1,3,4] then z (vx4 [1,2,3]) / φ₀
      else if M = vx5 [1,2,4] then z (vx4 [0,1,3]) / φ₀
      else if M = vx5 [1,2,3] then z (vx4 [0,1,2]) / φ₀
      else 0
    have hη₃_nw3 : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0 := fun M hM ↦ by
      dsimp only [η₃]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    have hagree : phiE1Wt3 0 φ₀ 1 η₃ = phiE1Wt3 0 φ₀ 2 η₃ := by
      funext w
      unfold phiE1Wt3
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3]
          have hc : w = vx4 [1,2,3] ∨ w = vx4 [0,2,3] ∨ w = vx4 [0,1,3] ∨ w = vx4 [0,1,2] := by
            revert w hw3; decide
          rcases hc with rfl | rfl | rfl | rfl
          · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
              show (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide]
          · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 2 by decide,
              show (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
              show lo 2 (lagW3 0) = vx5 [1,3,4] by decide,
              show lo 1 (lagW3 0) = vx5 [2,3,4] by decide]
            simp [η₃, show (vx5 [1,3,4] : V5) ≠ vx5 [2,3,4] by decide]
          · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide,
              show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide]
          · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
              show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide]
        · rw [ite_eq_right hw3, ite_eq_right hw3]
          by_cases hw2 : Cube.weight w = 2
          · rw [ite_eq_left hw2, ite_eq_left hw2]
            have hc : w = vx4 [0,1] ∨ w = vx4 [0,2] ∨ w = vx4 [0,3] ∨ w = vx4 [1,2] ∨
                w = vx4 [1,3] ∨ w = vx4 [2,3] := by revert w hw2; decide
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [up, η₃, show Fin.insertNth 1 true (vx4 [0,1]) = vx5 [0,1,2] by decide,
                show Fin.insertNth 2 true (vx4 [0,1]) = vx5 [0,1,2] by decide]
            · simp [up, η₃, show Fin.insertNth 1 true (vx4 [0,2]) = vx5 [0,1,3] by decide,
                show Fin.insertNth 2 true (vx4 [0,2]) = vx5 [0,2,3] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, η₃, show Fin.insertNth 1 true (vx4 [0,3]) = vx5 [0,1,4] by decide,
                show Fin.insertNth 2 true (vx4 [0,3]) = vx5 [0,2,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, show Fin.insertNth 1 true (vx4 [1,2]) = vx5 [1,2,3] by decide,
                show Fin.insertNth 2 true (vx4 [1,2]) = vx5 [1,2,3] by decide]
            · simp [up, show Fin.insertNth 1 true (vx4 [1,3]) = vx5 [1,2,4] by decide,
                show Fin.insertNth 2 true (vx4 [1,3]) = vx5 [1,2,4] by decide]
            · simp [up, η₃, show Fin.insertNth 1 true (vx4 [2,3]) = vx5 [1,3,4] by decide,
                show Fin.insertNth 2 true (vx4 [2,3]) = vx5 [2,3,4] by decide,
                show (vx5 [1,3,4] : V5) ≠ vx5 [2,3,4] by decide]
          · rw [ite_eq_right hw2, ite_eq_right hw2]
    have hdt12 := dt_wt3_of_dt hDr_deg hHhom hdt (fun M ↦ η20 M + η₃ M) 1 2 (by decide)
    simp only [phiE1Wt3_add_wt3_eq _ _ _ _ _ hη20_3, lowEta_add_wt3_eq hDr_deg _ _ hη₃_nw3,
      Fin.sum_univ_four, hagree] at hdt12
    have h1_0 : (1 : Fin 5).succAbove 0 = 0 := by decide
    have h1_1 : (1 : Fin 5).succAbove 1 = 2 := by decide
    have h1_2 : (1 : Fin 5).succAbove 2 = 3 := by decide
    have h1_3 : (1 : Fin 5).succAbove 3 = 4 := by decide
    have h2_0 : (2 : Fin 5).succAbove 0 = 0 := by decide
    have h2_1 : (2 : Fin 5).succAbove 1 = 1 := by decide
    have h2_2 : (2 : Fin 5).succAbove 2 = 3 := by decide
    have h2_3 : (2 : Fin 5).succAbove 3 = 4 := by decide
    rw [h1_0, h1_1, h1_2, h1_3, h2_0, h2_1, h2_2, h2_3, lowEta_0_eq_1_n0_zero hDr_deg, hD20_0] at hdt12
    have hprod0 : eval (phiE1Wt3 0 φ₀ 2 η₃) (pderiv (lagW3 1) H) * eval (lowEta η20 2) Dr = 0 := by
      linear_combination hdt12
    have hev0 : eval (phiE1Wt3 0 φ₀ 2 η₃) (pderiv (vx4 [0,2,3]) H) = 0 := by
      have hl1 : lagW3 (1 : Fin 4) = vx4 [0,2,3] := by decide
      rw [hl1] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_right hD20_ne
    have heq_z : eval z (pderiv (vx4 [0,2,3]) H) = eval (phiE1Wt3 0 φ₀ 2 η₃) (pderiv (vx4 [0,2,3]) H) := by
      refine eval_eq_of_deg0_outside_r2 (S := {vx4 [1,2,3], vx4 [0,1,3], vx4 [0,1,2]}) ?_ ?_
      · intro w hw
        by_cases hw023 : w = vx4 [0,2,3]
        · subst hw023; exact hdeg_023
        · refine hwt3_dep (vx4 [0,2,3]) (by decide) w ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw ⊢
          exact ⟨hw.1, hw023, hw.2.1, hw.2.2⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
            show lo 0 (lagW3 0) = vx5 [2,3,4] by decide]
          simp only [η₃, ite_true]; field_simp [hφ]
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide,
            show lo 3 (lagW3 0) = vx5 [1,2,4] by decide]
          simp only [η₃, show (vx5 [1,2,4] : V5) ≠ vx5 [2,3,4] by decide,
            show (vx5 [1,2,4] : V5) ≠ vx5 [1,3,4] by decide, ite_false, ite_true]
          field_simp [hφ]
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
            show lo 4 (lagW3 0) = vx5 [1,2,3] by decide]
          simp only [η₃, show (vx5 [1,2,3] : V5) ≠ vx5 [2,3,4] by decide,
            show (vx5 [1,2,3] : V5) ≠ vx5 [1,3,4] by decide,
            show (vx5 [1,2,3] : V5) ≠ vx5 [1,2,4] by decide, ite_false, ite_true]
          field_simp [hφ]
    rw [heq_z, hev0]
  have hd_023 : H.degreeOf (vx4 [0,2,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_023
  have hpd_013 : pderiv (vx4 [0,1,3]) H = 0 := by
    have hdeg_013 : (pderiv (vx4 [0,1,3]) H).degreeOf (vx4 [0,1,3]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [0,1,3]) (by decide))
    have hdeg_013_023 : (pderiv (vx4 [0,1,3]) H).degreeOf (vx4 [0,2,3]) = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_023)
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    let η₃ : V5 → K := fun M ↦
      if M = vx5 [2,3,4] then z (vx4 [1,2,3]) / φ₀
      else if M = vx5 [1,3,4] then z (vx4 [1,2,3]) / φ₀
      else if M = vx5 [1,2,4] then z (vx4 [1,2,3]) / φ₀
      else if M = vx5 [1,2,3] then z (vx4 [0,1,2]) / φ₀
      else 0
    have hη₃_nw3 : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0 := fun M hM ↦ by
      dsimp only [η₃]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    have hagree : phiE1Wt3 0 φ₀ 2 η₃ = phiE1Wt3 0 φ₀ 3 η₃ := by
      funext w
      unfold phiE1Wt3
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3]
          have hc : w = vx4 [1,2,3] ∨ w = vx4 [0,2,3] ∨ w = vx4 [0,1,3] ∨ w = vx4 [0,1,2] := by
            revert w hw3; decide
          rcases hc with rfl | rfl | rfl | rfl
          · rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
              show (3 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide]
          · rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
              show (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide]
          · rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide,
              show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2 by decide,
              show lo 3 (lagW3 0) = vx5 [1,2,4] by decide,
              show lo 2 (lagW3 0) = vx5 [1,3,4] by decide]
            simp [η₃, show (vx5 [1,2,4] : V5) ≠ vx5 [2,3,4] by decide,
              show (vx5 [1,2,4] : V5) ≠ vx5 [1,3,4] by decide,
              show (vx5 [1,3,4] : V5) ≠ vx5 [2,3,4] by decide]
          · rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
              show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide]
        · rw [ite_eq_right hw3, ite_eq_right hw3]
          by_cases hw2 : Cube.weight w = 2
          · rw [ite_eq_left hw2, ite_eq_left hw2]
            have hc : w = vx4 [0,1] ∨ w = vx4 [0,2] ∨ w = vx4 [0,3] ∨ w = vx4 [1,2] ∨
                w = vx4 [1,3] ∨ w = vx4 [2,3] := by revert w hw2; decide
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [up, η₃, show Fin.insertNth 2 true (vx4 [0,1]) = vx5 [0,1,2] by decide,
                show Fin.insertNth 3 true (vx4 [0,1]) = vx5 [0,1,3] by decide,
                show (vx5 [0,1,2] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,2] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,2] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,2] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, show Fin.insertNth 2 true (vx4 [0,2]) = vx5 [0,2,3] by decide,
                show Fin.insertNth 3 true (vx4 [0,2]) = vx5 [0,2,3] by decide]
            · simp [up, η₃, show Fin.insertNth 2 true (vx4 [0,3]) = vx5 [0,2,4] by decide,
                show Fin.insertNth 3 true (vx4 [0,3]) = vx5 [0,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,3,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,3,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,3,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,3,4] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, show Fin.insertNth 2 true (vx4 [1,2]) = vx5 [1,2,3] by decide,
                show Fin.insertNth 3 true (vx4 [1,2]) = vx5 [1,2,3] by decide]
            · simp [up, η₃, show Fin.insertNth 2 true (vx4 [1,3]) = vx5 [1,2,4] by decide,
                show Fin.insertNth 3 true (vx4 [1,3]) = vx5 [1,3,4] by decide,
                show (vx5 [1,2,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [1,2,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [1,3,4] : V5) ≠ vx5 [2,3,4] by decide]
            · simp [up, show Fin.insertNth 2 true (vx4 [2,3]) = vx5 [2,3,4] by decide,
                show Fin.insertNth 3 true (vx4 [2,3]) = vx5 [2,3,4] by decide]
          · rw [ite_eq_right hw2, ite_eq_right hw2]
    have hdt23 := dt_wt3_of_dt hDr_deg hHhom hdt (fun M ↦ η32 M + η₃ M) 2 3 (by decide)
    simp only [phiE1Wt3_add_wt3_eq _ _ _ _ _ hη32_3, lowEta_add_wt3_eq hDr_deg _ _ hη₃_nw3,
      Fin.sum_univ_four, hagree] at hdt23
    have h2_0 : (2 : Fin 5).succAbove 0 = 0 := by decide
    have h2_1 : (2 : Fin 5).succAbove 1 = 1 := by decide
    have h2_2 : (2 : Fin 5).succAbove 2 = 3 := by decide
    have h2_3 : (2 : Fin 5).succAbove 3 = 4 := by decide
    have h3_0 : (3 : Fin 5).succAbove 0 = 0 := by decide
    have h3_1 : (3 : Fin 5).succAbove 1 = 1 := by decide
    have h3_2 : (3 : Fin 5).succAbove 2 = 2 := by decide
    have h3_3 : (3 : Fin 5).succAbove 3 = 4 := by decide
    rw [h2_0, h2_1, h2_2, h2_3, h3_0, h3_1, h3_2, h3_3, hD32_0] at hdt23
    have hprod0 : eval (phiE1Wt3 0 φ₀ 3 η₃) (pderiv (lagW3 2) H) * eval (lowEta η32 3) Dr = 0 := by
      linear_combination hdt23
    have hev0 : eval (phiE1Wt3 0 φ₀ 3 η₃) (pderiv (vx4 [0,1,3]) H) = 0 := by
      have hl2 : lagW3 (2 : Fin 4) = vx4 [0,1,3] := by decide
      rw [hl2] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_right hD32_ne
    have heq_z : eval z (pderiv (vx4 [0,1,3]) H) = eval (phiE1Wt3 0 φ₀ 3 η₃) (pderiv (vx4 [0,1,3]) H) := by
      refine eval_eq_of_deg0_outside_r2 (S := {vx4 [1,2,3], vx4 [0,1,2]}) ?_ ?_
      · intro w hw
        by_cases hw023 : w = vx4 [0,2,3]
        · subst hw023; exact hdeg_013_023
        · by_cases hw013 : w = vx4 [0,1,3]
          · subst hw013; exact hdeg_013
          · refine hwt3_dep (vx4 [0,1,3]) (by decide) w ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw ⊢
            exact ⟨hw.1, hw023, hw013, hw.2⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (3 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
            show lo 0 (lagW3 0) = vx5 [2,3,4] by decide]
          simp only [η₃, ite_true]; field_simp [hφ]
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
            show lo 4 (lagW3 0) = vx5 [1,2,3] by decide]
          simp only [η₃, show (vx5 [1,2,3] : V5) ≠ vx5 [2,3,4] by decide,
            show (vx5 [1,2,3] : V5) ≠ vx5 [1,3,4] by decide,
            show (vx5 [1,2,3] : V5) ≠ vx5 [1,2,4] by decide, ite_false, ite_true]
          field_simp [hφ]
    rw [heq_z, hev0]
  have hd_013 : H.degreeOf (vx4 [0,1,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_013
  have hpd_012 : pderiv (vx4 [0,1,2]) H = 0 := by
    have hdeg_012 : (pderiv (vx4 [0,1,2]) H).degreeOf (vx4 [0,1,2]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [0,1,2]) (by decide))
    have hdeg_012_023 : (pderiv (vx4 [0,1,2]) H).degreeOf (vx4 [0,2,3]) = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_023)
    have hdeg_012_013 : (pderiv (vx4 [0,1,2]) H).degreeOf (vx4 [0,1,3]) = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_013)
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    let η₃ : V5 → K := fun M ↦
      if M = vx5 [2,3,4] ∨ M = vx5 [1,3,4] ∨ M = vx5 [1,2,4] ∨ M = vx5 [1,2,3] then
        z (vx4 [1,2,3]) / φ₀
      else 0
    have hη₃_nw3 : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0 := fun M hM ↦ by
      dsimp only [η₃]
      rw [ite_eq_right (by rintro (rfl | rfl | rfl | rfl) <;> revert hM <;> decide)]
    have hagree : phiE1Wt3 0 φ₀ 3 η₃ = phiE1Wt3 0 φ₀ 4 η₃ := by
      funext w
      unfold phiE1Wt3
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3]
          have hc : w = vx4 [1,2,3] ∨ w = vx4 [0,2,3] ∨ w = vx4 [0,1,3] ∨ w = vx4 [0,1,2] := by
            revert w hw3; decide
          rcases hc with rfl | rfl | rfl | rfl
          · rw [show (3 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
              show (4 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide]
          · rw [show (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
              show (4 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide]
          · rw [show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2 by decide,
              show (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2 by decide]
          · rw [show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
              show (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 3 by decide,
              show lo 4 (lagW3 0) = vx5 [1,2,3] by decide,
              show lo 3 (lagW3 0) = vx5 [1,2,4] by decide]
            simp [η₃]
        · rw [ite_eq_right hw3, ite_eq_right hw3]
          by_cases hw2 : Cube.weight w = 2
          · rw [ite_eq_left hw2, ite_eq_left hw2]
            have hc : w = vx4 [0,1] ∨ w = vx4 [0,2] ∨ w = vx4 [0,3] ∨ w = vx4 [1,2] ∨
                w = vx4 [1,3] ∨ w = vx4 [2,3] := by revert w hw2; decide
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [up, η₃, show Fin.insertNth 3 true (vx4 [0,1]) = vx5 [0,1,3] by decide,
                show Fin.insertNth 4 true (vx4 [0,1]) = vx5 [0,1,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,3] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,1,4] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, η₃, show Fin.insertNth 3 true (vx4 [0,2]) = vx5 [0,2,3] by decide,
                show Fin.insertNth 4 true (vx4 [0,2]) = vx5 [0,2,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,2,3] : V5) ≠ vx5 [1,2,3] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [2,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,3,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,4] by decide,
                show (vx5 [0,2,4] : V5) ≠ vx5 [1,2,3] by decide]
            · simp [up, show Fin.insertNth 3 true (vx4 [0,3]) = vx5 [0,3,4] by decide,
                show Fin.insertNth 4 true (vx4 [0,3]) = vx5 [0,3,4] by decide]
            · simp [up, η₃, show Fin.insertNth 3 true (vx4 [1,2]) = vx5 [1,2,3] by decide,
                show Fin.insertNth 4 true (vx4 [1,2]) = vx5 [1,2,4] by decide]
            · simp [up, show Fin.insertNth 3 true (vx4 [1,3]) = vx5 [1,3,4] by decide,
                show Fin.insertNth 4 true (vx4 [1,3]) = vx5 [1,3,4] by decide]
            · simp [up, show Fin.insertNth 3 true (vx4 [2,3]) = vx5 [2,3,4] by decide,
                show Fin.insertNth 4 true (vx4 [2,3]) = vx5 [2,3,4] by decide]
          · rw [ite_eq_right hw2, ite_eq_right hw2]
    have hdt34 := dt_wt3_of_dt hDr_deg hHhom hdt (fun M ↦ η43 M + η₃ M) 3 4 (by decide)
    simp only [phiE1Wt3_add_wt3_eq _ _ _ _ _ hη43_3, lowEta_add_wt3_eq hDr_deg _ _ hη₃_nw3,
      Fin.sum_univ_four, hagree] at hdt34
    have h3_0 : (3 : Fin 5).succAbove 0 = 0 := by decide
    have h3_1 : (3 : Fin 5).succAbove 1 = 1 := by decide
    have h3_2 : (3 : Fin 5).succAbove 2 = 2 := by decide
    have h3_3 : (3 : Fin 5).succAbove 3 = 4 := by decide
    have h4_0 : (4 : Fin 5).succAbove 0 = 0 := by decide
    have h4_1 : (4 : Fin 5).succAbove 1 = 1 := by decide
    have h4_2 : (4 : Fin 5).succAbove 2 = 2 := by decide
    have h4_3 : (4 : Fin 5).succAbove 3 = 3 := by decide
    rw [h3_0, h3_1, h3_2, h3_3, h4_0, h4_1, h4_2, h4_3, hD43_0] at hdt34
    have hprod0 : eval (phiE1Wt3 0 φ₀ 4 η₃) (pderiv (lagW3 3) H) * eval (lowEta η43 4) Dr = 0 := by
      linear_combination hdt34
    have hev0 : eval (phiE1Wt3 0 φ₀ 4 η₃) (pderiv (vx4 [0,1,2]) H) = 0 := by
      have hl3 : lagW3 (3 : Fin 4) = vx4 [0,1,2] := by decide
      rw [hl3] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_right hD43_ne
    have heq_z : eval z (pderiv (vx4 [0,1,2]) H) = eval (phiE1Wt3 0 φ₀ 4 η₃) (pderiv (vx4 [0,1,2]) H) := by
      refine eval_eq_of_deg0_outside_r2 (S := {vx4 [1,2,3]}) ?_ ?_
      · intro w hw
        rw [Finset.mem_singleton] at hw
        by_cases hw023 : w = vx4 [0,2,3]
        · subst hw023; exact hdeg_012_023
        · by_cases hw013 : w = vx4 [0,1,3]
          · subst hw013; exact hdeg_012_013
          · by_cases hw012 : w = vx4 [0,1,2]
            · subst hw012; exact hdeg_012
            · refine hwt3_dep (vx4 [0,1,2]) (by decide) w ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hw, hw023, hw013, hw012⟩
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        unfold phiE1Wt3
        rw [ite_eq_right (by decide), ite_eq_left (by decide),
          show (4 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
          show lo 0 (lagW3 0) = vx5 [2,3,4] by decide]
        simp only [η₃, true_or, ite_true]; field_simp [hφ]
    rw [heq_z, hev0]
  have hd_012 : H.degreeOf (vx4 [0,1,2]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_012
  -- Step 3: `H` now depends ONLY on `{123} ∪ {wt ≤ 2}`! Kill all 11 `wt ≤ 2` variables via `(1)` on `j = 1`!
  have hS_step3 : ∀ w : V4, w ∉ insert (vx4 [1,2,3]) (Finset.univ.filter fun u : V4 ↦ Cube.weight u ≤ 2) →
      H.degreeOf w = 0 := by
    intro w hw
    have hcases : w = top4V ∨ w = vx4 [0,2,3] ∨ w = vx4 [0,1,3] ∨ w = vx4 [0,1,2] := by
      revert w hw; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact htop
    · exact hd_023
    · exact hd_013
    · exact hd_012
  have hkill_le2 : ∀ v : V4, Cube.weight v ≤ 2 → H.degreeOf v = 0 := by
    intro v hv
    obtain ⟨j', hjj', hj'_dat, hlo0, hlo1, hlo2, hlo3⟩ := n0_zero_step3_faces v hv
    refine degreeOf_eq_zero_of_pderiv_eq_zero_r2 (MvPolynomial.funext fun y ↦ ?_)
    rw [map_zero]
    refine eval_pderiv_eq_zero_of_shift_const_r2 fun t ↦ ?_
    let η : V5 → K := fun M ↦
      if M 1 = true then y (Fin.removeNth 1 M)
      else if M = vx5 [2,3,4] then y (vx4 [1,2,3]) / φ₀
      else 0
    have h1_eq : eval (phiE1 0 φ₀ a b 1 η) H = eval y H := by
      refine eval_eq_of_deg0_outside_r2 hS_step3 fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | hwle
      · unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide),
          ite_eq_left (by decide), ite_eq_left rfl]; dsimp only
        rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide,
          show lo 0 (lagW3 0) = vx5 [2,3,4] by decide,
          show lo 0 (vx4 [1,2]) = vx5 [2,3] by decide,
          show lo 0 (vx4 [1,3]) = vx5 [2,4] by decide,
          show lo 0 (vx4 [2,3]) = vx5 [3,4] by decide]
        simp only [η, show (vx5 [2,3,4] : V5) 1 = false by decide,
          show (vx5 [2,3] : V5) 1 = false by decide, show (vx5 [2,4] : V5) 1 = false by decide,
          show (vx5 [3,4] : V5) 1 = false by decide,
          show (vx5 [2,3] : V5) ≠ vx5 [2,3,4] by decide,
          show (vx5 [2,4] : V5) ≠ vx5 [2,3,4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [2,3,4] by decide,
          Bool.false_eq_true, ite_false, ite_true]
        field_simp [hφ]; ring
      · have hwt : w ≠ top4V := by rintro rfl; revert hwle; decide
        have hw3 : Cube.weight w ≠ 3 := by omega
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hw3]; dsimp only
        dsimp only [η]; unfold up
        have hsame : (Fin.insertNth 1 true w : V5) 1 = true := by simp
        rw [ite_eq_left hsame, Fin.removeNth_insertNth]
    let η' : V5 → K := fun M ↦ if M = up 1 v then η M + t else η M
    have h1_shift : eval (phiE1 0 φ₀ a b 1 η') H = eval (update y v (y v + t)) H := by
      refine eval_eq_of_deg0_outside_r2 hS_step3 fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | hwle
      · rw [update_of_ne (by rintro rfl; revert hv; decide)]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide),
          ite_eq_left (by decide), ite_eq_left rfl]; dsimp only
        rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [1,2,3])) = 0 by decide]
        simp only [η', hlo0, hlo1, hlo2, hlo3, ite_false]
        rw [show lo 0 (lagW3 0) = vx5 [2,3,4] by decide,
          show lo 0 (vx4 [1,2]) = vx5 [2,3] by decide,
          show lo 0 (vx4 [1,3]) = vx5 [2,4] by decide,
          show lo 0 (vx4 [2,3]) = vx5 [3,4] by decide]
        simp only [η, show (vx5 [2,3,4] : V5) 1 = false by decide,
          show (vx5 [2,3] : V5) 1 = false by decide, show (vx5 [2,4] : V5) 1 = false by decide,
          show (vx5 [3,4] : V5) 1 = false by decide,
          show (vx5 [2,3] : V5) ≠ vx5 [2,3,4] by decide,
          show (vx5 [2,4] : V5) ≠ vx5 [2,3,4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [2,3,4] by decide,
          Bool.false_eq_true, ite_false, ite_true]
        field_simp [hφ]; ring
      · have hwt : w ≠ top4V := by rintro rfl; revert hwle; decide
        have hw3 : Cube.weight w ≠ 3 := by omega
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hw3]; dsimp only
        by_cases hwv : w = v
        · subst hwv; rw [update_self]; dsimp only [η']
          rw [ite_eq_left rfl]; dsimp only [η]; unfold up
          have hsame : (Fin.insertNth 1 true w : V5) 1 = true := by simp
          rw [ite_eq_left hsame, Fin.removeNth_insertNth]
        · rw [update_of_ne hwv]; dsimp only [η']
          rw [ite_eq_right (fun hc ↦ hwv (up_inj_r2 1 hc))]; dsimp only [η]; unfold up
          have hsame : (Fin.insertNth 1 true w : V5) 1 = true := by simp
          rw [ite_eq_left hsame, Fin.removeNth_insertNth]
    have hj'_fix : eval (phiE1 0 φ₀ a b j' η') H = eval (phiE1 0 φ₀ a b j' η) H := by
      refine eval_eq_of_deg0_outside_r2 hS_step3 fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | hwle
      · unfold phiE1 PoleJetGood.mt thE1 w2Triple
        simp only [show PoleJetGood.top4 = top4V from rfl,
          show (vx4 [1,2,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [1,2,3]) = 3 by decide, ite_true]
        have hjm : j'.succAbove (lagIdx (vx4 [1,2,3])) = 0 := by
          have : lagIdx (vx4 [1,2,3]) = 0 := by decide
          rw [this, ← hjj']; decide
        rw [hjm]
        simp only [η', hlo0, hlo1, hlo2, hlo3, ite_false]
      · have hwt : w ≠ top4V := by rintro rfl; revert hwle; decide
        have hw3 : Cube.weight w ≠ 3 := by omega
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hwt,
          ite_eq_right hw3, ite_eq_right hw3]; dsimp only
        simp [η', hj'_dat w hwle]
    rw [← h1_shift, hsame η' 1 j' hjj', hj'_fix, ← hsame η 1 j' hjj', h1_eq]
  -- Conclude `DepOn H {lagW3 0}` and `H = 0` via `barMap`!
  refine eq_zero_of_depOn_q_of_barMap (lagW3 0) H ?_ hbar
  intro y₁ y₂ hagree
  refine eval_eq_of_deg0_outside_r2 (S := {lagW3 0}) ?_ ?_
  · intro w hw
    rw [Finset.mem_singleton] at hw
    by_cases hwle : Cube.weight w ≤ 2
    · exact hkill_le2 w hwle
    · refine hS_step3 w ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨by simpa [show (vx4 [1,2,3] : V4) = lagW3 0 by decide] using hw, hwle⟩
  · intro w hw; rw [Finset.mem_singleton.mp hw]; exact hagree

/-! ### 4. `n₀ = 1` All-Degree Rigidity (`rigid_revN1_r2_n0_one`) -/

private theorem lowEta_1_eq_2_n0_one {Dr : MvPolynomial V4 K}
    (hDr_deg : ∀ v : V4, v 1 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (η : V5 → K) : eval (lowEta η 2) Dr = eval (lowEta η 1) Dr := by
  refine eval_eq_of_deg0_outside_r2
    (S := Finset.univ.filter fun v : V4 ↦ v 1 = false ∧ v ≠ top4V) ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv
    by_cases h1 : v 1 = false
    · exact hDr_deg v (Or.inr (Or.inr (Or.inr (hv h1))))
    · refine hDr_deg v (Or.inl ?_)
      cases h : v 1
      · exact absurd h h1
      · rfl
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold lowEta
    rw [ite_eq_right hv.2, ite_eq_right hv.2]
    have hlo : (Fin.insertNth 2 false v : V5) = Fin.insertNth 1 false v := by
      have : ∀ w : V4, w 1 = false → (Fin.insertNth 2 false w : V5) = Fin.insertNth 1 false w := by decide
      exact this v hv.1
    rw [hlo]

private theorem exists_Dr_diff_n0_one [Infinite K] {Dr : MvPolynomial V4 K} (hDr : Dr ≠ 0)
    (hDr_deg : ∀ v : V4, v 1 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr)
    (hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0) :
    (∃ η₀ : V5 → K, (∀ M : V5, Cube.weight M = 3 → η₀ M = 0) ∧
      eval (lowEta η₀ 3) Dr ≠ 0 ∧ eval (lowEta η₀ 2) Dr = 0) ∧
    (∃ η₀ : V5 → K, (∀ M : V5, Cube.weight M = 3 → η₀ M = 0) ∧
      eval (lowEta η₀ 4) Dr ≠ 0 ∧ eval (lowEta η₀ 3) Dr = 0) := by
  obtain ⟨y, hy⟩ : ∃ y : V4 → K, eval y Dr ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hDr (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  have hS_out : ∀ v : V4, v ∉ ({vx4 [0], vx4 [2], vx4 [3], vx4 [0,2], vx4 [0,3], vx4 [2,3]} : Finset V4) →
      Dr.degreeOf v = 0 := fun v hv ↦ hDr_deg v (by revert v hv; decide)
  constructor
  · -- `(3, 2)`: shift `y` by `-y [0,3]` on wt 2!
    let y' : V4 → K := fun v ↦ y v + if Cube.weight v = 2 then -y (vx4 [0,3]) else 0
    have hy' : eval y' Dr ≠ 0 := by rwa [hDr_tr]
    let η₀ : V5 → K := fun M ↦
      if M = vx5 [0] then y' (vx4 [0])
      else if M = vx5 [2] then y' (vx4 [2])
      else if M = vx5 [4] then y' (vx4 [3])
      else if M = vx5 [0,2] then y' (vx4 [0,2])
      else if M = vx5 [2,4] then y' (vx4 [2,3])
      else 0
    refine ⟨η₀, fun M hM ↦ ?_, ?_, ?_⟩
    · dsimp only [η₀]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    · have heq : eval (lowEta η₀ 3) Dr = eval y' Dr := by
        refine eval_eq_of_deg0_outside_r2 hS_out fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [0]) = vx5 [0] by decide,
            show (vx4 [0] : V4) ≠ top4V by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [2]) = vx5 [2] by decide,
            show (vx4 [2] : V4) ≠ top4V by decide, show (vx5 [2] : V5) ≠ vx5 [0] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [3]) = vx5 [4] by decide,
            show (vx4 [3] : V4) ≠ top4V by decide, show (vx5 [4] : V5) ≠ vx5 [0] by decide,
            show (vx5 [4] : V5) ≠ vx5 [2] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [0,2]) = vx5 [0,2] by decide,
            show (vx4 [0,2] : V4) ≠ top4V by decide, show (vx5 [0,2] : V5) ≠ vx5 [0] by decide,
            show (vx5 [0,2] : V5) ≠ vx5 [2] by decide, show (vx5 [0,2] : V5) ≠ vx5 [4] by decide]
        · simp only [lowEta, η₀, show (vx4 [0,3] : V4) ≠ top4V by decide, ite_false,
            show Fin.insertNth 3 false (vx4 [0,3]) = vx5 [0,4] by decide,
            show (vx5 [0,4] : V5) ≠ vx5 [0] by decide, show (vx5 [0,4] : V5) ≠ vx5 [2] by decide,
            show (vx5 [0,4] : V5) ≠ vx5 [4] by decide, show (vx5 [0,4] : V5) ≠ vx5 [0,2] by decide,
            show (vx5 [0,4] : V5) ≠ vx5 [2,4] by decide, y',
            show Cube.weight (vx4 [0,3]) = 2 by decide, ite_true, add_neg_cancel]
        · simp [lowEta, η₀, show Fin.insertNth 3 false (vx4 [2,3]) = vx5 [2,4] by decide,
            show (vx4 [2,3] : V4) ≠ top4V by decide, show (vx5 [2,4] : V5) ≠ vx5 [0] by decide,
            show (vx5 [2,4] : V5) ≠ vx5 [2] by decide, show (vx5 [2,4] : V5) ≠ vx5 [4] by decide,
            show (vx5 [2,4] : V5) ≠ vx5 [0,2] by decide]
      rwa [heq]
    · refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
      have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
      have hne : Fin.insertNth 2 false v ≠ vx5 [0] ∧ Fin.insertNth 2 false v ≠ vx5 [2] ∧
          Fin.insertNth 2 false v ≠ vx5 [4] ∧ Fin.insertNth 2 false v ≠ vx5 [0,2] ∧
          Fin.insertNth 2 false v ≠ vx5 [2,4] := by revert v hv hvn; decide
      simp [lowEta, hvt, η₀, hne]
  · -- `(4, 3)`: shift `y` by `-y [0,2]` on wt 2!
    let y' : V4 → K := fun v ↦ y v + if Cube.weight v = 2 then -y (vx4 [0,2]) else 0
    have hy' : eval y' Dr ≠ 0 := by rwa [hDr_tr]
    let η₀ : V5 → K := fun M ↦
      if M = vx5 [0] then y' (vx4 [0])
      else if M = vx5 [2] then y' (vx4 [2])
      else if M = vx5 [3] then y' (vx4 [3])
      else if M = vx5 [0,3] then y' (vx4 [0,3])
      else if M = vx5 [2,3] then y' (vx4 [2,3])
      else 0
    refine ⟨η₀, fun M hM ↦ ?_, ?_, ?_⟩
    · dsimp only [η₀]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    · have heq : eval (lowEta η₀ 4) Dr = eval y' Dr := by
        refine eval_eq_of_deg0_outside_r2 hS_out fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [0]) = vx5 [0] by decide,
            show (vx4 [0] : V4) ≠ top4V by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [2]) = vx5 [2] by decide,
            show (vx4 [2] : V4) ≠ top4V by decide, show (vx5 [2] : V5) ≠ vx5 [0] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [3]) = vx5 [3] by decide,
            show (vx4 [3] : V4) ≠ top4V by decide, show (vx5 [3] : V5) ≠ vx5 [0] by decide,
            show (vx5 [3] : V5) ≠ vx5 [2] by decide]
        · simp only [lowEta, η₀, show (vx4 [0,2] : V4) ≠ top4V by decide, ite_false,
            show Fin.insertNth 4 false (vx4 [0,2]) = vx5 [0,2] by decide,
            show (vx5 [0,2] : V5) ≠ vx5 [0] by decide, show (vx5 [0,2] : V5) ≠ vx5 [2] by decide,
            show (vx5 [0,2] : V5) ≠ vx5 [3] by decide, show (vx5 [0,2] : V5) ≠ vx5 [0,3] by decide,
            show (vx5 [0,2] : V5) ≠ vx5 [2,3] by decide, y',
            show Cube.weight (vx4 [0,2]) = 2 by decide, ite_true, add_neg_cancel]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [0,3]) = vx5 [0,3] by decide,
            show (vx4 [0,3] : V4) ≠ top4V by decide, show (vx5 [0,3] : V5) ≠ vx5 [0] by decide,
            show (vx5 [0,3] : V5) ≠ vx5 [2] by decide, show (vx5 [0,3] : V5) ≠ vx5 [3] by decide]
        · simp [lowEta, η₀, show Fin.insertNth 4 false (vx4 [2,3]) = vx5 [2,3] by decide,
            show (vx4 [2,3] : V4) ≠ top4V by decide, show (vx5 [2,3] : V5) ≠ vx5 [0] by decide,
            show (vx5 [2,3] : V5) ≠ vx5 [2] by decide, show (vx5 [2,3] : V5) ≠ vx5 [3] by decide,
            show (vx5 [2,3] : V5) ≠ vx5 [0,3] by decide]
      rwa [heq]
    · refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
      have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
      have hne : Fin.insertNth 3 false v ≠ vx5 [0] ∧ Fin.insertNth 3 false v ≠ vx5 [2] ∧
          Fin.insertNth 3 false v ≠ vx5 [3] ∧ Fin.insertNth 3 false v ≠ vx5 [0,3] ∧
          Fin.insertNth 3 false v ≠ vx5 [2,3] := by revert v hv hvn; decide
      simp [lowEta, hvt, η₀, hne]

/-- Explicit right-inverse lifting ANY `y : V4 → K` (`y top4V = 0`) onto `phiE1 1 φ₀ a b 1`
for ALL coordinates EXCEPT `123` (and fixing `η(3) = w2, η(4) = w3`, all other `wt ≤ 2` off `bit 1` = 0)! -/
private def lift1_n1 (φ₀ w2 w3 : K) (y : V4 → K) (M : V5) : K :=
  if M 1 = true then y (Fin.removeNth 1 M)
  else if M = vx5 [3] then w2
  else if M = vx5 [4] then w3
  else if M = vx5 [0,3,4] then y (vx4 [0,2,3]) / φ₀
  else if M = vx5 [0,2,4] then y (vx4 [0,1,3]) / φ₀
  else if M = vx5 [0,2,3] then y (vx4 [0,1,2]) / φ₀
  else 0

private theorem phiE1_lift1_n1 {φ₀ : K} (hφ : φ₀ ≠ 0) (a b w2 w3 : K) (y : V4 → K)
    (htop : y top4V = 0) (v : V4) (hv123 : v ≠ vx4 [1,2,3]) :
    phiE1 1 φ₀ a b 1 (lift1_n1 φ₀ w2 w3 y) v = y v := by
  unfold phiE1 PoleJetGood.mt thE1 w2Triple
  rw [show PoleJetGood.top4 = top4V from rfl]
  by_cases hvtop : v = top4V
  · subst hvtop; simp [htop]
  · rw [ite_eq_right hvtop]
    by_cases hw3 : Cube.weight v = 3
    · rw [ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0), ite_eq_left rfl]; dsimp only
      have hc : v = vx4 [0,2,3] ∨ v = vx4 [0,1,3] ∨ v = vx4 [0,1,2] := by
        revert v hw3 hv123; decide
      rcases hc with rfl | rfl | rfl
      · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 2 by decide,
          show lo 2 (lagW3 1) = vx5 [0,3,4] by decide,
          show lo 2 (vx4 [0,2]) = vx5 [0,3] by decide,
          show lo 2 (vx4 [0,3]) = vx5 [0,4] by decide,
          show lo 2 (vx4 [2,3]) = vx5 [3,4] by decide]
        unfold lift1_n1
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
      · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide,
          show lo 3 (lagW3 1) = vx5 [0,2,4] by decide,
          show lo 3 (vx4 [0,2]) = vx5 [0,2] by decide,
          show lo 3 (vx4 [0,3]) = vx5 [0,4] by decide,
          show lo 3 (vx4 [2,3]) = vx5 [2,4] by decide]
        unfold lift1_n1
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
      · rw [show (1 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
          show lo 4 (lagW3 1) = vx5 [0,2,3] by decide,
          show lo 4 (vx4 [0,2]) = vx5 [0,2] by decide,
          show lo 4 (vx4 [0,3]) = vx5 [0,3] by decide,
          show lo 4 (vx4 [2,3]) = vx5 [2,3] by decide]
        unfold lift1_n1
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        field_simp [hφ]; ring
    · rw [ite_eq_right hw3]; dsimp only
      unfold lift1_n1 up
      have hsame : (Fin.insertNth 1 true v : V5) 1 = true := by simp
      rw [ite_eq_left hsame, Fin.removeNth_insertNth]

private theorem n0_one_step2_kills :
    ∀ v ∈ ({vx4 [], vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4),
      Cube.weight v ≤ 2 ∧
      (∀ w : V4, Cube.weight w ≤ 2 → up 0 w ≠ up 1 v) ∧
      (∀ q : Fin 4, q ≠ 0 →
        lo ((1 : Fin 5).succAbove q) (lagW3 1) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [0,2]) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [0,3]) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [2,3]) ≠ up 1 v ∧
        lo ((0 : Fin 5).succAbove q) (lagW3 1) ≠ up 1 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [0,2]) ≠ up 1 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [0,3]) ≠ up 1 v ∧
        lo ((0 : Fin 5).succAbove q) (vx4 [2,3]) ≠ up 1 v) := by
  decide

private theorem n0_one_step3_ma :
    ∀ (u : V4) (Ma : V5) (l : Fin 5),
      ((u, Ma, l) = (vx4 [0,1,3], vx5 [0,2,4], (3 : Fin 5)) ∨
       (u, Ma, l) = (vx4 [0,1,2], vx5 [0,2,3], (4 : Fin 5))) →
      Ma 2 = true ∧
      (1 : Fin 5).succAbove 1 ≠ l.succAbove 1 ∧
      (∀ v : V4, Cube.weight v ≠ 3 → v ≠ top4V → up l v ≠ Ma) ∧
      (∀ q : Fin 4, lo (l.succAbove q) (lagW3 1) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [0,2]) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [0,3]) ≠ Ma ∧
        lo (l.succAbove q) (vx4 [2,3]) ≠ Ma) ∧
      (∀ v : V4, Cube.weight v ≠ 3 → v ≠ top4V → up 1 v ≠ Ma) ∧
      (∀ q : Fin 4, lo ((1 : Fin 5).succAbove q) (lagW3 1) = Ma ↔ lagW3 q = u) ∧
      (∀ q : Fin 4, lo ((1 : Fin 5).succAbove q) (vx4 [0,2]) ≠ Ma ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [0,3]) ≠ Ma ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [2,3]) ≠ Ma) := by
  rintro u Ma l (h | h) <;> cases h <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem n0_one_step3_mb :
    ∀ v ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4),
      Cube.weight v ≤ 2 ∧ up 1 v 1 = true ∧
      (∀ q : Fin 4, q ≠ 0 →
        lo ((1 : Fin 5).succAbove q) (lagW3 1) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [0,2]) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [0,3]) ≠ up 1 v ∧
        lo ((1 : Fin 5).succAbove q) (vx4 [2,3]) ≠ up 1 v) := by
  decide

private theorem n0_one_step5_kills :
    ∀ v ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4),
      ∃ j' : Fin 5, (2 : Fin 5).succAbove 1 = j'.succAbove 1 ∧
        (∀ w ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4), up j' w ≠ up 2 v) ∧
        lo 1 (lagW3 1) ≠ up 2 v ∧ lo 1 (vx4 [0,2]) ≠ up 2 v ∧
        lo 1 (vx4 [0,3]) ≠ up 2 v ∧ lo 1 (vx4 [2,3]) ≠ up 2 v := by
  decide

/-- **Kernel-checked:** All-degree `r ≥ 2` rigidity for `n₀ = 1`! -/
theorem rigid_revN1_r2_n0_one [CharZero K]
    {φ₀ a b : K} (hφ : φ₀ ≠ 0) {Dr : MvPolynomial V4 K} (hDr : Dr ≠ 0)
    (hDr_deg : ∀ v : V4, v 1 = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V → Dr.degreeOf v = 0)
    (hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr)
    (hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0)
    {H : MvPolynomial V4 K} {k : ℕ} (hHhom : H.IsHomogeneous k)
    (htop : H.degreeOf top4V = 0) (hMA : ∀ v : V4, v ≠ lagW3 1 → H.degreeOf v ≤ 1)
    (hbar : barMap (lagW3 1) H = 0)
    (hsame : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      eval (phiE1 1 φ₀ a b j η) H = eval (phiE1 1 φ₀ a b j' η) H)
    (hdiff2 : ∀ (η va vb : V5 → K) (j l : Fin 5), j.succAbove 1 ≠ l.succAbove 1 →
      (∀ M : V5, M (j.succAbove 1) = false → va M = 0) →
      (∀ M : V5, M (l.succAbove 1) = false → vb M = 0) →
      diff2V5 (fun e ↦ eval (phiE1 1 φ₀ a b j e) H - eval (phiE1 1 φ₀ a b l e) H) η va vb = 0)
    (hdt : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      ∑ q : Fin 4, eval (phiE1 1 φ₀ a b j η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j.succAbove q)) Dr =
      ∑ q : Fin 4, eval (phiE1 1 φ₀ a b j' η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j'.succAbove q)) Dr) :
    H = 0 := by
  -- Step 1: Kill `pderiv (123) H = 0` directly via `(3')` on `(1, 0)` with `lift1_n1`!
  have hpd_123 : pderiv (vx4 [1,2,3]) H = 0 := by
    have hdeg_123 : (pderiv (vx4 [1,2,3]) H).degreeOf (vx4 [1,2,3]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [1,2,3]) (by decide))
    have hdeg_top_123 : (pderiv (vx4 [1,2,3]) H).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V H).trans_eq htop)
    obtain ⟨z0, hz0⟩ : ∃ z0 : V4 → K, eval z0 Dr ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hDr (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
    let z1 : V4 → K := fun v ↦ z0 v + if Cube.weight v = 2 then -z0 (vx4 [2,3]) else 0
    have hz1 : eval z1 Dr ≠ 0 := by rwa [hDr_tr]
    let w2 : K := z1 (vx4 [2])
    let w3 : K := z1 (vx4 [3])
    let Dmap : V4 → MvPolynomial V4 K := fun v ↦
      if v = vx4 [0] then X bot4V
      else if v = vx4 [2] then C w2
      else if v = vx4 [3] then C w3
      else if v = vx4 [0,2] then X (vx4 [2])
      else if v = vx4 [0,3] then X (vx4 [3])
      else 0
    let Dtilde : MvPolynomial V4 K := aeval Dmap Dr
    have hDtilde_eval : ∀ y : V4 → K,
        eval y Dtilde = eval (lowEta (lift1_n1 φ₀ w2 w3 y) 0) Dr := by
      intro y
      have hev : eval y Dtilde = eval (fun v ↦ eval y (Dmap v)) Dr := by
        have hgen (F : MvPolynomial V4 K) : eval y (aeval Dmap F) = eval (fun v ↦ eval y (Dmap v)) F := by
          induction F using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p u ih => simp only [map_mul, aeval_X, eval_X, ih]
        exact hgen Dr
      rw [hev]
      refine eval_eq_of_deg0_outside_r2
        (S := {vx4 [0], vx4 [2], vx4 [3], vx4 [0,2], vx4 [0,3], vx4 [2,3]})
        (fun v hv ↦ hDr_deg v (by revert v hv; decide)) fun v hv ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [0] : V4) ≠ top4V by decide,
          show Fin.insertNth 0 false (vx4 [0]) = vx5 [1] by decide,
          show (vx5 [1] : V5) 1 = true by decide,
          show Fin.removeNth 1 (vx5 [1]) = bot4V by decide]
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [2] : V4) ≠ top4V by decide,
          show (vx4 [2] : V4) ≠ vx4 [0] by decide,
          show Fin.insertNth 0 false (vx4 [2]) = vx5 [3] by decide,
          show (vx5 [3] : V5) 1 = false by decide]
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [3] : V4) ≠ top4V by decide,
          show (vx4 [3] : V4) ≠ vx4 [0] by decide, show (vx4 [3] : V4) ≠ vx4 [2] by decide,
          show Fin.insertNth 0 false (vx4 [3]) = vx5 [4] by decide,
          show (vx5 [4] : V5) 1 = false by decide, show (vx5 [4] : V5) ≠ vx5 [3] by decide]
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [0,2] : V4) ≠ top4V by decide,
          show (vx4 [0,2] : V4) ≠ vx4 [0] by decide, show (vx4 [0,2] : V4) ≠ vx4 [2] by decide,
          show (vx4 [0,2] : V4) ≠ vx4 [3] by decide,
          show Fin.insertNth 0 false (vx4 [0,2]) = vx5 [1,3] by decide,
          show (vx5 [1,3] : V5) 1 = true by decide,
          show Fin.removeNth 1 (vx5 [1,3]) = vx4 [2] by decide]
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [0,3] : V4) ≠ top4V by decide,
          show (vx4 [0,3] : V4) ≠ vx4 [0] by decide, show (vx4 [0,3] : V4) ≠ vx4 [2] by decide,
          show (vx4 [0,3] : V4) ≠ vx4 [3] by decide, show (vx4 [0,3] : V4) ≠ vx4 [0,2] by decide,
          show Fin.insertNth 0 false (vx4 [0,3]) = vx5 [1,4] by decide,
          show (vx5 [1,4] : V5) 1 = true by decide,
          show Fin.removeNth 1 (vx5 [1,4]) = vx4 [3] by decide]
      · simp [Dmap, lowEta, lift1_n1, show (vx4 [2,3] : V4) ≠ top4V by decide,
          show (vx4 [2,3] : V4) ≠ vx4 [0] by decide, show (vx4 [2,3] : V4) ≠ vx4 [2] by decide,
          show (vx4 [2,3] : V4) ≠ vx4 [3] by decide, show (vx4 [2,3] : V4) ≠ vx4 [0,2] by decide,
          show (vx4 [2,3] : V4) ≠ vx4 [0,3] by decide,
          show Fin.insertNth 0 false (vx4 [2,3]) = vx5 [3,4] by decide,
          show (vx5 [3,4] : V5) 1 = false by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [3] by decide, show (vx5 [3,4] : V5) ≠ vx5 [4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [3,4] : V5) ≠ vx5 [0,2,4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [0,2,3] by decide]
    have hDtilde_ne : Dtilde ≠ 0 := by
      intro h0
      let y_wit : V4 → K := fun v ↦
        if v = bot4V then z1 (vx4 [0])
        else if v = vx4 [2] then z1 (vx4 [0,2])
        else if v = vx4 [3] then z1 (vx4 [0,3])
        else 0
      have h1 := congrArg (MvPolynomial.eval y_wit) h0
      rw [map_zero, hDtilde_eval] at h1
      have h2 : eval (lowEta (lift1_n1 φ₀ w2 w3 y_wit) 0) Dr = eval z1 Dr := by
        refine eval_eq_of_deg0_outside_r2
          (S := {vx4 [0], vx4 [2], vx4 [3], vx4 [0,2], vx4 [0,3], vx4 [2,3]})
          (fun v hv ↦ hDr_deg v (by revert v hv; decide)) fun v hv ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [lowEta, lift1_n1, y_wit, show (vx4 [0] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [0]) = vx5 [1] by decide,
            show (vx5 [1] : V5) 1 = true by decide,
            show Fin.removeNth 1 (vx5 [1]) = bot4V by decide]
        · simp [lowEta, lift1_n1, w2, show (vx4 [2] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [2]) = vx5 [3] by decide,
            show (vx5 [3] : V5) 1 = false by decide]
        · simp [lowEta, lift1_n1, w3, show (vx4 [3] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [3]) = vx5 [4] by decide,
            show (vx5 [4] : V5) 1 = false by decide, show (vx5 [4] : V5) ≠ vx5 [3] by decide]
        · simp [lowEta, lift1_n1, y_wit, show (vx4 [0,2] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [0,2]) = vx5 [1,3] by decide,
            show (vx5 [1,3] : V5) 1 = true by decide,
            show Fin.removeNth 1 (vx5 [1,3]) = vx4 [2] by decide,
            show (vx4 [2] : V4) ≠ bot4V by decide]
        · simp [lowEta, lift1_n1, y_wit, show (vx4 [0,3] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [0,3]) = vx5 [1,4] by decide,
            show (vx5 [1,4] : V5) 1 = true by decide,
            show Fin.removeNth 1 (vx5 [1,4]) = vx4 [3] by decide,
            show (vx4 [3] : V4) ≠ bot4V by decide, show (vx4 [3] : V4) ≠ vx4 [2] by decide]
        · simp [lowEta, lift1_n1, z1, show (vx4 [2,3] : V4) ≠ top4V by decide,
            show Fin.insertNth 0 false (vx4 [2,3]) = vx5 [3,4] by decide,
            show (vx5 [3,4] : V5) 1 = false by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [3] by decide, show (vx5 [3,4] : V5) ≠ vx5 [4] by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [3,4] : V5) ≠ vx5 [0,2,4] by decide,
            show (vx5 [3,4] : V5) ≠ vx5 [0,2,3] by decide,
            show Cube.weight (vx4 [2,3]) = 2 by decide]
      exact hz1 (h2.symm.trans h1)
    have hprod0 : pderiv (vx4 [1,2,3]) H * Dtilde = 0 := by
      have htop_prod : (pderiv (vx4 [1,2,3]) H * Dtilde).degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le top4V _ _).trans ?_)
        rw [hdeg_top_123, zero_add]
        have hDt_top : Dtilde.degreeOf top4V = 0 := by
          have hgen (F : MvPolynomial V4 K) : (aeval Dmap F).degreeOf top4V = 0 := by
            induction F using MvPolynomial.induction_on with
            | C c => simp [degreeOf_C]
            | add p q hp hq =>
              rw [map_add]
              exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
            | mul_X p u ih =>
              rw [map_mul, aeval_X]
              refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
              rw [ih, zero_add]
              dsimp only [Dmap]
              split_ifs <;> simp [degreeOf_X, degreeOf_C,
                show (top4V : V4) ≠ bot4V by decide, show (top4V : V4) ≠ vx4 [2] by decide,
                show (top4V : V4) ≠ vx4 [3] by decide]
          exact hgen Dr
        exact le_of_eq hDt_top
      refine eval_eq_zero_of_eval_on_top0 htop_prod fun y hy ↦ ?_
      rw [map_mul, hDtilde_eval]
      have hDr_other : ∀ m : Fin 5, m ≠ 0 → eval (lowEta (lift1_n1 φ₀ w2 w3 y) m) Dr = 0 := by
        intro m hm
        refine eval_Dr_eq_zero_of_w2_n0_false_zero hDr_deg hDr_w2 fun v hv hvn ↦ ?_
        have hvt : v ≠ top4V := by rintro rfl; revert hv; decide
        have hprops : (Fin.insertNth m false v : V5) 1 = false ∧
            Fin.insertNth m false v ≠ vx5 [3] ∧ Fin.insertNth m false v ≠ vx5 [4] ∧
            Fin.insertNth m false v ≠ vx5 [0,3,4] ∧ Fin.insertNth m false v ≠ vx5 [0,2,4] ∧
            Fin.insertNth m false v ≠ vx5 [0,2,3] := by revert m hm v hv hvn; decide
        simp [lowEta, hvt, lift1_n1, hprops]
      have hdt10 := hdt (lift1_n1 φ₀ w2 w3 y) 1 0 (by decide)
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hdt10
      rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
        show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
        hDr_other 1 (by decide), hDr_other 2 (by decide), hDr_other 3 (by decide),
        hDr_other 4 (by decide)] at hdt10
      simp only [mul_zero, add_zero] at hdt10
      have hl0 : lagW3 (0 : Fin 4) = vx4 [1,2,3] := by decide
      rw [hl0] at hdt10
      have heq_ev : eval y (pderiv (vx4 [1,2,3]) H) =
          eval (phiE1 1 φ₀ a b 1 (lift1_n1 φ₀ w2 w3 y)) (pderiv (vx4 [1,2,3]) H) := by
        rw [← eval₂_id, ← eval₂_id]
        exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg_123 fun v hv ↦
          (phiE1_lift1_n1 hφ a b w2 w3 y hy v hv).symm
      rw [heq_ev]
      exact hdt10
    exact (mul_eq_zero.mp hprod0).resolve_right hDtilde_ne
  have hd_123 : H.degreeOf (vx4 [1,2,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_123
  -- Step 2: Kill `{bot, 1, 2, 3, 12, 13, 23}` via `(1)` on `(1, 0)`!
  have hkill_step2 : ∀ v ∈ ({vx4 [], vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4),
      H.degreeOf v = 0 := by
    intro v hv
    obtain ⟨hvle, h0_dat, hth_fix⟩ := n0_one_step2_kills v hv
    refine degreeOf_eq_zero_of_pderiv_eq_zero_r2 (eval_eq_zero_of_eval_on_top0
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V H).trans_eq htop)) fun y hy ↦ ?_)
    refine eval_pderiv_eq_zero_of_shift_const_r2 fun t ↦ ?_
    let η := lift1_n1 φ₀ 0 0 y
    let η' : V5 → K := fun M ↦ if M = up 1 v then η M + t else η M
    have h1_base : eval (phiE1 1 φ₀ a b 1 η) H = eval y H := by
      rw [← eval₂_id, ← eval₂_id]
      exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦
        phiE1_lift1_n1 hφ a b 0 0 y hy w hw
    have h1_shift : eval (phiE1 1 φ₀ a b 1 η') H = eval (update y v (y v + t)) H := by
      rw [← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      by_cases hwv : w = v
      · subst hwv; rw [update_self]
        have hwt : w ≠ top4V := by rintro rfl; revert hvle; decide
        have hw3 : Cube.weight w ≠ 3 := by omega
        rw [← phiE1_lift1_n1 hφ a b 0 0 y hy w hw]
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hwt,
          ite_eq_right hw3, ite_eq_right hw3]; dsimp only [η']
        rw [ite_eq_left rfl]
      · rw [update_of_ne hwv, ← phiE1_lift1_n1 hφ a b 0 0 y hy w hw]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl]
        by_cases hwt : w = top4V
        · simp [hwt]
        · rw [ite_eq_right hwt, ite_eq_right hwt]
          by_cases hw3 : Cube.weight w = 3
          · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
              ite_eq_left rfl]; dsimp only
            have hq0 : lagIdx w ≠ 0 := fun hc ↦ hw ((lagW3_lagIdx_r2 w hw3).symm.trans (by rw [hc]; decide))
            obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hth_fix (lagIdx w) hq0
            simp only [η', h1, h2, h3, h4, ite_false]; rfl
          · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
            have hne : up 1 w ≠ up 1 v := fun hc ↦ hwv (up_inj_r2 1 hc)
            simp only [η', hne, ite_false]; rfl
    have h0_fix : eval (phiE1 1 φ₀ a b 0 η') H = eval (phiE1 1 φ₀ a b 0 η) H := by
      rw [← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      unfold phiE1 PoleJetGood.mt thE1 w2Triple
      rw [show PoleJetGood.top4 = top4V from rfl]
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
            ite_eq_left rfl]; dsimp only
          have hq0 : lagIdx w ≠ 0 := fun hc ↦ hw ((lagW3_lagIdx_r2 w hw3).symm.trans (by rw [hc]; decide))
          obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := hth_fix (lagIdx w) hq0
          simp only [η', h1, h2, h3, h4, ite_false]
        · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
          have hwle : Cube.weight w ≤ 2 := by
            have := Cube.CountingCompletion.weight_le w
            have hw4 : Cube.weight w ≠ 4 := fun h4 ↦ hwt (eq_top4V_of_wt4_r2 w h4)
            omega
          simp only [η', h0_dat w hwle, ite_false]
    rw [← h1_shift, hsame η' 1 0 (by decide), h0_fix, ← hsame η 1 0 (by decide), h1_base]
  -- Step 3: Kill `pderiv v (pderiv u H) = 0` for `u ∈ {013, 012}` and `v ∈ {0, 01, 02, 03}` via `(2)`!
  have hstep3 : ∀ u ∈ ({vx4 [0,1,3], vx4 [0,1,2]} : Finset V4),
      ∀ v ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4),
        pderiv v (pderiv u H) = 0 := by
    intro u hu v hv
    have htri : ∃ (Ma : V5) (l : Fin 5),
        ((u, Ma, l) = (vx4 [0,1,3], vx5 [0,2,4], (3 : Fin 5)) ∨
         (u, Ma, l) = (vx4 [0,1,2], vx5 [0,2,3], (4 : Fin 5))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨vx5 [0,2,4], 3, Or.inl rfl⟩
      · exact ⟨vx5 [0,2,3], 4, Or.inr rfl⟩
    obtain ⟨Ma, l, hmem⟩ := htri
    obtain ⟨hMa2, hne_grp, hl_dat, hl_th, h1_dat, h1_th_iff, h1_w2⟩ := n0_one_step3_ma u Ma l hmem
    obtain ⟨hvle, hMb1, h1_mb_th⟩ := n0_one_step3_mb v hv
    have hu_ne_lag1 : u ≠ lagW3 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide
    have huv : u ≠ v := by
      intro heq; subst heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> revert hvle <;> decide
    have htop_uv : (pderiv v (pderiv u H)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans
        ((pderiv_degreeOf_le_bt u top4V H).trans_eq htop))
    refine eval_eq_zero_of_eval_on_top0 htop_uv fun y hy ↦ ?_
    refine eval_pderiv_pderiv_eq_zero_of_diff2 huv (hMA u hu_ne_lag1) hφ fun ta tb ↦ ?_
    let η := lift1_n1 φ₀ 0 0 y
    let va : V5 → K := fun M ↦ if M = Ma then ta else 0
    let vb : V5 → K := fun M ↦ if M = up 1 v then tb else 0
    have hva_supp : ∀ M : V5, M ((1 : Fin 5).succAbove 1) = false → va M = 0 := fun M hM ↦ by
      have h2 : (1 : Fin 5).succAbove 1 = 2 := by decide
      rw [h2] at hM
      have hne : M ≠ Ma := fun h ↦ by rw [h, hMa2] at hM; exact Bool.noConfusion hM
      simp [va, hne]
    have hvb_supp : ∀ M : V5, M (l.succAbove 1) = false → vb M = 0 := fun M hM ↦ by
      have hl1 : l.succAbove 1 = 1 := by
        have h1s : (1 : Fin 5).succAbove 1 = 2 := by decide
        have : ∀ l' : Fin 5, l'.succAbove 1 ≠ 2 → l'.succAbove 1 = 1 := by decide
        exact this l (by rw [← h1s]; exact hne_grp.symm)
      rw [hl1] at hM
      have hne : M ≠ up 1 v := fun h ↦ by rw [h, hMb1] at hM; exact Bool.noConfusion hM
      simp [vb, hne]
    have hl_fix : ∀ e : V5 → K, phiE1 1 φ₀ a b l (fun M ↦ e M + va M) = phiE1 1 φ₀ a b l e := by
      intro e; funext w
      unfold phiE1 PoleJetGood.mt thE1 w2Triple
      rw [show PoleJetGood.top4 = top4V from rfl]
      by_cases hwt : w = top4V
      · simp [hwt]
      · rw [ite_eq_right hwt, ite_eq_right hwt]
        by_cases hw3 : Cube.weight w = 3
        · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
            ite_eq_left rfl]; dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hl_th (lagIdx w)
          simp [va, h1, h2, h3, h4]
        · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
          simp [va, hl_dat w hw3 hwt]
    have h1_va : ∀ e : V5 → K, eval (phiE1 1 φ₀ a b 1 (fun M ↦ e M + va M)) H =
        eval (update (phiE1 1 φ₀ a b 1 e) u (phiE1 1 φ₀ a b 1 e u + φ₀ * ta)) H := by
      intro e
      rw [← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w _ ↦ ?_
      by_cases hwu : w = u
      · subst w; rw [update_self]
        have huw3 : Cube.weight u = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> decide
        have hutop : u ≠ top4V := by rintro rfl; revert huw3; decide
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hutop, ite_eq_right hutop,
          ite_eq_left huw3, ite_eq_left huw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
          ite_eq_left rfl]; dsimp only
        have hhit : lo ((1 : Fin 5).succAbove (lagIdx u)) (lagW3 1) = Ma :=
          (h1_th_iff (lagIdx u)).mpr (lagW3_lagIdx_r2 u huw3)
        obtain ⟨h2, h3, h4⟩ := h1_w2 (lagIdx u)
        simp only [va, hhit, ite_true, h2, h3, h4, ite_false, add_zero]
        ring
      · rw [update_of_ne hwu]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl]
        by_cases hwt : w = top4V
        · simp [hwt]
        · rw [ite_eq_right hwt, ite_eq_right hwt]
          by_cases hw3 : Cube.weight w = 3
          · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
              ite_eq_left rfl]; dsimp only
            have hne : lo ((1 : Fin 5).succAbove (lagIdx w)) (lagW3 1) ≠ Ma := fun hc ↦
              hwu ((lagW3_lagIdx_r2 w hw3).symm.trans ((h1_th_iff (lagIdx w)).mp hc))
            obtain ⟨h2, h3, h4⟩ := h1_w2 (lagIdx w)
            simp only [va, hne, h2, h3, h4, ite_false, add_zero]
          · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
            simp only [va, h1_dat w hw3 hwt, ite_false, add_zero]
    have h1_vb : ∀ e : V5 → K, eval (phiE1 1 φ₀ a b 1 (fun M ↦ e M + vb M)) H =
        eval (update (phiE1 1 φ₀ a b 1 e) v (phiE1 1 φ₀ a b 1 e v + tb)) H := by
      intro e
      rw [← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      by_cases hwv : w = v
      · subst w; rw [update_self]
        have hvtop : v ≠ top4V := by rintro rfl; revert hvle; decide
        have hvw3 : Cube.weight v ≠ 3 := by omega
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hvtop, ite_eq_right hvtop,
          ite_eq_right hvw3, ite_eq_right hvw3]; dsimp only
        simp [vb]
      · rw [update_of_ne hwv]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl]
        by_cases hwt : w = top4V
        · simp [hwt]
        · rw [ite_eq_right hwt, ite_eq_right hwt]
          by_cases hw3 : Cube.weight w = 3
          · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
              ite_eq_left rfl]; dsimp only
            have hq0 : lagIdx w ≠ 0 := fun hc ↦ hw ((lagW3_lagIdx_r2 w hw3).symm.trans (by rw [hc]; decide))
            obtain ⟨h1, h2, h3, h4⟩ := h1_mb_th (lagIdx w) hq0
            simp only [vb, h1, h2, h3, h4, ite_false, add_zero]
          · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
            have hne : up 1 w ≠ up 1 v := fun hc ↦ hwv (up_inj_r2 1 hc)
            simp only [vb, hne, ite_false, add_zero]
    have h1_both : eval (phiE1 1 φ₀ a b 1 (fun M ↦ η M + va M + vb M)) H =
        eval (update (update y u (y u + φ₀ * ta)) v (y v + tb)) H := by
      have hfun : (fun M ↦ η M + va M + vb M) = (fun M ↦ (fun M' ↦ η M' + va M') M + vb M) := rfl
      rw [hfun, h1_vb]
      -- Simplify `phiE1 1 φ₀ a b 1 (fun M ↦ η M + va M)` off `123`!
      rw [← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      have h1a : phiE1 1 φ₀ a b 1 (fun M ↦ η M + va M) w =
          update (phiE1 1 φ₀ a b 1 η) u (phiE1 1 φ₀ a b 1 η u + φ₀ * ta) w := by
        by_cases hwu : w = u
        · subst w; rw [update_self]
          have huw3 : Cube.weight u = 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> decide
          have hutop : u ≠ top4V := by rintro rfl; revert huw3; decide
          unfold phiE1 PoleJetGood.mt thE1 w2Triple
          rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hutop, ite_eq_right hutop,
            ite_eq_left huw3, ite_eq_left huw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
            ite_eq_left rfl]; dsimp only
          have hhit : lo ((1 : Fin 5).succAbove (lagIdx u)) (lagW3 1) = Ma :=
            (h1_th_iff (lagIdx u)).mpr (lagW3_lagIdx_r2 u huw3)
          obtain ⟨h2, h3, h4⟩ := h1_w2 (lagIdx u)
          simp only [va, hhit, ite_true, h2, h3, h4, ite_false, add_zero]; ring
        · rw [update_of_ne hwu]
          unfold phiE1 PoleJetGood.mt thE1 w2Triple
          rw [show PoleJetGood.top4 = top4V from rfl]
          by_cases hwt : w = top4V
          · simp [hwt]
          · rw [ite_eq_right hwt, ite_eq_right hwt]
            by_cases hw3 : Cube.weight w = 3
            · rw [ite_eq_left hw3, ite_eq_left hw3, ite_eq_right (by decide : (1 : Fin 4) ≠ 0),
                ite_eq_left rfl]; dsimp only
              have hne : lo ((1 : Fin 5).succAbove (lagIdx w)) (lagW3 1) ≠ Ma := fun hc ↦
                hwu ((lagW3_lagIdx_r2 w hw3).symm.trans ((h1_th_iff (lagIdx w)).mp hc))
              obtain ⟨h2, h3, h4⟩ := h1_w2 (lagIdx w)
              simp only [va, hne, h2, h3, h4, ite_false, add_zero]
            · rw [ite_eq_right hw3, ite_eq_right hw3]; dsimp only
              simp only [va, h1_dat w hw3 hwt, ite_false, add_zero]
      have h1a_v : phiE1 1 φ₀ a b 1 (fun M ↦ η M + va M) v = y v := by
        have hv123 : v ≠ vx4 [1,2,3] := by rintro rfl; revert hvle; decide
        have hvtop : v ≠ top4V := by rintro rfl; revert hvle; decide
        have hvw3 : Cube.weight v ≠ 3 := by omega
        rw [← phiE1_lift1_n1 hφ a b 0 0 y hy v hv123]
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hvtop, ite_eq_right hvtop,
          ite_eq_right hvw3, ite_eq_right hvw3]; dsimp only
        simp only [va, h1_dat v hvw3 hvtop, ite_false, add_zero]; rfl
      by_cases hwv : w = v
      · subst w; rw [update_self, update_self, h1a_v]
      · rw [update_of_ne hwv, update_of_ne hwv, h1a]
        by_cases hwu : w = u
        · subst w; rw [update_self, update_self, phiE1_lift1_n1 hφ a b 0 0 y hy u
            (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> decide)]
        · rw [update_of_ne hwu, update_of_ne hwu, phiE1_lift1_n1 hφ a b 0 0 y hy w hw]
    have h1_va_y : eval (phiE1 1 φ₀ a b 1 (fun M ↦ η M + va M)) H = eval (update y u (y u + φ₀ * ta)) H := by
      rw [h1_va, ← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      by_cases hwu : w = u
      · subst w; rw [update_self, update_self, phiE1_lift1_n1 hφ a b 0 0 y hy u hw]
      · rw [update_of_ne hwu, update_of_ne hwu, phiE1_lift1_n1 hφ a b 0 0 y hy w hw]
    have h1_vb_y : eval (phiE1 1 φ₀ a b 1 (fun M ↦ η M + vb M)) H = eval (update y v (y v + tb)) H := by
      rw [h1_vb, ← eval₂_id, ← eval₂_id]
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦ ?_
      by_cases hwv : w = v
      · subst w; rw [update_self, update_self, phiE1_lift1_n1 hφ a b 0 0 y hy v hw]
      · rw [update_of_ne hwv, update_of_ne hwv, phiE1_lift1_n1 hφ a b 0 0 y hy w hw]
    have h1_base_y : eval (phiE1 1 φ₀ a b 1 η) H = eval y H := by
      rw [← eval₂_id, ← eval₂_id]
      exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd_123 fun w hw ↦
        phiE1_lift1_n1 hφ a b 0 0 y hy w hw
    have hd := hdiff2 η va vb 1 l hne_grp hva_supp hvb_supp
    unfold diff2V5 at hd; dsimp only at hd
    have hl1 : phiE1 1 φ₀ a b l (fun M ↦ η M + va M + vb M) =
        phiE1 1 φ₀ a b l (fun M ↦ η M + vb M) := by
      have : (fun M ↦ η M + va M + vb M) = (fun M ↦ (η M + vb M) + va M) := by funext M; ring
      rw [this, hl_fix]
    rw [hl1, hl_fix, h1_both, h1_va_y, h1_vb_y, h1_base_y] at hd
    linear_combination hd
  -- Step 4: Kill `pderiv (013) H = 0` and `pderiv (012) H = 0` via `dt_wt3_of_dt` on `(2, 3)` and `(3, 4)`!
  have hwt3_dep1 : ∀ u ∈ ({vx4 [0,1,3], vx4 [0,1,2]} : Finset V4),
      ∀ w : V4, w ∉ ({vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) →
        (pderiv u H).degreeOf w = 0 := by
    intro u hu w hw
    by_cases hwt : w = top4V
    · subst hwt
      exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V H).trans_eq htop)
    · by_cases hw123 : w = vx4 [1,2,3]
      · subst hw123
        exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u _ H).trans_eq hd_123)
      · by_cases hws2 : w ∈ ({vx4 [], vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4)
        · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u w H).trans_eq (hkill_step2 w hws2))
        · have hws3 : w ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4) := by
            revert w hw hwt hw123 hws2; decide
          exact degreeOf_eq_zero_of_pderiv_eq_zero_r2 (hstep3 u hu w hws3)
  obtain ⟨⟨η32, hη32_3, hD32_ne, hD32_0⟩, ⟨η43, hη43_3, hD43_ne, hD43_0⟩⟩ :=
    exists_Dr_diff_n0_one hDr hDr_deg hDr_tr hDr_w2
  have hpd_013 : pderiv (vx4 [0,1,3]) H = 0 := by
    have hdeg_013 : (pderiv (vx4 [0,1,3]) H).degreeOf (vx4 [0,1,3]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [0,1,3]) (by decide))
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    let η₃ : V5 → K := fun M ↦
      if M = vx5 [0,3,4] then z (vx4 [0,2,3]) / φ₀
      else if M = vx5 [0,2,4] then z (vx4 [0,2,3]) / φ₀
      else if M = vx5 [0,2,3] then z (vx4 [0,1,2]) / φ₀
      else 0
    have hη₃_nw3 : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0 := fun M hM ↦ by
      dsimp only [η₃]
      rw [ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide),
        ite_eq_right (by rintro rfl; revert hM; decide)]
    have hagree : ∀ w : V4, w ∈ ({vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2], vx4 [0,2], vx4 [0,3]} : Finset V4) →
        phiE1Wt3 1 φ₀ 2 η₃ w = phiE1Wt3 1 φ₀ 3 η₃ w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · simp only [phiE1Wt3, show (vx4 [0,2,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,2,3]) = 3 by decide, ite_true,
          show (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
          show (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide]
      · simp only [phiE1Wt3, show (vx4 [0,1,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,1,3]) = 3 by decide, ite_true,
          show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 3 by decide,
          show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,3])) = 2 by decide,
          show lo 3 (lagW3 1) = vx5 [0,2,4] by decide,
          show lo 2 (lagW3 1) = vx5 [0,3,4] by decide,
          η₃, show (vx5 [0,2,4] : V5) ≠ vx5 [0,3,4] by decide, ite_true]
      · simp only [phiE1Wt3, show (vx4 [0,1,2] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,1,2]) = 3 by decide, ite_true,
          show (2 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
          show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide]
      · simp only [phiE1Wt3, show (vx4 [0,2] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,2]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, show Fin.insertNth 2 true (vx4 [0,2]) = vx5 [0,2,3] by decide,
          show Fin.insertNth 3 true (vx4 [0,2]) = vx5 [0,2,3] by decide]
      · simp only [phiE1Wt3, show (vx4 [0,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,3]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, η₃, show Fin.insertNth 2 true (vx4 [0,3]) = vx5 [0,2,4] by decide,
          show Fin.insertNth 3 true (vx4 [0,3]) = vx5 [0,3,4] by decide,
          show (vx5 [0,2,4] : V5) ≠ vx5 [0,3,4] by decide, ite_true]
    have hev_agree : ∀ q : Fin 4,
        eval (phiE1Wt3 1 φ₀ 2 η₃) (pderiv (lagW3 q) H) =
          eval (phiE1Wt3 1 φ₀ 3 η₃) (pderiv (lagW3 q) H) := by
      intro q
      have hS_H : ∀ w : V4, w ∉ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3], vx4 [0,2,3], vx4 [0,1,3], vx4 [0,1,2]} : Finset V4) →
          (pderiv (lagW3 q) H).degreeOf w = 0 := by
        intro w hw
        by_cases hwt : w = top4V
        · subst hwt; exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V H).trans_eq htop)
        · by_cases hw123 : w = vx4 [1,2,3]
          · subst hw123; exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_123)
          · have hws2 : w ∈ ({vx4 [], vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4) := by
              revert w hw hwt hw123; decide
            exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ w H).trans_eq (hkill_step2 w hws2))
      refine eval_eq_of_deg0_outside_r2 hS_H fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · unfold phiE1Wt3; simp [show (vx4 [0] : V4) ≠ top4V by decide,
          show Cube.weight (vx4 [0]) ≠ 3 by decide, show Cube.weight (vx4 [0]) ≠ 2 by decide]
      · simp only [phiE1Wt3, show (vx4 [0,1] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,1]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, η₃, show Fin.insertNth 2 true (vx4 [0,1]) = vx5 [0,1,2] by decide,
          show Fin.insertNth 3 true (vx4 [0,1]) = vx5 [0,1,3] by decide,
          show (vx5 [0,1,2] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [0,1,2] : V5) ≠ vx5 [0,2,4] by decide,
          show (vx5 [0,1,2] : V5) ≠ vx5 [0,2,3] by decide,
          show (vx5 [0,1,3] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [0,1,3] : V5) ≠ vx5 [0,2,4] by decide,
          show (vx5 [0,1,3] : V5) ≠ vx5 [0,2,3] by decide]
      · exact hagree _ (by decide)
      · exact hagree _ (by decide)
      · exact hagree _ (by decide)
      · exact hagree _ (by decide)
      · exact hagree _ (by decide)
    have hdt23 := dt_wt3_of_dt hDr_deg hHhom hdt (fun M ↦ η32 M + η₃ M) 2 3 (by decide)
    simp only [phiE1Wt3_add_wt3_eq _ _ _ _ _ hη32_3, lowEta_add_wt3_eq hDr_deg _ _ hη₃_nw3,
      Fin.sum_univ_four, hev_agree] at hdt23
    rw [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      hD32_0] at hdt23
    have hprod0 : eval (phiE1Wt3 1 φ₀ 3 η₃) (pderiv (lagW3 2) H) * eval (lowEta η32 3) Dr = 0 := by
      linear_combination hdt23
    have hev0 : eval (phiE1Wt3 1 φ₀ 3 η₃) (pderiv (vx4 [0,1,3]) H) = 0 := by
      have hl2 : lagW3 (2 : Fin 4) = vx4 [0,1,3] := by decide
      rw [hl2] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_right hD32_ne
    have heq_z : eval z (pderiv (vx4 [0,1,3]) H) = eval (phiE1Wt3 1 φ₀ 3 η₃) (pderiv (vx4 [0,1,3]) H) := by
      refine eval_eq_of_deg0_outside_r2 (S := {vx4 [0,2,3], vx4 [0,1,2]}) ?_ ?_
      · intro w hw
        by_cases hw013 : w = vx4 [0,1,3]
        · subst hw013; exact hdeg_013
        · refine hwt3_dep1 (vx4 [0,1,3]) (by decide) w ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw ⊢
          exact ⟨hw.1, hw013, hw.2⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
            show lo 1 (lagW3 1) = vx5 [0,3,4] by decide]
          simp only [η₃, ite_true]; field_simp [hφ]
        · unfold phiE1Wt3
          rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
            show lo 4 (lagW3 1) = vx5 [0,2,3] by decide]
          simp only [η₃, show (vx5 [0,2,3] : V5) ≠ vx5 [0,3,4] by decide,
            show (vx5 [0,2,3] : V5) ≠ vx5 [0,2,4] by decide, ite_false, ite_true]
          field_simp [hφ]
    rw [heq_z, hev0]
  have hd_013 : H.degreeOf (vx4 [0,1,3]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_013
  have hpd_012 : pderiv (vx4 [0,1,2]) H = 0 := by
    have hdeg_012 : (pderiv (vx4 [0,1,2]) H).degreeOf (vx4 [0,1,2]) = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hMA (vx4 [0,1,2]) (by decide))
    have hdeg_012_013 : (pderiv (vx4 [0,1,2]) H).degreeOf (vx4 [0,1,3]) = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_013)
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    let η₃ : V5 → K := fun M ↦
      if M = vx5 [0,3,4] ∨ M = vx5 [0,2,4] ∨ M = vx5 [0,2,3] then z (vx4 [0,2,3]) / φ₀ else 0
    have hη₃_nw3 : ∀ M : V5, Cube.weight M ≠ 3 → η₃ M = 0 := fun M hM ↦ by
      dsimp only [η₃]
      rw [ite_eq_right (by rintro (rfl | rfl | rfl) <;> revert hM <;> decide)]
    have hev_agree : ∀ q : Fin 4,
        eval (phiE1Wt3 1 φ₀ 3 η₃) (pderiv (lagW3 q) H) =
          eval (phiE1Wt3 1 φ₀ 4 η₃) (pderiv (lagW3 q) H) := by
      intro q
      have hS_H : ∀ w : V4, w ∉ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3], vx4 [0,2,3], vx4 [0,1,2]} : Finset V4) →
          (pderiv (lagW3 q) H).degreeOf w = 0 := by
        intro w hw
        by_cases hwt : w = top4V
        · subst hwt; exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V H).trans_eq htop)
        · by_cases hw123 : w = vx4 [1,2,3]
          · subst hw123; exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_123)
          · by_cases hw013 : w = vx4 [0,1,3]
            · subst hw013; exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ H).trans_eq hd_013)
            · have hws2 : w ∈ ({vx4 [], vx4 [1], vx4 [2], vx4 [3], vx4 [1,2], vx4 [1,3], vx4 [2,3]} : Finset V4) := by
                revert w hw hwt hw123 hw013; decide
              exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ w H).trans_eq (hkill_step2 w hws2))
      refine eval_eq_of_deg0_outside_r2 hS_H fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · unfold phiE1Wt3; simp [show (vx4 [0] : V4) ≠ top4V by decide,
          show Cube.weight (vx4 [0]) ≠ 3 by decide, show Cube.weight (vx4 [0]) ≠ 2 by decide]
      · simp only [phiE1Wt3, show (vx4 [0,1] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,1]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, η₃, show Fin.insertNth 3 true (vx4 [0,1]) = vx5 [0,1,3] by decide,
          show Fin.insertNth 4 true (vx4 [0,1]) = vx5 [0,1,4] by decide,
          show (vx5 [0,1,3] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [0,1,3] : V5) ≠ vx5 [0,2,4] by decide,
          show (vx5 [0,1,3] : V5) ≠ vx5 [0,2,3] by decide,
          show (vx5 [0,1,4] : V5) ≠ vx5 [0,3,4] by decide, show (vx5 [0,1,4] : V5) ≠ vx5 [0,2,4] by decide,
          show (vx5 [0,1,4] : V5) ≠ vx5 [0,2,3] by decide, or_self]
      · simp only [phiE1Wt3, show (vx4 [0,2] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,2]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, η₃, show Fin.insertNth 3 true (vx4 [0,2]) = vx5 [0,2,3] by decide,
          show Fin.insertNth 4 true (vx4 [0,2]) = vx5 [0,2,4] by decide, ite_true, or_true, true_or]
      · simp only [phiE1Wt3, show (vx4 [0,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,3]) = 2 by decide, show (2 : ℕ) ≠ 3 by decide, ite_true,
          up, show Fin.insertNth 3 true (vx4 [0,3]) = vx5 [0,3,4] by decide,
          show Fin.insertNth 4 true (vx4 [0,3]) = vx5 [0,3,4] by decide]
      · simp only [phiE1Wt3, show (vx4 [0,2,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,2,3]) = 3 by decide, ite_true,
          show (3 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
          show (4 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide]
      · simp only [phiE1Wt3, show (vx4 [0,1,2] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,1,2]) = 3 by decide, ite_true,
          show (3 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 4 by decide,
          show (4 : Fin 5).succAbove (lagIdx (vx4 [0,1,2])) = 3 by decide,
          show lo 4 (lagW3 1) = vx5 [0,2,3] by decide,
          show lo 3 (lagW3 1) = vx5 [0,2,4] by decide, η₃, ite_true, or_true, true_or]
    have hdt34 := dt_wt3_of_dt hDr_deg hHhom hdt (fun M ↦ η43 M + η₃ M) 3 4 (by decide)
    simp only [phiE1Wt3_add_wt3_eq _ _ _ _ _ hη43_3, lowEta_add_wt3_eq hDr_deg _ _ hη₃_nw3,
      Fin.sum_univ_four, hev_agree] at hdt34
    rw [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      hD43_0] at hdt34
    have hprod0 : eval (phiE1Wt3 1 φ₀ 4 η₃) (pderiv (lagW3 3) H) * eval (lowEta η43 4) Dr = 0 := by
      linear_combination hdt34
    have hev0 : eval (phiE1Wt3 1 φ₀ 4 η₃) (pderiv (vx4 [0,1,2]) H) = 0 := by
      have hl3 : lagW3 (3 : Fin 4) = vx4 [0,1,2] := by decide
      rw [hl3] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_right hD43_ne
    have heq_z : eval z (pderiv (vx4 [0,1,2]) H) = eval (phiE1Wt3 1 φ₀ 4 η₃) (pderiv (vx4 [0,1,2]) H) := by
      refine eval_eq_of_deg0_outside_r2 (S := {vx4 [0,2,3]}) ?_ ?_
      · intro w hw
        rw [Finset.mem_singleton] at hw
        by_cases hw013 : w = vx4 [0,1,3]
        · subst hw013; exact hdeg_012_013
        · by_cases hw012 : w = vx4 [0,1,2]
          · subst hw012; exact hdeg_012
          · refine hwt3_dep1 (vx4 [0,1,2]) (by decide) w ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hw, hw013, hw012⟩
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        unfold phiE1Wt3
        rw [ite_eq_right (by decide), ite_eq_left (by decide),
          show (4 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
          show lo 1 (lagW3 1) = vx5 [0,3,4] by decide]
        simp only [η₃, true_or, ite_true]; field_simp [hφ]
    rw [heq_z, hev0]
  have hd_012 : H.degreeOf (vx4 [0,1,2]) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_r2 hpd_012
  -- Step 5: `H` now depends ONLY on `{0, 01, 02, 03, 023}`! Kill `{0, 01, 02, 03}` via `(1)` on `j = 2`!
  have hS_step5 : ∀ w : V4, w ∉ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3], vx4 [0,2,3]} : Finset V4) →
      H.degreeOf w = 0 := by
    intro w hw
    by_cases hwt : w = top4V
    · subst hwt; exact htop
    · by_cases hw123 : w = vx4 [1,2,3]
      · subst hw123; exact hd_123
      · by_cases hw013 : w = vx4 [0,1,3]
        · subst hw013; exact hd_013
        · by_cases hw012 : w = vx4 [0,1,2]
          · subst hw012; exact hd_012
          · exact hkill_step2 w (by revert w hw hwt hw123 hw013 hw012; decide)
  have hkill_step5 : ∀ v ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4),
      H.degreeOf v = 0 := by
    intro v hv
    have hne_023 : v ≠ vx4 [0,2,3] := by revert v hv; decide
    obtain ⟨j', hjj', hj'_dat, hlo0, hlo1, hlo2, hlo3⟩ := n0_one_step5_kills v hv
    refine degreeOf_eq_zero_of_pderiv_eq_zero_r2 (MvPolynomial.funext fun y ↦ ?_)
    rw [map_zero]
    refine eval_pderiv_eq_zero_of_shift_const_r2 fun t ↦ ?_
    let η : V5 → K := fun M ↦
      if M 2 = true then y (Fin.removeNth 2 M)
      else if M = vx5 [0,3,4] then y (vx4 [0,2,3]) / φ₀
      else 0
    let η' : V5 → K := fun M ↦ if M = up 2 v then η M + t else η M
    have h2_base : eval (phiE1 1 φ₀ a b 2 η) H = eval y H := by
      refine eval_eq_of_deg0_outside_r2 hS_step5 fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
        dsimp only [η]; unfold up
        have hsame : (Fin.insertNth 2 true (vx4 [0]) : V5) 2 = true := by simp
        rw [ite_eq_left hsame, Fin.removeNth_insertNth]
      · unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
        dsimp only [η]; unfold up
        have hsame : (Fin.insertNth 2 true (vx4 [0,1]) : V5) 2 = true := by simp
        rw [ite_eq_left hsame, Fin.removeNth_insertNth]
      · unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
        dsimp only [η]; unfold up
        have hsame : (Fin.insertNth 2 true (vx4 [0,2]) : V5) 2 = true := by simp
        rw [ite_eq_left hsame, Fin.removeNth_insertNth]
      · unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
        dsimp only [η]; unfold up
        have hsame : (Fin.insertNth 2 true (vx4 [0,3]) : V5) 2 = true := by simp
        rw [ite_eq_left hsame, Fin.removeNth_insertNth]
      · unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide),
          ite_eq_left (by decide), ite_eq_right (by decide : (1 : Fin 4) ≠ 0), ite_eq_left rfl]
        dsimp only
        rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide,
          show lo 1 (lagW3 1) = vx5 [0,3,4] by decide,
          show lo 1 (vx4 [0,2]) = vx5 [0,3] by decide,
          show lo 1 (vx4 [0,3]) = vx5 [0,4] by decide,
          show lo 1 (vx4 [2,3]) = vx5 [3,4] by decide]
        simp only [η, show (vx5 [0,3,4] : V5) 2 = false by decide,
          show (vx5 [0,3] : V5) 2 = false by decide, show (vx5 [0,4] : V5) 2 = false by decide,
          show (vx5 [3,4] : V5) 2 = false by decide,
          show (vx5 [0,3] : V5) ≠ vx5 [0,3,4] by decide,
          show (vx5 [0,4] : V5) ≠ vx5 [0,3,4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [0,3,4] by decide,
          Bool.false_eq_true, ite_false, ite_true]
        field_simp [hφ]; ring
    have h2_shift : eval (phiE1 1 φ₀ a b 2 η') H = eval (update y v (y v + t)) H := by
      refine eval_eq_of_deg0_outside_r2 hS_step5 fun w hw ↦ ?_
      by_cases hw023 : w = vx4 [0,2,3]
      · subst hw023; rw [update_of_ne hne_023.symm]
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right (by decide),
          ite_eq_left (by decide), ite_eq_right (by decide : (1 : Fin 4) ≠ 0), ite_eq_left rfl]
        dsimp only
        rw [show (2 : Fin 5).succAbove (lagIdx (vx4 [0,2,3])) = 1 by decide]
        simp only [η', hlo0, hlo1, hlo2, hlo3, ite_false]
        rw [show lo 1 (lagW3 1) = vx5 [0,3,4] by decide,
          show lo 1 (vx4 [0,2]) = vx5 [0,3] by decide,
          show lo 1 (vx4 [0,3]) = vx5 [0,4] by decide,
          show lo 1 (vx4 [2,3]) = vx5 [3,4] by decide]
        simp only [η, show (vx5 [0,3,4] : V5) 2 = false by decide,
          show (vx5 [0,3] : V5) 2 = false by decide, show (vx5 [0,4] : V5) 2 = false by decide,
          show (vx5 [3,4] : V5) 2 = false by decide,
          show (vx5 [0,3] : V5) ≠ vx5 [0,3,4] by decide,
          show (vx5 [0,4] : V5) ≠ vx5 [0,3,4] by decide,
          show (vx5 [3,4] : V5) ≠ vx5 [0,3,4] by decide,
          Bool.false_eq_true, ite_false, ite_true]
        field_simp [hφ]; ring
      · have hw_in4 : w ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4) := by
          revert w hw hw023; decide
        have hwt : w ≠ top4V := by revert w hw_in4; decide
        have hw3 : Cube.weight w ≠ 3 := by revert w hw_in4; decide
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hw3]; dsimp only
        by_cases hwv : w = v
        · subst hwv; rw [update_self]; dsimp only [η']
          rw [ite_eq_left rfl]; dsimp only [η]; unfold up
          have hsame : (Fin.insertNth 2 true w : V5) 2 = true := by simp
          rw [ite_eq_left hsame, Fin.removeNth_insertNth]
        · rw [update_of_ne hwv]; dsimp only [η']
          rw [ite_eq_right (fun hc ↦ hwv (up_inj_r2 2 hc))]; dsimp only [η]; unfold up
          have hsame : (Fin.insertNth 2 true w : V5) 2 = true := by simp
          rw [ite_eq_left hsame, Fin.removeNth_insertNth]
    have hj'_fix : eval (phiE1 1 φ₀ a b j' η') H = eval (phiE1 1 φ₀ a b j' η) H := by
      refine eval_eq_of_deg0_outside_r2 hS_step5 fun w hw ↦ ?_
      by_cases hw023 : w = vx4 [0,2,3]
      · subst hw023
        unfold phiE1 PoleJetGood.mt thE1 w2Triple
        simp only [show PoleJetGood.top4 = top4V from rfl,
          show (vx4 [0,2,3] : V4) ≠ top4V by decide, ite_false,
          show Cube.weight (vx4 [0,2,3]) = 3 by decide, ite_true,
          show (1 : Fin 4) ≠ 0 by decide]
        have hjm : j'.succAbove (lagIdx (vx4 [0,2,3])) = 1 := by
          have : lagIdx (vx4 [0,2,3]) = 1 := by decide
          rw [this, ← hjj']; decide
        rw [hjm]
        simp only [η', hlo0, hlo1, hlo2, hlo3, ite_false]
      · have hw_in4 : w ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4) := by
          revert w hw hw023; decide
        have hwt : w ≠ top4V := by revert w hw_in4; decide
        have hw3 : Cube.weight w ≠ 3 := by revert w hw_in4; decide
        unfold phiE1 PoleJetGood.mt
        rw [show PoleJetGood.top4 = top4V from rfl, ite_eq_right hwt, ite_eq_right hwt,
          ite_eq_right hw3, ite_eq_right hw3]; dsimp only
        simp [η', hj'_dat w hw_in4]
    rw [← h2_shift, hsame η' 2 j' hjj', hj'_fix, ← hsame η 2 j' hjj', h2_base]
  -- Conclude `DepOn H {lagW3 1}` and `H = 0` via `barMap`!
  refine eq_zero_of_depOn_q_of_barMap (lagW3 1) H ?_ hbar
  intro y₁ y₂ hagree
  refine eval_eq_of_deg0_outside_r2 (S := {lagW3 1}) ?_ ?_
  · intro w hw
    rw [Finset.mem_singleton] at hw
    by_cases hwin : w ∈ ({vx4 [0], vx4 [0,1], vx4 [0,2], vx4 [0,3]} : Finset V4)
    · exact hkill_step5 w hwin
    · refine hS_step5 w ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwin ⊢
      exact ⟨hwin.1, hwin.2.1, hwin.2.2.1, hwin.2.2.2,
        by simpa [show (vx4 [0,2,3] : V4) = lagW3 1 by decide] using hw⟩
  · intro w hw; rw [Finset.mem_singleton.mp hw]; exact hagree

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
