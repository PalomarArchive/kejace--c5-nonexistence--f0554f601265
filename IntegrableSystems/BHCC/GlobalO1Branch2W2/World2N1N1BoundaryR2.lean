module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR1Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2BotTopDisc

/-!
# World II, stratum `(1,1)`: the second-order residual is pure order 2 (lane N11G)

Step (1) of the plan for `HypN11PiFacetDegAt` (`World2N1N1BoundaryR1Main`), §15 of
`docs/conjectures/o1-branch2-world2.md`.

* `layeredGradG_eq_eval_pderiv_botTopDisc` (kernel-checked): at a layered zero
  `W = (x₀, x₁, x₂, x₃)` of the top pair, `G v = DA bot · DB v − DB bot · DA v` is the partial
  derivative `∂_v (botTopDisc P)` at `W`. Proof: differentiate the grand identity
  `c₁₁ · P = ∂_top P · ∂_bot P + botTopDisc P` (`botTop_grand_identity`).
* `layeredGradG_eq_eval_pderiv_botTopDisc_midProf`: the same at `midProf ![x₁, x₂, x₃]`
  (`botTopDisc` does not involve the bottom and top variables), so `G` at a generic pole point does
  not depend on `x₀`.
* `coeff_single_shiftPolyBT`: the linear coefficients of `botTopDisc` at a base point are its
  partial derivatives there.
* **`two_le_globalMinOrderBT_of_G_pair`** and **`layeredGradG_eq_zero_of_G_pair`**
  (kernel-checked): in the `(1,1)` stratum, if `G` vanishes on the generic pole family at one of
  the two weight-2 vertices `v` with `v n₀ = false`, `v n₀' = true` (the extra hypothesis of
  `HypN11PiFacetDegAt`), then the minimal vanishing order of `botTopDisc` along the middle layer
  family is at least `2`, and `G` vanishes at every vertex at every generic pole point. So the
  mixed case (`G` zero at one of the two vertices, nonzero at the other) does not occur, and the
  residual `HypN11PiFacetDegAt` is exactly the case `r ≥ 2` of §13.1 (F2): the first-order data
  of the lower solves at a layered pole point carry no information (all limit values `φ`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Grad

variable {K : Type*} [Field K]

/-- **`G` is the gradient of `botTopDisc`.** At a layered zero of the top pair,
`G v = DA bot · DB v − DB bot · DA v = ∂_v (botTopDisc P)` at the layered point. -/
theorem layeredGradG_eq_eval_pderiv_botTopDisc {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0) (v : Vertex 4) :
    layeredGradG P x₀ x₁ x₂ x₃ v =
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (botTopDisc P)) := by
  have hg := congrArg (fun R ↦ eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v R))
    (botTop_grand_identity hMA)
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, hA0, hB0] at hg
  unfold layeredGradG layeredGradA layeredGradB
  unfold botTopC11 at hg
  linear_combination hg

private theorem eq_bot4V_of_weight_zero_r2 (v : Vertex 4) (h0 : Cube.weight v = 0) :
    v = bot4V := by
  revert v h0; decide

private theorem eq_top4V_of_weight_four_r2 (v : Vertex 4) (h4 : Cube.weight v = 4) :
    v = top4V := by
  revert v h4; decide

private theorem topProfile_eq_midProf_r2 (x₀ x₁ x₂ x₃ : K) {v : Vertex 4} (hb : v ≠ bot4V)
    (ht : v ≠ top4V) : topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 v = midProf ![x₁, x₂, x₃] v := by
  have hle := Cube.CountingCompletion.weight_le v
  have hw0 : Cube.weight v ≠ 0 := fun h0 ↦ hb (eq_bot4V_of_weight_zero_r2 v h0)
  have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ ht (eq_top4V_of_weight_four_r2 v h4)
  have hcases : Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  unfold midProf weightFin5
  rcases hcases with h | h | h <;> simp [topProfile, h]

/-- `∂_v (botTopDisc P)` at a layered point depends only on `(x₁, x₂, x₃)`. -/
theorem eval_pderiv_botTopDisc_topProfile {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (botTopDisc P)) =
      eval (midProf ![x₁, x₂, x₃]) (pderiv v (botTopDisc P)) := by
  have hdeg := botTopDisc_deg_bot_top hMA
  have hb : (pderiv v (botTopDisc P)).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq hdeg.1)
  have ht : (pderiv v (botTopDisc P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq hdeg.2)
  set W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0
  set M := midProf ![x₁, x₂, x₃]
  have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
    (f := W) (g := update W bot4V (M bot4V)) (fun w hw ↦ by rw [update_of_ne hw])
  have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
    (f := update W bot4V (M bot4V)) (g := M) (fun w hw ↦ by
      by_cases hwb : w = bot4V
      · subst hwb; simp
      · rw [update_of_ne hwb]; exact topProfile_eq_midProf_r2 x₀ x₁ x₂ x₃ hwb hw)
  exact h1.trans h2

/-- `G` at a layered zero of the top pair, as a derivative of `botTopDisc` at the middle profile. -/
theorem layeredGradG_eq_eval_pderiv_botTopDisc_midProf {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0) (v : Vertex 4) :
    layeredGradG P x₀ x₁ x₂ x₃ v = eval (midProf ![x₁, x₂, x₃]) (pderiv v (botTopDisc P)) := by
  rw [layeredGradG_eq_eval_pderiv_botTopDisc hMA x₀ x₁ x₂ x₃ hA0 hB0,
    eval_pderiv_botTopDisc_topProfile hMA]

/-! ### Linear coefficients of a shifted polynomial -/

private theorem pderiv_shiftPolyBT_r2 {σ : Type*} [DecidableEq σ] (base : σ → K) (u : σ)
    (Q : MvPolynomial σ K) : pderiv u (shiftPolyBT base Q) = shiftPolyBT base (pderiv u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [shiftPolyBT]
  | add p q hp hq => simp only [shiftPolyBT, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [shiftPolyBT, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add,
      eval₂_add] at ih ⊢
    rw [ih]
    by_cases hw : u = w
    · subst hw; simp
    · simp [Ne.symm hw]

private theorem eval_zero_shiftPolyBT_r2 {σ : Type*} [DecidableEq σ] (base : σ → K)
    (Q : MvPolynomial σ K) : eval 0 (shiftPolyBT base Q) = eval base Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [shiftPolyBT]
  | add p q hp hq => simp only [shiftPolyBT, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [shiftPolyBT, eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]
    simp

/-- The linear coefficients of `Q(X + base)` are the partial derivatives of `Q` at `base`. -/
theorem coeff_single_shiftPolyBT {σ : Type*} [DecidableEq σ] (base : σ → K) (u : σ)
    (Q : MvPolynomial σ K) :
    (shiftPolyBT base Q).coeff (Finsupp.single u 1) = eval base (pderiv u Q) := by
  have h1 : (shiftPolyBT base Q).coeff (Finsupp.single u 1) =
      eval 0 (pderiv u (shiftPolyBT base Q)) := by
    rw [MvPolynomial.eval_zero, constantCoeff_eq]; simp [coeff_pderiv]
  rw [h1, pderiv_shiftPolyBT_r2, eval_zero_shiftPolyBT_r2]

private theorem eq_single_of_sum_eq_one_r2 {σ : Type*} {s : σ →₀ ℕ}
    (hs : s.sum (fun _ e ↦ e) = 1) {u : σ} (hu : s u ≠ 0) : s = Finsupp.single u 1 := by
  classical
  have hus : u ∈ s.support := Finsupp.mem_support_iff.mpr hu
  have hle : s u ≤ 1 := by
    rw [← hs, Finsupp.sum]
    exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hus
  ext w
  by_cases hw : w = u
  · subst hw; simp only [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
    by_contra hne
    have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hsub : ({u, w} : Finset σ) ⊆ s.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hus
      · rw [Finset.mem_singleton.mp hy]; exact hws
    have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
    rw [Finset.sum_pair (Ne.symm hw)] at h2
    have : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
    omega

end R2Grad

section R2Main

variable {K : Type*} [Field K]

/-- **The residual of lane N11F is pure order 2.** In the `(1,1)` stratum with
`N(Q) = {n₀}`, `N(REV Q) = {n₀'}`, let `a ≠ b` be the two weight-2 vertices with `v n₀ = false`,
`v n₀' = true`, and suppose `G = layeredGradG Q` vanishes at `a` on the generic pole family. Then
the minimal vanishing order of `botTopDisc Q` along the middle layer family is at least `2`. -/
theorem two_le_globalMinOrderBT_of_G_pair [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q) (hR : AllDegCandidate (complementPoly Q))
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (a b : Vertex 4)
    (hpair : ∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = a ∨ u = b)
    (hb2 : Cube.weight b = 2)
    (hGa : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ a = 0) :
    2 ≤ globalMinOrderBT h := by
  classical
  have hMA := h.multiAffine
  have hr1 : 1 ≤ globalMinOrderBT h := globalMinOrderBT_pos h hα hΔ
  by_contra hlt
  have hr : globalMinOrderBT h = 1 := by omega
  obtain ⟨-, x, hsr, hDne, hsupp⟩ :=
    botTopDisc_weight2_pair_of_N1_and_rev_N1 h hR hα hΔ hreg hregR hn₀ hother hn₀' hother'
  set DP := homogPartBT (globalMinOrderBT h)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) with hDP
  -- the generic pole point over `(x 1, x 2, x 3)`
  have hαx : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := hsr.1
  set x₀ : K := -eval ![x 1, x 2, x 3] (allDegGamma Q) / eval ![x 1, x 2, x 3] (allDegAlpha Q)
  have hg : GenericPoleTriple Q x₀ (x 1) (x 2) := ⟨x 3, hαx, by
    simp only [x₀]; field_simp; ring⟩
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
  have hA0 : eval (topProfile x₀ (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) = 0 := by
    rw [← eval_topA]; exact hpole.1 (x 3)
  have hB0 : eval (topProfile x₀ (x 1) (x 2) (fun _ ↦ x 3) 0) Q = 0 := by
    rw [← eval_topB]; exact hpole.2 (x 3)
  have hmid : midTriple x = ![x 1, x 2, x 3] := rfl
  -- `G u` is the linear coefficient of `DP` at `u`
  have hcoef (u : Vertex 4) :
      DP.coeff (Finsupp.single u 1) = layeredGradG Q x₀ (x 1) (x 2) (x 3) u := by
    rw [hDP, coeff_homogPartBT, hr, if_pos (by simp), coeff_single_shiftPolyBT, hmid,
      layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA x₀ (x 1) (x 2) (x 3) hA0 hB0]
  have hoff (u : Vertex 4) (hu : ¬ (Cube.weight u = 2 ∧ u n₀ = false ∧ u n₀' = true)) :
      layeredGradG Q x₀ (x 1) (x 2) (x 3) u = 0 := by
    rw [← hcoef]
    by_contra hne
    have h1 := monomial_le_degreeOf u (mem_support_iff.mpr hne)
    rw [hsupp u hu] at h1
    simp at h1
  have hGa' := hGa x₀ (x 1) (x 2) (x 3) hg
  -- the zero sum on weight 2 gives `G b = 0`
  have hsum := sum_weight2_layeredGradG_eq_zero hMA hΔ x₀ (x 1) (x 2) (x 3) (hpole.1 (x 3))
    (hpole.2 (x 3))
  rw [Finset.sum_eq_single b (fun u _ hub ↦ by
      by_cases hu2 : Cube.weight u = 2
      · by_cases hin : u n₀ = false ∧ u n₀' = true
        · rcases hpair u hu2 hin.1 hin.2 with rfl | rfl
          · rw [hGa', mul_zero]
          · exact absurd rfl hub
        · rw [hoff u (fun h' ↦ hin h'.2), mul_zero]
      · simp [hu2])
    (fun hb ↦ absurd (Finset.mem_univ b) hb), if_pos hb2, one_mul] at hsum
  have hall (u : Vertex 4) : layeredGradG Q x₀ (x 1) (x 2) (x 3) u = 0 := by
    by_cases hin : Cube.weight u = 2 ∧ u n₀ = false ∧ u n₀' = true
    · rcases hpair u hin.1 hin.2.1 hin.2.2 with rfl | rfl
      · exact hGa'
      · exact hsum
    · exact hoff u hin
  -- so `DP = 0`
  apply hDne
  ext s
  rw [hDP, coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
  split_ifs with hs
  · by_cases hs0 : s = 0
    · subst hs0; rw [hr] at hs; simp at hs
    · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hs0
      rw [hr] at hs
      have hsu := eq_single_of_sum_eq_one_r2 hs (Finsupp.mem_support_iff.mp hu)
      have hc := hcoef u
      rw [hDP, coeff_homogPartBT, hr, if_pos (by simp), hall u] at hc
      rw [hsu]; exact hc
  · rfl

/-- **`G` vanishes identically on the generic pole family.** Under the hypotheses of
`two_le_globalMinOrderBT_of_G_pair`, every partial derivative of `botTopDisc Q` vanishes at every
middle profile, and `G = layeredGradG Q` vanishes at every vertex at every generic pole point. -/
theorem layeredGradG_eq_zero_of_G_pair [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q) (hR : AllDegCandidate (complementPoly Q))
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (a b : Vertex 4)
    (hpair : ∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = a ∨ u = b)
    (hb2 : Cube.weight b = 2)
    (hGa : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ a = 0) :
    (∀ (m : Fin 3 → K) (u : Vertex 4), eval (midProf m) (pderiv u (botTopDisc Q)) = 0) ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ u : Vertex 4,
        layeredGradG Q x₀ x₁ x₂ x₃ u = 0 := by
  have h2 := two_le_globalMinOrderBT_of_G_pair h hR hα hΔ hW0R hreg hregR hn₀ hother hn₀'
    hother' a b hpair hb2 hGa
  have hd (m : Fin 3 → K) (u : Vertex 4) : eval (midProf m) (pderiv u (botTopDisc Q)) = 0 := by
    have h1 := homogPartBT_lt_globalMinOrderBT_eq_zero h (k := 1) (by omega) m
    have hc := congrArg (fun R ↦ R.coeff (Finsupp.single u 1)) h1
    simp only [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero] at hc
    rw [if_pos (by simp), coeff_single_shiftPolyBT] at hc
    exact hc
  refine ⟨hd, fun x₀ x₁ x₂ x₃ hg u ↦ ?_⟩
  have hpole := poleTriple_of_genericPoleTriple h.multiAffine hΔ hW0R hg
  rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf h.multiAffine x₀ x₁ x₂ x₃
    (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)]
  exact hd _ u

/-- The weight-2 vertices `u` with `u n₀ = false`, `u n₀' = true` form a pair. -/
theorem exists_weight2_pair_partner (n₀ n₀' : Fin 4) (v : Vertex 4) (hv : Cube.weight v = 2)
    (hv0 : v n₀ = false) (hv1 : v n₀' = true) :
    ∃ b : Vertex 4, Cube.weight b = 2 ∧
      ∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = v ∨ u = b := by
  revert v
  fin_cases n₀ <;> fin_cases n₀' <;> decide

/-- **The extra hypothesis of `HypN11PiFacetDegAt` forces `G ≡ 0`.** For `Q` in the `(1,1)` stratum
(`N(Q) = {n₀}`, `N(REV Q) = {n₀'}`), if `G` vanishes on the generic pole family at one weight-2
vertex `v` with `v n₀ = false`, `v n₀' = true`, then `2 ≤ globalMinOrderBT`, every partial
derivative of `botTopDisc Q` vanishes on the middle layer family, and `G` vanishes at every vertex
at every generic pole point. -/
theorem layeredGradG_eq_zero_of_degHyp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hWR : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0) {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hdeg : ∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₀ = false ∧ v n₀' = true ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ v = 0) :
    (∃ h : AllDegCandidate Q, 2 ≤ globalMinOrderBT h) ∧
      (∀ (m : Fin 3 → K) (u : Vertex 4), eval (midProf m) (pderiv u (botTopDisc Q)) = 0) ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ u : Vertex 4,
        layeredGradG Q x₀ x₁ x₂ x₃ u = 0 := by
  obtain ⟨v, hv, hv0, hv1, hGv⟩ := hdeg
  obtain ⟨b, hb2, hpair⟩ := exists_weight2_pair_partner n₀ n₀' v hv hv0 hv1
  have h := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  exact ⟨⟨h, two_le_globalMinOrderBT_of_G_pair h hR hα hΔ hWR hreg hregR hn₀ hother hn₀'
      hother' v b hpair hb2 hGv⟩,
    layeredGradG_eq_zero_of_G_pair h hR hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' v b hpair
      hb2 hGv⟩

end R2Main

end IntegrableSystems.BHCC.GlobalO1Branch2W2
