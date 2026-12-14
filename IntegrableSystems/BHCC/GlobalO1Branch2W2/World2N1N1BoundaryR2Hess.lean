module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2

/-!
# World II, stratum `(1,1)`: the second-order part of `botTopDisc` (lane N11H, step 1)

Step (1) of the plan for `HypN11PiFacetDegAt` (`World2N1N1BoundaryR1Main`), §15 of
`docs/conjectures/o1-branch2-world2.md` (13.1 (F2) with `r = 2`).

* `botTopDisc_weight2_support_all` (kernel-checked): in the `(1,1)` stratum the lowest-order part
  `homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))` (`r = globalMinOrderBT`) involves only
  the two weight-2 vertices `v` with `v n₀ = false`, `v n₀' = true`, at **every** middle profile
  `midProf m` (`botTopDisc_weight2_pair_of_N1_and_rev_N1` gives this at one point; the coefficients
  are polynomials in `m`, and the point can be taken in a nonempty Zariski-open set).
* `globalMinOrderBT_le_two` (kernel-checked): `r ≤ 2` (the lowest-order part is invariant under
  the weight-2 translation and has degree at most `2` in each variable).
* **`homogPart_two_eq_sq`** (kernel-checked): under the extra hypothesis of `HypN11PiFacetDegAt`,
  `r = 2` and there is a polynomial `c ≠ 0` in the middle values with
  `homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc Q)) = c(m) · (X v₁ − X v₂)²` for every `m`.
  This is (F2) of 13.1 in the form `c(m) N²`: the Hessian of `botTopDisc` at `midProf m` is
  `2 c(m) (e_{v₁} − e_{v₂})^{⊗2}`.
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

section R2Hess

variable {K : Type*} [Field K]

/-! ### Coefficients of the shift at a middle profile are polynomials in the middle values -/

/-- The coefficient of a monomial in `shiftPolyBT (midProf m) Q` is a polynomial in `m`. -/
theorem exists_coeffPoly_shiftPolyBT_midProf (Q : MvPolynomial (Vertex 4) K) :
    ∀ s : Vertex 4 →₀ ℕ, ∃ D : MvPolynomial (Fin 3) K,
      ∀ m : Fin 3 → K, (shiftPolyBT (midProf m) Q).coeff s = MvPolynomial.eval m D := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro s
    refine ⟨if s = 0 then C a else 0, fun m ↦ ?_⟩
    by_cases hs : s = 0
    · subst hs; simp [shiftPolyBT]
    · simp [shiftPolyBT, coeff_C, hs, Ne.symm hs]
  | add p q hp hq =>
    intro s
    obtain ⟨Dp, hDp⟩ := hp s; obtain ⟨Dq, hDq⟩ := hq s
    refine ⟨Dp + Dq, fun m ↦ ?_⟩
    rw [shiftPolyBT, eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    exact congrArg₂ (· + ·) (hDp m) (hDq m)
  | mul_X p v ih =>
    intro s
    obtain ⟨D0, hD0⟩ := ih s
    let mv : MvPolynomial (Fin 3) K :=
      (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v)
    have hmv (m : Fin 3 → K) : MvPolynomial.eval m mv = midProf m v := by
      dsimp only [mv]; unfold midProf
      generalize weightFin5 v = k; fin_cases k <;> simp
    by_cases hsv : v ∈ s.support
    · obtain ⟨D1, hD1⟩ := ih (s - Finsupp.single v 1)
      refine ⟨D1 + mv * D0, fun m ↦ ?_⟩
      rw [shiftPolyBT, eval₂_mul, eval₂_X, mul_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_mul_X', ite_eq_left hsv, mul_comm _ (C (midProf m v)),
        coeff_C_mul, map_add, map_mul, hmv m]
      exact congrArg₂ (· + ·) (hD1 m) (congrArg (midProf m v * ·) (hD0 m))
    · refine ⟨mv * D0, fun m ↦ ?_⟩
      rw [shiftPolyBT, eval₂_mul, eval₂_X, mul_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_mul_X', ite_eq_right hsv, zero_add, mul_comm _ (C (midProf m v)),
        coeff_C_mul, map_mul, hmv m]
      exact congrArg (midProf m v * ·) (hD0 m)

/-! ### The weight-2 support at every split-regular pair of points -/

private theorem vc_invol_h (v : Vertex 4) : vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem vc_inj_h : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
  Function.LeftInverse.injective vc_invol_h

private theorem weight_vc_h (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem eq_bot4V_of_weight_zero_h (v : Vertex 4) (h0 : Cube.weight v = 0) :
    v = bot4V := by
  revert v h0; decide

private theorem eq_top4V_of_weight_four_h (v : Vertex 4) (h4 : Cube.weight v = 4) :
    v = top4V := by
  revert v h4; decide

private theorem allDegAlpha_rev_ne_h {P : MvPolynomial (Vertex 4) K} (hα : allDegAlpha P ≠ 0) :
    allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0; rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_h {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P = 0) :
    allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- The support statement of `botTopDisc_weight2_pair_of_N1_and_rev_N1` at every simultaneous
split-regular pair `(x, xR)` with nonzero cleared gradients. -/
private theorem weight2_support_at_h [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    {x xR : Fin 4 → K} (hmidR : midTriple xR = midTriple x ∘ Fin.rev)
    (hsrP : IsSplitRegular P x) (hsrR : IsSplitRegular (complementPoly P) xR)
    (hGP : MvPolynomial.eval x (clearedGradY P (lagW3 n₀)) ≠ 0)
    (hGR : MvPolynomial.eval xR (clearedGradY (complementPoly P) (lagW3 n₀')) ≠ 0)
    (v : Vertex 4) (hnot : ¬ (Cube.weight v = 2 ∧ v n₀ = false ∧ v n₀' = true)) :
    (homogPartBT (globalMinOrderBT h)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))).degreeOf v = 0 := by
  have hαR := allDegAlpha_rev_ne_h hα
  have hΔR := allDegDisc_rev_h hΔ
  have hgn0 : MvPolynomial.eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
    have h1 := hGP; rw [eval_clearedGradY P _ x hsrP.1 hsrP.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hgn0' : MvPolynomial.eval (splitProfY (complementPoly P) xR)
      (pderiv (lagW3 n₀') (complementPoly P)) ≠ 0 := by
    have h1 := hGR; rw [eval_clearedGradY (complementPoly P) _ xR hsrR.1 hsrR.2.1] at h1
    exact right_ne_zero_of_mul h1
  set DP := homogPartBT (globalMinOrderBT h)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
  set DR := homogPartBT (globalMinOrderBT hR)
    (shiftPolyBT (midProf (midTriple xR)) (botTopDisc (complementPoly P)))
  have hDR_eq : DR = rename vertexComplement DP := by
    dsimp only [DR, DP]
    rw [globalMinOrderBT_complementPoly h hR, hmidR, botTopDisc_complementPoly,
      shiftPolyBT_vertexComplement, homogPartBT_rename_vertexComplement]
  have hDR_deg (w : Vertex 4) : DR.degreeOf (vertexComplement w) = DP.degreeOf w := by
    rw [hDR_eq]; exact degreeOf_rename_of_injective vc_inj_h w
  have hDP_wt := botTopDisc_degreeOf_eq_zero_of_N1 h hα hΔ hregP hother hsrP hgn0
  have hDR_wt := botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother' hsrR hgn0'
  by_cases h1 : v n₀ = true
  · exact hDP_wt v (Or.inl h1)
  · by_cases h2 : v n₀' = false
    · have hct : (vertexComplement v) n₀' = true := by simp [vertexComplement, h2]
      rw [← hDR_deg]; exact hDR_wt (vertexComplement v) (Or.inl hct)
    · by_cases hwt3 : Cube.weight v = 3
      · exact hDP_wt v (Or.inr (Or.inl hwt3))
      · by_cases hwt1 : Cube.weight v = 1
        · have hcw : Cube.weight (vertexComplement v) = 3 := by rw [weight_vc_h, hwt1]
          rw [← hDR_deg]; exact hDR_wt (vertexComplement v) (Or.inr (Or.inl hcw))
        · by_cases hvb : v = bot4V
          · exact hDP_wt v (Or.inr (Or.inr (Or.inl hvb)))
          · by_cases hvt : v = top4V
            · exact hDP_wt v (Or.inr (Or.inr (Or.inr hvt)))
            · exfalso; apply hnot
              have hvwt2 : Cube.weight v = 2 := by
                have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
                have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_h v h0)
                have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_h v h4)
                omega
              refine ⟨hvwt2, ?_, ?_⟩
              · cases h' : v n₀ <;> [rfl; exact absurd h' h1]
              · cases h' : v n₀' <;> [exact absurd h' h2; rfl]

/-- **The weight-2 support at every middle profile.** In the `(1,1)` stratum, the lowest-order
part of `botTopDisc P` at `midProf m` does not involve any vertex outside the pair of weight-2
vertices `v` with `v n₀ = false`, `v n₀' = true`, for every `m`. -/
theorem botTopDisc_weight2_support_all [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    (m : Fin 3 → K) (v : Vertex 4)
    (hnot : ¬ (Cube.weight v = 2 ∧ v n₀ = false ∧ v n₀' = true)) :
    (homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v = 0 := by
  classical
  -- every monomial of the lowest-order part containing `v` has coefficient zero
  suffices hc : ∀ s : Vertex 4 →₀ ℕ, s v ≠ 0 →
      (homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P))).coeff s = 0 by
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    by_contra hpos
    exact mem_support_iff.mp hs (hc s (by omega))
  intro s hsv
  rw [coeff_homogPartBT]
  split_ifs with hsr
  swap; · rfl
  obtain ⟨D, hD⟩ := exists_coeffPoly_shiftPolyBT_midProf (botTopDisc P) s
  rw [hD m]
  suffices hD0 : D = 0 by rw [hD0, map_zero]
  -- the embedding of `(x 0, xR 0, m 0, m 1, m 2)` used in `exists_simultaneous_rev_splitReg`
  let embP : Fin 4 → Fin 5 := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  let embR : Fin 4 → Fin 5 := fun i ↦ match i with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 2
  let embM : Fin 3 → Fin 5 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 4
  have hembP : Function.Injective embP := fun a b h' ↦ by
    fin_cases a <;> fin_cases b <;> simp [embP] at h' ⊢
  have hembR : Function.Injective embR := fun a b h' ↦ by
    fin_cases a <;> fin_cases b <;> simp [embR] at h' ⊢
  have hembM : Function.Injective embM := fun a b h' ↦ by
    fin_cases a <;> fin_cases b <;> simp [embM] at h' ⊢
  have h1 : rename embP (splitRegPoly P * clearedGradY P (lagW3 n₀)) ≠ 0 := fun h0 ↦
    mul_ne_zero hregP hn₀ (MvPolynomial.rename_injective embP hembP (h0.trans (map_zero _).symm))
  have h2 : rename embR (splitRegPoly (complementPoly P) *
      clearedGradY (complementPoly P) (lagW3 n₀')) ≠ 0 := fun h0 ↦
    mul_ne_zero hregR hn₀' (MvPolynomial.rename_injective embR hembR (h0.trans (map_zero _).symm))
  have hren : rename embM D = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero h1 h2) fun z hz ↦ ?_
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at hz
    have hsrP := (eval_splitRegPoly_ne_zero_iff P (z ∘ embP)).mp hz.1.1
    have hsrR := (eval_splitRegPoly_ne_zero_iff (complementPoly P) (z ∘ embR)).mp hz.2.1
    have hmidR : midTriple (z ∘ embR) = midTriple (z ∘ embP) ∘ Fin.rev := by
      funext i; fin_cases i <;> rfl
    have hm : midTriple (z ∘ embP) = z ∘ embM := by funext i; fin_cases i <;> rfl
    have hdeg := weight2_support_at_h h hR hα hΔ hregP hregR hother hother' hmidR hsrP hsrR
      hz.1.2 hz.2.2 v hnot
    rw [hm] at hdeg
    rw [eval_rename, ← hD (z ∘ embM)]
    by_contra hne
    have hcoef : (homogPartBT (globalMinOrderBT h)
        (shiftPolyBT (midProf (z ∘ embM)) (botTopDisc P))).coeff s ≠ 0 := by
      rw [coeff_homogPartBT, ite_eq_left hsr]; exact hne
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hcoef)
    rw [hdeg] at hle
    omega
  exact MvPolynomial.rename_injective embM hembM (hren.trans (map_zero _).symm)

/-! ### Degree bounds -/

/-- Shifting does not raise the degree in a variable. -/
theorem degreeOf_shiftPolyBT_le {σ : Type*} [DecidableEq σ] (base : σ → K)
    (Q : MvPolynomial σ K) (v : σ) : (shiftPolyBT base Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [Q.as_sum]
  rw [eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm (w : σ) : ((X w + C (base w) : MvPolynomial σ K) ^ s w).degreeOf v ≤
      if w = v then s v else 0 := by
    refine (degreeOf_pow_le v _ _).trans ?_
    have h0 : (X w + C (base w) : MvPolynomial σ K).degreeOf v ≤ if w = v then 1 else 0 :=
      (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_X]; split_ifs <;> simp_all)
        (by rw [degreeOf_C]; exact Nat.zero_le _))
    split_ifs with hwv
    · subst hwv; rw [if_pos rfl] at h0; nlinarith
    · rw [if_neg hwv] at h0; rw [Nat.le_zero.mp h0, mul_zero]
  refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact monomial_le_degreeOf v hs
  · exact Nat.zero_le _

/-- `botTopDisc` of a multiaffine polynomial has degree at most two in every variable. -/
theorem degreeOf_botTopDisc_le_two {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : Vertex 4) : (botTopDisc P).degreeOf v ≤ 2 := by
  have h1 (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (pderiv u Q).degreeOf v ≤ 1 := (pderiv_degreeOf_le_bt u v Q).trans hQ
  have h2 (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v ≤ 1) (u : Vertex 4) :
      (killVarBT u Q).degreeOf v ≤ 1 := (degreeOf_killVarBT_le u v Q).trans hQ
  have hP := hMA v
  have c11 : (botTopC11 P).degreeOf v ≤ 1 := h1 _ (h1 _ hP _) _
  have c10 : (botTopC10 P).degreeOf v ≤ 1 := h1 _ (h2 _ hP _) _
  have c01 : (botTopC01 P).degreeOf v ≤ 1 := h2 _ (h1 _ hP _) _
  have c00 : (botTopC00 P).degreeOf v ≤ 1 := h2 _ (h2 _ hP _) _
  unfold botTopDisc
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by omega)
  · exact (degreeOf_mul_le v _ _).trans (by omega)

/-! ### Translation-invariant pair polynomials of degree at most two in each variable -/

section PairPoly

variable {σ : Type*} [DecidableEq σ]

private theorem pair_rel_h {F : MvPolynomial σ K} {a b : σ}
    (hder : pderiv a F + pderiv b F = 0) (t : σ →₀ ℕ) :
    F.coeff (t + Finsupp.single a 1) * ((t a : K) + 1) +
      F.coeff (t + Finsupp.single b 1) * ((t b : K) + 1) = 0 := by
  have h := congrArg (fun p : MvPolynomial σ K ↦ p.coeff t) hder
  simpa [coeff_pderiv] using h

private theorem mono_eq_h {F : MvPolynomial σ K} {a b : σ} (hab : a ≠ b)
    (hvars : ∀ w, w ≠ a → w ≠ b → F.degreeOf w = 0) {s : σ →₀ ℕ} (hs : F.coeff s ≠ 0) :
    s = Finsupp.single a (s a) + Finsupp.single b (s b) := by
  ext w
  by_cases hwa : w = a
  · subst hwa; simp [Finsupp.single_apply, hab]
  · by_cases hwb : w = b
    · subst hwb; simp [Finsupp.single_apply, hwa, Ne.symm hwa]
    · have hle := monomial_le_degreeOf w (mem_support_iff.mpr hs)
      rw [hvars w hwa hwb] at hle
      simp [Finsupp.single_apply, Ne.symm hwa, Ne.symm hwb]
      omega

private theorem mono_sum_h (a b : σ) (i j : ℕ) :
    (Finsupp.single a i + Finsupp.single b j).sum (fun _ e ↦ e) = i + j := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]

private theorem mono_a_h {a b : σ} (hab : a ≠ b) (i j : ℕ) :
    (Finsupp.single a i + Finsupp.single b j) a = i := by
  simp [Finsupp.single_apply, Ne.symm hab]

private theorem mono_b_h {a b : σ} (hab : a ≠ b) (i j : ℕ) :
    (Finsupp.single a i + Finsupp.single b j) b = j := by
  simp [Finsupp.single_apply, hab]

private theorem mono_add_a_h (a b : σ) (i j : ℕ) :
    Finsupp.single a i + Finsupp.single b j + Finsupp.single a 1 =
      Finsupp.single a (i + 1) + Finsupp.single b j := by
  rw [add_right_comm, ← Finsupp.single_add]

private theorem mono_add_b_h (a b : σ) (i j : ℕ) :
    Finsupp.single a i + Finsupp.single b j + Finsupp.single b 1 =
      Finsupp.single a i + Finsupp.single b (j + 1) := by
  rw [add_assoc, ← Finsupp.single_add]

/-- **Shape of a translation-invariant pair polynomial.** Let `F` be homogeneous of degree `r`,
involve only the variables `a ≠ b`, have degree at most `2` in each, and satisfy
`∂_a F + ∂_b F = 0`. Then `F = 0` if `r ≥ 3`, and `F = c (X a − X b)²` if `r = 2`. -/
theorem pairPoly_shape [CharZero K] {F : MvPolynomial σ K} {a b : σ} (hab : a ≠ b) {r : ℕ}
    (hhom : ∀ s, F.coeff s ≠ 0 → s.sum (fun _ e ↦ e) = r)
    (hvars : ∀ w, w ≠ a → w ≠ b → F.degreeOf w = 0)
    (hda : F.degreeOf a ≤ 2) (hdb : F.degreeOf b ≤ 2)
    (hder : pderiv a F + pderiv b F = 0) :
    (3 ≤ r → F = 0) ∧
      (r = 2 → F = C (F.coeff (Finsupp.single a 2)) * (X a - X b) ^ 2) := by
  set mono : ℕ → ℕ → (σ →₀ ℕ) := fun i j ↦ Finsupp.single a i + Finsupp.single b j with hmono
  have hma (i j : ℕ) : mono i j a = i := mono_a_h hab i j
  have hmb (i j : ℕ) : mono i j b = j := mono_b_h hab i j
  have hcoeff_a (i j : ℕ) (hi : 3 ≤ i) : F.coeff (mono i j) = 0 := by
    by_contra hne
    have := monomial_le_degreeOf a (mem_support_iff.mpr hne)
    rw [hma] at this; omega
  have hcoeff_b (i j : ℕ) (hj : 3 ≤ j) : F.coeff (mono i j) = 0 := by
    by_contra hne
    have := monomial_le_degreeOf b (mem_support_iff.mpr hne)
    rw [hmb] at this; omega
  have hrel (i j : ℕ) : F.coeff (mono (i + 1) j) * ((i : K) + 1) +
      F.coeff (mono i (j + 1)) * ((j : K) + 1) = 0 := by
    have h := pair_rel_h hder (mono i j)
    rw [hma, hmb] at h
    simpa only [hmono, mono_add_a_h, mono_add_b_h] using h
  have hsupp {s : σ →₀ ℕ} (hs : F.coeff s ≠ 0) :
      s = mono (s a) (s b) ∧ s a + s b = r ∧ s a ≤ 2 ∧ s b ≤ 2 := by
    have he := mono_eq_h hab hvars hs
    refine ⟨he, ?_, ?_, ?_⟩
    · have h := hhom s hs; rw [he, mono_sum_h] at h
      rw [show s a = (Finsupp.single a (s a) + Finsupp.single b (s b)) a from by rw [← he],
        show s b = (Finsupp.single a (s a) + Finsupp.single b (s b)) b from by rw [← he]] at h
      simpa only [mono_a_h hab, mono_b_h hab] using h
    · exact (monomial_le_degreeOf a (mem_support_iff.mpr hs)).trans hda
    · exact (monomial_le_degreeOf b (mem_support_iff.mpr hs)).trans hdb
  have hnat (n : ℕ) : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · ext s
    rw [show (0 : MvPolynomial σ K).coeff s = 0 from rfl]
    by_contra hne
    obtain ⟨he, hsum, hia, hjb⟩ := hsupp hne
    rw [he] at hne
    generalize s a = i at hne hsum hia hjb
    generalize s b = j at hne hsum hjb hia
    by_cases hi2 : i = 2
    · subst hi2
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have h := hrel 2 k
      rw [hcoeff_a 3 k (by omega), zero_mul, zero_add] at h
      exact hne ((mul_eq_zero.mp h).resolve_right (hnat k))
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hj : j = 2 := by omega
      subst hj
      have h := hrel k 2
      rw [hcoeff_b k 3 (by omega), zero_mul, add_zero] at h
      exact hne ((mul_eq_zero.mp h).resolve_right (hnat k))
  · subst hr
    set c := F.coeff (Finsupp.single a 2)
    have h20 : mono 2 0 = Finsupp.single a 2 := by simp [hmono]
    have h02 : mono 0 2 = Finsupp.single b 2 := by simp [hmono]
    have r1 := hrel 1 0
    have r2 := hrel 0 1
    simp only [Nat.cast_one, Nat.cast_zero, zero_add, mul_one] at r1 r2
    rw [h20] at r1
    have c11 : F.coeff (mono 1 1) = -2 * c := by linear_combination r1 - c * 0
    have c02 : F.coeff (Finsupp.single b 2) = c := by
      rw [← h02]; linear_combination (r2 - r1) / 2
    have hexp : C c * (X a - X b : MvPolynomial σ K) ^ 2 =
        monomial (Finsupp.single a 2) c + monomial (mono 1 1) (-2 * c) +
          monomial (Finsupp.single b 2) c := by
      have hab2 : (X a * X b : MvPolynomial σ K) = monomial (mono 1 1) 1 := by
        rw [X, X, monomial_mul_monomial, one_mul]
      rw [show (X a - X b : MvPolynomial σ K) ^ 2 = X a ^ 2 - 2 * (X a * X b) + X b ^ 2 by ring,
        hab2, X_pow_eq_monomial, X_pow_eq_monomial, mul_add, mul_sub, C_mul_monomial,
        C_mul_monomial, ← mul_assoc, show (C c * 2 : MvPolynomial σ K) = C (2 * c) by
          rw [map_mul, mul_comm]; rfl, C_mul_monomial, sub_eq_add_neg, ← map_neg (monomial _)]
      simp only [mul_one, neg_mul]
    rw [hexp]
    ext s
    have hne1 : Finsupp.single a 2 ≠ mono 1 1 := fun h ↦ by
      have := congrArg (fun f ↦ f a) h; simp [hma] at this
    have hne2 : Finsupp.single a 2 ≠ Finsupp.single b 2 := fun h ↦ by
      have := congrArg (fun f ↦ f a) h; simp [Finsupp.single_apply, Ne.symm hab] at this
    have hne3 : mono 1 1 ≠ Finsupp.single b 2 := fun h ↦ by
      have := congrArg (fun f ↦ f a) h; simp [hma, Finsupp.single_apply, Ne.symm hab] at this
    by_cases hs1 : Finsupp.single a 2 = s
    · subst hs1; simp [coeff_monomial, hne1, hne2, hne3, Ne.symm hne1, Ne.symm hne2, Ne.symm hne3]; rfl
    by_cases hs2 : mono 1 1 = s
    · subst hs2; simp [coeff_monomial, hne1, hne2, hne3, c11, Ne.symm hne1, Ne.symm hne2, Ne.symm hne3]
    by_cases hs3 : Finsupp.single b 2 = s
    · subst hs3; simp [coeff_monomial, hne1, hne2, hne3, c02, Ne.symm hne1, Ne.symm hne2, Ne.symm hne3]
    simp only [MvPolynomial.coeff_add, coeff_monomial, hs1, hs2, hs3, if_false, add_zero]
    by_contra hne
    obtain ⟨he, hsum, hia, hjb⟩ := hsupp hne
    have hcases : (s a = 2 ∧ s b = 0) ∨ (s a = 1 ∧ s b = 1) ∨ (s a = 0 ∧ s b = 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hs1; rw [he, h1, h2]; exact h20.symm
    · exact hs2 (by rw [he, h1, h2])
    · apply hs3; rw [he, h1, h2]; exact h02.symm

end PairPoly

/-! ### The lowest-order part of `botTopDisc` in the `(1,1)` stratum -/

/-- The lowest-order part at `midProf m` as a pair polynomial: the hypotheses of
`pairPoly_shape`. -/
private theorem lowest_pair_facts_h [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    {a b : Vertex 4} (hab : a ≠ b) (ha2 : Cube.weight a = 2) (hb2 : Cube.weight b = 2)
    (hpair : ∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = a ∨ u = b)
    (m : Fin 3 → K) :
    let F := homogPartBT (globalMinOrderBT h) (shiftPolyBT (midProf m) (botTopDisc P))
    (∀ s, F.coeff s ≠ 0 → s.sum (fun _ e ↦ e) = globalMinOrderBT h) ∧
      (∀ w, w ≠ a → w ≠ b → F.degreeOf w = 0) ∧ F.degreeOf a ≤ 2 ∧ F.degreeOf b ≤ 2 ∧
      pderiv a F + pderiv b F = 0 := by
  intro F
  have hvars : ∀ w, w ≠ a → w ≠ b → F.degreeOf w = 0 := fun w hwa hwb ↦
    botTopDisc_weight2_support_all h hR hα hΔ hregP hregR hn₀ hother hn₀' hother' m w
      (fun ⟨h2, h0, h1⟩ ↦ by rcases hpair w h2 h0 h1 with rfl | rfl <;> simp_all)
  have hdeg (w : Vertex 4) : F.degreeOf w ≤ 2 :=
    ((degreeOf_homogPartBT_le _ w _).trans (degreeOf_shiftPolyBT_le _ _ w)).trans
      (degreeOf_botTopDisc_le_two h.multiAffine w)
  refine ⟨fun s hs ↦ ?_, hvars, hdeg a, hdeg b, ?_⟩
  · rw [coeff_homogPartBT] at hs
    by_contra hne; exact hs (ite_eq_right hne)
  · have hsum := homogPartBT_globalMinOrder_layer_deriv_zero h hα hΔ (1 : Fin 3) m
    rw [Finset.sum_eq_add a b hab] at hsum
    · exact hsum
    · intro c hc hcab
      have hcw : Cube.weight c = 2 := (Finset.mem_filter.mp hc).2
      exact pderiv_eq_zero_of_notMem_vars (fun hm ↦
        mem_vars_iff_degreeOf_ne_zero.mp hm (hvars c hcab.1 hcab.2))
    · intro ha; exfalso; apply ha; simp [ha2]
    · intro hb; exfalso; apply hb; simp [hb2]

/-- **(F2) with `r = 2`: the Hessian of `botTopDisc` is rank one.** In the `(1,1)` stratum, if
the minimal vanishing order `r` of `botTopDisc P` along the middle layer family is at least `2`,
then `r = 2`, and there is a nonzero polynomial `c` in the middle values with
`homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc P)) = c(m) · (X a − X b)²` for every `m`,
where `a ≠ b` are the two weight-2 vertices `v` with `v n₀ = false`, `v n₀' = true`. -/
theorem homogPart_two_eq_sq [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    {a b : Vertex 4} (hab : a ≠ b) (ha2 : Cube.weight a = 2) (hb2 : Cube.weight b = 2)
    (hpair : ∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = a ∨ u = b)
    (hr2 : 2 ≤ globalMinOrderBT h) :
    globalMinOrderBT h = 2 ∧ ∃ c : MvPolynomial (Fin 3) K, c ≠ 0 ∧ ∀ m : Fin 3 → K,
      homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc P)) =
        C (MvPolynomial.eval m c) * (X a - X b) ^ 2 := by
  have hfacts := lowest_pair_facts_h h hR hα hΔ hregP hregR hn₀ hother hn₀' hother' hab ha2 hb2
    hpair
  have hshape (m : Fin 3 → K) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfacts m
    exact pairPoly_shape hab h1 h2 h3 h4 h5
  obtain ⟨m₀, hm₀⟩ := globalMinOrderBT_spec h
  have hr : globalMinOrderBT h = 2 := by
    by_contra hne
    exact hm₀ ((hshape m₀).1 (by omega))
  refine ⟨hr, ?_⟩
  obtain ⟨c, hc⟩ := exists_coeffPoly_shiftPolyBT_midProf (botTopDisc P) (Finsupp.single a 2)
  have hcoef (m : Fin 3 → K) :
      (homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc P))).coeff (Finsupp.single a 2) =
        MvPolynomial.eval m c := by
    rw [coeff_homogPartBT, ite_eq_left (by simp), hc m]
  have hform (m : Fin 3 → K) : homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc P)) =
      C (MvPolynomial.eval m c) * (X a - X b) ^ 2 := by
    have := (hshape m).2 hr
    rw [hr] at this
    rw [this, hcoef]
  refine ⟨c, fun h0 ↦ hm₀ ?_, hform⟩
  rw [hr, hform m₀, h0, map_zero, map_zero, zero_mul]

private theorem exists_partner_h : ∀ (n₀ n₀' : Fin 4) (v : Vertex 4), Cube.weight v = 2 →
    v n₀ = false → v n₀' = true →
    ∃ b : Vertex 4, b ≠ v ∧ Cube.weight b = 2 ∧ b n₀ = false ∧ b n₀' = true := by
  decide

/-- **Step 1 under the extra hypothesis of `HypN11PiFacetDegAt`.** For `Q` in the `(1,1)` stratum
with `G = layeredGradG Q` vanishing on the generic pole family at one weight-2 vertex `v` with
`v n₀ = false`, `v n₀' = true`: with `b` the other such vertex, the order-2 part of `botTopDisc Q` at
every middle profile is `c(m) (X v − X b)²` with `c ≢ 0`, and `G` vanishes at every vertex at every
generic pole point. -/
theorem homogPart_two_eq_sq_of_degHyp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hWR : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0) {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {v : Vertex 4} (hv : Cube.weight v = 2) (hv0 : v n₀ = false) (hv1 : v n₀' = true)
    (hGv : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ v = 0) :
    ∃ b : Vertex 4, b ≠ v ∧ Cube.weight b = 2 ∧ b n₀ = false ∧ b n₀' = true ∧
      (∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = v ∨ u = b) ∧
      (∃ c : MvPolynomial (Fin 3) K, c ≠ 0 ∧ ∀ m : Fin 3 → K,
        homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc Q)) =
          C (MvPolynomial.eval m c) * (X v - X b) ^ 2) ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ u : Vertex 4,
        layeredGradG Q x₀ x₁ x₂ x₃ u = 0 := by
  obtain ⟨b, hb2, hpair⟩ := exists_weight2_pair_partner n₀ n₀' v hv hv0 hv1
  -- the partner is a different vertex with the same two bits
  have hpartner : ∃ b' : Vertex 4, b' ≠ v ∧ Cube.weight b' = 2 ∧ b' n₀ = false ∧
      b' n₀' = true := by
    exact exists_partner_h n₀ n₀' v hv hv0 hv1
  obtain ⟨b', hb'v, hb'2, hb'0, hb'1⟩ := hpartner
  have hbb' : b' = b := (hpair b' hb'2 hb'0 hb'1).resolve_left hb'v
  subst hbb'
  have h := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hr2 := two_le_globalMinOrderBT_of_G_pair h hR hα hΔ hWR hreg hregR hn₀ hother hn₀'
    hother' v b' hpair hb2 hGv
  obtain ⟨-, c, hc0, hc⟩ := homogPart_two_eq_sq h hR hα hΔ hreg hregR hn₀ hother hn₀' hother'
    (Ne.symm hb'v) hv hb2 hpair hr2
  exact ⟨b', hb'v, hb2, hb'0, hb'1, hpair, ⟨c, hc0, hc⟩,
    (layeredGradG_eq_zero_of_G_pair h hR hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' v b' hpair
      hb2 hGv).2⟩

end R2Hess

end IntegrableSystems.BHCC.GlobalO1Branch2W2
