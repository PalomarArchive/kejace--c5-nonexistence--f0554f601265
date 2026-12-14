module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagR1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Hess
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleJet

/-!
# World II, stratum `(1,1)`, pair `(1,2)`: the case `r = 1` is empty (lane N11J)

**`n11Pair12_false_of_order_one`** (kernel-checked): in the `(1,1)` stratum at the pair
`(n₀, n₀') = (1, 2)`, the minimal order `r = globalMinOrderBT` of `botTopDisc Q` along the middle
layer family is not `1`. With `r ≥ 1` (`globalMinOrderBT_pos`) the pair `(1,2)` is reduced to the
case `r ≥ 2` (`r = 2` by §13.1 (F2) of `docs/conjectures/o1-branch2-world2.md`).

Proof: at a split-regular point `x` where the order-1 part of `botTopDisc` at
`midProf (x₁, x₂, x₃)` is nonzero, that part is `c (X v₁ − X v₂)` with `c ≠ 0`
(`botTopDisc_weight2_support_all` and the weight-2 layer sum
`homogPartBT_globalMinOrder_layer_deriv_zero`), so `defY_eq_zero_of_shape` makes the top solve pure
lag near the upper base profile and `botTopDisc_eq_zero_of_defY` gives `botTopDisc Q = 0`, against
`botTopDisc_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

variable {K : Type*} [Field K]

private theorem eq_single_of_sum_eq_one_j {σ : Type*} {s : σ →₀ ℕ}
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

private theorem pair12_iff (v : Vertex 4) :
    (Cube.weight v = 2 ∧ v 1 = false ∧ v 2 = true) ↔ (v = vx4 [0,2] ∨ v = vx4 [2,3]) := by
  revert v; decide

private theorem v1_ne_v2' : vx4 [0,2] ≠ vx4 [2,3] := by decide
private theorem wt_v1' : Cube.weight (vx4 [0,2]) = 2 := by decide
private theorem wt_v2' : Cube.weight (vx4 [2,3]) = 2 := by decide

/-- The order-1 coefficients of a polynomial are its partial derivatives at the base point. -/
private theorem coeff_single_homog_one {L : MvPolynomial (Vertex 4) K} (v : Vertex 4) :
    (homogPartBT 1 L).coeff (Finsupp.single v 1) = L.coeff (Finsupp.single v 1) := by
  rw [coeff_homogPartBT, if_pos (by simp)]

private theorem coeff_single_eq_zero_of_degreeOf {L : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (h : L.degreeOf v = 0) : L.coeff (Finsupp.single v 1) = 0 := by
  classical
  by_contra hne
  have hmem : Finsupp.single v 1 ∈ L.support := mem_support_iff.mpr hne
  have hle : (Finsupp.single v 1 : Vertex 4 →₀ ℕ) v ≤ L.degreeOf v := by
    rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun m ↦ m v) hmem
  simp at hle; omega

/-- **Kernel-checked: the case `r = 1` of the pair `(1,2)` is empty.** -/
theorem n11Pair12_false_of_order_one [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    (hn₀ : clearedGradY Q (lagW3 1) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ 1 → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 2) ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ 2 → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr : globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1 = 1) : False := by
  classical
  have h := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMA := h.multiAffine
  obtain ⟨Dp, hDp0, hDp⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder h
  -- a split-regular point where the order-1 part is nonzero
  have hprod0 : splitRegPoly Q * rename Fin.succ Dp ≠ 0 :=
    mul_ne_zero hreg fun h0 ↦ hDp0 (rename_injective _ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, MvPolynomial.eval x (splitRegPoly Q * rename Fin.succ Dp) ≠ 0 := by
    by_contra hcon; push_neg at hcon
    exact hprod0 (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  rw [map_mul] at hx
  have hsr := (eval_splitRegPoly_ne_zero_iff Q x).mp (left_ne_zero_of_mul hx)
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  have hDpx : MvPolynomial.eval (midTriple x) Dp ≠ 0 := by
    have := right_ne_zero_of_mul hx
    rwa [eval_rename, hmid] at this
  have hH1 := hDp _ hDpx
  rw [hr] at hH1
  set m := midTriple x with hm
  set L := shiftPolyBT (midProf m) (botTopDisc Q) with hL
  -- the gradient values
  set g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (midProf m) (pderiv v (botTopDisc Q)) with hg
  have hgc : ∀ v, g v = (homogPartBT 1 L).coeff (Finsupp.single v 1) := fun v ↦ by
    rw [coeff_single_homog_one, hL, coeff_single_shiftPolyBT]
  have hsupp : ∀ v, ¬ (v = vx4 [0,2] ∨ v = vx4 [2,3]) → g v = 0 := by
    intro v hv
    have hd := botTopDisc_weight2_support_all h hR hα hΔ hreg hregR hn₀ hother hn₀' hother' m v
      (fun h' ↦ hv ((pair12_iff v).mp h'))
    rw [hr] at hd
    rw [hgc]; exact coeff_single_eq_zero_of_degreeOf hd
  -- the weight-2 layer sum
  have hsum : g (vx4 [0,2]) + g (vx4 [2,3]) = 0 := by
    have hlay := homogPartBT_globalMinOrder_layer_deriv_zero h hα hΔ 1 m
    rw [hr] at hlay
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff 0) hlay
    simp only [coeff_sum, coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
      mul_one, MvPolynomial.coeff_zero] at h0
    rw [Finset.sum_eq_add (vx4 [0,2]) (vx4 [2,3]) v1_ne_v2'] at h0
    · rw [← hL, ← hgc, ← hgc] at h0; exact h0
    · intro w hw hne
      rw [← hL, ← hgc]
      exact hsupp w (fun h' ↦ h'.elim hne.1 hne.2)
    · intro h'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [wt_v1']; rfl⟩) h'
    · intro h'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [wt_v2']; rfl⟩) h'
  -- `c ≠ 0`
  set c := g (vx4 [0,2]) with hcdef
  have hc0 : c ≠ 0 := by
    intro hc
    apply hH1
    ext s
    rw [MvPolynomial.coeff_zero, coeff_homogPartBT]
    split_ifs with hs1
    · by_cases hs0 : s = 0
      · subst hs0; simp at hs1
      · obtain ⟨u, hu⟩ : ∃ u, s u ≠ 0 := by
          by_contra hcon; push_neg at hcon
          exact hs0 (Finsupp.ext hcon)
        have hsu := eq_single_of_sum_eq_one_j hs1 hu
        rw [hsu, ← coeff_single_homog_one, ← hgc]
        by_cases hu12 : u = vx4 [0,2] ∨ u = vx4 [2,3]
        · rcases hu12 with rfl | rfl
          · exact hc
          · have hz : g (vx4 [2,3]) = 0 := by linear_combination hsum - hc
            rw [hz]; rfl
        · exact hsupp u hu12
    · rfl
  have hgrad : ∀ v, v ≠ top4V → MvPolynomial.eval (midProf (midTriple x)) (pderiv v (botTopDisc Q)) =
      if v = vx4 [0,2] then c else if v = vx4 [2,3] then -c else 0 := by
    intro v _
    change g v = _
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; linear_combination hsum
    · exact hsupp v (fun h' ↦ h'.elim h1 h2)
  -- the upper base profile is regular
  have hAY : MvPolynomial.eval (oneStepProfY Q x 0) (pderiv top4V Q) ≠ 0 := by
    have := eval_pderiv_top4V_layer_allDeg hMA ![x 1, x 2, x 3, x4Val Q x, 0]
    have hY : oneStepProfY Q x 0 = fun v ↦ (![x 1, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) (weightFin5 v) := rfl
    rw [hY, this]
    have h4 := hsr.2.2.2
    convert h4 using 3
    funext i; fin_cases i <;> rfl
  have hΞ := defY_eq_zero_of_shape hMA h.consistent hΔ hsr.1 hAY c hc0 hgrad
  exact botTopDisc_ne_zero h (botTopDisc_eq_zero_of_defY hMA _ 1 hAY hΞ)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
