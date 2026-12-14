module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Theta
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagR1

/-!
# World II, stratum `(1,1)`, pair `(1,2)`: the defect argument at a layered pole point
(lane N11K)

The case `r ≥ 2` of §15.13 of `docs/conjectures/o1-branch2-world2.md`. Base the 5-cube at the
layered point `x = (x₀, x₁, x₂, x₃)` with `x₀` on the pole of the lower solve, and run the formal
path `ε η`. The lower pairs are `ε·(qA_m, qB_m)` (`poleR2_lower`), so the cross identity of the
upper faces holds as power series (`poleSeries_cross_of_consistent5`), and `defect_transfer`
gives, for the lowest homogeneous part `H` of the pure-lag defect `Ξ = defY Q Y (lagW3 1)` at the
upper base profile `Y = oneStepProfY Q x 0`, the identity `H ∘ M̃_j = H ∘ M̃_l` for same-group faces,
with first-order lower solves of the pole shape `th2` (`poleR2_lower`). Then `rigid12`
(`World2N1N1Good12`) forces `H` to depend only on `y_q`, and `H` vanishes on the `q`-line, so
`H = 0`: a contradiction.

* `false_of_poleR2` (kernel-checked): no multiaffine consistent `Q` with `botTopDisc Q ≠ 0` has a
  layered pole point carrying `PoleR2Data` with `φ′, c, ψ′ ≠ 0` and a regular upper base profile.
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

/-- The lower-face profile of the layered point `x` (top value `0`). -/
def poleZ (x : Fin 4 → K) (v : Vertex 4) : K := (![x 0, x 1, x 2, x 3, 0] : Fin 5 → K) (weightFin5 v)

/-- Substitution for lower face `m`: `X (lo m v)` off the top, `0` at the top. -/
def lowSub (m : Fin 5) (v : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
  if h : v = top4V then 0 else X ⟨Fin.insertNth m false v, lower4_of_ne_top m h⟩

private theorem eval_aeval_r2 {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → K) : eval M (aeval g F) = eval (fun v ↦ eval M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

private theorem eval₂_aeval_r2 {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → PowerSeries K) :
    eval₂ PowerSeries.C M (aeval g F) = eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [aeval_C, MvPolynomial.algebraMap_eq]
  | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, eval₂_mul, ih, aeval_X, eval₂_X]

private theorem eval_lowSub (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ eval b (lowSub m v)) = lower4 b m := by
  funext v
  unfold lowSub lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv]

private theorem lowerA4_eq_aeval [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) : lowerA4 (polyFn Q) m = aeval (lowSub m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_r2, eval_lowSub, eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b m) 1
  linear_combination h1

private theorem lowerB4_eq_aeval [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) : lowerB4 (polyFn Q) m = aeval (lowSub m) (killVarBT top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_r2, eval_lowSub, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
  have htop : lower4 b m top4V = 0 := by
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [lower4, ext0, this]
  rw [← htop, update_eq_self]
  rfl

/-- The formal path `bg + ε η` of initial data. -/
def polePath (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) :
    InitialVertex 4 → PowerSeries K :=
  fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + PowerSeries.C (η M.1) * PowerSeries.X

private theorem wt_lo (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

private theorem wt5_eq (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem polePath_lowSub (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (m : Fin 5) :
    (fun v ↦ eval₂ PowerSeries.C (polePath Q x η) (lowSub m v)) = linSer (poleZ x) (lowEta η m) := by
  funext v
  unfold lowSub linSer lowEta
  by_cases hv : v = top4V
  · subst hv; simp [poleZ, weightFin5_top4V]
  · simp only [hv, dite_false, if_false, eval₂_X, polePath]
    congr 2
    unfold oneStepBg5 poleZ
    have h4 : (weightFin5 v : ℕ) ≠ 4 := fun h ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h))
    have hw : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5),
        by have := lower4_of_ne_top m hv; omega⟩ : Fin 5) = weightFin5 v := by
      ext; simp [wt_lo, wt5_eq]
    simp only [hw]
    generalize weightFin5 v = k at h4
    fin_cases k <;> first | rfl | exact absurd rfl h4

private theorem wt_ins_true_r2 (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by
  revert j v; decide

private theorem miss_ins_true_r2 (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) = j.succAbove (PoleJetGood.lagIdx v) := by
  revert j v; decide

private theorem eq_top_of_wt4_r2 (v : Vertex 4) (h : Cube.weight v + 1 ≥ 5) : v = top4V := by
  revert v; decide

private theorem up_bg (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) (v : Vertex 4)
    (h : Cube.weight (Fin.insertNth j true v : Vertex 5) < 4) :
    oneStepBg5 Q x ⟨Fin.insertNth j true v, h⟩ = oneStepProfY Q x 0 v := by
  unfold oneStepBg5 oneStepProfY
  have hw : Cube.weight (Fin.insertNth j true v : Vertex 5) = (weightFin5 v : ℕ) + 1 := by
    rw [wt_ins_true_r2, wt5_eq]
  have e : ∀ (i k : Fin 5), (i : ℕ) = (k : ℕ) + 1 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i =
        (![x 1, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) k := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> simp_all
  exact e _ _ hw

/-- **The defect argument at a layered pole point (pair `(1,2)`).** -/
theorem false_of_poleR2 [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hc : Consistent5 (polyFn Q)) (hD : botTopDisc Q ≠ 0) {x : Fin 4 → K} {c : K}
    (h : PoleR2Data Q (poleZ x) (x4Val Q x) c)
    (hAY : eval (oneStepProfY Q x 0) (pderiv top4V Q) ≠ 0)
    (hφ : (poleR2Par Q (poleZ x) (x4Val Q x) c).phi ≠ 0)
    (hc0 : (poleR2Par Q (poleZ x) (x4Val Q x) c).c ≠ 0)
    (hψ : (poleR2Par Q (poleZ x) (x4Val Q x) c).psi ≠ 0) : False := by
  classical
  have hMA := h.hMA
  set P := poleR2Par Q (poleZ x) (x4Val Q x) c with hP
  set Y := oneStepProfY Q x 0 with hY
  set Ξ := defY Q Y (lagW3 1) with hΞ
  have hne : Ξ ≠ 0 := fun h0 ↦ hD (botTopDisc_eq_zero_of_defY hMA Y 1 hAY h0)
  have hex : ∃ k, homogPartBT k Ξ ≠ 0 := exists_homogPartBT_ne_zero hne
  set k := Nat.find hex with hkdef
  have hH : homogPartBT k Ξ ≠ 0 := Nat.find_spec hex
  have hk : ∀ m < k, homogPartBT m Ξ = 0 := fun m hm ↦ by
    by_contra h'; exact Nat.find_min hex hm h'
  set H := homogPartBT k Ξ with hHdef
  -- the identity on `good2`
  have hinv : ∀ η ∈ good2 V12 P, eval η (1 : MvPolynomial V5 K) ≠ 0 →
      ∀ j j' : Fin 5, j.succAbove 1 = j'.succAbove 1 →
        eval (phi2 V12 P j η) H = eval (phi2 V12 P j' η) H := by
    intro η hη _ j l hjl
    set a := polePath Q x η with ha
    have hlow := fun m ↦ poleR2_lower h η m (hη m)
    let qA : Fin 5 → PowerSeries K := fun m ↦
      divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (pderiv top4V Q))
    let qB : Fin 5 → PowerSeries K := fun m ↦
      divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (killVarBT top4V Q))
    have hAm : ∀ m, eval₂ PowerSeries.C a (lowerA4 (polyFn Q) m) = PowerSeries.X ^ 1 * qA m := by
      intro m
      rw [lowerA4_eq_aeval hMA, eval₂_aeval_r2, ha, polePath_lowSub, pow_one,
        X_mul_divX (hlow m).1]
    have hBm : ∀ m, eval₂ PowerSeries.C a (lowerB4 (polyFn Q) m) = PowerSeries.X ^ 1 * qB m := by
      intro m
      rw [lowerB4_eq_aeval hMA, eval₂_aeval_r2, ha, polePath_lowSub, pow_one,
        X_mul_divX (hlow m).2.1]
    have hqA : ∀ m, PowerSeries.constantCoeff (qA m) ≠ 0 := by
      intro m
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX, (hlow m).2.2.1]
      exact mul_ne_zero h.hα (hη m)
    have hcross := poleSeries_cross_of_consistent5 hMA hc a (fun _ ↦ 1) qA qB hAm hBm hqA j l
    let d : Fin 5 → Vertex 4 → PowerSeries K := fun i v ↦
      poleUpSer a qA qB i v - PowerSeries.C (Y v)
    have hdY : ∀ i, poleUpSer a qA qB i = fun v ↦ PowerSeries.C (Y v) + d i v := fun i ↦ by
      funext v; simp [d]
    -- the coefficients of `d`
    have hcoef : ∀ i v, PowerSeries.coeff 0 (d i v) = 0 ∧
        PowerSeries.coeff 1 (d i v) = phi2 V12 P i η v := by
      intro i v
      have hC1 : ∀ c' : K, PowerSeries.coeff 1 (PowerSeries.C c') = 0 := fun c' ↦ by
        rw [PowerSeries.coeff_C]; simp
      have hw := wt_ins_true_r2 i v
      simp only [d, map_sub, PowerSeries.coeff_zero_C, hC1, sub_zero]
      by_cases hvt : v = top4V
      · subst hvt
        have hw5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
          rw [wt_ins_true_r2]; decide
        unfold poleUpSer phi2 PoleJetGood.mt
        rw [dif_neg (by omega), if_neg (by omega), if_pos (show top4V = PoleJetGood.top4 from rfl)]
        simp [hY, oneStepProfY, weightFin5_top4V]
      · have hvt' : v ≠ PoleJetGood.top4 := hvt
        by_cases h3 : Cube.weight v = 3
        · unfold poleUpSer phi2 PoleJetGood.mt
          rw [dif_neg (by omega), if_pos (by omega), if_neg hvt', if_pos h3, miss_ins_true_r2 i v h3]
          have h5 : weightFin5 v = 3 := Fin.ext (by rw [wt5_eq, h3]; rfl)
          have hYv : Y v = x4Val Q x := by simp [hY, oneStepProfY, h5]
          rw [hYv]
          exact ⟨sub_eq_zero.mpr (hlow _).2.2.2.1, (hlow _).2.2.2.2⟩
        · have h4 : Cube.weight v ≠ 4 := fun h' ↦ hvt (eq_top_of_wt4_r2 v (by omega))
          have hle := Cube.CountingCompletion.weight_le v
          have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
          unfold poleUpSer phi2 PoleJetGood.mt
          rw [dif_pos hlt, if_neg hvt', if_neg h3, ha, polePath, up_bg Q x i v hlt]
          simp [PoleJetGood.up, hY]
    have hB : ∀ i, eval₂ PowerSeries.C (poleUpSer a qA qB i) (killVarBT top4V Q) =
        eval₂ PowerSeries.C (d i) (bsY Q Y) := fun i ↦ by
      rw [bsY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    have hAs : ∀ i, eval₂ PowerSeries.C (poleUpSer a qA qB i) (pderiv top4V Q) =
        eval₂ PowerSeries.C (d i) (asY Q Y) := fun i ↦ by
      rw [asY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    rw [hB, hB, hAs, hAs] at hcross
    have hq : d j (lagW3 1) = d l (lagW3 1) := by
      simp only [d]
      congr 1
      unfold poleUpSer
      have hw : ∀ i : Fin 5, Cube.weight (Fin.insertNth i true (lagW3 1) : Vertex 5) = 4 := by
        intro i; rw [wt_ins_true_r2]; decide
      have hl3 : Cube.weight (lagW3 (1 : Fin 4)) = 3 := by decide
      have hlag : PoleJetGood.lagIdx (lagW3 1) = 1 := by decide
      rw [dif_neg (by rw [hw j]; omega), if_pos (hw j), dif_neg (by rw [hw l]; omega),
        if_pos (hw l), miss_ins_true_r2 j _ hl3, miss_ins_true_r2 l _ hl3, hlag, hjl]
    have hA0 : eval 0 (asY Q Y) ≠ 0 := by
      rw [asY, eval_shiftPolyBT_eq]; simpa using hAY
    have ht := defect_transfer (lagW3 1) (bsY Q Y) (asY Q Y) k hk (d j) (d l)
      (fun v ↦ (hcoef j v).1) (fun v ↦ (hcoef l v).1) hq hcross hA0
    have hfun : ∀ i, (fun v ↦ PowerSeries.coeff 1 (d i v)) = phi2 V12 P i η := fun i ↦ by
      funext v; exact (hcoef i v).2
    rw [hfun, hfun] at ht
    exact ht
  -- `H` does not involve the top vertex
  have hdegTop : H.degreeOf top4V = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_le_of_coeff top4V fun s hs ↦ ?_).trans_eq
      (degreeOf_top_defY hMA Y 1))
    rw [hHdef, coeff_homogPartBT] at hs
    split_ifs at hs with h1
    · exact hs
    · exact absurd rfl hs
  have htop : PoleJetGood.DepOn H {v | v ≠ PoleJetGood.top4} := by
    intro y y' hyy
    rw [← eval₂_id, ← eval₂_id]
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdegTop fun w hw ↦ hyy w hw
  have hdep := PoleJetGood.rigid12 P hφ hc0 hψ 1 one_ne_zero H htop hinv
  have hq : V12.q = lagW3 1 := by decide
  rw [hq] at hdep
  have hbar : barMap (lagW3 1) H = 0 := by
    have := barMap_wPart_homogPart_defect (lagW3 1) (bsY Q Y) (asY Q Y) ∅ 0 k
    have hw : wPart (∅ : Finset (Vertex 4)) 0 H = H := by
      ext s
      rw [coeff_wPart, if_pos (by simp [wDegS])]
    have hw' : wPart (∅ : Finset (Vertex 4)) 0
        (homogPartBT k (defectPoly (lagW3 1) (bsY Q Y) (asY Q Y))) = H := hw
    rwa [hw'] at this
  exact hH (eq_zero_of_depOn_q_of_barMap (lagW3 1) H
    (fun y y' hyy ↦ hdep y y' fun v hv ↦ by rw [Set.mem_singleton_iff.mp hv]; exact hyy) hbar)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
