module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Two03Engine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase

/-!
# World II, Subcase S2, `DoublePoleVanish`: Unconditional `r ≥ 2` on `Tg = {0, 3}` (`World2S2FlatBotRevS2DegW3Two03R1`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) closure of the `r = 1`
(`a_pole ≠ 0`) stratum on the `Tg = {0, 3}` orbit (`W3SuppEq Q {0, 3}`) inside
`HypWorldIIS2DoublePoleVanish K`:

1. **Universal `xShift0` `tauUp` Decomposition (`Section 1`):**
   - `tauUp_layB_xShift0_w23`: for any `DoublePoleVanishData Q` and `m : Fin 3 → K` with
     `eval m (allDegAlpha R) ≠ 0`, setting `x = ![x₀_star, m 0, m 1, m 2]` and shifting `x 0` by
     `s ≠ 0` gives `tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2))` in exact `hW23` form with
     `a(s) = s⁻¹ • u + v` (`u r = -layeredGradG ... (w2V r) / α²`, `v` independent of `s`) and
     `s`-independent `g : Fin 4 → K` satisfying `eval (xShift0 R x 1) (clearedGradX R (lagW3 p)) = -α² * g p`.
2. **Universal Codim-1 + Rank-14 Face Multiaffinity Kill (`Section 2`):**
   - `false_of_codim1_and_rank14_face`: reusable kill whenever a surjective face subset `S`
     generates a codimension-1 hyperplane `ker(v) ⊆ kerImgClosure S` while another face `j₁`
     surjects onto a hyperplane `ker(e₁)` sharing a common coordinate `u* ≠ top4V` (`v u* ≠ 0`,
     `e₁ u* ≠ 0`) with `v` not vanishing on `ker(e₁)` and `v(τ_{j₁}) ≠ v(τ_{i₀})` (`2`-ratio witness).
3. **`Tg = {0, 3}` Orbit 3 (`g₀ = g₃, a = ![0, t₁, t₂, -t₁, t₁, 0]`) Kill (`Section 3`):**
   - `false_of_g03_orbit3_eq_a0_zero`: instantiates `false_of_codim1_and_rank14_face` with
     `S = S04`, `j₁ = 1`, `v = u1`, `e₁ = E₁`, `u* = lagW3 3`.
4. **Full `Tg = {0, 3}` `r = 1` Closure (`Section 4`):**
   - `two_le_globalMinOrderBT_of_g03_ne_zero`: intersects `topSlotPropAt_zero_all_or_weight2_support`,
     `topSlotPropAt_three_all_or_weight2_support`, and `sum_weight2_layeredGradG_eq_zero`, reducing
     all 16 pairs (via `revDirPoly` for `star3` and `ZP ∩ T1`) to Orbits 1, 2, 3 and proving
     `2 ≤ globalMinOrderBT hCR` unconditionally!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Universal `xShift0` `tauUp` Decomposition -/

private theorem eval_allDegA_r1 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_r1 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem weight_insertNth_true_r1 (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
  revert i v; decide

private theorem eval_aeval_r1 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → K) (p : MvPolynomial σ K) :
    eval g (aeval f p) = eval (fun v ↦ eval g (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v ih => rw [map_mul, aeval_X, map_mul, ih, map_mul, eval_X]

private theorem genericPoleTriple_of_alpha_ne_r1 (R : MvPolynomial (Vertex 4) K)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha R) ≠ 0) :
    GenericPoleTriple R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) := by
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  refine ⟨m 2, by rw [hm']; exact hα, ?_⟩
  rw [hm', div_mul_cancel₀ _ hα]; ring

private theorem allDegAlpha_rev_ne_r1 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_r1 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem eval_splitProfX_pderiv_bot4V_eq_zero_r1
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval (splitProfX (complementPoly Q) x) (pderiv bot4V (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvanQ hαR (x 0) (fun _ ↦ x 1)

private theorem eval_allDegA_xShift0_r1 (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K)
    (hα : eval m (allDegAlpha R) ≠ 0) (s : K) :
    let x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = eval m (allDegAlpha R) * s := by
  intro x₀_star
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  rw [eval_allDegA_r1, hm']
  dsimp only [x₀_star]
  field_simp [hα]
  ring

private theorem xShift0_eq_vec_r1 (R : MvPolynomial (Vertex 4) K) (m : Fin 3 → K)
    (s : K) :
    let x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    xShift0 R (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) s = ![x₀_star + s, m 0, m 1, m 2] := by
  intro x₀_star
  have hmid : midTriple (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) = m := by
    funext j; fin_cases j <;> rfl
  funext i; fin_cases i
  · simp only [xShift0, hmid, Fin.mk_zero, Function.update_self, Matrix.cons_val_zero]; dsimp only [x₀_star]; ring
  · rfl
  · rfl
  · rfl

private theorem eval_splitProfX_pderiv_affine_s {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (x : Fin 4 → K) (s : K) (v : Vertex 4) :
    eval (splitProfX R (xShift0 R x s)) (pderiv v R) =
      eval (poleW0 R x) (pderiv v R) +
      s * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
  have hdeg : (pderiv v R).degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)
  rw [splitProfX_xShift0]
  have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V + s)
  have h0 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V)
  rw [update_eq_self] at h0
  linear_combination h1 - h0

private theorem v4_cases_r1 :
    ∀ v : Vertex 4, v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
  decide

/-- **Universal `xShift0` `hW23` decomposition for `DoublePoleVanishData`:**
for any `m : Fin 3 → K` with `α := eval m (allDegAlpha R) ≠ 0`, setting
`x₀_star := -eval m (allDegGamma R) / α`, `x := ![x₀_star, m 0, m 1, m 2]`, and
- `u r := -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2`,
- `v r := -eval (splitProfX R x) (pderiv bot4V (pderiv (w2V r) R)) / α`,
- `g p := -eval (splitProfX R x) (pderiv bot4V (pderiv (lagW3 p) R)) / α`,
for EVERY `s ≠ 0`:
1. `eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = α * s ≠ 0`,
2. `tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2))` has the exact `hW23` form with
   weight-2 coefficients `s⁻¹ • u + v` and `s`-independent weight-3 coefficients `g`, and
3. `eval ![x₀_star + 1, m 0, m 1, m 2] (clearedGradX R (lagW3 p)) = -α ^ 2 * g p`. -/
theorem tauUp_layB_xShift0_w23 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha (complementPoly Q)) ≠ 0) :
    let R := complementPoly Q
    let α := eval m (allDegAlpha R)
    let x₀_star := -eval m (allDegGamma R) / α
    let x : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
    let u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
    let v : Fin 6 → K := fun r ↦ -eval (poleW0 R x) (pderiv bot4V (pderiv (w2V r) R)) / α
    let g : Fin 4 → K := fun p ↦ -eval (poleW0 R x) (pderiv bot4V (pderiv (lagW3 p) R)) / α
    (∀ s : K, s ≠ 0 →
      eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = α * s ∧
      ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
        tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
          ∑ r : Fin 6, (s⁻¹ • u + v) r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
          ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) ∧
    (∀ p : Fin 4, eval ![x₀_star + 1, m 0, m 1, m 2] (clearedGradX R (lagW3 p)) =
      -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p)) := by
  intro R α x₀_star x u v g
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r1 h.hΔ
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hmid_x : midTriple x = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
    genericPoleTriple_of_alpha_ne_r1 R m hα
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  have hsp0_eq (w : Vertex 4) :
      α * eval (poleW0 R x) (pderiv w R) = layeredGradG R x₀_star (m 0) (m 1) (m 2) w := by
    have h1 := alpha_mul_pderiv_W0 hCR.multiAffine hΔR (by rw [hmid_x]; exact hα) w
    have h2 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
      x₀_star (m 0) (m 1) (m 2) hA0 hB0 w
    rw [hmid_x] at h1; rw [hm'] at h2
    exact h1.trans h2.symm
  have hsp0_w3 (p : Fin 4) : eval (poleW0 R x) (pderiv (lagW3 p) R) = 0 := by
    have h1 := hsp0_eq (lagW3 p)
    have hG0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (lagW3 p) = 0 := by
      unfold layeredGradG
      rw [layeredGradA_lagW3 hCR.multiAffine, layeredGradB_lagW3 hCR.multiAffine, hA0_top, hB0_top]
      simp [diagTaylor1Vec]
    rw [hG0] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα
  have hα_ne : α ≠ 0 := hα
  have hsp_w2 (s : K) (hs : s ≠ 0) (r : Fin 6) :
      -eval (splitProfX R ![x₀_star + s, m 0, m 1, m 2]) (pderiv (w2V r) R) / (α * s) =
        (s⁻¹ • u + v) r := by
    have hx_sh : (![x₀_star + s, m 0, m 1, m 2] : Fin 4 → K) = xShift0 R x s :=
      (xShift0_eq_vec_r1 R m s).symm
    rw [hx_sh, eval_splitProfX_pderiv_affine_s hCR.multiAffine x s (w2V r)]
    have hbase : eval (poleW0 R x) (pderiv (w2V r) R) =
        layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α := by
      rw [eq_div_iff hα_ne, mul_comm]; exact hsp0_eq (w2V r)
    rw [hbase]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    field_simp [hα_ne, hs]; ring
  have hsp_w3 (s : K) (hs : s ≠ 0) (p : Fin 4) :
      -eval (splitProfX R ![x₀_star + s, m 0, m 1, m 2]) (pderiv (lagW3 p) R) / (α * s) = g p := by
    have hx_sh : (![x₀_star + s, m 0, m 1, m 2] : Fin 4 → K) = xShift0 R x s :=
      (xShift0_eq_vec_r1 R m s).symm
    rw [hx_sh, eval_splitProfX_pderiv_affine_s hCR.multiAffine x s (lagW3 p),
      hsp0_w3 p, zero_add]
    dsimp only [g]
    field_simp [hα_ne, hs]; ring
  constructor
  · intro s hs
    have hAs : eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = α * s :=
      eval_allDegA_xShift0_r1 R m hα s
    refine ⟨hAs, fun η i q ↦ ?_⟩
    set xs : Fin 4 → K := ![x₀_star + s, m 0, m 1, m 2]
    have hmid_xs : midTriple xs = m := by funext k; fin_cases k <;> rfl
    have hα_xs : eval (midTriple xs) (allDegAlpha R) ≠ 0 := by rw [hmid_xs]; exact hα
    have hA_xs : eval xs (allDegA R) ≠ 0 := by rw [hAs]; exact mul_ne_zero hα hs
    rw [show layB (x₀_star + s) (m 0) (m 1) (m 2) = layB (xs 0) (xs 1) (xs 2) (xs 3) from rfl]
    rw [tauUp_layB_lagW3_eq_sum_splitProfX hCR.multiAffine hΔR hα_xs hA_xs η i q]
    have hzero_other (w : Vertex 4) (hw : ∀ r : Fin 6, w ≠ w2V r) (hw3 : ∀ p : Fin 4, w ≠ lagW3 p) :
        (if w = top4V then (0 : K) else
          (-eval (splitProfX R xs) (pderiv w R) / eval xs (allDegA R)) *
            η (Fin.insertNth (i.succAbove q) false w)) = 0 := by
      rcases v4_cases_r1 w with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩ | rfl
      · rw [ite_eq_right (by decide : bot4V ≠ top4V),
          eval_splitProfX_pderiv_bot4V_eq_zero_r1 hCQ.multiAffine h.hvanQ hα_xs]
        simp
      · rw [ite_eq_right ((show ∀ t : Fin 4, singV t ≠ top4V from by decide) p),
          eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hα_xs p]
        simp
      · exact absurd rfl (hw r)
      · exact absurd rfl (hw3 p)
      · rw [ite_eq_left rfl]
    -- Partition `Finset.univ : Finset (Vertex 4)` into `w2V`, `lagW3`, and the rest!
    let S2 : Finset (Vertex 4) := Finset.univ.image w2V
    let S3 : Finset (Vertex 4) := Finset.univ.image lagW3
    have hdisj : Disjoint S2 S3 := by decide
    have hw2_inj : Function.Injective w2V := by decide
    have hw3_inj : Function.Injective lagW3 := by decide
    rw [← Finset.sum_subset (Finset.subset_univ (S2 ∪ S3))]
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hw2_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ hw3_inj h)]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hnt : w2V r ≠ top4V := (show ∀ t : Fin 6, w2V t ≠ top4V from by decide) r
        rw [ite_eq_right hnt, hAs, hsp_w2 s hs r]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hnt : lagW3 p ≠ top4V := (show ∀ t : Fin 4, lagW3 t ≠ top4V from by decide) p
        rw [ite_eq_right hnt, hAs, hsp_w3 s hs p]
    · intro w _ hnot
      simp only [S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hnot
      exact hzero_other w (fun r hr ↦ hnot.1 r hr.symm) (fun p hp ↦ hnot.2 p hp.symm)
  · intro p
    set x1 : Fin 4 → K := ![x₀_star + 1, m 0, m 1, m 2]
    have hmid1 : midTriple x1 = m := by funext k; fin_cases k <;> rfl
    have hα1 : eval (midTriple x1) (allDegAlpha R) ≠ 0 := by rw [hmid1]; exact hα
    rw [eval_clearedGradX R (lagW3 p) x1 hα1, hmid1]
    have hsp1 := hsp_w3 1 one_ne_zero p
    rw [mul_one] at hsp1
    have hpd : eval (splitProfX R x1) (pderiv (lagW3 p) R) = -(α * g p) := by
      rw [div_eq_iff hα] at hsp1
      linear_combination -hsp1
    rw [hpd, pow_succ]; ring

/-! ### Section 2: Universal Codim-1 + Rank-14 Face Multiaffinity Kill -/

private theorem eval_homogPart_pderiv_top_update_r1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (U w : Vertex 4 → K) (a : ℕ) :
    eval (update w top4V 0) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) =
      eval w (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) := by
  have h1 := eval_homogPart_topAt_update hMA 1 U w a
  have h0 := eval_homogPart_topAt_update hMA 0 U w a
  rw [homogPart_topAt_eq Q U 1 a] at h1
  rw [homogPart_topAt_eq Q U 0 a] at h0
  simp only [map_add, map_mul, eval_C, one_mul, zero_mul, add_zero] at h1 h0
  linear_combination h0 - h1

private theorem eq_zero_of_mul_linFormV_pow_r1 [Infinite K] {v : Vertex 4 → K}
    {F G : MvPolynomial (Vertex 4) K} {c : K} {d : ℕ} (hd : 1 ≤ d) {u : Vertex 4}
    (hF1 : F.degreeOf u ≤ 1) (hG1 : G.degreeOf u ≤ 1) (hu : u ∈ F.vars) (hvu : v u ≠ 0)
    (hEq : G = C c * (linFormV v) ^ d * F) : c = 0 := by
  by_contra hc
  have hFne : F ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hdegF : F.degreeOf u = 1 := by
    have hpos : 0 < F.degreeOf u := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [MvPolynomial.mem_vars_iff_mem_support] at hu
      obtain ⟨μ, hμ, hμu⟩ := hu
      have hle := MvPolynomial.le_degreeOf_of_mem_support u hμ
      have hposμ : 0 < μ u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμu)
      omega
    omega
  have hlin_deg : (linFormV v).degreeOf u = 1 := by
    have hle : (linFormV v).degreeOf u ≤ 1 := by
      unfold linFormV
      refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, degreeOf_X]
      split_ifs <;> omega
    have hpd : pderiv u (linFormV v) = C (v u) := by
      unfold linFormV
      rw [map_sum, Finset.sum_eq_single u]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro r _ hru; rw [pderiv_C_mul, pderiv_X_of_ne hru.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hne : pderiv u (linFormV v) ≠ 0 := by rw [hpd]; exact C_ne_zero.mpr hvu
    have hpos : 1 ≤ (linFormV v).degreeOf u := by
      by_contra h0
      have hd0 : (linFormV v).degreeOf u = 0 := by omega
      exact hne (pderiv_eq_zero_of_degreeOf_eq_zero hd0)
    omega
  have hdeg_lin_pow : ∀ n : ℕ, ((linFormV v) ^ n).degreeOf u = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, degreeOf_mul_eq (pow_ne_zero n (by
        intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega))
        (by intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega), ih, hlin_deg]
  have hdeg_G : G.degreeOf u = d + 1 := by
    rw [hEq, mul_assoc, degreeOf_mul_eq (C_ne_zero.mpr hc) (mul_ne_zero
      (pow_ne_zero d (by intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega)) hFne),
      degreeOf_C, zero_add, degreeOf_mul_eq
      (pow_ne_zero d (by intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega)) hFne,
      hdeg_lin_pow d, hdegF]
  omega

private theorem s2_layered_setup_r1 {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hlow4 (m : Fin 5) : lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 :=
        (show ∀ j : Fin 5, Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 from by decide) m
      simp [lower4, ext0, hw4, topProfile_top4V]
    · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp
  have hA_lay : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = eval x (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  have hB_lay : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q) = eval x (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [hlow4 m, hA_lay]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [hlow4 m, hA_lay, hB_lay]
    have hN' := hN; rw [eval_allDegA_r1] at hN' ⊢; rw [eval_allDegB_r1]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]; linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; funext v; unfold upLimB; rw [hlow]
    by_cases hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left hlt]
      have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
        weight_insertNth_true_r1 i v
      have hle : Cube.weight v ≤ 2 := by omega
      unfold layU topProfile layB w3PerturbInit
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 by omega) with
        h0 | h1 | h2
      · simp [hwt, h0]
      · simp [hwt, h1]
      · simp [hwt, h2]
    · rw [dite_eq_right hlt]
      have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 :=
        weight_insertNth_true_r1 i v
      by_cases h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
      · rw [ite_eq_left h4]; unfold layU topProfile
        have h3 : Cube.weight v = 3 := by omega
        simp [h3, φ, x]
      · rw [ite_eq_right h4]; unfold layU topProfile
        have h4v : Cube.weight v = 4 := by
          have := Cube.CountingCompletion.weight_le v; omega
        simp [h4v]
  have hA_lay' (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1
  have hB_lay' (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero] at h
    unfold layU; rw [hA_lay']
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero] at h
    unfold layU; rw [hB_lay']
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

private theorem mem_vars_of_vanish_on_hyperplane {F : MvPolynomial (Vertex 4) K} [Infinite K]
    (hF_ne : F ≠ 0) (hF_top : ∀ w, eval (update w top4V 0) F = eval w F)
    {e₁ : Vertex 4 → K} (he₁_top : e₁ top4V = 0) {u_star : Vertex 4}
    (hu_nt : u_star ≠ top4V) (heu : e₁ u_star ≠ 0)
    (hvan : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) → eval w F = 0) :
    u_star ∈ F.vars := by
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_ne
  set w₀' : Vertex 4 → K := update w₀ top4V 0
  have hw₀'_ne : eval w₀' F ≠ 0 := by rw [hF_top]; exact hw₀
  set c : K := (∑ r : Vertex 4, e₁ r * w₀' r) / e₁ u_star
  set w₁ : Vertex 4 → K := update w₀' u_star (w₀' u_star - c)
  have hw₁_top : w₁ top4V = 0 := by simp [w₁, w₀', update_of_ne (Ne.symm hu_nt)]
  have hw₁_e1 : ∑ r : Vertex 4, e₁ r * w₁ r = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_star)]
    have hrest : ∑ r ∈ Finset.univ.erase u_star, e₁ r * w₁ r =
        ∑ r ∈ Finset.univ.erase u_star, e₁ r * w₀' r :=
      Finset.sum_congr rfl fun r hr ↦ by rw [show w₁ r = w₀' r from update_of_ne (Finset.ne_of_mem_erase hr) _ _]
    rw [hrest]
    have hsum : ∑ r ∈ Finset.univ.erase u_star, e₁ r * w₀' r =
        (∑ r : Vertex 4, e₁ r * w₀' r) - e₁ u_star * w₀' u_star := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_star)]; ring
    rw [hsum, show w₁ u_star = w₀' u_star - c from update_self _ _ _]
    dsimp only [c]; field_simp [heu]; ring
  have hw₁_zero : eval w₁ F = 0 := hvan w₁ hw₁_top hw₁_e1
  by_contra hnot
  have hdeg0 : F.degreeOf u_star = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    change (F.support.sup fun m ↦ m u_star) = ⊥
    rw [Finset.sup_eq_bot_iff]
    intro μ hμ
    by_contra hnz
    exact hnot (MvPolynomial.mem_vars_iff_mem_support u_star |>.mpr ⟨μ, hμ, Finsupp.mem_support_iff.mpr hnz⟩)
  have hk : killVarBT u_star F = F := by
    ext s; rw [coeff_killVarBT]; split_ifs with hs
    · rfl
    · by_contra hne
      have hle := MvPolynomial.le_degreeOf_of_mem_support u_star (mem_support_iff.mpr (Ne.symm hne))
      omega
  have heq : eval w₁ F = eval w₀' F := by
    rw [← hk, eval_killVarBT, eval_killVarBT]
    exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by
      by_cases hr : r = u_star
      · subst r; simp
      · simp [w₁, update_of_ne hr])
  rw [heq] at hw₁_zero
  exact hw₀'_ne hw₁_zero

private theorem vanish_on_hyperplane_of_mul_linFormV_pow [Infinite K]
    {v e₁ : Vertex 4 → K} (he₁_top : e₁ top4V = 0) {u_star : Vertex 4}
    (hu_nt : u_star ≠ top4V) (heu : e₁ u_star ≠ 0)
    (hIndep : ∃ w₀ : Vertex 4 → K, w₀ top4V = 0 ∧ (∑ r : Vertex 4, e₁ r * w₀ r = 0) ∧
      (∑ r : Vertex 4, v r * w₀ r ≠ 0))
    {F : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hvan : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) →
      (∑ r : Vertex 4, v r * w r) ^ d * eval w F = 0)
    (w : Vertex 4 → K) (hwtop : w top4V = 0) (hwe1 : ∑ r : Vertex 4, e₁ r * w r = 0) :
    eval w F = 0 := by
  classical
  let paramPoly : Vertex 4 → MvPolynomial (Vertex 4) K := fun r ↦
    if r = top4V then 0
    else if r = u_star then
      C (-(e₁ u_star)⁻¹) * ∑ t ∈ Finset.univ.erase u_star,
        if t = top4V then 0 else C (e₁ t) * X t
    else X r
  let param (y : Vertex 4 → K) : Vertex 4 → K := fun r ↦ eval y (paramPoly r)
  have hparam_top (y : Vertex 4 → K) : param y top4V = 0 := by simp [param, paramPoly]
  have hparam_e1 (y : Vertex 4 → K) : ∑ r : Vertex 4, e₁ r * param y r = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_star)]
    have hu_val : e₁ u_star * param y u_star =
        -(∑ t ∈ Finset.univ.erase u_star, if t = top4V then 0 else e₁ t * y t) := by
      dsimp only [param, paramPoly]
      rw [ite_eq_right hu_nt, ite_eq_left rfl, map_mul, eval_C, map_sum]
      have hterm : ∑ t ∈ Finset.univ.erase u_star,
          eval y (if t = top4V then 0 else C (e₁ t) * X t) =
          ∑ t ∈ Finset.univ.erase u_star, if t = top4V then 0 else e₁ t * y t :=
        Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
      rw [hterm]; field_simp [heu]
    have hrest : ∑ r ∈ Finset.univ.erase u_star, e₁ r * param y r =
        ∑ t ∈ Finset.univ.erase u_star, if t = top4V then 0 else e₁ t * y t := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [param, paramPoly]
      by_cases hrt : r = top4V
      · subst r; simp [he₁_top]
      · rw [ite_eq_right hrt, ite_eq_right (Finset.ne_of_mem_erase hr), eval_X, ite_eq_right hrt]
    rw [hu_val, hrest]; ring
  have hparam_fix (z : Vertex 4 → K) (hztop : z top4V = 0)
      (hze1 : ∑ r : Vertex 4, e₁ r * z r = 0) : param z = z := by
    funext r
    dsimp only [param, paramPoly]
    by_cases hrt : r = top4V
    · subst r; simp [hztop]
    · rw [ite_eq_right hrt]
      by_cases hru : r = u_star
      · subst r; rw [ite_eq_left rfl, map_mul, eval_C, map_sum]
        have hsum_eq : ∑ t ∈ Finset.univ.erase u_star,
            MvPolynomial.eval z (if t = top4V then 0 else C (e₁ t) * X t) =
              -(e₁ u_star * z u_star) := by
          have h1 : ∑ t ∈ Finset.univ.erase u_star,
              MvPolynomial.eval z (if t = top4V then 0 else C (e₁ t) * X t) =
              ∑ t ∈ Finset.univ.erase u_star, e₁ t * z t :=
            Finset.sum_congr rfl fun t _ ↦ by
              by_cases htt : t = top4V
              · subst t; simp [hztop]
              · simp [htt]
          rw [h1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_star)] at hze1
          linear_combination hze1
        rw [hsum_eq]; field_simp [heu]
      · rw [ite_eq_right hru, eval_X]
  have hprod_zero : aeval paramPoly ((linFormV v) ^ d * F) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero, eval_aeval_r1, map_mul, map_pow]
    have hcomp : MvPolynomial.eval (fun r ↦ MvPolynomial.eval y (paramPoly r)) (linFormV v) =
        ∑ r : Vertex 4, v r * param y r := by
      rw [eval_linFormV]
    rw [hcomp]
    exact hvan (param y) (hparam_top y) (hparam_e1 y)
  rw [map_mul, map_pow] at hprod_zero
  have hv_ne : aeval paramPoly (linFormV v) ≠ 0 := by
    obtain ⟨w₀, hw₀_top, hw₀_e1, hw₀_v⟩ := hIndep
    intro h0
    have hev := congrArg (MvPolynomial.eval w₀) h0
    rw [map_zero, eval_aeval_r1] at hev
    have heq : (fun r ↦ MvPolynomial.eval w₀ (paramPoly r)) = w₀ := hparam_fix w₀ hw₀_top hw₀_e1
    rw [heq, eval_linFormV] at hev
    exact hw₀_v hev
  have hF_zero : aeval paramPoly F = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left (pow_ne_zero d hv_ne)
  have hev := congrArg (MvPolynomial.eval w) hF_zero
  rw [map_zero, eval_aeval_r1] at hev
  have heq : (fun r ↦ MvPolynomial.eval w (paramPoly r)) = w := hparam_fix w hwtop hwe1
  rwa [heq] at hev

/-- **Universal Codim-1 + Rank-14 Face Multiaffinity Kill:**
whenever a surjective face subset `S` generates `ker(v) ⊆ kerImgClosure S`, and another face
`j₁` surjects onto `ker(e₁)` with a shared active variable `u* ≠ top4V` (`v u* ≠ 0`, `e₁ u* ≠ 0`),
`v` not vanishing on `ker(e₁)`, and a single witness `η` with `v(τ_{j₁} η) = 2 * v(τ_{i₀} η) ≠ 0`,
we obtain `False`! -/
theorem false_of_codim1_and_rank14_face [Infinite K] [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (hΔR : allDegDisc R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha R) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA R) ≠ 0)
    {S : Finset (Fin 5)} {i₀ j₁ : Fin 5} (hi₀ : i₀ ∈ S)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ u, u ≠ top4V → tauUp R (layB x₀ x₁ x₂ x₃) η i u = w u)
    (hlin_tau : ∀ i : Fin 5, ∀ u : Vertex 4,
      ∃ P : MvPolynomial (Vertex 5) K, ∀ η : Vertex 5 → K,
        tauUp R (layB x₀ x₁ x₂ x₃) η i u = eval η P)
    {v e₁ : Vertex 4 → K} (hv_top : v top4V = 0) (he₁_top : e₁ top4V = 0)
    (hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
      w ∈ kerImgClosure S R (layB x₀ x₁ x₂ x₃))
    {u_star : Vertex 4} (hu_nt : u_star ≠ top4V) (hvu : v u_star ≠ 0) (heu : e₁ u_star ≠ 0)
    (hIndep : ∃ w₀ : Vertex 4 → K, w₀ top4V = 0 ∧ (∑ r : Vertex 4, e₁ r * w₀ r = 0) ∧
      (∑ r : Vertex 4, v r * w₀ r ≠ 0))
    (hSurj_j1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) →
      ∃ η : Vertex 5 → K, ∀ u, u ≠ top4V → tauUp R (layB x₀ x₁ x₂ x₃) η j₁ u = w u)
    (hDiff_eta : ∃ η : Vertex 5 → K,
      (∑ r : Vertex 4, v r * tauUp R (layB x₀ x₁ x₂ x₃) η i₀ r) ≠ 0 ∧
      (∑ r : Vertex 4, v r * tauUp R (layB x₀ x₁ x₂ x₃) η j₁ r) =
        2 * (∑ r : Vertex 4, v r * tauUp R (layB x₀ x₁ x₂ x₃) η i₀ r)) :
    False := by
  classical
  set b := layB x₀ x₁ x₂ x₃
  set U := layU R x₀ x₁ x₂ x₃
  have hMA := hCR.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn R) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCR.consistent i l
  have hA_ne : pderiv top4V R ≠ 0 := by
    intro h0
    have := hN
    have hlow : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V R) = eval ![x₀, x₁, x₂, x₃] (allDegA R) := by
      rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
    rw [h0, map_zero] at hlow
    exact this hlow.symm
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_r1 hCR hΔR hA1R hB1R hα hN
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V R)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hAU)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V R)) with hL
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c R))
    with hH
  have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 :=
    (degreeOf_homogPartBT_le a u _).trans
      ((degreeOf_shiftPolyBT_le U (pderiv top4V R) u).trans
        ((pderiv_degreeOf_le_bt top4V u R).trans (hMA u)))
  have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 :=
    (degreeOf_homogPartBT_le k u _).trans
      ((degreeOf_shiftPolyBT_le U (topAt c R) u).trans (degreeOf_topAt_le hMA c u))
  have hH0 : ∀ c, H c 0 = 0 := fun c ↦ homogPart_zero_shift_eq_zero _ U (by
    simp only [topAt, map_add, map_mul, eval_C]; dsimp only [U]; rw [hAU, hBU]; ring)
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA R b η) (offQB R b η) i with hf
  have hlim : ∀ η, offLim R b η = lowVal R b := fun η ↦ by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd R b m from hreg m)]
  have hf0 : ∀ η i u, PowerSeries.coeff 0 (f η i u) = U u := fun η i u ↦ by
    have h := congrFun (coeff_zero_offUpSer R b η i) u
    simp only [hf] at h ⊢; rw [h, hlim, hU i]
  have hf1 : ∀ η i, (fun u ↦ PowerSeries.coeff 1 (f η i u)) = tauUp R b η i := fun η i ↦ by
    funext u; exact coeff_one_upSer R b hreg η i u
  have hser : ∀ η i l, eval₂ PowerSeries.C (f η i) (killVarBT top4V R) *
        eval₂ PowerSeries.C (f η l) (pderiv top4V R) =
      eval₂ PowerSeries.C (f η l) (killVarBT top4V R) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V R) := fun η i l ↦
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  have hpair_all : ∀ c k, (∀ m < k, H c m = 0) → ∀ i j : Fin 5, ∀ η : Vertex 5 → K,
      eval (tauUp R b η i) (H c k) * eval (tauUp R b η j) L =
        eval (tauUp R b η j) (H c k) * eval (tauUp R b η i) L := by
    intro c k hk i j η
    have h := lowestPart_degSlope_order R c U k a hk hAmin (f η i) (f η j)
      (hf0 η i) (hf0 η j) (hser η i j)
    rw [hf1, hf1] at h; exact h
  have hlin_ne : linFormV v ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single u_star (1 : K))) h0
    rw [map_zero, eval_linFormV, Finset.sum_eq_single u_star] at hev
    · simp at hev; exact hvu hev
    · intro r _ hru; simp [Pi.single_eq_of_ne hru]
    · intro h; exact absurd (Finset.mem_univ u_star) h
  obtain ⟨w₁_raw, hw₁_raw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hlin_ne hLa_ne)
  rw [map_mul, eval_linFormV] at hw₁_raw
  have hvw_ne : (∑ r : Vertex 4, v r * w₁_raw r) ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).1
  have hLw_ne : eval w₁_raw L ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).2
  set s₀ : K := (∑ r : Vertex 4, v r * w₁_raw r)⁻¹
  set w₁ : Vertex 4 → K := update (fun r ↦ s₀ * w₁_raw r) top4V 0
  have hw₁_top : w₁ top4V = 0 := by simp [w₁]
  have hw₁_v : ∑ r : Vertex 4, v r * w₁ r = 1 := by
    have hterm (r : Vertex 4) : v r * w₁ r = s₀ * (v r * w₁_raw r) := by
      by_cases hr : r = top4V
      · subst hr; simp [hv_top]
      · simp [w₁, update_of_ne hr]; ring
    simp only [hterm, ← Finset.mul_sum, s₀]; exact inv_mul_cancel₀ hvw_ne
  have hw₁_L : eval w₁ L ≠ 0 := by
    rw [show eval w₁ L = eval (fun r ↦ s₀ * w₁_raw r) L from
      eval_homogPart_pderiv_top_update_r1 hMA U (fun r ↦ s₀ * w₁_raw r) a,
      hL, eval_smul_homogPartBT]
    exact mul_ne_zero (pow_ne_zero a (inv_ne_zero hvw_ne)) hLw_ne
  -- Step 1: `hscale` from `hCodim1` on `S`.
  have hscale : ∀ c k, (∀ m < k, H c m = 0) →
      ∃ ρ : K, (linFormV v) ^ a * H c k = C ρ * (linFormV v) ^ k * L := by
    intro c k hk
    refine ⟨eval w₁ (H c k) / eval w₁ L, MvPolynomial.funext fun w ↦ ?_⟩
    simp only [map_mul, map_pow, eval_C, eval_linFormV]
    set t : K := ∑ r : Vertex 4, v r * w r
    set w' : Vertex 4 → K := update w top4V 0
    set e : Vertex 4 → K := fun r ↦ w' r - t * w₁ r
    have he_top : e top4V = 0 := by simp [e, w', hw₁_top]
    have he_v : ∑ r : Vertex 4, v r * e r = 0 := by
      have hterm (r : Vertex 4) : v r * e r = v r * w r - t * (v r * w₁ r) := by
        by_cases hr : r = top4V
        · subst hr; simp [hv_top]
        · simp [e, w', update_of_ne hr]; ring
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_v, mul_one, t, sub_self]
    have hinv := invariant_of_mem_kerImgClosure b hLa_ne
      (fun u ↦ eval_homogPart_topAt_update hMA c U u k)
      (fun u ↦ (eval_homogPart_pderiv_top_update_r1 hMA U u a).symm)
      hSURJ_S (fun i _ j _ η ↦ hpair_all c k hk i j η) (hCodim1 e he_top he_v)
      (fun r ↦ t * w₁ r)
    have hsum : (fun r ↦ t * w₁ r) + e = w' := by funext r; simp [e]
    rw [hsum, show eval (fun r ↦ t * w₁ r) (H c k) = t ^ k * eval w₁ (H c k) from by
        rw [hH, eval_smul_homogPartBT],
      show eval (fun r ↦ t * w₁ r) L = t ^ a * eval w₁ L from by
        rw [hL, eval_smul_homogPartBT]] at hinv
    rw [eval_homogPart_topAt_update hMA c U w k, ← eval_homogPart_pderiv_top_update_r1 hMA U w a]
    change t ^ a * eval w' (H c k) = eval w₁ (H c k) / eval w₁ L * t ^ k * eval w' L
    field_simp [hw₁_L]
    linear_combination hinv
  -- Lift `tauUp · i` to `MvPolynomial (Vertex 5) K` for integral-domain cancellation!
  let tauP (i : Fin 5) (u : Vertex 4) : MvPolynomial (Vertex 5) K := (hlin_tau i u).choose
  have htauP_eval (i : Fin 5) (u : Vertex 4) (η : Vertex 5 → K) :
      eval η (tauP i u) = tauUp R b η i u := ((hlin_tau i u).choose_spec η).symm
  -- Step 2: For ANY `k ≠ a`, `hscale` + `hpair_all i₀ j₁` + `E₁ * v` multiaffinity forces `H c k = 0`!
  have hzero_of_ne_a : ∀ c k, k ≠ a → (∀ m < k, H c m = 0) → H c k = 0 := by
    intro c k hka hk
    obtain ⟨ρ, hρ⟩ := hscale c k hk
    by_cases hρ0 : ρ = 0
    · rw [hρ0, map_zero, zero_mul, zero_mul] at hρ
      exact (mul_eq_zero.mp hρ).resolve_left (pow_ne_zero a hlin_ne)
    · exfalso
      -- Plug `hρ` into `hpair_all c k hk i₀ j₁`!
      have hvan_poly :
          ((aeval (tauP i₀) (linFormV v)) ^ k * (aeval (tauP j₁) (linFormV v)) ^ a -
           (aeval (tauP j₁) (linFormV v)) ^ k * (aeval (tauP i₀) (linFormV v)) ^ a) *
          aeval (tauP i₀) L * aeval (tauP j₁) L = 0 := by
        refine MvPolynomial.funext fun η ↦ ?_
        rw [map_zero, map_mul, map_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          eval_aeval_r1, eval_aeval_r1, eval_aeval_r1, eval_aeval_r1]
        have hcomp (i : Fin 5) : (fun u ↦ MvPolynomial.eval η (tauP i u)) = tauUp R b η i :=
          funext fun u ↦ htauP_eval i u η
        rw [hcomp i₀, hcomp j₁]
        have h1 := congrArg (MvPolynomial.eval (tauUp R b η i₀)) hρ
        have h2 := congrArg (MvPolynomial.eval (tauUp R b η j₁)) hρ
        simp only [map_mul, map_pow, eval_C] at h1 h2
        have hp := hpair_all c k hk i₀ j₁ η
        have hmul : ρ * (((eval (tauUp R b η i₀) (linFormV v)) ^ k *
            (eval (tauUp R b η j₁) (linFormV v)) ^ a -
            (eval (tauUp R b η j₁) (linFormV v)) ^ k *
            (eval (tauUp R b η i₀) (linFormV v)) ^ a) *
            eval (tauUp R b η i₀) L * eval (tauUp R b η j₁) L) = 0 := by
          linear_combination
            (eval (tauUp R b η j₁) (linFormV v)) ^ a * eval (tauUp R b η j₁) L * h1.symm -
            (eval (tauUp R b η i₀) (linFormV v)) ^ a * eval (tauUp R b η i₀) L * h2.symm +
            (eval (tauUp R b η i₀) (linFormV v)) ^ a * (eval (tauUp R b η j₁) (linFormV v)) ^ a * hp
        exact (mul_eq_zero.mp hmul).resolve_left hρ0
      -- Factor 1 is nonzero at `hDiff_eta`!
      have hf1_ne : (aeval (tauP i₀) (linFormV v)) ^ k * (aeval (tauP j₁) (linFormV v)) ^ a -
          (aeval (tauP j₁) (linFormV v)) ^ k * (aeval (tauP i₀) (linFormV v)) ^ a ≠ 0 := by
        obtain ⟨η₀, hη_ne, hη_two⟩ := hDiff_eta
        intro h0
        have hev := congrArg (MvPolynomial.eval η₀) h0
        rw [map_zero, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          eval_aeval_r1, eval_aeval_r1] at hev
        have hcomp (i : Fin 5) : (fun u ↦ MvPolynomial.eval η₀ (tauP i u)) = tauUp R b η₀ i :=
          funext fun u ↦ htauP_eval i u η₀
        rw [hcomp i₀, hcomp j₁, eval_linFormV, eval_linFormV, hη_two] at hev
        set z : K := ∑ r : Vertex 4, v r * tauUp R b η₀ i₀ r
        have hpow_eq : z ^ (k + a) * ((2 : K) ^ a - (2 : K) ^ k) = 0 := by
          rw [mul_pow, mul_pow] at hev
          linear_combination hev
        have h2eq : (2 : K) ^ a = (2 : K) ^ k :=
          sub_eq_zero.mp ((mul_eq_zero.mp hpow_eq).resolve_left (pow_ne_zero _ hη_ne))
        have h2nat : ((2 ^ a : ℕ) : K) = ((2 ^ k : ℕ) : K) := by simpa using h2eq
        have hnat_eq : (2 : ℕ) ^ a = (2 : ℕ) ^ k := Nat.cast_injective h2nat
        have hak : a = k := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat_eq
        exact hka hak.symm
      -- Factor 2 is nonzero by surjectivity of `tauUp · i₀`!
      have hf2_ne : aeval (tauP i₀) L ≠ 0 := by
        intro h0
        obtain ⟨wL, hwL⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
        obtain ⟨ηL, hηL⟩ := hSURJ_S i₀ hi₀ wL
        have hev := congrArg (MvPolynomial.eval ηL) h0
        rw [map_zero, eval_aeval_r1] at hev
        have hcomp : (fun u ↦ MvPolynomial.eval ηL (tauP i₀ u)) = tauUp R b ηL i₀ :=
          funext fun u ↦ htauP_eval i₀ u ηL
        rw [hcomp] at hev
        have hupd : update (tauUp R b ηL i₀) top4V 0 = update wL top4V 0 := by
          funext u; by_cases hu : u = top4V
          · subst hu; simp
          · simp [update_of_ne hu, hηL u hu]
        rw [← eval_homogPart_pderiv_top_update_r1 hMA U _ a, hupd,
          eval_homogPart_pderiv_top_update_r1 hMA U _ a] at hev
        exact hwL hev
      -- Therefore Factor 3 (`aeval (tauP j₁) L`) MUST BE ZERO!
      have hf3_zero : aeval (tauP j₁) L = 0 :=
        (mul_eq_zero.mp hvan_poly).resolve_left (mul_ne_zero hf1_ne hf2_ne)
      have hL_van : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) →
          eval w L = 0 := by
        intro w hwtop hwe1
        obtain ⟨ηw, hηw⟩ := hSurj_j1 w hwtop hwe1
        have hev := congrArg (MvPolynomial.eval ηw) hf3_zero
        rw [map_zero, eval_aeval_r1] at hev
        have hcomp : (fun u ↦ MvPolynomial.eval ηw (tauP j₁ u)) = tauUp R b ηw j₁ :=
          funext fun u ↦ htauP_eval j₁ u ηw
        rw [hcomp] at hev
        have hupd : update (tauUp R b ηw j₁) top4V 0 = update w top4V 0 := by
          funext u; by_cases hu : u = top4V
          · subst hu; simp
          · simp [update_of_ne hu, hηw u hu]
        rw [← eval_homogPart_pderiv_top_update_r1 hMA U _ a, hupd,
          eval_homogPart_pderiv_top_update_r1 hMA U _ a] at hev
        exact hev
      -- Now split on `k < a` vs `a < k`: BOTH contradict multiaffinity in `u_star`!
      rcases lt_or_gt_of_ne hka with hlt | hgt
      · have hpow : (linFormV v) ^ a = (linFormV v) ^ k * (linFormV v) ^ (a - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [hpow, mul_assoc] at hρ
        have hcancel : (linFormV v) ^ (a - k) * H c k = C ρ * L :=
          mul_left_cancel₀ (pow_ne_zero k hlin_ne) (by linear_combination hρ)
        have hL_eq : L = C ρ⁻¹ * (linFormV v) ^ (a - k) * H c k := by
          have h1 := congrArg (fun p ↦ C ρ⁻¹ * p) hcancel.symm
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hρ0, map_one, one_mul] at h1
          linear_combination h1
        have hH_ne : H c k ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hL_eq; exact hLa_ne hL_eq
        have hH_van : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) →
            eval w (H c k) = 0 :=
          vanish_on_hyperplane_of_mul_linFormV_pow he₁_top hu_nt heu hIndep (d := a - k) fun w hwtop hwe1 ↦ by
            have hev := congrArg (MvPolynomial.eval w) hcancel
            simp only [map_mul, map_pow, eval_C, eval_linFormV] at hev
            rw [hL_van w hwtop hwe1, mul_zero] at hev; exact hev
        have hu_mem : u_star ∈ (H c k).vars :=
          mem_vars_of_vanish_on_hyperplane hH_ne (fun w ↦ (eval_homogPart_topAt_update hMA c U w k).symm)
            he₁_top hu_nt heu hH_van
        exact inv_ne_zero hρ0 (eq_zero_of_mul_linFormV_pow_r1 (show 1 ≤ a - k by omega)
          (hH_deg c k u_star) (hL_deg u_star) hu_mem hvu hL_eq)
      · have hpow : (linFormV v) ^ k = (linFormV v) ^ a * (linFormV v) ^ (k - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        rw [hpow] at hρ
        have hH_eq : H c k = C ρ * (linFormV v) ^ (k - a) * L :=
          mul_left_cancel₀ (pow_ne_zero a hlin_ne) (by linear_combination hρ)
        have hu_mem : u_star ∈ L.vars :=
          mem_vars_of_vanish_on_hyperplane hLa_ne (fun w ↦ eval_homogPart_pderiv_top_update_r1 hMA U w a)
            he₁_top hu_nt heu hL_van
        exact hρ0 (eq_zero_of_mul_linFormV_pow_r1 (show 1 ≤ k - a by omega)
          (hL_deg u_star) (hH_deg c k u_star) hu_mem hvu hH_eq)
  -- Step 3: Assemble `topAt c' R = 0` → contradiction with `AllDegCandidate R`!
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | _
      · exact hH0 0
      · exact hzero_of_ne_a 0 m (ne_of_lt hma) (fun r hr ↦ ih r hr (by omega))
  obtain ⟨ρ, hρ⟩ := hscale 0 a hbelow
  have hHa_eq : H 0 a = C ρ * L :=
    mul_left_cancel₀ (pow_ne_zero a hlin_ne) (by linear_combination hρ)
  set c' : K := -ρ
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · simp only [hH]; rw [homogPart_topAt_eq R U c' m]
      change H 0 m + C c' * homogPartBT m (shiftPolyBT U (pderiv top4V R)) = 0
      rw [hbelow m hlt, hAmin m hlt, mul_zero, add_zero]
    · simp only [hH, hL] at hHa_eq ⊢
      rw [homogPart_topAt_eq R U c' a, hHa_eq]; dsimp only [c']; simp only [map_neg]; ring
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · exact hzero_of_ne_a c' k (ne_of_gt hgt) ih
  exact false_of_topAt_eq_zero hCR c' (eq_zero_of_homogPart_shift _ U hall)

/-! ### Section 3: `Tg = {0, 3}` Orbit 3 (`g₀ = g₃, a = ![0, t₁, t₂, -t₁, t₁, 0]`) Kill -/

private theorem hlin_tau_of_hW23 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (u : Vertex 4) :
    ∃ P : MvPolynomial (Vertex 5) K, ∀ η : Vertex 5 → K, tauUp R b η i u = eval η P := by
  by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
  · refine ⟨X (Fin.insertNth i true u), fun η ↦ ?_⟩
    simp [tauUp, hlt]
  · by_cases htop : u = top4V
    · subst htop; refine ⟨0, fun η ↦ ?_⟩
      rw [tauUp_top, map_zero]
    · obtain ⟨q, rfl⟩ := (show ∀ i' : Fin 5, ∀ u' : Vertex 4,
          ¬ Cube.weight (Fin.insertNth i' true u' : Vertex 5) < 4 → u' ≠ top4V →
          ∃ q : Fin 4, u' = lagW3 q from by decide) i u hlt htop
      refine ⟨∑ r : Fin 6, C (a r) * X (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, C (g p) * X (Fin.insertNth (i.succAbove q) false (lagW3 p)), fun η ↦ ?_⟩
      rw [hW23]; simp [map_add, map_sum, map_mul, eval_C, eval_X]

/-- **Orbit 3 at `g₀ = g₃, a = ![0, t₁, t₂, -t₁, t₁, 0]` (`t₁ ≠ 0, t₂ ≠ 0`) Kill:**
instantiates `false_of_codim1_and_rank14_face` with `S = S04`, `j₁ = 1`, `v = u1`, `e₁ = E₁`,
`u* = lagW3 3`! -/
theorem false_of_g03_orbit3_eq_a0_zero [Infinite K] [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (hΔR : allDegDisc R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    {x₀ x₁ x₂ x₃ g₀ t₁ t₂ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha R) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA R) ≠ 0)
    (hg0 : g₀ ≠ 0) (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ r : Fin 6, (![0, t₁, t₂, -t₁, t₁, 0] : Fin 6 → K) r *
          η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    False := by
  classical
  set b := layB x₀ x₁ x₂ x₃
  set a : Fin 6 → K := ![0, t₁, t₂, -t₁, t₁, 0]
  -- Covector `v` = `u1` on `Vertex 4`!
  let v : Vertex 4 → K := fun w ↦
    if w = lagW3 0 then g₀ else if w = lagW3 3 then g₀ else if w = w2V 2 then -(g₀ ^ 2) else 0
  -- Covector `e₁` = `E₁` annihilating `Im(tauUp · 1)`!
  let e₁ : Vertex 4 → K := fun w ↦
    if w = singV 2 then -(t₁ + t₂)
    else if w = w2V 0 then -g₀
    else if w = w2V 1 then g₀
    else if w = w2V 2 then -g₀
    else if w = w2V 4 then -g₀
    else if w = lagW3 1 then 1
    else if w = lagW3 2 then -1
    else if w = lagW3 3 then 1
    else 0
  have hv_sum (w : Vertex 4 → K) :
      ∑ r : Vertex 4, v r * w r = g₀ * w (lagW3 0) + g₀ * w (lagW3 3) - g₀ ^ 2 * w (w2V 2) := by
    let T : Finset (Vertex 4) := {lagW3 0, lagW3 3, w2V 2}
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · have hne03 : lagW3 0 ≠ lagW3 3 := by decide
      have hne02 : lagW3 0 ≠ w2V 2 := by decide
      have hne32 : lagW3 3 ≠ w2V 2 := by decide
      simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne03, hne02,
        hne32, or_self, not_false_eq_true, Finset.sum_singleton, v, ite_true,
        ite_eq_right hne03.symm, ite_eq_right hne02.symm, ite_eq_right hne32.symm]
      ring
    · intro r _ hnot
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [v, hnot.1, hnot.2.1, hnot.2.2]
  have he1_sum (w : Vertex 4 → K) :
      ∑ r : Vertex 4, e₁ r * w r =
        -(t₁ + t₂) * w (singV 2) - g₀ * w (w2V 0) + g₀ * w (w2V 1) - g₀ * w (w2V 2) -
        g₀ * w (w2V 4) + w (lagW3 1) - w (lagW3 2) + w (lagW3 3) := by
    let T : Finset (Vertex 4) := {singV 2, w2V 0, w2V 1, w2V 2, w2V 4, lagW3 1, lagW3 2, lagW3 3}
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show singV 2 ∉ ({w2V 0, w2V 1, w2V 2, w2V 4, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show w2V 0 ∉ ({w2V 1, w2V 2, w2V 4, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show w2V 1 ∉ ({w2V 2, w2V 4, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show w2V 2 ∉ ({w2V 4, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show w2V 4 ∉ ({lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show lagW3 1 ∉ ({lagW3 2, lagW3 3} : Finset (Vertex 4)) by decide,
        show lagW3 2 ≠ lagW3 3 by decide, not_false_eq_true]
      simp only [e₁, ite_true,
        ite_eq_right (by decide : w2V 0 ≠ singV 2),
        ite_eq_right (by decide : w2V 1 ≠ singV 2), ite_eq_right (by decide : w2V 1 ≠ w2V 0),
        ite_eq_right (by decide : w2V 2 ≠ singV 2), ite_eq_right (by decide : w2V 2 ≠ w2V 0),
        ite_eq_right (by decide : w2V 2 ≠ w2V 1),
        ite_eq_right (by decide : w2V 4 ≠ singV 2), ite_eq_right (by decide : w2V 4 ≠ w2V 0),
        ite_eq_right (by decide : w2V 4 ≠ w2V 1), ite_eq_right (by decide : w2V 4 ≠ w2V 2),
        ite_eq_right (by decide : lagW3 1 ≠ singV 2), ite_eq_right (by decide : lagW3 1 ≠ w2V 0),
        ite_eq_right (by decide : lagW3 1 ≠ w2V 1), ite_eq_right (by decide : lagW3 1 ≠ w2V 2),
        ite_eq_right (by decide : lagW3 1 ≠ w2V 4),
        ite_eq_right (by decide : lagW3 2 ≠ singV 2), ite_eq_right (by decide : lagW3 2 ≠ w2V 0),
        ite_eq_right (by decide : lagW3 2 ≠ w2V 1), ite_eq_right (by decide : lagW3 2 ≠ w2V 2),
        ite_eq_right (by decide : lagW3 2 ≠ w2V 4), ite_eq_right (by decide : lagW3 2 ≠ lagW3 1),
        ite_eq_right (by decide : lagW3 3 ≠ singV 2), ite_eq_right (by decide : lagW3 3 ≠ w2V 0),
        ite_eq_right (by decide : lagW3 3 ≠ w2V 1), ite_eq_right (by decide : lagW3 3 ≠ w2V 2),
        ite_eq_right (by decide : lagW3 3 ≠ w2V 4), ite_eq_right (by decide : lagW3 3 ≠ lagW3 1),
        ite_eq_right (by decide : lagW3 3 ≠ lagW3 2)]
      ring
    · intro r _ hnot
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp [e₁, h1, h2, h3, h4, h5, h6, h7, h8]
  -- 1. `e10 0 ∈ kerImgClosure S04` (from `seedS3 = (-t₂ / g₀) • e10 0`) ⇒ `ker(u1) ⊆ kerImgClosure S04`!
  have he0 : embed10 (e10 0) ∈ kerImgClosure S04 R b := by
    have hs3 := seedS3_mem R b a hg0 hW23
    have hs3_eq : seedS3 g₀ g₀ a = (-t₂ / g₀) • (e10 0 : Fin 10 → K) := by
      rw [seedS3_eq hg0]; funext k; fin_cases k <;> simp [a, e10]
    rw [hs3_eq] at hs3
    have hc : -t₂ / g₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht2) hg0
    have hsm := (kerImgClosure S04 R b).smul_mem (-t₂ / g₀)⁻¹ hs3
    have heq : (-t₂ / g₀)⁻¹ • embed10 ((-t₂ / g₀) • (e10 0 : Fin 10 → K)) =
        embed10 (e10 0 : Fin 10 → K) := by
      rw [← embed10_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rwa [heq] at hsm
  have he0_iter : ∀ n : ℕ, n < 9 → embed10 ((T40 g₀ g₀)^[n] (e10 0 : Fin 10 → K)) ∈ kerImgClosure S04 R b :=
    fun n _ ↦ T40_iter_mem_kerImgClosure R b a hg0 hW23 he0 n
  have hU1_v10 : ∀ y : Fin 10 → K, u1Dot g₀ g₀ y = 0 → embed10 y ∈ kerImgClosure S04 R b :=
    fun y hy ↦ kerU1_sub_of_e0_mem hg0 hg0 he0_iter hy
  have hbot : Pi.single bot4V (1 : K) ∈ kerImgClosure S04 R b :=
    bot4V_mem_kerImgClosure_of_pair R b S04 a (g03 g₀ g₀) hW23 (i := 0) (j := 4)
      (by decide) (by decide) (by decide)
  have hspQ_zero (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4)
      (h : ∀ r : Fin 6, Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
      w3SpillQ a u₅ i q = 0 := by
    unfold w3SpillQ; refine Finset.sum_eq_zero fun r _ ↦ by simp [h r]
  have hspQ_single (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4) (r₀ : Fin 6)
      (heq : Fin.insertNth (i.succAbove q) false (w2V r₀) = u₅)
      (hne : ∀ r : Fin 6, r ≠ r₀ → Fin.insertNth (i.succAbove q) false (w2V r) ≠ u₅) :
      w3SpillQ a u₅ i q = a r₀ := by
    unfold w3SpillQ
    rw [Finset.sum_eq_single r₀]
    · simp [heq]
    · intro r _ hr; simp [hne r hr]
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
  have hvw2_u1 (u₅ : Vertex 5) (hu : Cube.weight u₅ = 2) (i j : Fin 5)
      (hzero : u1Dot g₀ g₀ (vw2Vec (g03 g₀ g₀) a u₅ j i) = 0)
      (hi : i ∈ S04) (hj : j ∈ S04) (hgj : FaceInv (g03 g₀ g₀) j)
      (huj : u₅ j = false) (hui : u₅ i = true) :
      Pi.single (Fin.removeNth i u₅) (1 : K) ∈ kerImgClosure S04 R b := by
    have hL := w1Lift_mem_kerImgClosure_of_S R b S04 a (g03 g₀ g₀) hW23 hu hi hj hgj huj hui
    simpa only [add_sub_cancel_right] using
      (kerImgClosure S04 R b).sub_mem hL (hU1_v10 _ hzero)
  have hw1 (k : Fin 4) : Pi.single (singV k) (1 : K) ∈ kerImgClosure S04 R b := by
    fin_cases k
    · have hL := hvw2_u1 ![true, true, false, false, false] (by decide) 0 4 (by
        have hsp0 : w3Spill a ![true, true, false, false, false] 0 = ![0, 0, 0, 0, 0, 0, 0, a 5, a 5, a 5] := by
          unfold w3Spill
          rw [hspQ_zero _ _ _ (by decide), hspQ_single _ _ _ 5 (by decide) (by decide),
            hspQ_single _ _ _ 5 (by decide) (by decide), hspQ_single _ _ _ 5 (by decide) (by decide)]
        have hsp4 : w3Spill a ![true, true, false, false, false] 4 = ![0, 0, 0, 0, 0, 0, 0, 0, a 5, a 5] := by
          unfold w3Spill
          rw [hspQ_zero _ _ _ (by decide), hspQ_zero _ _ _ (by decide),
            hspQ_single _ _ _ 5 (by decide) (by decide), hspQ_single _ _ _ 5 (by decide) (by decide)]
        unfold u1Dot vw2Vec; rw [hsp0, hsp4]
        dsimp [T10, A10Mat, A10MatInv, g03, a]; field_simp [hg0]; ring)
        (by decide) (by decide) hg0 (by decide) (by decide)
      rwa [show Fin.removeNth (0 : Fin 5) ![true, true, false, false, false] = singV 0 by decide] at hL
    · have hL := hvw2_u1 ![true, false, true, false, false] (by decide) 0 4 (by
        have hsp0 : w3Spill a ![true, false, true, false, false] 0 = ![0, 0, 0, 0, 0, 0, a 5, 0, a 4, a 4] := by
          unfold w3Spill
          rw [hspQ_single _ _ _ 5 (by decide) (by decide), hspQ_zero _ _ _ (by decide),
            hspQ_single _ _ _ 4 (by decide) (by decide), hspQ_single _ _ _ 4 (by decide) (by decide)]
        have hsp4 : w3Spill a ![true, false, true, false, false] 4 = ![0, 0, 0, 0, 0, 0, 0, a 5, 0, a 4] := by
          unfold w3Spill
          rw [hspQ_zero _ _ _ (by decide), hspQ_single _ _ _ 5 (by decide) (by decide),
            hspQ_zero _ _ _ (by decide), hspQ_single _ _ _ 4 (by decide) (by decide)]
        unfold u1Dot vw2Vec; rw [hsp0, hsp4]
        dsimp [T10, A10Mat, A10MatInv, g03, a]; field_simp [hg0]; ring)
        (by decide) (by decide) hg0 (by decide) (by decide)
      rwa [show Fin.removeNth (0 : Fin 5) ![true, false, true, false, false] = singV 1 by decide] at hL
    · have hL := hvw2_u1 ![true, false, false, true, false] (by decide) 0 4 (by
        have hsp0 : w3Spill a ![true, false, false, true, false] 0 = ![0, 0, 0, 0, 0, 0, a 4, a 4, 0, a 3] := by
          unfold w3Spill
          rw [hspQ_single _ _ _ 4 (by decide) (by decide), hspQ_single _ _ _ 4 (by decide) (by decide),
            hspQ_zero _ _ _ (by decide), hspQ_single _ _ _ 3 (by decide) (by decide)]
        have hsp4 : w3Spill a ![true, false, false, true, false] 4 = ![0, 0, 0, 0, 0, 0, 0, a 4, a 4, 0] := by
          unfold w3Spill
          rw [hspQ_zero _ _ _ (by decide), hspQ_single _ _ _ 4 (by decide) (by decide),
            hspQ_single _ _ _ 4 (by decide) (by decide), hspQ_zero _ _ _ (by decide)]
        unfold u1Dot vw2Vec; rw [hsp0, hsp4]
        dsimp [T10, A10Mat, A10MatInv, g03, a]; field_simp [hg0]; ring)
        (by decide) (by decide) hg0 (by decide) (by decide)
      rwa [show Fin.removeNth (0 : Fin 5) ![true, false, false, true, false] = singV 2 by decide] at hL
    · have hL := hvw2_u1 ![false, false, false, true, true] (by decide) 4 0 (by
        have hsp4 : w3Spill a ![false, false, false, true, true] 4 = ![0, 0, 0, 0, 0, 0, a 0, a 0, a 0, 0] := by
          unfold w3Spill
          rw [hspQ_single _ _ _ 0 (by decide) (by decide), hspQ_single _ _ _ 0 (by decide) (by decide),
            hspQ_single _ _ _ 0 (by decide) (by decide), hspQ_zero _ _ _ (by decide)]
        have hsp0 : w3Spill a ![false, false, false, true, true] 0 = ![0, 0, 0, 0, 0, 0, a 0, a 0, 0, 0] := by
          unfold w3Spill
          rw [hspQ_single _ _ _ 0 (by decide) (by decide), hspQ_single _ _ _ 0 (by decide) (by decide),
            hspQ_zero _ _ _ (by decide), hspQ_zero _ _ _ (by decide)]
        unfold u1Dot vw2Vec; rw [hsp4, hsp0]
        dsimp [T10, A10Mat, A10MatInv, g03, a]; field_simp [hg0]; ring)
        (by decide) (by decide) hg0 (by decide) (by decide)
      rwa [show Fin.removeNth (4 : Fin 5) ![false, false, false, true, true] = singV 3 by decide] at hL
  have hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
      w ∈ kerImgClosure S04 R b := by
    intro w hwtop hwv
    rw [hv_sum] at hwv
    let y : Fin 10 → K := fun t ↦ w (w23V t)
    have hy_u1 : u1Dot g₀ g₀ y = 0 := by
      unfold u1Dot
      have h6 : w23V 6 = lagW3 0 := by decide
      have h9 : w23V 9 = lagW3 3 := by decide
      have h2 : w23V 2 = w2V 2 := by decide
      dsimp only [y]; rw [h6, h9, h2]; linear_combination hwv
    have hw_split : w = w bot4V • Pi.single bot4V 1 +
        ∑ k : Fin 4, w (singV k) • Pi.single (singV k) 1 + embed10 y := by
      funext u
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases htop : u = top4V
      · subst htop
        rw [hwtop, Pi.single_eq_of_ne (by decide), mul_zero,
          embed10_apply_of_not_w23 _ (by decide), add_zero, zero_add]
        symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Pi.single_eq_of_ne ((show ∀ j : Fin 4, top4V ≠ singV j from by decide) k), mul_zero]
      · have hcases : u = bot4V ∨ (∃ k : Fin 4, u = singV k) ∨ (∃ t : Fin 10, u = w23V t) :=
          (show ∀ u' : Vertex 4, u' ≠ top4V →
            u' = bot4V ∨ (∃ k : Fin 4, u' = singV k) ∨ (∃ t : Fin 10, u' = w23V t) from by decide) u htop
        rcases hcases with rfl | ⟨k, rfl⟩ | ⟨t, rfl⟩
        · rw [Pi.single_eq_same, mul_one, embed10_apply_of_not_w23 _ (by decide), add_zero]
          have hs0 : ∑ j : Fin 4, w (singV j) * (Pi.single (singV j) (1 : K) : Vertex 4 → K) bot4V = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [Pi.single_eq_of_ne ((show ∀ r : Fin 4, bot4V ≠ singV r from by decide) j), mul_zero]
          rw [hs0, add_zero]
        · rw [Pi.single_eq_of_ne ((show ∀ r : Fin 4, singV r ≠ bot4V from by decide) k), mul_zero,
            zero_add, embed10_apply_of_not_w23 _ ((show ∀ r : Fin 4, Cube.weight (singV r) ≠ 2 ∧ Cube.weight (singV r) ≠ 3 from by decide) k),
            add_zero, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            rw [Pi.single_eq_of_ne (fun heq ↦ hjk ((show Function.Injective singV from by decide) heq).symm), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        · rw [Pi.single_eq_of_ne ((show ∀ s : Fin 10, w23V s ≠ bot4V from by decide) t), mul_zero,
            zero_add, embed10_apply_w23V]
          have hs0 : ∑ j : Fin 4, w (singV j) * (Pi.single (singV j) (1 : K) : Vertex 4 → K) (w23V t) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [Pi.single_eq_of_ne ((show ∀ s : Fin 10, ∀ r : Fin 4, w23V s ≠ singV r from by decide) t j), mul_zero]
          rw [hs0, zero_add]
    rw [hw_split]
    exact (kerImgClosure S04 R b).add_mem
      ((kerImgClosure S04 R b).add_mem ((kerImgClosure S04 R b).smul_mem _ hbot)
        (Submodule.sum_mem _ fun k _ ↦ (kerImgClosure S04 R b).smul_mem _ (hw1 k)))
      (hU1_v10 y hy_u1)
  -- 2. Surjectivity on `S04 = {0, 4}`!
  have hSURJ_S04 : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ u, u ≠ top4V → tauUp R b η i u = w u := by
    intro i hi w
    have hcases : i = 0 ∨ i = 4 := by
      simp only [S04, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    rcases hcases with rfl | rfl
    · exact surj_of_faceInv R b a (g03 g₀ g₀) hW23 (i := 0) hg0 w
    · exact surj_of_faceInv R b a (g03 g₀ g₀) hW23 (i := 4) hg0 w
  -- 3. `E₁` annihilates `Im(tauUp · 1)`, AND `tauUp · 1` surjects onto `{w | w top4V = 0 ∧ E₁ w = 0}`!
  have hE1_tau1 (η : Vertex 5 → K) : ∑ r : Vertex 4, e₁ r * tauUp R b η 1 r = 0 := by
    rw [he1_sum, hW23 η 1 1, hW23 η 1 2, hW23 η 1 3]
    have hlt_sing2 : Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 2) : Vertex 5) < 4 := by decide
    have hlt_w20 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 0) : Vertex 5) < 4 := by decide
    have hlt_w21 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 1) : Vertex 5) < 4 := by decide
    have hlt_w22 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 2) : Vertex 5) < 4 := by decide
    have hlt_w24 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 4) : Vertex 5) < 4 := by decide
    have hs1 : (1 : Fin 5).succAbove 1 = 2 := by decide
    have hs2 : (1 : Fin 5).succAbove 2 = 3 := by decide
    have hs3 : (1 : Fin 5).succAbove 3 = 4 := by decide
    rw [hs1, hs2, hs3]
    simp only [tauUp, hlt_sing2, hlt_w20, hlt_w21, hlt_w22, hlt_w24, ↓reduceIte]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, g03, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    have r0 : (Fin.insertNth (1 : Fin 5) true (singV 2) : Vertex 5) =
        ![false, true, false, true, false] := by decide
    have r1 : (Fin.insertNth (1 : Fin 5) true (w2V 0) : Vertex 5) =
        ![false, true, false, true, true] := by decide
    have r2 : (Fin.insertNth (1 : Fin 5) true (w2V 1) : Vertex 5) =
        ![false, true, true, false, true] := by decide
    have r3 : (Fin.insertNth (1 : Fin 5) true (w2V 2) : Vertex 5) =
        ![false, true, true, true, false] := by decide
    have r4 : (Fin.insertNth (1 : Fin 5) true (w2V 4) : Vertex 5) =
        ![true, true, false, true, false] := by decide
    have c11 : (Fin.insertNth (2 : Fin 5) false (w2V 1) : Vertex 5) =
        ![false, true, false, false, true] := by decide
    have c12 : (Fin.insertNth (2 : Fin 5) false (w2V 2) : Vertex 5) =
        ![false, true, false, true, false] := by decide
    have c13 : (Fin.insertNth (2 : Fin 5) false (w2V 3) : Vertex 5) =
        ![true, false, false, false, true] := by decide
    have c14 : (Fin.insertNth (2 : Fin 5) false (w2V 4) : Vertex 5) =
        ![true, false, false, true, false] := by decide
    have c15 : (Fin.insertNth (2 : Fin 5) false (lagW3 0) : Vertex 5) =
        ![false, true, false, true, true] := by decide
    have c16 : (Fin.insertNth (2 : Fin 5) false (lagW3 3) : Vertex 5) =
        ![true, true, false, true, false] := by decide
    have c21 : (Fin.insertNth (3 : Fin 5) false (w2V 1) : Vertex 5) =
        ![false, true, false, false, true] := by decide
    have c22 : (Fin.insertNth (3 : Fin 5) false (w2V 2) : Vertex 5) =
        ![false, true, true, false, false] := by decide
    have c23 : (Fin.insertNth (3 : Fin 5) false (w2V 3) : Vertex 5) =
        ![true, false, false, false, true] := by decide
    have c24 : (Fin.insertNth (3 : Fin 5) false (w2V 4) : Vertex 5) =
        ![true, false, true, false, false] := by decide
    have c25 : (Fin.insertNth (3 : Fin 5) false (lagW3 0) : Vertex 5) =
        ![false, true, true, false, true] := by decide
    have c26 : (Fin.insertNth (3 : Fin 5) false (lagW3 3) : Vertex 5) =
        ![true, true, true, false, false] := by decide
    have c31 : (Fin.insertNth (4 : Fin 5) false (w2V 1) : Vertex 5) =
        ![false, true, false, true, false] := by decide
    have c32 : (Fin.insertNth (4 : Fin 5) false (w2V 2) : Vertex 5) =
        ![false, true, true, false, false] := by decide
    have c33 : (Fin.insertNth (4 : Fin 5) false (w2V 3) : Vertex 5) =
        ![true, false, false, true, false] := by decide
    have c34 : (Fin.insertNth (4 : Fin 5) false (w2V 4) : Vertex 5) =
        ![true, false, true, false, false] := by decide
    have c35 : (Fin.insertNth (4 : Fin 5) false (lagW3 0) : Vertex 5) =
        ![false, true, true, true, false] := by decide
    have c36 : (Fin.insertNth (4 : Fin 5) false (lagW3 3) : Vertex 5) =
        ![true, true, true, false, false] := by decide
    simp only [zero_mul, zero_add, add_zero,
      r0, r1, r2, r3, r4,
      c11, c12, c13, c14, c15, c16,
      c21, c22, c23, c24, c25, c26,
      c31, c32, c33, c34, c35, c36]
    ring
  have hSurj_j1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, e₁ r * w r = 0) →
      ∃ η : Vertex 5 → K, ∀ u, u ≠ top4V → tauUp R b η 1 u = w u := by
    intro w hwtop hwe1
    let c0 : Vertex 5 := ![false, false, true, true, true]
    let c1 : Vertex 5 := ![true, false, false, false, true]
    let c2 : Vertex 5 := ![true, false, false, true, false]
    let η₀ : Vertex 5 → K := fun u₅ ↦
      if u₅ 1 = true ∧ Cube.weight u₅ < 4 then w (Fin.removeNth 1 u₅) else 0
    let y0 : K := (w (lagW3 0) - tauUp R b η₀ 1 (lagW3 0)) / g₀
    let y1 : K := -(w (lagW3 2) - tauUp R b η₀ 1 (lagW3 2)) / t₁
    let y2 : K := (w (lagW3 1) - tauUp R b η₀ 1 (lagW3 1) + t₁ * y1) / t₁
    let η : Vertex 5 → K := η₀ + y0 • Pi.single c0 1 + y1 • Pi.single c1 1 + y2 • Pi.single c2 1
    have hlin (η₁ η₂ : Vertex 5 → K) (u : Vertex 4) :
        tauUp R b (η₁ + η₂) 1 u = tauUp R b η₁ 1 u + tauUp R b η₂ 1 u := by
      have h := tauUp_lin R b η₁ η₂ 1 1 u
      have heq : (fun S ↦ η₁ S + 1 * η₂ S) = η₁ + η₂ := by funext S; simp
      rw [heq, one_mul] at h; exact h
    have hsmul (c : K) (η₁ : Vertex 5 → K) (u : Vertex 4) :
        tauUp R b (c • η₁) 1 u = c * tauUp R b η₁ 1 u := by
      have h := tauUp_lin R b (fun _ ↦ 0) η₁ c 1 u
      have heq : (fun S ↦ (0 : K) + c * η₁ S) = c • η₁ := by funext S; simp
      rw [heq, tauUp_zero, zero_add] at h; exact h
    have hlt_single (u₅ : Vertex 5) (hu1 : u₅ 1 = false) (u : Vertex 4)
        (hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4) :
        tauUp R b (Pi.single u₅ (1 : K)) 1 u = 0 := by
      simp only [tauUp, hlt, ↓reduceIte]
      exact Pi.single_eq_of_ne (fun h ↦ by have h1 := congrFun h 1; simp [hu1] at h1) 1
    have hsum_w2_z (u₅ : Vertex 5) (m : Fin 5)
        (hz : ∀ r : Fin 6, (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
        ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [Pi.single_eq_of_ne (hz r), mul_zero]
    have hsum_w2_s (u₅ : Vertex 5) (m : Fin 5) (r₀ : Fin 6)
        (heq : (Fin.insertNth m false (w2V r₀) : Vertex 5) = u₅)
        (hne : ∀ r : Fin 6, r ≠ r₀ → (Fin.insertNth m false (w2V r) : Vertex 5) ≠ u₅) :
        ∑ r : Fin 6, a r * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (w2V r)) = a r₀ := by
      rw [Finset.sum_eq_single r₀]
      · rw [heq, Pi.single_eq_same, mul_one]
      · intro r _ hr; rw [Pi.single_eq_of_ne (hne r hr), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    have hsum_w3_z (u₅ : Vertex 5) (m : Fin 5)
        (hz : ∀ p : Fin 4, (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ u₅) :
        ∑ p : Fin 4, g03 g₀ g₀ p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (hz p), mul_zero]
    have hsum_w3_s (u₅ : Vertex 5) (m : Fin 5) (p₀ : Fin 4)
        (heq : (Fin.insertNth m false (lagW3 p₀) : Vertex 5) = u₅)
        (hne : ∀ p : Fin 4, p ≠ p₀ → (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ u₅) :
        ∑ p : Fin 4, g03 g₀ g₀ p * (Pi.single u₅ (1 : K) : Vertex 5 → K) (Fin.insertNth m false (lagW3 p)) =
          g03 g₀ g₀ p₀ := by
      rw [Finset.sum_eq_single p₀]
      · rw [heq, Pi.single_eq_same, mul_one]
      · intro p _ hp; rw [Pi.single_eq_of_ne (hne p hp), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
    have hW3_c0 (q : Fin 4) : tauUp R b (Pi.single c0 (1 : K)) 1 (lagW3 q) =
        if q = 0 then g₀ else 0 := by
      rw [hW23]; fin_cases q
      · rw [hsum_w2_z c0 _ (by decide), hsum_w3_s c0 _ 0 (by decide) (by decide)]; simp [g03]
      · rw [hsum_w2_z c0 _ (by decide), hsum_w3_z c0 _ (by decide)]; simp
      · rw [hsum_w2_z c0 _ (by decide), hsum_w3_z c0 _ (by decide)]; simp
      · rw [hsum_w2_z c0 _ (by decide), hsum_w3_z c0 _ (by decide)]; simp
    have hW3_c1 (q : Fin 4) : tauUp R b (Pi.single c1 (1 : K)) 1 (lagW3 q) =
        if q = 1 ∨ q = 2 then -t₁ else 0 := by
      rw [hW23]; fin_cases q
      · rw [hsum_w2_z c1 _ (by decide), hsum_w3_z c1 _ (by decide)]; simp
      · rw [hsum_w2_s c1 _ 3 (by decide) (by decide), hsum_w3_z c1 _ (by decide)]; simp [a]
      · rw [hsum_w2_s c1 _ 3 (by decide) (by decide), hsum_w3_z c1 _ (by decide)]; simp [a]
      · rw [hsum_w2_z c1 _ (by decide), hsum_w3_z c1 _ (by decide)]; simp
    have hW3_c2 (q : Fin 4) : tauUp R b (Pi.single c2 (1 : K)) 1 (lagW3 q) =
        if q = 1 then t₁ else if q = 3 then -t₁ else 0 := by
      rw [hW23]; fin_cases q
      · rw [hsum_w2_z c2 _ (by decide), hsum_w3_z c2 _ (by decide)]; simp
      · rw [hsum_w2_s c2 _ 4 (by decide) (by decide), hsum_w3_z c2 _ (by decide)]; simp [a]
      · rw [hsum_w2_z c2 _ (by decide), hsum_w3_z c2 _ (by decide)]; simp
      · rw [hsum_w2_s c2 _ 3 (by decide) (by decide), hsum_w3_z c2 _ (by decide)]; simp [a]
    have hmatch_lt (u : Vertex 4) (hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4) :
        tauUp R b η 1 u = w u := by
      dsimp only [η]
      rw [hlin, hlin, hlin, hsmul, hsmul, hsmul, hlt_single c0 rfl u hlt,
        hlt_single c1 rfl u hlt, hlt_single c2 rfl u hlt]
      simp only [mul_zero, add_zero, tauUp, hlt, ↓reduceIte, η₀, Fin.insertNth_apply_same, true_and,
        Fin.removeNth_insertNth]
    have hmatch0 : tauUp R b η 1 (lagW3 0) = w (lagW3 0) := by
      dsimp only [η]; rw [hlin, hlin, hlin, hsmul, hsmul, hsmul, hW3_c0, hW3_c1, hW3_c2]
      dsimp [y0]; field_simp [hg0]; ring
    have hmatch1 : tauUp R b η 1 (lagW3 1) = w (lagW3 1) := by
      dsimp only [η]; rw [hlin, hlin, hlin, hsmul, hsmul, hsmul, hW3_c0, hW3_c1, hW3_c2]
      dsimp [y2]; field_simp [ht1]; ring
    have hmatch2 : tauUp R b η 1 (lagW3 2) = w (lagW3 2) := by
      dsimp only [η]; rw [hlin, hlin, hlin, hsmul, hsmul, hsmul, hW3_c0, hW3_c1, hW3_c2]
      dsimp [y1]; field_simp [ht1]; ring
    have hmatch3 : tauUp R b η 1 (lagW3 3) = w (lagW3 3) := by
      have h1 := hE1_tau1 η
      rw [he1_sum] at h1 hwe1
      rw [hmatch_lt (singV 2) (by decide), hmatch_lt (w2V 0) (by decide),
        hmatch_lt (w2V 1) (by decide), hmatch_lt (w2V 2) (by decide),
        hmatch_lt (w2V 4) (by decide), hmatch1, hmatch2] at h1
      linear_combination h1 - hwe1
    refine ⟨η, fun u hutop ↦ ?_⟩
    by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4
    · exact hmatch_lt u hlt
    · obtain ⟨q, rfl⟩ := (show ∀ u' : Vertex 4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u' : Vertex 5) < 4 →
          u' ≠ top4V → ∃ q : Fin 4, u' = lagW3 q from by decide) u hlt hutop
      fin_cases q
      · exact hmatch0
      · exact hmatch1
      · exact hmatch2
      · exact hmatch3
  -- 4. Single basis vector `η₀ = Pi.single (0,1,0,1,0) 1` has `v(τ_0 η₀) = g₀ t₁ ≠ 0` and `v(τ_1 η₀) = 2 g₀ t₁`!
  have hDiff_eta : ∃ η : Vertex 5 → K,
      (∑ r : Vertex 4, v r * tauUp R b η 0 r) ≠ 0 ∧
      (∑ r : Vertex 4, v r * tauUp R b η 1 r) =
        2 * (∑ r : Vertex 4, v r * tauUp R b η 0 r) := by
    let η₀ : Vertex 5 → K := Pi.single ![false, true, false, true, false] 1
    have hsum_w2_s0 (m : Fin 5) (r₀ : Fin 6)
        (heq : (Fin.insertNth m false (w2V r₀) : Vertex 5) = ![false, true, false, true, false])
        (hne : ∀ r : Fin 6, r ≠ r₀ → (Fin.insertNth m false (w2V r) : Vertex 5) ≠ ![false, true, false, true, false]) :
        ∑ r : Fin 6, a r * η₀ (Fin.insertNth m false (w2V r)) = a r₀ := by
      rw [Finset.sum_eq_single r₀]
      · dsimp only [η₀]; rw [heq, Pi.single_eq_same, mul_one]
      · intro r _ hr; dsimp only [η₀]; rw [Pi.single_eq_of_ne (hne r hr), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    have hsum_w2_z0 (m : Fin 5)
        (hz : ∀ r : Fin 6, (Fin.insertNth m false (w2V r) : Vertex 5) ≠ ![false, true, false, true, false]) :
        ∑ r : Fin 6, a r * η₀ (Fin.insertNth m false (w2V r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by dsimp only [η₀]; rw [Pi.single_eq_of_ne (hz r), mul_zero]
    have hsum_w3_z0 (m : Fin 5)
        (hz : ∀ p : Fin 4, (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ ![false, true, false, true, false]) :
        ∑ p : Fin 4, g03 g₀ g₀ p * η₀ (Fin.insertNth m false (lagW3 p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by dsimp only [η₀]; rw [Pi.single_eq_of_ne (hz p), mul_zero]
    have ht0 : ∑ r : Vertex 4, v r * tauUp R b η₀ 0 r = g₀ * t₁ := by
      rw [hv_sum, hW23 η₀ 0 0, hW23 η₀ 0 3]
      have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true (w2V 2) : Vertex 5) < 4 := by decide
      have hlt_eq : tauUp R b η₀ 0 (w2V 2) = 0 := by
        simp only [tauUp, hlt, ↓reduceIte, η₀]
        exact Pi.single_eq_of_ne (by decide) 1
      rw [hlt_eq, hsum_w2_z0 _ (by decide), hsum_w3_z0 _ (by decide),
        hsum_w2_s0 _ 1 (by decide) (by decide), hsum_w3_z0 _ (by decide)]
      simp [a]
    have ht1' : ∑ r : Vertex 4, v r * tauUp R b η₀ 1 r = 2 * (g₀ * t₁) := by
      rw [hv_sum, hW23 η₀ 1 0, hW23 η₀ 1 3]
      have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 2) : Vertex 5) < 4 := by decide
      have hlt_eq : tauUp R b η₀ 1 (w2V 2) = 0 := by
        simp only [tauUp, hlt, ↓reduceIte, η₀]
        exact Pi.single_eq_of_ne (by decide) 1
      rw [hlt_eq, hsum_w2_s0 _ 4 (by decide) (by decide), hsum_w3_z0 _ (by decide),
        hsum_w2_s0 _ 1 (by decide) (by decide), hsum_w3_z0 _ (by decide)]
      simp [a]; ring
    exact ⟨η₀, by rw [ht0]; exact mul_ne_zero hg0 ht1, by rw [ht0, ht1']⟩
  -- 5. Independence witness `w₀ = Pi.single (lagW3 0) 1`: `E₁(w₀) = 0` and `u1(w₀) = g₀ ≠ 0`!
  have hIndep : ∃ w₀ : Vertex 4 → K, w₀ top4V = 0 ∧ (∑ r : Vertex 4, e₁ r * w₀ r = 0) ∧
      (∑ r : Vertex 4, v r * w₀ r ≠ 0) := by
    refine ⟨Pi.single (lagW3 0) 1, Pi.single_eq_of_ne (by decide) 1, ?_, ?_⟩
    · rw [he1_sum, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide),
        Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide),
        Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide),
        Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]; ring
    · rw [hv_sum, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]
      simpa using hg0
  exact false_of_codim1_and_rank14_face hCR hΔR hA1R hB1R hα hN
    (S := S04) (i₀ := 0) (j₁ := 1) (by decide : (0 : Fin 5) ∈ S04)
    hSURJ_S04 (hlin_tau_of_hW23 R b a (g03 g₀ g₀) hW23)
    (v := v) (e₁ := e₁)
    (by simp [v, show top4V ≠ lagW3 0 by decide, show top4V ≠ lagW3 3 by decide,
      show top4V ≠ w2V 2 by decide])
    (by simp [e₁, show top4V ≠ singV 2 by decide, show top4V ≠ w2V 0 by decide,
      show top4V ≠ w2V 1 by decide, show top4V ≠ w2V 2 by decide, show top4V ≠ w2V 4 by decide,
      show top4V ≠ lagW3 1 by decide, show top4V ≠ lagW3 2 by decide, show top4V ≠ lagW3 3 by decide])
    hCodim1 (u_star := lagW3 3) (by decide)
    (by simp [v, show lagW3 3 ≠ lagW3 0 by decide]; exact hg0)
    (by simp [e₁, show lagW3 3 ≠ singV 2 by decide, show lagW3 3 ≠ w2V 0 by decide,
      show lagW3 3 ≠ w2V 1 by decide, show lagW3 3 ≠ w2V 2 by decide, show lagW3 3 ≠ w2V 4 by decide,
      show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide])
    hIndep hSurj_j1 hDiff_eta

/-! ### Section 4: Full `Tg = {0, 3}` `r = 1` Closure (`two_le_globalMinOrderBT_of_g03_ne_zero`) -/

private theorem false_of_g03_full10_matrix [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0)
    (hg_eq : (fun p ↦ -eval (poleW0 (complementPoly Q)
        ![-eval m (allDegGamma (complementPoly Q)) / eval m (allDegAlpha (complementPoly Q)),
          m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) (complementPoly Q))) /
        eval m (allDegAlpha (complementPoly Q))) = g03 g₀ g₃)
    (M : (Fin 6 → K) → Matrix (Fin 10) (Fin 10) K)
    (hM_lin : ∀ (s : K) (u' v' : Fin 6 → K), M (s • u' + v') = s • M u' + M v')
    (hM_mem : ∀ (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (a : Fin 6 → K),
      (∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
        tauUp R b η i (lagW3 q) =
          ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
          ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) →
      ∀ j : Fin 10, embed10 (M a j) ∈ kerImgClosure S04 R b)
    (hM_det : (M (fun r ↦ -layeredGradG (complementPoly Q)
        (-eval m (allDegGamma (complementPoly Q)) / eval m (allDegAlpha (complementPoly Q)))
        (m 0) (m 1) (m 2) (w2V r) / (eval m (allDegAlpha (complementPoly Q))) ^ 2)).det ≠ 0) :
    False := by
  set R := complementPoly Q
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set x : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
  set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
  set v : Fin 6 → K := fun r ↦ -eval (poleW0 R x) (pderiv bot4V (pderiv (w2V r) R)) / α
  obtain ⟨htau, _⟩ := tauUp_layB_xShift0_w23 h m hα
  obtain ⟨s, hs, hdet_s⟩ := exists_ne_zero_det_smul_add (M u) (M v) hM_det
  rw [← hM_lin s⁻¹ u v] at hdet_s
  obtain ⟨hAs, hW23_raw⟩ := htau s hs
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
        ∑ r : Fin 6, (s⁻¹ • u + v) r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g03 g₀ g₃ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q; rw [hW23_raw η i q, hg_eq]
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ u', u' ≠ top4V → tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i u' = w u' := by
    intro i hi w
    have hcases : i = 0 ∨ i = 4 := by
      simp only [S04, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    rcases hcases with rfl | rfl
    · exact surj_of_faceInv R _ (s⁻¹ • u + v) (g03 g₀ g₃) hW23 (i := 0) hg0 w
    · exact surj_of_faceInv R _ (s⁻¹ • u + v) (g03 g₀ g₃) hW23 (i := 4) hg3 w
  have hall10 : ∀ k : Fin 10, embed10 (e10 k) ∈ kerImgClosure S04 R (layB (x₀_star + s) (m 0) (m 1) (m 2)) :=
    e10_mem_of_det_ne_zero hdet_s (hM_mem R _ (s⁻¹ • u + v) hW23)
  have hfull := kerImgClosure_full15_of_full10_04 R (layB (x₀_star + s) (m 0) (m 1) (m 2))
    (s⁻¹ • u + v) (g03 g₀ g₃) hg0 hg3 hW23 hall10
  exact (h.hS2ZR.1.1 (x₀_star + s) (m 0) (m 1) (m 2) (by rw [hm']; exact hα)
    (by rw [hAs]; exact mul_ne_zero hα hs) S04 hSURJ).1 hfull

private def w2MidPoly (R : MvPolynomial (Vertex 4) K) (r : Fin 6) : MvPolynomial (Fin 3) K :=
  aeval (fun v : Vertex 4 ↦ (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
    (pderiv (w2V r) (botTopDisc R))

private theorem eval_w2MidPoly (R : MvPolynomial (Vertex 4) K) (r : Fin 6) (m : Fin 3 → K) :
    eval m (w2MidPoly R r) = eval (midProf m) (pderiv (w2V r) (botTopDisc R)) := by
  unfold w2MidPoly
  rw [eval_aeval_r1]
  refine congrArg (fun f ↦ MvPolynomial.eval f (pderiv (w2V r) (botTopDisc R))) (funext fun v ↦ ?_)
  dsimp only [midProf]
  generalize weightFin5 v = k
  fin_cases k <;> simp

private theorem eval_w2MidPoly_eq_layeredGradG [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha (complementPoly Q)) ≠ 0) (r : Fin 6) :
    let R := complementPoly Q
    let x₀_star := -eval m (allDegGamma R) / eval m (allDegAlpha R)
    eval m (w2MidPoly R r) = layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) := by
  intro R x₀_star
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
    genericPoleTriple_of_alpha_ne_r1 R m hα
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [eval_w2MidPoly]
  have h1 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
    x₀_star (m 0) (m 1) (m 2) hA0 hB0 (w2V r)
  rw [hm'] at h1
  exact h1.symm

private theorem pick_g03_point [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 3} : Finset (Fin 4)))
    (P_extra : MvPolynomial (Fin 4) K) (hP_ne : P_extra ≠ 0) :
    ∃ x : Fin 4 → K,
      let R := complementPoly Q
      let m := midTriple x
      let α := eval m (allDegAlpha R)
      let x₀_star := -eval m (allDegGamma R) / α
      let g : Fin 4 → K := fun p ↦
        -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α
      eval m (allDegAlpha R) ≠ 0 ∧
      eval x (allDegA R) ≠ 0 ∧
      eval x P_extra ≠ 0 ∧
      g 0 ≠ 0 ∧ g 3 ≠ 0 ∧ g = g03 (g 0) (g 3) ∧
      (∀ p : Fin 4, eval x (clearedGradX R (lagW3 p)) =
        -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p) * (x 0 - x₀_star)) := by
  set R := complementPoly Q
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r1 h.hα
  have hαR4 : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hAR_ne : allDegA R ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
    have h1 := eval_allDegA_xShift0_r1 R m hm 1
    dsimp only at h1
    rw [h0, map_zero, mul_one] at h1
    exact hm h1.symm
  have hcg0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hcg1 : clearedGradX R (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hcg2 : clearedGradX R (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hcg3 : clearedGradX R (lagW3 3) ≠ 0 := (hT 3).mpr (by decide)
  have hprod : rename Fin.succ (allDegAlpha R) * allDegA R *
      clearedGradX R (lagW3 0) * clearedGradX R (lagW3 3) * P_extra ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR4 hAR_ne) hcg0) hcg3) hP_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hx
  rcases hx with ⟨⟨⟨⟨hαx, hAx⟩, h0x⟩, h3x⟩, hPx⟩
  have hmid : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at hαx
  set m := midTriple x
  set α := eval m (allDegAlpha R)
  set x₀_star := -eval m (allDegGamma R) / α
  set g : Fin 4 → K := fun p ↦
    -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r1 h.hΔ
  have hs0 : x 0 - x₀_star ≠ 0 := by
    intro hs0_eq
    have hx_eq : x = ![x₀_star + 0, m 0, m 1, m 2] := by
      funext k; fin_cases k
      · dsimp; linear_combination hs0_eq
      · rfl
      · rfl
      · rfl
    have hA0 := eval_allDegA_xShift0_r1 R m hαx 0
    dsimp only at hA0
    rw [← hx_eq, mul_zero] at hA0
    exact hAx hA0
  have hcg_formula (p : Fin 4) :
      eval x (clearedGradX R (lagW3 p)) =
        -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p) * (x 0 - x₀_star) := by
    rw [eval_clearedGradX R (lagW3 p) x hαx]
    have hx_eq : x = xShift0 R ![x₀_star, m 0, m 1, m 2] (x 0 - x₀_star) := by
      rw [xShift0_eq_vec_r1 R m (x 0 - x₀_star)]
      funext k; fin_cases k
      · dsimp; ring
      · rfl
      · rfl
      · rfl
    have hsp_aff := eval_splitProfX_pderiv_affine_s hCR.multiAffine ![x₀_star, m 0, m 1, m 2]
      (x 0 - x₀_star) (lagW3 p)
    rw [← hx_eq] at hsp_aff
    have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
    have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
      genericPoleTriple_of_alpha_ne_r1 R m hαx
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
    have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
      rw [← eval_topA, hA0_top, map_zero]
    have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
      rw [← eval_topB, hB0_top, map_zero]
    have hsp0 : eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv (lagW3 p) R) = 0 := by
      have hmid0 : midTriple (![x₀_star, m 0, m 1, m 2] : Fin 4 → K) = m := by
        funext i; fin_cases i <;> rfl
      have h1 := alpha_mul_pderiv_W0 hCR.multiAffine hΔR (by rw [hmid0]; exact hαx) (lagW3 p)
      have h2 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
        x₀_star (m 0) (m 1) (m 2) hA0 hB0 (lagW3 p)
      rw [hmid0] at h1; rw [hm'] at h2
      have hG0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (lagW3 p) = 0 := by
        unfold layeredGradG
        rw [layeredGradA_lagW3 hCR.multiAffine, layeredGradB_lagW3 hCR.multiAffine, hA0_top, hB0_top]
        simp [diagTaylor1Vec]
      rw [h2.symm, hG0] at h1
      exact (mul_eq_zero.mp h1).resolve_left hαx
    rw [hsp0, zero_add] at hsp_aff
    rw [hsp_aff]
    change α ^ (allDegLayerGrad R (lagW3 p)).totalDegree *
        ((x 0 - x₀_star) * eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R))) =
      -(α ^ ((allDegLayerGrad R (lagW3 p)).totalDegree + 1) * g p) * (x 0 - x₀_star)
    dsimp only [g]
    have hα_ne : α ≠ 0 := hαx
    rw [pow_succ]; field_simp [hα_ne]
  have hg0 : g 0 ≠ 0 := by
    intro h0; have := hcg_formula 0; rw [h0, mul_zero, neg_zero, zero_mul] at this; exact h0x this
  have hg3 : g 3 ≠ 0 := by
    intro h0; have := hcg_formula 3; rw [h0, mul_zero, neg_zero, zero_mul] at this; exact h3x this
  have hg1 : g 1 = 0 := by
    have := hcg_formula 1; rw [hcg1, map_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_right hs0
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero _ hαx)
  have hg2 : g 2 = 0 := by
    have := hcg_formula 2; rw [hcg2, map_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_right hs0
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero _ hαx)
  have hg_eq : g = g03 (g 0) (g 3) := by
    funext p; fin_cases p <;> simp [g03, hg1, hg2]
  exact ⟨x, hαx, hAx, hPx, hg0, hg3, hg_eq, hcg_formula⟩

private theorem two_le_globalMinOrderBT_of_w2MidPoly_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hw2 : ∀ r : Fin 6, w2MidPoly (complementPoly Q) r = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hG_w2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → layeredGradG R x₀ x₁ x₂ x₃ v = 0 := by
    intro x₀ x₁ x₂ x₃ hgen v hv2
    obtain ⟨r, rfl⟩ := (show ∀ w : Vertex 4, Cube.weight w = 2 → ∃ r : Fin 6, w = w2V r from by decide) v hv2
    obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀ x₁ x₂ hgen
    have hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V R) = 0 := by
      rw [← eval_topA, hA0_top, map_zero]
    have hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) R = 0 := by
      rw [← eval_topB, hB0_top, map_zero]
    rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine x₀ x₁ x₂ x₃ hA0 hB0 (w2V r),
      ← eval_w2MidPoly, hw2 r, map_zero]
  exact two_le_globalMinOrderBT_of_layeredGradG_w2_zero h hG_w2

private theorem sum_w2V_layeredGradG_eq_zero [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (hΔ : allDegDisc R = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : topA R x₀ x₁ x₂ = 0) (hB0 : topB R x₀ x₁ x₂ = 0) :
    ∑ r : Fin 6, layeredGradG R x₀ x₁ x₂ x₃ (w2V r) = 0 := by
  have hsum := sum_weight2_layeredGradG_eq_zero hMA hΔ x₀ x₁ x₂ x₃
    (by rw [hA0, map_zero]) (by rw [hB0, map_zero])
  have hfilt : (∑ v : Vertex 4, (if Cube.weight v = 2 then (1 : K) else 0) * layeredGradG R x₀ x₁ x₂ x₃ v) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), layeredGradG R x₀ x₁ x₂ x₃ v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [hfilt] at hsum
  have hset : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 2) =
      Finset.univ.image w2V := by decide
  rw [hset, Finset.sum_image (fun _ _ _ _ heq ↦ (show Function.Injective w2V by decide) heq)] at hsum
  exact hsum

/-- Helper: `u` sum is zero at every `m` with `eval m (allDegAlpha R) ≠ 0`. -/
private theorem sum_w2MidPoly_eval_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha (complementPoly Q)) ≠ 0) :
    ∑ r : Fin 6, layeredGradG (complementPoly Q)
      (-eval m (allDegGamma (complementPoly Q)) / eval m (allDegAlpha (complementPoly Q)))
      (m 0) (m 1) (m 2) (w2V r) = 0 := by
  set R := complementPoly Q
  set x₀_star := -eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r1 h.hΔ
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
    genericPoleTriple_of_alpha_ne_r1 R m hα
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  exact sum_w2V_layeredGradG_eq_zero hCR.multiAffine hΔR x₀_star (m 0) (m 1) (m 2) hA0_top hB0_top

set_option maxHeartbeats 800000 in
/-- **Orbit 1 (`star0`: `v 0 = true → G v = 0`):** proves `2 ≤ globalMinOrderBT` unconditionally! -/
private theorem two_le_globalMinOrderBT_of_g03_star0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 3} : Finset (Fin 4)))
    (hstar0 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → v 0 = true →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  by_cases h01 : w2MidPoly R 0 + w2MidPoly R 1 ≠ 0
  · exfalso
    have hP4 : rename Fin.succ (w2MidPoly R 0 + w2MidPoly R 1) ≠ 0 := fun h0 ↦
      h01 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    obtain ⟨x, hαx, _, hPx, hg0, hg3, hg_eq, _⟩ := pick_g03_point h hT _ hP4
    set m := midTriple x
    set α := eval m (allDegAlpha R)
    set x₀_star := -eval m (allDegGamma R) / α
    set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
    have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
      genericPoleTriple_of_alpha_ne_r1 R m hαx
    have hu3 : u 3 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 3) (by decide) (by decide)]
    have hu4 : u 4 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 4) (by decide) (by decide)]
    have hu5 : u 5 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 5) (by decide) (by decide)]
    have hsum : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 0 := by
      have hs := sum_w2MidPoly_eval_eq_zero h m hαx
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
      change layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 0) +
        (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 1) +
        (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 2) +
        (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 3) +
        (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 4) +
        layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 5))))) = 0 at hs
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hαx
      dsimp only [u]; field_simp [hα2]; linear_combination -hs
    have hu2 : u 2 = -(u 0 + u 1) := by linear_combination hsum - hu3 - hu4 - hu5
    have h01_ne : u 0 + u 1 ≠ 0 := by
      have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid, map_add, eval_w2MidPoly_eq_layeredGradG h m hαx 0,
        eval_w2MidPoly_eq_layeredGradG h m hαx 1] at hPx
      intro h0
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hαx
      have h1 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 0) +
          layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 1) = 0 := by
        dsimp only [u] at h0; field_simp [hα2] at h0; linear_combination -h0
      exact hPx h1
    obtain ⟨M, hM_lin, hM_mem, hM_det⟩ :=
      exists_linear_full_matrix_orbit1a hg0 hg3 hu2 hu3 hu4 hu5 h01_ne
    exact false_of_g03_full10_matrix h m hαx hg0 hg3 hg_eq M hM_lin hM_mem hM_det
  · push Not at h01
    by_cases h0 : w2MidPoly R 0 ≠ 0
    · exfalso
      have hP4 : rename Fin.succ (w2MidPoly R 0) ≠ 0 := fun hz ↦
        h0 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (hz.trans (map_zero _).symm))
      obtain ⟨x, hαx, _, hPx, hg0, hg3, hg_eq, _⟩ := pick_g03_point h hT _ hP4
      set m := midTriple x
      set α := eval m (allDegAlpha R)
      set x₀_star := -eval m (allDegGamma R) / α
      set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
      have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
        genericPoleTriple_of_alpha_ne_r1 R m hαx
      have hu3 : u 3 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 3) (by decide) (by decide)]
      have hu4 : u 4 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 4) (by decide) (by decide)]
      have hu5 : u 5 = 0 := by simp [u, hstar0 _ _ _ _ hgen (w2V 5) (by decide) (by decide)]
      have hu1 : u 1 = -u 0 := by
        have h1 := congrArg (MvPolynomial.eval m) h01
        rw [map_add, map_zero, eval_w2MidPoly_eq_layeredGradG h m hαx 0,
          eval_w2MidPoly_eq_layeredGradG h m hαx 1] at h1
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hαx
        dsimp only [u]; field_simp [hα2]; linear_combination -h1
      have hsum : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 0 := by
        have hs := sum_w2MidPoly_eval_eq_zero h m hαx
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
        change layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 0) +
          (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 1) +
          (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 2) +
          (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 3) +
          (layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 4) +
          layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 5))))) = 0 at hs
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hαx
        dsimp only [u]; field_simp [hα2]; linear_combination -hs
      have hu2 : u 2 = 0 := by linear_combination hsum - hu1 - hu3 - hu4 - hu5
      have hu0 : u 0 ≠ 0 := by
        have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid, eval_w2MidPoly_eq_layeredGradG h m hαx 0] at hPx
        exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      obtain ⟨M, hM_lin, hM_mem, hM_det⟩ :=
        exists_linear_full_matrix_orbit1b hg0 hg3 hu0 hu1 hu2 hu3 hu4 hu5
      exact false_of_g03_full10_matrix h m hαx hg0 hg3 hg_eq M hM_lin hM_mem hM_det
    · push Not at h0
      have h1 : w2MidPoly R 1 = 0 := by linear_combination h01 - h0
      refine two_le_globalMinOrderBT_of_w2MidPoly_zero h fun r ↦ ?_
      have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r1 h.hα
      have hvan_open (p : MvPolynomial (Fin 3) K)
          (hp : ∀ m : Fin 3 → K, eval m (allDegAlpha R) ≠ 0 → eval m p = 0) : p = 0 := by
        have hmul : allDegAlpha R * p = 0 := MvPolynomial.funext fun m ↦ by
          rw [map_zero, map_mul]
          by_cases hm : eval m (allDegAlpha R) = 0
          · rw [hm, zero_mul]
          · rw [hp m hm, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left hαR
      fin_cases r
      · exact h0
      · exact h1
      · refine hvan_open _ fun m hαm ↦ ?_
        dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
        set x₀_star := -eval m (allDegGamma R) / eval m (allDegAlpha R)
        have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
          genericPoleTriple_of_alpha_ne_r1 R m hαm
        have hs := sum_w2MidPoly_eval_eq_zero h m hαm
        simp only [Fin.sum_univ_six] at hs
        have g0 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 0) = 0 := by
          rw [← eval_w2MidPoly_eq_layeredGradG h m hαm 0, h0, map_zero]
        have g1 : layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V 1) = 0 := by
          rw [← eval_w2MidPoly_eq_layeredGradG h m hαm 1, h1, map_zero]
        have g3 := hstar0 x₀_star (m 0) (m 1) (m 2) hgen (w2V 3) (by decide) (by decide)
        have g4 := hstar0 x₀_star (m 0) (m 1) (m 2) hgen (w2V 4) (by decide) (by decide)
        have g5 := hstar0 x₀_star (m 0) (m 1) (m 2) hgen (w2V 5) (by decide) (by decide)
        dsimp only [x₀_star, R] at g0 g1 g3 g4 g5 ⊢
        change layeredGradG (complementPoly Q) (-eval m (allDegGamma (complementPoly Q)) / eval m (allDegAlpha (complementPoly Q))) (m 0) (m 1) (m 2) (w2V 2) = 0
        linear_combination hs - g0 - g1 - g3 - g4 - g5
      · refine hvan_open _ fun m hαm ↦ ?_
        dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
        exact hstar0 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 3) (by decide) (by decide)
      · refine hvan_open _ fun m hαm ↦ ?_
        dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
        exact hstar0 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 4) (by decide) (by decide)
      · refine hvan_open _ fun m hαm ↦ ?_
        dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
        exact hstar0 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 5) (by decide) (by decide)

/-- **Orbit 2 (`Z2 ∩ TP`: `u = ![0, u₁, 0, -u₁, 0, 0]`):** proves `2 ≤ globalMinOrderBT` unconditionally! -/
private theorem two_le_globalMinOrderBT_of_g03_orbit2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 3} : Finset (Fin 4)))
    (hZ2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → v 2 = true →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0)
    (hTP : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 3) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 3) ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 2) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 2)) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  by_cases h1 : w2MidPoly R 1 ≠ 0
  · exfalso
    have hP4 : rename Fin.succ (w2MidPoly R 1) ≠ 0 := fun h0 ↦
      h1 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    obtain ⟨x, hαx, _, hPx, hg0, hg3, hg_eq, _⟩ := pick_g03_point h hT _ hP4
    set m := midTriple x
    set α := eval m (allDegAlpha R)
    set x₀_star := -eval m (allDegGamma R) / α
    set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
    have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
      genericPoleTriple_of_alpha_ne_r1 R m hαx
    have hu0 : u 0 = 0 := by simp [u, hZ2 _ _ _ _ hgen (w2V 0) (by decide) (by decide)]
    have hu2 : u 2 = 0 := by simp [u, hZ2 _ _ _ _ hgen (w2V 2) (by decide) (by decide)]
    have hu4 : u 4 = 0 := by simp [u, hZ2 _ _ _ _ hgen (w2V 4) (by decide) (by decide)]
    have htp := hTP x₀_star (m 0) (m 1) (m 2) hgen
    have hp5 : pairV 0 1 = w2V 5 := by decide
    have hp3 : pairV 0 3 = w2V 3 := by decide
    have hp1 : pairV 1 3 = w2V 1 := by decide
    have hu5 : u 5 = 0 := by rw [hp5] at htp; simp [u, htp.1]
    have hu3 : u 3 = -u 1 := by
      rw [hp3, hp1] at htp; dsimp only [u]; rw [htp.2.2.1]; ring
    have hu1 : u 1 ≠ 0 := by
      have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid, eval_w2MidPoly_eq_layeredGradG h m hαx 1] at hPx
      exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
    obtain ⟨M, hM_lin, hM_mem, hM_det⟩ :=
      exists_linear_full_matrix_orbit2 hg0 hg3 hu0 hu1 hu2 hu3 hu4 hu5
    exact false_of_g03_full10_matrix h m hαx hg0 hg3 hg_eq M hM_lin hM_mem hM_det
  · push Not at h1
    refine two_le_globalMinOrderBT_of_w2MidPoly_zero h fun r ↦ ?_
    have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r1 h.hα
    have hvan_open (p : MvPolynomial (Fin 3) K)
        (hp : ∀ m : Fin 3 → K, eval m (allDegAlpha R) ≠ 0 → eval m p = 0) : p = 0 := by
      have hmul : allDegAlpha R * p = 0 := MvPolynomial.funext fun m ↦ by
        rw [map_zero, map_mul]
        by_cases hm : eval m (allDegAlpha R) = 0
        · rw [hm, zero_mul]
        · rw [hp m hm, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hαR
    have hp5 : pairV 0 1 = w2V 5 := by decide
    have hp3 : pairV 0 3 = w2V 3 := by decide
    have hp1 : pairV 1 3 = w2V 1 := by decide
    fin_cases r
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 0) (by decide) (by decide)
    · exact h1
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 2) (by decide) (by decide)
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      change layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 3) = 0
      have htp := hTP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp3, hp1] at htp
      rw [htp.2.2.1, ← eval_w2MidPoly_eq_layeredGradG h m hαm 1, h1, map_zero, neg_zero]
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      exact hZ2 _ _ _ _ (genericPoleTriple_of_alpha_ne_r1 R m hαm) (w2V 4) (by decide) (by decide)
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      have htp := hTP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp5] at htp; exact htp.1

/-- **Orbit 3 (`ZP ∩ TP`: `u = ![0, t, -t, -t, t, 0]`):** proves `2 ≤ globalMinOrderBT` unconditionally! -/
private theorem two_le_globalMinOrderBT_of_g03_orbit3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 3} : Finset (Fin 4)))
    (hZP : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 3) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 2) ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 3) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 2))
    (hTP : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 3) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 3) ∧
      layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 0 2) =
        -layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (pairV 1 2)) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r1 h.hΔ
  have hp5 : pairV 0 1 = w2V 5 := by decide
  have hp0 : pairV 2 3 = w2V 0 := by decide
  have hp3 : pairV 0 3 = w2V 3 := by decide
  have hp4 : pairV 0 2 = w2V 4 := by decide
  have hp1 : pairV 1 3 = w2V 1 := by decide
  have hp2 : pairV 1 2 = w2V 2 := by decide
  by_cases h1 : w2MidPoly R 1 ≠ 0
  · exfalso
    set d0 : ℕ := (allDegLayerGrad R (lagW3 0)).totalDegree
    set d3 : ℕ := (allDegLayerGrad R (lagW3 3)).totalDegree
    set diffPoly : MvPolynomial (Fin 4) K :=
      rename Fin.succ (allDegAlpha R) ^ d3 * clearedGradX R (lagW3 0) -
      rename Fin.succ (allDegAlpha R) ^ d0 * clearedGradX R (lagW3 3)
    by_cases hgd : diffPoly ≠ 0
    · -- Case 3a: `g₀ ≠ g₃` generically!
      have hP4 : rename Fin.succ (w2MidPoly R 1) * diffPoly ≠ 0 :=
        mul_ne_zero (fun h0 ↦ h1 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
          (h0.trans (map_zero _).symm))) hgd
      obtain ⟨x, hαx, _, hPx, hg0, hg3, hg_eq, hcg_f⟩ := pick_g03_point h hT _ hP4
      simp only [map_mul, mul_ne_zero_iff] at hPx
      set m := midTriple x
      set α := eval m (allDegAlpha R)
      set x₀_star := -eval m (allDegGamma R) / α
      set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
      have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
        genericPoleTriple_of_alpha_ne_r1 R m hαx
      have hzp := hZP x₀_star (m 0) (m 1) (m 2) hgen
      have htp := hTP x₀_star (m 0) (m 1) (m 2) hgen
      rw [hp5, hp0, hp3, hp4, hp1, hp2] at hzp htp
      have hu0 : u 0 = 0 := by simp [u, hzp.2.1]
      have hu1 : u 1 ≠ 0 := by
        have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
        have h1' := hPx.1; rw [eval_rename, hmid, eval_w2MidPoly_eq_layeredGradG h m hαx 1] at h1'
        exact div_ne_zero (neg_ne_zero.mpr h1') (pow_ne_zero 2 hαx)
      have hu2 : u 2 = -u 1 := by dsimp only [u]; rw [hzp.2.2.2]; ring
      have hu4 : u 4 = u 1 := by dsimp only [u]; rw [htp.2.2.2, hzp.2.2.2]
      have hne_g : (-eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 0) R)) / α) ≠
          (-eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 3) R)) / α) := by
        intro heq
        have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
        have hdiff_ev : eval x diffPoly = 0 := by
          have hc0 := hcg_f 0; have hc3 := hcg_f 3
          change eval x (clearedGradX R (lagW3 0)) = _ at hc0
          change eval x (clearedGradX R (lagW3 3)) = _ at hc3
          simp only [diffPoly, map_sub, map_mul, map_pow, eval_rename, hmid]
          rw [hc0, hc3]
          dsimp only
          have heq' : -eval (poleW0 (complementPoly Q) ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 0) (complementPoly Q))) / α =
              -eval (poleW0 (complementPoly Q) ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 3) (complementPoly Q))) / α := heq
          rw [heq']; dsimp only [α, d0, d3]; ring
        exact hPx.2 hdiff_ev
      obtain ⟨M, hM_lin, hM_mem, hM_det⟩ :=
        exists_linear_full_matrix_orbit3_ne hg0 hg3 hne_g hu0 hu1 hu2 hu4
      exact false_of_g03_full10_matrix h m hαx hg0 hg3 hg_eq M hM_lin hM_mem hM_det
    · -- Case 3b: `g₀ = g₃` identically!
      push Not at hgd
      have hP4 : rename Fin.succ (w2MidPoly R 1) ≠ 0 := fun h0 ↦
        h1 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
      obtain ⟨x, hαx, hAx, hPx, hg0, _, hg_eq, hcg_f⟩ := pick_g03_point h hT _ hP4
      set m := midTriple x
      set α := eval m (allDegAlpha R)
      set x₀_star := -eval m (allDegGamma R) / α
      set g₀ := -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 0) R)) / α
      set g₃ := -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 3) R)) / α
      have hg_same : g₃ = g₀ := by
        have hs0 : x 0 - x₀_star ≠ 0 := by
          intro h0
          have hx_eq : x = ![x₀_star + 0, m 0, m 1, m 2] := by
            funext k; fin_cases k
            · dsimp; linear_combination h0
            · rfl
            · rfl
            · rfl
          have hA0 := eval_allDegA_xShift0_r1 R m hαx 0
          dsimp only at hA0
          rw [← hx_eq, mul_zero] at hA0; exact hAx hA0
        have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
        have hev := congrArg (MvPolynomial.eval x) hgd
        have hc0 := hcg_f 0; have hc3 := hcg_f 3
        change eval x (clearedGradX R (lagW3 0)) = _ at hc0
        change eval x (clearedGradX R (lagW3 3)) = _ at hc3
        simp only [diffPoly, map_sub, map_mul, map_pow, eval_rename, hmid, map_zero] at hev
        rw [hc0, hc3] at hev
        have hmul : α ^ (d0 + d3 + 1) * (g₃ - g₀) * (x 0 - x₀_star) = 0 := by
          have hp1 : α ^ d3 * α ^ (d0 + 1) = α ^ (d0 + d3 + 1) := by rw [← pow_add]; congr 1; omega
          have hp2 : α ^ d0 * α ^ (d3 + 1) = α ^ (d0 + d3 + 1) := by rw [← pow_add, add_assoc]
          change α ^ d3 * (-(α ^ (d0 + 1) * g₀) * (x 0 - x₀_star)) -
              α ^ d0 * (-(α ^ (d3 + 1) * g₃) * (x 0 - x₀_star)) = 0 at hev
          linear_combination hev + (g₀ * (x 0 - x₀_star)) * hp1 - (g₃ * (x 0 - x₀_star)) * hp2
        exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs0)).resolve_left
          (pow_ne_zero _ hαx))
      have hg_eq' : (fun p ↦
          -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α) =
          g03 g₀ g₀ := by
        change (fun p ↦
          -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (lagW3 p) R)) / α) =
          g03 g₀ g₃ at hg_eq
        rwa [hg_same] at hg_eq
      set u : Fin 6 → K := fun r ↦ -layeredGradG R x₀_star (m 0) (m 1) (m 2) (w2V r) / α ^ 2
      set v : Fin 6 → K := fun r ↦ -eval (poleW0 R ![x₀_star, m 0, m 1, m 2]) (pderiv bot4V (pderiv (w2V r) R)) / α
      have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
      have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) :=
        genericPoleTriple_of_alpha_ne_r1 R m hαx
      have hzp := hZP x₀_star (m 0) (m 1) (m 2) hgen
      have htp := hTP x₀_star (m 0) (m 1) (m 2) hgen
      rw [hp5, hp0, hp3, hp4, hp1, hp2] at hzp htp
      have hu0 : u 0 = 0 := by simp [u, hzp.2.1]
      have hu1 : u 1 ≠ 0 := by
        have hmid : (x ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid, eval_w2MidPoly_eq_layeredGradG h m hαx 1] at hPx
        exact div_ne_zero (neg_ne_zero.mpr hPx) (pow_ne_zero 2 hαx)
      have hu2 : u 2 = -u 1 := by dsimp only [u]; rw [hzp.2.2.2]; ring
      have hu3 : u 3 = -u 1 := by dsimp only [u]; rw [htp.2.2.1]; ring
      have hu4 : u 4 = u 1 := by dsimp only [u]; rw [htp.2.2.2, hzp.2.2.2]
      have hu5 : u 5 = 0 := by simp [u, hzp.1]
      obtain ⟨htau, _⟩ := tauUp_layB_xShift0_w23 h m hαx
      have hW23_at (s : K) (hs : s ≠ 0) :
          eval ![x₀_star + s, m 0, m 1, m 2] (allDegA R) = α * s ∧
          ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
            tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
              ∑ r : Fin 6, (s⁻¹ • u + v) r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
              ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
        obtain ⟨hAs, hW⟩ := htau s hs
        exact ⟨hAs, fun η i q ↦ by rw [hW η i q, hg_eq']⟩
      have hkill_S04 (s : K) (hs : s ≠ 0) (M : Matrix (Fin 10) (Fin 10) K) (hdet : M.det ≠ 0)
          (hrows : ∀ j : Fin 10, embed10 (M j) ∈ kerImgClosure S04 R (layB (x₀_star + s) (m 0) (m 1) (m 2))) :
          False := by
        obtain ⟨hAs, hW23⟩ := hW23_at s hs
        have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
            ∀ u', u' ≠ top4V → tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i u' = w u' := by
          intro i hi w
          have hcases : i = 0 ∨ i = 4 := by
            simp only [S04, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
          rcases hcases with rfl | rfl
          · exact surj_of_faceInv R _ (s⁻¹ • u + v) (g03 g₀ g₀) hW23 (i := 0) hg0 w
          · exact surj_of_faceInv R _ (s⁻¹ • u + v) (g03 g₀ g₀) hW23 (i := 4) hg0 w
        have hall10 := e10_mem_of_det_ne_zero hdet hrows
        have hfull := kerImgClosure_full15_of_full10_04 R _ (s⁻¹ • u + v) (g03 g₀ g₀) hg0 hg0 hW23 hall10
        exact (h.hS2ZR.1.1 (x₀_star + s) (m 0) (m 1) (m 2) (by rw [hm']; exact hαx)
          (by rw [hAs]; exact mul_ne_zero hαx hs) S04 hSURJ).1 hfull
      -- Subcase 1: `v 5 ≠ v 0`!
      by_cases hv5 : v 5 ≠ v 0
      · obtain ⟨s, hs, hdet⟩ := exists_ne_zero_det_orbit3_eq_v5_ne hg0 hu0 hu1 hu2 hu5 hv5
        obtain ⟨_, hW23⟩ := hW23_at s hs
        exact hkill_S04 s hs _ hdet fun j ↦ by
          change embed10 (if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
            else seedS1 g₀ g₀ (s⁻¹ • u + v)) ∈ _
          split_ifs
          · exact T40_iter_mem_kerImgClosure R _ _ hg0 hW23 (seedS3_mem R _ _ hg0 hW23) _
          · exact seedS1_mem R _ _ hg0 hW23
      push Not at hv5
      -- Subcase 2: `v 4 ≠ v 1`!
      by_cases hv4 : v 4 ≠ v 1
      · obtain ⟨s, hs, hdet⟩ := exists_ne_zero_det_orbit3_eq_v4_ne hg0 hu0 hu1 hu2 hu4 hv4
        obtain ⟨_, hW23⟩ := hW23_at s hs
        exact hkill_S04 s hs _ hdet fun j ↦ by
          change embed10 (if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
            else seedS2 g₀ g₀ (s⁻¹ • u + v)) ∈ _
          split_ifs
          · exact T40_iter_mem_kerImgClosure R _ _ hg0 hW23 (seedS3_mem R _ _ hg0 hW23) _
          · exact seedS2_mem R _ _ hg0 hW23
      push Not at hv4
      -- Subcase 3: `v 3 ≠ -v 0 - v 1`!
      by_cases hv3 : v 3 ≠ -v 0 - v 1
      · obtain ⟨s, hs, hdet⟩ := exists_ne_zero_det_orbit3_eq_v3_ne hg0 hu0 hu1 hu2 hu3 hu4 hu5 hv5 hv3
        obtain ⟨_, hW23⟩ := hW23_at s hs
        exact hkill_S04 s hs _ hdet fun j ↦ by
          change embed10 (if j.1 < 9 then (T40 g₀ g₀)^[j.1] (seedS3 g₀ g₀ (s⁻¹ • u + v))
            else seedD1 g₀ g₀ (s⁻¹ • u + v)) ∈ _
          split_ifs
          · exact T40_iter_mem_kerImgClosure R _ _ hg0 hW23 (seedS3_mem R _ _ hg0 hW23) _
          · exact seedD1_mem R _ _ hg0 hg0 hW23
      push Not at hv3
      -- Subcase 4: `v 0 ≠ 0` (killed on `S014` via Case A `t₁ = 0` or Case B `t₁ = -v₀`!)
      by_cases hv0 : v 0 ≠ 0
      · by_cases hv1 : v 1 ≠ 0
        · -- Case A: pick `s = -u 1 / v 1 ≠ 0` so `a(s) = ![v 0, 0, t₂, -v 0, 0, v 0]`!
          set s : K := -u 1 / v 1
          have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu1) hv1
          obtain ⟨hAs, hW23⟩ := hW23_at s hs
          set t₂ : K := s⁻¹ * u 2 + v 2
          have ha_eq : s⁻¹ • u + v = ![v 0, 0, t₂, -v 0, 0, v 0] := by
            funext r; fin_cases r
            · simp [hu0]
            · change s⁻¹ * u 1 + v 1 = 0; dsimp only [s]; field_simp [hu1, hv1]; ring
            · simp [t₂]
            · change s⁻¹ * u 3 + v 3 = -v 0; rw [hu3, hv3]; dsimp only [s]; field_simp [hu1, hv1]; ring
            · change s⁻¹ * u 4 + v 4 = 0; rw [hu4, hv4]; dsimp only [s]; field_simp [hu1, hv1]; ring
            · simp [hu5, hv5]
          have hW23' : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
              tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
                ∑ r : Fin 6, (![v 0, 0, t₂, -v 0, 0, v 0] : Fin 6 → K) r *
                  η (Fin.insertNth (i.succAbove q) false (w2V r)) +
                ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
            intro η i q; rw [hW23 η i q, ha_eq]
          have hSURJ : ∀ i ∈ S014, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
              ∀ u', u' ≠ top4V → tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i u' = w u' := by
            intro i hi w
            have hcases : i = 0 ∨ i = 1 ∨ i = 4 := by
              simp only [S014, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
            rcases hcases with rfl | rfl | rfl
            · exact surj_of_faceInv R _ _ (g03 g₀ g₀) hW23' (i := 0) hg0 w
            · obtain ⟨η, hη⟩ := surj_tau1_of_g03_a0_ne R _ (![v 0, 0, t₂, -v 0, 0, v 0])
                (g₀ := g₀) (g₃ := g₀) hg0 hv0 hW23' (update w top4V 0) (by simp)
              exact ⟨η, fun u' hu' ↦ by rw [hη, update_of_ne hu']⟩
            · exact surj_of_faceInv R _ _ (g03 g₀ g₀) hW23' (i := 4) hg0 w
          exact (h.hS2ZR.1.1 (x₀_star + s) (m 0) (m 1) (m 2) (by rw [hm']; exact hαx)
            (by rw [hAs]; exact mul_ne_zero hαx hs) S014 hSURJ).1
            (kerImgClosure_full15_014_of_v0_ne_t1_zero R _ hg0 hv0 hW23')
        · -- Case B (`v 1 = 0`): pick `s = -u 1 / v 0 ≠ 0` so `a(s) = ![v 0, -v 0, t₂, 0, -v 0, v 0]`!
          push Not at hv1
          set s : K := -u 1 / v 0
          have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu1) hv0
          obtain ⟨hAs, hW23⟩ := hW23_at s hs
          set t₂ : K := s⁻¹ * u 2 + v 2
          have ha_eq : s⁻¹ • u + v = ![v 0, -v 0, t₂, 0, -v 0, v 0] := by
            funext r; fin_cases r
            · simp [hu0]
            · change s⁻¹ * u 1 + v 1 = -v 0; rw [hv1]; dsimp only [s]; field_simp [hu1, hv0]; ring
            · simp [t₂]
            · change s⁻¹ * u 3 + v 3 = 0; rw [hu3, hv3, hv1]; dsimp only [s]; field_simp [hu1, hv0]; ring
            · change s⁻¹ * u 4 + v 4 = -v 0; rw [hu4, hv4, hv1]; dsimp only [s]; field_simp [hu1, hv0]; ring
            · simp [hu5, hv5]
          have hW23' : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
              tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
                ∑ r : Fin 6, (![v 0, -v 0, t₂, 0, -v 0, v 0] : Fin 6 → K) r *
                  η (Fin.insertNth (i.succAbove q) false (w2V r)) +
                ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
            intro η i q; rw [hW23 η i q, ha_eq]
          have hSURJ : ∀ i ∈ S014, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
              ∀ u', u' ≠ top4V → tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i u' = w u' := by
            intro i hi w
            have hcases : i = 0 ∨ i = 1 ∨ i = 4 := by
              simp only [S014, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
            rcases hcases with rfl | rfl | rfl
            · exact surj_of_faceInv R _ _ (g03 g₀ g₀) hW23' (i := 0) hg0 w
            · obtain ⟨η, hη⟩ := surj_tau1_of_g03_a0_ne R _ (![v 0, -v 0, t₂, 0, -v 0, v 0])
                (g₀ := g₀) (g₃ := g₀) hg0 hv0 hW23' (update w top4V 0) (by simp)
              exact ⟨η, fun u' hu' ↦ by rw [hη, update_of_ne hu']⟩
            · exact surj_of_faceInv R _ _ (g03 g₀ g₀) hW23' (i := 4) hg0 w
          exact (h.hS2ZR.1.1 (x₀_star + s) (m 0) (m 1) (m 2) (by rw [hm']; exact hαx)
            (by rw [hAs]; exact mul_ne_zero hαx hs) S014 hSURJ).1
            (kerImgClosure_full15_014_of_v0_ne_t1_neg R _ hg0 hv0 hW23')
      -- Subcase 5: `v 0 = v 5 = 0, v 4 = v 1, v 3 = -v 1` ⇒ `E₁ * u1` multiaffinity kill!
      push Not at hv0
      -- Pick `s ≠ 0` such that `t₁(s) = s⁻¹ u 1 + v 1 ≠ 0` AND `t₂(s) = -s⁻¹ u 1 + v 2 ≠ 0`!
      let q : Polynomial K := Polynomial.X * (Polynomial.C (u 1) + Polynomial.C (v 1) * Polynomial.X) *
        (Polynomial.C (-u 1) + Polynomial.C (v 2) * Polynomial.X)
      have hq_ne : q ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
        · intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this; exact hu1 this
        · intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this; exact hu1 this
      obtain ⟨s, hs_eval⟩ : ∃ s : K, q.eval s ≠ 0 := by
        classical
        by_contra hall; push Not at hall
        have hfin : {s : K | q.eval s = 0}.Finite := by
          simpa [Polynomial.IsRoot] using q.roots.toFinset.finite_toSet.subset
            (fun s hs' ↦ by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]; exact hs')
        exact Set.infinite_univ (hfin.subset fun s _ ↦ hall s)
      simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        mul_ne_zero_iff] at hs_eval
      rcases hs_eval with ⟨⟨hs, ht1_mul⟩, ht2_mul⟩
      set t₁ : K := s⁻¹ * u 1 + v 1
      set t₂ : K := s⁻¹ * u 2 + v 2
      have ht1 : t₁ ≠ 0 := by
        intro h0; apply ht1_mul
        have h1 : s * t₁ = u 1 + v 1 * s := by dsimp only [t₁]; field_simp [hs]
        rw [h0, mul_zero] at h1; exact h1.symm
      have ht2 : t₂ ≠ 0 := by
        intro h0; apply ht2_mul
        have h1 : s * t₂ = -u 1 + v 2 * s := by dsimp only [t₂]; rw [hu2]; field_simp [hs]
        rw [h0, mul_zero] at h1; exact h1.symm
      obtain ⟨hAs, hW23⟩ := hW23_at s hs
      have ha_eq : s⁻¹ • u + v = ![0, t₁, t₂, -t₁, t₁, 0] := by
        funext r; fin_cases r
        · simp [hu0, hv0]
        · simp [t₁]
        · simp [t₂]
        · change s⁻¹ * u 3 + v 3 = -t₁; rw [hu3, hv3, hv0]; dsimp only [t₁]; ring
        · change s⁻¹ * u 4 + v 4 = t₁; rw [hu4, hv4]
        · simp [hu5, hv5, hv0]
      have hW23' : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp R (layB (x₀_star + s) (m 0) (m 1) (m 2)) η i (lagW3 q) =
            ∑ r : Fin 6, (![0, t₁, t₂, -t₁, t₁, 0] : Fin 6 → K) r *
              η (Fin.insertNth (i.succAbove q) false (w2V r)) +
            ∑ p : Fin 4, g03 g₀ g₀ p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
        intro η i q; rw [hW23 η i q, ha_eq]
      exact false_of_g03_orbit3_eq_a0_zero hCR hΔR h.hA1R h.hB1R
        (by rw [hm']; exact hαx) (by rw [hAs]; exact mul_ne_zero hαx hs) hg0 ht1 ht2 hW23'
  · push Not at h1
    refine two_le_globalMinOrderBT_of_w2MidPoly_zero h fun r ↦ ?_
    have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r1 h.hα
    have hvan_open (p : MvPolynomial (Fin 3) K)
        (hp : ∀ m : Fin 3 → K, eval m (allDegAlpha R) ≠ 0 → eval m p = 0) : p = 0 := by
      have hmul : allDegAlpha R * p = 0 := MvPolynomial.funext fun m ↦ by
        rw [map_zero, map_mul]
        by_cases hm : eval m (allDegAlpha R) = 0
        · rw [hm, zero_mul]
        · rw [hp m hm, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hαR
    fin_cases r
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      have hzp := hZP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp0] at hzp; exact hzp.2.1
    · exact h1
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      have hzp := hZP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp1, hp2] at hzp
      have g1 : layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 1) = 0 := by
        rw [← eval_w2MidPoly_eq_layeredGradG h m hαm 1, h1, map_zero]
      change layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 2) = 0
      linear_combination hzp.2.2.2 - g1
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      change layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 3) = 0
      have htp := hTP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp3, hp1] at htp
      rw [htp.2.2.1, ← eval_w2MidPoly_eq_layeredGradG h m hαm 1, h1, map_zero, neg_zero]
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      have hzp := hZP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      have htp := hTP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp3, hp4, hp1] at hzp htp
      have g1 : layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 1) = 0 := by
        rw [← eval_w2MidPoly_eq_layeredGradG h m hαm 1, h1, map_zero]
      change layeredGradG R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) (m 2) (w2V 4) = 0
      linear_combination hzp.2.2.1 - htp.2.2.1 + g1
    · refine hvan_open _ fun m hαm ↦ ?_
      dsimp only; rw [eval_w2MidPoly_eq_layeredGradG h m hαm]
      have hzp := hZP _ (m 0) (m 1) (m 2) (genericPoleTriple_of_alpha_ne_r1 R m hαm)
      rw [hp5] at hzp; exact hzp.1

private theorem weight_revVertex_r1 : ∀ u : Vertex 4, Cube.weight (revVertex u) = Cube.weight u := by
  decide

private theorem layeredGradG_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
    layeredGradG (revDirPoly P) x₀ x₁ x₂ x₃ v = layeredGradG P x₀ x₁ x₂ x₃ (revVertex v) := by
  have hprof (c : K) : topProfile x₀ x₁ x₂ (fun _ ↦ x₃) c ∘ revVertex =
      topProfile x₀ x₁ x₂ (fun _ ↦ x₃) c := by
    funext u; dsimp only [Function.comp_apply, topProfile]; rw [weight_revVertex_r1]
  have hrev_top : revVertex top4V = top4V := by decide
  have hrev_inv : Function.Involutive (revVertex : Vertex 4 → Vertex 4) := fun u ↦ by
    funext i; simp [revVertex]
  have hpderiv_rev (u : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
      pderiv u (rename revVertex F) = rename revVertex (pderiv (revVertex u) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, pderiv_mul, pderiv_X] at ih ⊢
      rw [ih]
      have hiff : revVertex w = u ↔ w = revVertex u := by
        constructor <;> intro h
        · rw [← h, hrev_inv]
        · rw [h, hrev_inv]
      by_cases hw : w = revVertex u
      · rw [hw, hrev_inv, Pi.single_eq_same, Pi.single_eq_same]; simp
      · have hne : revVertex w ≠ u := fun h ↦ hw (hiff.mp h)
        rw [Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hne,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hw]
        simp
  have hrev_pderiv_top : pderiv top4V (revDirPoly P) = revDirPoly (pderiv top4V P) := by
    unfold revDirPoly; rw [hpderiv_rev, hrev_top]
  have hev (u : Vertex 4) (F : MvPolynomial (Vertex 4) K) :
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv u (revDirPoly F)) =
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv (revVertex u) F) := by
    unfold revDirPoly; rw [hpderiv_rev, eval_rename, hprof]
  have hrev_bot : revVertex bot4V = bot4V := by decide
  unfold layeredGradG layeredGradA layeredGradB
  rw [hrev_pderiv_top]
  simp only [hev, revDirPoly, hpderiv_rev, hrev_bot, eval_rename, hprof]

/-- **Main Theorem (`Tg = {0, 3}` `r = 1` closure):**
inside `DoublePoleVanishData Q` with `W3SuppEq Q {0, 3}`, `2 ≤ globalMinOrderBT hCR` holds
unconditionally! -/
theorem two_le_globalMinOrderBT_of_g03_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q ({0, 3} : Finset (Fin 4))) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r1 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r1 h.hΔ
  have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  have hW0RR : wronskian0 (complementPoly R) = 0 := by rw [complementPoly_involutive]; exact h.hW0
  have hcg0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hcg3 : clearedGradX R (lagW3 3) ≠ 0 := (hT 3).mpr (by decide)
  have hslot0 := topSlotPropAt_zero_all_or_weight2_support hCR.multiAffine hcrossR hΔR hW0RR
  have hslot3 := topSlotPropAt_three_all_or_weight2_support hCR.multiAffine hcrossR hΔR hW0RR
  -- Kill both `TopSlotPropAt` alternatives via `clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha`!
  have h0' := hslot0.resolve_left fun hall ↦
    hcg0 (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha hCR.multiAffine hαR hΔR 0 hall)
  have h3' := hslot3.resolve_left fun hall ↦
    hcg3 (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha hCR.multiAffine hαR hΔR 3 hall)
  -- Helper for `revDirPoly` transfer of `2 ≤ globalMinOrderBT`!
  have hT_rev : W3SuppEq (revDirPoly Q) ({0, 3} : Finset (Fin 4)) := by
    have h1 := w3SuppEq_revDirPoly hT
    have heq : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3} := by decide
    rwa [heq] at h1
  have hrev_back :
      globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr
        (doublePoleVanishData_revDirPoly h).hQ)).1 = globalMinOrderBT hCR := by
    have hgm : ∀ (P₁ P₂ : MvPolynomial (Vertex 4) K) (h1 : AllDegCandidate P₁) (h2 : AllDegCandidate P₂),
        P₁ = P₂ → globalMinOrderBT h1 = globalMinOrderBT h2 := by
      rintro P _ h1 h2 rfl; rfl
    exact (hgm _ _ _ (allDegCandidate_revDirPoly hCR) (complementPoly_revDirPoly Q)).trans
      (globalMinOrderBT_revDirPoly hCR)
  -- Now walk the 4 × 4 intersection cleanly!
  rcases h0' with hZ0 | hZ2 | hZ3 | hZP
  · exact two_le_globalMinOrderBT_of_g03_star0 h hT hZ0
  · rcases h3' with hT3 | hT1 | hT0 | hTP
    · -- `star3` → `revDirPoly` → `star0`!
      rw [← hrev_back]
      refine two_le_globalMinOrderBT_of_g03_star0 (doublePoleVanishData_revDirPoly h) hT_rev ?_
      intro x₀ x₁ x₂ x₃ hgen v hv2 hv0
      rw [complementPoly_revDirPoly] at hgen ⊢
      rw [layeredGradG_revDirPoly]
      exact hT3 x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff R x₀ x₁ x₂).mp hgen) (revVertex v)
        (by rw [weight_revVertex_r1]; exact hv2) (by simp [revVertex, hv0])
    · -- `Z2 ∩ T1` ⇒ ONLY `w2V 3` survives, plus `∑ = 0` ⇒ ALL `G[W₂] = 0`!
      refine two_le_globalMinOrderBT_of_layeredGradG_w2_zero h fun x₀ x₁ x₂ x₃ hgen v hv2 ↦ ?_
      obtain ⟨r, rfl⟩ := (show ∀ w : Vertex 4, Cube.weight w = 2 → ∃ r : Fin 6, w = w2V r from by decide) v hv2
      fin_cases r
      · exact hZ2 _ _ _ _ hgen (w2V 0) (by decide) (by decide)
      · exact hT1 _ _ _ _ hgen (w2V 1) (by decide) (by decide)
      · exact hZ2 _ _ _ _ hgen (w2V 2) (by decide) (by decide)
      · obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀ x₁ x₂ hgen
        have hs := sum_w2V_layeredGradG_eq_zero hCR.multiAffine hΔR x₀ x₁ x₂ x₃ hA0_top hB0_top
        simp only [Fin.sum_univ_six] at hs
        have g0 := hZ2 x₀ x₁ x₂ x₃ hgen (w2V 0) (by decide) (by decide)
        have g1 := hT1 x₀ x₁ x₂ x₃ hgen (w2V 1) (by decide) (by decide)
        have g2 := hZ2 x₀ x₁ x₂ x₃ hgen (w2V 2) (by decide) (by decide)
        have g4 := hZ2 x₀ x₁ x₂ x₃ hgen (w2V 4) (by decide) (by decide)
        have g5 := hT1 x₀ x₁ x₂ x₃ hgen (w2V 5) (by decide) (by decide)
        change layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ (w2V 3) = 0
        linear_combination hs - g0 - g1 - g2 - g4 - g5
      · exact hZ2 _ _ _ _ hgen (w2V 4) (by decide) (by decide)
      · exact hT1 _ _ _ _ hgen (w2V 5) (by decide) (by decide)
    · exact two_le_globalMinOrderBT_of_g03_star0 h hT hT0
    · exact two_le_globalMinOrderBT_of_g03_orbit2 h hT hZ2 hTP
  · -- `Z3 = star3` → `revDirPoly` → `star0`!
    rw [← hrev_back]
    refine two_le_globalMinOrderBT_of_g03_star0 (doublePoleVanishData_revDirPoly h) hT_rev ?_
    intro x₀ x₁ x₂ x₃ hgen v hv2 hv0
    rw [complementPoly_revDirPoly] at hgen ⊢
    rw [layeredGradG_revDirPoly]
    exact hZ3 x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff R x₀ x₁ x₂).mp hgen) (revVertex v)
      (by rw [weight_revVertex_r1]; exact hv2) (by simp [revVertex, hv0])
  · rcases h3' with hT3 | hT1 | hT0 | hTP
    · rw [← hrev_back]
      refine two_le_globalMinOrderBT_of_g03_star0 (doublePoleVanishData_revDirPoly h) hT_rev ?_
      intro x₀ x₁ x₂ x₃ hgen v hv2 hv0
      rw [complementPoly_revDirPoly] at hgen ⊢
      rw [layeredGradG_revDirPoly]
      exact hT3 x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff R x₀ x₁ x₂).mp hgen) (revVertex v)
        (by rw [weight_revVertex_r1]; exact hv2) (by simp [revVertex, hv0])
    · -- `ZP ∩ T1` → `revDirPoly` → `Z2 ∩ TP` (Orbit 2!)
      rw [← hrev_back]
      refine two_le_globalMinOrderBT_of_g03_orbit2 (doublePoleVanishData_revDirPoly h) hT_rev ?_ ?_
      · intro x₀ x₁ x₂ x₃ hgen v hv2 hv2c
        rw [complementPoly_revDirPoly] at hgen ⊢
        rw [layeredGradG_revDirPoly]
        exact hT1 x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff R x₀ x₁ x₂).mp hgen) (revVertex v)
          (by rw [weight_revVertex_r1]; exact hv2) (by simp [revVertex, hv2c])
      · intro x₀ x₁ x₂ x₃ hgen
        rw [complementPoly_revDirPoly] at hgen ⊢
        have hzp := hZP x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff R x₀ x₁ x₂).mp hgen)
        simp only [layeredGradG_revDirPoly]
        have r01 : revVertex (pairV 0 1) = pairV 2 3 := by decide
        have r23 : revVertex (pairV 2 3) = pairV 0 1 := by decide
        have r03 : revVertex (pairV 0 3) = pairV 0 3 := by decide
        have r13 : revVertex (pairV 1 3) = pairV 0 2 := by decide
        have r02 : revVertex (pairV 0 2) = pairV 1 3 := by decide
        have r12 : revVertex (pairV 1 2) = pairV 1 2 := by decide
        rw [r01, r23, r03, r13, r02, r12]
        exact ⟨hzp.2.1, hzp.1, hzp.2.2.1, by linear_combination hzp.2.2.2⟩
    · exact two_le_globalMinOrderBT_of_g03_star0 h hT hT0
    · exact two_le_globalMinOrderBT_of_g03_orbit3 h hT hZP hTP

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
