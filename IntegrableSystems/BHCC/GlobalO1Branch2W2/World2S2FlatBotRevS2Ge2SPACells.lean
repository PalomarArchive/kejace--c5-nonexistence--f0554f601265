/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2ThmSPA
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3Cover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3` (`r ≥ 3`): Theorem SPA applied to cells

`thm_SPA_of_surj` (`World2S2FlatBotRevS2Ge2ThmSPA`) needs two surjective upper faces and a
singleton `poleC` class. This file derives these hypotheses from `DoublePoleVanishData Q` and
the `W₃`-gradient supports of `complementPoly Q` and of `Q`
(`docs/conjectures/o1-s2-dpv-spa-cell-closure.md`).

* `eval_splitProfX_pderiv_pderiv_bot4V_ne_zero`, `offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero`:
  a nonzero cleared gradient gives a nonzero off-pole gradient when `botTopDisc` vanishes to
  order two on the layer.
* `offPoleMap_surj_of_offPoleGrad_ne_zero`: face `k` is surjective when the off-pole gradients at
  `lagW3 (spaDualIdx k q)` are nonzero.
* `poleC_single_singV5`: the pole form of face `m` at the indicator of a weight-one vertex.
* `false_of_spa_end_face`: the general closure for an end face `e ∈ {0, 4}`.
* `false_of_w3SuppEq_123_r_ge_3_of_q3`, `false_of_w3SuppEq_03_r_ge_3_of_q3`,
  `false_of_w3SuppEq_03_r_ge_3_of_q0`, `false_of_w3SuppEq_01_r_ge_3_of_q0`: the cells `{1,2,3}`,
  `{0,3}` (no hypothesis on the `W₂` gradients) and `{0,1}` at `r ≥ 3`, when the `W₃` gradient
  of `Q` at `lagW3 3` (resp. `lagW3 0`) is nonzero.
* `false_of_spa_end_face_dual`, `false_of_w3_zero_r_ge_3_of_q01`, `false_of_w3_zero_r_ge_3_of_q03`:
  the dual form (`Q ↔ complementPoly Q`); it applies to every cell with `0 ∈ T_R`, for example
  `{0}` and `{0,2}`, when `{0,1} ⊆ T_Q` or `{0,3} ⊆ T_Q`.
* `dpvCell123_of_r_eq_2_of_q3_zero`, `dpvCell03A0_of_r_eq_2_of_q03_zero`,
  `dpvCell01_of_r_eq_2_of_q0_zero`: the three open cells in the shape used by
  `hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits`, reduced to their remaining parts.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. The degree-one part of a shifted polynomial -/

private theorem coeff_one_shiftEvalPoly_spc (base y : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    (shiftEvalPoly base y F).coeff 1 = ∑ v : Vertex 4, eval base (pderiv v F) * y v := by
  unfold shiftEvalPoly
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      show _ * (Polynomial.C (y v) * Polynomial.X) =
        (_ * Polynomial.C (y v)) * Polynomial.X by ring,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih]
    have hp0 : (aeval (fun w : Vertex 4 ↦ Polynomial.C (base w) + Polynomial.C (y w) * Polynomial.X) p).coeff 0 =
        eval base p := by
      have h := eval_shiftEvalPoly base y p 0
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      simpa [shiftEvalPoly] using h
    rw [hp0]
    have hsum_single :
        ∑ w : Vertex 4, (eval base p * (if v = w then (1 : K) else 0)) * y w =
          eval base p * y v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    rw [Finset.sum_mul, ← hsum_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_add, map_mul, map_mul, eval_X]
    by_cases hvw : v = w
    · subst hvw; simp [Pi.single_eq_same]; ring
    · simp [hvw]; ring

/-- The degree-one part of `F` shifted to `base` is the linear form `∑ v, (∂_v F)(base) y_v`. -/
theorem eval_homogPartBT_one_shiftPolyBT (base y : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    eval y (homogPartBT 1 (shiftPolyBT base F)) =
      ∑ v : Vertex 4, eval base (pderiv v F) * y v := by
  rw [← coeff_shiftEvalPoly, coeff_one_shiftEvalPoly_spc]

/-- If the degree-one part of `F` shifted to `base` vanishes, every first derivative of `F`
vanishes at `base`. -/
theorem eval_pderiv_eq_zero_of_homogPartBT_one_eq_zero {base : Vertex 4 → K}
    {F : MvPolynomial (Vertex 4) K} (h1 : homogPartBT 1 (shiftPolyBT base F) = 0)
    (v : Vertex 4) : eval base (pderiv v F) = 0 := by
  have h := eval_homogPartBT_one_shiftPolyBT base (Pi.single v 1) F
  rw [h1, map_zero, Finset.sum_eq_single v
    (fun w _ hw ↦ by rw [Pi.single_eq_of_ne hw, mul_zero])
    (fun hv ↦ absurd (Finset.mem_univ v) hv), Pi.single_eq_same, mul_one] at h
  exact h.symm

/-! ### 2. Cleared gradients and off-pole gradients -/

/-- A polynomial without `bot4V` and `top4V` takes the same value at the layered zero and at the
middle-layer profile. -/
theorem eval_splitProfX_eq_eval_midProf_of_degreeOf_eq_zero (P : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) {G : MvPolynomial (Vertex 4) K}
    (hb : G.degreeOf bot4V = 0) (ht : G.degreeOf top4V = 0) :
    eval (splitProfX P x) G = eval (midProf (midTriple x)) G := by
  have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
    (f := splitProfX P x)
    (g := update (splitProfX P x) bot4V (midProf (midTriple x) bot4V))
    (fun w hw ↦ by rw [update_of_ne hw])
  have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
    (f := update (splitProfX P x) bot4V (midProf (midTriple x) bot4V))
    (g := midProf (midTriple x))
    (fun w hw ↦ by
      by_cases hwb : w = bot4V
      · subst hwb; rw [update_self]
      · rw [update_of_ne hwb, splitProfX_eq_midProf_of_ne P x hwb hw])
  exact h1.trans h2

/-- The `v`-derivative of the grand identity `C₁₁ P = ∂_top P ∂_bot P + D` at the layered zero. -/
theorem alpha_mul_eval_splitProfX_pderiv {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (v : Vertex 4) :
    eval (midTriple x) (allDegAlpha P) * eval (splitProfX P x) (pderiv v P) =
      eval x (allDegA P) * eval (splitProfX P x) (pderiv v (pderiv bot4V P)) +
        eval (splitProfX P x) (pderiv v (botTopDisc P)) := by
  have h := congrArg (pderiv v) (botTop_grand_identity hMA)
  rw [map_add, Derivation.leibniz, Derivation.leibniz] at h
  have h2 := congrArg (eval (splitProfX P x)) h
  simp only [map_add, smul_eq_mul, map_mul] at h2
  rw [eval_splitProfX_eq_zero hMA hΔ hα, eval_pderiv_bot4V_splitProfX_eq_zero hMA hα,
    eval_botTopC11_splitProfX hMA, eval_pderiv_top4V_splitProfX hMA] at h2
  linear_combination h2

/-- The mixed derivative `∂_v ∂_bot P` at the layered zero is `-α` times the off-pole gradient. -/
theorem eval_splitProfX_pderiv_pderiv_bot4V {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    {v : Vertex 4} (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
    eval (splitProfX P x) (pderiv v (pderiv bot4V P)) =
      -(eval (midTriple x) (allDegAlpha P) * offPoleGrad P (midTriple x) v) := by
  have htop : splitProfX P x top4V = x4Val P x := by
    rw [congrFun (splitProfX_eq_weightFin5 P x) top4V, weightFin5_top4V]; rfl
  have h10 := botTopC10_deg_bot_top hMA
  have h11 := botTopC11_deg_bot_top hMA
  have hd (G : MvPolynomial (Vertex 4) K) (hb : G.degreeOf bot4V = 0)
      (ht : G.degreeOf top4V = 0) :
      eval (splitProfX P x) (pderiv v G) = eval (midProf (midTriple x)) (pderiv v G) :=
    eval_splitProfX_eq_eval_midProf_of_degreeOf_eq_zero P x
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V G).trans_eq hb))
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V G).trans_eq ht))
  rw [pderiv_bot4V_eq_botTop hMA, map_add, Derivation.leibniz, pderiv_X,
    Pi.single_eq_of_ne hvt.symm, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_add, map_mul,
    eval_X, htop, hd _ h10.1 h10.2, hd _ h11.1 h11.2]
  unfold offPoleGrad x4Val
  rw [ite_eq_right (not_or.mpr ⟨hvb, hvt⟩)]
  field_simp
  ring

/-- **Gradient link.** If `botTopDisc P` has no degree-one part on the layer and the cleared
gradient of `P` at `v` is nonzero at `x`, then `∂_v ∂_bot P` is nonzero at the layered zero. -/
theorem eval_splitProfX_pderiv_pderiv_bot4V_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {v : Vertex 4} (hg : eval x (clearedGradX P v) ≠ 0) :
    eval (splitProfX P x) (pderiv v (pderiv bot4V P)) ≠ 0 := by
  rw [eval_clearedGradX P v x hα] at hg
  have hgv : eval (splitProfX P x) (pderiv v P) ≠ 0 := right_ne_zero_of_mul hg
  have hbt := botTopDisc_deg_bot_top hMA
  have hD0 : eval (splitProfX P x) (pderiv v (botTopDisc P)) = 0 := by
    rw [eval_splitProfX_eq_eval_midProf_of_degreeOf_eq_zero P x
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq hbt.1))
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq hbt.2))]
    exact eval_pderiv_eq_zero_of_homogPartBT_one_eq_zero hV v
  have hL := alpha_mul_eval_splitProfX_pderiv hMA hΔ hα v
  rw [hD0, add_zero] at hL
  intro h0
  rw [h0, mul_zero] at hL
  exact mul_ne_zero hα hgv hL

/-- **Gradient link, off-pole form.** Under the same hypotheses, at a middle vertex `v` the
off-pole gradient is nonzero. -/
theorem offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {v : Vertex 4} (hvb : v ≠ bot4V) (hvt : v ≠ top4V)
    (hg : eval x (clearedGradX P v) ≠ 0) :
    offPoleGrad P (midTriple x) v ≠ 0 := by
  have h := eval_splitProfX_pderiv_pderiv_bot4V_ne_zero hMA hΔ hα hV hg
  rw [eval_splitProfX_pderiv_pderiv_bot4V hMA hα hvb hvt] at h
  exact right_ne_zero_of_mul (neg_ne_zero.mp h)

/-! ### 3. Surjectivity of an upper face from `W₃` gradients -/

/-- For a face `k` and `q : Fin 4`, the index `d` such that the lower face `k.succAbove q`
contains the vertex `Fin.insertNth k false (lagW3 q)` as its `lagW3 d`. -/
def spaDualIdx (k : Fin 5) (q : Fin 4) : Fin 4 :=
  if h : (q : ℕ) < (k : ℕ) then ⟨(k : ℕ) - 1, by omega⟩ else ⟨(k : ℕ), by omega⟩

private theorem insertNth_false_eq_private_iff_spc :
    ∀ (k : Fin 5) (q q' : Fin 4) (w : Vertex 4),
      ((Fin.insertNth (k.succAbove q) false w : Vertex 5) = Fin.insertNth k false (lagW3 q') ↔
        q' = q ∧ w = lagW3 (spaDualIdx k q)) := by
  decide

private theorem lagW3_ne_bot_top_spc : ∀ q : Fin 4, ¬ (lagW3 q = bot4V ∨ lagW3 q = top4V) := by
  decide

theorem offPoleMap_add (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (k : Fin 5)
    (u₁ u₂ : Vertex 5 → K) (v : Vertex 4) :
    offPoleMap R m₀ k (u₁ + u₂) v = offPoleMap R m₀ k u₁ v + offPoleMap R m₀ k u₂ v := by
  unfold offPoleMap
  split_ifs
  · rfl
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    unfold lowVec
    split_ifs
    · ring
    · rw [Pi.add_apply]; ring
  · rw [add_zero]

/-- **Surjective face.** If the off-pole gradients of `R` at `lagW3 (spaDualIdx k q)` are nonzero
for all `q`, the off-pole tangent map of the upper face `k` is onto the non-top coordinates. -/
theorem offPoleMap_surj_of_offPoleGrad_ne_zero (R : MvPolynomial (Vertex 4) K)
    (m₀ : Fin 3 → K) (k : Fin 5)
    (hg : ∀ q : Fin 4, offPoleGrad R m₀ (lagW3 (spaDualIdx k q)) ≠ 0) :
    ∀ y : Vertex 4 → K, ∃ u : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → offPoleMap R m₀ k u v = y v := by
  classical
  intro y
  let u₁ : Vertex 5 → K := fun M ↦ if M k = true then y (Fin.removeNth k M) else 0
  let t : Fin 4 → K := fun q ↦
    (y (lagW3 q) - offPoleMap R m₀ k u₁ (lagW3 q)) / offPoleGrad R m₀ (lagW3 (spaDualIdx k q))
  let u₂ : Vertex 5 → K := fun M ↦
    ∑ q : Fin 4, if M = Fin.insertNth k false (lagW3 q) then t q else 0
  refine ⟨u₁ + u₂, fun v hv ↦ ?_⟩
  rw [offPoleMap_add]
  by_cases hw : Cube.weight v < 3
  · have h1 : offPoleMap R m₀ k u₁ v = y v := by
      unfold offPoleMap
      rw [ite_eq_left hw]
      change (if (Fin.insertNth k true v : Vertex 5) k = true then
        y (Fin.removeNth k (Fin.insertNth k true v : Vertex 5)) else 0) = y v
      rw [Fin.insertNth_apply_same, ite_eq_left rfl, Fin.removeNth_insertNth]
    have h2 : offPoleMap R m₀ k u₂ v = 0 := by
      unfold offPoleMap
      rw [ite_eq_left hw]
      refine Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun heq ↦ ?_
      have hk := congrFun heq k
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same] at hk
      exact Bool.noConfusion hk
    rw [h1, h2, add_zero]
  · have hle := Cube.CountingCompletion.weight_le v
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦
      hv ((by decide : ∀ w : Vertex 4, Cube.weight w = 4 → w = top4V) v h4)
    have hw3 : Cube.weight v = 3 := by omega
    obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := ⟨lagW3Idx v, (lagW3_lagW3Idx hw3).symm⟩
    have h2 : offPoleMap R m₀ k u₂ (lagW3 q) =
        offPoleGrad R m₀ (lagW3 (spaDualIdx k q)) * t q := by
      unfold offPoleMap
      rw [ite_eq_right hw, ite_eq_left hw3, lagW3Idx_lagW3,
        Finset.sum_eq_single (lagW3 (spaDualIdx k q))]
      · congr 1
        unfold lowVec
        rw [ite_eq_right (lagW3_ne_bot_top_spc _)]
        change (∑ q' : Fin 4,
          if (Fin.insertNth (k.succAbove q) false (lagW3 (spaDualIdx k q)) : Vertex 5) =
            Fin.insertNth k false (lagW3 q') then t q' else 0) = t q
        rw [Finset.sum_eq_single q
          (fun q' _ hq' ↦ ite_eq_right fun heq ↦
            hq' ((insertNth_false_eq_private_iff_spc k q q' _).mp heq).1)
          (fun hq ↦ absurd (Finset.mem_univ q) hq),
          ite_eq_left ((insertNth_false_eq_private_iff_spc k q q _).mpr ⟨rfl, rfl⟩)]
      · intro w _ hw'
        have h0 : lowVec (k.succAbove q) u₂ w = 0 := by
          unfold lowVec
          split_ifs
          · rfl
          · exact Finset.sum_eq_zero fun q' _ ↦ ite_eq_right fun heq ↦
              hw' ((insertNth_false_eq_private_iff_spc k q q' w).mp heq).2
        rw [h0, mul_zero]
      · intro hq; exact absurd (Finset.mem_univ _) hq
    rw [h2]
    have hne := hg q
    change offPoleMap R m₀ k u₁ (lagW3 q) + offPoleGrad R m₀ (lagW3 (spaDualIdx k q)) *
      ((y (lagW3 q) - offPoleMap R m₀ k u₁ (lagW3 q)) /
        offPoleGrad R m₀ (lagW3 (spaDualIdx k q))) = y (lagW3 q)
    field_simp
    ring

/-! ### 4. The pole form at the indicator of a weight-one vertex -/

/-- If `Fin.insertNth m false v = singV5 e` exactly when `m ≠ e` and `v = singV p`, the pole form
of the lower face `m` at the indicator of `singV5 e` is `0` for `m = e` and a fixed value for
`m ≠ e`. -/
theorem poleC_single_singV5 (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K)
    {e : Fin 5} {p : Fin 4}
    (hE : ∀ (m : Fin 5) (v : Vertex 4),
      (Fin.insertNth m false v : Vertex 5) = singV5 e ↔ m ≠ e ∧ v = singV p)
    (m : Fin 5) :
    poleC R m₀ m (Pi.single (singV5 e) 1) =
      if m = e then 0 else
        -(eval m₀ (allDegAlpha R))⁻¹ *
          eval (midProf m₀) (pderiv (singV p)
            (botTopC01 R + C (-eval m₀ (allDegGamma R) / eval m₀ (allDegAlpha R)) *
              botTopC11 R)) := by
  classical
  unfold poleC poleForm
  simp only []
  rw [map_mul, eval_C, eval_homogPartBT_one_shiftPolyBT]
  have hlow (v : Vertex 4) : lowVec m (Pi.single (singV5 e) (1 : K)) v =
      if m ≠ e ∧ v = singV p then 1 else 0 := by
    unfold lowVec
    by_cases hbt : v = bot4V ∨ v = top4V
    · rw [ite_eq_left hbt, ite_eq_right]
      rintro ⟨-, rfl⟩
      exact (by decide : ∀ p : Fin 4, ¬ (singV p = bot4V ∨ singV p = top4V)) p hbt
    · rw [ite_eq_right hbt, Pi.single_apply]
      exact if_congr (hE m v) rfl rfl
  simp only [hlow]
  by_cases hme : m = e
  · rw [ite_eq_left hme]
    rw [Finset.sum_eq_zero fun v _ ↦ by rw [ite_eq_right (fun h ↦ h.1 hme), mul_zero], mul_zero]
  · rw [ite_eq_right hme, Finset.sum_eq_single (singV p)
      (fun v _ hv ↦ by rw [ite_eq_right (fun h ↦ hv h.2), mul_zero])
      (fun hv ↦ absurd (Finset.mem_univ _) hv), ite_eq_left ⟨hme, rfl⟩, mul_one]

/-! ### 5. Transport of the pole coefficient to `Q` -/

private theorem weightFin5_vertexComplement_spc :
    ∀ w : Vertex 4, weightFin5 (vertexComplement w) = Fin.rev (weightFin5 w) := by
  decide

private theorem midProf_vertexComplement_spc (m₀ : Fin 3 → K) (w : Vertex 4) :
    midProf m₀ (vertexComplement w) = midProf (m₀ ∘ Fin.rev) w := by
  unfold midProf
  rw [weightFin5_vertexComplement_spc]
  generalize weightFin5 w = k
  fin_cases k <;> rfl

/-- The coefficient of the pole form of `complementPoly Q` at `singV p` is the mixed derivative
`∂_{lagW3 p} ∂_bot Q` at the layered zero of `Q` over the reversed middle triple. -/
theorem eval_midProf_pderiv_singV_poleNum_complementPoly {Q : MvPolynomial (Vertex 4) K}
    (hMAQ : IsMultiAffine Q) (p : Fin 4) (m₀ : Fin 3 → K) {x' : Fin 4 → K}
    (hmid : midTriple x' = m₀ ∘ Fin.rev) :
    eval (midProf m₀) (pderiv (singV p)
      (botTopC01 (complementPoly Q) +
        C (-eval m₀ (allDegGamma (complementPoly Q)) / eval m₀ (allDegAlpha (complementPoly Q))) *
          botTopC11 (complementPoly Q))) =
      eval (splitProfX Q x') (pderiv (lagW3 p) (pderiv bot4V Q)) := by
  have hMAR : IsMultiAffine (complementPoly Q) := isMultiAffine_complementPoly hMAQ
  set x₀ : K := -eval m₀ (allDegGamma (complementPoly Q)) /
    eval m₀ (allDegAlpha (complementPoly Q)) with hx₀
  set Z : Vertex 4 → K := update (midProf m₀) bot4V x₀ with hZ
  have h01 := botTopC01_deg_bot_top hMAR
  have h11 := botTopC11_deg_bot_top hMAR
  have hZmid (G : MvPolynomial (Vertex 4) K) (hb : G.degreeOf bot4V = 0) :
      eval Z (pderiv (singV p) G) = eval (midProf m₀) (pderiv (singV p) G) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (singV p) bot4V G).trans_eq hb))
      (fun w hw ↦ by rw [hZ, update_of_ne hw])
  have hsb : (bot4V : Vertex 4) ≠ singV p := (by decide : ∀ p : Fin 4, bot4V ≠ singV p) p
  -- Step a: the left side is `∂_{singV p} ∂_top R` at `Z`.
  have hZb : Z bot4V = x₀ := by rw [hZ, update_self]
  have hL : pderiv (singV p)
      (botTopC01 (complementPoly Q) + C x₀ * botTopC11 (complementPoly Q)) =
      pderiv (singV p) (botTopC01 (complementPoly Q)) +
        C x₀ * pderiv (singV p) (botTopC11 (complementPoly Q)) := by
    rw [map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have hR : pderiv (singV p)
      (botTopC01 (complementPoly Q) + X bot4V * botTopC11 (complementPoly Q)) =
      pderiv (singV p) (botTopC01 (complementPoly Q)) +
        X bot4V * pderiv (singV p) (botTopC11 (complementPoly Q)) := by
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hsb, smul_zero, add_zero,
      smul_eq_mul]
  have ha : eval (midProf m₀) (pderiv (singV p)
      (botTopC01 (complementPoly Q) + C x₀ * botTopC11 (complementPoly Q))) =
      eval Z (pderiv (singV p) (pderiv top4V (complementPoly Q))) := by
    rw [pderiv_top4V_eq_botTop hMAR, hL, hR]
    simp only [map_add, map_mul, eval_C, eval_X]
    rw [hZmid _ h01.1, hZmid _ h11.1, hZb]
  -- Step b: transport through `complementPoly`.
  have hb : pderiv (singV p) (pderiv top4V (complementPoly Q)) =
      complementPoly (pderiv (lagW3 p) (pderiv bot4V Q)) := by
    rw [pderiv_complementPoly, pderiv_complementPoly,
      (by decide : vertexComplement top4V = bot4V),
      (by decide : ∀ p : Fin 4, vertexComplement (singV p) = lagW3 p) p]
  rw [ha, hb, eval_complementPoly]
  -- Step d: compare the two profiles off `bot4V`.
  have hdeg : (pderiv (lagW3 p) (pderiv bot4V Q)).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (lagW3 p) bot4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMAQ bot4V)))
  refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦ ?_
  by_cases hwt : w = top4V
  · subst hwt
    have htop : splitProfX Q x' top4V = x4Val Q x' := by
      rw [congrFun (splitProfX_eq_weightFin5 Q x') top4V, weightFin5_top4V]; rfl
    rw [htop, (by decide : vertexComplement top4V = bot4V), hZ, update_self, hx₀]
    unfold x4Val
    rw [hmid, allDegGamma_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename]
  · have hcb : vertexComplement w ≠ bot4V := fun hc ↦ hwt
      ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) w hc)
    rw [hZ, update_of_ne hcb, splitProfX_eq_midProf_of_ne Q x' hw hwt, hmid,
      midProf_vertexComplement_spc]

/-! ### 6. The closure for an end face -/

private theorem allDegAlpha_rev_ne_spc {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_spc {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

/-- **Theorem SPA on an end face (`r ≥ 3`).** Let `e` be an end face (`e = 4`, `p = 3`, or
`e = 0`, `p = 0`; this is the content of `hE` and `hd`) and `j` another face. If the `W₃`
gradients of `complementPoly Q` are nonzero at `lagW3 p` and at `lagW3 (spaDualIdx j q)` for all
`q`, and the `W₃` gradient of `Q` at `lagW3 p` is nonzero, then `DoublePoleVanishData Q` with
`3 ≤ globalMinOrderBT` is impossible. -/
theorem false_of_spa_end_face [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {e j : Fin 5} {p q₀ : Fin 4}
    (hE : ∀ (m : Fin 5) (v : Vertex 4),
      (Fin.insertNth m false v : Vertex 5) = singV5 e ↔ m ≠ e ∧ v = singV p)
    (hd : ∀ q : Fin 4, spaDualIdx e q = p)
    (hej : j.succAbove q₀ = e)
    (hgRp : clearedGradX (complementPoly Q) (lagW3 p) ≠ 0)
    (hgRj : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgQp : clearedGradX Q (lagW3 p) ≠ 0) : False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate (complementPoly Q) := dpvCandR h
  have hMAQ : IsMultiAffine Q := hCQ.multiAffine
  have hMAR : IsMultiAffine (complementPoly Q) := hCR.multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_spc h.hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_spc h.hΔ
  have hrQ : globalMinOrderBT hCQ = globalMinOrderBT hCR :=
    (globalMinOrderBT_complementPoly hCQ hCR).symm
  have hr3' : 3 ≤ globalMinOrderBT hCR := hr3
  obtain ⟨P_open, hP_open_ne, hDr_ne_of⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  -- A common generic point.
  let ρ : Fin 4 → Fin 4 := ![0, 3, 2, 1]
  have hρ : Function.Injective ρ := by decide
  have hren_ne {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_all : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha (complementPoly Q)) * rename Fin.succ P_open *
      clearedGradX (complementPoly Q) (lagW3 p) *
      (∏ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q))) *
      rename ρ (clearedGradX Q (lagW3 p))
  have hP_all_ne : P_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hren_ne hαR) (hren_ne hP_open_ne)) hgRp)
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hgRj q))
      (fun h0 ↦ hgQp (MvPolynomial.rename_injective ρ hρ (h0.trans (map_zero _).symm)))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_all_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_all, map_mul, map_prod, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hαx, hP_m⟩, hgx_p⟩, hgx_j⟩, hgx_Q⟩ := hx
  have hmid' : midTriple (x ∘ ρ) = midTriple x ∘ Fin.rev := by
    funext i; fin_cases i <;> rfl
  have hαQ' : eval (midTriple (x ∘ ρ)) (allDegAlpha Q) ≠ 0 := by
    have h1 := congrArg (eval (midTriple x)) (allDegAlpha_complementPoly Q)
    rw [eval_rename] at h1
    rw [hmid', ← h1]; exact hαx
  have hV_R : homogPartBT 1
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q))) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hCR (by omega) _
  have hV_Q : homogPartBT 1 (shiftPolyBT (midProf (midTriple (x ∘ ρ))) (botTopDisc Q)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hCQ (by omega) _
  -- Off-pole gradients of `R` at the `W₃` vertices.
  have hog (q : Fin 4) (hg : eval x (clearedGradX (complementPoly Q) (lagW3 q)) ≠ 0) :
      offPoleGrad (complementPoly Q) (midTriple x) (lagW3 q) ≠ 0 :=
    offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero hMAR hΔR hαx hV_R
      (fun hb ↦ lagW3_ne_bot_top_spc q (Or.inl hb)) (fun ht ↦ lagW3_ne_bot_top_spc q (Or.inr ht)) hg
  have hsurj_e := offPoleMap_surj_of_offPoleGrad_ne_zero (complementPoly Q) (midTriple x) e
    (fun q ↦ by rw [hd q]; exact hog p hgx_p)
  have hsurj_j := offPoleMap_surj_of_offPoleGrad_ne_zero (complementPoly Q) (midTriple x) j
    (fun q ↦ hog _ (Finset.prod_ne_zero_iff.mp hgx_j q (Finset.mem_univ q)))
  -- The pole coefficient at `singV p`.
  have hc' : eval (splitProfX Q (x ∘ ρ)) (pderiv (lagW3 p) (pderiv bot4V Q)) ≠ 0 :=
    eval_splitProfX_pderiv_pderiv_bot4V_ne_zero hMAQ h.hΔ hαQ' hV_Q hgx_Q
  have hsep : ∀ m : Fin 5, m ≠ j.succAbove q₀ →
      ∃ u : Vertex 5 → K, poleC (complementPoly Q) (midTriple x) m u ≠
        poleC (complementPoly Q) (midTriple x) (j.succAbove q₀) u := by
    intro m hm
    rw [hej] at hm ⊢
    refine ⟨Pi.single (singV5 e) 1, ?_⟩
    rw [poleC_single_singV5 (complementPoly Q) (midTriple x) hE m,
      poleC_single_singV5 (complementPoly Q) (midTriple x) hE e, ite_eq_right hm, ite_eq_left rfl,
      eval_midProf_pderiv_singV_poleNum_complementPoly hMAQ p (midTriple x) hmid']
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hαx)) hc'
  exact thm_SPA_of_surj hMAR hCR.consistent hCR.irreducible hCR.fullSupport hΔR hαx hr3'
    (fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hk _) (hDr_ne_of _ hP_m) j q₀ hsep
    (hej ▸ hsurj_e) hsurj_j

theorem insertNth_false_eq_singV5_four_spc :
    ∀ (m : Fin 5) (v : Vertex 4),
      (Fin.insertNth m false v : Vertex 5) = singV5 4 ↔ m ≠ 4 ∧ v = singV 3 := by
  decide

theorem insertNth_false_eq_singV5_zero_spc :
    ∀ (m : Fin 5) (v : Vertex 4),
      (Fin.insertNth m false v : Vertex 5) = singV5 0 ↔ m ≠ 0 ∧ v = singV 0 := by
  decide

/-- **Face `4` (`r ≥ 3`).** With `gR q := clearedGradX (complementPoly Q) (lagW3 q)`: if
`gR 3 ≠ 0`, `gR (spaDualIdx j q) ≠ 0` for all `q` for some face `j ≠ 4`, and
`clearedGradX Q (lagW3 3) ≠ 0`, then `False`. -/
theorem false_of_spa_face_four [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) {j : Fin 5} (hj : j ≠ 4)
    (hgR3 : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0)
    (hgRj : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgQ3 : clearedGradX Q (lagW3 3) ≠ 0) : False :=
  false_of_spa_end_face h hr3 (e := 4) (p := 3) (q₀ := 3) insertNth_false_eq_singV5_four_spc
    (by decide) ((by decide : ∀ j : Fin 5, j ≠ 4 → j.succAbove (3 : Fin 4) = 4) j hj)
    hgR3 hgRj hgQ3

/-- **Face `0` (`r ≥ 3`).** If `gR 0 ≠ 0`, `gR (spaDualIdx j q) ≠ 0` for all `q` for some face
`j ≠ 0`, and `clearedGradX Q (lagW3 0) ≠ 0`, then `False`. -/
theorem false_of_spa_face_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) {j : Fin 5} (hj : j ≠ 0)
    (hgR0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hgRj : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgQ0 : clearedGradX Q (lagW3 0) ≠ 0) : False :=
  false_of_spa_end_face h hr3 (e := 0) (p := 0) (q₀ := 0) insertNth_false_eq_singV5_zero_spc
    (by decide) ((by decide : ∀ j : Fin 5, j ≠ 0 → j.succAbove (0 : Fin 4) = 0) j hj)
    hgR0 hgRj hgQ0

/-- **Dual form** (`Q ↔ complementPoly Q`): the same closure with the roles of the two gradient
supports exchanged. -/
theorem false_of_spa_end_face_dual [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {e j : Fin 5} {p q₀ : Fin 4}
    (hE : ∀ (m : Fin 5) (v : Vertex 4),
      (Fin.insertNth m false v : Vertex 5) = singV5 e ↔ m ≠ e ∧ v = singV p)
    (hd : ∀ q : Fin 4, spaDualIdx e q = p)
    (hej : j.succAbove q₀ = e)
    (hgQp : clearedGradX Q (lagW3 p) ≠ 0)
    (hgQj : ∀ q : Fin 4, clearedGradX Q (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgRp : clearedGradX (complementPoly Q) (lagW3 p) ≠ 0) : False := by
  have h' : DoublePoleVanishData (complementPoly Q) := doublePoleVanishData_complementPoly h
  have hr3' : 3 ≤ globalMinOrderBT (dpvCandR h') := by
    rw [globalMinOrderBT_complementPoly (dpvCandR h) (dpvCandR h')]; exact hr3
  refine false_of_spa_end_face h' hr3' hE hd hej ?_ (fun q ↦ ?_) hgRp
  · rw [complementPoly_involutive]; exact hgQp
  · rw [complementPoly_involutive]; exact hgQj q

/-- **Face `0`, dual form (`r ≥ 3`).** If `clearedGradX (complementPoly Q) (lagW3 0) ≠ 0`, and the
`W₃` gradients of `Q` are nonzero at `lagW3 0` and at `lagW3 (spaDualIdx j q)` for all `q` for
some face `j ≠ 0`, then `False`. -/
theorem false_of_spa_face_zero_dual [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) {j : Fin 5} (hj : j ≠ 0)
    (hgQ0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hgQj : ∀ q : Fin 4, clearedGradX Q (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgR0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0) : False :=
  false_of_spa_end_face_dual h hr3 (e := 0) (p := 0) (q₀ := 0) insertNth_false_eq_singV5_zero_spc
    (by decide) ((by decide : ∀ j : Fin 5, j ≠ 0 → j.succAbove (0 : Fin 4) = 0) j hj)
    hgQ0 hgQj hgR0

/-- **Face `4`, dual form (`r ≥ 3`).** -/
theorem false_of_spa_face_four_dual [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) {j : Fin 5} (hj : j ≠ 4)
    (hgQ3 : clearedGradX Q (lagW3 3) ≠ 0)
    (hgQj : ∀ q : Fin 4, clearedGradX Q (lagW3 (spaDualIdx j q)) ≠ 0)
    (hgR3 : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0) : False :=
  false_of_spa_end_face_dual h hr3 (e := 4) (p := 3) (q₀ := 3) insertNth_false_eq_singV5_four_spc
    (by decide) ((by decide : ∀ j : Fin 5, j ≠ 4 → j.succAbove (3 : Fin 4) = 4) j hj)
    hgQ3 hgQj hgR3

/-! ### 7. Cells -/

/-- **Cell `{1,2,3}`, `r ≥ 3`, `3 ∈ T_Q`.** -/
theorem false_of_w3SuppEq_123_r_ge_3_of_q3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hq3 : clearedGradX Q (lagW3 3) ≠ 0) : False :=
  false_of_spa_face_four h hr3 (j := 3) (by decide) ((hT 3).mpr (by decide))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 3 q ∈ ({1, 2, 3} : Finset (Fin 4))) q)) hq3

/-- **Cell `{0,3}`, `r ≥ 3`, `3 ∈ T_Q`** (no hypothesis on the `W₂` gradients). -/
theorem false_of_w3SuppEq_03_r_ge_3_of_q3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hq3 : clearedGradX Q (lagW3 3) ≠ 0) : False :=
  false_of_spa_face_four h hr3 (j := 0) (by decide) ((hT 3).mpr (by decide))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 0 q ∈ ({0, 3} : Finset (Fin 4))) q)) hq3

/-- **Cell `{0,3}`, `r ≥ 3`, `0 ∈ T_Q`** (no hypothesis on the `W₂` gradients). -/
theorem false_of_w3SuppEq_03_r_ge_3_of_q0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hq0 : clearedGradX Q (lagW3 0) ≠ 0) : False :=
  false_of_spa_face_zero h hr3 (j := 4) (by decide) ((hT 0).mpr (by decide))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 4 q ∈ ({0, 3} : Finset (Fin 4))) q)) hq0

/-- **Cell `{0,1}`, `r ≥ 3`, `0 ∈ T_Q`.** -/
theorem false_of_w3SuppEq_01_r_ge_3_of_q0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 1}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hq0 : clearedGradX Q (lagW3 0) ≠ 0) : False :=
  false_of_spa_face_zero h hr3 (j := 1) (by decide) ((hT 0).mpr (by decide))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 1 q ∈ ({0, 1} : Finset (Fin 4))) q)) hq0

/-- **Cells with `0 ∈ T_R` (in particular `{0}` and `{0,2}`), `r ≥ 3`, `{0,1} ⊆ T_Q`.** -/
theorem false_of_w3_zero_r_ge_3_of_q01 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hgR0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hq0 : clearedGradX Q (lagW3 0) ≠ 0) (hq1 : clearedGradX Q (lagW3 1) ≠ 0) : False :=
  false_of_spa_face_zero_dual h hr3 (j := 1) (by decide) hq0
    (fun q ↦ by
      rcases (by decide : ∀ q : Fin 4, spaDualIdx 1 q = 0 ∨ spaDualIdx 1 q = 1) q with hq | hq
      · rw [hq]; exact hq0
      · rw [hq]; exact hq1) hgR0

/-- **Cells with `0 ∈ T_R` (in particular `{0}` and `{0,2}`), `r ≥ 3`, `{0,3} ⊆ T_Q`.** -/
theorem false_of_w3_zero_r_ge_3_of_q03 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (hgR0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hq0 : clearedGradX Q (lagW3 0) ≠ 0) (hq3 : clearedGradX Q (lagW3 3) ≠ 0) : False :=
  false_of_spa_face_zero_dual h hr3 (j := 4) (by decide) hq0
    (fun q ↦ by rw [(by decide : ∀ q : Fin 4, spaDualIdx 4 q = 3) q]; exact hq3) hgR0

/-- **The open cell `{1,2,3}` (`O1DPVCell123`) reduced.** It follows from its `r = 2` part and
its `r ≥ 3` part with `clearedGradX Q (lagW3 3) = 0`. -/
theorem dpvCell123_of_r_eq_2_of_q3_zero [IsAlgClosed K] [CharZero K]
    (hr2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → globalMinOrderBT (dpvCandR h) = 2 → False)
    (hq3 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        clearedGradX Q (lagW3 3) = 0 → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False := by
  intro Q h hT hr
  rcases (show globalMinOrderBT (dpvCandR h) = 2 ∨ 3 ≤ globalMinOrderBT (dpvCandR h) by omega)
    with h2 | h3
  · exact hr2 Q h hT h2
  · by_cases hq : clearedGradX Q (lagW3 3) = 0
    · exact hq3 Q h hT h3 hq
    · exact false_of_w3SuppEq_123_r_ge_3_of_q3 h hT h3 hq

/-- **The open cell `{0,3}`, `a = 0` (`O1DPVCell03A0`) reduced.** It follows from its `r = 2` part
and its `r ≥ 3` part with `clearedGradX Q (lagW3 0) = 0` and `clearedGradX Q (lagW3 3) = 0`. -/
theorem dpvCell03A0_of_r_eq_2_of_q03_zero [IsAlgClosed K] [CharZero K]
    (hr2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → globalMinOrderBT (dpvCandR h) = 2 →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) → False)
    (hq03 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
        clearedGradX Q (lagW3 0) = 0 → clearedGradX Q (lagW3 3) = 0 → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) → False := by
  intro Q h hT hr ha
  rcases (show globalMinOrderBT (dpvCandR h) = 2 ∨ 3 ≤ globalMinOrderBT (dpvCandR h) by omega)
    with h2 | h3
  · exact hr2 Q h hT h2 ha
  · by_cases hq0 : clearedGradX Q (lagW3 0) = 0
    · by_cases hq3 : clearedGradX Q (lagW3 3) = 0
      · exact hq03 Q h hT h3 ha hq0 hq3
      · exact false_of_w3SuppEq_03_r_ge_3_of_q3 h hT h3 hq3
    · exact false_of_w3SuppEq_03_r_ge_3_of_q0 h hT h3 hq0

/-- **The open cell `{0,1}` (`O1DPVCell01`) reduced.** It follows from its `r = 2` part and its
`r ≥ 3` part with `clearedGradX Q (lagW3 0) = 0`. -/
theorem dpvCell01_of_r_eq_2_of_q0_zero [IsAlgClosed K] [CharZero K]
    (hr2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → globalMinOrderBT (dpvCandR h) = 2 → False)
    (hq0 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        clearedGradX Q (lagW3 0) = 0 → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False := by
  intro Q h hT hr
  rcases (show globalMinOrderBT (dpvCandR h) = 2 ∨ 3 ≤ globalMinOrderBT (dpvCandR h) by omega)
    with h2 | h3
  · exact hr2 Q h hT h2
  · by_cases hq : clearedGradX Q (lagW3 0) = 0
    · exact hq0 Q h hT h3 hq
    · exact false_of_w3SuppEq_01_r_ge_3_of_q0 h hT h3 hq

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
