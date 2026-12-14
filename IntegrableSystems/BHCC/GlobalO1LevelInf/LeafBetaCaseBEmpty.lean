module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi3
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaBlock0

/-!
# Leaf `(β)` Case B empty: `y₀` is dead on `S₁` in Stratum 5c (`LeafBetaCaseBEmpty`)

Formalizes Lemmas 11–13 and Theorem 7.2 of
`docs/research/rounds/o1-leaf-beta-caseb-empty-20261201/draft-1.md`, discharging Hypothesis `H₁`
of `LeafBetaBlock0.gapLeafBeta_of_block0_of_y0Dead` completely over any infinite field `K`:

* Lemma 11: `Λ₁₂` (from `LeafBetaPhi3.stratum5c_phi3_upper4_zero_at`) adds the third prime
  divisor `Q₃ = αs * X y₃ + βs ∣ h₂`, giving `hS = h₃ * Q₁ * Q₂ * Q₃`. Counting `degreeOf W ≤ 3`
  forces `W ∉ h₃.vars` and `α.vars, β.vars ⊆ {y₀}`.
* Lemma 12 (Step 1): Cancelling the nonzero `S₁` prefactor from the transferred solves on `φ₂` and
  `φ₃` and restricting to `I₁ = S₁ ∩ S₁^{(1)}` and `I₂ = S₁ ∩ S₁^{(2)}` yields
  `h₃|_{I₁} = 0` and `h₃|_{I₂} = 0` (since `α * β_j - β * α_j ≠ 0`).
* Lemma 13 (Step 2): Since `h_D := h₃|_{u₀ = U}` has `degreeOf w₀₃ ≤ 1` and `W ∉ h_D.vars`,
  vanishing at `w₀₃ = w₀₂` and `w₀₃ = w₀₁` forces `(X w₀₁ - X w₀₂) * ∂_{w₀₃} h_D = 0`, hence
  `h_D = 0`, hence `P ≡ 0` on `block0Collapse` (`stratum5c_block0Zero_of_y0_alive`).
* Combining with `LeafBetaBlock0.not_block0Zero` yields **`stratum5c_y0_dead_on_s1`** and
  **`gapLeafBeta_of_y0Dead`**.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaCaseBEmpty

variable {K : Type*} [Field K]

/-! ## 1. Degree bound under `rename` and coordinate maps for `φ₃`, `I₁`, `I₂` -/

private theorem degreeOf_rename_le_card_preimage {σ : Type*} [DecidableEq σ] [Fintype σ]
    (f : σ → σ) {R : MvPolynomial σ K} (hR : ∀ u, R.degreeOf u ≤ 1) (v : σ) :
    (rename f R).degreeOf v ≤ (Finset.univ.filter fun u ↦ f u = v).card := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hex : ∃ d ∈ R.support, Finsupp.mapDomain f d = m := by
    by_contra hnone
    push Not at hnone
    have hc : (rename f R).coeff m = 0 := by
      rw [R.as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [rename_monomial, coeff_monomial, ite_eq_right_iff.mpr fun h' ↦ absurd h' (hnone d hd)]
    exact (mem_support_iff.mp hm) hc
  obtain ⟨d, hd, rfl⟩ := hex
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  calc ∑ u ∈ d.support, (Finsupp.single (f u) (d u)) v
      = ∑ u ∈ d.support, (if f u = v then d u else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by simp [Finsupp.single_apply]
    _ ≤ ∑ u ∈ Finset.univ, (if f u = v then 1 else 0) := by
        refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
          (Finset.sum_le_sum fun u _ ↦ ?_)
        split_ifs
        · by_cases hu : u ∈ d.support
          · exact (monomial_le_degreeOf u hd).trans (hR u)
          · simp [Finsupp.notMem_support_iff.mp hu]
        · exact le_rfl
    _ = (Finset.univ.filter fun u ↦ f u = v).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]

private def inclPhi3 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4 then
    phi3Collapse5 ⟨Fin.insertNth (4 : Fin 5) true u.1, hw⟩
  else if u = w3Sub 0 then w1Init 0
  else if u = w3Sub 1 then w1Init 3
  else if u = w3Sub 2 then w2Init 0 1 (by decide)
  else w2Init 0 2 (by decide)

private def projPhi3 (w : InitialVertex 4) : NonTop4 :=
  if w = w1Init 1 then bSub
  else if w = w2Init 0 4 (by decide) then w1Sub 0
  else if w = w2Init 1 2 (by decide) ∨ w = w2Init 3 4 (by decide) then w1Sub 1
  else if w = edgeY5 2 3 (by decide) then w2Sub 0 1 (by decide)
  else if w = edgeY5 1 3 (by decide) then w2Sub 0 2 (by decide)
  else if w = edgeY5 1 2 (by decide) then w2Sub 0 3 (by decide)
  else if w = edgeY5 0 3 (by decide) ∨ w = edgeY5 0 2 (by decide) ∨
      w = edgeY5 0 1 (by decide) then w2Sub 1 2 (by decide)
  else if w = w1Init 0 then w3Sub 0
  else if w = w1Init 3 then w3Sub 1
  else if w = w2Init 0 1 (by decide) then w3Sub 2
  else if w = w2Init 0 2 (by decide) then w3Sub 3
  else bSub

private theorem projPhi3_incl : ∀ u : NonTop4, projPhi3 (inclPhi3 u) = s1Collapse4 u := by decide

private theorem projPhi3_lower3 : ∀ v ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4),
    projPhi3 (phi3Collapse5 (lowerInitSub 3 v)) = shiftS1GraphEquiv v := by decide

private theorem upSlot_four_zero_eq : upSlot 4 0 = w3Sub 0 := by decide
private theorem upSlot_four_three_eq : upSlot 4 3 = w3Sub 3 := by decide

private def collapseU1ToU0 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then w1Sub 0 else v

private def interI1Map (v : NonTop4) : NonTop4 :=
  if v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide) then w2Sub 1 2 (by decide)
  else collapseU1ToU0 v

private def interI2Map (v : NonTop4) : NonTop4 :=
  if v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 3 (by decide) then w2Sub 1 2 (by decide)
  else collapseU1ToU0 v

private def projI1 (w : InitialVertex 4) : NonTop4 :=
  if w = lowerInitSub 0 bSub then bSub
  else if w = w1Init 1 ∨ w = w1Init 2 then w1Sub 0
  else if w = w2Init 1 2 (by decide) then w2Sub 0 1 (by decide)
  else if w = w2Init 1 3 (by decide) ∨ w = w2Init 2 3 (by decide) ∨
      w = w2Init 2 4 (by decide) then w2Sub 1 2 (by decide)
  else if w = edgeY5 0 1 (by decide) then w3Sub 0
  else if w = edgeY5 0 2 (by decide) then w3Sub 1
  else if w = edgeY5 0 3 (by decide) then w3Sub 2
  else if w = edgeY5 0 4 (by decide) then w3Sub 3
  else bSub

private def projI2 (w : InitialVertex 4) : NonTop4 :=
  if w = lowerInitSub 0 bSub then bSub
  else if w = w1Init 1 ∨ w = w1Init 3 then w1Sub 0
  else if w = w2Init 1 3 (by decide) then w2Sub 0 2 (by decide)
  else if w = w2Init 1 2 (by decide) ∨ w = w2Init 2 3 (by decide) ∨
      w = w2Init 3 4 (by decide) then w2Sub 1 2 (by decide)
  else if w = edgeY5 0 1 (by decide) then w3Sub 0
  else if w = edgeY5 0 2 (by decide) then w3Sub 1
  else if w = edgeY5 0 3 (by decide) then w3Sub 2
  else if w = edgeY5 0 4 (by decide) then w3Sub 3
  else bSub

private theorem projI1_phi2_low0 : ∀ u : NonTop4,
    projI1 (phi2Collapse5 (lowerInitSub 0 u)) = interI1Map (s1Collapse4 u) := by decide

private theorem projI1_sw_y0 :
    projI1 (swap12 (phi1Collapse5 (lowerInitSub 0 (w3Sub 0)))) = w3Sub 1 := by decide

private theorem projI2_phi3_low0 : ∀ u : NonTop4,
    projI2 (phi3Collapse5 (lowerInitSub 0 u)) = interI2Map (s1Collapse4 u) := by decide

private theorem projI2_phi3_low3_y0 :
    projI2 (phi3Collapse5 (lowerInitSub 3 (w3Sub 0))) = w3Sub 2 := by decide

private theorem block0Collapse_eq_comp : ∀ u : NonTop4,
    block0Collapse u = collapseU1ToU0 (s1Collapse4 u) := by decide

private theorem s1Collapse4_preimage_w12_card :
    (Finset.univ.filter fun u : NonTop4 ↦ s1Collapse4 u = w2Sub 1 2 (by decide)).card = 3 := by
  decide

private theorem swap12_phi1_low0_facS : ∀ u : NonTop4,
    swap12 (phi1Collapse5 (lowerInitSub 0 u)) =
      swap12 (phi1Collapse5 (lowerInitSub 0 (s1Collapse4 u))) := by decide

private theorem interI1_fix_wy : ∀ v ∈ ({w2Sub 1 2 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} :
    Finset NonTop4), interI1Map v = v := by decide

private theorem interI2_fix_wy : ∀ v ∈ ({w2Sub 1 2 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} :
    Finset NonTop4), interI2Map v = v := by decide

private theorem shiftS1Graph_y0 : shiftS1GraphEquiv (w3Sub 0) = w2Sub 1 2 (by decide) := by decide

private theorem interI1_comp_collapse : ∀ v : NonTop4, v ≠ w2Sub 1 2 (by decide) →
    (fun w ↦ if w = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide) else w) (interI1Map v) =
      (fun w ↦ if w = w2Sub 0 3 (by decide) then w2Sub 0 2 (by decide) else w) (collapseU1ToU0 v) := by
  decide

private theorem interI2_comp_collapse : ∀ v : NonTop4, v ≠ w2Sub 1 2 (by decide) →
    (fun w ↦ if w = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide) else w) (interI2Map v) =
      (fun w ↦ if w = w2Sub 0 3 (by decide) then w2Sub 0 1 (by decide) else w) (collapseU1ToU0 v) := by
  decide

/-! ## 2. Main theorem: `P ≡ 0` on `block0Collapse` and `y₀` dead on `S₁` -/

set_option maxHeartbeats 800000 in
/-- **Steps 1–2 of Theorem 7.2 (`draft-1.md` Lemmas 11–13):** In Stratum 5c, if `y₀` is alive on
`S₁`, then `P` vanishes identically on `block0Collapse` (`D ∩ {w₁₂ = w₁₃ = w₂₃}`). -/
theorem stratum5c_block0Zero_of_y0_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename block0Collapse (topASub P) = 0 ∧ rename block0Collapse (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨h₂, α, β, hh₂, hα, hcop, hαsub2, hβsub2, hw0_ne, hy0_h₂, hAeq, hBeq, _, _⟩ :=
    exists_s1_lemma9_factor h h5c hy0S
  set αs := rename shiftS1GraphEquiv α
  set βs := rename shiftS1GraphEquiv β
  set Q₁ := αs * X (w3Sub 1) + βs
  set Q₂ := αs * X (w3Sub 2) + βs
  set Q₃ := αs * X (w3Sub 3) + βs
  set hS := h₂ * Q₁ * Q₂
  have hαs_ne : αs ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop_s : ∀ q, q ∣ αs → q ∣ βs → IsUnit q := coprime_rename_of_equiv shiftS1GraphEquiv hcop
  have hαs_sub2 : αs.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have h1 := hαsub2 hu
    have hfin : ∀ x ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4),
        shiftS1GraphEquiv x ∈ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by decide
    exact hfin u h1
  have hβs_sub2 : βs.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have h1 := hβsub2 hu
    have hfin : ∀ x ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4),
        shiftS1GraphEquiv x ∈ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by decide
    exact hfin u h1
  have hQ_irr (j : Fin 3) : Irreducible (αs * X (w3Sub j.succ) + βs) :=
    irreducible_linear_graph hαs_ne
      (fun hv ↦ by have h1 := hαs_sub2 hv; fin_cases j <;> exact absurd h1 (by decide))
      (fun hv ↦ by have h1 := hβs_sub2 hv; fin_cases j <;> exact absurd h1 (by decide)) hcop_s
  have hQ1_irr : Irreducible Q₁ := hQ_irr 0
  have hQ2_irr : Irreducible Q₂ := hQ_irr 1
  have hQ3_irr : Irreducible Q₃ := hQ_irr 2
  have hhS_ne : hS ≠ 0 := mul_ne_zero (mul_ne_zero hh₂ hQ1_irr.ne_zero) hQ2_irr.ne_zero
  -- Step 1 (Lemma 11): Extract `Q₃ ∣ h₂` from `stratum5c_phi3_upper4_zero_at`
  have hα_ne_phi3 : rename (phi3Collapse5 ∘ lowerInitSub 3) α ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi3Collapse5 ∘ lowerInitSub 3)
        (({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := hx
      have hy' : y ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hαsub2 hinj h0)
  have hΛ12_init : clearTwoSlots inclPhi3 (w3Sub 0) (w3Sub 3)
      (rename (phi3Collapse5 ∘ lowerInitSub 3) α) (rename (phi3Collapse5 ∘ lowerInitSub 3) β)
      (topASub P) = 0 ∧
    clearTwoSlots inclPhi3 (w3Sub 0) (w3Sub 3)
      (rename (phi3Collapse5 ∘ lowerInitSub 3) α) (rename (phi3Collapse5 ∘ lowerInitSub 3) β)
      (topBSub P) = 0 := by
    have hZ03_id := stratum5c_phi3_lower0_solve h h5c hy0S
    obtain ⟨G₄, hG₄, hpt₄⟩ := stratum5c_phi3_upper4_zero_at h h5c hy0S
    have hA0_ne := stratum5c_phi3_lowerA0_ne_zero h h5c hy0S
    have hA3_ne := phi3_lowerA_ne_zero_1234 h hy0S 3 (by decide)
    rw [← upSlot_four_zero_eq, ← upSlot_four_three_eq]
    have hsw := clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS_ne hα hAeq hBeq phi3Collapse5 4 3 0
      (by decide) (by decide) (by decide) phi3_lower3_facS_id hA3_ne hα_ne_phi3 inclPhi3
      (fun u hw ↦ by simp [inclPhi3, hw])
      (G₄ * rename phi3Collapse5 (lowerA4 (polyFn P) 0) * rename phi3Collapse5 (lowerA4 (polyFn P) 3))
      (mul_ne_zero (mul_ne_zero hG₄ hA0_ne) hA3_ne) (by
        intro a ha
        rw [map_mul, map_mul, eval_rename, eval_rename] at ha
        have hG4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
        have hA0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        have hA3a := (mul_ne_zero_iff.mp ha).2
        have hZ03 : lowerZ P phi3Collapse5 a 0 = lowerZ P phi3Collapse5 a 3 := by
          have hev := congrArg (MvPolynomial.eval a) hZ03_id
          rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
          unfold lowerZ; field_simp [hA0a, hA3a]; linear_combination -hev
        exact ⟨hZ03, fun z hz3 hz0 ↦ hpt₄ a hG4a z hz0 hz3⟩)
    exact ⟨(clearTwoSlots_comm inclPhi3 (upSlot 4 0) (upSlot 4 3) (by decide) _ _ _).trans hsw.1,
      (clearTwoSlots_comm inclPhi3 (upSlot 4 0) (upSlot 4 3) (by decide) _ _ _).trans hsw.2⟩
  have hΛ12_s1 : clearTwoSlots s1Collapse4 (w3Sub 0) (w3Sub 3) αs βs (topASub P) = 0 ∧
      clearTwoSlots s1Collapse4 (w3Sub 0) (w3Sub 3) αs βs (topBSub P) = 0 := by
    have hcomp : projPhi3 ∘ inclPhi3 = s1Collapse4 := funext projPhi3_incl
    have hα_p : rename projPhi3 (rename (phi3Collapse5 ∘ lowerInitSub 3) α) = αs := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi3_lower3 v (hαsub2 hv)
    have hβ_p : rename projPhi3 (rename (phi3Collapse5 ∘ lowerInitSub 3) β) = βs := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi3_lower3 v (hβsub2 hv)
    constructor
    · have h1 := congrArg (rename projPhi3) hΛ12_init.1
      rwa [rename_clearTwoSlots, hcomp, hα_p, hβ_p, map_zero] at h1
    · have h1 := congrArg (rename projPhi3) hΛ12_init.2
      rwa [rename_clearTwoSlots, hcomp, hα_p, hβ_p, map_zero] at h1
  have hdeg_s1 (v : NonTop4) (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub P)).degreeOf v ≤ 1 ∧
      (rename s1Collapse4 (topBSub P)).degreeOf v ≤ 1 := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1; exact h1.trans (hAdeg v)
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1; exact h1.trans (hBdeg v)
  have hQ3_dvd_hS : Q₃ ∣ hS := by
    have hαdeg0 : α.degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans (hdeg_s1 (w3Sub 0) (by decide)).1
    have hβdeg0 : β.degreeOf (w3Sub 0) ≤ 1 := by
      by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
      · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq ▸ hB0)).resolve_left hhS_ne
        rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
      · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (w3Sub 0) (by decide)).2
    have hhS_not_y0 : w3Sub 0 ∉ hS.vars := by
      have hQ_not (σ : Fin 4) (hσ : σ = 1 ∨ σ = 2) : w3Sub 0 ∉ (αs * X (w3Sub σ) + βs).vars := by
        intro hv
        rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
          · exact absurd (hαs_sub2 h2) (by decide)
          · rw [vars_X] at h2
            rcases hσ with rfl | rfl <;> exact absurd (Finset.mem_singleton.mp h2) (by decide)
        · exact absurd (hβs_sub2 h1) (by decide)
      intro hv
      rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h1
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
        · exact hy0_h₂ h2
        · exact hQ_not 1 (Or.inl rfl) h2
      · exact hQ_not 2 (Or.inr rfl) h1
    have hhS_deg3 : hS.degreeOf (w3Sub 3) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ _).trans (hdeg_s1 (w3Sub 3) (by decide)).1
    have hclA := hΛ12_s1.1
    have hclB := hΛ12_s1.2
    rw [show s1Collapse4 = id ∘ s1Collapse4 from rfl, clearTwoSlots_comp_s1 id (w3Sub 3) (by decide),
      hAeq, clearTwoSlots_mul_of_disjoint id (by decide) hαs_ne hhS_not_y0 hhS_deg3 hαdeg0
        (fun hv ↦ absurd (hαsub2 hv) (by decide))] at hclA
    rw [show s1Collapse4 = id ∘ s1Collapse4 from rfl, clearTwoSlots_comp_s1 id (w3Sub 3) (by decide),
      hBeq, clearTwoSlots_mul_of_disjoint id (by decide) hαs_ne hhS_not_y0 hhS_deg3 hβdeg0
        (fun hv ↦ absurd (hβsub2 hv) (by decide))] at hclB
    have hpair_ne : clearOneSlot id (w3Sub 0) αs βs α ≠ 0 ∨ clearOneSlot id (w3Sub 0) αs βs β ≠ 0 := by
      refine clearOneSlot_pair_ne_zero id (w3Sub 0) hαs_ne hαdeg0 hβdeg0 ?_
      simpa using hw0_ne
    have hcl3 : clearOneSlot id (w3Sub 3) αs βs hS = 0 := by
      rcases hpair_ne with h1 | h2
      · exact (mul_eq_zero.mp hclA).resolve_right h1
      · exact (mul_eq_zero.mp hclB).resolve_right h2
    unfold clearOneSlot at hcl3
    simp only [rename_id, AlgHom.id_apply] at hcl3
    exact dvd_of_linear_graph_rel hαs_ne hcop_s hhS_deg3 (sub_eq_zero.mp hcl3)
  have hQ3_prime : Prime Q₃ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ3_irr
  have hQ3_has_y3 : w3Sub 3 ∈ Q₃.vars := by
    by_contra hnot
    have hpd := pderiv_eq_zero_of_notMem_vars hnot
    rw [show Q₃ = αs * X (w3Sub 3) + βs from rfl, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hαs_sub2 hv) (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hβs_sub2 hv) (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hpd
    exact hαs_ne hpd
  have hQ12_not_y3 (σ : Fin 4) (hσ : σ = 1 ∨ σ = 2) : w3Sub 3 ∉ (αs * X (w3Sub σ) + βs).vars := by
    intro hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
      · exact absurd (hαs_sub2 h2) (by decide)
      · rw [vars_X] at h2
        rcases hσ with rfl | rfl <;> exact absurd (Finset.mem_singleton.mp h2) (by decide)
    · exact absurd (hβs_sub2 h1) (by decide)
  have hQ3_dvd_h2 : Q₃ ∣ h₂ := by
    have h1 := (hQ3_prime.dvd_or_dvd hQ3_dvd_hS).resolve_right
      (fun hd ↦ notMem_vars_of_dvd hQ2_irr.ne_zero hd (hQ12_not_y3 2 (Or.inr rfl)) hQ3_has_y3)
    exact (hQ3_prime.dvd_or_dvd h1).resolve_right
      (fun hd ↦ notMem_vars_of_dvd hQ1_irr.ne_zero hd (hQ12_not_y3 1 (Or.inl rfl)) hQ3_has_y3)
  obtain ⟨h₃, hh₃⟩ := hQ3_dvd_h2
  have hh₃_ne : h₃ ≠ 0 := fun h0 ↦ hh₂ (by rw [hh₃, h0, mul_zero])
  have hAeq3 : rename s1Collapse4 (topASub P) = h₃ * Q₁ * Q₂ * Q₃ * α := by
    rw [hAeq, show hS = h₂ * Q₁ * Q₂ from rfl, hh₃]; ring
  have hBeq3 : rename s1Collapse4 (topBSub P) = h₃ * Q₁ * Q₂ * Q₃ * β := by
    rw [hBeq, show hS = h₂ * Q₁ * Q₂ from rfl, hh₃]; ring
  -- Count `degreeOf (w2Sub 1 2)` (`W`) in `h₃ * Q₁ * Q₂ * Q₃ * α`: `3 + deg_W h₃ + deg_W α ≤ 3`
  have hQ1_degW_pos : 1 ≤ Q₁.degreeOf (w2Sub 1 2 (by decide)) := by
    have hy0_in : w3Sub 0 ∈ α.vars ∨ w3Sub 0 ∈ β.vars := by
      by_contra hneither
      push Not at hneither
      apply hw0_ne
      rw [pderiv_eq_zero_of_notMem_vars hneither.1, pderiv_eq_zero_of_notMem_vars hneither.2]; ring
    have hW_in_s : w2Sub 1 2 (by decide) ∈ αs.vars ∨ w2Sub 1 2 (by decide) ∈ βs.vars := by
      rcases hy0_in with h1 | h1
      · exact Or.inl (shiftS1Graph_y0 ▸ (mem_vars_rename_of_injective shiftS1GraphEquiv.injective α (w3Sub 0)).mpr h1)
      · exact Or.inr (shiftS1Graph_y0 ▸ (mem_vars_rename_of_injective shiftS1GraphEquiv.injective β (w3Sub 0)).mpr h1)
    have hW_in_Q1 : w2Sub 1 2 (by decide) ∈ Q₁.vars := by
      by_contra hnot
      have hpd_y1 : pderiv (w3Sub 1) Q₁ = αs := by
        rw [show Q₁ = αs * X (w3Sub 1) + βs from rfl, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hαs_sub2 hv) (by decide)),
          pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hβs_sub2 hv) (by decide))]
        simp
      have hW_not_αs : w2Sub 1 2 (by decide) ∉ αs.vars := fun hv ↦
        hnot (vars_pderiv_subset (w3Sub 1) Q₁ (hpd_y1 ▸ hv))
      have hW_not_βs : w2Sub 1 2 (by decide) ∉ βs.vars := by
        intro hv
        have hβeq : βs = Q₁ - αs * X (w3Sub 1) := by dsimp only [Q₁]; ring
        rw [hβeq] at hv
        rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h1
        · exact hnot h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
          · exact hW_not_αs h2
          · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide)
      rcases hW_in_s with h1 | h1
      · exact hW_not_αs h1
      · exact hW_not_βs h1
    exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hW_in_Q1)
  have hQ_degW_eq (j : Fin 3) :
      (αs * X (w3Sub j.succ) + βs).degreeOf (w2Sub 1 2 (by decide)) =
        Q₁.degreeOf (w2Sub 1 2 (by decide)) := by
    let sw : NonTop4 ≃ NonTop4 := Equiv.swap (w3Sub 1) (w3Sub j.succ)
    have hren : rename sw Q₁ = αs * X (w3Sub j.succ) + βs := by
      have hfix (f : MvPolynomial NonTop4 K)
          (hf : f.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4)) :
          rename sw f = f := by
        have h1 : rename id f = f := by simp
        conv_rhs => rw [← h1]
        refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
        have hvm := hf hv
        have hne1 : v ≠ w3Sub 1 := fun h' ↦ absurd (h' ▸ hvm) (by decide)
        have hne2 : v ≠ w3Sub j.succ := fun h' ↦ by
          have := h' ▸ hvm; fin_cases j <;> exact absurd this (by decide)
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      simp only [Q₁, map_add, map_mul, rename_X, hfix αs hαs_sub2, hfix βs hβs_sub2, sw,
        Equiv.swap_apply_left]
    have hneW : ∀ k : Fin 3, w2Sub 1 2 (by decide) ≠ w3Sub k.succ := by decide
    have hswW : sw (w2Sub 1 2 (by decide)) = w2Sub 1 2 (by decide) :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (hneW j)
    have hstep1 : (αs * X (w3Sub j.succ) + βs).degreeOf (w2Sub 1 2 (by decide)) =
        (rename sw Q₁).degreeOf (sw (w2Sub 1 2 (by decide))) := by rw [hren, hswW]
    exact hstep1.trans (degreeOf_rename_of_injective sw.injective _)
  have hQ2_degW : Q₂.degreeOf (w2Sub 1 2 (by decide)) = Q₁.degreeOf (w2Sub 1 2 (by decide)) :=
    hQ_degW_eq 1
  have hQ3_degW : Q₃.degreeOf (w2Sub 1 2 (by decide)) = Q₁.degreeOf (w2Sub 1 2 (by decide)) :=
    hQ_degW_eq 2
  have hA_degW_le3 : (rename s1Collapse4 (topASub P)).degreeOf (w2Sub 1 2 (by decide)) ≤ 3 := by
    have := degreeOf_rename_le_card_preimage s1Collapse4 hAdeg (w2Sub 1 2 (by decide))
    rwa [s1Collapse4_preimage_w12_card] at this
  have hB_degW_le3 : (rename s1Collapse4 (topBSub P)).degreeOf (w2Sub 1 2 (by decide)) ≤ 3 := by
    have := degreeOf_rename_le_card_preimage s1Collapse4 hBdeg (w2Sub 1 2 (by decide))
    rwa [s1Collapse4_preimage_w12_card] at this
  have hW_deg_sumA : (h₃ * Q₁ * Q₂ * Q₃ * α).degreeOf (w2Sub 1 2 (by decide)) =
      h₃.degreeOf (w2Sub 1 2 (by decide)) + Q₁.degreeOf (w2Sub 1 2 (by decide)) +
        Q₂.degreeOf (w2Sub 1 2 (by decide)) + Q₃.degreeOf (w2Sub 1 2 (by decide)) +
        α.degreeOf (w2Sub 1 2 (by decide)) := by
    have h1 := mul_ne_zero hh₃_ne hQ1_irr.ne_zero
    have h2 := mul_ne_zero h1 hQ2_irr.ne_zero
    have h3 := mul_ne_zero h2 hQ3_irr.ne_zero
    rw [degreeOf_mul_eq h3 hα, degreeOf_mul_eq h2 hQ3_irr.ne_zero,
      degreeOf_mul_eq h1 hQ2_irr.ne_zero, degreeOf_mul_eq hh₃_ne hQ1_irr.ne_zero]
  rw [hAeq3, hW_deg_sumA, hQ2_degW, hQ3_degW] at hA_degW_le3
  have hW_not_h₃ : w2Sub 1 2 (by decide) ∉ h₃.vars := fun hv ↦ by
    have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
  have hW_not_α : w2Sub 1 2 (by decide) ∉ α.vars := fun hv ↦ by
    have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
  have hW_not_β : w2Sub 1 2 (by decide) ∉ β.vars := by
    by_cases hβ0 : β = 0
    · rw [hβ0]; simp
    · intro hv
      have hW_deg_sumB : (h₃ * Q₁ * Q₂ * Q₃ * β).degreeOf (w2Sub 1 2 (by decide)) =
          h₃.degreeOf (w2Sub 1 2 (by decide)) + Q₁.degreeOf (w2Sub 1 2 (by decide)) +
            Q₂.degreeOf (w2Sub 1 2 (by decide)) + Q₃.degreeOf (w2Sub 1 2 (by decide)) +
            β.degreeOf (w2Sub 1 2 (by decide)) := by
        have h1 := mul_ne_zero hh₃_ne hQ1_irr.ne_zero
        have h2 := mul_ne_zero h1 hQ2_irr.ne_zero
        have h3 := mul_ne_zero h2 hQ3_irr.ne_zero
        rw [degreeOf_mul_eq h3 hβ0, degreeOf_mul_eq h2 hQ3_irr.ne_zero,
          degreeOf_mul_eq h1 hQ2_irr.ne_zero, degreeOf_mul_eq hh₃_ne hQ1_irr.ne_zero]
      rw [hBeq3, hW_deg_sumB, hQ2_degW, hQ3_degW] at hB_degW_le3
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
  have hα_sub1 : α.vars ⊆ ({w3Sub 0} : Finset NonTop4) := fun v hv ↦ by
    have h1 := hαsub2 hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    exact h1.resolve_left fun he ↦ hW_not_α (he ▸ hv)
  have hβ_sub1 : β.vars ⊆ ({w3Sub 0} : Finset NonTop4) := fun v hv ↦ by
    have h1 := hβsub2 hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    exact h1.resolve_left fun he ↦ hW_not_β (he ▸ hv)
  -- Step 2 (Lemma 12): `rename interI1Map h₃ = 0` and `rename interI2Map h₃ = 0`
  have hQ_vars (j : Fin 3) :
      (αs * X (w3Sub j.succ) + βs).vars ⊆
        ({w2Sub 1 2 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) := by
    have hαs_1 : αs.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
      rw [Finset.mem_singleton.mp (hα_sub1 hu), shiftS1Graph_y0]; exact Finset.mem_singleton_self _
    have hβs_1 : βs.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
      rw [Finset.mem_singleton.mp (hβ_sub1 hu), shiftS1Graph_y0]; exact Finset.mem_singleton_self _
    intro v hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
      · rw [Finset.mem_singleton.mp (hαs_1 h2)]; decide
      · rw [vars_X] at h2; rw [Finset.mem_singleton.mp h2]; fin_cases j <;> decide
    · rw [Finset.mem_singleton.mp (hβs_1 h1)]; decide
  have hcross_ne (σ : NonTop4) (hσ : σ ≠ w3Sub 0) :
      α * rename (Equiv.swap (w3Sub 0) σ) β - β * rename (Equiv.swap (w3Sub 0) σ) α ≠ 0 := by
    intro h0
    let sw := Equiv.swap (w3Sub 0) σ
    have hpd := congrArg (pderiv (w3Sub 0)) h0
    have hnot_sw (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ ({w3Sub 0} : Finset NonTop4)) :
        w3Sub 0 ∉ (rename sw f).vars := by
      intro hv
      obtain ⟨u, hu, hsu⟩ := Finset.mem_image.mp (vars_rename sw f hv)
      rw [Finset.mem_singleton.mp (hf hu)] at hsu
      exact hσ (by simpa [sw] using hsu)
    rw [map_zero, map_sub, Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (hnot_sw β hβ_sub1),
      pderiv_eq_zero_of_notMem_vars (hnot_sw α hα_sub1)] at hpd
    simp only [smul_eq_mul, mul_zero, zero_add] at hpd
    -- Evaluate `rename (fun v ↦ if v = σ then w3Sub 0 else v)` on `hpd`
    let col : NonTop4 → NonTop4 := fun v ↦ if v = σ then w3Sub 0 else v
    have hcol_fix (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ ({w3Sub 0} : Finset NonTop4)) :
        rename col f = f := by
      have h1 : rename id f = f := by simp
      conv_rhs => rw [← h1]
      exact rename_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hf hv)]; simp [col]
    have hcol_sw (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ ({w3Sub 0} : Finset NonTop4)) :
        rename col (rename sw f) = f := by
      rw [rename_rename]
      have h1 : rename id f = f := by simp
      conv_rhs => rw [← h1]
      exact rename_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hf hv)]; simp [col, sw]
    have h2 := congrArg (rename col) hpd
    rw [map_zero, map_sub, map_mul, map_mul,
      hcol_fix (pderiv (w3Sub 0) α) ((vars_pderiv_subset _ _).trans hα_sub1),
      hcol_fix (pderiv (w3Sub 0) β) ((vars_pderiv_subset _ _).trans hβ_sub1),
      hcol_sw β hβ_sub1, hcol_sw α hα_sub1] at h2
    exact hw0_ne (by linear_combination -h2)
  -- `interI1Map h₃ = 0` from `stratum5c_phi2_lower0_solve_uncond`
  have hI1_zero : rename interI1Map h₃ = 0 := by
    have hsolve := stratum5c_phi2_lower0_solve_uncond h h5c hy0S
    rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      rename_rename, rename_rename, rename_rename, rename_rename,
      rename_rename, rename_rename] at hsolve
    have hfac_sw (R : MvPolynomial NonTop4 K) :
        rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) R =
          rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ swap12_phi1_low0_facS u
    have hAsw_ne : rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) (topASub P) ≠ 0 := by
      rw [← rename_rename, ← rename_lowerA4_eq hMA]
      exact (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr
        (phi1_lowerA_ne_zero_S hMA hAS 0 (by decide))
    have hHsw_ne : rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) (h₃ * Q₁ * Q₂ * Q₃) ≠ 0 := by
      rw [hfac_sw, hAeq3, map_mul] at hAsw_ne; exact left_ne_zero_of_mul hAsw_ne
    change rename (phi2Collapse5 ∘ lowerInitSub 0) (topBSub P) *
        rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) (topASub P) =
      rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) (topBSub P) *
        rename (phi2Collapse5 ∘ lowerInitSub 0) (topASub P) at hsolve
    rw [hfac_sw (topASub P), hfac_sw (topBSub P), hAeq3, hBeq3,
      map_mul (rename _) (h₃ * Q₁ * Q₂ * Q₃) α,
      map_mul (rename _) (h₃ * Q₁ * Q₂ * Q₃) β] at hsolve
    have hcan : rename (phi2Collapse5 ∘ lowerInitSub 0) (topBSub P) *
          rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) α =
        rename (phi2Collapse5 ∘ lowerInitSub 0) (topASub P) *
          rename (swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) β :=
      mul_left_cancel₀ hHsw_ne (by linear_combination hsolve)
    have hp := congrArg (rename projI1) hcan
    rw [map_mul, map_mul, rename_rename, rename_rename, rename_rename, rename_rename] at hp
    have hlow0 (R : MvPolynomial NonTop4 K) :
        rename (projI1 ∘ phi2Collapse5 ∘ lowerInitSub 0) R =
          rename interI1Map (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ projI1_phi2_low0 u
    have hsw1 (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ ({w3Sub 0} : Finset NonTop4)) :
        rename (projI1 ∘ swap12 ∘ phi1Collapse5 ∘ lowerInitSub 0) f =
          rename (Equiv.swap (w3Sub 0) (w3Sub 1)) f :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hf hv)]; exact projI1_sw_y0
    have hfixI1 (f : MvPolynomial NonTop4 K)
        (hf : f.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)) :
        rename interI1Map f = f := by
      have h1 : rename id f = f := by simp
      conv_rhs => rw [← h1]
      exact rename_eq_of_eq_on_vars fun v hv ↦ interI1_fix_wy v (hf hv)
    rw [hlow0 (topBSub P), hlow0 (topASub P), hAeq3, hBeq3, map_mul, map_mul, map_mul, map_mul,
      map_mul, map_mul, map_mul, map_mul, hsw1 α hα_sub1, hsw1 β hβ_sub1,
      hfixI1 Q₁ (hQ_vars 0), hfixI1 Q₂ (hQ_vars 1), hfixI1 Q₃ (hQ_vars 2),
      hfixI1 α (hα_sub1.trans (by decide)), hfixI1 β (hβ_sub1.trans (by decide))] at hp
    have hprod : rename interI1Map h₃ *
        (Q₁ * Q₂ * Q₃ * (α * rename (Equiv.swap (w3Sub 0) (w3Sub 1)) β -
          β * rename (Equiv.swap (w3Sub 0) (w3Sub 1)) α)) = 0 := by linear_combination -hp
    exact (mul_eq_zero.mp hprod).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero)
        (hcross_ne (w3Sub 1) (by decide)))
  -- `interI2Map h₃ = 0` from `stratum5c_phi3_lower0_solve`
  have hI2_zero : rename interI2Map h₃ = 0 := by
    have hsolve := stratum5c_phi3_lower0_solve h h5c hy0S
    rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      rename_rename, rename_rename, rename_rename, rename_rename] at hsolve
    have hfac3 (R : MvPolynomial NonTop4 K) :
        rename (phi3Collapse5 ∘ lowerInitSub 3) R =
          rename (phi3Collapse5 ∘ lowerInitSub 3) (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ phi3_lower3_facS_id u
    have hA3_ne : rename (phi3Collapse5 ∘ lowerInitSub 3) (topASub P) ≠ 0 := by
      rw [← rename_lowerA4_eq hMA]; exact phi3_lowerA_ne_zero_1234 h hy0S 3 (by decide)
    have hH3_ne : rename (phi3Collapse5 ∘ lowerInitSub 3) (h₃ * Q₁ * Q₂ * Q₃) ≠ 0 := by
      rw [hfac3, hAeq3, map_mul] at hA3_ne; exact left_ne_zero_of_mul hA3_ne
    rw [hfac3 (topASub P), hfac3 (topBSub P), hAeq3, hBeq3,
      map_mul (rename _) (h₃ * Q₁ * Q₂ * Q₃) α,
      map_mul (rename _) (h₃ * Q₁ * Q₂ * Q₃) β] at hsolve
    have hcan : rename (phi3Collapse5 ∘ lowerInitSub 0) (topBSub P) *
          rename (phi3Collapse5 ∘ lowerInitSub 3) α =
        rename (phi3Collapse5 ∘ lowerInitSub 0) (topASub P) *
          rename (phi3Collapse5 ∘ lowerInitSub 3) β :=
      mul_left_cancel₀ hH3_ne (by linear_combination hsolve)
    have hp := congrArg (rename projI2) hcan
    rw [map_mul, map_mul, rename_rename, rename_rename, rename_rename, rename_rename] at hp
    have hlow0 (R : MvPolynomial NonTop4 K) :
        rename (projI2 ∘ phi3Collapse5 ∘ lowerInitSub 0) R =
          rename interI2Map (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ projI2_phi3_low0 u
    have hsw2 (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ ({w3Sub 0} : Finset NonTop4)) :
        rename (projI2 ∘ phi3Collapse5 ∘ lowerInitSub 3) f =
          rename (Equiv.swap (w3Sub 0) (w3Sub 2)) f :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hf hv)]; exact projI2_phi3_low3_y0
    have hfixI2 (f : MvPolynomial NonTop4 K)
        (hf : f.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)) :
        rename interI2Map f = f := by
      have h1 : rename id f = f := by simp
      conv_rhs => rw [← h1]
      exact rename_eq_of_eq_on_vars fun v hv ↦ interI2_fix_wy v (hf hv)
    rw [hlow0 (topBSub P), hlow0 (topASub P), hAeq3, hBeq3, map_mul, map_mul, map_mul, map_mul,
      map_mul, map_mul, map_mul, map_mul, hsw2 α hα_sub1, hsw2 β hβ_sub1,
      hfixI2 Q₁ (hQ_vars 0), hfixI2 Q₂ (hQ_vars 1), hfixI2 Q₃ (hQ_vars 2),
      hfixI2 α (hα_sub1.trans (by decide)), hfixI2 β (hβ_sub1.trans (by decide))] at hp
    have hprod : rename interI2Map h₃ *
        (Q₁ * Q₂ * Q₃ * (α * rename (Equiv.swap (w3Sub 0) (w3Sub 2)) β -
          β * rename (Equiv.swap (w3Sub 0) (w3Sub 2)) α)) = 0 := by linear_combination -hp
    exact (mul_eq_zero.mp hprod).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero)
        (hcross_ne (w3Sub 2) (by decide)))
  -- Step 3 (Lemma 13): `h_D := rename collapseU1ToU0 h₃` has `deg_{w₀₃} ≤ 1` and vanishes at `w₀₃ = w₀₂, w₀₁`
  set h_D := rename collapseU1ToU0 h₃
  have hhD_deg : h_D.degreeOf (w2Sub 0 3 (by decide)) ≤ 1 := by
    have hh3_deg : h₃.degreeOf (w2Sub 0 3 (by decide)) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨Q₁ * Q₂ * Q₃ * α, by rw [hAeq3]; ring⟩ _).trans
        (hdeg_s1 (w2Sub 0 3 (by decide)) (by decide)).1
    have h1 := degreeOf_rename_le_of_unique_preimage collapseU1ToU0 h₃ (w2Sub 0 3 (by decide))
      (fun x hx ↦ by revert x hx; decide)
    have hfix : collapseU1ToU0 (w2Sub 0 3 (by decide)) = w2Sub 0 3 (by decide) := by decide
    rw [hfix] at h1; exact h1.trans hh3_deg
  have hhD_van2 : rename (fun w ↦ if w = w2Sub 0 3 (by decide) then w2Sub 0 2 (by decide) else w) h_D = 0 := by
    have h1 := congrArg (rename (fun w ↦ if w = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide) else w)) hI1_zero
    rw [map_zero, rename_rename] at h1
    rw [rename_rename, ← h1]
    exact rename_eq_of_eq_on_vars fun v hv ↦
      (interI1_comp_collapse v (fun he ↦ hW_not_h₃ (he ▸ hv))).symm
  have hhD_van1 : rename (fun w ↦ if w = w2Sub 0 3 (by decide) then w2Sub 0 1 (by decide) else w) h_D = 0 := by
    have h1 := congrArg (rename (fun w ↦ if w = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide) else w)) hI2_zero
    rw [map_zero, rename_rename] at h1
    rw [rename_rename, ← h1]
    exact rename_eq_of_eq_on_vars fun v hv ↦
      (interI2_comp_collapse v (fun he ↦ hW_not_h₃ (he ▸ hv))).symm
  have hhD_zero : h_D = 0 := by
    set h0 := aeval (fun w ↦ if w = w2Sub 0 3 (by decide) then (0 : MvPolynomial NonTop4 K) else X w) h_D
    set h1 := pderiv (w2Sub 0 3 (by decide)) h_D
    have hdecomp : h_D = h0 + X (w2Sub 0 3 (by decide)) * h1 :=
      eq_add_X_mul_pderiv_of_degreeOf_le_one hhD_deg
    have hnot0 : w2Sub 0 3 (by decide) ∉ h0.vars := by
      intro hv
      have hp0 : pderiv (w2Sub 0 3 (by decide)) h0 = 0 := by
        have hpd := congrArg (pderiv (w2Sub 0 3 (by decide))) hdecomp
        rw [map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hhD_deg)] at hpd
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add] at hpd
        linear_combination -hpd
      have hdeg0 : h0.degreeOf (w2Sub 0 3 (by decide)) ≤ 1 := by
        -- Actually `h0` doesn't mention `w₀₃` at all
        have hev : ∀ g : NonTop4 → K, eval g h0 = eval (update g (w2Sub 0 3 (by decide)) 0) h_D := by
          intro g; rw [eval_aeval_eq]
          refine congrArg (fun f ↦ eval f h_D) (funext fun w ↦ ?_)
          by_cases hw : w = w2Sub 0 3 (by decide)
          · subst hw; simp
          · simp [hw]
        have hfix0 : aeval (fun w ↦ if w = w2Sub 0 3 (by decide) then (0 : MvPolynomial NonTop4 K) else X w) h0 = h0 := by
          refine MvPolynomial.funext fun g ↦ ?_
          rw [eval_aeval_eq]
          have hfn : (fun w ↦ eval g (if w = w2Sub 0 3 (by decide) then (0 : MvPolynomial NonTop4 K) else X w)) =
              update g (w2Sub 0 3 (by decide)) 0 := by
            funext w; by_cases hw : w = w2Sub 0 3 (by decide)
            · subst hw; simp
            · simp [hw]
          rw [hfn, hev, hev, update_idem]
        by_contra hgt
        push Not at hgt
        -- Direct check: every monomial in `h0` has `w₀₃` exponent `0`
        have hzero_deg : h0.degreeOf (w2Sub 0 3 (by decide)) = 0 := by
          rw [degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
          by_contra hpos
          have hmpos : 0 < m (w2Sub 0 3 (by decide)) := Nat.pos_of_ne_zero (by omega)
          have hzero : h0.coeff m = 0 := by
            rw [← hfix0, h0.as_sum, map_sum, coeff_sum]
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            rw [aeval_monomial]
            by_cases hdw : d (w2Sub 0 3 (by decide)) = 0
            · have hprod : (d.prod fun w k ↦
                  (if w = w2Sub 0 3 (by decide) then (0 : MvPolynomial NonTop4 K) else X w) ^ k) =
                  monomial d 1 := by
                rw [monomial_eq, C_1, one_mul]
                refine Finsupp.prod_congr fun w hw ↦ ?_
                have hne : w ≠ w2Sub 0 3 (by decide) := fun he ↦
                  (Finsupp.mem_support_iff.mp hw) (he ▸ hdw)
                simp [hne]
              rw [MvPolynomial.algebraMap_eq, hprod, C_mul_monomial, mul_one, coeff_monomial]
              exact ite_eq_right_iff.mpr fun hdm ↦ by
                rw [← hdm] at hmpos; omega
            · have hmem : w2Sub 0 3 (by decide) ∈ d.support := Finsupp.mem_support_iff.mpr hdw
              have hprod0 : (d.prod fun w k ↦
                  (if w = w2Sub 0 3 (by decide) then (0 : MvPolynomial NonTop4 K) else X w) ^ k) = 0 := by
                rw [Finsupp.prod]
                refine Finset.prod_eq_zero hmem ?_
                simp [zero_pow hdw]
              rw [hprod0, mul_zero]; rfl
          exact (mem_support_iff.mp hm) hzero
        omega
      exact notMem_vars_of_pderiv_eq_zero_of_deg_le_one hdeg0 hp0 hv
    have hnot1 : w2Sub 0 3 (by decide) ∉ h1.vars := notMem_vars_pderiv_of_degreeOf_le_one hhD_deg
    have hren_fix (f : MvPolynomial NonTop4 K) (hf : w2Sub 0 3 (by decide) ∉ f.vars) (t : NonTop4) :
        rename (fun w ↦ if w = w2Sub 0 3 (by decide) then t else w) f = f := by
      have h1' : rename id f = f := by simp
      conv_rhs => rw [← h1']
      exact rename_eq_of_eq_on_vars fun v hv ↦ by
        simp [show v ≠ w2Sub 0 3 (by decide) from fun he ↦ hf (he ▸ hv)]
    rw [hdecomp, map_add, map_mul, rename_X, hren_fix h0 hnot0 _, hren_fix h1 hnot1 _] at hhD_van2 hhD_van1
    simp only [↓reduceIte] at hhD_van2 hhD_van1
    have hdiff : (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 2 (by decide)) : MvPolynomial NonTop4 K) * h1 = 0 := by
      linear_combination hhD_van1 - hhD_van2
    have hXne : (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 2 (by decide)) : MvPolynomial NonTop4 K) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun v : NonTop4 ↦
        if v = w2Sub 0 1 (by decide) then (1 : K) else 0)) h0
      simp only [map_sub, eval_X, map_zero, ↓reduceIte,
        show w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide) by decide, sub_zero] at hev
      exact one_ne_zero hev
    have hh1_0 : h1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hXne
    have hh0_0 : h0 = 0 := by rw [hh1_0, mul_zero, add_zero] at hhD_van1; exact hhD_van1
    rw [hdecomp, hh0_0, hh1_0, mul_zero, add_zero]
  -- Step 4: Conclude `rename block0Collapse (topASub P) = 0 ∧ rename block0Collapse (topBSub P) = 0`
  have hcomp_b0 : block0Collapse = collapseU1ToU0 ∘ s1Collapse4 := funext block0Collapse_eq_comp
  constructor
  · rw [hcomp_b0, ← rename_rename, hAeq3]
    simp only [map_mul, show rename collapseU1ToU0 h₃ = h_D from rfl, hhD_zero, zero_mul]
  · rw [hcomp_b0, ← rename_rename, hBeq3]
    simp only [map_mul, show rename collapseU1ToU0 h₃ = h_D from rfl, hhD_zero, zero_mul]

/-- **Theorem 7.2 (Leaf `(β)` Case B empty):** Over any infinite field `K`, every `AllDegCandidate`
in Stratum 5c has `y₀` dead on `S₁` (`rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0`). -/
theorem stratum5c_y0_dead_on_s1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) :
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 := by
  by_contra hy0
  obtain ⟨hA, hB⟩ := stratum5c_block0Zero_of_y0_alive h h5c hy0
  exact not_block0Zero h hA hB

/-- **Leaf `(β)` reduced purely to `H₂` (`y₀` dead on `S₁`):** Hypothesis `H₁` of
`LeafBetaBlock0.gapLeafBeta_of_block0_of_y0Dead` is now unconditionally discharged. -/
theorem gapLeafBeta_of_y0Dead [Infinite K]
    (H₂ : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
      rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
      (rename s1Collapse4 (wronskianSub P bSub) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 1 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 2 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 1)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 2)) = 0 ∧
        rename s1Collapse4 (wronskianSub P (w3Sub 3)) = 0) →
      ¬ (rename s1Collapse4 (topASub P) = 0 ∧ rename s1Collapse4 (topBSub P) = 0) → False) :
    GapLeafBeta K :=
  gapLeafBeta_of_block0_of_y0Dead (fun _ h h5c hy0 ↦ stratum5c_block0Zero_of_y0_alive h h5c hy0) H₂

end LeafBetaCaseBEmpty

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
