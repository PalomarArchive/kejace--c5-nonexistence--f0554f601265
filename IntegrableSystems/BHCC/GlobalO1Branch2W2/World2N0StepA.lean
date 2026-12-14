module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0Layer3

/-!
# World II `|N| = 0` Step A: Pure-Scalar Bi-Homogeneous `K_5` Closure (`World2N0StepA.lean`)

This module proves the pure-scalar bi-homogeneous `(dy, dz)` `K_5` edge-algebra closure theorem
`pure_scalar_dy_dz_eq_zero`, which eliminates every nonzero weighted-leading term of `B_top`
in the `(dy, dz)` perturbation on the 5-cube for all degrees `d ≤ 16`.
-/

@[expose] public section

private def maskBit4 (m : Fin 16) (q : Fin 4) : Bool :=
  (m.val / 2 ^ q.val) % 2 == 1

private def witnessOfMask (mQZ mS : Fin 16) : Fin 4 × Fin 4 × Fin 5 × Fin 5 :=
  match (mQZ.val, mS.val) with
  | (3, 3) => (0, 1, 2, 3)
  | (5, 5) => (0, 2, 1, 2)
  | (6, 6) => (1, 2, 0, 1)
  | (7, 3) => (0, 1, 2, 3)
  | (7, 5) => (0, 2, 1, 2)
  | (7, 6) => (1, 2, 0, 1)
  | (7, 7) => (0, 1, 2, 3)
  | (9, 9) => (0, 3, 1, 2)
  | (10, 10) => (1, 3, 2, 3)
  | (11, 3) => (0, 1, 3, 4)
  | (11, 9) => (0, 3, 1, 2)
  | (11, 11) => (0, 1, 3, 4)
  | (12, 12) => (2, 3, 0, 1)
  | (13, 9) => (0, 3, 2, 3)
  | (13, 12) => (2, 3, 0, 1)
  | (13, 13) => (0, 3, 2, 3)
  | (14, 6) => (1, 2, 3, 4)
  | (14, 10) => (1, 3, 2, 3)
  | (14, 12) => (2, 3, 1, 2)
  | (14, 14) => (1, 2, 3, 4)
  | (15, 3) => (0, 1, 2, 3)
  | (15, 5) => (0, 2, 1, 2)
  | (15, 6) => (1, 2, 0, 1)
  | (15, 7) => (0, 1, 2, 3)
  | (15, 9) => (0, 3, 1, 2)
  | (15, 10) => (1, 3, 0, 1)
  | (15, 11) => (0, 1, 2, 3)
  | (15, 12) => (2, 3, 0, 1)
  | (15, 13) => (0, 2, 1, 2)
  | (15, 14) => (1, 2, 0, 1)
  | (15, 15) => (0, 1, 2, 3)
  | _ => (0, 1, 0, 1)

private def checkWitnessMask (mQZ mS : Fin 16) : Bool :=
  let sub := (!maskBit4 mS 0 || maskBit4 mQZ 0) && (!maskBit4 mS 1 || maskBit4 mQZ 1) &&
             (!maskBit4 mS 2 || maskBit4 mQZ 2) && (!maskBit4 mS 3 || maskBit4 mQZ 3)
  let card := (if maskBit4 mS 0 then 1 else 0) + (if maskBit4 mS 1 then 1 else 0) +
              (if maskBit4 mS 2 then 1 else 0) + (if maskBit4 mS 3 then 1 else 0)
  let isEx1 := mQZ.val == 11 && mS.val == 10
  let isEx2 := mQZ.val == 13 && mS.val == 5
  if !(sub && decide (2 ≤ card) && !isEx1 && !isEx2) then true
  else
    let w := witnessOfMask mQZ mS
    let r₁ := w.1; let r₂ := w.2.1; let m₁ := w.2.2.1; let m₂ := w.2.2.2
    let u₁ := m₁.succAbove r₁; let v₁ := m₁.succAbove r₂
    let u₂ := m₂.succAbove r₁; let v₂ := m₂.succAbove r₂
    let okQ (q : Fin 4) : Bool :=
      if maskBit4 mQZ q && decide (q ≠ r₁) && decide (q ≠ r₂) then
        maskBit4 mQZ (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 (m₁.succAbove q) m₁) &&
        maskBit4 mQZ (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 (m₂.succAbove q) m₂)
      else true
    decide (r₁ < r₂) && maskBit4 mS r₁ && maskBit4 mS r₂ && decide (m₁ ≠ m₂) &&
    decide (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 u₁ v₁ = IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 u₂ v₂) &&
    decide (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 v₁ u₁ = IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 v₂ u₂) &&
    maskBit4 mQZ (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 u₁ v₁) &&
    maskBit4 mQZ (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 v₁ u₁) &&
    decide (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 u₁ m₁ ≠ IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 u₂ m₂) &&
    decide (IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 v₁ m₁ ≠ IntegrableSystems.BHCC.GlobalO1Branch2W2.slot5 v₂ m₂) &&
    okQ 0 && okQ 1 && okQ 2 && okQ 3

private theorem comb_checkWitnessMask_all : ∀ mQZ mS : Fin 16, checkWitnessMask mQZ mS = true := by
  decide

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section CombDecide

private theorem comb_inStar5_mkEdge5_false (i j : Fin 5) (hij : i ≠ j) (q : Fin 4) (hq : q ≠ slot5 i j) :
    inStar5 (i.succAbove q) (mkEdge5 i j hij) = false := by decide +revert

private theorem comb_upEdge5_eq_starEdge5_1 (m : Fin 5) (p : Pair4) :
    upEdge5 m p = starEdge5 (m.succAbove p.val.1) (slot5 (m.succAbove p.val.1) (m.succAbove p.val.2)) := by
  decide +revert

private theorem comb_upEdge5_eq_starEdge5_2 (m : Fin 5) (p : Pair4) :
    upEdge5 m p = starEdge5 (m.succAbove p.val.2) (slot5 (m.succAbove p.val.2) (m.succAbove p.val.1)) := by
  decide +revert

private theorem comb_inStar5_upEdge5_false (m : Fin 5) (p : Pair4) (q : Fin 4)
    (hq1 : q ≠ p.val.1) (hq2 : q ≠ p.val.2) :
    inStar5 (m.succAbove q) (upEdge5 m p) = false := by decide +revert

private theorem comb_inStar5_upEdge5_iff (m j : Fin 5) (hmj : m ≠ j) (p : Pair4) :
    (!inStar5 m (upEdge5 j p)) = true ↔ decide (p.val.1 ≠ slot5 j m ∧ p.val.2 ≠ slot5 j m) = true := by
  decide +revert

private theorem comb_pair4_miss_of_ne_mkPair4 (v₁ v₂ : Fin 4) (hne : v₁ ≠ v₂) (p : Pair4) (hp : p ≠ mkPair4 v₁ v₂ hne) :
    (p.val.1 ≠ v₁ ∧ p.val.2 ≠ v₁) ∨ (p.val.1 ≠ v₂ ∧ p.val.2 ≠ v₂) := by decide +revert

private theorem comb_exists_mkEdge5_slots (q r : Fin 4) (hqr : q ≠ r) :
    ∃ i j : Fin 5, ∃ hij : i ≠ j, slot5 i j = q ∧ slot5 j i = r := by decide +revert

private theorem comb_succ_ne_castSucc (q : Fin 4) : q.succ ≠ q.castSucc := by decide +revert
private theorem comb_slot5_succ_castSucc (q : Fin 4) : slot5 q.succ q.castSucc = q := by decide +revert
private theorem comb_slot5_castSucc_succ (q : Fin 4) : slot5 q.castSucc q.succ = q := by decide +revert

private theorem comb_inStar5_castSucc_starEdge5_succ (q q' : Fin 4) (hqq' : q' ≠ q) :
    inStar5 q.castSucc (starEdge5 q.succ q') = false := by decide +revert

private theorem comb_inStar5_succ_starEdge5_castSucc (q q' : Fin 4) (hqq' : q' ≠ q) :
    inStar5 q.succ (starEdge5 q.castSucc q') = false := by decide +revert

private theorem comb_inStar5_castSucc_upEdge5_succ (q : Fin 4) (p : Pair4) (hp : p.val.1 = q ∨ p.val.2 = q) :
    inStar5 q.castSucc (upEdge5 q.succ p) = true := by decide +revert

private theorem comb_inStar5_succ_upEdge5_castSucc (q : Fin 4) (p : Pair4) (hp : p.val.1 = q ∨ p.val.2 = q) :
    inStar5 q.succ (upEdge5 q.castSucc p) = true := by decide +revert

private theorem comb_exists_m_miss_ey (q : Fin 4) (p_y : Pair4) (hp : p_y.val.1 ≠ q ∧ p_y.val.2 ≠ q) :
    ∃ m : Fin 5, m ≠ q.succ ∧ m ≠ q.castSucc ∧ inStar5 m (upEdge5 q.castSucc p_y) = false := by decide +revert

private theorem comb_inStar5_succ_upEdge5_castSucc_false (q : Fin 4) (p_y : Pair4) (hp : p_y.val.1 ≠ q ∧ p_y.val.2 ≠ q) :
    inStar5 q.succ (upEdge5 q.castSucc p_y) = false := by decide +revert

private theorem comb_inStar5_castSucc_mkEdge5_succ_castSucc (q : Fin 4) :
    inStar5 q.castSucc (mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q)) = true := by decide +revert

private theorem comb_inStar5_succ_mkEdge5_succ_castSucc (q : Fin 4) :
    inStar5 q.succ (mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q)) = true := by decide +revert

private theorem comb_exists_pm_mkEdge5 (q : Fin 4) (m : Fin 5) (hmi : m ≠ q.succ) (hmj : m ≠ q.castSucc) :
    ∃ p_m : Pair4, upEdge5 m p_m = mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q) := by decide +revert

private theorem comb_inStar5_m_mkEdge5_false (q : Fin 4) (m : Fin 5) (hmi : m ≠ q.succ) (hmj : m ≠ q.castSucc) :
    inStar5 m (mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q)) = false := by decide +revert

private theorem comb_inStar5_succAbove_ey_true (q : Fin 4) (p_y : Pair4) (hp : p_y.val.1 ≠ q ∧ p_y.val.2 ≠ q)
    (m : Fin 5) (hmi : m ≠ q.succ) (hmj : m ≠ q.castSucc) (hm_ey : inStar5 m (upEdge5 q.castSucc p_y) = false)
    (r : Fin 4) (hmr : m.succAbove r ≠ q.succ ∧ m.succAbove r ≠ q.castSucc) :
    inStar5 (m.succAbove r) (upEdge5 q.castSucc p_y) = true := by decide +revert

private theorem comb_upEdge5_succ_val1_ne (q : Fin 4) (p₀ : Pair4) (hp : p₀.val.1 ≠ q ∧ p₀.val.2 ≠ q) :
    (upEdge5 q.succ p₀).val.1 ≠ q.succ ∧ (upEdge5 q.succ p₀).val.1 ≠ q.castSucc := by decide +revert

private theorem comb_upEdge5_succ_val2_ne (q : Fin 4) (p₀ : Pair4) (hp : p₀.val.1 ≠ q ∧ p₀.val.2 ≠ q) :
    (upEdge5 q.succ p₀).val.2 ≠ q.succ ∧ (upEdge5 q.succ p₀).val.2 ≠ q.castSucc := by decide +revert

private theorem comb_inStar5_m_upEdge5_false_of_miss (m j : Fin 5) (hmj : m ≠ j) (p_y : Pair4)
    (h : p_y.val.1 ≠ slot5 j m ∧ p_y.val.2 ≠ slot5 j m) :
    inStar5 m (upEdge5 j p_y) = false := by decide +revert

private theorem comb_inStar5_castSucc_upEdge5_succ_false (q : Fin 4) (p₀ : Pair4) (hp : p₀.val.1 ≠ q ∧ p₀.val.2 ≠ q) :
    inStar5 q.castSucc (upEdge5 q.succ p₀) = false := by decide +revert

private theorem comb_succAbove_pm_1_mem (q : Fin 4) (m : Fin 5) (hmi : m ≠ q.succ) (hmj : m ≠ q.castSucc)
    (p_m : Pair4) (hpm : (upEdge5 m p_m).val.1 = (mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q)).val.1) :
    m.succAbove p_m.val.1 = q.succ ∨ m.succAbove p_m.val.1 = q.castSucc := by decide +revert

private theorem comb_succAbove_pm_2_mem (q : Fin 4) (m : Fin 5) (hmi : m ≠ q.succ) (hmj : m ≠ q.castSucc)
    (p_m : Pair4) (hpm : (upEdge5 m p_m).val.2 = (mkEdge5 q.succ q.castSucc (comb_succ_ne_castSucc q)).val.2) :
    m.succAbove p_m.val.2 = q.succ ∨ m.succAbove p_m.val.2 = q.castSucc := by decide +revert

private theorem comb_inStar5_succAbove_starEdge5_false (m : Fin 5) (q₁ q₂ : Fin 4) (hne : q₁ ≠ q₂) :
    inStar5 (m.succAbove q₂) (starEdge5 m q₁) = false := by decide +revert

private theorem comb_slot5_1_succAbove (q : Fin 4) (hq0 : q ≠ 0) :
    slot5 ((1 : Fin 5).succAbove q) 1 = 1 := by decide +revert

private theorem comb_starEdge5_2_ne (q : Fin 4) (hq1 : q ≠ 1) :
    starEdge5 ((2 : Fin 5).succAbove q) 1 ≠ starEdge5 2 1 := by decide +revert

private theorem comb_pair4_star0_no03 (p : Pair4) (h0 : p.val.1 = 0 ∨ p.val.2 = 0)
    (hne : p ≠ ⟨(0, 3), by decide⟩) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ := by decide +revert

private theorem comb_inStar5_4_upEdge5_p01 (j : Fin 5) (hj4 : j ≠ 4) :
    inStar5 4 (upEdge5 j ⟨(0, 1), by decide⟩) = false := by decide +revert

private theorem comb_inStar5_4_upEdge5_p02 (j : Fin 5) (hj4 : j ≠ 4) :
    inStar5 4 (upEdge5 j ⟨(0, 2), by decide⟩) = false := by decide +revert

private theorem comb_exists_q_upEdge5_4_p02 (j : Fin 5) (htr : inStar5 j (upEdge5 4 ⟨(0, 2), by decide⟩) = true) :
    ∃ q : Fin 4, upEdge5 4 ⟨(0, 2), by decide⟩ = starEdge5 j q := by decide +revert

private theorem comb_slot5_succAbove (m : Fin 5) (q : Fin 4) :
    slot5 m (m.succAbove q) = q := by decide +revert

private theorem comb_starEdge5_eq_mkEdge5_succAbove (m : Fin 5) (q : Fin 4) :
    starEdge5 m q = mkEdge5 (m.succAbove q) m (Fin.succAbove_ne m q) := by decide +revert

private theorem comb_starEdge5_eq_mkEdge5_symm (m : Fin 5) (q : Fin 4) :
    starEdge5 m q = mkEdge5 m (m.succAbove q) (Fin.succAbove_ne m q).symm := by decide +revert

private theorem comb_starEdge5_symm_succAbove (m : Fin 5) (w : Fin 4) :
    starEdge5 m w = starEdge5 (m.succAbove w) (slot5 (m.succAbove w) m) := by decide +revert

private theorem comb_slot5_0_succAbove (r : Fin 4) : slot5 ((0 : Fin 5).succAbove r) 0 = 0 := by decide +revert
private theorem comb_slot5_4_succAbove (r : Fin 4) : slot5 ((4 : Fin 5).succAbove r) 4 = 3 := by decide +revert
private theorem comb_slot5_2_succAbove (r : Fin 4) :
    slot5 ((2 : Fin 5).succAbove r) 2 = 1 ∨ slot5 ((2 : Fin 5).succAbove r) 2 = 2 := by decide +revert

private theorem comb_revEdge5_upEdge5 (i : Fin 5) (p : Pair4) :
    revEdge5 (upEdge5 i p) = upEdge5 (Fin.rev i) (revPair4 p) := by decide +revert

private theorem comb_revEdge5_starEdge5 (i : Fin 5) (q : Fin 4) :
    revEdge5 (starEdge5 i q) = starEdge5 (Fin.rev i) (Fin.rev q) := by decide +revert

private theorem comb_rev_succAbove (i : Fin 5) (q : Fin 4) :
    Fin.rev (i.succAbove q) = (Fin.rev i).succAbove (Fin.rev q) := by decide +revert

private theorem comb_revPair4_invol (p : Pair4) : revPair4 (revPair4 p) = p := by decide +revert

private theorem comb_witness_table_inQZ_mask (mQZ mS : Fin 16)
    (hsub : ∀ q : Fin 4, maskBit4 mS q = true → maskBit4 mQZ q = true)
    (hcard : 2 ≤ (if maskBit4 mS 0 then 1 else 0) + (if maskBit4 mS 1 then 1 else 0) +
                 (if maskBit4 mS 2 then 1 else 0) + (if maskBit4 mS 3 then 1 else 0))
    (hne1 : ¬ (mQZ.val = 11 ∧ mS.val = 10))
    (hne2 : ¬ (mQZ.val = 13 ∧ mS.val = 5)) :
    let w := witnessOfMask mQZ mS
    let r₁ := w.1
    let r₂ := w.2.1
    let m₁ := w.2.2.1
    let m₂ := w.2.2.2
    r₁ < r₂ ∧ maskBit4 mS r₁ = true ∧ maskBit4 mS r₂ = true ∧ m₁ ≠ m₂ ∧
      slot5 (m₁.succAbove r₁) (m₁.succAbove r₂) = slot5 (m₂.succAbove r₁) (m₂.succAbove r₂) ∧
      slot5 (m₁.succAbove r₂) (m₁.succAbove r₁) = slot5 (m₂.succAbove r₂) (m₂.succAbove r₁) ∧
      maskBit4 mQZ (slot5 (m₁.succAbove r₁) (m₁.succAbove r₂)) = true ∧
      maskBit4 mQZ (slot5 (m₁.succAbove r₂) (m₁.succAbove r₁)) = true ∧
      slot5 (m₁.succAbove r₁) m₁ ≠ slot5 (m₂.succAbove r₁) m₂ ∧
      slot5 (m₁.succAbove r₂) m₁ ≠ slot5 (m₂.succAbove r₂) m₂ ∧
      (∀ q : Fin 4, maskBit4 mQZ q = true → q ≠ r₁ → q ≠ r₂ →
        maskBit4 mQZ (slot5 (m₁.succAbove q) m₁) = true ∧
        maskBit4 mQZ (slot5 (m₂.succAbove q) m₂) = true) := by
  have hchk := comb_checkWitnessMask_all mQZ mS
  have hsubB : ((!maskBit4 mS 0 || maskBit4 mQZ 0) && (!maskBit4 mS 1 || maskBit4 mQZ 1) &&
      (!maskBit4 mS 2 || maskBit4 mQZ 2) && (!maskBit4 mS 3 || maskBit4 mQZ 3)) = true := by
    have hq : ∀ q : Fin 4, (!maskBit4 mS q || maskBit4 mQZ q) = true := fun q ↦ by
      cases hs : maskBit4 mS q
      · rfl
      · simp [hsub q hs]
    simp [hq 0, hq 1, hq 2, hq 3]
  have hex1 : (mQZ.val == 11 && mS.val == 10) = false := by
    cases h : (mQZ.val == 11 && mS.val == 10)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hne1
  have hex2 : (mQZ.val == 13 && mS.val == 5) = false := by
    cases h : (mQZ.val == 13 && mS.val == 5)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hne2
  unfold checkWitnessMask at hchk
  simp only [hsubB, decide_eq_true hcard, hex1, hex2, Bool.not_false, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hq0⟩, hq1⟩, hq2⟩, hq3⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun q hmq hqr1 hqr2 ↦ ?_⟩
  fin_cases q
  · change maskBit4 mQZ 0 = true at hmq; change (0 : Fin 4) ≠ _ at hqr1 hqr2
    simp [hmq, hqr1, hqr2] at hq0; exact hq0
  · change maskBit4 mQZ 1 = true at hmq; change (1 : Fin 4) ≠ _ at hqr1 hqr2
    simp [hmq, hqr1, hqr2] at hq1; exact hq1
  · change maskBit4 mQZ 2 = true at hmq; change (2 : Fin 4) ≠ _ at hqr1 hqr2
    simp [hmq, hqr1, hqr2] at hq2; exact hq2
  · change maskBit4 mQZ 3 = true at hmq; change (3 : Fin 4) ≠ _ at hqr1 hqr2
    simp [hmq, hqr1, hqr2] at hq3; exact hq3

end CombDecide

section PureScalarKill

variable {K : Type*} [Field K]

private theorem coeff_X_mul_ite {σ : Type*} (v : σ) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (X v * P).coeff m = if 1 ≤ m v then P.coeff (m - Finsupp.single v 1) else 0 := by
  classical
  conv_lhs => rw [P.as_sum, Finset.mul_sum, coeff_sum]
  by_cases h : 1 ≤ m v
  · rw [if_pos h]
    let m' : σ →₀ ℕ := m - Finsupp.single v 1
    have hm : Finsupp.single v 1 + m' = m := by
      ext u; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hu
      · subst hu; omega
      · simp
    have hiff : ∀ s : σ →₀ ℕ, Finsupp.single v 1 + s = m ↔ s = m' := fun s ↦
      ⟨fun heq ↦ by rw [← hm] at heq; exact add_left_cancel heq, fun heq ↦ by rw [heq, hm]⟩
    by_cases hmem : m' ∈ P.support
    · rw [Finset.sum_eq_single m']
      · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial, if_pos hm]
      · intro s _ hne
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial,
          if_neg (fun heq ↦ hne ((hiff s).mp heq))]
      · intro hnot; exact absurd hmem hnot
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial,
        if_neg (fun heq ↦ hmem ((hiff s).mp heq ▸ hs))]
  · rw [if_neg h]
    have hm0 : m v = 0 := by omega
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial, if_neg]
    intro heq
    have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) heq
    simp [hm0] at hv

private theorem eval₂_C_eval₂_C {σ τ υ : Type*} (f : τ → MvPolynomial σ K)
    (g : υ → MvPolynomial τ K) (P : MvPolynomial υ K) :
    eval₂ C f (eval₂ C g P) = eval₂ C (fun u ↦ eval₂ C f (g u)) P := by
  have h := MvPolynomial.eval₂_comp_left (eval₂Hom C f) C g P
  have hc : (eval₂Hom C f).comp C = C := by ext c; simp
  rw [coe_eval₂Hom, hc] at h
  exact h

/-- The 20 edge variables `(dy : Edge5, dz : Edge5)`. -/
abbrev Var20 := Edge5 ⊕ Edge5

/-- The 14 upper-face variables `(dy_{star} : Fin 4, dz_{K₅\{i}} : Pair4, Z : Fin 4)`. -/
abbrev Var14 := Fin 4 ⊕ (Pair4 ⊕ Fin 4)

/-- Substitution map sending `P₀ : MvPolynomial Var10 K` to `Z_j : MvPolynomial Var20 K`. -/
def zEvalMap (j : Fin 5) : Var10 → MvPolynomial Var20 K
  | Sum.inl p => X (Sum.inl (upEdge5 j p))
  | Sum.inr q => X (Sum.inr (starEdge5 j q))

/-- `Z_j(dy, dz) = P₀(dy_{K₅\{j}}, dz_{star(j)})`. -/
def zPoly (P₀ : MvPolynomial Var10 K) (j : Fin 5) : MvPolynomial Var20 K :=
  eval₂ C (zEvalMap j) P₀

/-- Substitution map sending `F : MvPolynomial Var14 K` to `Q_i : MvPolynomial Var20 K`. -/
def upperEvalMap (P₀ : MvPolynomial Var10 K) (i : Fin 5) : Var14 → MvPolynomial Var20 K
  | Sum.inl q => X (Sum.inl (starEdge5 i q))
  | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
  | Sum.inr (Sum.inr q) => zPoly P₀ (i.succAbove q)

/-- `Q_i(dy, dz) = F(dy_{star(i)}, dz_{K₅\{i}}, Z_{skip(i)})`. -/
def upperPoly (P₀ : MvPolynomial Var10 K) (F : MvPolynomial Var14 K) (i : Fin 5) :
    MvPolynomial Var20 K :=
  eval₂ C (upperEvalMap P₀ i) F

/-- Pure `(dy_{star}, dz_{K₅\{i}})` embedding of a `Z`-free polynomial `F : MvPolynomial Var14 K`
at face `i : Fin 5` (sending `Z`-slots to `0`). -/
def pureUpperMap (i : Fin 5) : Var14 → MvPolynomial Var20 K
  | Sum.inl q => X (Sum.inl (starEdge5 i q))
  | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
  | Sum.inr (Sum.inr _) => 0

/-! ### 1. Subset-Degree (`scalePoly`) & Basic `MvPolynomial` Helpers -/

/-- Scale all variables in a finite set `S` by `Polynomial.X`, producing a univariate polynomial
over `MvPolynomial σ K` whose `natDegree` is the total `S`-degree of `P`. -/
def scalePoly {σ : Type*} [DecidableEq σ] (S : Finset σ) :
    MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun u ↦ if u ∈ S then Polynomial.C (X u) * Polynomial.X else Polynomial.C (X u))

/-- Total degree of `P` in the subset of variables `S`. -/
def subDeg {σ : Type*} [DecidableEq σ] (S : Finset σ) (P : MvPolynomial σ K) : ℕ :=
  (scalePoly S P).natDegree

private theorem scalePoly_monomial {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (m : σ →₀ ℕ) (c : K) :
    scalePoly S (monomial m c) =
      Polynomial.C (monomial m c) * Polynomial.X ^ (∑ u ∈ S, m u) := by
  classical
  unfold scalePoly
  rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, monomial_eq, map_mul, mul_assoc]
  congr 1
  have hprod : (m.prod fun u d ↦
      (if u ∈ S then Polynomial.C (X u : MvPolynomial σ K) * Polynomial.X else Polynomial.C (X u)) ^ d) =
      (m.prod fun u d ↦ Polynomial.C ((X u : MvPolynomial σ K) ^ d)) *
        (m.prod fun u d ↦ (if u ∈ S then (Polynomial.X : Polynomial (MvPolynomial σ K)) else 1) ^ d) := by
    rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp [mul_pow, ← map_pow]
  rw [hprod]
  have h1 : (m.prod fun u d ↦ Polynomial.C ((X u : MvPolynomial σ K) ^ d)) =
      Polynomial.C (m.prod fun u d ↦ (X u : MvPolynomial σ K) ^ d) := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
  have h2 : (m.prod fun u d ↦ (if u ∈ S then (Polynomial.X : Polynomial (MvPolynomial σ K)) else 1) ^ d) =
      Polynomial.X ^ (∑ u ∈ S, m u) := by
    rw [Finsupp.prod]
    have hsplit : (∏ u ∈ m.support, (if u ∈ S then (Polynomial.X : Polynomial (MvPolynomial σ K)) else 1) ^ m u) =
        ∏ u ∈ m.support ∩ S, (Polynomial.X : Polynomial (MvPolynomial σ K)) ^ m u := by
      rw [← Finset.prod_filter_mul_prod_filter_not m.support (· ∈ S)]
      have hfilt : m.support.filter (· ∈ S) = m.support ∩ S := by ext u; simp
      have h1' : (∏ u ∈ m.support.filter (· ∈ S), (if u ∈ S then (Polynomial.X : Polynomial (MvPolynomial σ K)) else 1) ^ m u) =
          ∏ u ∈ m.support ∩ S, (Polynomial.X : Polynomial (MvPolynomial σ K)) ^ m u := by
        rw [hfilt]; refine Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_inter.mp hu).2]
      have h2' : (∏ u ∈ m.support.filter (fun x ↦ ¬ x ∈ S), (if u ∈ S then (Polynomial.X : Polynomial (MvPolynomial σ K)) else 1) ^ m u) = 1 :=
        Finset.prod_eq_one fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      rw [h1', h2', mul_one]
    rw [hsplit, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.sum_subset Finset.inter_subset_right]
    intro u hu hnot
    have : u ∉ m.support := fun hm ↦ hnot (Finset.mem_inter.mpr ⟨hm, hu⟩)
    exact Finsupp.notMem_support_iff.mp this
  rw [h1, h2]

private theorem coeff_scalePoly {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (P : MvPolynomial σ K) (k : ℕ) :
    (scalePoly S P).coeff k =
      ∑ m ∈ P.support.filter (fun m ↦ ∑ u ∈ S, m u = k), monomial m (P.coeff m) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hterm (m : σ →₀ ℕ) :
      (scalePoly S (monomial m (P.coeff m))).coeff k =
        if ∑ u ∈ S, m u = k then monomial m (P.coeff m) else 0 := by
    rw [scalePoly_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : ∑ u ∈ S, m u = k
    · simp [h1]
    · have h2 : k ≠ ∑ u ∈ S, m u := Ne.symm h1
      simp [h1, h2]
  simp_rw [hterm]
  rw [← Finset.sum_filter]

private theorem scalePoly_eq_zero_iff {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (P : MvPolynomial σ K) :
    scalePoly S P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext m
    have hk := congrArg (fun Q ↦ (Q.coeff (∑ u ∈ S, m u)).coeff m) h
    rw [Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, coeff_scalePoly, coeff_sum] at hk
    have hsum : (∑ s ∈ P.support.filter (fun s ↦ ∑ u ∈ S, s u = ∑ u ∈ S, m u),
        (monomial s (P.coeff s)).coeff m) = P.coeff m := by
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro s _ hne; simp [coeff_monomial, hne]
        · intro hnot
          have hmem : m ∈ P.support.filter (fun s ↦ ∑ u ∈ S, s u = ∑ u ∈ S, m u) :=
            Finset.mem_filter.mpr ⟨hm, rfl⟩
          exact absurd hmem hnot
      · rw [notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne : s ≠ m := fun heq ↦ hm (heq ▸ (Finset.mem_filter.mp hs).1)
        simp [coeff_monomial, hne]
    rw [hsum] at hk
    simpa using hk
  · intro h; simp [h]

private theorem subDeg_eq_sup {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (P : MvPolynomial σ K) :
    subDeg S P = P.support.sup (fun m ↦ ∑ u ∈ S, m u) := by
  classical
  unfold subDeg
  by_cases hP : P = 0
  · subst hP; simp
  · apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_scalePoly]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hle : ∑ u ∈ S, m u ≤ P.support.sup (fun m ↦ ∑ u ∈ S, m u) :=
        Finset.le_sup (f := fun m ↦ ∑ u ∈ S, m u) (Finset.mem_filter.mp hm).1
      have heq := (Finset.mem_filter.mp hm).2
      omega
    · refine Finset.sup_le fun m hm ↦ ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      intro h0
      have hcm := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff m) h0
      rw [coeff_scalePoly, coeff_sum, AddMonoidAlgebra.coeff_zero] at hcm
      rw [Finset.sum_eq_single m] at hcm
      · simp at hcm; exact mem_support_iff.mp hm hcm
      · intro s _ hne; simp [coeff_monomial, hne]
      · intro hnot
        have hmem : m ∈ P.support.filter (fun s ↦ ∑ u ∈ S, s u = ∑ u ∈ S, m u) :=
          Finset.mem_filter.mpr ⟨hm, rfl⟩
        exact absurd hmem hnot

private theorem subDeg_mul {σ : Type*} [DecidableEq σ] (S : Finset σ)
    {A B : MvPolynomial σ K} (hA : A ≠ 0) (hB : B ≠ 0) :
    subDeg S (A * B) = subDeg S A + subDeg S B := by
  unfold subDeg
  rw [map_mul]
  exact Polynomial.natDegree_mul ((scalePoly_eq_zero_iff S A).not.mpr hA)
    ((scalePoly_eq_zero_iff S B).not.mpr hB)

private theorem subDeg_singleton {σ : Type*} [DecidableEq σ] (x : σ) (P : MvPolynomial σ K) :
    subDeg {x} P = P.degreeOf x := by
  rw [subDeg_eq_sup, degreeOf_eq_sup]; simp

private theorem degreeOf_mul_eq' {σ : Type*} [DecidableEq σ] (x : σ)
    {A B : MvPolynomial σ K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).degreeOf x = A.degreeOf x + B.degreeOf x := by
  rw [← subDeg_singleton, ← subDeg_singleton, ← subDeg_singleton]
  exact subDeg_mul {x} hA hB

private theorem degreeOf_eq_zero_of_mul_eq_zero' {σ : Type*} [DecidableEq σ] (x : σ)
    {A B : MvPolynomial σ K} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : (A * B).degreeOf x = 0) :
    A.degreeOf x = 0 ∧ B.degreeOf x = 0 := by
  rw [degreeOf_mul_eq' x hA hB] at h; omega

private theorem subDeg_eq_zero_iff {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (P : MvPolynomial σ K) :
    subDeg S P = 0 ↔ ∀ u ∈ S, P.degreeOf u = 0 := by
  rw [subDeg_eq_sup]
  constructor
  · intro h u hu
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    have hle : m u ≤ ∑ v ∈ S, m v := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
    have hsup : ∑ v ∈ S, m v ≤ P.support.sup (fun m ↦ ∑ v ∈ S, m v) :=
      Finset.le_sup (f := fun m ↦ ∑ v ∈ S, m v) hm
    omega
  · intro h
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    refine Nat.le_of_eq (Finset.sum_eq_zero fun u hu ↦ ?_)
    have hle := monomial_le_degreeOf u hm
    rw [h u hu] at hle; omega

private theorem scalePoly_eq_C_of_subDeg_zero {σ : Type*} [DecidableEq σ] (S : Finset σ)
    {P : MvPolynomial σ K} (h : subDeg S P = 0) :
    scalePoly S P = Polynomial.C P := by
  refine Polynomial.ext fun k ↦ ?_
  rw [coeff_scalePoly, Polynomial.coeff_C]
  split_ifs with hk
  · subst hk
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext m; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hm
    have hle : ∑ u ∈ S, m u ≤ subDeg S P := by
      rw [subDeg_eq_sup]; exact Finset.le_sup (f := fun m ↦ ∑ u ∈ S, m u) hm
    omega
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hle : ∑ u ∈ S, m u ≤ subDeg S P := by
      rw [subDeg_eq_sup]; exact Finset.le_sup (f := fun m ↦ ∑ u ∈ S, m u) (Finset.mem_filter.mp hm).1
    have heq := (Finset.mem_filter.mp hm).2
    omega

/-- **Three-Term Subset-Degree Kill Lemma:**
Suppose `F_S, H₁, H₂` have zero `S`-degree (`subDeg S = 0`) and `F_S * G_u * G_v + H₁ * G_u + H₂ * G_v = 0`
with `G_u ≠ 0, G_v ≠ 0`:
1. If `1 ≤ subDeg S G_u` and `1 ≤ subDeg S G_v`, then `F_S = 0`.
2. If `subDeg S G_u = 0` and `1 ≤ subDeg S G_v`, then `H₁ = 0` and `H₂ = -(F_S * G_u)`.
3. If `1 ≤ subDeg S G_u` and `subDeg S G_v = 0`, then `H₂ = 0` and `H₁ = -(F_S * G_v)`. -/
private theorem three_term_subDeg_kill {σ : Type*} [DecidableEq σ] (S : Finset σ)
    {F_S H₁ H₂ G_u G_v : MvPolynomial σ K}
    (hF : subDeg S F_S = 0) (hH₁ : subDeg S H₁ = 0) (hH₂ : subDeg S H₂ = 0)
    (hGu : G_u ≠ 0) (hGv : G_v ≠ 0)
    (heq : F_S * G_u * G_v + H₁ * G_u + H₂ * G_v = 0) :
    (1 ≤ subDeg S G_u → 1 ≤ subDeg S G_v → F_S = 0) ∧
    (subDeg S G_u = 0 → 1 ≤ subDeg S G_v → H₁ = 0 ∧ H₂ = -(F_S * G_u)) ∧
    (1 ≤ subDeg S G_u → subDeg S G_v = 0 → H₂ = 0 ∧ H₁ = -(F_S * G_v)) := by
  have hsc : Polynomial.C F_S * scalePoly S G_u * scalePoly S G_v +
      Polynomial.C H₁ * scalePoly S G_u + Polynomial.C H₂ * scalePoly S G_v = 0 := by
    have h0 := congrArg (scalePoly S) heq
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_zero,
      scalePoly_eq_C_of_subDeg_zero S hF, scalePoly_eq_C_of_subDeg_zero S hH₁,
      scalePoly_eq_C_of_subDeg_zero S hH₂] at h0
    exact h0
  have hGu_sc : scalePoly S G_u ≠ 0 := (scalePoly_eq_zero_iff S G_u).not.mpr hGu
  have hGv_sc : scalePoly S G_v ≠ 0 := (scalePoly_eq_zero_iff S G_v).not.mpr hGv
  refine ⟨fun ha hb ↦ ?_, fun ha hb ↦ ?_, fun ha hb ↦ ?_⟩
  · by_contra hFne
    have hCne : (Polynomial.C F_S : Polynomial (MvPolynomial σ K)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hFne
    have hprod_ne : Polynomial.C F_S * scalePoly S G_u * scalePoly S G_v ≠ 0 :=
      mul_ne_zero (mul_ne_zero hCne hGu_sc) hGv_sc
    have hd_prod : (Polynomial.C F_S * scalePoly S G_u * scalePoly S G_v).natDegree =
        subDeg S G_u + subDeg S G_v := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hCne hGu_sc) hGv_sc,
        Polynomial.natDegree_mul hCne hGu_sc, Polynomial.natDegree_C, zero_add]; rfl
    have hd_H1 : (Polynomial.C H₁ * scalePoly S G_u).natDegree ≤ subDeg S G_u :=
      (Polynomial.natDegree_mul_le).trans (by simp [subDeg])
    have hd_H2 : (Polynomial.C H₂ * scalePoly S G_v).natDegree ≤ subDeg S G_v :=
      (Polynomial.natDegree_mul_le).trans (by simp [subDeg])
    have hsum_deg : (Polynomial.C H₁ * scalePoly S G_u + Polynomial.C H₂ * scalePoly S G_v).natDegree <
        (Polynomial.C F_S * scalePoly S G_u * scalePoly S G_v).natDegree := by
      have hle := Polynomial.natDegree_add_le (Polynomial.C H₁ * scalePoly S G_u) (Polynomial.C H₂ * scalePoly S G_v)
      omega
    have hneg : Polynomial.C F_S * scalePoly S G_u * scalePoly S G_v =
        -(Polynomial.C H₁ * scalePoly S G_u + Polynomial.C H₂ * scalePoly S G_v) := by
      linear_combination hsc
    rw [hneg, Polynomial.natDegree_neg] at hsum_deg
    exact lt_irrefl _ hsum_deg
  · have hsc' : Polynomial.C (F_S * G_u + H₂) * scalePoly S G_v + Polynomial.C (H₁ * G_u) = 0 := by
      rw [scalePoly_eq_C_of_subDeg_zero S ha] at hsc
      simp only [map_add, map_mul]
      linear_combination hsc
    have hlead : F_S * G_u + H₂ = 0 := by
      by_contra hne
      have hCne : (Polynomial.C (F_S * G_u + H₂) : Polynomial (MvPolynomial σ K)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hne
      have hd1 : (Polynomial.C (F_S * G_u + H₂) * scalePoly S G_v).natDegree = subDeg S G_v := by
        rw [Polynomial.natDegree_mul hCne hGv_sc, Polynomial.natDegree_C, zero_add]; rfl
      have hneg : Polynomial.C (F_S * G_u + H₂) * scalePoly S G_v = -Polynomial.C (H₁ * G_u) := by
        linear_combination hsc'
      have hd0 : (Polynomial.C (F_S * G_u + H₂) * scalePoly S G_v).natDegree = 0 := by
        rw [hneg, Polynomial.natDegree_neg, Polynomial.natDegree_C]
      omega
    have hH2_eq : H₂ = -(F_S * G_u) := by linear_combination hlead
    rw [hlead, map_zero, zero_mul, zero_add] at hsc'
    have hH1G : H₁ * G_u = 0 := Polynomial.C_eq_zero.mp hsc'
    exact ⟨(mul_eq_zero.mp hH1G).resolve_right hGu, hH2_eq⟩
  · have hsc' : Polynomial.C (F_S * G_v + H₁) * scalePoly S G_u + Polynomial.C (H₂ * G_v) = 0 := by
      rw [scalePoly_eq_C_of_subDeg_zero S hb] at hsc
      simp only [map_add, map_mul]
      linear_combination hsc
    have hlead : F_S * G_v + H₁ = 0 := by
      by_contra hne
      have hCne : (Polynomial.C (F_S * G_v + H₁) : Polynomial (MvPolynomial σ K)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hne
      have hd1 : (Polynomial.C (F_S * G_v + H₁) * scalePoly S G_u).natDegree = subDeg S G_u := by
        rw [Polynomial.natDegree_mul hCne hGu_sc, Polynomial.natDegree_C, zero_add]; rfl
      have hneg : Polynomial.C (F_S * G_v + H₁) * scalePoly S G_u = -Polynomial.C (H₂ * G_v) := by
        linear_combination hsc'
      have hd0 : (Polynomial.C (F_S * G_v + H₁) * scalePoly S G_u).natDegree = 0 := by
        rw [hneg, Polynomial.natDegree_neg, Polynomial.natDegree_C]
      omega
    have hH1_eq : H₁ = -(F_S * G_v) := by linear_combination hlead
    rw [hlead, map_zero, zero_mul, zero_add] at hsc'
    have hH2G : H₂ * G_v = 0 := Polynomial.C_eq_zero.mp hsc'
    exact ⟨(mul_eq_zero.mp hH2G).resolve_right hGv, hH1_eq⟩

private theorem degreeOf_eq_zero_iff_pderiv_eq_zero [CharZero K] {σ : Type*}
    (x : σ) (P : MvPolynomial σ K) :
    P.degreeOf x = 0 ↔ pderiv x P = 0 := by
  classical
  constructor
  · intro h
    ext m
    rw [coeff_pderiv]
    by_cases hmem : m + Finsupp.single x 1 ∈ P.support
    · have hle := monomial_le_degreeOf x hmem
      rw [h] at hle
      simp at hle
    · simp [notMem_support_iff.mp hmem]
  · intro h
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    by_contra hne
    have hpos : 0 < m x := Nat.pos_of_ne_zero (by omega)
    let m' : σ →₀ ℕ := m - Finsupp.single x 1
    have hadd : m' + Finsupp.single x 1 = m := by
      ext y
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hy
      · subst hy; omega
      · simp
    have h0 := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff m') h
    rw [coeff_pderiv, hadd, AddMonoidAlgebra.coeff_zero] at h0
    have hm' : (m' x : K) + 1 ≠ 0 := by
      have : ((m' x + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa using this
    exact mem_support_iff.mp hm ((mul_eq_zero.mp h0).resolve_right hm')

private theorem degreeOf_le_one_iff_pderiv_sq_eq_zero [CharZero K] {σ : Type*}
    (x : σ) (P : MvPolynomial σ K) :
    P.degreeOf x ≤ 1 ↔ pderiv x (pderiv x P) = 0 := by
  classical
  constructor
  · intro h
    ext m
    rw [coeff_pderiv, coeff_pderiv]
    by_cases hmem : m + Finsupp.single x 1 + Finsupp.single x 1 ∈ P.support
    · have hle := monomial_le_degreeOf x hmem
      simp at hle; omega
    · simp [notMem_support_iff.mp hmem]
  · intro h
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hgt
    have hge2 : 2 ≤ m x := by omega
    let m' : σ →₀ ℕ := m - Finsupp.single x 2
    have hadd : m' + Finsupp.single x 1 + Finsupp.single x 1 = m := by
      ext y
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hy
      · subst hy; omega
      · simp
    have h0 := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff m') h
    rw [coeff_pderiv, coeff_pderiv, hadd, AddMonoidAlgebra.coeff_zero] at h0
    have h1 : (((m' + Finsupp.single x 1 : σ →₀ ℕ) x : ℕ) : K) + 1 ≠ 0 := by
      have : (((m' + Finsupp.single x 1 : σ →₀ ℕ) x + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa using this
    have h2 : (m' x : K) + 1 ≠ 0 := by
      have : ((m' x + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa using this
    exact mem_support_iff.mp hm ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h2)).resolve_right h1)

/-! ### 2. `zPoly` and `upperPoly` Derivative & Degree Identities -/

private theorem zEvalMap_injective (j : Fin 5) :
    Function.Injective (fun u : Var10 ↦ match u with
      | Sum.inl p => (Sum.inl (upEdge5 j p) : Var20)
      | Sum.inr q => Sum.inr (starEdge5 j q)) := by
  intro u₁ u₂ h
  cases u₁ <;> cases u₂ <;> simp at h
  · exact congrArg Sum.inl (upEdge5_injective j h)
  · exact congrArg Sum.inr (starEdge5_injective j h)

private theorem zPoly_eq_rename (P₀ : MvPolynomial Var10 K) (j : Fin 5) :
    zPoly P₀ j = rename (fun u : Var10 ↦ match u with
      | Sum.inl p => (Sum.inl (upEdge5 j p) : Var20)
      | Sum.inr q => Sum.inr (starEdge5 j q)) P₀ := by
  unfold zPoly
  rw [MvPolynomial.rename_eq_aeval, aeval_def]
  congr 1; funext u; cases u <;> rfl

private theorem zPoly_injective (j : Fin 5) {P₁ P₂ : MvPolynomial Var10 K}
    (h : zPoly P₁ j = zPoly P₂ j) : P₁ = P₂ := by
  rw [zPoly_eq_rename, zPoly_eq_rename] at h
  exact MvPolynomial.rename_injective _ (zEvalMap_injective j) h

private theorem zPoly_eq_zero_iff (j : Fin 5) (P₀ : MvPolynomial Var10 K) :
    zPoly P₀ j = 0 ↔ P₀ = 0 :=
  ⟨fun h ↦ zPoly_injective j (by simpa [zPoly] using h), fun h ↦ by simp [zPoly, h]⟩

private theorem pureUpperMap_eq_rename (i : Fin 5) {F : MvPolynomial Var14 K}
    (hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0) :
    eval₂ C (pureUpperMap i) F =
      eval₂ C (fun u : Fin 4 ⊕ Pair4 ↦ match u with
        | Sum.inl q => (X (Sum.inl (starEdge5 i q)) : MvPolynomial Var20 K)
        | Sum.inr p => X (Sum.inr (upEdge5 i p)))
        (eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Pair4) K)
          | Sum.inr (Sum.inl p) => X (Sum.inr p)
          | Sum.inr (Sum.inr _) => 0) F) := by
  rw [eval₂_C_eval₂_C]
  congr 1; funext u
  cases u with
  | inl q => simp [pureUpperMap]
  | inr u' => cases u' <;> simp [pureUpperMap]

private theorem upperPoly_eq_pureUpper_of_noZ (P₀ : MvPolynomial Var10 K) (i : Fin 5)
    {F : MvPolynomial Var14 K}
    (hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0) :
    upperPoly P₀ F i = eval₂ C (pureUpperMap i) F := by
  unfold upperPoly
  conv_lhs => rw [F.as_sum, eval₂_sum]
  conv_rhs => rw [F.as_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  refine Finsupp.prod_congr fun u hu ↦ ?_
  cases u with
  | inl q => rfl
  | inr u' =>
    cases u' with
    | inl p => rfl
    | inr q =>
      have hle := monomial_le_degreeOf (Sum.inr (Sum.inr q)) hm
      rw [hnoZ q] at hle
      exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)

private theorem pureUpper_injective (i : Fin 5) {F₁ F₂ : MvPolynomial Var14 K}
    (h1 : ∀ q : Fin 4, F₁.degreeOf (Sum.inr (Sum.inr q)) = 0)
    (h2 : ∀ q : Fin 4, F₂.degreeOf (Sum.inr (Sum.inr q)) = 0)
    (heq : eval₂ C (pureUpperMap i) F₁ = eval₂ C (pureUpperMap i) F₂) :
    F₁ = F₂ := by
  let emb : (Fin 4 ⊕ Pair4) → Var20 := fun u ↦ match u with
    | Sum.inl q => Sum.inl (starEdge5 i q)
    | Sum.inr p => Sum.inr (upEdge5 i p)
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ h
    cases u₁ <;> cases u₂ <;> simp [emb] at h
    · exact congrArg Sum.inl (starEdge5_injective i h)
    · exact congrArg Sum.inr (upEdge5_injective i h)
  let proj : Var14 → MvPolynomial (Fin 4 ⊕ Pair4) K := fun u ↦ match u with
    | Sum.inl q => X (Sum.inl q)
    | Sum.inr (Sum.inl p) => X (Sum.inr p)
    | Sum.inr (Sum.inr _) => 0
  rw [pureUpperMap_eq_rename i h1, pureUpperMap_eq_rename i h2] at heq
  have hr : ∀ P : MvPolynomial (Fin 4 ⊕ Pair4) K,
      eval₂ C (fun u ↦ match u with
        | Sum.inl q => (X (Sum.inl (starEdge5 i q)) : MvPolynomial Var20 K)
        | Sum.inr p => X (Sum.inr (upEdge5 i p))) P = rename emb P := fun P ↦ by
    rw [MvPolynomial.rename_eq_aeval, aeval_def]; congr 1; funext u; cases u <;> rfl
  rw [hr, hr] at heq
  have hp := MvPolynomial.rename_injective emb hemb_inj heq
  -- Lift back from `proj` to `Var14` using `h1` and `h2`!
  let lift : (Fin 4 ⊕ Pair4) → MvPolynomial Var14 K := fun u ↦ match u with
    | Sum.inl q => X (Sum.inl q)
    | Sum.inr p => X (Sum.inr (Sum.inl p))
  have hback : ∀ (F : MvPolynomial Var14 K),
      (∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0) →
      eval₂ C lift (eval₂ C proj F) = F := fun F hnoZ ↦ by
    rw [eval₂_C_eval₂_C]
    conv_lhs => rw [F.as_sum, eval₂_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval₂_monomial, monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun u hu ↦ ?_
    cases u with
    | inl q => simp [proj, lift]
    | inr u' =>
      cases u' with
      | inl p => simp [proj, lift]
      | inr q =>
        have hle := monomial_le_degreeOf (Sum.inr (Sum.inr q)) hm
        rw [hnoZ q] at hle
        exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
  rw [← hback F₁ h1, ← hback F₂ h2, hp]

private theorem upperPoly_eq_zero_iff_of_noZ (P₀ : MvPolynomial Var10 K) (i : Fin 5)
    {F : MvPolynomial Var14 K}
    (hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0) :
    upperPoly P₀ F i = 0 ↔ F = 0 := by
  rw [upperPoly_eq_pureUpper_of_noZ P₀ i hnoZ]
  constructor
  · intro h
    exact pureUpper_injective i hnoZ (fun _ ↦ by simp) (by simpa using h)
  · intro h; simp [h]

private theorem pderiv_inr_zPoly_eq_zero {j : Fin 5} {e : Edge5}
    (h : inStar5 j e = false) (P₀ : MvPolynomial Var10 K) :
    pderiv (Sum.inr e) (zPoly P₀ j) = 0 := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly]
  | add p q hp hq => simp only [zPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq, add_zero]
  | mul_X p u ih =>
    simp only [zPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at ih ⊢
    rw [ih, mul_zero, add_zero]
    cases u with
    | inl v => simp [zEvalMap]
    | inr q =>
      have hne : starEdge5 j q ≠ e := fun heq ↦ by
        rw [← heq, inStar5_starEdge5] at h; exact Bool.noConfusion h
      simp [zEvalMap, pderiv_X, Pi.single_eq_of_ne (show (Sum.inr (starEdge5 j q) : Var20) ≠ Sum.inr e from
        fun h' ↦ hne (Sum.inr.inj h'))]

private theorem pderiv_inl_zPoly_eq_zero {j : Fin 5} {e : Edge5}
    (h : inStar5 j e = true) (P₀ : MvPolynomial Var10 K) :
    pderiv (Sum.inl e) (zPoly P₀ j) = 0 := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly]
  | add p q hp hq => simp only [zPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq, add_zero]
  | mul_X p u ih =>
    simp only [zPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul] at ih ⊢
    rw [ih, mul_zero, add_zero]
    cases u with
    | inl v =>
      have hne : upEdge5 j v ≠ e := fun heq ↦ by
        rw [← heq, inStar5_upEdge5_self] at h; exact Bool.noConfusion h
      simp [zEvalMap, pderiv_X, Pi.single_eq_of_ne (show (Sum.inl (upEdge5 j v) : Var20) ≠ Sum.inl e from
        fun h' ↦ hne (Sum.inl.inj h'))]
    | inr q => simp [zEvalMap]

private theorem pderiv_inr_starEdge5_zPoly {j : Fin 5} (r : Fin 4) (P₀ : MvPolynomial Var10 K) :
    pderiv (Sum.inr (starEdge5 j r)) (zPoly P₀ j) = zPoly (pderiv (Sum.inr r) P₀) j := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly]
  | add p q hp hq =>
    simp only [zPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u ih =>
    simp only [zPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add] at ih ⊢
    rw [ih]
    cases u with
    | inl v =>
      simp only [zEvalMap, pderiv_X]
      have h1 : (Sum.inl (upEdge5 j v) : Var20) ≠ Sum.inr (starEdge5 j r) := by simp
      have h2 : (Sum.inl v : Var10) ≠ Sum.inr r := by simp
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    | inr q =>
      simp only [zEvalMap, pderiv_X]
      by_cases hqr : q = r
      · subst hqr; simp
      · have h1 : (Sum.inr (starEdge5 j q) : Var20) ≠ Sum.inr (starEdge5 j r) := fun h ↦
          hqr (starEdge5_injective j (Sum.inr.inj h))
        have h2 : (Sum.inr q : Var10) ≠ Sum.inr r := fun h ↦ hqr (Sum.inr.inj h)
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

private theorem pderiv_inl_upEdge5_zPoly {j : Fin 5} (v : Pair4) (P₀ : MvPolynomial Var10 K) :
    pderiv (Sum.inl (upEdge5 j v)) (zPoly P₀ j) = zPoly (pderiv (Sum.inl v) P₀) j := by
  induction P₀ using MvPolynomial.induction_on with
  | C a => simp [zPoly]
  | add p q hp hq =>
    simp only [zPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p u ih =>
    simp only [zPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add] at ih ⊢
    rw [ih]
    cases u with
    | inl v' =>
      simp only [zEvalMap, pderiv_X]
      by_cases hvv : v' = v
      · subst hvv; simp
      · have h1 : (Sum.inl (upEdge5 j v') : Var20) ≠ Sum.inl (upEdge5 j v) := fun h ↦
          hvv (upEdge5_injective j (Sum.inl.inj h))
        have h2 : (Sum.inl v' : Var10) ≠ Sum.inl v := fun h ↦ hvv (Sum.inl.inj h)
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    | inr q =>
      simp only [zEvalMap, pderiv_X]
      have h1 : (Sum.inr (starEdge5 j q) : Var20) ≠ Sum.inl (upEdge5 j v) := by simp
      have h2 : (Sum.inr q : Var10) ≠ Sum.inl v := by simp
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

private theorem pderiv_inr_mkEdge5_upperPoly {P₀ : MvPolynomial Var10 K}
    {i j : Fin 5} (hij : i ≠ j) (F : MvPolynomial Var14 K) :
    pderiv (Sum.inr (mkEdge5 i j hij)) (upperPoly P₀ F i) =
      upperPoly P₀ (pderiv (Sum.inr (Sum.inr (slot5 i j))) F) i *
        zPoly (pderiv (Sum.inr (slot5 j i)) P₀) j := by
  have heq_e : mkEdge5 i j hij = starEdge5 i (slot5 i j) := (starEdge5_eq_mkEdge5 hij).symm
  have heq_ej : mkEdge5 i j hij = starEdge5 j (slot5 j i) := by
    rw [mkEdge5_symm hij, starEdge5_eq_mkEdge5]
  induction F using MvPolynomial.induction_on with
  | C a => simp [upperPoly]
  | add p q hp hq =>
    simp only [upperPoly, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]; ring
  | mul_X p u ih =>
    simp only [upperPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add] at ih ⊢
    rw [ih]
    cases u with
    | inl q =>
      simp only [upperEvalMap, pderiv_X]
      have h1 : (Sum.inl (starEdge5 i q) : Var20) ≠ Sum.inr (mkEdge5 i j hij) := by simp
      have h2 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inr (slot5 i j)) := by simp
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
    | inr u' =>
      cases u' with
      | inl v =>
        simp only [upperEvalMap, pderiv_X]
        have h1 : (Sum.inr (upEdge5 i v) : Var20) ≠ Sum.inr (mkEdge5 i j hij) := by
          rw [heq_e]; intro h; exact starEdge5_ne_upEdge5 i (slot5 i j) v (Sum.inr.inj h).symm
        have h2 : (Sum.inr (Sum.inl v) : Var14) ≠ Sum.inr (Sum.inr (slot5 i j)) := by simp
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
      | inr q =>
        simp only [upperEvalMap, pderiv_X]
        by_cases hq : q = slot5 i j
        · subst hq
          rw [succAbove_slot5 hij.symm, heq_ej, pderiv_inr_starEdge5_zPoly]
          simp; ring
        · have hnot : inStar5 (i.succAbove q) (mkEdge5 i j hij) = false := by
            exact comb_inStar5_mkEdge5_false i j hij q hq
          rw [pderiv_inr_zPoly_eq_zero hnot]
          have h2 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr (slot5 i j)) := fun h ↦
            hq (Sum.inr.inj (Sum.inr.inj h))
          simp [Pi.single_eq_of_ne h2]; ring

/-- **`deg_{dz_e}(Q_m) ≤ 1` for EVERY `m : Fin 5` and EVERY `e : Edge5`!** -/
private theorem pderiv_inr_sq_upperPoly_eq_zero [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1) (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0)
    (m : Fin 5) (e : Edge5) :
    pderiv (Sum.inr e) (pderiv (Sum.inr e) (upperPoly P₀ F m)) = 0 := by
  rcases e with ⟨⟨i, j⟩, hij_lt⟩
  have hne : i ≠ j := hij_lt.ne
  have heq : upperPoly P₀ F m = upperPoly P₀ F i := by rw [hinv m, hinv i]
  have he_mk : (⟨(i, j), hij_lt⟩ : Edge5) = mkEdge5 i j hne := by
    unfold mkEdge5; simp [hij_lt]
  rw [heq, he_mk, pderiv_inr_mkEdge5_upperPoly hne, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    pderiv_inr_mkEdge5_upperPoly hne]
  have hF2 : pderiv (Sum.inr (Sum.inr (slot5 i j)))
      (pderiv (Sum.inr (Sum.inr (slot5 i j))) F) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _)
  have hP2 : pderiv (Sum.inr (slot5 j i))
      (pderiv (Sum.inr (slot5 j i)) P₀) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)
  have he_star : mkEdge5 i j hne = starEdge5 j (slot5 j i) := by
    rw [mkEdge5_symm hne, starEdge5_eq_mkEdge5]
  rw [hF2, show upperPoly P₀ (0 : MvPolynomial Var14 K) i = 0 by simp [upperPoly],
    he_star, pderiv_inr_starEdge5_zPoly, hP2, show zPoly (0 : MvPolynomial Var10 K) j = 0 by simp [zPoly]]
  ring

/-- Derivative of `upperPoly P₀ F m` with respect to an edge `e = upEdge5 m p` in `K₅ \ {m}`:
hits `dz_{K₅\{m}}` at `p`, `Z_u` at `r₁`, and `Z_v` at `r₂`, where `p = (r₁, r₂)`. -/
private theorem pderiv_inr_upEdge5_upperPoly {P₀ : MvPolynomial Var10 K}
    (m : Fin 5) (p : Pair4) (F : MvPolynomial Var14 K) :
    let u := m.succAbove p.val.1
    let v := m.succAbove p.val.2
    pderiv (Sum.inr (upEdge5 m p)) (upperPoly P₀ F m) =
      upperPoly P₀ (pderiv (Sum.inr (Sum.inl p)) F) m +
      upperPoly P₀ (pderiv (Sum.inr (Sum.inr p.val.1)) F) m *
        zPoly (pderiv (Sum.inr (slot5 u v)) P₀) u +
      upperPoly P₀ (pderiv (Sum.inr (Sum.inr p.val.2)) F) m *
        zPoly (pderiv (Sum.inr (slot5 v u)) P₀) v := by
  intro u v
  have he_u : upEdge5 m p = starEdge5 u (slot5 u v) := comb_upEdge5_eq_starEdge5_1 m p
  have he_v : upEdge5 m p = starEdge5 v (slot5 v u) := comb_upEdge5_eq_starEdge5_2 m p
  induction F using MvPolynomial.induction_on with
  | C a => simp [upperPoly]
  | add a b ha hb =>
    simp only [upperPoly, eval₂_add, map_add] at ha hb ⊢; rw [ha, hb]; ring
  | mul_X a w ih =>
    simp only [upperPoly, eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add] at ih ⊢
    rw [ih]
    cases w with
    | inl q =>
      simp only [upperEvalMap, pderiv_X]
      have h1 : (Sum.inl (starEdge5 m q) : Var20) ≠ Sum.inr (upEdge5 m p) := by simp
      have h2 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inl p) := by simp
      have h3 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inr p.val.1) := by simp
      have h4 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inr p.val.2) := by simp
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]; ring
    | inr w' =>
      cases w' with
      | inl p' =>
        simp only [upperEvalMap, pderiv_X]
        have h3 : (Sum.inr (Sum.inl p') : Var14) ≠ Sum.inr (Sum.inr p.val.1) := by simp
        have h4 : (Sum.inr (Sum.inl p') : Var14) ≠ Sum.inr (Sum.inr p.val.2) := by simp
        by_cases hpp : p' = p
        · subst hpp; simp [Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]; ring
        · have h1 : (Sum.inr (upEdge5 m p') : Var20) ≠ Sum.inr (upEdge5 m p) := fun h ↦
            hpp (upEdge5_injective m (Sum.inr.inj h))
          have h2 : (Sum.inr (Sum.inl p') : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦
            hpp (Sum.inl.inj (Sum.inr.inj h))
          simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]; ring
      | inr q =>
        simp only [upperEvalMap, pderiv_X]
        have h2 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inl p) := by simp
        by_cases hq1 : q = p.val.1
        · subst hq1
          have hne12 : p.val.1 ≠ p.val.2 := p.property.ne
          have h4 : (Sum.inr (Sum.inr p.val.1) : Var14) ≠ Sum.inr (Sum.inr p.val.2) := fun h ↦
            hne12 (Sum.inr.inj (Sum.inr.inj h))
          have hdu : pderiv (Sum.inr (upEdge5 m p)) (zPoly P₀ (m.succAbove p.val.1)) =
              zPoly (pderiv (Sum.inr (slot5 u v)) P₀) u := by
            change pderiv (Sum.inr (upEdge5 m p)) (zPoly P₀ u) = _
            rw [he_u, pderiv_inr_starEdge5_zPoly]
          rw [hdu]
          simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h4]; ring
        · by_cases hq2 : q = p.val.2
          · subst hq2
            have h3 : (Sum.inr (Sum.inr p.val.2) : Var14) ≠ Sum.inr (Sum.inr p.val.1) := fun h ↦
              p.property.ne (Sum.inr.inj (Sum.inr.inj h)).symm
            have hdv : pderiv (Sum.inr (upEdge5 m p)) (zPoly P₀ (m.succAbove p.val.2)) =
                zPoly (pderiv (Sum.inr (slot5 v u)) P₀) v := by
              change pderiv (Sum.inr (upEdge5 m p)) (zPoly P₀ v) = _
              rw [he_v, pderiv_inr_starEdge5_zPoly]
            rw [hdv]
            simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]; ring
          · have hnot : inStar5 (m.succAbove q) (upEdge5 m p) = false := by
              exact comb_inStar5_upEdge5_false m p q hq1 hq2
            rw [pderiv_inr_zPoly_eq_zero hnot]
            have h3 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr p.val.1) := fun h ↦
              hq1 (Sum.inr.inj (Sum.inr.inj h))
            have h4 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr p.val.2) := fun h ↦
              hq2 (Sum.inr.inj (Sum.inr.inj h))
            simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]; ring

private theorem pderiv_comm_gen {σ : Type*} (x y : σ) (P : MvPolynomial σ K) :
    pderiv x (pderiv y P) = pderiv y (pderiv x P) := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne (Ne.symm hxy)]; ring

/-- Second derivative of `upperPoly P₀ F m` with respect to an edge `e = upEdge5 m p` in `K₅ \ {m}`
when `P₀` and `F` are multiaffine! -/
private theorem pderiv_inr_upEdge5_sq_upperPoly [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1) (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (m : Fin 5) (p : Pair4) :
    let u := m.succAbove p.val.1
    let v := m.succAbove p.val.2
    let Gu := zPoly (pderiv (Sum.inr (slot5 u v)) P₀) u
    let Gv := zPoly (pderiv (Sum.inr (slot5 v u)) P₀) v
    let F_1 := pderiv (Sum.inr (Sum.inr p.val.1)) F
    let F_2 := pderiv (Sum.inr (Sum.inr p.val.2)) F
    pderiv (Sum.inr (upEdge5 m p)) (pderiv (Sum.inr (upEdge5 m p)) (upperPoly P₀ F m)) =
      2 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p)) F_1) m * Gu +
           upperPoly P₀ (pderiv (Sum.inr (Sum.inl p)) F_2) m * Gv +
           upperPoly P₀ (pderiv (Sum.inr (Sum.inr p.val.1)) F_2) m * Gu * Gv) := by
  intro u v Gu Gv F_1 F_2
  have he_u : upEdge5 m p = starEdge5 u (slot5 u v) := comb_upEdge5_eq_starEdge5_1 m p
  have he_v : upEdge5 m p = starEdge5 v (slot5 v u) := comb_upEdge5_eq_starEdge5_2 m p
  have hGu0 : pderiv (Sum.inr (upEdge5 m p)) Gu = 0 := by
    dsimp only [Gu]; rw [he_u, pderiv_inr_starEdge5_zPoly,
      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)]
    simp [zPoly]
  have hGv0 : pderiv (Sum.inr (upEdge5 m p)) Gv = 0 := by
    dsimp only [Gv]; rw [he_v, pderiv_inr_starEdge5_zPoly,
      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)]
    simp [zPoly]
  have hFpp : pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inl p)) F) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _)
  have hF11 : pderiv (Sum.inr (Sum.inr p.val.1)) F_1 = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _)
  have hF22 : pderiv (Sum.inr (Sum.inr p.val.2)) F_2 = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _)
  dsimp only [Gu, Gv, u, v] at hGu0 hGv0
  rw [pderiv_inr_upEdge5_upperPoly m p F]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hGu0, hGv0, mul_zero, zero_add]
  rw [pderiv_inr_upEdge5_upperPoly m p (pderiv (Sum.inr (Sum.inl p)) F),
    pderiv_inr_upEdge5_upperPoly m p F_1,
    pderiv_inr_upEdge5_upperPoly m p F_2]
  rw [hFpp, hF11, hF22,
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.1)) (Sum.inr (Sum.inl p)) F,
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inl p)) F,
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inr p.val.1)) F]
  simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) m = 0 by simp [upperPoly]]
  dsimp only [Gu, Gv, F_1, F_2, u, v]
  ring

/-- Third derivative of `upperPoly P₀ F m` with respect to `e = upEdge5 m p` when `P₀, F` are multiaffine. -/
private theorem pderiv_inr_upEdge5_cube_upperPoly [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1) (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (m : Fin 5) (p : Pair4) :
    let u := m.succAbove p.val.1
    let v := m.succAbove p.val.2
    let Gu := zPoly (pderiv (Sum.inr (slot5 u v)) P₀) u
    let Gv := zPoly (pderiv (Sum.inr (slot5 v u)) P₀) v
    pderiv (Sum.inr (upEdge5 m p))
      (pderiv (Sum.inr (upEdge5 m p)) (pderiv (Sum.inr (upEdge5 m p)) (upperPoly P₀ F m))) =
      6 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p))
            (pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inr p.val.2)) F))) m * Gu * Gv) := by
  intro u v Gu Gv
  have he_u : upEdge5 m p = starEdge5 u (slot5 u v) := comb_upEdge5_eq_starEdge5_1 m p
  have he_v : upEdge5 m p = starEdge5 v (slot5 v u) := comb_upEdge5_eq_starEdge5_2 m p
  have hGu0 : pderiv (Sum.inr (upEdge5 m p)) Gu = 0 := by
    dsimp only [Gu]; rw [he_u, pderiv_inr_starEdge5_zPoly,
      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)]
    simp [zPoly]
  have hGv0 : pderiv (Sum.inr (upEdge5 m p)) Gv = 0 := by
    dsimp only [Gv]; rw [he_v, pderiv_inr_starEdge5_zPoly,
      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)]
    simp [zPoly]
  have hMA_deriv : ∀ (w : Var14) (G : MvPolynomial Var14 K),
      (∀ u, G.degreeOf u ≤ 1) → ∀ u, (pderiv w G).degreeOf u ≤ 1 := by
    intro w G hG u'
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne := mem_support_iff.mp hs
    rw [coeff_pderiv] at hne
    have hmem : s + Finsupp.single w 1 ∈ G.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle := monomial_le_degreeOf u' hmem
    have hle' : s u' ≤ (s + Finsupp.single w 1 : Var14 →₀ ℕ) u' := by simp
    exact hle'.trans (hle.trans (hG u'))
  have hFpp1 : pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.1)) F)) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hMA_deriv _ _ hF_MA _)
  have hFpp2 : pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.2)) F)) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hMA_deriv _ _ hF_MA _)
  have hF11p : pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.1)) F)) = 0 := by
    rw [pderiv_comm_gen (Sum.inr (Sum.inr p.val.1)) (Sum.inr (Sum.inl p))]
    rw [(degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero]
  have hF22p : pderiv (Sum.inr (Sum.inr p.val.2)) (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.2)) F)) = 0 := by
    rw [pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inl p))]
    rw [(degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero]
  have hF112 : pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inr p.val.2)) F)) = 0 :=
    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hMA_deriv _ _ hF_MA _)
  have hF221 : pderiv (Sum.inr (Sum.inr p.val.2)) (pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inr p.val.2)) F)) = 0 := by
    rw [pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inr p.val.1))]
    rw [(degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero]
  dsimp only [Gu, Gv, u, v] at hGu0 hGv0
  have hd2 : pderiv (Sum.inr (upEdge5 m p)) (2 : MvPolynomial Var20 K) = 0 := by
    rw [(map_ofNat C 2).symm, pderiv_C]
  rw [pderiv_inr_upEdge5_sq_upperPoly hP₀_MA hF_MA m p]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hd2, hGu0, hGv0, mul_zero, zero_mul, zero_add, add_zero]
  rw [pderiv_inr_upEdge5_upperPoly m p (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.1)) F)),
    pderiv_inr_upEdge5_upperPoly m p (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr p.val.2)) F)),
    pderiv_inr_upEdge5_upperPoly m p (pderiv (Sum.inr (Sum.inr p.val.1)) (pderiv (Sum.inr (Sum.inr p.val.2)) F))]
  rw [hFpp1, hFpp2, hF11p, hF22p, hF112, hF221,
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inl p)),
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.2)) (Sum.inr (Sum.inr p.val.1)),
    pderiv_comm_gen (Sum.inr (Sum.inr p.val.1)) (Sum.inr (Sum.inl p))]
  simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) m = 0 by simp [upperPoly]]
  dsimp only [Gu, Gv, u, v]
  ring

/-! ### 3. No Single-Edge `dy`-Support Lemma (from `P₀(const 1, dz) = 0`) -/

/-- The subset of `Var10` consisting of `Pair4` edges NOT incident to vertex `v : Fin 4` (i.e. `K₄ \ star(v)`). -/
def oppPairSet (v : Fin 4) : Finset Var10 :=
  Finset.univ.filter fun u ↦ (match u with
    | Sum.inl p => decide (p.val.1 ≠ v ∧ p.val.2 ≠ v)
    | Sum.inr _ => false) = true

/-- The subset of `Var20` consisting of `dy`-edges in `K₅ \ {m}`. -/
def dyK5Set (m : Fin 5) : Finset Var20 :=
  Finset.univ.filter fun u ↦ (match u with
    | Sum.inl e => !inStar5 m e
    | Sum.inr _ => false) = true

private theorem subDeg_dyK5Set_zPoly (m j : Fin 5) (hmj : m ≠ j) (G : MvPolynomial Var10 K) :
    subDeg (dyK5Set m) (zPoly G j) = subDeg (oppPairSet (slot5 j m)) G := by
  classical
  let emb : Var10 → Var20 := fun u ↦ match u with
    | Sum.inl p => Sum.inl (upEdge5 j p)
    | Sum.inr q => Sum.inr (starEdge5 j q)
  have hemb_inj : Function.Injective emb := zEvalMap_injective j
  have hiff (u : Var10) : emb u ∈ dyK5Set m ↔ u ∈ oppPairSet (slot5 j m) := by
    cases u with
    | inl p =>
      simp only [emb, dyK5Set, oppPairSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact comb_inStar5_upEdge5_iff m j hmj p
    | inr q =>
      simp [emb, dyK5Set, oppPairSet]
  rw [zPoly_eq_rename, subDeg_eq_sup, subDeg_eq_sup]
  have hsupp : (rename emb G).support = G.support.image (Finsupp.mapDomain emb) := by
    ext s
    rw [Finset.mem_image, mem_support_iff]
    constructor
    · intro hs
      rw [G.as_sum, map_sum, coeff_sum] at hs
      obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      rw [rename_monomial, coeff_monomial] at hne
      split_ifs at hne with hts
      · exact ⟨t, ht, hts⟩
      · exact absurd rfl hne
    · rintro ⟨t, ht, rfl⟩
      rw [G.as_sum, map_sum, coeff_sum, Finset.sum_eq_single t]
      · rw [rename_monomial, coeff_monomial, ite_eq_left rfl]; exact mem_support_iff.mp ht
      · intro s' _ hne
        rw [rename_monomial, coeff_monomial, ite_eq_right]
        intro heq; exact hne (Finsupp.mapDomain_injective hemb_inj heq)
      · intro hnot; exact absurd ht hnot
  rw [hsupp, Finset.sup_image]
  refine Finset.sup_congr rfl fun t _ ↦ ?_
  change ∑ v ∈ dyK5Set m, (t.mapDomain emb) v = ∑ u ∈ oppPairSet (slot5 j m), t u
  have hsub : (oppPairSet (slot5 j m)).image emb ⊆ dyK5Set m := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; exact (hiff u).mpr hu
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finsupp.mapDomain_apply]
    by_cases hu : u ∈ t.support
    · rw [Finsupp.sum, Finset.sum_eq_single u]
      · simp
      · intro a _ ha; exact Finsupp.single_eq_of_ne (fun h ↦ ha (hemb_inj h.symm))
      · intro hnot; exact absurd hu hnot
    · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.sum]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : a ≠ u := fun h ↦ hu (h ▸ ha)
      exact Finsupp.single_eq_of_ne (fun h ↦ hne (hemb_inj h.symm))
  · intro v hv hnot
    by_cases hrange : ∃ u, emb u = v
    · obtain ⟨u, rfl⟩ := hrange
      exact absurd (Finset.mem_image.mpr ⟨u, (hiff u).mp hv, rfl⟩) hnot
    · rw [Finsupp.mapDomain_of_notMem_range]; intro hmem; exact hrange hmem

/-- If `G : MvPolynomial Var10 K` is nonzero, multiaffine, has positive `dy`-degree on every
monomial, and vanishes when all `dy`-variables are set to `1`, then for any `v₁ ≠ v₂ : Fin 4`,
at least one of `oppPairSet v₁` or `oppPairSet v₂` has positive `subDeg` in `G`! -/
private theorem exists_pos_oppPairSet_of_eval_const_one [Infinite K]
    {G : MvPolynomial Var10 K} (hG_ne : G ≠ 0) (hG_MA : ∀ u, G.degreeOf u ≤ 1)
    (hG_dy : ∀ m ∈ G.support, 1 ≤ ∑ p : Pair4, m (Sum.inl p))
    (hG_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) G = 0)
    {v₁ v₂ : Fin 4} (hne : v₁ ≠ v₂) :
    1 ≤ subDeg (oppPairSet v₁) G ∨ 1 ≤ subDeg (oppPairSet v₂) G := by
  classical
  by_contra hboth
  push Not at hboth
  have h01 : subDeg (oppPairSet v₁) G = 0 := by omega
  have h02 : subDeg (oppPairSet v₂) G = 0 := by omega
  let e₀ : Pair4 := mkPair4 v₁ v₂ hne
  have honly : ∀ p : Pair4, p ≠ e₀ → G.degreeOf (Sum.inl p) = 0 := by
    intro p hp
    have hmiss : (p.val.1 ≠ v₁ ∧ p.val.2 ≠ v₁) ∨ (p.val.1 ≠ v₂ ∧ p.val.2 ≠ v₂) := by
      exact comb_pair4_miss_of_ne_mkPair4 v₁ v₂ hne p hp
    rcases hmiss with hm1 | hm2
    · exact (subDeg_eq_zero_iff (oppPairSet v₁) G).mp h01 (Sum.inl p) (by simp [oppPairSet, hm1])
    · exact (subDeg_eq_zero_iff (oppPairSet v₂) G).mp h02 (Sum.inl p) (by simp [oppPairSet, hm2])
  -- Every monomial in `G.support` has `m (inl e₀) = 1` and `m (inl p) = 0` for `p ≠ e₀`!
  have hm_e0 : ∀ m ∈ G.support, m (Sum.inl e₀) = 1 ∧ ∀ p : Pair4, p ≠ e₀ → m (Sum.inl p) = 0 := by
    intro m hm
    have hother (p : Pair4) (hp : p ≠ e₀) : m (Sum.inl p) = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inl p) hm).trans (honly p hp).le)
    have hsum1 := hG_dy m hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at hsum1
    have hrest : ∑ p ∈ Finset.univ.erase e₀, m (Sum.inl p) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hother p (Finset.mem_erase.mp hp).1
    rw [hrest, add_zero] at hsum1
    have hle1 := (monomial_le_degreeOf (Sum.inl e₀) hm).trans (hG_MA (Sum.inl e₀))
    exact ⟨by omega, hother⟩
  -- Build `G' : MvPolynomial (Fin 4) K` by evaluating `Sum.inl _ ↦ 1, Sum.inr q ↦ X q`!
  let G' : MvPolynomial (Fin 4) K :=
    eval₂ C (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) G
  have hG'0 : G' = 0 := by
    refine MvPolynomial.funext fun dz ↦ ?_
    dsimp only [G']; rw [eval_eval₂, map_zero]
    have hid : (MvPolynomial.eval dz).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ G = 0
    have hfn : (fun u : Var10 ↦ MvPolynomial.eval dz
        (match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q)) =
        (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) := by
      funext u; cases u <;> simp
    rw [hfn]; exact hG_c1 dz
  -- Yet `G ≠ 0` gives `m₀ ∈ G.support`, whose `inr`-projection has nonzero coeff in `G'`!
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hG_ne
  let s₀ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun q ↦ m₀ (Sum.inr q))
  have hcoeff : G'.coeff s₀ = G.coeff m₀ := by
    dsimp only [G']
    conv_lhs => rw [G.as_sum, eval₂_sum, coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · rw [eval₂_monomial]
      have hpr : (m₀.prod fun u d ↦
          (match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ d) =
          monomial s₀ 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        have hsplit : (∏ u ∈ m₀.support, (match u with
            | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ m₀ u) =
            ∏ q : Fin 4, (X q : MvPolynomial (Fin 4) K) ^ m₀ (Sum.inr q) := by
          rw [Finset.prod_subset (Finset.subset_univ m₀.support)
            (fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, pow_zero])]
          rw [Fintype.prod_sum_type]
          have h1 : (∏ p : Pair4, (1 : MvPolynomial (Fin 4) K) ^ m₀ (Sum.inl p)) = 1 :=
            Finset.prod_eq_one fun _ _ ↦ one_pow _
          rw [h1, one_mul]
        rw [hsplit]
        symm
        rw [Finset.prod_subset (Finset.subset_univ s₀.support)
          (fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, pow_zero])]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        simp [s₀]
      rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
    · intro m hm hne'
      rw [eval₂_monomial]
      let sm : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun q ↦ m (Sum.inr q))
      have hpr : (m.prod fun u d ↦
          (match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ d) =
          monomial sm 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        have hsplit : (∏ u ∈ m.support, (match u with
            | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ m u) =
            ∏ q : Fin 4, (X q : MvPolynomial (Fin 4) K) ^ m (Sum.inr q) := by
          rw [Finset.prod_subset (Finset.subset_univ m.support)
            (fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, pow_zero])]
          rw [Fintype.prod_sum_type]
          have h1 : (∏ p : Pair4, (1 : MvPolynomial (Fin 4) K) ^ m (Sum.inl p)) = 1 :=
            Finset.prod_eq_one fun _ _ ↦ one_pow _
          rw [h1, one_mul]
        rw [hsplit]
        symm
        rw [Finset.prod_subset (Finset.subset_univ sm.support)
          (fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, pow_zero])]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        simp [sm]
      rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
      intro hsm
      apply hne'; ext u
      cases u with
      | inl p =>
        by_cases hp : p = e₀
        · subst hp; rw [(hm_e0 m hm).1, (hm_e0 m₀ hm₀).1]
        · rw [(hm_e0 m hm).2 p hp, (hm_e0 m₀ hm₀).2 p hp]
      | inr q =>
        have hq := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hsm
        simpa [sm, s₀] using hq
    · intro hnot; exact absurd hm₀ hnot
  rw [hG'0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact mem_support_iff.mp hm₀ hcoeff.symm

private theorem subDeg_dyK5Set_pureUpper_eq_zero (m : Fin 5) {F : MvPolynomial Var14 K}
    (hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0) :
    subDeg (dyK5Set m) (eval₂ C (pureUpperMap m) F) = 0 := by
  rw [subDeg_eq_zero_iff]
  intro u hu
  simp only [dyK5Set, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  cases u with
  | inl e =>
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    have hne := mem_support_iff.mp hs
    rw [F.as_sum, eval₂_sum, coeff_sum] at hne
    obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [eval₂_monomial] at htn
    have hpr : (t.prod fun v d ↦ (pureUpperMap m v) ^ d) =
        monomial (t.mapDomain (fun v : Var14 ↦ match v with
          | Sum.inl q => (Sum.inl (starEdge5 m q) : Var20)
          | Sum.inr (Sum.inl p) => Sum.inr (upEdge5 m p)
          | Sum.inr (Sum.inr _) => Sum.inr (upEdge5 m ⟨(0, 1), by decide⟩))) (1 : K) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
      have h1 : ∀ v ∈ t.support, (pureUpperMap m v) ^ t v =
          (X (match v with
            | Sum.inl q => (Sum.inl (starEdge5 m q) : Var20)
            | Sum.inr (Sum.inl p) => Sum.inr (upEdge5 m p)
            | Sum.inr (Sum.inr _) => Sum.inr (upEdge5 m ⟨(0, 1), by decide⟩)) : MvPolynomial Var20 K) ^ t v := by
        intro v hv
        cases v with
        | inl q => rfl
        | inr v' =>
          cases v' with
          | inl p => rfl
          | inr q =>
            have hle := monomial_le_degreeOf (Sum.inr (Sum.inr q)) ht
            rw [hnoZ q] at hle
            exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hv)
      rw [Finset.prod_congr rfl h1]
      symm; rw [← Finsupp.prod, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rfl
    rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
    split_ifs at htn with hts
    · rw [← hts, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨v, hv⟩
      cases v with
      | inl q =>
        have heq : starEdge5 m q = e := Sum.inl.inj hv
        dsimp only at hu; rw [← heq, inStar5_starEdge5] at hu; simp at hu
      | inr v' => cases v' <;> simp at hv
    · exact absurd rfl htn
  | inr e => simp at hu

/-! ### 4. Base Case `k_max = 0` and Linear Case `k_max = 1` -/

/-- **Base Case `k_max = 0`:** if `F` has zero `Z`-variables and every monomial has positive `A`-degree,
then `upperPoly P₀ F i = upperPoly P₀ F 0` forces `F = 0`. -/
private theorem pure_scalar_kmax0 [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    (hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0)
    (hMz : ∀ m ∈ F.support, ∃ p : Pair4, m (Sum.inr (Sum.inl p)) ≠ 0)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    F = 0 := by
  by_contra hFne
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hFne
  obtain ⟨p₀, hp₀⟩ := hMz m₀ hm₀
  -- Pick `u := (upEdge5 0 p₀).val.1` (`u : Fin 5`): `upEdge5 0 p₀` is in `star(u)`, so NOT in `K₅ \ {u}`!
  let e₀ : Edge5 := upEdge5 0 p₀
  let u : Fin 5 := e₀.val.1
  have hu_in : inStar5 u e₀ = true := by simp [inStar5, u]
  -- On `upper_u`, `F` is `Z`-free, so `upperPoly P₀ F u` has zero degree in `Sum.inr e₀`!
  have hdeg_u : (upperPoly P₀ F u).degreeOf (Sum.inr e₀) = 0 := by
    rw [upperPoly_eq_pureUpper_of_noZ P₀ u hnoZ, degreeOf_eq_zero_iff_pderiv_eq_zero]
    -- Show `pderiv (Sum.inr e₀) (eval₂ C (pureUpperMap u) F) = 0` by induction on `F`!
    have hp : ∀ G : MvPolynomial Var14 K, pderiv (Sum.inr e₀) (eval₂ C (pureUpperMap u) G) = 0 := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, map_add, ha, hb, add_zero]
      | mul_X a w ih =>
        simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, ih, mul_zero, add_zero]
        cases w with
        | inl q => simp [pureUpperMap]
        | inr w' =>
          cases w' with
          | inl p =>
            have hne : upEdge5 u p ≠ e₀ := fun heq ↦ by
              rw [← heq, inStar5_upEdge5_self] at hu_in; exact Bool.noConfusion hu_in
            simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne (show (Sum.inr (upEdge5 u p) : Var20) ≠ Sum.inr e₀ from
              fun h ↦ hne (Sum.inr.inj h))]
          | inr q => simp [pureUpperMap]
    exact hp F
  -- Yet on `upper_0`, `pderiv (Sum.inr e₀) (upperPoly P₀ F 0) = eval₂ C (pureUpperMap 0) (pderiv (inr (inl p₀)) F) ≠ 0`!
  have hdeg_0 : pderiv (Sum.inr e₀) (upperPoly P₀ F 0) =
      eval₂ C (pureUpperMap 0) (pderiv (Sum.inr (Sum.inl p₀)) F) := by
    rw [upperPoly_eq_pureUpper_of_noZ P₀ 0 hnoZ]
    have hp : ∀ G : MvPolynomial Var14 K,
        pderiv (Sum.inr e₀) (eval₂ C (pureUpperMap 0) G) =
          eval₂ C (pureUpperMap 0) (pderiv (Sum.inr (Sum.inl p₀)) G) := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]
      | mul_X a w ih =>
        simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add, eval₂_add, ih]
        cases w with
        | inl q =>
          have h1 : (Sum.inl (starEdge5 0 q) : Var20) ≠ Sum.inr e₀ := by simp
          have h2 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inl p₀) := by simp
          simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        | inr w' =>
          cases w' with
          | inl p =>
            by_cases hpp : p = p₀
            · subst hpp; simp [pureUpperMap, e₀]
            · have h1 : (Sum.inr (upEdge5 0 p) : Var20) ≠ Sum.inr e₀ := fun h ↦
                hpp (upEdge5_injective 0 (Sum.inr.inj h))
              have h2 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inl p₀) := fun h ↦
                hpp (Sum.inl.inj (Sum.inr.inj h))
              simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          | inr q =>
            have h2 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inl p₀) := by simp
            simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h2]
    exact hp F
  rw [hinv u] at hdeg_u
  have hp0 : pderiv (Sum.inr e₀) (upperPoly P₀ F 0) = 0 :=
    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hdeg_u
  rw [hdeg_0] at hp0
  have hnoZ' : ∀ q : Fin 4, (pderiv (Sum.inr (Sum.inl p₀)) F).degreeOf (Sum.inr (Sum.inr q)) = 0 := by
    intro q
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
    have hmem : s + Finsupp.single (Sum.inr (Sum.inl p₀)) 1 ∈ F.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle := monomial_le_degreeOf (Sum.inr (Sum.inr q)) hmem
    rw [hnoZ q] at hle; simp at hle; omega
  have hFp0 : pderiv (Sum.inr (Sum.inl p₀)) F = 0 :=
    pureUpper_injective 0 hnoZ' (fun _ ↦ by simp) (by simpa using hp0)
  have hdeg0 := (degreeOf_eq_zero_iff_pderiv_eq_zero _ F).mpr hFp0
  have hle := monomial_le_degreeOf (Sum.inr (Sum.inl p₀)) hm₀
  rw [hdeg0] at hle; exact hp₀ (Nat.eq_zero_of_le_zero hle)

/-- Derivative of a `Z`-free `pureUpperMap i` embedding with respect to `Sum.inl e` or `Sum.inr e`. -/
private theorem pderiv_inl_pureUpper_eq_zero (i : Fin 5) {e : Edge5} (he : inStar5 i e = false)
    (G : MvPolynomial Var14 K) :
    pderiv (Sum.inl e) (eval₂ C (pureUpperMap i) G) = 0 := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb, add_zero]
  | mul_X a w ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, ih, mul_zero, add_zero]
    cases w with
    | inl q =>
      have hne : starEdge5 i q ≠ e := fun h ↦ by rw [← h, inStar5_starEdge5] at he; exact Bool.noConfusion he
      simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne (show (Sum.inl (starEdge5 i q) : Var20) ≠ Sum.inl e from
        fun h ↦ hne (Sum.inl.inj h))]
    | inr w' => cases w' <;> simp [pureUpperMap]

private theorem pderiv_inr_pureUpper_eq_zero (i : Fin 5) {e : Edge5} (he : inStar5 i e = true)
    (G : MvPolynomial Var14 K) :
    pderiv (Sum.inr e) (eval₂ C (pureUpperMap i) G) = 0 := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb, add_zero]
  | mul_X a w ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, ih, mul_zero, add_zero]
    cases w with
    | inl q => simp [pureUpperMap]
    | inr w' =>
      cases w' with
      | inl p =>
        have hne : upEdge5 i p ≠ e := fun h ↦ by rw [← h, inStar5_upEdge5_self] at he; exact Bool.noConfusion he
        simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne (show (Sum.inr (upEdge5 i p) : Var20) ≠ Sum.inr e from
          fun h ↦ hne (Sum.inr.inj h))]
      | inr q => simp [pureUpperMap]

private theorem pderiv_inl_starEdge5_pureUpper (i : Fin 5) (q : Fin 4) (G : MvPolynomial Var14 K) :
    pderiv (Sum.inl (starEdge5 i q)) (eval₂ C (pureUpperMap i) G) =
      eval₂ C (pureUpperMap i) (pderiv (Sum.inl q) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]
  | mul_X a w ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, ih]
    cases w with
    | inl q' =>
      by_cases hq : q' = q
      · subst hq; simp [pureUpperMap]
      · have h1 : (Sum.inl (starEdge5 i q') : Var20) ≠ Sum.inl (starEdge5 i q) := fun h ↦
          hq (starEdge5_injective i (Sum.inl.inj h))
        have h2 : (Sum.inl q' : Var14) ≠ Sum.inl q := fun h ↦ hq (Sum.inl.inj h)
        simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    | inr w' =>
      cases w' with
      | inl p =>
        have h1 : (Sum.inr (upEdge5 i p) : Var20) ≠ Sum.inl (starEdge5 i q) := by simp
        have h2 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inl q := by simp
        simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      | inr q' =>
        have h2 : (Sum.inr (Sum.inr q') : Var14) ≠ Sum.inl q := by simp
        simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h2]

private theorem pderiv_inr_upEdge5_pureUpper (i : Fin 5) (p : Pair4) (G : MvPolynomial Var14 K) :
    pderiv (Sum.inr (upEdge5 i p)) (eval₂ C (pureUpperMap i) G) =
      eval₂ C (pureUpperMap i) (pderiv (Sum.inr (Sum.inl p)) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]
  | mul_X a w ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, ih]
    cases w with
    | inl q =>
      have h1 : (Sum.inl (starEdge5 i q) : Var20) ≠ Sum.inr (upEdge5 i p) := by simp
      have h2 : (Sum.inl q : Var14) ≠ Sum.inr (Sum.inl p) := by simp
      simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    | inr w' =>
      cases w' with
      | inl p' =>
        by_cases hpp : p' = p
        · subst hpp; simp [pureUpperMap]
        · have h1 : (Sum.inr (upEdge5 i p') : Var20) ≠ Sum.inr (upEdge5 i p) := fun h ↦
            hpp (upEdge5_injective i (Sum.inr.inj h))
          have h2 : (Sum.inr (Sum.inl p') : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦
            hpp (Sum.inl.inj (Sum.inr.inj h))
          simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      | inr q =>
        have h2 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inl p) := by simp
        simp [pureUpperMap, pderiv_X, Pi.single_eq_of_ne h2]

/-- Total `Z`-degree of a monomial `m : Var14 →₀ ℕ`. -/
def zDeg14 (m : Var14 →₀ ℕ) : ℕ := ∑ q : Fin 4, m (Sum.inr (Sum.inr q))

private theorem pderiv_z_noZ_of_le_one {F : MvPolynomial Var14 K}
    (hle1 : ∀ m ∈ F.support, zDeg14 m ≤ 1) (q : Fin 4) :
    ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr q)) F).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
  intro r
  rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
  have hmem : s + Finsupp.single (Sum.inr (Sum.inr q)) 1 ∈ F.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have h1 := hle1 _ hmem
  unfold zDeg14 at h1
  by_cases hrq : r = q
  · subst hrq
    have hle : (s + Finsupp.single (Sum.inr (Sum.inr r)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr r)) ≤
        ∑ t : Fin 4, (s + Finsupp.single (Sum.inr (Sum.inr r)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr t)) :=
      Finset.single_le_sum (f := fun t : Fin 4 ↦ (s + Finsupp.single (Sum.inr (Sum.inr r)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr t)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hle' := hle.trans h1
    simp at hle'; omega
  · have hle : (s + Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr r)) +
        (s + Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr q)) ≤
        ∑ t : Fin 4, (s + Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr t)) := by
      have hsub : ({r, q} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin 4 ↦ (s + Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr t))) hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hrq] at hsum; exact hsum
    have hle' := hle.trans h1
    have hq_ne : (Sum.inr (Sum.inr r) : Var14) ≠ Sum.inr (Sum.inr q) := fun h ↦
      hrq (Sum.inr.inj (Sum.inr.inj h))
    simp [Finsupp.single_eq_of_ne hq_ne] at hle'; omega

/-- **Linear Case `k_max = 1`:** if every monomial in `F` has `zDeg14 m ≤ 1`, then ALL `Z`-derivatives
of `F` vanish! -/
private theorem pure_scalar_kmax1 [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    {d₀ r₀ : ℕ} (hd₀ : 1 ≤ d₀) (hr₀ : 1 ≤ r₀)
    (hP₀_ne : P₀ ≠ 0) (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1)
    (hP₀_dy : ∀ m ∈ P₀.support, ∑ p : Pair4, m (Sum.inl p) = d₀)
    (hP₀_dz : ∀ m ∈ P₀.support, ∑ q : Fin 4, m (Sum.inr q) = r₀)
    (hP₀_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0)
    (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hF_P1 : ∀ m ∈ F.support, (∀ q, m (Sum.inl q) = 0) → (∀ p, m (Sum.inr (Sum.inl p)) = 0) → False)
    (hle1 : ∀ m ∈ F.support, zDeg14 m ≤ 1)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    ∀ q : Fin 4, pderiv (Sum.inr (Sum.inr q)) F = 0 := by
  classical
  -- First, `∃ r_ne : Fin 4, pderiv (Sum.inr r_ne) P₀ ≠ 0` (since `P₀ ≠ 0` and `r₀ ≥ 1`).
  have hex_QZ : ∃ r : Fin 4, pderiv (Sum.inr r) P₀ ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
    have hsum := hP₀_dz m hm
    have hex : ∃ r : Fin 4, m (Sum.inr r) ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ r : Fin 4, m (Sum.inr r) = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
      omega
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, fun h0 ↦ hr ?_⟩
    have hd0 := (degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr h0
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr r) hm).trans hd0.le)
  -- Step 1: Kill every `q` with `pderiv (Sum.inr q) P₀ = 0` (`q ∉ Q_Z`).
  have hoff : ∀ q : Fin 4, pderiv (Sum.inr q) P₀ = 0 → pderiv (Sum.inr (Sum.inr q)) F = 0 := by
    intro q hq0
    obtain ⟨r, hrne⟩ := hex_QZ
    have hqr : q ≠ r := fun h ↦ hrne (h ▸ hq0)
    have hex_ij : ∃ i j : Fin 5, ∃ hij : i ≠ j, slot5 i j = q ∧ slot5 j i = r := comb_exists_mkEdge5_slots q r hqr
    obtain ⟨i, j, hij, hsq, hsr⟩ := hex_ij
    have heq := congrArg (pderiv (Sum.inr (mkEdge5 i j hij))) (show upperPoly P₀ F i = upperPoly P₀ F j by
      rw [hinv i, hinv j])
    rw [pderiv_inr_mkEdge5_upperPoly hij, mkEdge5_symm hij, pderiv_inr_mkEdge5_upperPoly hij.symm,
      hsq, hsr, hq0, show zPoly (0 : MvPolynomial Var10 K) i = 0 by simp [zPoly], mul_zero] at heq
    have hGr_ne : zPoly (pderiv (Sum.inr r) P₀) j ≠ 0 :=
      fun h0 ↦ hrne ((zPoly_eq_zero_iff j _).mp h0)
    have hFu0 : upperPoly P₀ (pderiv (Sum.inr (Sum.inr q)) F) i = 0 :=
      (mul_eq_zero.mp heq).resolve_right hGr_ne
    exact (upperPoly_eq_zero_iff_of_noZ P₀ i (pderiv_z_noZ_of_le_one hle1 q)).mp hFu0
  -- Step 2: Structural restriction on every `q` with `F_q ≠ 0` (and `q ∈ Q_Z`):
  -- forces `r₀ = 1`, `B ⊆ {q}`, `A ⊆ K₄ \ star(q)`, and `G_q ⊆ K₄ \ star(q)`!
  have hstruct : ∀ q : Fin 4, pderiv (Sum.inr (Sum.inr q)) F ≠ 0 →
      r₀ = 1 ∧
      (∀ q' : Fin 4, q' ≠ q → (pderiv (Sum.inr (Sum.inr q)) F).degreeOf (Sum.inl q') = 0) ∧
      (∀ p : Pair4, (p.val.1 = q ∨ p.val.2 = q) →
        (pderiv (Sum.inr (Sum.inr q)) F).degreeOf (Sum.inr (Sum.inl p)) = 0) ∧
      (∀ p : Pair4, (p.val.1 = q ∨ p.val.2 = q) →
        (pderiv (Sum.inr q) P₀).degreeOf (Sum.inl p) = 0) := by
    intro q hFq_ne
    have hGq_ne : pderiv (Sum.inr q) P₀ ≠ 0 := fun h0 ↦ hFq_ne (hoff q h0)
    let i : Fin 5 := q.succ
    let j : Fin 5 := q.castSucc
    have hij : i ≠ j := comb_succ_ne_castSucc q
    have hsij : slot5 i j = q := comb_slot5_succ_castSucc q
    have hsji : slot5 j i = q := comb_slot5_castSucc_succ q
    have heq := congrArg (pderiv (Sum.inr (mkEdge5 i j hij))) (show upperPoly P₀ F i = upperPoly P₀ F j by
      rw [hinv i, hinv j])
    rw [pderiv_inr_mkEdge5_upperPoly hij, mkEdge5_symm hij, pderiv_inr_mkEdge5_upperPoly hij.symm,
      hsij, hsji] at heq
    have hnoZq := pderiv_z_noZ_of_le_one hle1 q
    rw [upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq, upperPoly_eq_pureUpper_of_noZ P₀ j hnoZq] at heq
    set Fq := pderiv (Sum.inr (Sum.inr q)) F
    set Gq := pderiv (Sum.inr q) P₀
    have hFi_ne : eval₂ C (pureUpperMap i) Fq ≠ 0 := by
      rw [← upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq]
      exact (upperPoly_eq_zero_iff_of_noZ P₀ i hnoZq).not.mpr hFq_ne
    have hFj_ne : eval₂ C (pureUpperMap j) Fq ≠ 0 := by
      rw [← upperPoly_eq_pureUpper_of_noZ P₀ j hnoZq]
      exact (upperPoly_eq_zero_iff_of_noZ P₀ j hnoZq).not.mpr hFq_ne
    have hGi_ne : zPoly Gq i ≠ 0 := (zPoly_eq_zero_iff i Gq).not.mpr hGq_ne
    have hGj_ne : zPoly Gq j ≠ 0 := (zPoly_eq_zero_iff j Gq).not.mpr hGq_ne
    -- (a) `r₀ = 1`: for every `q' ≠ q`, `starEdge5 i q'` does NOT appear in LHS (`inStar5 i = true`, `inStar5 j = false`),
    -- so `degreeOf (inr (starEdge5 i q')) (zPoly Gq i) = 0`, hence `Gq.degreeOf (inr q') = 0`!
    have hGq_dz0 : ∀ q' : Fin 4, Gq.degreeOf (Sum.inr q') = 0 := by
      intro q'
      by_cases hqq' : q' = q
      · subst hqq'; exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _))
      · have hnotj : inStar5 j (starEdge5 i q') = false := comb_inStar5_castSucc_starEdge5_succ q q' hqq'
        have hLHS0 : (eval₂ C (pureUpperMap i) Fq * zPoly Gq j).degreeOf (Sum.inr (starEdge5 i q')) = 0 := by
          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, smul_eq_mul,
            pderiv_inr_pureUpper_eq_zero i (inStar5_starEdge5 i q'),
            pderiv_inr_zPoly_eq_zero hnotj]; ring
        rw [heq] at hLHS0
        have hGi0 := (degreeOf_eq_zero_of_mul_eq_zero' _ hFj_ne hGi_ne hLHS0).2
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_inr_starEdge5_zPoly, zPoly_eq_zero_iff] at hGi0
        exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr hGi0
    have hr0_eq1 : r₀ = 1 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hGq_ne
      have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
      have hmem : m + Finsupp.single (Sum.inr q) 1 ∈ P₀.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hsum := hP₀_dz _ hmem
      have hm0 : ∀ q' : Fin 4, m (Sum.inr q') = 0 := fun q' ↦
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr q') hm).trans (hGq_dz0 q').le)
      have hsum' : ∑ q' : Fin 4, (m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr q') = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        have hrest : ∑ q' ∈ Finset.univ.erase q, (m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr q') = 0 := by
          refine Finset.sum_eq_zero fun q' hq' ↦ ?_
          have hne' : (Sum.inr q' : Var10) ≠ Sum.inr q := fun h ↦ (Finset.mem_erase.mp hq').1 (Sum.inr.inj h)
          simp [Finsupp.single_eq_of_ne hne', hm0 q']
        rw [hrest, add_zero]; simp [hm0 q]
      omega
    -- (b) `B ⊆ {q}`: for `q' ≠ q`, `starEdge5 j q'` is NOT in `star(i)` and IS in `star(j)`,
    -- so `pderiv (inl (starEdge5 j q'))` vanishes on LHS (`pureUpperMap i` has `inStar5 i = false`, `zPoly Gq j` has `inStar5 j = true`)!
    have hB_sub : ∀ q' : Fin 4, q' ≠ q → Fq.degreeOf (Sum.inl q') = 0 := by
      intro q' hqq'
      have hnoti : inStar5 i (starEdge5 j q') = false := comb_inStar5_succ_starEdge5_castSucc q q' hqq'
      have hLHS0 : (eval₂ C (pureUpperMap i) Fq * zPoly Gq j).degreeOf (Sum.inl (starEdge5 j q')) = 0 := by
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, smul_eq_mul,
          pderiv_inl_pureUpper_eq_zero i hnoti,
          pderiv_inl_zPoly_eq_zero (inStar5_starEdge5 j q')]; ring
      rw [heq] at hLHS0
      have hFj0 := (degreeOf_eq_zero_of_mul_eq_zero' _ hFj_ne hGi_ne hLHS0).1
      rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_inl_starEdge5_pureUpper] at hFj0
      have hnoZ' : ∀ r : Fin 4, (pderiv (Sum.inl q') Fq).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
        have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
        have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
        rw [hnoZq r] at hle; simp at hle; omega
      have hp0 : pderiv (Sum.inl q') Fq = 0 :=
        pureUpper_injective j hnoZ' (fun _ ↦ by simp) (by simpa using hFj0)
      exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr hp0
    -- (c) `A ⊆ K₄ \ star(q)`: if `p` touches `q`, then `upEdge5 i p` is in `star(j)` (`inStar5 j = true`),
    -- and since `Gq` has zero `dz`-degree (`r₀ = 1`), `pderiv (inr (upEdge5 i p))` vanishes on RHS!
    have hA_sub : ∀ p : Pair4, (p.val.1 = q ∨ p.val.2 = q) → Fq.degreeOf (Sum.inr (Sum.inl p)) = 0 := by
      intro p hp
      have hj_in : inStar5 j (upEdge5 i p) = true := comb_inStar5_castSucc_upEdge5_succ q p hp
      have hGi_dz0 : pderiv (Sum.inr (upEdge5 i p)) (zPoly Gq i) = 0 :=
        pderiv_inr_zPoly_eq_zero (inStar5_upEdge5_self i p) Gq
      have hRHS0 : (eval₂ C (pureUpperMap j) Fq * zPoly Gq i).degreeOf (Sum.inr (upEdge5 i p)) = 0 := by
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, smul_eq_mul,
          pderiv_inr_pureUpper_eq_zero j hj_in, hGi_dz0]; ring
      rw [← heq] at hRHS0
      have hFi0 := (degreeOf_eq_zero_of_mul_eq_zero' _ hFi_ne hGj_ne hRHS0).1
      rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_inr_upEdge5_pureUpper] at hFi0
      have hnoZ' : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p)) Fq).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
        have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
        have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
        rw [hnoZq r] at hle; simp at hle; omega
      have hp0 : pderiv (Sum.inr (Sum.inl p)) Fq = 0 :=
        pureUpper_injective i hnoZ' (fun _ ↦ by simp) (by simpa using hFi0)
      exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr hp0
    -- (d) `Gq ⊆ K₄ \ star(q)`: if `p` touches `q`, then `upEdge5 j p` is in `star(i)` (`inStar5 i = true`, `inStar5 j = false`),
    -- so `pderiv (inl (upEdge5 j p))` vanishes on RHS (`pureUpperMap j` has `inStar5 j = false`, `zPoly Gq i` has `inStar5 i = true`)!
    have hG_sub : ∀ p : Pair4, (p.val.1 = q ∨ p.val.2 = q) → Gq.degreeOf (Sum.inl p) = 0 := by
      intro p hp
      have hi_in : inStar5 i (upEdge5 j p) = true := comb_inStar5_succ_upEdge5_castSucc q p hp
      have hRHS0 : (eval₂ C (pureUpperMap j) Fq * zPoly Gq i).degreeOf (Sum.inl (upEdge5 j p)) = 0 := by
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, smul_eq_mul,
          pderiv_inl_pureUpper_eq_zero j (inStar5_upEdge5_self j p),
          pderiv_inl_zPoly_eq_zero hi_in]; ring
      rw [← heq] at hRHS0
      have hGj0 := (degreeOf_eq_zero_of_mul_eq_zero' _ hFi_ne hGj_ne hRHS0).2
      rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_inl_upEdge5_zPoly, zPoly_eq_zero_iff] at hGj0
      exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr hGj0
    exact ⟨hr0_eq1, hB_sub, hA_sub, hG_sub⟩
  -- Step 3: Kill every `q : Fin 4`!
  intro q
  by_contra hFq_ne
  obtain ⟨hr0_eq1, hB_sub, hA_sub, hG_sub⟩ := hstruct q hFq_ne
  have hGq_ne : pderiv (Sum.inr q) P₀ ≠ 0 := fun h0 ↦ hFq_ne (hoff q h0)
  let i : Fin 5 := q.succ
  let j : Fin 5 := q.castSucc
  have hij : i ≠ j := comb_succ_ne_castSucc q
  have hsij : slot5 i j = q := comb_slot5_succ_castSucc q
  have hsji : slot5 j i = q := comb_slot5_castSucc_succ q
  let e_ij : Edge5 := mkEdge5 i j hij
  set Fq := pderiv (Sum.inr (Sum.inr q)) F
  set Gq := pderiv (Sum.inr q) P₀
  -- Pick a monomial `m₀ ∈ Fq.support`: by `hF_P1`, either `m₀ (inl q) ≠ 0` or `∃ p₀, m₀ (inr (inl p₀)) ≠ 0`!
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hFq_ne
  have hnot_both0 : m₀ (Sum.inl q) ≠ 0 ∨ ∃ p₀ : Pair4, m₀ (Sum.inr (Sum.inl p₀)) ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hne0 := mem_support_iff.mp hm₀; rw [coeff_pderiv] at hne0
    have hmem : m₀ + Finsupp.single (Sum.inr (Sum.inr q)) 1 ∈ F.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hne0)
    refine hF_P1 _ hmem (fun q' ↦ ?_) (fun p ↦ ?_)
    · by_cases hqq' : q' = q
      · subst hqq'; simp [hnot.1]
      · have hle := monomial_le_degreeOf (Sum.inl q') hm₀
        rw [hB_sub q' hqq'] at hle; simp [Nat.eq_zero_of_le_zero hle]
    · simp [hnot.2 p]
  -- Pick a `dy`-edge `p_y` in `Gq.support` (which misses `q` by `hG_sub`)!
  have hGq_dy : ∀ m ∈ Gq.support, ∑ p : Pair4, m (Sum.inl p) = d₀ := by
    intro m hm
    have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    simpa using hP₀_dy _ hmem
  have hGq_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz r) Gq = 0 := by
    intro dz
    -- `pderiv (Sum.inr q)` commutes with evaluating `Sum.inl _ ↦ 1`!
    let P1 : MvPolynomial (Fin 4) K :=
      eval₂ C (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr r => X r) P₀
    have hP10 : P1 = 0 := MvPolynomial.funext fun dz' ↦ by
      dsimp only [P1]; rw [eval_eval₂, map_zero]
      have hid : (MvPolynomial.eval dz').comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ P₀ = 0
      have hfn : (fun u : Var10 ↦ MvPolynomial.eval dz'
          (match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr r => X r)) =
          (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz' r) := by
        funext u; cases u <;> simp
      rw [hfn]; exact hP₀_c1 dz'
    have hcomm : ∀ R : MvPolynomial Var10 K,
        pderiv q (eval₂ C (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr r => X r) R) =
        eval₂ C (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr r => X r) (pderiv (Sum.inr q) R) := by
      intro R; induction R using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]
      | mul_X a u ih =>
        simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add, eval₂_add, ih]
        cases u with
        | inl p =>
          have hne : (Sum.inl p : Var10) ≠ Sum.inr q := by simp
          simp [Pi.single_eq_of_ne hne]
        | inr r =>
          by_cases hrq : r = q
          · subst hrq; simp
          · have hne : (Sum.inr r : Var10) ≠ Sum.inr q := fun h ↦ hrq (Sum.inr.inj h)
            simp [pderiv_X, Pi.single_eq_of_ne hrq, Pi.single_eq_of_ne hne]
    have hd := congrArg (fun R ↦ MvPolynomial.eval dz (pderiv q R)) hP10
    rw [map_zero, map_zero, hcomm P₀, eval_eval₂] at hd
    have hid : (MvPolynomial.eval dz).comp C = RingHom.id K := by ext c; simp
    rw [hid] at hd; change MvPolynomial.eval _ Gq = 0 at hd
    have hfn : (fun u : Var10 ↦ MvPolynomial.eval dz
        (match u with | Sum.inl _ => (1 : MvPolynomial (Fin 4) K) | Sum.inr r => X r)) =
        (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz r) := by
      funext u; cases u <;> simp
    rw [hfn] at hd; exact hd
  -- Also note: `zPoly Gq j` has zero `dz`-variables (since `r₀ = 1`)!
  have hGq_noDz : ∀ r : Fin 4, Gq.degreeOf (Sum.inr r) = 0 := by
    intro r
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hsum := hP₀_dz _ hmem
    rw [hr0_eq1] at hsum
    by_cases hrq : r = q
    · subst hrq
      have hle : (m + Finsupp.single (Sum.inr r) 1 : Var10 →₀ ℕ) (Sum.inr r) ≤ 1 :=
        (Finset.single_le_sum (f := fun t : Fin 4 ↦ (m + Finsupp.single (Sum.inr r) 1 : Var10 →₀ ℕ) (Sum.inr t)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans hsum.le
      simp at hle; omega
    · have hle : (m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr r) +
          (m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr q) ≤ 1 := by
        have hsub : ({r, q} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin 4 ↦ (m + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) (Sum.inr t)) hsub (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair hrq] at hs; exact hs.trans hsum.le
      have hne' : (Sum.inr r : Var10) ≠ Sum.inr q := fun h ↦ hrq (Sum.inr.inj h)
      simp [Finsupp.single_eq_of_ne hne'] at hle; omega
  rcases hnot_both0 with hB1 | hA1
  · -- **Subcase 3a (`|B| = 1`, `m₀ (inl q) ≠ 0`):**
    -- Pick any `p_y : Pair4` with `pderiv (inl p_y) Gq ≠ 0`. Since `Gq ⊆ K₄ \ star(q)`, `upEdge5 j p_y` lies in `K₅ \ {i, j}`!
    -- Pick `m : Fin 5` to be the unique vertex in `Fin 5 \ {i, j, (upEdge5 j p_y).1, (upEdge5 j p_y).2}`!
    obtain ⟨mG, hmG⟩ := MvPolynomial.support_nonempty.mpr hGq_ne
    have hpy_ex : ∃ p_y : Pair4, mG (Sum.inl p_y) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ p : Pair4, mG (Sum.inl p) = 0 := Finset.sum_eq_zero fun p _ ↦ hall p
      have hd := hGq_dy mG hmG; omega
    obtain ⟨p_y, hp_y⟩ := hpy_ex
    have hp_y_miss : p_y.val.1 ≠ q ∧ p_y.val.2 ≠ q := by
      constructor <;> intro h <;> exact hp_y (Nat.eq_zero_of_le_zero
        ((monomial_le_degreeOf (Sum.inl p_y) hmG).trans (hG_sub p_y (by simp [h])).le))
    let e_y : Edge5 := upEdge5 j p_y
    have hex_m : ∃ m : Fin 5, m ≠ i ∧ m ≠ j ∧ inStar5 m e_y = false := comb_exists_m_miss_ey q p_y hp_y_miss
    obtain ⟨m, hmi, hmj, hm_ey⟩ := hex_m
    -- Look at `pderiv (inl e_ij) (pderiv (inl e_y) (pderiv (inr e_ij) (upperPoly P₀ F i)))` vs `upper_m`!
    have heq_im : upperPoly P₀ F i = upperPoly P₀ F m := by rw [hinv i, hinv m]
    have h3 := congrArg (fun R ↦ pderiv (Sum.inl e_ij) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) R))) heq_im
    -- LHS: `pderiv (inr e_ij) (upper_i) = pureUpper i Fq * zPoly Gq j`.
    -- `e_ij` is in `star(i)` and `star(j)` (so `pderiv (inl e_ij) (zPoly Gq j) = 0`!),
    -- `e_y` is NOT in `star(i)` (since `p_y` misses `q = slot5 j i`, `upEdge5 j p_y` has `inStar5 i = false`!)!
    have hi_ey : inStar5 i e_y = false := comb_inStar5_succ_upEdge5_castSucc_false q p_y hp_y_miss
    have hj_eij : inStar5 j e_ij = true := comb_inStar5_castSucc_mkEdge5_succ_castSucc q
    have hnoZq := pderiv_z_noZ_of_le_one hle1 q
    have hLHS : pderiv (Sum.inl e_ij) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) (upperPoly P₀ F i))) =
        eval₂ C (pureUpperMap i) (pderiv (Sum.inl q) Fq) * zPoly (pderiv (Sum.inl p_y) Gq) j := by
      dsimp only [e_ij]
      rw [pderiv_inr_mkEdge5_upperPoly hij, hsij, hsji, upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_inl_pureUpper_eq_zero i hi_ey, mul_zero, add_zero]
      dsimp only [e_y]
      rw [pderiv_inl_upEdge5_zPoly, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        pderiv_inl_zPoly_eq_zero hj_eij, mul_zero, zero_add, mul_comm]
      rw [← starEdge5_eq_mkEdge5 hij, hsij, pderiv_inl_starEdge5_pureUpper]
    -- RHS: on `upper_m`, `e_ij = upEdge5 m p_m` (since `m ≠ i, j`).
    have hex_pm : ∃ p_m : Pair4, upEdge5 m p_m = e_ij := comb_exists_pm_mkEdge5 q m hmi hmj
    obtain ⟨p_m, hpm⟩ := hex_pm
    -- Show `pderiv (inl e_ij) (pderiv (inl e_y) (pderiv (inr e_ij) (upperPoly P₀ F m))) = 0`!
    -- Expand `F = F_0 + ∑ r, X (inr (inr r)) * F_r` (since `zDeg14 ≤ 1`!),
    -- and check each term on `upper_m` after `pderiv (inr (upEdge5 m p_m))`:
    have hRHS : pderiv (Sum.inl e_ij) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) (upperPoly P₀ F m))) = 0 := by
      rw [← hpm, pderiv_inr_upEdge5_upperPoly m p_m F]
      -- Simplify the 3 summands!
      -- Summand 2 (`p_m.1`, `u = m.succAbove p_m.1 ∈ {i, j}`): `F_1` is `Z`-free, so `upper_m F_1` has NO `dy_{i,j}`
      -- (`inStar5 m e_ij = false`), and `zPoly (∂ P₀) u` has NO `dy_{i,j}` (`inStar5 u e_ij = true`)!
      have hm_eij : inStar5 m e_ij = false := comb_inStar5_m_mkEdge5_false q m hmi hmj
      have hu_eij : inStar5 (m.succAbove p_m.val.1) e_ij = true := by
        rw [← hpm]; simp [inStar5, upEdge5]
      have hv_eij : inStar5 (m.succAbove p_m.val.2) e_ij = true := by
        rw [← hpm]; simp [inStar5, upEdge5]
      have h2_zero : pderiv (Sum.inl e_ij) (upperPoly P₀ (pderiv (Sum.inr (Sum.inr p_m.val.1)) F) m *
          zPoly (pderiv (Sum.inr (slot5 (m.succAbove p_m.val.1) (m.succAbove p_m.val.2))) P₀) (m.succAbove p_m.val.1)) = 0 := by
        rw [upperPoly_eq_pureUpper_of_noZ P₀ m (pderiv_z_noZ_of_le_one hle1 _),
          Derivation.leibniz, smul_eq_mul, pderiv_inl_pureUpper_eq_zero m hm_eij,
          pderiv_inl_zPoly_eq_zero hu_eij]; ring
      have h3_zero : pderiv (Sum.inl e_ij) (upperPoly P₀ (pderiv (Sum.inr (Sum.inr p_m.val.2)) F) m *
          zPoly (pderiv (Sum.inr (slot5 (m.succAbove p_m.val.2) (m.succAbove p_m.val.1))) P₀) (m.succAbove p_m.val.2)) = 0 := by
        rw [upperPoly_eq_pureUpper_of_noZ P₀ m (pderiv_z_noZ_of_le_one hle1 _),
          Derivation.leibniz, smul_eq_mul, pderiv_inl_pureUpper_eq_zero m hm_eij,
          pderiv_inl_zPoly_eq_zero hv_eij]; ring
      -- Summand 1: `upperPoly P₀ (pderiv (inr (inl p_m)) F) m`!
      -- Check EVERY monomial `s ∈ (pderiv (inr (inl p_m)) F).support`:
      --   * If `zDeg14 s = 0`: `eval₂` gives `pureUpperMap m`, which has NO `dy_{i,j}` (`hm_eij`)!
      --   * If `zDeg14 s = 1` (unique `r` with `s (inr (inr r)) = 1`):
      --     Then `pderiv (inr (inr r)) F ≠ 0`, so by `hstruct r`, `s` has `B ⊆ {r}` (only `starEdge5 m r` in `dy`!),
      --     and `Z_{m.succAbove r}` has `dy` in `K₅ \ {m.succAbove r}`!
      --     - If `m.succAbove r ∈ {i, j}`: `Z_{m.succAbove r}` has NO `dy_{i,j}` (`inStar5 = true`) AND `starEdge5 m r ≠ e_ij`!
      --     - If `m.succAbove r ∉ {i, j}`: since `m` is the unique vertex outside `{i, j, e_y.1, e_y.2}`,
      --       `m.succAbove r` MUST BE ONE OF THE ENDPOINTS OF `e_y` (`inStar5 (m.succAbove r) e_y = true`)!
      --       So `Z_{m.succAbove r}` has NO `dy_{e_y}`, AND `dy_{star(m)}` has NO `dy_{e_y}` (`hm_ey`)!
      have h1_zero : pderiv (Sum.inl e_ij) (pderiv (Sum.inl e_y)
          (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p_m)) F) m)) = 0 := by
        set Fp := pderiv (Sum.inr (Sum.inl p_m)) F
        unfold upperPoly
        rw [Fp.as_sum, eval₂_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [eval₂_monomial]
        have hsn := mem_support_iff.mp hs; rw [coeff_pderiv] at hsn
        have hmemF : s + Finsupp.single (Sum.inr (Sum.inl p_m)) 1 ∈ F.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hsn)
        have hs_z : zDeg14 s ≤ 1 := by
          have h1 := hle1 _ hmemF
          simpa [zDeg14] using h1
        by_cases hsz0 : zDeg14 s = 0
        · -- `s` is `Z`-free: `eval₂` has NO `dy_{i,j}`!
          have hnoZs : ∀ r : Fin 4, (monomial s (Fp.coeff s)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
            have hts : t = s := by
              have := mem_support_iff.mp ht; rw [coeff_monomial] at this
              by_contra hne; exact this (if_neg (Ne.symm hne))
            rw [hts]
            have hle : s (Sum.inr (Sum.inr r)) ≤ zDeg14 s :=
              Finset.single_le_sum (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
            omega
          have heq_m : C (Fp.coeff s) * (s.prod fun x e ↦ upperEvalMap P₀ m x ^ e) =
              eval₂ C (pureUpperMap m) (monomial s (Fp.coeff s)) := by
            rw [← eval₂_monomial, ← upperPoly_eq_pureUpper_of_noZ P₀ m hnoZs]; rfl
          rw [heq_m, pderiv_comm_gen, pderiv_inl_pureUpper_eq_zero m hm_eij, map_zero]
        · -- `zDeg14 s = 1`: unique `r : Fin 4` with `s (inr (inr r)) = 1`!
          have hex_r : ∃ r : Fin 4, s (Sum.inr (Sum.inr r)) = 1 ∧ ∀ r' ≠ r, s (Sum.inr (Sum.inr r')) = 0 := by
            have hex1 : ∃ r : Fin 4, s (Sum.inr (Sum.inr r)) ≠ 0 := by
              by_contra hall; push Not at hall
              exact hsz0 (Finset.sum_eq_zero fun r _ ↦ hall r)
            obtain ⟨r, hr⟩ := hex1
            refine ⟨r, ?_, fun r' hr' ↦ ?_⟩
            · have hle : s (Sum.inr (Sum.inr r)) ≤ zDeg14 s :=
                Finset.single_le_sum (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              omega
            · have hle : s (Sum.inr (Sum.inr r')) + s (Sum.inr (Sum.inr r)) ≤ zDeg14 s := by
                have hsub : ({r', r} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
                have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) hsub (fun _ _ _ ↦ Nat.zero_le _)
                rw [Finset.sum_pair hr'] at hsum; exact hsum
              omega
          obtain ⟨r, hr1, hrother⟩ := hex_r
          -- Split `s = s_rest + single (inr (inr r)) 1` where `s_rest` is `Z`-free!
          let s_rest : Var14 →₀ ℕ := s - Finsupp.single (Sum.inr (Sum.inr r)) 1
          have hs_eq : s = s_rest + Finsupp.single (Sum.inr (Sum.inr r)) 1 := by
            ext x; simp only [s_rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hx
            · subst hx; omega
            · simp
          have hnoZ_rest : ∀ r' : Fin 4, (monomial s_rest (Fp.coeff s)).degreeOf (Sum.inr (Sum.inr r')) = 0 := by
            intro r'
            rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
            have hts : t = s_rest := by
              have := mem_support_iff.mp ht; rw [coeff_monomial] at this
              by_contra hne; exact this (if_neg (Ne.symm hne))
            subst hts
            dsimp only [s_rest]; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hrr' : r' = r
            · subst hrr'; simp [hr1]
            · have hne' : (Sum.inr (Sum.inr r) : Var14) ≠ Sum.inr (Sum.inr r') := fun h ↦
                hrr' (Sum.inr.inj (Sum.inr.inj h)).symm
              simp [hne', hrother r' hrr']
          have hfac : C (Fp.coeff s) * (s.prod fun x e ↦ upperEvalMap P₀ m x ^ e) =
              eval₂ C (pureUpperMap m) (monomial s_rest (Fp.coeff s)) * zPoly P₀ (m.succAbove r) := by
            have hmul : monomial s (Fp.coeff s) = monomial s_rest (Fp.coeff s) * monomial (Finsupp.single (Sum.inr (Sum.inr r)) 1) 1 := by rw [monomial_mul, mul_one, ← hs_eq]
            rw [← eval₂_monomial, hmul, eval₂_mul]
            have h1 : eval₂ C (upperEvalMap P₀ m) (monomial s_rest (Fp.coeff s)) =
                eval₂ C (pureUpperMap m) (monomial s_rest (Fp.coeff s)) :=
              upperPoly_eq_pureUpper_of_noZ P₀ m hnoZ_rest
            rw [h1]; congr 1
            rw [← MvPolynomial.X, eval₂_X]
            rfl
          rw [hfac]
          -- Case split on whether `m.succAbove r ∈ {i, j}` or NOT!
          by_cases hmr : m.succAbove r = i ∨ m.succAbove r = j
          · -- `inStar5 (m.succAbove r) e_ij = true`, so NEITHER factor depends on `Sum.inl e_ij`!
            have hstar_r : inStar5 (m.succAbove r) e_ij = true := by
              rcases hmr with h | h <;> rw [h]
              · exact comb_inStar5_succ_mkEdge5_succ_castSucc q
              · exact hj_eij
            rw [pderiv_comm_gen, Derivation.leibniz, smul_eq_mul,
              pderiv_inl_pureUpper_eq_zero m hm_eij, pderiv_inl_zPoly_eq_zero hstar_r]
            simp
          · -- `m.succAbove r ∉ {i, j}` and `m.succAbove r ≠ m`, so `m.succAbove r` MUST be an endpoint of `e_y`!
            have hstar_ey : inStar5 (m.succAbove r) e_y = true := by
              push Not at hmr
              have hmne : m.succAbove r ≠ m := Fin.succAbove_ne m r
              exact comb_inStar5_succAbove_ey_true q p_y hp_y_miss m hmi hmj hm_ey r hmr
            rw [Derivation.leibniz, smul_eq_mul,
              pderiv_inl_pureUpper_eq_zero m hm_ey, pderiv_inl_zPoly_eq_zero hstar_ey]
            simp
      rw [map_add, map_add, map_add, map_add, hpm, h1_zero,
        pderiv_comm_gen (Sum.inl e_ij) (Sum.inl e_y), h2_zero, map_zero,
        pderiv_comm_gen (Sum.inl e_ij) (Sum.inl e_y), h3_zero, map_zero]
      ring
    rw [hLHS, hRHS] at h3
    -- Yet BOTH factors of `hLHS` are nonzero!
    have hFq'_ne : pderiv (Sum.inl q) Fq ≠ 0 := fun h0 ↦
      hB1 (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inl q) hm₀).trans
        ((degreeOf_eq_zero_iff_pderiv_eq_zero _ Fq).mpr h0).le))
    have hnoZq' : ∀ r : Fin 4, (pderiv (Sum.inl q) Fq).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
      intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
      have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
      rw [hnoZq r] at hle; simp at hle; omega
    have hF_ne : eval₂ C (pureUpperMap i) (pderiv (Sum.inl q) Fq) ≠ 0 := by
      rw [← upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq']
      exact (upperPoly_eq_zero_iff_of_noZ P₀ i hnoZq').not.mpr hFq'_ne
    have hGq'_ne : pderiv (Sum.inl p_y) Gq ≠ 0 := fun h0 ↦
      hp_y (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inl p_y) hmG).trans
        ((degreeOf_eq_zero_iff_pderiv_eq_zero _ Gq).mpr h0).le))
    have hG_ne : zPoly (pderiv (Sum.inl p_y) Gq) j ≠ 0 := (zPoly_eq_zero_iff j _).not.mpr hGq'_ne
    exact mul_ne_zero hF_ne hG_ne h3
  · -- **Subcase 3b (`|A| ≥ 1`, `∃ p₀, m₀ (inr (inl p₀)) ≠ 0`, `m₀ (inl q) = 0`):**
    -- Pick `p₀` with `m₀ (inr (inl p₀)) ≠ 0`; by `hA_sub`, `p₀` misses `q`!
    -- So `e_z := upEdge5 i p₀` is an edge inside the triangle `K₅ \ {i, j}`!
    -- Its two endpoints are `w₁ := i.succAbove p₀.1` and `w₂ := i.succAbove p₀.2` (both `∉ {i, j}`!).
    -- By `exists_pos_oppPairSet_of_eval_const_one` applied to `Gq` on `{slot5 j w₁, slot5 j w₂}`:
    -- at least one of `m ∈ {w₁, w₂}` has `subDeg (dyK5Set m) (zPoly Gq j) ≥ 1`, i.e., `∃ p_y` in `Gq.support`
    -- with `e_y := upEdge5 j p_y` having `inStar5 m e_y = false`!
    -- For THAT `m ∈ {w₁, w₂}`, `inStar5 m e_z = true`, `inStar5 m e_y = false`, and `m ∉ {i, j}`!
    obtain ⟨p₀, hp₀⟩ := hA1
    have hp0_miss : p₀.val.1 ≠ q ∧ p₀.val.2 ≠ q := by
      constructor <;> intro h <;> exact hp₀ (Nat.eq_zero_of_le_zero
        ((monomial_le_degreeOf (Sum.inr (Sum.inl p₀)) hm₀).trans (hA_sub p₀ (by simp [h])).le))
    let e_z : Edge5 := upEdge5 i p₀
    let w₁ : Fin 5 := e_z.val.1
    let w₂ : Fin 5 := e_z.val.2
    have hw_ne : w₁ ≠ w₂ := e_z.property.ne
    have hw1_ne : w₁ ≠ i ∧ w₁ ≠ j := comb_upEdge5_succ_val1_ne q p₀ hp0_miss
    have hw2_ne : w₂ ≠ i ∧ w₂ ≠ j := comb_upEdge5_succ_val2_ne q p₀ hp0_miss
    have hsl_ne : slot5 j w₁ ≠ slot5 j w₂ := fun h ↦
      hw_ne (by rw [← succAbove_slot5 hw1_ne.2, ← succAbove_slot5 hw2_ne.2, h])
    have hGq_MA : ∀ u, Gq.degreeOf u ≤ 1 := by
      intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
      have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      exact (show s u ≤ (s + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) u by simp).trans
        ((monomial_le_degreeOf u hmem).trans (hP₀_MA u))
    have hpos := exists_pos_oppPairSet_of_eval_const_one hGq_ne hGq_MA
      (fun s hs ↦ by rw [hGq_dy s hs]; exact hd₀) hGq_c1 hsl_ne
    have hex_m : ∃ m : Fin 5, m ≠ i ∧ m ≠ j ∧ inStar5 m e_z = true ∧
        ∃ p_y : Pair4, pderiv (Sum.inl p_y) Gq ≠ 0 ∧ inStar5 m (upEdge5 j p_y) = false := by
      have extract (m : Fin 5) (hmi : m ≠ i) (hmj : m ≠ j) (hmz : inStar5 m e_z = true)
          (h1 : 1 ≤ subDeg (oppPairSet (slot5 j m)) Gq) :
          ∃ p_y : Pair4, pderiv (Sum.inl p_y) Gq ≠ 0 ∧ inStar5 m (upEdge5 j p_y) = false := by
        have hne0 : subDeg (oppPairSet (slot5 j m)) Gq ≠ 0 := by omega
        have hex := not_forall.mp ((subDeg_eq_zero_iff (oppPairSet (slot5 j m)) Gq).not.mp hne0)
        obtain ⟨u, hu⟩ := hex
        push Not at hu
        obtain ⟨hu_mem, hu_deg⟩ := hu
        cases u with
        | inl p_y =>
          refine ⟨p_y, (degreeOf_eq_zero_iff_pderiv_eq_zero _ Gq).not.mp hu_deg, ?_⟩
          simp only [oppPairSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu_mem
          exact comb_inStar5_m_upEdge5_false_of_miss m j hmj p_y hu_mem
        | inr r => simp [oppPairSet] at hu_mem
      rcases hpos with h1 | h2
      · exact ⟨w₁, hw1_ne.1, hw1_ne.2, by simp [inStar5, w₁], extract w₁ hw1_ne.1 hw1_ne.2 (by simp [inStar5, w₁]) h1⟩
      · exact ⟨w₂, hw2_ne.1, hw2_ne.2, by simp [inStar5, w₂], extract w₂ hw2_ne.1 hw2_ne.2 (by simp [inStar5, w₂]) h2⟩
    obtain ⟨m, hmi, hmj, hm_ez, p_y, hp_y_ne, hm_ey⟩ := hex_m
    let e_y : Edge5 := upEdge5 j p_y
    -- Also `p_y` misses `q` (by `hG_sub`), so `inStar5 i e_y = false`!
    have hp_y_miss : p_y.val.1 ≠ q ∧ p_y.val.2 ≠ q := by
      constructor <;> intro h <;> exact hp_y_ne ((degreeOf_eq_zero_iff_pderiv_eq_zero _ Gq).mp (hG_sub p_y (by simp [h])))
    have hi_ey : inStar5 i e_y = false := comb_inStar5_succ_upEdge5_castSucc_false q p_y hp_y_miss
    -- Differentiate `upperPoly P₀ F i = upperPoly P₀ F m` by `pderiv (inr e_z) ∘ pderiv (inl e_y) ∘ pderiv (inr e_ij)`!
    -- Wait: to kill the `k ∈ {w₁, w₂}` term on `upper_m` cleanly, evaluate `dy` off `K₅ \ {i, j}` to `0` first!
    -- Actually even simpler: on `upper_m`, `pderiv (inr e_z) (pderiv (inl e_y) (pderiv (inr e_ij) (upper_m)))`!
    -- Check the 4 terms of `upper_m` after `pderiv (inr e_ij)`:
    --   (1) `S' = ∅`: `pderiv (inl e_y)` = 0 (since `hm_ey : inStar5 m e_y = false`!)
    --   (2) `k ∈ {i, j}` (`p_m.1`, `p_m.2`): `pderiv (inr e_z)` = 0 (since `hm_ez : inStar5 m e_z = true`, AND `Gq` has NO `dz`!)
    --   (3) `k ∉ {i, j, m}`: `p_m` is in `A'`, leaving `pureUpper m (s_rest) * zPoly P₀ k`!
    --       Since `m ≠ i, j` and `k ≠ m, i, j`, `k` is one of the 2 remaining vertices of `K₅ \ {i, j}`!
    --       What is `pderiv (inr e_z) (pureUpper m (s_rest) * zPoly P₀ k)`?
    --       * `pureUpper m` has NO `inr e_z` (`hm_ez : inStar5 m e_z = true`!)!
    --       * `zPoly P₀ k` has `pderiv (inr e_z) (zPoly P₀ k) = zPoly (∂_{slot5 k m} P₀) k` (if `e_z` touches `k`) or `0`!
    --       * **WAIT:** if `e_z` touches `k`, then `e_z = {m, k}` (since `e_z` touches `m` and lies in `K₅ \ {i, j}`!),
    --         so `r_k := slot5 k m`, and `zPoly (∂_{r_k} P₀) k` is `zPoly G_{r_k} k`!
    --         BY `hstruct` APPLIED TO `r_m := slot5 m k`, IF `F_{r_m} ≠ 0`, `G_{r_k}` MIGHT NOT BE `G_{r_m}`!
    --         HOLD ON: `e_y` IS IN `K₅ \ {i, j}` AND `hm_ey : inStar5 m e_y = false`, SO `e_y` MUST BE THE UNIQUE EDGE
    --         OF `K₅ \ {i, j}` OPPOSITE `m` — i.e., `e_y` TOUCHES **BOTH** VERTICES OF `Fin 5 \ {i, j, m}`!!
    --         SO `inStar5 k e_y = true` FOR **EVERY** `k ∉ {i, j, m}`!!
    --         THEREFORE `pderiv (inl e_y) (zPoly P₀ k) = 0` AND `pderiv (inl e_y) (pureUpper m) = 0`!!
    -- OH!! MY!! GOD!! `e_y` TOUCHES BOTH `k ∉ {i, j, m}`, SO `pderiv (inl e_y)` KILLS `k ∉ {i, j, m}` IN ONE LINE WITHOUT ANY SPECIALIZATION!!
    have heq_im : upperPoly P₀ F i = upperPoly P₀ F m := by rw [hinv i, hinv m]
    have h3 := congrArg (fun R ↦ pderiv (Sum.inr e_z) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) R))) heq_im
    have hnoZq := pderiv_z_noZ_of_le_one hle1 q
    have hGq'_noDz : pderiv (Sum.inr e_z) (zPoly (pderiv (Sum.inl p_y) Gq) j) = 0 := by
      rw [← degreeOf_eq_zero_iff_pderiv_eq_zero]
      -- `Gq` has zero `dz`-degree, so `pderiv (inl p_y) Gq` has zero `dz`-degree, so `zPoly` has zero `inr e_z`-degree!
      rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
      by_cases hstar : inStar5 j e_z = false
      · exact pderiv_inr_zPoly_eq_zero hstar _
      · have htrue : inStar5 j e_z = true := by cases h' : inStar5 j e_z <;> [exact absurd h' hstar; rfl]
        have hfalse : inStar5 j e_z = false := comb_inStar5_castSucc_upEdge5_succ_false q p₀ hp0_miss
        rw [hfalse] at htrue; exact Bool.noConfusion htrue
    have hLHS : pderiv (Sum.inr e_z) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) (upperPoly P₀ F i))) =
        eval₂ C (pureUpperMap i) (pderiv (Sum.inr (Sum.inl p₀)) Fq) * zPoly (pderiv (Sum.inl p_y) Gq) j := by
      dsimp only [e_ij]
      rw [pderiv_inr_mkEdge5_upperPoly hij, hsij, hsji, upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_inl_pureUpper_eq_zero i hi_ey, mul_zero, add_zero]
      dsimp only [e_y]
      rw [pderiv_inl_upEdge5_zPoly, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hGq'_noDz, mul_zero, zero_add, mul_comm]
      dsimp only [e_z]
      rw [pderiv_inr_upEdge5_pureUpper]
    have hex_pm : ∃ p_m : Pair4, upEdge5 m p_m = e_ij := comb_exists_pm_mkEdge5 q m hmi hmj
    obtain ⟨p_m, hpm⟩ := hex_pm
    have hRHS : pderiv (Sum.inr e_z) (pderiv (Sum.inl e_y) (pderiv (Sum.inr e_ij) (upperPoly P₀ F m))) = 0 := by
      rw [← hpm, pderiv_inr_upEdge5_upperPoly m p_m F]
      -- Summands 2 & 3 (`u, v ∈ {i, j}`): `pderiv (inr e_z)` vanishes on BOTH factors!
      -- (`pureUpper m` has `hm_ez : inStar5 m e_z = true`, and `zPoly (∂ P₀) u` has `inStar5 u e_z = false` since `e_z ⊆ K₅ \ {i, j}`!)
      have hu_ez : inStar5 (m.succAbove p_m.val.1) e_z = false := by
        have hmem_ij : m.succAbove p_m.val.1 = i ∨ m.succAbove p_m.val.1 = j := by
          exact comb_succAbove_pm_1_mem q m hmi hmj p_m (congrArg (fun x ↦ x.val.1) hpm)
        rcases hmem_ij with h | h <;> rw [h]
        · exact inStar5_upEdge5_self i p₀
        · exact comb_inStar5_castSucc_upEdge5_succ_false q p₀ hp0_miss
      have hv_ez : inStar5 (m.succAbove p_m.val.2) e_z = false := by
        have hmem_ij : m.succAbove p_m.val.2 = i ∨ m.succAbove p_m.val.2 = j := by
          exact comb_succAbove_pm_2_mem q m hmi hmj p_m (congrArg (fun x ↦ x.val.2) hpm)
        rcases hmem_ij with h | h <;> rw [h]
        · exact inStar5_upEdge5_self i p₀
        · exact comb_inStar5_castSucc_upEdge5_succ_false q p₀ hp0_miss
      have h2_zero : pderiv (Sum.inr e_z) (upperPoly P₀ (pderiv (Sum.inr (Sum.inr p_m.val.1)) F) m *
          zPoly (pderiv (Sum.inr (slot5 (m.succAbove p_m.val.1) (m.succAbove p_m.val.2))) P₀) (m.succAbove p_m.val.1)) = 0 := by
        rw [upperPoly_eq_pureUpper_of_noZ P₀ m (pderiv_z_noZ_of_le_one hle1 _),
          Derivation.leibniz, smul_eq_mul, pderiv_inr_pureUpper_eq_zero m hm_ez,
          pderiv_inr_zPoly_eq_zero hu_ez]; ring
      have h3_zero : pderiv (Sum.inr e_z) (upperPoly P₀ (pderiv (Sum.inr (Sum.inr p_m.val.2)) F) m *
          zPoly (pderiv (Sum.inr (slot5 (m.succAbove p_m.val.2) (m.succAbove p_m.val.1))) P₀) (m.succAbove p_m.val.2)) = 0 := by
        rw [upperPoly_eq_pureUpper_of_noZ P₀ m (pderiv_z_noZ_of_le_one hle1 _),
          Derivation.leibniz, smul_eq_mul, pderiv_inr_pureUpper_eq_zero m hm_ez,
          pderiv_inr_zPoly_eq_zero hv_ez]; ring
      -- Summand 1: `pderiv (inr e_z) (pderiv (inl e_y) (upperPoly P₀ Fp m)) = 0`!
      have h1_zero : pderiv (Sum.inr e_z) (pderiv (Sum.inl e_y)
          (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p_m)) F) m)) = 0 := by
        set Fp := pderiv (Sum.inr (Sum.inl p_m)) F
        unfold upperPoly
        rw [Fp.as_sum, eval₂_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [eval₂_monomial]
        have hsn := mem_support_iff.mp hs; rw [coeff_pderiv] at hsn
        have hmemF : s + Finsupp.single (Sum.inr (Sum.inl p_m)) 1 ∈ F.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hsn)
        have hs_z : zDeg14 s ≤ 1 := by simpa [zDeg14] using hle1 _ hmemF
        by_cases hsz0 : zDeg14 s = 0
        · have hnoZs : ∀ r : Fin 4, (monomial s (Fp.coeff s)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
            have hts : t = s := by
              have := mem_support_iff.mp ht; rw [coeff_monomial] at this
              by_contra hne; exact this (if_neg (Ne.symm hne))
            rw [hts]
            exact Nat.le_of_eq (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans (le_of_eq hsz0)))
          have heq_m : C (Fp.coeff s) * (s.prod fun x e ↦ upperEvalMap P₀ m x ^ e) =
              eval₂ C (pureUpperMap m) (monomial s (Fp.coeff s)) := by
            rw [← eval₂_monomial, ← upperPoly_eq_pureUpper_of_noZ P₀ m hnoZs]; rfl
          rw [heq_m, pderiv_inl_pureUpper_eq_zero m hm_ey, map_zero]
        · have hex_r : ∃ r : Fin 4, s (Sum.inr (Sum.inr r)) = 1 ∧ ∀ r' ≠ r, s (Sum.inr (Sum.inr r')) = 0 := by
            have hex1 : ∃ r : Fin 4, s (Sum.inr (Sum.inr r)) ≠ 0 := by
              by_contra hall; push Not at hall
              exact hsz0 (Finset.sum_eq_zero fun r _ ↦ hall r)
            obtain ⟨r, hr⟩ := hex1
            refine ⟨r, ?_, fun r' hr' ↦ ?_⟩
            · have hle : s (Sum.inr (Sum.inr r)) ≤ zDeg14 s :=
                Finset.single_le_sum (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              omega
            · have hle : s (Sum.inr (Sum.inr r')) + s (Sum.inr (Sum.inr r)) ≤ zDeg14 s := by
                have hsub : ({r', r} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
                have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) hsub (fun _ _ _ ↦ Nat.zero_le _)
                rw [Finset.sum_pair hr'] at hsum; exact hsum
              omega
          obtain ⟨r, hr1, hrother⟩ := hex_r
          let s_rest : Var14 →₀ ℕ := s - Finsupp.single (Sum.inr (Sum.inr r)) 1
          have hs_eq : s = s_rest + Finsupp.single (Sum.inr (Sum.inr r)) 1 := by
            ext x; simp only [s_rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hx
            · subst hx; omega
            · simp
          have hnoZ_rest : ∀ r' : Fin 4, (monomial s_rest (Fp.coeff s)).degreeOf (Sum.inr (Sum.inr r')) = 0 := by
            intro r'; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
            have hts : t = s_rest := by
              have := mem_support_iff.mp ht; rw [coeff_monomial] at this
              by_contra hne; exact this (if_neg (Ne.symm hne))
            subst hts
            dsimp only [s_rest]; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hrr' : r' = r
            · subst hrr'; simp [hr1]
            · have hne' : (Sum.inr (Sum.inr r) : Var14) ≠ Sum.inr (Sum.inr r') := fun h ↦
                hrr' (Sum.inr.inj (Sum.inr.inj h)).symm
              simp [hne', hrother r' hrr']
          have hfac : C (Fp.coeff s) * (s.prod fun x e ↦ upperEvalMap P₀ m x ^ e) =
              eval₂ C (pureUpperMap m) (monomial s_rest (Fp.coeff s)) * zPoly P₀ (m.succAbove r) := by
            have hmul : monomial s (Fp.coeff s) = monomial s_rest (Fp.coeff s) * monomial (Finsupp.single (Sum.inr (Sum.inr r)) 1) 1 := by rw [monomial_mul, mul_one, ← hs_eq]
            rw [← eval₂_monomial, hmul, eval₂_mul]
            have h1 : eval₂ C (upperEvalMap P₀ m) (monomial s_rest (Fp.coeff s)) =
                eval₂ C (pureUpperMap m) (monomial s_rest (Fp.coeff s)) :=
              upperPoly_eq_pureUpper_of_noZ P₀ m hnoZ_rest
            rw [h1]; congr 1
            rw [← MvPolynomial.X, eval₂_X]
            rfl
          rw [hfac]
          by_cases hmr : m.succAbove r = i ∨ m.succAbove r = j
          · -- `m.succAbove r ∈ {i, j}`: `inStar5 (m.succAbove r) e_z = false`, so `pderiv (inr e_z)` kills BOTH factors!
            have hnot_ez : inStar5 (m.succAbove r) e_z = false := by
              rcases hmr with h | h <;> rw [h]
              · exact inStar5_upEdge5_self i p₀
              · exact comb_inStar5_castSucc_upEdge5_succ_false q p₀ hp0_miss
            rw [pderiv_comm_gen, Derivation.leibniz, smul_eq_mul,
              pderiv_inr_pureUpper_eq_zero m hm_ez, pderiv_inr_zPoly_eq_zero hnot_ez]
            simp
          · -- `m.succAbove r ∉ {i, j}` and `≠ m`, so `m.succAbove r` is an endpoint of `e_y`!
            have hstar_ey : inStar5 (m.succAbove r) e_y = true := by
              push Not at hmr
              exact comb_inStar5_succAbove_ey_true q p_y hp_y_miss m hmi hmj hm_ey r hmr
            rw [Derivation.leibniz, smul_eq_mul,
              pderiv_inl_pureUpper_eq_zero m hm_ey, pderiv_inl_zPoly_eq_zero hstar_ey]
            simp
      rw [map_add, map_add, map_add, map_add, h1_zero,
        pderiv_comm_gen (Sum.inr e_z) (Sum.inl e_y), h2_zero, map_zero,
        pderiv_comm_gen (Sum.inr e_z) (Sum.inl e_y), h3_zero, map_zero]
      ring
    rw [hLHS, hRHS] at h3
    have hFq'_ne : pderiv (Sum.inr (Sum.inl p₀)) Fq ≠ 0 := fun h0 ↦
      hp₀ (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inl p₀)) hm₀).trans
        ((degreeOf_eq_zero_iff_pderiv_eq_zero _ Fq).mpr h0).le))
    have hnoZq' : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p₀)) Fq).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
      intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
      have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
      rw [hnoZq r] at hle; simp at hle; omega
    have hF_ne : eval₂ C (pureUpperMap i) (pderiv (Sum.inr (Sum.inl p₀)) Fq) ≠ 0 := by
      rw [← upperPoly_eq_pureUpper_of_noZ P₀ i hnoZq']
      exact (upperPoly_eq_zero_iff_of_noZ P₀ i hnoZq').not.mpr hFq'_ne
    have hG_ne : zPoly (pderiv (Sum.inl p_y) Gq) j ≠ 0 := (zPoly_eq_zero_iff j _).not.mpr hp_y_ne
    exact mul_ne_zero hF_ne hG_ne h3

/-! ### 5. Higher `Z`-Degree (`k_max ≥ 2`) and Full `pure_scalar_dy_dz_eq_zero` -/

/-- Iterated `Z`-partial derivative over `T : Finset (Fin 4)` (fixed order `0, 1, 2, 3`). -/
private def iterZDeriv (T : Finset (Fin 4)) (F : MvPolynomial Var14 K) : MvPolynomial Var14 K :=
  let f0 := if (0 : Fin 4) ∈ T then pderiv (Sum.inr (Sum.inr (0 : Fin 4))) F else F
  let f1 := if (1 : Fin 4) ∈ T then pderiv (Sum.inr (Sum.inr (1 : Fin 4))) f0 else f0
  let f2 := if (2 : Fin 4) ∈ T then pderiv (Sum.inr (Sum.inr (2 : Fin 4))) f1 else f1
  if (3 : Fin 4) ∈ T then pderiv (Sum.inr (Sum.inr (3 : Fin 4))) f2 else f2

/-- Iterated `dz_{star(m)}`-partial derivative over `T : Finset (Fin 4)` (fixed order `0, 1, 2, 3`). -/
private def iterStarDzDeriv (m : Fin 5) (T : Finset (Fin 4)) (Q : MvPolynomial Var20 K) :
    MvPolynomial Var20 K :=
  let g0 := if (0 : Fin 4) ∈ T then pderiv (Sum.inr (starEdge5 m 0)) Q else Q
  let g1 := if (1 : Fin 4) ∈ T then pderiv (Sum.inr (starEdge5 m 1)) g0 else g0
  let g2 := if (2 : Fin 4) ∈ T then pderiv (Sum.inr (starEdge5 m 2)) g1 else g1
  if (3 : Fin 4) ∈ T then pderiv (Sum.inr (starEdge5 m 3)) g2 else g2

private theorem iterZDeriv_pderiv_comm (T : Finset (Fin 4)) (w : Var14) (F : MvPolynomial Var14 K) :
    iterZDeriv T (pderiv w F) = pderiv w (iterZDeriv T F) := by
  have step (q : Fin 4) (G : MvPolynomial Var14 K) :
      (if q ∈ T then pderiv (Sum.inr (Sum.inr q)) (pderiv w G) else pderiv w G) =
        pderiv w (if q ∈ T then pderiv (Sum.inr (Sum.inr q)) G else G) := by
    split_ifs <;> [exact pderiv_comm_gen _ _ _; rfl]
  unfold iterZDeriv; dsimp only
  rw [step 0, step 1, step 2, step 3]

private theorem iterStarDzDeriv_pderiv_comm (m : Fin 5) (T : Finset (Fin 4)) (w : Var20)
    (Q : MvPolynomial Var20 K) :
    iterStarDzDeriv m T (pderiv w Q) = pderiv w (iterStarDzDeriv m T Q) := by
  have step (q : Fin 4) (G : MvPolynomial Var20 K) :
      (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) (pderiv w G) else pderiv w G) =
        pderiv w (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) G else G) := by
    split_ifs <;> [exact pderiv_comm_gen _ _ _; rfl]
  unfold iterStarDzDeriv; dsimp only
  rw [step 0, step 1, step 2, step 3]

private theorem iterStarDzDeriv_zero (m : Fin 5) (T : Finset (Fin 4)) :
    iterStarDzDeriv m T (0 : MvPolynomial Var20 K) = 0 := by
  unfold iterStarDzDeriv; split_ifs <;> simp

private theorem iterStarDzDeriv_add (m : Fin 5) (T : Finset (Fin 4)) (A B : MvPolynomial Var20 K) :
    iterStarDzDeriv m T (A + B) = iterStarDzDeriv m T A + iterStarDzDeriv m T B := by
  have step (q : Fin 4) (X Y : MvPolynomial Var20 K) :
      (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) (X + Y) else X + Y) =
        (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) X else X) +
        (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) Y else Y) := by
    split_ifs <;> [exact map_add _ _ _; rfl]
  unfold iterStarDzDeriv; dsimp only
  rw [step 0, step 1, step 2, step 3]

private theorem iterStarDzDeriv_mul_of_pderiv_zero (m : Fin 5) (T : Finset (Fin 4))
    (A B : MvPolynomial Var20 K)
    (hB : ∀ q ∈ T, pderiv (Sum.inr (starEdge5 m q)) B = 0) :
    iterStarDzDeriv m T (A * B) = iterStarDzDeriv m T A * B := by
  have step (q : Fin 4) (X : MvPolynomial Var20 K) :
      (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) (X * B) else X * B) =
        (if q ∈ T then pderiv (Sum.inr (starEdge5 m q)) X else X) * B := by
    split_ifs with hq
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hB q hq, mul_zero, zero_add, mul_comm]
    · rfl
  unfold iterStarDzDeriv; dsimp only
  rw [step 0, step 1, step 2, step 3]

private theorem iterStarDzDeriv_upperPoly (P₀ : MvPolynomial Var10 K) (m : Fin 5)
    (T : Finset (Fin 4)) (F : MvPolynomial Var14 K) :
    iterStarDzDeriv m T (upperPoly P₀ F m) =
      upperPoly P₀ (iterZDeriv T F) m *
        ∏ q ∈ T, zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q) := by
  -- One-step lemma for a single `q : Fin 4`:
  have h1 (q : Fin 4) (G : MvPolynomial Var14 K) :
      pderiv (Sum.inr (starEdge5 m q)) (upperPoly P₀ G m) =
        upperPoly P₀ (pderiv (Sum.inr (Sum.inr q)) G) m *
          zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q) := by
    have hne : m ≠ m.succAbove q := (Fin.succAbove_ne m q).symm
    have he : starEdge5 m q = mkEdge5 m (m.succAbove q) hne := by
      rw [← starEdge5_eq_mkEdge5 hne, slot5_succAbove]
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, slot5_succAbove]
  have hdz_z (q₁ q₂ : Fin 4) (hne : q₁ ≠ q₂) :
      pderiv (Sum.inr (starEdge5 m q₁))
        (zPoly (pderiv (Sum.inr (slot5 (m.succAbove q₂) m)) P₀) (m.succAbove q₂)) = 0 := by
    have hnot : inStar5 (m.succAbove q₂) (starEdge5 m q₁) = false := comb_inStar5_succAbove_starEdge5_false m q₁ q₂ hne
    exact pderiv_inr_zPoly_eq_zero hnot _
  -- Expand product over `T ⊆ {0, 1, 2, 3}` using `Fin.prod_univ_four` on indicator!
  have hprod : (∏ q ∈ T, zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q)) =
      (if (0 : Fin 4) ∈ T then zPoly (pderiv (Sum.inr (slot5 (m.succAbove 0) m)) P₀) (m.succAbove 0) else 1) *
      (if (1 : Fin 4) ∈ T then zPoly (pderiv (Sum.inr (slot5 (m.succAbove 1) m)) P₀) (m.succAbove 1) else 1) *
      (if (2 : Fin 4) ∈ T then zPoly (pderiv (Sum.inr (slot5 (m.succAbove 2) m)) P₀) (m.succAbove 2) else 1) *
      (if (3 : Fin 4) ∈ T then zPoly (pderiv (Sum.inr (slot5 (m.succAbove 3) m)) P₀) (m.succAbove 3) else 1) := by
    have hprod_eq : (∏ q : Fin 4, if q ∈ T then zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q) else 1) =
        ∏ q ∈ T, zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q) := by
      rw [← Finset.prod_subset (Finset.subset_univ T) (fun q _ hq ↦ if_neg hq)]
      exact Finset.prod_congr rfl fun q hq ↦ if_pos hq
    rw [← hprod_eq, Fin.prod_univ_four]
  rw [hprod]
  unfold iterStarDzDeriv iterZDeriv
  -- Apply step by step for `0, 1, 2, 3`!
  set z0 := zPoly (pderiv (Sum.inr (slot5 (m.succAbove 0) m)) P₀) (m.succAbove 0)
  set z1 := zPoly (pderiv (Sum.inr (slot5 (m.succAbove 1) m)) P₀) (m.succAbove 1)
  set z2 := zPoly (pderiv (Sum.inr (slot5 (m.succAbove 2) m)) P₀) (m.succAbove 2)
  set z3 := zPoly (pderiv (Sum.inr (slot5 (m.succAbove 3) m)) P₀) (m.succAbove 3)
  have h10 : pderiv (Sum.inr (starEdge5 m 1)) z0 = 0 := hdz_z 1 0 (by decide)
  have h20 : pderiv (Sum.inr (starEdge5 m 2)) z0 = 0 := hdz_z 2 0 (by decide)
  have h21 : pderiv (Sum.inr (starEdge5 m 2)) z1 = 0 := hdz_z 2 1 (by decide)
  have h30 : pderiv (Sum.inr (starEdge5 m 3)) z0 = 0 := hdz_z 3 0 (by decide)
  have h31 : pderiv (Sum.inr (starEdge5 m 3)) z1 = 0 := hdz_z 3 1 (by decide)
  have h32 : pderiv (Sum.inr (starEdge5 m 3)) z2 = 0 := hdz_z 3 2 (by decide)
  dsimp only [z0, z1, z2, z3] at h10 h20 h21 h30 h31 h32
  by_cases hc0 : (0 : Fin 4) ∈ T <;> by_cases hc1 : (1 : Fin 4) ∈ T <;>
    by_cases hc2 : (2 : Fin 4) ∈ T <;> by_cases hc3 : (3 : Fin 4) ∈ T <;>
    simp only [hc0, hc1, hc2, hc3, ↓reduceIte, h1, Derivation.leibniz, smul_eq_mul,
      h10, h20, h21, h30, h31, h32, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;> ring

private theorem iterZDeriv_empty (F : MvPolynomial Var14 K) :
    iterZDeriv (∅ : Finset (Fin 4)) F = F := by
  unfold iterZDeriv; simp

private theorem iterZDeriv_insert_mem {q : Fin 4} {T : Finset (Fin 4)} (hq : q ∉ T)
    (F : MvPolynomial Var14 K) :
    iterZDeriv (insert q T) F = pderiv (Sum.inr (Sum.inr q)) (iterZDeriv T F) := by
  have step (a r : Fin 4) (G : MvPolynomial Var14 K) :
      (if r ∈ T then pderiv (Sum.inr (Sum.inr r)) (pderiv (Sum.inr (Sum.inr a)) G) else pderiv (Sum.inr (Sum.inr a)) G) =
        pderiv (Sum.inr (Sum.inr a)) (if r ∈ T then pderiv (Sum.inr (Sum.inr r)) G else G) := by
    split_ifs <;> [exact pderiv_comm_gen _ _ _; rfl]
  fin_cases q
  · change iterZDeriv (insert (0 : Fin 4) T) F = pderiv (Sum.inr (Sum.inr 0)) (iterZDeriv T F)
    have hq0 : (0 : Fin 4) ∉ T := hq
    unfold iterZDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, false_or, true_or, ↓reduceIte, hq0]
    rw [step 0 1, step 0 2, step 0 3]
  · change iterZDeriv (insert (1 : Fin 4) T) F = pderiv (Sum.inr (Sum.inr 1)) (iterZDeriv T F)
    have hq1 : (1 : Fin 4) ∉ T := hq
    unfold iterZDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide, false_or, true_or, ↓reduceIte, hq1]
    rw [step 1 2, step 1 3]
  · change iterZDeriv (insert (2 : Fin 4) T) F = pderiv (Sum.inr (Sum.inr 2)) (iterZDeriv T F)
    have hq2 : (2 : Fin 4) ∉ T := hq
    unfold iterZDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide, false_or, true_or, ↓reduceIte, hq2]
    rw [step 2 3]
  · change iterZDeriv (insert (3 : Fin 4) T) F = pderiv (Sum.inr (Sum.inr 3)) (iterZDeriv T F)
    have hq3 : (3 : Fin 4) ∉ T := hq
    unfold iterZDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, false_or, true_or, ↓reduceIte, hq3]

private theorem iterStarDzDeriv_insert_mem (m : Fin 5) {q : Fin 4} {T : Finset (Fin 4)} (hq : q ∉ T)
    (Q : MvPolynomial Var20 K) :
    iterStarDzDeriv m (insert q T) Q = pderiv (Sum.inr (starEdge5 m q)) (iterStarDzDeriv m T Q) := by
  have step (a r : Fin 4) (G : MvPolynomial Var20 K) :
      (if r ∈ T then pderiv (Sum.inr (starEdge5 m r)) (pderiv (Sum.inr (starEdge5 m a)) G)
       else pderiv (Sum.inr (starEdge5 m a)) G) =
        pderiv (Sum.inr (starEdge5 m a)) (if r ∈ T then pderiv (Sum.inr (starEdge5 m r)) G else G) := by
    split_ifs <;> [exact pderiv_comm_gen _ _ _; rfl]
  fin_cases q
  · change iterStarDzDeriv m (insert (0 : Fin 4) T) Q = pderiv (Sum.inr (starEdge5 m 0)) (iterStarDzDeriv m T Q)
    have hq0 : (0 : Fin 4) ∉ T := hq
    unfold iterStarDzDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, false_or, true_or, ↓reduceIte, hq0]
    rw [step 0 1, step 0 2, step 0 3]
  · change iterStarDzDeriv m (insert (1 : Fin 4) T) Q = pderiv (Sum.inr (starEdge5 m 1)) (iterStarDzDeriv m T Q)
    have hq1 : (1 : Fin 4) ∉ T := hq
    unfold iterStarDzDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide, false_or, true_or, ↓reduceIte, hq1]
    rw [step 1 2, step 1 3]
  · change iterStarDzDeriv m (insert (2 : Fin 4) T) Q = pderiv (Sum.inr (starEdge5 m 2)) (iterStarDzDeriv m T Q)
    have hq2 : (2 : Fin 4) ∉ T := hq
    unfold iterStarDzDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide, false_or, true_or, ↓reduceIte, hq2]
    rw [step 2 3]
  · change iterStarDzDeriv m (insert (3 : Fin 4) T) Q = pderiv (Sum.inr (starEdge5 m 3)) (iterStarDzDeriv m T Q)
    have hq3 : (3 : Fin 4) ∉ T := hq
    unfold iterStarDzDeriv; dsimp only
    simp only [Finset.mem_insert, eq_self_iff_true, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, false_or, true_or, ↓reduceIte, hq3]

private theorem iterZDeriv_singleton (b : Fin 4) (F : MvPolynomial Var14 K) :
    iterZDeriv ({b} : Finset (Fin 4)) F = pderiv (Sum.inr (Sum.inr b)) F := by
  fin_cases b <;> unfold iterZDeriv <;> simp

private theorem iterZDeriv_pair {a b : Fin 4} (hab : a ≠ b) (F : MvPolynomial Var14 K) :
    iterZDeriv ({a, b} : Finset (Fin 4)) F =
      pderiv (Sum.inr (Sum.inr b)) (pderiv (Sum.inr (Sum.inr a)) F) := by
  rw [iterZDeriv_insert_mem (by simp [hab]), iterZDeriv_singleton, pderiv_comm_gen]

private theorem iterZDeriv_triple {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : MvPolynomial Var14 K) :
    iterZDeriv ({a, b, c} : Finset (Fin 4)) F =
      pderiv (Sum.inr (Sum.inr c)) (pderiv (Sum.inr (Sum.inr b)) (pderiv (Sum.inr (Sum.inr a)) F)) := by
  rw [iterZDeriv_insert_mem (by simp [hab, hac]), iterZDeriv_pair hbc,
    pderiv_comm_gen (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr c)),
    pderiv_comm_gen (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))]

private theorem iterZDeriv_zDeg_le (T : Finset (Fin 4)) (R : MvPolynomial Var14 K) (b : ℕ)
    (hRb : ∀ s ∈ R.support, zDeg14 s ≤ b) :
    ∀ s ∈ (iterZDeriv T R).support, zDeg14 s ≤ b - T.card := by
  have hstep : ∀ (q : Fin 4) (R' : MvPolynomial Var14 K) (b' : ℕ),
      (∀ s ∈ R'.support, zDeg14 s ≤ b') →
      ∀ s ∈ (pderiv (Sum.inr (Sum.inr q)) R').support, zDeg14 s ≤ b' - 1 := by
    intro q R' b' hR' s hs
    have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
    have hle := hR' _ (mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have hadd : zDeg14 (s + Finsupp.single (Sum.inr (Sum.inr q)) 1) = zDeg14 s + 1 := by
      unfold zDeg14; simp only [Finsupp.add_apply, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single q]
      · simp
      · intro x _ hne'
        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr x) : Var14) ≠ Sum.inr (Sum.inr q) from fun h ↦ hne' (Sum.inr.inj (Sum.inr.inj h)))]
      · intro h; exact absurd (Finset.mem_univ q) h
    omega
  induction T using Finset.induction_on with
  | empty => intro s hs; rw [iterZDeriv_empty] at hs; simp [hRb s hs]
  | @insert q T' hq ih =>
    intro s hs
    rw [iterZDeriv_insert_mem hq] at hs
    rw [Finset.card_insert_of_notMem hq]
    have h1 := hstep q (iterZDeriv T' R) (b - T'.card) ih s hs
    omega

private theorem mapDomain_apply_invol {σ : Type*} [DecidableEq σ] (f : σ → σ)
    (hf : Function.Involutive f) (s : σ →₀ ℕ) (u : σ) :
    (s.mapDomain f) (f u) = s u := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hu : u ∈ s.support
  · rw [Finset.sum_eq_single u]
    · simp
    · intro a _ hne
      have hfa : f a ≠ f u := fun h ↦ hne (hf.injective h)
      exact Finsupp.single_eq_of_ne hfa.symm
    · intro hnot; exact absurd hu hnot
  · rw [Finsupp.notMem_support_iff.mp hu]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hfa : f a ≠ f u := fun h ↦ hu (hf.injective h ▸ ha)
    exact Finsupp.single_eq_of_ne hfa.symm

private theorem coeff_rename_invol {σ : Type*} [DecidableEq σ] (f : σ → σ)
    (hf : Function.Involutive f) (P : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (rename f P).coeff s = P.coeff (s.mapDomain f) := by
  have hid : f ∘ f = id := funext hf
  have hmap : (s.mapDomain f).mapDomain f = s := by
    rw [← Finsupp.mapDomain_comp, hid, Finsupp.mapDomain_id]
  have h1 := coeff_rename_mapDomain f hf.injective P (s.mapDomain f)
  rw [hmap] at h1
  exact h1

private theorem iterZDeriv_noZ_of_card_eq {F : MvPolynomial Var14 K} {k : ℕ}
    (hlek : ∀ m ∈ F.support, zDeg14 m ≤ k)
    {T : Finset (Fin 4)} (hcard : T.card = k) :
    ∀ r : Fin 4, (iterZDeriv T F).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
  classical
  -- First, any monomial `s ∈ (iterZDeriv T F).support` lifts to `s + ∑ q ∈ T, single (inr (inr q)) 1 ∈ F.support`!
  have hlift : ∀ (S : Finset (Fin 4)) (s : Var14 →₀ ℕ),
      s ∈ (iterZDeriv S F).support →
      s + ∑ q ∈ S, Finsupp.single (Sum.inr (Sum.inr q)) 1 ∈ F.support := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro s hs; simpa [iterZDeriv] using hs
    | @insert q S hq ih =>
      intro s hs
      rw [iterZDeriv_insert_mem hq] at hs
      have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
      have hmem : s + Finsupp.single (Sum.inr (Sum.inr q)) 1 ∈ (iterZDeriv S F).support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h2 := ih _ hmem
      rw [Finset.sum_insert hq]
      convert h2 using 1; abel
  intro r
  rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  have hmem := hlift T s hs
  have hle := hlek _ hmem
  have hz_add : zDeg14 (s + ∑ q ∈ T, Finsupp.single (Sum.inr (Sum.inr q)) 1) = zDeg14 s + T.card := by
    unfold zDeg14
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hinner (q : Fin 4) : ∑ x : Fin 4, (Finsupp.single (Sum.inr (Sum.inr q) : Var14) 1) (Sum.inr (Sum.inr x)) = 1 := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro x _ hne
        have : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr x) := fun h ↦ hne (Sum.inr.inj (Sum.inr.inj h)).symm
        simp [Finsupp.single_eq_of_ne this.symm]
      · intro h; exact absurd (Finset.mem_univ q) h
    simp [hinner]
  rw [hz_add, hcard] at hle
  have hr_le : s (Sum.inr (Sum.inr r)) ≤ zDeg14 s :=
    Finset.single_le_sum (f := fun t : Fin 4 ↦ s (Sum.inr (Sum.inr t))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

private theorem iterZDeriv_eq_zero_of_card_gt [CharZero K] {F : MvPolynomial Var14 K} {k : ℕ}
    (hlek : ∀ m ∈ F.support, zDeg14 m ≤ k)
    {T : Finset (Fin 4)} (hcard : k < T.card) :
    iterZDeriv T F = 0 := by
  classical
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq⟩ := hne
  have hT : T = insert q (T.erase q) := (Finset.insert_erase hq).symm
  rw [hT, iterZDeriv_insert_mem (Finset.notMem_erase q T)]
  by_cases hcard' : (T.erase q).card = k
  · exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek hcard' q)
  · have hlt' : k < (T.erase q).card := by
      have := Finset.card_erase_of_mem hq; omega
    -- Direct support lift contradiction!
    ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne0
    have hs : s ∈ (pderiv (Sum.inr (Sum.inr q)) (iterZDeriv (T.erase q) F)).support := mem_support_iff.mpr hne0
    rw [← iterZDeriv_insert_mem (Finset.notMem_erase q T), ← hT] at hs
    have hlift : ∀ (S : Finset (Fin 4)) (s : Var14 →₀ ℕ),
        s ∈ (iterZDeriv S F).support →
        s + ∑ q ∈ S, Finsupp.single (Sum.inr (Sum.inr q)) 1 ∈ F.support := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro s hs; simpa [iterZDeriv] using hs
      | @insert q' S hq' ih =>
        intro s hs
        rw [iterZDeriv_insert_mem hq'] at hs
        have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
        have hmem : s + Finsupp.single (Sum.inr (Sum.inr q')) 1 ∈ (iterZDeriv S F).support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hne1)
        have h2 := ih _ hmem
        rw [Finset.sum_insert hq']
        convert h2 using 1; abel
    have hmem := hlift T s hs
    have hle := hlek _ hmem
    have hz_add : zDeg14 (s + ∑ q' ∈ T, Finsupp.single (Sum.inr (Sum.inr q')) 1) = zDeg14 s + T.card := by
      unfold zDeg14
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      have hinner (q' : Fin 4) : ∑ x : Fin 4, (Finsupp.single (Sum.inr (Sum.inr q') : Var14) 1) (Sum.inr (Sum.inr x)) = 1 := by
        rw [Finset.sum_eq_single q']
        · simp
        · intro x _ hne1
          have : (Sum.inr (Sum.inr q') : Var14) ≠ Sum.inr (Sum.inr x) := fun h ↦ hne1 (Sum.inr.inj (Sum.inr.inj h)).symm
          simp [Finsupp.single_eq_of_ne this.symm]
        · intro h; exact absurd (Finset.mem_univ q') h
      simp [hinner]
    omega

/-! #### Reversal Involution (`Fin.rev`) for `Q_Z = {2} ↔ Q_Z = {1}` -/

private def revVar14 : Var14 → Var14
  | Sum.inl q => Sum.inl (Fin.rev q)
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl (revPair4 p))
  | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr (Fin.rev q))

private def revVar20 : Var20 → Var20
  | Sum.inl e => Sum.inl (revEdge5 e)
  | Sum.inr e => Sum.inr (revEdge5 e)

private theorem revVar10_invol (u : Var10) : revVar10 (revVar10 u) = u :=
  revVar10_involutive u

private theorem revVar14_invol (u : Var14) : revVar14 (revVar14 u) = u := by
  cases u with
  | inl q => simp [revVar14]
  | inr u' => cases u' with
    | inl p => simp [revVar14, comb_revPair4_invol]
    | inr q => simp [revVar14]

private theorem zPoly_rename_revVar10 (P₀ : MvPolynomial Var10 K) (j : Fin 5) :
    zPoly (rename revVar10 P₀) j = rename revVar20 (zPoly P₀ (Fin.rev j)) := by
  unfold zPoly
  rw [MvPolynomial.rename_eq_aeval revVar10, aeval_def, MvPolynomial.algebraMap_eq, eval₂_C_eval₂_C,
    MvPolynomial.rename_eq_aeval revVar20, aeval_def, MvPolynomial.algebraMap_eq, eval₂_C_eval₂_C]
  congr 1; funext u
  cases u with
  | inl p =>
    simp only [Function.comp_apply, eval₂_X, revVar10, zEvalMap, revVar20]
    rw [comb_revEdge5_upEdge5, Fin.rev_rev]
  | inr q =>
    simp only [Function.comp_apply, eval₂_X, revVar10, zEvalMap, revVar20]
    rw [comb_revEdge5_starEdge5, Fin.rev_rev]

private theorem upperPoly_rename_revVar14 (P₀ : MvPolynomial Var10 K) (F : MvPolynomial Var14 K) (i : Fin 5) :
    upperPoly (rename revVar10 P₀) (rename revVar14 F) i =
      rename revVar20 (upperPoly P₀ F (Fin.rev i)) := by
  unfold upperPoly
  rw [MvPolynomial.rename_eq_aeval revVar14, aeval_def, MvPolynomial.algebraMap_eq, eval₂_C_eval₂_C,
    MvPolynomial.rename_eq_aeval revVar20, aeval_def, MvPolynomial.algebraMap_eq, eval₂_C_eval₂_C]
  congr 1; funext u
  cases u with
  | inl q =>
    simp only [Function.comp_apply, eval₂_X, revVar14, upperEvalMap, revVar20]
    rw [comb_revEdge5_starEdge5, Fin.rev_rev]
  | inr u' =>
    cases u' with
    | inl p =>
      simp only [Function.comp_apply, eval₂_X, revVar14, upperEvalMap, revVar20]
      rw [comb_revEdge5_upEdge5, Fin.rev_rev]
    | inr q =>
      simp only [Function.comp_apply, eval₂_X, revVar14, upperEvalMap]
      rw [zPoly_rename_revVar10, comb_rev_succAbove, Fin.rev_rev, MvPolynomial.rename_eq_aeval, aeval_def, MvPolynomial.algebraMap_eq]

private theorem pderiv_rename_invol {σ : Type*} (f : σ → σ) (hf : ∀ x, f (f x) = x)
    (x : σ) (P : MvPolynomial σ K) :
    pderiv x (rename f P) = rename f (pderiv (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a w ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add, Pi.single_apply]
    have hiff : f w = x ↔ w = f x :=
      ⟨fun h ↦ by rw [← hf w, h], fun h ↦ by rw [h, hf x]⟩
    by_cases hw : w = f x
    · subst hw; rw [hf x]; simp
    · have hfw : f w ≠ x := fun h ↦ hw (hiff.mp h)
      simp [hw, hfw]

set_option maxHeartbeats 2400000 in
/-- **Phase 1 for `Q_Z = {1}` (`k_max ≥ 2`):** if `pderiv (inr q) P₀ = 0` for all `q ≠ 1`,
then `iterZDeriv S F = 0` for ALL `S` of cardinality `k` (`k ≥ 2`)! -/
private theorem pure_scalar_kmax_ge2_QZ1 [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    {d₀ r₀ k : ℕ} (hd₀ : 1 ≤ d₀) (hr₀ : 1 ≤ r₀) (hk : 2 ≤ k)
    (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1)
    (hP₀_dy : ∀ m ∈ P₀.support, ∑ p : Pair4, m (Sum.inl p) = d₀)
    (hP₀_dz : ∀ m ∈ P₀.support, ∑ q : Fin 4, m (Sum.inr q) = r₀)
    (hP₀_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0)
    (hQZ1 : pderiv (Sum.inr (1 : Fin 4)) P₀ ≠ 0)
    (hQZ_off : ∀ q : Fin 4, q ≠ 1 → pderiv (Sum.inr q) P₀ = 0)
    (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hlek : ∀ m ∈ F.support, zDeg14 m ≤ k)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    ∀ S : Finset (Fin 4), S.card = k → iterZDeriv S F = 0 := by
  classical
  set g : MvPolynomial Var10 K := pderiv (Sum.inr (1 : Fin 4)) P₀
  have hg_ne : g ≠ 0 := hQZ1
  have hg_MA : ∀ u, g.degreeOf u ≤ 1 := by
    intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    exact (show s u ≤ (s + Finsupp.single (Sum.inr (1 : Fin 4)) 1 : Var10 →₀ ℕ) u by simp).trans
      ((monomial_le_degreeOf u hmem).trans (hP₀_MA u))
  have hg_dy : ∀ m ∈ g.support, 1 ≤ ∑ p : Pair4, m (Sum.inl p) := by
    intro m hm; have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h1 := hP₀_dy _ hmem; simp at h1; omega
  have hP0_eq : P₀ = X (Sum.inr (1 : Fin 4)) * g := by
    -- Every monomial `m ∈ P₀.support` has `m (inr q) = 0` for `q ≠ 1`, so `m (inr 1) = r₀ = 1`!
    ext m
    rw [coeff_X_mul_ite]
    by_cases h1 : 1 ≤ m (Sum.inr (1 : Fin 4))
    · have hle1 : m (Sum.inr (1 : Fin 4)) ≤ 1 ∨ P₀.coeff m = 0 := by
        by_cases hm : m ∈ P₀.support
        · exact Or.inl ((monomial_le_degreeOf (Sum.inr (1 : Fin 4)) hm).trans (hP₀_MA _))
        · exact Or.inr (notMem_support_iff.mp hm)
      by_cases hm1 : m (Sum.inr (1 : Fin 4)) = 1
      · let m' : Var10 →₀ ℕ := m - Finsupp.single (Sum.inr (1 : Fin 4)) 1
        have hadd : m' + Finsupp.single (Sum.inr (1 : Fin 4)) 1 = m := by
          ext u; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hu
          · subst hu; omega
          · simp
        rw [show m = m' + Finsupp.single (Sum.inr (1 : Fin 4)) 1 from hadd.symm]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, ge_iff_le, le_add_iff_nonneg_left,
          zero_le, ↓reduceIte, add_tsub_cancel_right]
        dsimp only [g]; rw [coeff_pderiv]
        have hm'0 : m' (Sum.inr (1 : Fin 4)) = 0 := by simp [m', hm1]
        rw [hm'0]; simp
      · have hP0m : P₀.coeff m = 0 := hle1.resolve_left (by omega)
        have hm2 : 2 ≤ m (Sum.inr (1 : Fin 4)) := by omega
        rw [hP0m, if_pos h1]
        dsimp only [g]; rw [coeff_pderiv]
        have hadd : (m - Finsupp.single (Sum.inr (1 : Fin 4)) 1) + Finsupp.single (Sum.inr (1 : Fin 4)) 1 = m := by
          ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hu
          · subst hu; omega
          · simp
        rw [hadd, hP0m, zero_mul]
    · have hm0 : m (Sum.inr (1 : Fin 4)) = 0 := by omega
      rw [if_neg h1]
      by_contra hne
      have hm : m ∈ P₀.support := mem_support_iff.mpr hne
      have hsum := hP₀_dz m hm
      have hall0 : ∀ q : Fin 4, m (Sum.inr q) = 0 := fun q ↦ by
        by_cases hq1 : q = 1
        · subst hq1; exact hm0
        · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr q) hm).trans
            ((degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr (hQZ_off q hq1)).le)
      have h0 : ∑ q : Fin 4, m (Sum.inr q) = 0 := Finset.sum_eq_zero fun q _ ↦ hall0 q
      omega
  have hzPoly_eq (j : Fin 5) : zPoly P₀ j = X (Sum.inr (starEdge5 j 1)) * zPoly g j := by
    conv_lhs => rw [hP0_eq]
    simp [zPoly, zEvalMap]
  have hg_noDz : ∀ q : Fin 4, g.degreeOf (Sum.inr q) = 0 := by
    intro q
    rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
    by_cases hq1 : q = 1
    · subst hq1; exact (degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _)
    · dsimp only [g]; rw [pderiv_comm_gen, hQZ_off q hq1, map_zero]
  have hg_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz r) g = 0 := by
    intro dz
    have h1 := hP₀_c1 (fun _ ↦ 1)
    rw [hP0_eq, map_mul, eval_X, one_mul] at h1
    -- `g` has zero `dz`-degree, so evaluating at `dz` equals evaluating at `1`!
    have hconst : MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz r) g =
        MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr _ => (1 : K)) g := by
      conv_lhs => rw [g.as_sum, map_sum]
      conv_rhs => rw [g.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun u hu ↦ ?_
      cases u with
      | inl p => rfl
      | inr q =>
        have hle := monomial_le_degreeOf (Sum.inr q) hm
        rw [hg_noDz q] at hle
        exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
    rw [hconst]; exact h1
  -- Key vanishing derivatives of `Q`:
  have hQ1_2 : pderiv (Sum.inr (starEdge5 1 2)) (upperPoly P₀ F 1) = 0 := by
    have heq : upperPoly P₀ F 1 = upperPoly P₀ F 3 := by rw [hinv 1, hinv 3]
    rw [heq]
    have hne : (3 : Fin 5) ≠ 1 := by decide
    have he : starEdge5 1 2 = mkEdge5 3 1 hne := comb_starEdge5_eq_mkEdge5_succAbove 1 2
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 1 3 = 2 by decide, hQZ_off 2 (by decide),
      show zPoly (0 : MvPolynomial Var10 K) 1 = 0 by simp [zPoly], mul_zero]
  have hQ1_3 : pderiv (Sum.inr (starEdge5 1 3)) (upperPoly P₀ F 1) = 0 := by
    have heq : upperPoly P₀ F 1 = upperPoly P₀ F 4 := by rw [hinv 1, hinv 4]
    rw [heq]
    have hne : (4 : Fin 5) ≠ 1 := by decide
    have he : starEdge5 1 3 = mkEdge5 4 1 hne := comb_starEdge5_eq_mkEdge5_succAbove 1 3
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 1 4 = 3 by decide, hQZ_off 3 (by decide),
      show zPoly (0 : MvPolynomial Var10 K) 1 = 0 by simp [zPoly], mul_zero]
  have hQ2_0 : pderiv (Sum.inr (starEdge5 2 0)) (upperPoly P₀ F 2) = 0 := by
    have heq : upperPoly P₀ F 2 = upperPoly P₀ F 0 := by rw [hinv 2, hinv 0]
    rw [heq]
    have hne : (0 : Fin 5) ≠ 2 := by decide
    have he : starEdge5 2 0 = mkEdge5 0 2 hne := comb_starEdge5_eq_mkEdge5_succAbove 2 0
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 2 0 = 0 by decide, hQZ_off 0 (by decide),
      show zPoly (0 : MvPolynomial Var10 K) 2 = 0 by simp [zPoly], mul_zero]
  have hQ1_kill2 : upperPoly P₀ (pderiv (Sum.inr (Sum.inr 2)) F) 1 = 0 := by
    have hne : (1 : Fin 5) ≠ 3 := by decide
    have he : starEdge5 1 2 = mkEdge5 1 3 hne := comb_starEdge5_eq_mkEdge5_symm 1 2
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 1 3 = 2 by decide,
      show slot5 3 1 = 1 by decide] at hQ1_2
    exact (mul_eq_zero.mp hQ1_2).resolve_right ((zPoly_eq_zero_iff 3 g).not.mpr hg_ne)
  have hQ1_kill3 : upperPoly P₀ (pderiv (Sum.inr (Sum.inr 3)) F) 1 = 0 := by
    have hne : (1 : Fin 5) ≠ 4 := by decide
    have he : starEdge5 1 3 = mkEdge5 1 4 hne := comb_starEdge5_eq_mkEdge5_symm 1 3
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 1 4 = 3 by decide,
      show slot5 4 1 = 1 by decide] at hQ1_3
    exact (mul_eq_zero.mp hQ1_3).resolve_right ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne)
  have hQ2_kill0 : upperPoly P₀ (pderiv (Sum.inr (Sum.inr 0)) F) 2 = 0 := by
    have hne : (2 : Fin 5) ≠ 0 := by decide
    have he : starEdge5 2 0 = mkEdge5 2 0 hne := comb_starEdge5_eq_mkEdge5_symm 2 0
    rw [he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 2 0 = 0 by decide,
      show slot5 0 2 = 1 by decide] at hQ2_0
    exact (mul_eq_zero.mp hQ2_0).resolve_right ((zPoly_eq_zero_iff 0 g).not.mpr hg_ne)
  -- Helper: `pderiv` preserves `degreeOf ≤ 1`!
  have hpd_MA (w : Var14) (R : MvPolynomial Var14 K) (hR : ∀ u', R.degreeOf u' ≤ 1) :
      ∀ u', (pderiv w R).degreeOf u' ≤ 1 := fun u' ↦ by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne1)
    exact (show s u' ≤ (s + Finsupp.single w 1 : Var14 →₀ ℕ) u' by simp).trans ((monomial_le_degreeOf u' hmem).trans (hR u'))
  have hiter_MA (T : Finset (Fin 4)) : ∀ u, (iterZDeriv T F).degreeOf u ≤ 1 := by
    have step (q : Fin 4) (R : MvPolynomial Var14 K) (hR : ∀ u', R.degreeOf u' ≤ 1) :
        ∀ u', (if q ∈ T then pderiv (Sum.inr (Sum.inr q)) R else R).degreeOf u' ≤ 1 := by
      split_ifs <;> [exact hpd_MA _ R hR; exact hR]
    unfold iterZDeriv; exact step 3 _ (step 2 _ (step 1 _ (step 0 _ hF_MA)))
  -- Step 1: Kill all `S` with `|S| = k` and `0 ∉ S`!
  have hkill_no0 : ∀ S : Finset (Fin 4), S.card = k → (0 : Fin 4) ∉ S → iterZDeriv S F = 0 := by
    intro S hSc h0not
    have hex23 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S := by
      by_contra hnot; push Not at hnot
      have hsub : S ⊆ ({1} : Finset (Fin 4)) := fun q hq ↦ by fin_cases q <;> simp_all
      have := Finset.card_le_card hsub; simp at this; omega
    have kill_with (q₀ : Fin 4) (hq₀ : q₀ ∈ S) (hQ1_k : upperPoly P₀ (pderiv (Sum.inr (Sum.inr q₀)) F) 1 = 0) :
        iterZDeriv S F = 0 := by
      have hd := congrArg (iterStarDzDeriv 1 (S.erase q₀)) hQ1_k
      rw [iterStarDzDeriv_zero, iterStarDzDeriv_upperPoly] at hd
      have hprod_ne : (∏ q ∈ S.erase q₀, zPoly (pderiv (Sum.inr (slot5 ((1 : Fin 5).succAbove q) 1)) P₀) ((1 : Fin 5).succAbove q)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
        have hq0 : q ≠ 0 := fun h ↦ h0not (h ▸ (Finset.mem_erase.mp hq).2)
        have hsl : slot5 ((1 : Fin 5).succAbove q) 1 = 1 := comb_slot5_1_succAbove q (by assumption)
        rw [hsl]; exact (zPoly_eq_zero_iff _ g).not.mpr hg_ne
      have hu0 := (mul_eq_zero.mp hd).resolve_right hprod_ne
      rw [iterZDeriv_pderiv_comm, ← iterZDeriv_insert_mem (Finset.notMem_erase q₀ S),
        Finset.insert_erase hq₀] at hu0
      exact (upperPoly_eq_zero_iff_of_noZ P₀ 1 (iterZDeriv_noZ_of_card_eq hlek hSc)).mp hu0
    rcases hex23 with h2 | h3
    · exact kill_with 2 h2 hQ1_kill2
    · exact kill_with 3 h3 hQ1_kill3
  -- Step 2: Kill `S = {0, 1}` when `k = 2`!
  have hkill_01 : k = 2 → iterZDeriv ({0, 1} : Finset (Fin 4)) F = 0 := by
    intro hk2
    have hd := congrArg (pderiv (Sum.inr (starEdge5 2 1))) hQ2_kill0
    have hne : (2 : Fin 5) ≠ 1 := by decide
    have he : starEdge5 2 1 = mkEdge5 2 1 hne := comb_starEdge5_eq_mkEdge5_symm 2 1
    rw [map_zero, he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 2 1 = 1 by decide,
      show slot5 1 2 = 1 by decide] at hd
    have hu0 := (mul_eq_zero.mp hd).resolve_right ((zPoly_eq_zero_iff 1 g).not.mpr hg_ne)
    have hS : iterZDeriv ({0, 1} : Finset (Fin 4)) F =
        pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F) :=
      iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 1) F
    rw [← hS] at hu0
    exact (upperPoly_eq_zero_iff_of_noZ P₀ 2 (iterZDeriv_noZ_of_card_eq hlek (by simp [hk2]))).mp hu0
  -- Step 3: Split on `1 ≤ subDeg (oppPairSet 0) g` vs `subDeg (oppPairSet 0) g = 0`!
  by_cases hg_opp0 : 1 ≤ subDeg (oppPairSet 0) g
  · intro S hSc
    by_cases h0 : (0 : Fin 4) ∈ S
    · by_cases h23 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S
      · have kill_0q (q₀ : Fin 4) (hq₀ : q₀ ∈ S) (hq0_ne : q₀ ≠ 0)
            (hQ1_k : upperPoly P₀ (pderiv (Sum.inr (Sum.inr q₀)) F) 1 = 0) :
            iterZDeriv S F = 0 := by
          let T := (S.erase q₀).erase 0
          have hd := congrArg (iterStarDzDeriv 1 T) hQ1_k
          rw [iterStarDzDeriv_zero, iterStarDzDeriv_upperPoly] at hd
          have hprod_ne : (∏ q ∈ T, zPoly (pderiv (Sum.inr (slot5 ((1 : Fin 5).succAbove q) 1)) P₀) ((1 : Fin 5).succAbove q)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
            have hq0' : q ≠ 0 := (Finset.mem_erase.mp hq).1
            have hsl : slot5 ((1 : Fin 5).succAbove q) 1 = 1 := comb_slot5_1_succAbove q (by assumption)
            rw [hsl]; exact (zPoly_eq_zero_iff _ g).not.mpr hg_ne
          have hu0 := (mul_eq_zero.mp hd).resolve_right hprod_ne
          have hT_eq : iterZDeriv T (pderiv (Sum.inr (Sum.inr q₀)) F) = iterZDeriv (S.erase 0) F := by
            rw [iterZDeriv_pderiv_comm, ← iterZDeriv_insert_mem (by simp [T])]
            congr 1; ext x; simp only [T, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hx0, hxq, hxS⟩)
              · exact ⟨hq0_ne, hq₀⟩
              · exact ⟨hx0, hxS⟩
            · rintro ⟨hx0, hxS⟩
              by_cases hxq : x = q₀
              · exact Or.inl hxq
              · exact Or.inr ⟨hx0, hxq, hxS⟩
          rw [hT_eq] at hu0
          set G := iterZDeriv (S.erase 0) F
          let p01 : Pair4 := ⟨(0, 1), by decide⟩
          have hG_MA : ∀ u, G.degreeOf u ≤ 1 := hiter_MA (S.erase 0)
          have hd2 := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 1 p01)) (pderiv (Sum.inr (upEdge5 1 p01)) R)) hu0
          rw [map_zero, map_zero, pderiv_inr_upEdge5_sq_upperPoly hP₀_MA hG_MA 1 p01] at hd2
          have hsl_u : slot5 ((1 : Fin 5).succAbove p01.val.1) ((1 : Fin 5).succAbove p01.val.2) = 1 := by decide
          have hsl_v : slot5 ((1 : Fin 5).succAbove p01.val.2) ((1 : Fin 5).succAbove p01.val.1) = 0 := by decide
          rw [hsl_u, hsl_v, hQZ_off 0 (by decide), show zPoly (0 : MvPolynomial Var10 K) _ = 0 by simp [zPoly]] at hd2
          simp only [mul_zero, add_zero] at hd2
          have h2ne : (2 : MvPolynomial Var20 K) ≠ 0 := by norm_num
          have hFp0_0 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p01)) (pderiv (Sum.inr (Sum.inr 0)) G)) 1 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left h2ne)).resolve_right ((zPoly_eq_zero_iff _ g).not.mpr hg_ne)
          have hG0_eq : pderiv (Sum.inr (Sum.inr 0)) G = iterZDeriv S F := by
            dsimp only [G]; rw [← iterZDeriv_insert_mem (Finset.notMem_erase 0 S), Finset.insert_erase h0]
          have hG0_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 0)) G).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            rw [hG0_eq]; exact iterZDeriv_noZ_of_card_eq hlek hSc
          have hFp0_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p01)) (pderiv (Sum.inr (Sum.inr 0)) G)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
            have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne1)
            have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
            rw [hG0_noZ r] at hle; simp at hle; omega
          have hFp0_zero : pderiv (Sum.inr (Sum.inl p01)) (pderiv (Sum.inr (Sum.inr 0)) G) = 0 :=
            (upperPoly_eq_zero_iff_of_noZ P₀ 1 hFp0_noZ).mp hFp0_0
          have hd1 := congrArg (pderiv (Sum.inr (upEdge5 1 p01))) hu0
          rw [map_zero, pderiv_inr_upEdge5_upperPoly 1 p01 G, hsl_u, hsl_v, hQZ_off 0 (by decide),
            show zPoly (0 : MvPolynomial Var10 K) _ = 0 by simp [zPoly], mul_zero, add_zero] at hd1
          have hG_noZ123 : ∀ r : Fin 4, r ≠ 0 → G.degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r hr0
            rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
            by_cases hrS : r ∈ S.erase 0
            · dsimp only [G]
              have hS' : S.erase 0 = insert r ((S.erase 0).erase r) := (Finset.insert_erase hrS).symm
              rw [hS', iterZDeriv_insert_mem (Finset.notMem_erase r _)]
              exact (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hiter_MA ((S.erase 0).erase r) _)
            · dsimp only [G]
              rw [← iterZDeriv_insert_mem hrS]
              refine hkill_no0 (insert r (S.erase 0)) ?_ ?_
              · rw [Finset.card_insert_of_notMem hrS, Finset.card_erase_of_mem h0, hSc]; omega
              · simp [hr0.symm]
          have hGp_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p01)) G).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            by_cases hr0 : r = 0
            · subst hr0; rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen]; exact hFp0_zero
            · rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
              have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
              have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne1)
              have hle := monomial_le_degreeOf (Sum.inr (Sum.inr r)) hmem
              rw [hG_noZ123 r hr0] at hle; simp at hle; omega
          rw [upperPoly_eq_pureUpper_of_noZ P₀ 1 hGp_noZ, upperPoly_eq_pureUpper_of_noZ P₀ 1 hG0_noZ] at hd1
          have hsub_Gp := subDeg_dyK5Set_pureUpper_eq_zero 1 hGp_noZ
          have hsub_G0 := subDeg_dyK5Set_pureUpper_eq_zero 1 hG0_noZ
          have hsub_g : 1 ≤ subDeg (dyK5Set 1) (zPoly g ((1 : Fin 5).succAbove p01.val.1)) := by
            change 1 ≤ subDeg (dyK5Set 1) (zPoly g 0)
            rw [subDeg_dyK5Set_zPoly 1 0 (by decide) g, show slot5 0 1 = 0 by decide]
            exact hg_opp0
          have hG0_0 : eval₂ C (pureUpperMap 1) (pderiv (Sum.inr (Sum.inr 0)) G) = 0 := by
            by_contra hne_u
            have hneg : eval₂ C (pureUpperMap 1) (pderiv (Sum.inr (Sum.inr 0)) G) *
                zPoly g ((1 : Fin 5).succAbove p01.val.1) =
                -(eval₂ C (pureUpperMap 1) (pderiv (Sum.inr (Sum.inl p01)) G)) := by
              linear_combination hd1
            have hd_lhs : 1 ≤ subDeg (dyK5Set 1) (eval₂ C (pureUpperMap 1) (pderiv (Sum.inr (Sum.inr 0)) G) *
                zPoly g ((1 : Fin 5).succAbove p01.val.1)) := by
              rw [subDeg_mul (dyK5Set 1) hne_u ((zPoly_eq_zero_iff _ g).not.mpr hg_ne), hsub_G0, zero_add]
              exact hsub_g
            have hd_rhs : subDeg (dyK5Set 1) (-(eval₂ C (pureUpperMap 1) (pderiv (Sum.inr (Sum.inl p01)) G))) = 0 := by
              unfold subDeg; rw [map_neg, Polynomial.natDegree_neg]; exact hsub_Gp
            rw [hneg] at hd_lhs; omega
          rw [← upperPoly_eq_pureUpper_of_noZ P₀ 1 hG0_noZ, upperPoly_eq_zero_iff_of_noZ P₀ 1 hG0_noZ, hG0_eq] at hG0_0
          exact hG0_0
        rcases h23 with h2 | h3
        · exact kill_0q 2 h2 (by decide) hQ1_kill2
        · exact kill_0q 3 h3 (by decide) hQ1_kill3
      · push Not at h23
        have hS01 : S = ({0, 1} : Finset (Fin 4)) := by
          have hsub : S ⊆ ({0, 1} : Finset (Fin 4)) := fun q hq ↦ by fin_cases q <;> simp_all
          have hcard2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        have hk2 : k = 2 := by rw [← hSc, hS01]; decide
        rw [hS01]; exact hkill_01 hk2
    · exact hkill_no0 S hSc h0
  · -- Subcase B (`subDeg (oppPairSet 0) g = 0`, so `g` is supported purely on `star(0)` of `K₄`!):
    push Not at hg_opp0
    have hg_opp0_zero : subDeg (oppPairSet 0) g = 0 := by omega
    have hg_opp_pos : ∀ v : Fin 4, v ≠ 0 → 1 ≤ subDeg (oppPairSet v) g := fun v hv ↦
      (exists_pos_oppPairSet_of_eval_const_one hg_ne hg_MA hg_dy hg_c1 hv).resolve_right (by omega)
    -- Helper: substituting `X (inr (starEdge5 2 1)) ↦ 0` kills `Z_1` inside `upperPoly P₀ G 2`!
    let kill12 : MvPolynomial Var20 K →+* MvPolynomial Var20 K :=
      eval₂Hom C (Function.update X (Sum.inr (starEdge5 2 1)) 0)
    have hkill12_up (G : MvPolynomial Var14 K) :
        kill12 (upperPoly P₀ G 2) =
          upperPoly P₀ (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) G) 2 := by
      unfold kill12 upperPoly
      rw [coe_eval₂Hom, eval₂_C_eval₂_C, eval₂_C_eval₂_C]
      congr 1; funext u
      cases u with
      | inl q =>
        have hne : (Sum.inl (starEdge5 2 q) : Var20) ≠ Sum.inr (starEdge5 2 1) := by simp
        simp [upperEvalMap, Function.update_of_ne hne]
      | inr u' =>
        cases u' with
        | inl p =>
          have hne : (Sum.inr (upEdge5 2 p) : Var20) ≠ Sum.inr (starEdge5 2 1) := fun h ↦
            starEdge5_ne_upEdge5 2 1 p (Sum.inr.inj h).symm
          have hne' : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inr 1) := by simp
          simp [upperEvalMap, Function.update_of_ne hne, Function.update_of_ne hne']
        | inr q =>
          by_cases hq1 : q = 1
          · subst hq1
            simp only [Function.comp_apply, upperEvalMap, Function.update_self, eval₂_zero]
            have h21 : (2 : Fin 5).succAbove 1 = 1 := by decide
            rw [h21, hzPoly_eq 1, eval₂_mul, eval₂_X,
              show starEdge5 1 1 = starEdge5 2 1 by decide, Function.update_self, zero_mul]
          · have hne' : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr 1) := fun h ↦
              hq1 (Sum.inr.inj (Sum.inr.inj h))
            simp only [Function.comp_apply, upperEvalMap, Function.update_of_ne hne', eval₂_X]
            -- `zPoly P₀ (2.succAbove q)` does NOT contain `Sum.inr (starEdge5 2 1)`!
            have hnot_in : starEdge5 ((2 : Fin 5).succAbove q) 1 ≠ starEdge5 2 1 := comb_starEdge5_2_ne q hq1
            rw [hzPoly_eq, eval₂_mul, eval₂_X, Function.update_of_ne
              (show (Sum.inr (starEdge5 ((2 : Fin 5).succAbove q) 1) : Var20) ≠ Sum.inr (starEdge5 2 1) from
                fun h ↦ hnot_in (Sum.inr.inj h))]
            congr 1
            -- `zPoly g` has NO `Sum.inr` variables!
            unfold zPoly; rw [eval₂_C_eval₂_C]
            conv_lhs => rw [g.as_sum, eval₂_sum]
            conv_rhs => rw [g.as_sum, eval₂_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [eval₂_monomial, eval₂_monomial]; congr 1
            refine Finsupp.prod_congr fun v hv ↦ ?_
            cases v with
            | inl p =>
              have hne2 : (Sum.inl (upEdge5 ((2 : Fin 5).succAbove q) p) : Var20) ≠ Sum.inr (starEdge5 2 1) := by simp
              simp [zEvalMap, Function.update_of_ne hne2]
            | inr r =>
              have hle := monomial_le_degreeOf (Sum.inr r) hm
              rw [hg_noDz r] at hle
              exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hv)
    -- Helper: on `Q_2`, for any `H` with `∀ r ∈ {0, 1}, H.degreeOf (inr (inr r)) = 0` and `upperPoly P₀ H 2 = 0`,
    -- if `H` has `zDeg14 ≤ 2`:
    --   (1) `pderiv (inr (inr 2)) (pderiv (inr (inr 3)) H) = 0`!
    --   (2) `pderiv (inr (inr 2)) H` is divisible by `X (inr (inl p13))` and `pderiv (inr (inr 3)) H` by `X (inr (inl p12))`,
    --       where `p12 = (1, 2)` (edge `{1, 3}`) and `p13 = (1, 3)` (edge `{1, 4}`),
    --       with `∂_{p12} (∂_{Z_2} H) = 0`, `∂_{p13} (∂_{Z_3} H) = 0`, AND
    --       `pureUpper 2 (∂_{p12} ∂_{p13} H) + pureUpper 2 (∂_{p13} ∂_{Z_2} H) * zPoly g 3 + pureUpper 2 (∂_{p12} ∂_{Z_3} H) * zPoly g 4 = 0`!
    let p12 : Pair4 := ⟨(1, 2), by decide⟩
    let p13 : Pair4 := ⟨(1, 3), by decide⟩
    have hQ2_analyze : ∀ (H : MvPolynomial Var14 K),
        (∀ u, H.degreeOf u ≤ 1) →
        (∀ m ∈ H.support, zDeg14 m ≤ 2) →
        H.degreeOf (Sum.inr (Sum.inr 0)) = 0 →
        H.degreeOf (Sum.inr (Sum.inr 1)) = 0 →
        upperPoly P₀ H 2 = 0 →
        pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H) = 0 ∧
        (pderiv (Sum.inr (Sum.inr 2)) H = 0 ∧ pderiv (Sum.inr (Sum.inr 3)) H = 0 → True) ∧
        pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H) = 0 ∧
        pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H) = 0 ∧
        (eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) H)) +
         eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H)) * zPoly g 3 +
         eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H)) * zPoly g 4 = 0) ∧
        (pderiv (Sum.inr (Sum.inr 2)) H = X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H)) ∧
        (pderiv (Sum.inr (Sum.inr 3)) H = X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H)) := by
      intro H hH_MA hH_z2 hH_no0 hH_no1 hH0
      have hsl3 : slot5 ((2 : Fin 5).succAbove p12.val.2) ((2 : Fin 5).succAbove p12.val.1) = 1 := by decide
      have hsl3' : slot5 ((2 : Fin 5).succAbove p12.val.1) ((2 : Fin 5).succAbove p12.val.2) = 2 := by decide
      have hsl4 : slot5 ((2 : Fin 5).succAbove p13.val.2) ((2 : Fin 5).succAbove p13.val.1) = 1 := by decide
      have hsl4' : slot5 ((2 : Fin 5).succAbove p13.val.1) ((2 : Fin 5).succAbove p13.val.2) = 3 := by decide
      -- First: `pderiv (inr (upEdge5 2 p12))` and `pderiv (inr (upEdge5 2 p13))` on `H`!
      have hH_d12 (R : MvPolynomial Var14 K) (hR1 : R.degreeOf (Sum.inr (Sum.inr 1)) = 0) :
          pderiv (Sum.inr (upEdge5 2 p12)) (upperPoly P₀ R 2) =
            upperPoly P₀ (pderiv (Sum.inr (Sum.inl p12)) R) 2 +
            upperPoly P₀ (pderiv (Sum.inr (Sum.inr 2)) R) 2 * zPoly g 3 := by
        rw [pderiv_inr_upEdge5_upperPoly 2 p12 R]
        have h10 : pderiv (Sum.inr (Sum.inr p12.val.1)) R = 0 :=
          (degreeOf_eq_zero_iff_pderiv_eq_zero _ R).mp hR1
        rw [h10, show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, add_zero, hsl3]
        rfl
      have hH_d13 (R : MvPolynomial Var14 K) (hR1 : R.degreeOf (Sum.inr (Sum.inr 1)) = 0) :
          pderiv (Sum.inr (upEdge5 2 p13)) (upperPoly P₀ R 2) =
            upperPoly P₀ (pderiv (Sum.inr (Sum.inl p13)) R) 2 +
            upperPoly P₀ (pderiv (Sum.inr (Sum.inr 3)) R) 2 * zPoly g 4 := by
        rw [pderiv_inr_upEdge5_upperPoly 2 p13 R]
        have h10 : pderiv (Sum.inr (Sum.inr p13.val.1)) R = 0 :=
          (degreeOf_eq_zero_iff_pderiv_eq_zero _ R).mp hR1
        rw [h10, show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, add_zero, hsl4]
        rfl
      have hg3_no13 : pderiv (Sum.inr (upEdge5 2 p13)) (zPoly g 3) = 0 := by
        have hnot : inStar5 3 (upEdge5 2 p13) = false := by decide
        exact pderiv_inr_zPoly_eq_zero hnot g
      have hg3_no12 : pderiv (Sum.inr (upEdge5 2 p12)) (zPoly g 3) = 0 := by
        have he : upEdge5 2 p12 = starEdge5 3 1 := by decide
        rw [he, pderiv_inr_starEdge5_zPoly, (degreeOf_eq_zero_iff_pderiv_eq_zero _ g).mp (hg_noDz 1)]
        simp [zPoly]
      have hg4_no12 : pderiv (Sum.inr (upEdge5 2 p12)) (zPoly g 4) = 0 := by
        have hnot : inStar5 4 (upEdge5 2 p12) = false := by decide
        exact pderiv_inr_zPoly_eq_zero hnot g
      have hg4_no13 : pderiv (Sum.inr (upEdge5 2 p13)) (zPoly g 4) = 0 := by
        have he : upEdge5 2 p13 = starEdge5 4 1 := by decide
        rw [he, pderiv_inr_starEdge5_zPoly, (degreeOf_eq_zero_iff_pderiv_eq_zero _ g).mp (hg_noDz 1)]
        simp [zPoly]
      -- Helper: `pderiv` preserves `degreeOf = 0`!
      have hpd_deg0 (w x : Var14) (R : MvPolynomial Var14 K) (hR : R.degreeOf x = 0) :
          (pderiv w R).degreeOf x = 0 := by
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen, (degreeOf_eq_zero_iff_pderiv_eq_zero _ R).mp hR, map_zero]
      -- Apply `pderiv (inr (upEdge5 2 p12))` TWICE to `hH0` → kills `∂_{p12} ∂_{Z_2} H`!
      have h2ne : (2 : MvPolynomial Var20 K) ≠ 0 := by norm_num
      have hd12_2 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H)) 2 = 0 := by
        have hd := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 2 p12)) (pderiv (Sum.inr (upEdge5 2 p12)) R)) hH0
        rw [map_zero, map_zero, hH_d12 H hH_no1, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg3_no12,
          mul_zero, zero_add, hH_d12 _ (hpd_deg0 _ _ H hH_no1), hH_d12 _ (hpd_deg0 _ _ H hH_no1),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _),
          pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12))] at hd
        simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, zero_add, add_zero] at hd
        have hfac : 2 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H)) 2 * zPoly g 3) = 0 := by
          linear_combination hd
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2ne)).resolve_right ((zPoly_eq_zero_iff 3 g).not.mpr hg_ne)
      have hd13_2 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H)) 2 = 0 := by
        have hd := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 2 p13)) (pderiv (Sum.inr (upEdge5 2 p13)) R)) hH0
        rw [map_zero, map_zero, hH_d13 H hH_no1, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg4_no13,
          mul_zero, zero_add, hH_d13 _ (hpd_deg0 _ _ H hH_no1), hH_d13 _ (hpd_deg0 _ _ H hH_no1),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _),
          pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13))] at hd
        simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, zero_add, add_zero] at hd
        have hfac : 2 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H)) 2 * zPoly g 4) = 0 := by
          linear_combination hd
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2ne)).resolve_right ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne)
      -- Wait: in `hd12_2`, `∂_{p12} ∂_{Z_2} H` can still have `Z_3`! Apply `pderiv (inr (upEdge5 2 p13))` to `hd12_2`
      -- to kill `∂_{p12} ∂_{Z_2} ∂_{Z_3} H = 0` AND `∂_{p13} ∂_{Z_2} ∂_{Z_3} H = 0`!
      have hH23_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
        have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
        have hmem1 := mem_support_iff.mpr (left_ne_zero_of_mul hne1)
        have hne2 := mem_support_iff.mp hmem1; rw [coeff_pderiv] at hne2
        have hmem2 := mem_support_iff.mpr (left_ne_zero_of_mul hne2)
        have hz2 := hH_z2 _ hmem2
        unfold zDeg14 at hz2
        let t : Var14 →₀ ℕ := s + Finsupp.single (Sum.inr (Sum.inr 2)) 1 + Finsupp.single (Sum.inr (Sum.inr 3)) 1
        have hsum_ge : t (Sum.inr (Sum.inr 2)) + t (Sum.inr (Sum.inr 3)) ≤ 2 := by
          have hsub : ({2, 3} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          have hs' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : Fin 4 ↦ t (Sum.inr (Sum.inr q))) hsub (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (by decide)] at hs'; exact hs'.trans hz2
        by_cases hr2 : r = 2
        · subst hr2; simp [t] at hsum_ge; omega
        · by_cases hr3 : r = 3
          · subst hr3; simp [t] at hsum_ge; omega
          · by_cases hr0 : r = 0
            · subst hr0
              have hle := (monomial_le_degreeOf (Sum.inr (Sum.inr 0)) hmem2).trans hH_no0.le
              simp at hle; exact Nat.le_of_eq hle
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1
              have hle := (monomial_le_degreeOf (Sum.inr (Sum.inr 1)) hmem2).trans hH_no1.le
              simp at hle; exact Nat.le_of_eq hle
      -- Helper: apply `subDeg (dyK5Set 2)` to kill `A + B * zPoly g 3 = 0` when `A, B` are `pureUpper 2`!
      have hkill_g3 (A B : MvPolynomial Var14 K)
          (hAnoZ : ∀ r : Fin 4, A.degreeOf (Sum.inr (Sum.inr r)) = 0)
          (hBnoZ : ∀ r : Fin 4, B.degreeOf (Sum.inr (Sum.inr r)) = 0)
          (heq : eval₂ C (pureUpperMap 2) A + eval₂ C (pureUpperMap 2) B * zPoly g 3 = 0) :
          B = 0 := by
        have hsubA := subDeg_dyK5Set_pureUpper_eq_zero 2 hAnoZ
        have hsubB := subDeg_dyK5Set_pureUpper_eq_zero 2 hBnoZ
        have hsubg3 : 1 ≤ subDeg (dyK5Set 2) (zPoly g 3) := by
          rw [subDeg_dyK5Set_zPoly 2 3 (by decide) g, show slot5 3 2 = 2 by decide]
          exact hg_opp_pos 2 (by decide)
        have hB0 : eval₂ C (pureUpperMap 2) B = 0 := by
          by_contra hne
          have hneg : eval₂ C (pureUpperMap 2) B * zPoly g 3 = -(eval₂ C (pureUpperMap 2) A) := by linear_combination heq
          have hd1 : 1 ≤ subDeg (dyK5Set 2) (eval₂ C (pureUpperMap 2) B * zPoly g 3) := by
            rw [subDeg_mul (dyK5Set 2) hne ((zPoly_eq_zero_iff 3 g).not.mpr hg_ne), hsubB, zero_add]; exact hsubg3
          have hd0 : subDeg (dyK5Set 2) (-(eval₂ C (pureUpperMap 2) A)) = 0 := by
            unfold subDeg; rw [map_neg, Polynomial.natDegree_neg]; exact hsubA
          rw [hneg] at hd1; omega
        rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hBnoZ, upperPoly_eq_zero_iff_of_noZ P₀ 2 hBnoZ] at hB0
        exact hB0
      have hkill_g4 (A B : MvPolynomial Var14 K)
          (hAnoZ : ∀ r : Fin 4, A.degreeOf (Sum.inr (Sum.inr r)) = 0)
          (hBnoZ : ∀ r : Fin 4, B.degreeOf (Sum.inr (Sum.inr r)) = 0)
          (heq : eval₂ C (pureUpperMap 2) A + eval₂ C (pureUpperMap 2) B * zPoly g 4 = 0) :
          B = 0 := by
        have hsubA := subDeg_dyK5Set_pureUpper_eq_zero 2 hAnoZ
        have hsubB := subDeg_dyK5Set_pureUpper_eq_zero 2 hBnoZ
        have hsubg4 : 1 ≤ subDeg (dyK5Set 2) (zPoly g 4) := by
          rw [subDeg_dyK5Set_zPoly 2 4 (by decide) g, show slot5 4 2 = 2 by decide]
          exact hg_opp_pos 2 (by decide)
        have hB0 : eval₂ C (pureUpperMap 2) B = 0 := by
          by_contra hne
          have hneg : eval₂ C (pureUpperMap 2) B * zPoly g 4 = -(eval₂ C (pureUpperMap 2) A) := by linear_combination heq
          have hd1 : 1 ≤ subDeg (dyK5Set 2) (eval₂ C (pureUpperMap 2) B * zPoly g 4) := by
            rw [subDeg_mul (dyK5Set 2) hne ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne), hsubB, zero_add]; exact hsubg4
          have hd0 : subDeg (dyK5Set 2) (-(eval₂ C (pureUpperMap 2) A)) = 0 := by
            unfold subDeg; rw [map_neg, Polynomial.natDegree_neg]; exact hsubA
          rw [hneg] at hd1; omega
        rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hBnoZ, upperPoly_eq_zero_iff_of_noZ P₀ 2 hBnoZ] at hB0
        exact hB0
      -- Kill `∂_{p12} ∂_{p13} ∂_{Z_2} ∂_{Z_3} H`? No, apply `pderiv (inr (upEdge5 2 p13))` twice to `hd12_2`!
      have hH23_p12 : pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H)) = 0 := by
        have hd2 := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 2 p13)) (pderiv (Sum.inr (upEdge5 2 p13)) R)) hd12_2
        rw [map_zero, map_zero, hH_d13 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)), map_add,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg4_no13, mul_zero, zero_add,
          hH_d13 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))),
          hH_d13 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ (hpd_MA _ _ hH_MA) _),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ (hpd_MA _ _ hH_MA) _),
          pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13))] at hd2
        simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, zero_add, add_zero] at hd2
        have hfac : 2 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3))
            (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H)))) 2 * zPoly g 4) = 0 := by
          linear_combination hd2
        have hu0 := (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2ne)).resolve_right ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne)
        have hnoZ_4 : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3))
            (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H)))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
            pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]
          exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hH23_noZ r))
        have h40 := (upperPoly_eq_zero_iff_of_noZ P₀ 2 hnoZ_4).mp hu0
        -- Now apply `pderiv (inr (upEdge5 2 p13))` ONCE to `hd12_2`!
        have hd1 := congrArg (pderiv (Sum.inr (upEdge5 2 p13))) hd12_2
        rw [map_zero, hH_d13 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))] at hd1
        have hA_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r
          by_cases hr3 : r = 3
          · subst hr3
            rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13))]
            exact h40
          · by_cases hr2 : r = 2
            · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero, map_zero]
            · by_cases hr0 : r = 0
              · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0))
              · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))
        have hB_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
            pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]
          exact hpd_deg0 _ _ _ (hH23_noZ r)
        rw [upperPoly_eq_pureUpper_of_noZ P₀ 2 hA_noZ, upperPoly_eq_pureUpper_of_noZ P₀ 2 hB_noZ] at hd1
        have hB0 := hkill_g4 _ _ hA_noZ hB_noZ hd1
        rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
          pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))] at hB0
        exact hB0
      have hH23_p13 : pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H)) = 0 := by
        have hd2 := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 2 p12)) (pderiv (Sum.inr (upEdge5 2 p12)) R)) hd13_2
        rw [map_zero, map_zero, hH_d12 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)), map_add,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg3_no12, mul_zero, zero_add,
          hH_d12 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))),
          hH_d12 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ (hpd_MA _ _ hH_MA) _),
          (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ (hpd_MA _ _ hH_MA) _),
          pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12))] at hd2
        simp only [show upperPoly P₀ (0 : MvPolynomial Var14 K) 2 = 0 by simp [upperPoly], zero_mul, zero_add, add_zero] at hd2
        have hfac : 2 * (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2))
            (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H)))) 2 * zPoly g 3) = 0 := by
          linear_combination hd2
        have hu0 := (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2ne)).resolve_right ((zPoly_eq_zero_iff 3 g).not.mpr hg_ne)
        have hnoZ_4 : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2))
            (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H)))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13))]
          exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hH23_noZ r))
        have h40 := (upperPoly_eq_zero_iff_of_noZ P₀ 2 hnoZ_4).mp hu0
        have hd1 := congrArg (pderiv (Sum.inr (upEdge5 2 p12))) hd13_2
        rw [map_zero, hH_d12 _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))] at hd1
        have hA_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r
          by_cases hr2 : r = 2
          · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12))]; exact h40
          · by_cases hr3 : r = 3
            · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
                pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)),
                (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero, map_zero]
            · by_cases hr0 : r = 0
              · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0))
              · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1))
        have hB_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13))]
          exact hpd_deg0 _ _ _ (hH23_noZ r)
        rw [upperPoly_eq_pureUpper_of_noZ P₀ 2 hA_noZ, upperPoly_eq_pureUpper_of_noZ P₀ 2 hB_noZ] at hd1
        have hB0 := hkill_g3 _ _ hA_noZ hB_noZ hd1
        rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13))] at hB0
        exact hB0
      -- Now `∂_{p12} ∂_{Z_2} H` is `Z`-free (`hH23_p12`!), so `hd12_2` immediately gives `∂_{p12} ∂_{Z_2} H = 0`!
      have hFp12_2 : pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H) = 0 := by
        have hnoZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r
          by_cases hr3 : r = 3
          · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
              pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
              pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]; exact hH23_p12
          · by_cases hr2 : r = 2
            · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero]
            · by_cases hr0 : r = 0
              · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0)
              · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)
        exact (upperPoly_eq_zero_iff_of_noZ P₀ 2 hnoZ).mp hd12_2
      have hFp13_3 : pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H) = 0 := by
        have hnoZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 3)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r
          by_cases hr2 : r = 2
          · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
              pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13))]; exact hH23_p13
          · by_cases hr3 : r = 3
            · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)),
                (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero]
            · by_cases hr0 : r = 0
              · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0)
              · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)
        exact (upperPoly_eq_zero_iff_of_noZ P₀ 2 hnoZ).mp hd13_2
      -- Now apply `pderiv (inr (upEdge5 2 p12)) ∘ pderiv (inr (upEdge5 2 p13))` to `hH0`!
      have hd1213 := congrArg (fun R ↦ pderiv (Sum.inr (upEdge5 2 p12)) (pderiv (Sum.inr (upEdge5 2 p13)) R)) hH0
      rw [map_zero, map_zero, hH_d13 H hH_no1, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg4_no12,
        mul_zero, zero_add, hH_d12 _ (hpd_deg0 _ _ H hH_no1), hH_d12 _ (hpd_deg0 _ _ H hH_no1),
        pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
        pderiv_comm_gen (Sum.inr (Sum.inl p12)) (Sum.inr (Sum.inr 3))] at hd1213
      -- Look at `upperPoly P₀ (∂_{p12} ∂_{p13} H) 2` — wait: does `∂_{p12} ∂_{p13} H` have `Z_2` or `Z_3`?!
      -- NO!! `∂_{Z_2} (∂_{p12} ∂_{p13} H) = ∂_{p13} (∂_{p12} ∂_{Z_2} H) = 0` (by `hFp12_2`!)
      -- AND `∂_{Z_3} (∂_{p12} ∂_{p13} H) = ∂_{p12} (∂_{p13} ∂_{Z_3} H) = 0` (by `hFp13_3`!)!
      have hH_p12p13_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r
        by_cases hr2 : r = 2
        · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
            pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
            pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
            pderiv_comm_gen (Sum.inr (Sum.inl p12)) (Sum.inr (Sum.inl p13)), hFp12_2, map_zero]
        · by_cases hr3 : r = 3
          · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
              pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
              pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)), hFp13_3, map_zero]
          · by_cases hr0 : r = 0
            · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0)
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)
      have hH_p13z2_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r
        by_cases hr3 : r = 3
        · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
            pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)),
            pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]; exact hH23_p13
        · by_cases hr2 : r = 2
          · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
              pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
              (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero]
          · by_cases hr0 : r = 0
            · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0)
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)
      have hH_p12z3_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r
        by_cases hr2 : r = 2
        · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
            pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12))]; exact hH23_p12
        · by_cases hr3 : r = 3
          · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
              pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
              (degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _), map_zero]
          · by_cases hr0 : r = 0
            · subst hr0; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no0)
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1; exact hpd_deg0 _ _ _ (hpd_deg0 _ _ H hH_no1)
      rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
        upperPoly_eq_pureUpper_of_noZ P₀ 2 hH_p12p13_noZ,
        upperPoly_eq_pureUpper_of_noZ P₀ 2 hH_p13z2_noZ,
        upperPoly_eq_pureUpper_of_noZ P₀ 2 hH_p12z3_noZ,
        upperPoly_eq_pureUpper_of_noZ P₀ 2 hH23_noZ] at hd1213
      -- Apply `subDeg (dyK5Set 2)` to `hd1213` to kill `∂_{Z_2} ∂_{Z_3} H`!
      have hH23_zero : pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H) = 0 := by
        have hsub0 := subDeg_dyK5Set_pureUpper_eq_zero 2 hH_p12p13_noZ
        have hsub1 := subDeg_dyK5Set_pureUpper_eq_zero 2 hH_p13z2_noZ
        have hsub2 := subDeg_dyK5Set_pureUpper_eq_zero 2 hH_p12z3_noZ
        have hsub3 := subDeg_dyK5Set_pureUpper_eq_zero 2 hH23_noZ
        have hsubg3 : 1 ≤ subDeg (dyK5Set 2) (zPoly g 3) := by
          rw [subDeg_dyK5Set_zPoly 2 3 (by decide) g, show slot5 3 2 = 2 by decide]; exact hg_opp_pos 2 (by decide)
        have hsubg4 : 1 ≤ subDeg (dyK5Set 2) (zPoly g 4) := by
          rw [subDeg_dyK5Set_zPoly 2 4 (by decide) g, show slot5 4 2 = 2 by decide]; exact hg_opp_pos 2 (by decide)
        have h23_u0 : eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H)) = 0 := by
          by_contra hne
          set A0 := eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) H))
          set A1 := eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H))
          set A2 := eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H))
          set A3 := eval₂ C (pureUpperMap 2) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) H))
          have hsc := congrArg (scalePoly (dyK5Set 2)) hd1213
          simp only [map_add, map_mul, map_zero,
            scalePoly_eq_C_of_subDeg_zero _ hsub0, scalePoly_eq_C_of_subDeg_zero _ hsub1,
            scalePoly_eq_C_of_subDeg_zero _ hsub2, scalePoly_eq_C_of_subDeg_zero _ hsub3] at hsc
          have hCne : (Polynomial.C A3 : Polynomial (MvPolynomial Var20 K)) ≠ 0 := Polynomial.C_ne_zero.mpr hne
          have h3sc : scalePoly (dyK5Set 2) (zPoly g 3) ≠ 0 := (scalePoly_eq_zero_iff _ _).not.mpr ((zPoly_eq_zero_iff 3 g).not.mpr hg_ne)
          have h4sc : scalePoly (dyK5Set 2) (zPoly g 4) ≠ 0 := (scalePoly_eq_zero_iff _ _).not.mpr ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne)
          have hd_top : (Polynomial.C A3 * scalePoly (dyK5Set 2) (zPoly g 3) * scalePoly (dyK5Set 2) (zPoly g 4)).natDegree =
              subDeg (dyK5Set 2) (zPoly g 3) + subDeg (dyK5Set 2) (zPoly g 4) := by
            rw [Polynomial.natDegree_mul (mul_ne_zero hCne h3sc) h4sc,
              Polynomial.natDegree_mul hCne h3sc, Polynomial.natDegree_C, zero_add]; rfl
          have hd_rest : (Polynomial.C A0 + Polynomial.C A1 * scalePoly (dyK5Set 2) (zPoly g 3) +
              Polynomial.C A2 * scalePoly (dyK5Set 2) (zPoly g 4)).natDegree <
              (Polynomial.C A3 * scalePoly (dyK5Set 2) (zPoly g 3) * scalePoly (dyK5Set 2) (zPoly g 4)).natDegree := by
            have h1 := Polynomial.natDegree_add_le (Polynomial.C A0 + Polynomial.C A1 * scalePoly (dyK5Set 2) (zPoly g 3))
              (Polynomial.C A2 * scalePoly (dyK5Set 2) (zPoly g 4))
            have h2 := Polynomial.natDegree_add_le (Polynomial.C A0) (Polynomial.C A1 * scalePoly (dyK5Set 2) (zPoly g 3))
            have h3 : (Polynomial.C A1 * scalePoly (dyK5Set 2) (zPoly g 3)).natDegree ≤ subDeg (dyK5Set 2) (zPoly g 3) :=
              (Polynomial.natDegree_mul_le).trans (by simp [subDeg])
            have h4 : (Polynomial.C A2 * scalePoly (dyK5Set 2) (zPoly g 4)).natDegree ≤ subDeg (dyK5Set 2) (zPoly g 4) :=
              (Polynomial.natDegree_mul_le).trans (by simp [subDeg])
            have h5 : (Polynomial.C A0).natDegree = 0 := Polynomial.natDegree_C A0
            omega
          have hneg : Polynomial.C A3 * scalePoly (dyK5Set 2) (zPoly g 3) * scalePoly (dyK5Set 2) (zPoly g 4) =
              -(Polynomial.C A0 + Polynomial.C A1 * scalePoly (dyK5Set 2) (zPoly g 3) +
                Polynomial.C A2 * scalePoly (dyK5Set 2) (zPoly g 4)) := by
            linear_combination hsc
          rw [hneg, Polynomial.natDegree_neg] at hd_rest
          exact lt_irrefl _ hd_rest
        rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hH23_noZ, upperPoly_eq_zero_iff_of_noZ P₀ 2 hH23_noZ] at h23_u0
        exact h23_u0
      rw [hH23_zero, eval₂_zero, zero_mul, add_zero, mul_comm (zPoly g 4)] at hd1213
      -- Now show `X (inr (inl p13))` divides `∂_{Z_2} H` (by setting `dz_{14} = 0` in `∂_{dz_{13}} (upper_2 H) = 0`)!
      have hH2_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 2)) H).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r
        by_cases hr3 : r = 3
        · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen]; exact hH23_zero
        · by_cases hr2 : r = 2
          · subst hr2; exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _))
          · by_cases hr0 : r = 0
            · subst hr0; exact hpd_deg0 _ _ H hH_no0
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1; exact hpd_deg0 _ _ H hH_no1
      have hH3_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 3)) H).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
        intro r
        by_cases hr2 : r = 2
        · subst hr2; exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr hH23_zero
        · by_cases hr3 : r = 3
          · subst hr3; exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ H).mp (hH_MA _))
          · by_cases hr0 : r = 0
            · subst hr0; exact hpd_deg0 _ _ H hH_no0
            · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
              subst hr1; exact hpd_deg0 _ _ H hH_no1
      -- Helper: for any multiaffine `R : MvPolynomial Var14 K` and `v : Var14`,
      -- `R = eval₂ C (update X v 0) R + X v * pderiv v R`!
      have hMA_split (R : MvPolynomial Var14 K) (v : Var14) (hRv : R.degreeOf v ≤ 1) :
          R = eval₂ C (Function.update X v 0) R + X v * pderiv v R := by
        ext m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_ite]
        have hkill_m : (eval₂ C (Function.update X v 0) R).coeff m = if m v = 0 then R.coeff m else 0 := by
          conv_lhs => rw [R.as_sum, eval₂_sum, coeff_sum]
          by_cases hmv : m v = 0
          · rw [if_pos hmv]
            by_cases hm : m ∈ R.support
            · rw [Finset.sum_eq_single m]
              · rw [eval₂_monomial]
                have hpr : (m.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = monomial m 1 := by
                  rw [monomial_eq, map_one, one_mul]
                  refine Finsupp.prod_congr fun u hu ↦ ?_
                  have huv : u ≠ v := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hu hmv
                  simp [Function.update_of_ne huv]
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp
              · intro s hs hne
                rw [eval₂_monomial]
                by_cases hsv : s v = 0
                · have hpr : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = monomial s 1 := by
                    rw [monomial_eq, map_one, one_mul]
                    refine Finsupp.prod_congr fun u hu ↦ ?_
                    have huv : u ≠ v := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hu hsv
                    simp [Function.update_of_ne huv]
                  rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
                · have hmemv : v ∈ s.support := Finsupp.mem_support_iff.mpr hsv
                  have hpr0 : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = 0 := by
                    rw [Finsupp.prod]; exact Finset.prod_eq_zero hmemv (by simp [zero_pow hsv])
                  simp [hpr0]
              · intro hnot; exact absurd hm hnot
            · rw [notMem_support_iff.mp hm]
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              rw [eval₂_monomial]
              by_cases hsv : s v = 0
              · have hpr : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = monomial s 1 := by
                  rw [monomial_eq, map_one, one_mul]
                  refine Finsupp.prod_congr fun u hu ↦ ?_
                  have huv : u ≠ v := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hu hsv
                  simp [Function.update_of_ne huv]
                have hne : s ≠ m := fun h ↦ hm (h ▸ hs)
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
              · have hmemv : v ∈ s.support := Finsupp.mem_support_iff.mpr hsv
                have hpr0 : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = 0 := by
                  rw [Finsupp.prod]; exact Finset.prod_eq_zero hmemv (by simp [zero_pow hsv])
                simp [hpr0]
          · rw [if_neg hmv]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [eval₂_monomial]
            by_cases hsv : s v = 0
            · have hpr : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = monomial s 1 := by
                rw [monomial_eq, map_one, one_mul]
                refine Finsupp.prod_congr fun u hu ↦ ?_
                have huv : u ≠ v := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hu hsv
                simp [Function.update_of_ne huv]
              have hne : s ≠ m := fun h ↦ hmv (h ▸ hsv)
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
            · have hmemv : v ∈ s.support := Finsupp.mem_support_iff.mpr hsv
              have hpr0 : (s.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) v 0 u ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero hmemv (by simp [zero_pow hsv])
              simp [hpr0]
        rw [hkill_m]
        by_cases hmv : m v = 0
        · have hnot : ¬ (Finsupp.single v 1 ≤ m) := fun h ↦ by have := h v; simp [hmv] at this
          simp [hmv, hnot]
        · rw [if_neg hmv, if_pos (by omega : 1 ≤ m v), zero_add, coeff_pderiv]
          have hadd : (m - Finsupp.single v 1) + Finsupp.single v 1 = m := by
            ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hu
            · subst hu; omega
            · simp
          rw [hadd]
          by_cases hm : m ∈ R.support
          · have hle := (monomial_le_degreeOf v hm).trans hRv
            have hmv1 : m v = 1 := by omega
            have hsub0 : (m - Finsupp.single v 1 : Var14 →₀ ℕ) v = 0 := by simp [hmv1]
            rw [hsub0]; simp
          · rw [notMem_support_iff.mp hm, zero_mul]
      -- Kill `eval₂ C (update X (inr (inl p13)) 0) (∂_{Z_2} H) = 0` by applying `eval₂ C (update X (inr (upEdge5 2 p13)) 0)` to `∂_{upEdge5 2 p12} hH0`!
      have hdiv_2 : eval₂ C (Function.update X (Sum.inr (Sum.inl p13)) 0) (pderiv (Sum.inr (Sum.inr 2)) H) = 0 := by
        let k13 : MvPolynomial Var20 K →+* MvPolynomial Var20 K :=
          eval₂Hom C (Function.update X (Sum.inr (upEdge5 2 p13)) 0)
        have hd1 := congrArg (fun R ↦ k13 (pderiv (Sum.inr (upEdge5 2 p12)) R)) hH0
        rw [map_zero, map_zero, hH_d12 H hH_no1, map_add, map_mul] at hd1
        -- `k13` sends `zPoly P₀ 4 = X (inr (upEdge5 2 p13)) * zPoly g 4` to `0`, and fixes `zPoly g 3`!
        have hk13_g3 : k13 (zPoly g 3) = zPoly g 3 := by
          dsimp only [k13]; rw [coe_eval₂Hom]; unfold zPoly; rw [eval₂_C_eval₂_C]
          conv_lhs => rw [g.as_sum, eval₂_sum]
          conv_rhs => rw [g.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl p => simp [zEvalMap]
          | inr r =>
            have hle := monomial_le_degreeOf (Sum.inr r) hm; rw [hg_noDz r] at hle
            exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
        have hk13_up (R : MvPolynomial Var14 K) (hR0 : R.degreeOf (Sum.inr (Sum.inr 0)) = 0)
            (hR1 : R.degreeOf (Sum.inr (Sum.inr 1)) = 0) (hR2 : R.degreeOf (Sum.inr (Sum.inr 2)) = 0) :
            k13 (upperPoly P₀ R 2) = eval₂ C (pureUpperMap 2) (eval₂ C (Function.update X (Sum.inr (Sum.inl p13)) 0)
              (eval₂ C (Function.update X (Sum.inr (Sum.inr 3)) 0) R)) := by
          dsimp only [k13]; rw [coe_eval₂Hom]; unfold upperPoly
          rw [eval₂_C_eval₂_C, eval₂_C_eval₂_C, eval₂_C_eval₂_C]
          conv_lhs => rw [R.as_sum, eval₂_sum]
          conv_rhs => rw [R.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl q => simp [upperEvalMap, pureUpperMap]
          | inr u' =>
            cases u' with
            | inl p =>
              by_cases hpp : p = p13
              · subst hpp; simp [upperEvalMap, pureUpperMap]
              · have hne1 : (Sum.inr (upEdge5 2 p) : Var20) ≠ Sum.inr (upEdge5 2 p13) := fun h ↦
                  hpp (upEdge5_injective 2 (Sum.inr.inj h))
                have hne2 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inr 3) := by simp
                have hne3 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inl p13) := fun h ↦
                  hpp (Sum.inl.inj (Sum.inr.inj h))
                simp [upperEvalMap, pureUpperMap, Function.update_of_ne hne1,
                  Function.update_of_ne hne2, Function.update_of_ne hne3]
            | inr r =>
              by_cases hr3 : r = 3
              · subst hr3
                have h23 : (2 : Fin 5).succAbove 3 = 4 := by decide
                have he41 : starEdge5 4 1 = upEdge5 2 p13 := by decide
                simp only [Function.comp_apply, upperEvalMap, h23, hzPoly_eq 4, he41, eval₂_mul, eval₂_X,
                  Function.update_self, zero_mul, eval₂_zero]
              · have hle : m (Sum.inr (Sum.inr r)) = 0 := by
                  by_cases hr0 : r = 0
                  · subst hr0; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR0.le)
                  · by_cases hr1 : r = 1
                    · subst hr1; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR1.le)
                    · have hr2 : r = 2 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr3
                      subst hr2; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR2.le)
                exact absurd hle (Finsupp.mem_support_iff.mp hu)
        have hHp12_no2 : (pderiv (Sum.inr (Sum.inl p12)) H).degreeOf (Sum.inr (Sum.inr 2)) = 0 := by
          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen]; exact hFp12_2
        rw [hk13_g3, hk13_up _ (hpd_deg0 _ _ H hH_no0) (hpd_deg0 _ _ H hH_no1) hHp12_no2,
          hk13_up _ (hH2_noZ 0) (hH2_noZ 1) (hH2_noZ 2)] at hd1
        have hnoZ_A : ∀ r : Fin 4, (eval₂ C (Function.update X (Sum.inr (Sum.inl p13)) 0)
            (eval₂ C (Function.update X (Sum.inr (Sum.inr 3)) 0) (pderiv (Sum.inr (Sum.inl p12)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
          have hne1 := mem_support_iff.mp hs
          rw [eval₂_C_eval₂_C, (pderiv (Sum.inr (Sum.inl p12)) H).as_sum, eval₂_sum, coeff_sum] at hne1
          obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          rw [eval₂_monomial] at htn
          by_cases hkill_t : t (Sum.inr (Sum.inr 3)) ≠ 0 ∨ t (Sum.inr (Sum.inl p13)) ≠ 0
          · rcases hkill_t with ht3 | htp
            · have hpr0 : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p13)) 0)
                  (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 3)) 0 u)) ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht3) (by simp [zero_pow ht3])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · have hpr0 : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p13)) 0)
                  (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 3)) 0 u)) ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr htp)
                  (by simp [Function.update_of_ne (show (Sum.inr (Sum.inl p13) : Var14) ≠ Sum.inr (Sum.inr 3) by decide), zero_pow htp])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
          · push Not at hkill_t
            have hpr : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p13)) 0)
                (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 3)) 0 u)) ^ d) = monomial t (1 : K) := by
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have h1 : u ≠ Sum.inr (Sum.inr 3) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hkill_t.1)
              have h2 : u ≠ Sum.inr (Sum.inl p13) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hkill_t.2)
              simp [Function.update_of_ne h1, Function.update_of_ne h2]
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
            split_ifs at htn with hts
            · rw [← hts]
              by_cases hr3 : r = 3
              · subst hr3; exact Nat.le_of_eq hkill_t.1
              · by_cases hr2 : r = 2
                · subst hr2; exact (monomial_le_degreeOf _ ht).trans hHp12_no2.le
                · by_cases hr0 : r = 0
                  · subst hr0; exact (monomial_le_degreeOf _ ht).trans (hpd_deg0 _ _ H hH_no0).le
                  · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                    subst hr1; exact (monomial_le_degreeOf _ ht).trans (hpd_deg0 _ _ H hH_no1).le
            · exact absurd rfl htn
        have hB_eq : eval₂ C (Function.update X (Sum.inr (Sum.inr 3)) 0) (pderiv (Sum.inr (Sum.inr 2)) H) =
            pderiv (Sum.inr (Sum.inr 2)) H := by
          have h := hMA_split (pderiv (Sum.inr (Sum.inr 2)) H) (Sum.inr (Sum.inr 3)) (hpd_MA _ _ hH_MA _)
          rw [pderiv_comm_gen, hH23_zero, mul_zero, add_zero] at h; exact h.symm
        rw [hB_eq] at hd1
        have hnoZ_B : ∀ r : Fin 4, (eval₂ C (Function.update X (Sum.inr (Sum.inl p13)) 0)
            (pderiv (Sum.inr (Sum.inr 2)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
          have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 2)) H).as_sum, eval₂_sum, coeff_sum] at hne1
          obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          rw [eval₂_monomial] at htn
          by_cases htp : t (Sum.inr (Sum.inl p13)) ≠ 0
          · have hpr0 : (t.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p13)) 0 u ^ d) = 0 := by
              rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr htp) (by simp [zero_pow htp])
            rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
          · push Not at htp
            have hpr : (t.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p13)) 0 u ^ d) = monomial t 1 := by
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have h2 : u ≠ Sum.inr (Sum.inl p13) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ htp)
              simp [Function.update_of_ne h2]
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
            split_ifs at htn with hts
            · rw [← hts]; exact (monomial_le_degreeOf _ ht).trans (hH2_noZ r).le
            · exact absurd rfl htn
        exact hkill_g3 _ _ hnoZ_A hnoZ_B hd1
      -- Symmetrically, `eval₂ C (update X (inr (inl p12)) 0) (∂_{Z_3} H) = 0`!
      have hdiv_3 : eval₂ C (Function.update X (Sum.inr (Sum.inl p12)) 0) (pderiv (Sum.inr (Sum.inr 3)) H) = 0 := by
        let k12 : MvPolynomial Var20 K →+* MvPolynomial Var20 K :=
          eval₂Hom C (Function.update X (Sum.inr (upEdge5 2 p12)) 0)
        have hd1 := congrArg (fun R ↦ k12 (pderiv (Sum.inr (upEdge5 2 p13)) R)) hH0
        rw [map_zero, map_zero, hH_d13 H hH_no1, map_add, map_mul] at hd1
        have hk12_g4 : k12 (zPoly g 4) = zPoly g 4 := by
          dsimp only [k12]; rw [coe_eval₂Hom]; unfold zPoly; rw [eval₂_C_eval₂_C]
          conv_lhs => rw [g.as_sum, eval₂_sum]
          conv_rhs => rw [g.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl p => simp [zEvalMap]
          | inr r =>
            have hle := monomial_le_degreeOf (Sum.inr r) hm; rw [hg_noDz r] at hle
            exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
        have hk12_up (R : MvPolynomial Var14 K) (hR0 : R.degreeOf (Sum.inr (Sum.inr 0)) = 0)
            (hR1 : R.degreeOf (Sum.inr (Sum.inr 1)) = 0) (hR3 : R.degreeOf (Sum.inr (Sum.inr 3)) = 0) :
            k12 (upperPoly P₀ R 2) = eval₂ C (pureUpperMap 2) (eval₂ C (Function.update X (Sum.inr (Sum.inl p12)) 0)
              (eval₂ C (Function.update X (Sum.inr (Sum.inr 2)) 0) R)) := by
          dsimp only [k12]; rw [coe_eval₂Hom]; unfold upperPoly
          rw [eval₂_C_eval₂_C, eval₂_C_eval₂_C, eval₂_C_eval₂_C]
          conv_lhs => rw [R.as_sum, eval₂_sum]
          conv_rhs => rw [R.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl q => simp [upperEvalMap, pureUpperMap]
          | inr u' =>
            cases u' with
            | inl p =>
              by_cases hpp : p = p12
              · subst hpp; simp [upperEvalMap, pureUpperMap]
              · have hne1 : (Sum.inr (upEdge5 2 p) : Var20) ≠ Sum.inr (upEdge5 2 p12) := fun h ↦
                  hpp (upEdge5_injective 2 (Sum.inr.inj h))
                have hne2 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inr 2) := by simp
                have hne3 : (Sum.inr (Sum.inl p) : Var14) ≠ Sum.inr (Sum.inl p12) := fun h ↦
                  hpp (Sum.inl.inj (Sum.inr.inj h))
                simp [upperEvalMap, pureUpperMap, Function.update_of_ne hne1,
                  Function.update_of_ne hne2, Function.update_of_ne hne3]
            | inr r =>
              by_cases hr2 : r = 2
              · subst hr2
                have h22 : (2 : Fin 5).succAbove 2 = 3 := by decide
                have he31 : starEdge5 3 1 = upEdge5 2 p12 := by decide
                simp only [Function.comp_apply, upperEvalMap, h22, hzPoly_eq 3, he31, eval₂_mul, eval₂_X,
                  Function.update_self, zero_mul, eval₂_zero]
              · have hle : m (Sum.inr (Sum.inr r)) = 0 := by
                  by_cases hr0 : r = 0
                  · subst hr0; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR0.le)
                  · by_cases hr1 : r = 1
                    · subst hr1; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR1.le)
                    · have hr3 : r = 3 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr2
                      subst hr3; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hR3.le)
                exact absurd hle (Finsupp.mem_support_iff.mp hu)
        have hHp13_no3 : (pderiv (Sum.inr (Sum.inl p13)) H).degreeOf (Sum.inr (Sum.inr 3)) = 0 := by
          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen]; exact hFp13_3
        rw [hk12_g4, hk12_up _ (hpd_deg0 _ _ H hH_no0) (hpd_deg0 _ _ H hH_no1) hHp13_no3,
          hk12_up _ (hH3_noZ 0) (hH3_noZ 1) (hH3_noZ 3)] at hd1
        have hnoZ_A : ∀ r : Fin 4, (eval₂ C (Function.update X (Sum.inr (Sum.inl p12)) 0)
            (eval₂ C (Function.update X (Sum.inr (Sum.inr 2)) 0) (pderiv (Sum.inr (Sum.inl p13)) H))).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
          have hne1 := mem_support_iff.mp hs
          rw [eval₂_C_eval₂_C, (pderiv (Sum.inr (Sum.inl p13)) H).as_sum, eval₂_sum, coeff_sum] at hne1
          obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          rw [eval₂_monomial] at htn
          by_cases hkill_t : t (Sum.inr (Sum.inr 2)) ≠ 0 ∨ t (Sum.inr (Sum.inl p12)) ≠ 0
          · rcases hkill_t with ht2 | htp
            · have hpr0 : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p12)) 0)
                  (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 2)) 0 u)) ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht2) (by simp [zero_pow ht2])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · have hpr0 : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p12)) 0)
                  (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 2)) 0 u)) ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr htp)
                  (by simp [Function.update_of_ne (show (Sum.inr (Sum.inl p12) : Var14) ≠ Sum.inr (Sum.inr 2) by decide), zero_pow htp])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
          · push Not at hkill_t
            have hpr : (t.prod fun u d ↦ (eval₂ C (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p12)) 0)
                (Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 2)) 0 u)) ^ d) = monomial t (1 : K) := by
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have h1 : u ≠ Sum.inr (Sum.inr 2) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hkill_t.1)
              have h2 : u ≠ Sum.inr (Sum.inl p12) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hkill_t.2)
              simp [Function.update_of_ne h1, Function.update_of_ne h2]
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
            split_ifs at htn with hts
            · rw [← hts]
              by_cases hr2 : r = 2
              · subst hr2; exact Nat.le_of_eq hkill_t.1
              · by_cases hr3 : r = 3
                · subst hr3; exact (monomial_le_degreeOf _ ht).trans hHp13_no3.le
                · by_cases hr0 : r = 0
                  · subst hr0; exact (monomial_le_degreeOf _ ht).trans (hpd_deg0 _ _ H hH_no0).le
                  · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                    subst hr1; exact (monomial_le_degreeOf _ ht).trans (hpd_deg0 _ _ H hH_no1).le
            · exact absurd rfl htn
        have hB_eq : eval₂ C (Function.update X (Sum.inr (Sum.inr 2)) 0) (pderiv (Sum.inr (Sum.inr 3)) H) =
            pderiv (Sum.inr (Sum.inr 3)) H := by
          have h := hMA_split (pderiv (Sum.inr (Sum.inr 3)) H) (Sum.inr (Sum.inr 2)) (hpd_MA _ _ hH_MA _)
          rw [hH23_zero, mul_zero, add_zero] at h; exact h.symm
        rw [hB_eq] at hd1
        have hnoZ_B : ∀ r : Fin 4, (eval₂ C (Function.update X (Sum.inr (Sum.inl p12)) 0)
            (pderiv (Sum.inr (Sum.inr 3)) H)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
          intro r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
          have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 3)) H).as_sum, eval₂_sum, coeff_sum] at hne1
          obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          rw [eval₂_monomial] at htn
          by_cases htp : t (Sum.inr (Sum.inl p12)) ≠ 0
          · have hpr0 : (t.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p12)) 0 u ^ d) = 0 := by
              rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr htp) (by simp [zero_pow htp])
            rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
          · push Not at htp
            have hpr : (t.prod fun u d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inl p12)) 0 u ^ d) = monomial t 1 := by
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have h2 : u ≠ Sum.inr (Sum.inl p12) := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ htp)
              simp [Function.update_of_ne h2]
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
            split_ifs at htn with hts
            · rw [← hts]; exact (monomial_le_degreeOf _ ht).trans (hH3_noZ r).le
            · exact absurd rfl htn
        exact hkill_g4 _ _ hnoZ_A hnoZ_B hd1
      have hfac2 : pderiv (Sum.inr (Sum.inr 2)) H =
          X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H) := by
        have h := hMA_split (pderiv (Sum.inr (Sum.inr 2)) H) (Sum.inr (Sum.inl p13)) (hpd_MA _ _ hH_MA _)
        rw [hdiv_2, zero_add] at h; exact h
      have hfac3 : pderiv (Sum.inr (Sum.inr 3)) H =
          X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H) := by
        have h := hMA_split (pderiv (Sum.inr (Sum.inr 3)) H) (Sum.inr (Sum.inl p12)) (hpd_MA _ _ hH_MA _)
        rw [hdiv_3, zero_add] at h; exact h
      exact ⟨hH23_zero, fun _ ↦ trivial, hFp12_2, hFp13_3, hd1213, hfac2, hfac3⟩
    -- NOW apply `hQ2_analyze` to:
    -- (1) `H₁ := pderiv (inr (inr 1)) (pderiv (inr (inr 0)) F)` (when `k = 4` or `k = 3`),
    -- (2) `H₀ := eval₂ C (update X (inr (inr 1)) 0) (pderiv (inr (inr 0)) F)` (when `k = 3` or `k = 2`)!
    -- Wait: let's handle `k = 4`, `k = 3`, `k = 2` cleanly!
    have hH1_up0 : upperPoly P₀ (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)) 2 = 0 := by
      have hd := congrArg (pderiv (Sum.inr (starEdge5 2 1))) hQ2_kill0
      have hne : (2 : Fin 5) ≠ 1 := by decide
      have he : starEdge5 2 1 = mkEdge5 2 1 hne := comb_starEdge5_eq_mkEdge5_symm 2 1
      rw [map_zero, he, pderiv_inr_mkEdge5_upperPoly hne, show slot5 2 1 = 1 by decide,
        show slot5 1 2 = 1 by decide] at hd
      exact (mul_eq_zero.mp hd).resolve_right ((zPoly_eq_zero_iff 1 g).not.mpr hg_ne)
    have hH0_up0 : upperPoly P₀ (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv (Sum.inr (Sum.inr 0)) F)) 2 = 0 := by
      rw [← hkill12_up, hQ2_kill0, map_zero]
    -- Helper: `zDeg` of `pderiv (inr (inr 0)) F` is `≤ k - 1`, and of `H₁` is `≤ k - 2`!
    have hlift_z : ∀ (q : Fin 4) (R : MvPolynomial Var14 K) (b : ℕ),
        (∀ m ∈ R.support, zDeg14 m ≤ b) →
        ∀ m ∈ (pderiv (Sum.inr (Sum.inr q)) R).support, zDeg14 m ≤ b - 1 := by
      intro q R b hRb m hm
      have hne1 := mem_support_iff.mp hm; rw [coeff_pderiv] at hne1
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne1)
      have hle := hRb _ hmem
      have hadd : zDeg14 (m + Finsupp.single (Sum.inr (Sum.inr q)) 1) = zDeg14 m + 1 := by
        unfold zDeg14; simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_eq_single q]
        · simp
        · intro x _ hne'
          have : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr x) := fun h ↦ hne' (Sum.inr.inj (Sum.inr.inj h)).symm
          simp [Finsupp.single_eq_of_ne this.symm]
        · intro h; exact absurd (Finset.mem_univ q) h
      omega
    -- Wait: from `hQ2_analyze` on `H`, how do we kill `K₂ := ∂_{p13} ∂_{Z_2} H` and `K₃ := ∂_{p12} ∂_{Z_3} H`?
    -- Case split on `g.degreeOf (Sum.inl p03) ≠ 0` vs `= 0` (where `p03 = (0, 3)` in `Pair4`!)!
    let p03 : Pair4 := ⟨(0, 3), by decide⟩
    let p02 : Pair4 := ⟨(0, 2), by decide⟩
    have hkill_K2K3_of_Q2_eq : ∀ (A0 K2 K3 : MvPolynomial Var14 K),
        (∀ r : Fin 4, A0.degreeOf (Sum.inr (Sum.inr r)) = 0) →
        (∀ r : Fin 4, K2.degreeOf (Sum.inr (Sum.inr r)) = 0) →
        (∀ r : Fin 4, K3.degreeOf (Sum.inr (Sum.inr r)) = 0) →
        eval₂ C (pureUpperMap 2) A0 + eval₂ C (pureUpperMap 2) K2 * zPoly g 3 +
          eval₂ C (pureUpperMap 2) K3 * zPoly g 4 = 0 →
        (g.degreeOf (Sum.inl p03) ≠ 0 → K2 = 0 ∧ K3 = 0) ∧
        (g.degreeOf (Sum.inl p03) = 0 → K2 + K3 = 0) := by
      intro A0 K2 K3 hA0 hK2 hK3 heq
      -- Notice: on `Q_2`, `zPoly g 3` has `dy_{04}` (from `p03`, NOT in `star(2)`, NOT in `zPoly g 4`!),
      -- and `zPoly g 4` has `dy_{03}` (from `p03`, NOT in `star(2)`, NOT in `zPoly g 3`!)!
      have hsub_A0 := subDeg_dyK5Set_pureUpper_eq_zero 2 hA0
      have hsub_K2 := subDeg_dyK5Set_pureUpper_eq_zero 2 hK2
      have hsub_K3 := subDeg_dyK5Set_pureUpper_eq_zero 2 hK3
      refine ⟨fun hp03_ne ↦ ?_, fun hp03_0 ↦ ?_⟩
      · -- `pderiv (inl (upEdge5 3 p03))` kills `pureUpper 2 A0`, `pureUpper 2 K2`, `pureUpper 2 K3`, AND `zPoly g 4`!
        have he3_4 : inStar5 4 (upEdge5 3 p03) = true := by decide
        have he3_2 : inStar5 2 (upEdge5 3 p03) = false := by decide
        have hd3 := congrArg (pderiv (Sum.inl (upEdge5 3 p03))) heq
        simp only [map_zero, map_add, pderiv_inl_pureUpper_eq_zero 2 he3_2, zero_add,
          Derivation.leibniz, smul_eq_mul, pderiv_inl_zPoly_eq_zero he3_4, zero_mul, mul_zero,
          add_zero, pderiv_inl_upEdge5_zPoly] at hd3
        have hg3_ne : zPoly (pderiv (Sum.inl p03) g) 3 ≠ 0 :=
          (zPoly_eq_zero_iff 3 _).not.mpr ((degreeOf_eq_zero_iff_pderiv_eq_zero _ g).not.mp hp03_ne)
        have hK2u := (mul_eq_zero.mp hd3).resolve_right hg3_ne
        have hK2_0 : K2 = 0 := by
          rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hK2, upperPoly_eq_zero_iff_of_noZ P₀ 2 hK2] at hK2u; exact hK2u
        -- Symmetrically `upEdge5 4 p03 = {0, 3}` kills `zPoly g 3`!
        have he4_3 : inStar5 3 (upEdge5 4 p03) = true := by decide
        have he4_2 : inStar5 2 (upEdge5 4 p03) = false := by decide
        have hd4 := congrArg (pderiv (Sum.inl (upEdge5 4 p03))) heq
        simp only [map_zero, map_add, pderiv_inl_pureUpper_eq_zero 2 he4_2, zero_add,
          Derivation.leibniz, smul_eq_mul, pderiv_inl_zPoly_eq_zero he4_3, zero_mul, mul_zero,
          add_zero, pderiv_inl_upEdge5_zPoly] at hd4
        have hg4_ne : zPoly (pderiv (Sum.inl p03) g) 4 ≠ 0 :=
          (zPoly_eq_zero_iff 4 _).not.mpr ((degreeOf_eq_zero_iff_pderiv_eq_zero _ g).not.mp hp03_ne)
        have hK3u := (mul_eq_zero.mp hd4).resolve_right hg4_ne
        have hK3_0 : K3 = 0 := by
          rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hK3, upperPoly_eq_zero_iff_of_noZ P₀ 2 hK3] at hK3u; exact hK3u
        exact ⟨hK2_0, hK3_0⟩
      · -- `g.degreeOf (inl p03) = 0`: then `g` ONLY uses `p01 = (0, 1)` and `p02 = (0, 2)`!
        -- In `K₅ \ {3} = {0, 1, 2, 4}` and `K₅ \ {4} = {0, 1, 2, 3}`, `upEdge5 3 p01 = upEdge5 4 p01 = {0, 1}`
        -- AND `upEdge5 3 p02 = upEdge5 4 p02 = {0, 2}` — SO **`zPoly g 3 = zPoly g 4` LITERALLY!!**
        have hg34 : zPoly g 3 = zPoly g 4 := by
          unfold zPoly
          conv_lhs => rw [g.as_sum, eval₂_sum]
          conv_rhs => rw [g.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl p =>
            have hp_star0 : p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ := by
              have h0 : p.val.1 = 0 ∨ p.val.2 = 0 := by
                by_contra hnot; push Not at hnot
                have hmem_opp : (Sum.inl p : Var10) ∈ oppPairSet 0 := by simp [oppPairSet, hnot]
                have hd0 := (subDeg_eq_zero_iff (oppPairSet 0) g).mp hg_opp0_zero _ hmem_opp
                exact Finsupp.mem_support_iff.mp hu (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hd0.le))
              have hne03 : p ≠ p03 := fun h ↦ by
                subst h; exact Finsupp.mem_support_iff.mp hu (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hp03_0.le))
              exact comb_pair4_star0_no03 p h0 hne03
            congr 1; rcases hp_star0 with rfl | rfl <;> simp [zEvalMap, upEdge5, Fin.succAbove]
          | inr r =>
            exact absurd (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hg_noDz r).le))
              (Finsupp.mem_support_iff.mp hu)
        rw [hg34, add_assoc, ← add_mul, ← eval₂_add] at heq
        have hsum_noZ : ∀ r : Fin 4, (K2 + K3).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, map_add,
            (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2 r),
            (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3 r), add_zero]
        have hsub_sum := subDeg_dyK5Set_pureUpper_eq_zero 2 hsum_noZ
        have hsubg4 : 1 ≤ subDeg (dyK5Set 2) (zPoly g 4) := by
          rw [subDeg_dyK5Set_zPoly 2 4 (by decide) g, show slot5 4 2 = 2 by decide]; exact hg_opp_pos 2 (by decide)
        have hsum0 : eval₂ C (pureUpperMap 2) (K2 + K3) = 0 := by
          by_contra hne
          have hneg : eval₂ C (pureUpperMap 2) (K2 + K3) * zPoly g 4 = -(eval₂ C (pureUpperMap 2) A0) := by linear_combination heq
          have hd1 : 1 ≤ subDeg (dyK5Set 2) (eval₂ C (pureUpperMap 2) (K2 + K3) * zPoly g 4) := by
            rw [subDeg_mul (dyK5Set 2) hne ((zPoly_eq_zero_iff 4 g).not.mpr hg_ne), hsub_sum, zero_add]; exact hsubg4
          have hd0 : subDeg (dyK5Set 2) (-(eval₂ C (pureUpperMap 2) A0)) = 0 := by
            unfold subDeg; rw [map_neg, Polynomial.natDegree_neg]; exact hsub_A0
          rw [hneg] at hd1; omega
        rw [← upperPoly_eq_pureUpper_of_noZ P₀ 2 hsum_noZ, upperPoly_eq_zero_iff_of_noZ P₀ 2 hsum_noZ] at hsum0
        exact hsum0
    -- Helper for the `g.degreeOf (inl p03) = 0` subcase (shared by `k = 3` and `k = 2`):
    -- When `g` only uses `{p01, p02}` and is homogeneous in `dy` of degree `d₀ ≥ 1` with `g(1) = 0`,
    -- we MUST have `d₀ = 1`, `g = C c1 * (X (inl p01) - X (inl p02))` (`c1 ≠ 0`),
    -- `zPoly g 2 - zPoly g 3 = zPoly g 1`, `subDeg (dyK5Set 4) (zPoly g j) = 1` for `j ∈ {0,1,2,3}`,
    -- and `subDeg (dyK5Set 4) (upperPoly P₀ R 4) ≤ b` whenever `zDeg14 ≤ b` on `R.support`!
    have hg_p03_zero_facts (hp03_0 : g.degreeOf (Sum.inl p03) = 0) :
        zPoly g 2 - zPoly g 3 = zPoly g 1 ∧
        (∀ j : Fin 5, j ≠ 4 → subDeg (dyK5Set 4) (zPoly g j) = 1) ∧
        (∀ (b : ℕ) (R : MvPolynomial Var14 K), (∀ m ∈ R.support, zDeg14 m ≤ b) →
          subDeg (dyK5Set 4) (upperPoly P₀ R 4) ≤ b) := by
      let p01 : Pair4 := ⟨(0, 1), by decide⟩
      have hg_dy_eq : ∀ m ∈ g.support, ∑ p : Pair4, m (Sum.inl p) = d₀ := by
        intro m hm; have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
        have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have h1 := hP₀_dy _ hmem; simp at h1; exact h1
      have hg_supp_012 : ∀ m ∈ g.support, ∀ u : Var10, m u ≠ 0 → u = Sum.inl p01 ∨ u = Sum.inl p02 := by
        intro m hm u hu
        cases u with
        | inl p =>
          have h0p : p.val.1 = 0 ∨ p.val.2 = 0 := by
            by_contra hnot; push Not at hnot
            have hd0 := (subDeg_eq_zero_iff (oppPairSet 0) g).mp hg_opp0_zero (Sum.inl p) (by simp [oppPairSet, hnot])
            exact hu (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hd0.le))
          have hne03 : p ≠ p03 := fun h ↦ by
            subst h; exact hu (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hp03_0.le))
          have hp12 : p = p01 ∨ p = p02 := comb_pair4_star0_no03 p h0p hne03
          rcases hp12 with rfl | rfl <;> simp
        | inr r =>
          exact absurd (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hg_noDz r).le)) hu
      have hd0_eq1 : d₀ = 1 := by
        obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hg_ne
        have hsum0 := hg_dy_eq m₀ hm₀
        have hle2 : ∑ p : Pair4, m₀ (Sum.inl p) ≤ 2 := by
          have hsub : ∑ p : Pair4, m₀ (Sum.inl p) = m₀ (Sum.inl p01) + m₀ (Sum.inl p02) := by
            rw [← Finset.sum_subset (show ({p01, p02} : Finset Pair4) ⊆ Finset.univ from Finset.subset_univ _)]
            · rw [Finset.sum_pair (by decide)]
            · intro p _ hp
              by_contra hne
              rcases hg_supp_012 m₀ hm₀ (Sum.inl p) hne with h1 | h2
              · exact hp (by simp [Sum.inl.inj h1])
              · exact hp (by simp [Sum.inl.inj h2])
          have h1 := (monomial_le_degreeOf (Sum.inl p01) hm₀).trans (hg_MA _)
          have h2 := (monomial_le_degreeOf (Sum.inl p02) hm₀).trans (hg_MA _)
          omega
        by_contra hne1
        have hd0_2 : d₀ = 2 := by omega
        -- Every `m ∈ g.support` must be `m12 := single (inl p01) 1 + single (inl p02) 1`!
        let m12 : Var10 →₀ ℕ := Finsupp.single (Sum.inl p01) 1 + Finsupp.single (Sum.inl p02) 1
        have huniq : ∀ m ∈ g.support, m = m12 := by
          intro m hm
          have hsum := hg_dy_eq m hm
          have h1 := (monomial_le_degreeOf (Sum.inl p01) hm).trans (hg_MA _)
          have h2 := (monomial_le_degreeOf (Sum.inl p02) hm).trans (hg_MA _)
          have hsub : ∑ p : Pair4, m (Sum.inl p) = m (Sum.inl p01) + m (Sum.inl p02) := by
            rw [← Finset.sum_subset (show ({p01, p02} : Finset Pair4) ⊆ Finset.univ from Finset.subset_univ _)]
            · rw [Finset.sum_pair (by decide)]
            · intro p _ hp
              by_contra hne
              rcases hg_supp_012 m hm (Sum.inl p) hne with h1' | h2'
              · exact hp (by simp [Sum.inl.inj h1'])
              · exact hp (by simp [Sum.inl.inj h2'])
          ext u
          by_cases hu1 : u = Sum.inl p01
          · subst hu1; simp [m12, Finsupp.single_eq_of_ne (show (Sum.inl p01 : Var10) ≠ Sum.inl p02 by decide)]; omega
          · by_cases hu2 : u = Sum.inl p02
            · subst hu2; simp [m12, Finsupp.single_eq_of_ne (show (Sum.inl p02 : Var10) ≠ Sum.inl p01 by decide)]; omega
            · have hmu0 : m u = 0 := by
                by_contra hne; rcases hg_supp_012 m hm u hne with h | h <;> contradiction
              simp [m12, hmu0, Finsupp.single_eq_of_ne hu1, Finsupp.single_eq_of_ne hu2]
        have hg_eq : g = monomial m12 (g.coeff m12) := by
          conv_lhs => rw [g.as_sum]
          rw [Finset.sum_eq_single m12]
          · intro m hm hne; exact absurd (huniq m hm) hne
          · intro hnot; rw [notMem_support_iff.mp hnot, monomial_zero]
        have hc0 : g.coeff m12 = 0 := by
          have h := hg_c1 (fun _ ↦ 1)
          rw [hg_eq, eval_monomial] at h
          have hpr : (m12.prod fun n e ↦ (match n with | Sum.inl _ => (1 : K) | Sum.inr r => (fun _ : Fin 4 ↦ (1 : K)) r) ^ e) = 1 := by
            rw [Finsupp.prod]; exact Finset.prod_eq_one fun u _ ↦ by cases u <;> simp
          rw [hpr, mul_one] at h; exact h
        rw [hc0, monomial_zero] at hg_eq; exact hg_ne hg_eq
      -- Therefore `g = C c1 * (X (inl p01) - X (inl p02))` with `c1 ≠ 0`!
      set c1 : K := g.coeff (Finsupp.single (Sum.inl p01) 1)
      set c2 : K := g.coeff (Finsupp.single (Sum.inl p02) 1)
      have hg_lin : g = C c1 * X (Sum.inl p01) + C c2 * X (Sum.inl p02) := by
        ext m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X', coeff_X']
        by_cases hm1 : m = Finsupp.single (Sum.inl p01) 1
        · subst hm1
          have hne : Finsupp.single (Sum.inl p02) 1 ≠ (Finsupp.single (Sum.inl p01) 1 : Var10 →₀ ℕ) := by
            intro h; have := congrArg (fun f ↦ f (Sum.inl p02)) h
            simp [Finsupp.single_eq_of_ne (show (Sum.inl p02 : Var10) ≠ Sum.inl p01 by decide)] at this
          simp [hne, c1]
        · by_cases hm2 : m = Finsupp.single (Sum.inl p02) 1
          · subst hm2; simp [Ne.symm hm1, c2]
          · simp only [if_neg (Ne.symm hm1), if_neg (Ne.symm hm2), mul_zero, add_zero]
            by_contra hne
            have hm : m ∈ g.support := mem_support_iff.mpr hne
            have hsum := hg_dy_eq m hm; rw [hd0_eq1] at hsum
            have hsub : ∑ p : Pair4, m (Sum.inl p) = m (Sum.inl p01) + m (Sum.inl p02) := by
              rw [← Finset.sum_subset (show ({p01, p02} : Finset Pair4) ⊆ Finset.univ from Finset.subset_univ _)]
              · rw [Finset.sum_pair (by decide)]
              · intro p _ hp
                by_contra hne'
                rcases hg_supp_012 m hm (Sum.inl p) hne' with h1' | h2'
                · exact hp (by simp [Sum.inl.inj h1'])
                · exact hp (by simp [Sum.inl.inj h2'])
            by_cases h1 : m (Sum.inl p01) = 1
            · apply hm1; ext u
              by_cases hu1 : u = Sum.inl p01
              · subst hu1; simp [h1]
              · by_cases hu2 : u = Sum.inl p02
                · subst hu2; simp [Finsupp.single_eq_of_ne hu1]; omega
                · have hmu0 : m u = 0 := by
                    by_contra hne'; rcases hg_supp_012 m hm u hne' with h | h <;> contradiction
                  simp [hmu0, Finsupp.single_eq_of_ne hu1]
            · apply hm2; ext u
              by_cases hu2 : u = Sum.inl p02
              · subst hu2; simp; omega
              · by_cases hu1 : u = Sum.inl p01
                · subst hu1; simp [Finsupp.single_eq_of_ne hu2]; omega
                · have hmu0 : m u = 0 := by
                    by_contra hne'; rcases hg_supp_012 m hm u hne' with h | h <;> contradiction
                  simp [hmu0, Finsupp.single_eq_of_ne hu2]
      have hc12 : c1 + c2 = 0 := by
        have h := hg_c1 (fun _ ↦ 1); rw [hg_lin] at h; simp at h; exact h
      have hc1_ne : c1 ≠ 0 := by
        intro hc0; have hc20 : c2 = 0 := by linear_combination hc12 - hc0
        rw [hc0, hc20] at hg_lin; simp at hg_lin; exact hg_ne hg_lin
      have hg_eq : g = C c1 * (X (Sum.inl p01) - X (Sum.inl p02)) := by
        have hc2_eq : c2 = -c1 := by linear_combination hc12
        rw [hg_lin, hc2_eq, map_neg]; ring
      have hz_formula : ∀ j : Fin 5, zPoly g j =
          C c1 * (X (Sum.inl (upEdge5 j p01)) - X (Sum.inl (upEdge5 j p02))) := by
        intro j; rw [hg_eq]; unfold zPoly; simp [zEvalMap]
      have hg23_eq : zPoly g 2 - zPoly g 3 = zPoly g 1 := by
        rw [hz_formula 2, hz_formula 3, hz_formula 1]
        have h1 : upEdge5 2 p01 = upEdge5 3 p01 := by decide
        have h2 : upEdge5 2 p02 = upEdge5 1 p02 := by decide
        have h3 : upEdge5 3 p02 = upEdge5 1 p01 := by decide
        rw [h1, h2, h3]; ring
      have hsub_gj : ∀ j : Fin 5, j ≠ 4 → subDeg (dyK5Set 4) (zPoly g j) = 1 := by
        intro j hj4
        rw [hz_formula j]
        have he1 : (Sum.inl (upEdge5 j p01) : Var20) ∈ dyK5Set 4 := by simp [dyK5Set, p01, comb_inStar5_4_upEdge5_p01 j hj4]
        have he2 : (Sum.inl (upEdge5 j p02) : Var20) ∈ dyK5Set 4 := by simp [dyK5Set, p02, comb_inStar5_4_upEdge5_p02 j hj4]
        have hsc : scalePoly (dyK5Set 4) (C c1 * (X (Sum.inl (upEdge5 j p01)) - X (Sum.inl (upEdge5 j p02)))) =
            Polynomial.C (C c1 * (X (Sum.inl (upEdge5 j p01)) - X (Sum.inl (upEdge5 j p02)))) * Polynomial.X := by
          rw [map_mul, map_sub]
          simp only [scalePoly, coe_eval₂Hom, eval₂_C, eval₂_X, he1, he2, ↓reduceIte, map_mul, map_sub,
            Polynomial.C_mul, Polynomial.C_sub, RingHom.comp_apply]
          ring
        unfold subDeg; rw [hsc]
        have hne : C c1 * (X (Sum.inl (upEdge5 j p01)) - X (Sum.inl (upEdge5 j p02)) : MvPolynomial Var20 K) ≠ 0 := by
          rw [← hz_formula j]; exact (zPoly_eq_zero_iff j g).not.mpr hg_ne
        rw [Polynomial.natDegree_C_mul_X _ hne]
      have hsub_up4_le : ∀ (b : ℕ) (R : MvPolynomial Var14 K), (∀ m ∈ R.support, zDeg14 m ≤ b) →
          subDeg (dyK5Set 4) (upperPoly P₀ R 4) ≤ b := by
        intro b R hRb
        unfold subDeg upperPoly
        rw [R.as_sum, eval₂_sum, map_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [eval₂_monomial, map_mul]
        have hC0 : (scalePoly (dyK5Set 4) (C (R.coeff m))).natDegree = 0 := by
          simp [scalePoly, coe_eval₂Hom]
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [hC0, zero_add, Finsupp.prod, map_prod]
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have hterm : ∀ u ∈ m.support, (scalePoly (dyK5Set 4) (upperEvalMap P₀ 4 u ^ m u)).natDegree ≤
            (match u with | Sum.inr (Sum.inr _) => m u | _ => 0) := by
          intro u _
          rw [map_pow]
          refine (Polynomial.natDegree_pow_le).trans ?_
          cases u with
          | inl q =>
            have hnot : (Sum.inl (starEdge5 4 q) : Var20) ∉ dyK5Set 4 := by
              simp [dyK5Set, inStar5_starEdge5]
            have h0 : (scalePoly (dyK5Set 4) (upperEvalMap P₀ 4 (Sum.inl q))).natDegree = 0 := by
              simp [upperEvalMap, scalePoly, coe_eval₂Hom, hnot]
            rw [h0, mul_zero]
          | inr u' =>
            cases u' with
            | inl p =>
              have hnot : (Sum.inr (upEdge5 4 p) : Var20) ∉ dyK5Set 4 := by simp [dyK5Set]
              have h0 : (scalePoly (dyK5Set 4) (upperEvalMap P₀ 4 (Sum.inr (Sum.inl p)))).natDegree = 0 := by
                simp [upperEvalMap, scalePoly, coe_eval₂Hom, hnot]
              rw [h0, mul_zero]
            | inr r =>
              have h4r : (4 : Fin 5).succAbove r ≠ 4 := Fin.succAbove_ne 4 r
              have h1 : (scalePoly (dyK5Set 4) (upperEvalMap P₀ 4 (Sum.inr (Sum.inr r)))).natDegree ≤ 1 := by
                simp only [upperEvalMap, hzPoly_eq ((4 : Fin 5).succAbove r), map_mul]
                refine (Polynomial.natDegree_mul_le).trans ?_
                have hnot : (Sum.inr (starEdge5 ((4 : Fin 5).succAbove r) 1) : Var20) ∉ dyK5Set 4 := by simp [dyK5Set]
                have h0 : (scalePoly (dyK5Set 4) (X (Sum.inr (starEdge5 ((4 : Fin 5).succAbove r) 1)) : MvPolynomial Var20 K)).natDegree = 0 := by
                  simp [scalePoly, coe_eval₂Hom, hnot]
                rw [h0, zero_add]; exact (hsub_gj _ h4r).le
              exact (Nat.mul_le_mul_left _ h1).trans (by simp)
        refine (Finset.sum_le_sum hterm).trans ?_
        have hsum_le : (∑ u ∈ m.support, match u with | Sum.inr (Sum.inr _) => m u | _ => 0) ≤ zDeg14 m := by
          unfold zDeg14
          have hsub : ∑ u ∈ m.support, (match u with | Sum.inr (Sum.inr _) => m u | _ => 0) =
              ∑ u ∈ m.support.filter (fun u ↦ match u with | Sum.inr (Sum.inr _) => true | _ => false), m u := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            cases u with
            | inl _ => simp
            | inr u' => cases u' <;> simp
          rw [hsub]
          rw [← Finset.sum_image (f := fun u : Var14 ↦ m u) (g := fun r : Fin 4 ↦ (Sum.inr (Sum.inr r) : Var14))
            (fun a _ b _ h ↦ Sum.inr.inj (Sum.inr.inj h))]
          refine Finset.sum_le_sum_of_subset ?_
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
          cases u with
          | inl _ => simp at hu
          | inr u' =>
            cases u' with
            | inl _ => simp at hu
            | inr r => exact ⟨r, rfl⟩
        exact hsum_le.trans (hRb m hm)
      exact ⟨hg23_eq, hsub_gj, hsub_up4_le⟩
    -- Helper: if `A + B = 0` and `subDeg (dyK5Set 4) B < subDeg (dyK5Set 4) A` whenever `A ≠ 0`, then `A = 0`.
    have hkill_by_subDeg4 : ∀ (b : ℕ) (A B : MvPolynomial Var20 K),
        A + B = 0 → subDeg (dyK5Set 4) B ≤ b → (A ≠ 0 → b < subDeg (dyK5Set 4) A) → A = 0 := by
      intro b A B hAB hB hA
      by_contra hAne
      have hgt := hA hAne
      have hAeq : A = -B := by linear_combination hAB
      have hsub_eq : subDeg (dyK5Set 4) A = subDeg (dyK5Set 4) B := by
        rw [hAeq]; unfold subDeg; rw [map_neg, Polynomial.natDegree_neg]
      omega
    -- Helper: if `K2.degreeOf v ≤ 1` and `K2 + X v * pderiv v K2 = 0`, then `K2 = 0`.
    have hkill_plus_X_pderiv : ∀ (v : Var14) (R : MvPolynomial Var14 K),
        R.degreeOf v ≤ 1 → R + X v * pderiv v R = 0 → R = 0 := by
      intro v R hRv hsum
      have hd := congrArg (pderiv v) hsum
      simp only [map_zero, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, one_mul, mul_one,
        (degreeOf_le_one_iff_pderiv_sq_eq_zero v R).mp hRv, mul_zero, zero_add] at hd
      have h2R : (2 : MvPolynomial Var14 K) * pderiv v R = 0 := by linear_combination hd
      have h2ne14 : (2 : MvPolynomial Var14 K) ≠ 0 := by norm_num
      have hp0 : pderiv v R = 0 := (mul_eq_zero.mp h2R).resolve_left h2ne14
      rw [hp0, mul_zero, add_zero] at hsum; exact hsum
    -- Helper: splitting off a `zDeg = b` subset from a multiaffine polynomial `R`.
    have hcoeff_single_z : ∀ (r : Fin 4) (R : MvPolynomial Var14 K), R.degreeOf (Sum.inr (Sum.inr r)) ≤ 1 →
        ∀ m : Var14 →₀ ℕ, m (Sum.inr (Sum.inr r)) = 1 →
          (X (Sum.inr (Sum.inr r)) * pderiv (Sum.inr (Sum.inr r)) R).coeff m = R.coeff m := by
      intro r R hR m hm1
      rw [coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr r))), coeff_pderiv]
      have hadd : (m - Finsupp.single (Sum.inr (Sum.inr r)) 1) + Finsupp.single (Sum.inr (Sum.inr r)) 1 = m := by
        ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hu
        · subst hu; omega
        · simp
      have hsub0 : ((m - Finsupp.single (Sum.inr (Sum.inr r)) 1 : Var14 →₀ ℕ)) (Sum.inr (Sum.inr r)) = 0 := by simp [hm1]
      rw [hadd, hsub0]; simp
    -- Now split on `k = 4`, `k = 3`, `k = 2` (since `S ⊆ Fin 4` has `2 ≤ k ≤ 4`!):
    intro S hSc
    have hS_le4 : S.card ≤ 4 := (Finset.card_le_univ S).trans (by simp)
    have hk_le4 : k ≤ 4 := hSc ▸ hS_le4
    by_cases h0 : (0 : Fin 4) ∈ S
    · -- First: `k = 4` (`S = univ`)!
      by_cases hk4 : k = 4
      · subst hk4
        have hH1_z2 : ∀ m ∈ (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).support, zDeg14 m ≤ 2 :=
          hlift_z 1 _ 3 (hlift_z 0 F 4 hlek)
        have hH1_no0 : (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 0)) = 0 := by
          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen, (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero]
        have hH1_no1 : (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 1)) = 0 :=
          (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ hF_MA _))
        have han := (hQ2_analyze _ (hpd_MA _ _ (hpd_MA _ _ hF_MA)) hH1_z2 hH1_no0 hH1_no1 hH1_up0).1
        have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hSc)
        rw [hS_univ]; unfold iterZDeriv; simp only [Finset.mem_univ, ↓reduceIte]
        rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]; exact han
      · -- `k = 3` or `k = 2`:
        have hQ4_02 : pderiv (Sum.inr (upEdge5 4 ⟨(0, 2), by decide⟩)) (upperPoly P₀ F 4) = 0 := by
          have heq : upperPoly P₀ F 4 = upperPoly P₀ F 0 := by rw [hinv 4, hinv 0]
          rw [heq]
          have he : upEdge5 4 ⟨(0, 2), by decide⟩ = mkEdge5 0 2 (by decide) := by decide
          rw [he, pderiv_inr_mkEdge5_upperPoly (by decide : (0 : Fin 5) ≠ 2), show slot5 2 0 = 0 by decide,
            hQZ_off 0 (by decide), show zPoly (0 : MvPolynomial Var10 K) 2 = 0 by simp [zPoly], mul_zero]
        by_cases hk3 : k = 3
        · subst hk3
          -- First kill `S = {0, 2, 3}` using `hQ2_analyze` on `H₀` (`zDeg ≤ 2`)!
          have hH0_MA : ∀ u, (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf u ≤ 1 := by
            intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
            have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 0)) F).as_sum, eval₂_sum, coeff_sum] at hne1
            obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            rw [eval₂_monomial] at htn
            by_cases ht1 : t (Sum.inr (Sum.inr 1)) ≠ 0
            · have hpr0 : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht1) (by simp [zero_pow ht1])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · push Not at ht1
              have hpr : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun v hv ↦ ?_
                simp [Function.update_of_ne (show v ≠ Sum.inr (Sum.inr 1) from fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht1))]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
              split_ifs at htn with hts
              · rw [← hts]; exact (monomial_le_degreeOf u ht).trans (hpd_MA _ _ hF_MA u)
              · exact absurd rfl htn
          have hH0_z2 : ∀ m ∈ (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv (Sum.inr (Sum.inr 0)) F)).support, zDeg14 m ≤ 2 := by
            intro s hs
            have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 0)) F).as_sum, eval₂_sum, coeff_sum] at hne1
            obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            rw [eval₂_monomial] at htn
            by_cases ht1 : t (Sum.inr (Sum.inr 1)) ≠ 0
            · have hpr0 : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht1) (by simp [zero_pow ht1])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · push Not at ht1
              have hpr : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun v hv ↦ ?_
                simp [Function.update_of_ne (show v ≠ Sum.inr (Sum.inr 1) from fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht1))]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
              split_ifs at htn with hts
              · rw [← hts]; exact hlift_z 0 F 3 hlek t ht
              · exact absurd rfl htn
          have hH0_no0 : (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 0)) = 0 := by
            rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 0)) F).as_sum, eval₂_sum, coeff_sum] at hne1
            obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            rw [eval₂_monomial] at htn
            by_cases ht1 : t (Sum.inr (Sum.inr 1)) ≠ 0
            · have hpr0 : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht1) (by simp [zero_pow ht1])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · push Not at ht1
              have hpr : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun v hv ↦ ?_
                simp [Function.update_of_ne (show v ≠ Sum.inr (Sum.inr 1) from fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht1))]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
              split_ifs at htn with hts
              · rw [← hts]; exact (monomial_le_degreeOf _ ht).trans
                  ((degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _))).le
              · exact absurd rfl htn
          have hH0_no1 : (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
            rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            have hne1 := mem_support_iff.mp hs; rw [(pderiv (Sum.inr (Sum.inr 0)) F).as_sum, eval₂_sum, coeff_sum] at hne1
            obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            rw [eval₂_monomial] at htn
            by_cases ht1 : t (Sum.inr (Sum.inr 1)) ≠ 0
            · have hpr0 : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht1) (by simp [zero_pow ht1])
              rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
            · push Not at ht1
              have hpr : (t.prod fun v d ↦ Function.update (X : Var14 → MvPolynomial Var14 K) (Sum.inr (Sum.inr 1)) 0 v ^ d) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun v hv ↦ ?_
                simp [Function.update_of_ne (show v ≠ Sum.inr (Sum.inr 1) from fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ ht1))]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
              split_ifs at htn with hts
              · rw [← hts]; exact Nat.le_of_eq ht1
              · exact absurd rfl htn
          have hF023 : iterZDeriv ({0, 2, 3} : Finset (Fin 4)) F = 0 := by
            have han := (hQ2_analyze _ hH0_MA hH0_z2 hH0_no0 hH0_no1 hH0_up0).1
            have hcomm_up : ∀ (w : Var14) (hw : w ≠ Sum.inr (Sum.inr 1)) (R : MvPolynomial Var14 K),
                pderiv w (eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) R) =
                  eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0) (pderiv w R) := by
              intro w hw R; induction R using MvPolynomial.induction_on with
              | C a => simp
              | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]
              | mul_X a u ih =>
                simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add, eval₂_add, ih]
                by_cases hu1 : u = Sum.inr (Sum.inr 1)
                · subst hu1; simp [pderiv_X, Pi.single_eq_of_ne hw.symm]
                · simp only [Function.update_of_ne hu1, pderiv_X, Pi.single_apply]
                  split_ifs <;> simp
            rw [hcomm_up _ (by decide), hcomm_up _ (by decide)] at han
            have hno1 : (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F))).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
              have hS' : iterZDeriv ({0, 2, 3} : Finset (Fin 4)) F =
                  pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F)) := by
                rw [iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]
              rw [← hS']; exact iterZDeriv_noZ_of_card_eq hlek (by decide) 1
            have hfix : eval₂ C (Function.update X (Sum.inr (Sum.inr 1)) 0)
                (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F))) =
                pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F)) := by
              conv_lhs => rw [(pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F))).as_sum, eval₂_sum]
              conv_rhs => rw [(pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F))).as_sum]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [eval₂_monomial, monomial_eq]; congr 1
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have hne1 : u ≠ Sum.inr (Sum.inr 1) := fun h ↦
                Finsupp.mem_support_iff.mp hu (h ▸ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ ht).trans hno1.le))
              simp [Function.update_of_ne hne1]
            rw [hfix] at han
            have hS' : iterZDeriv ({0, 2, 3} : Finset (Fin 4)) F =
                pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) F)) := by
              rw [iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inr 2))]
            rw [hS']; exact han
          have hH1_z2 : ∀ m ∈ (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).support, zDeg14 m ≤ 2 :=
            fun m hm ↦ (hlift_z 1 _ 2 (hlift_z 0 F 3 hlek) m hm).trans (by omega)
          have hH1_no0 : (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 0)) = 0 := by
            rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen, (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero]
          have hH1_no1 : (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)).degreeOf (Sum.inr (Sum.inr 1)) = 0 :=
            (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ hF_MA _))
          obtain ⟨_, _, hFp12_2, hFp13_3, hQ2_eq, hfac2, hfac3⟩ :=
            hQ2_analyze _ (hpd_MA _ _ (hpd_MA _ _ hF_MA)) hH1_z2 hH1_no0 hH1_no1 hH1_up0
          set H₁ := pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F)
          set K2 := pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H₁)
          set K3 := pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H₁)
          have hA0_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) H₁)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            by_cases hr2 : r = 2
            · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
                pderiv_comm_gen (Sum.inr (Sum.inl p12)) (Sum.inr (Sum.inl p13)), hFp12_2, map_zero]
            · by_cases hr3 : r = 3
              · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                  pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
                  pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)), hFp13_3, map_zero]
              · by_cases hr0 : r = 0
                · subst hr0; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p13)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hH1_no0, map_zero, map_zero]
                · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                  subst hr1; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                    pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p13)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hH1_no1, map_zero, map_zero]
          have hK2_noZ : ∀ r : Fin 4, K2.degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            have hS12 : pderiv (Sum.inr (Sum.inr 2)) H₁ = iterZDeriv ({0, 1, 2} : Finset (Fin 4)) F :=
              (iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) F).symm
            dsimp only [K2]; rw [hS12, degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
              (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek (by decide) r), map_zero]
          have hK3_noZ : ∀ r : Fin 4, K3.degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            have hS13 : pderiv (Sum.inr (Sum.inr 3)) H₁ = iterZDeriv ({0, 1, 3} : Finset (Fin 4)) F :=
              (iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) F).symm
            dsimp only [K3]; rw [hS13, degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
              (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek (by decide) r), map_zero]
          have hK2K3_0 : K2 = 0 ∧ K3 = 0 := by
            by_cases hp03_ne : g.degreeOf (Sum.inl p03) ≠ 0
            · exact (hkill_K2K3_of_Q2_eq _ K2 K3 hA0_noZ hK2_noZ hK3_noZ hQ2_eq).1 hp03_ne
            · push Not at hp03_ne
              have hsum0 := (hkill_K2K3_of_Q2_eq _ K2 K3 hA0_noZ hK2_noZ hK3_noZ hQ2_eq).2 hp03_ne
              obtain ⟨hg23_eq, hsub_gj, hsub_up4_le⟩ := hg_p03_zero_facts hp03_ne
              -- Use `pderiv (inr {0, 2}) (pderiv (inr {1, 2})^2 (upperPoly P₀ F 4) / 2) = 0`!
              have hsq4 := pderiv_inr_sq_upperPoly_eq_zero hP₀_MA hF_MA hinv 4 (upEdge5 4 p12)
              rw [pderiv_inr_upEdge5_sq_upperPoly hP₀_MA hF_MA 4 p12,
                show slot5 ((4 : Fin 5).succAbove p12.val.1) ((4 : Fin 5).succAbove p12.val.2) = 1 by decide,
                show slot5 ((4 : Fin 5).succAbove p12.val.2) ((4 : Fin 5).succAbove p12.val.1) = 1 by decide,
                show (4 : Fin 5).succAbove p12.val.1 = 1 by decide,
                show (4 : Fin 5).succAbove p12.val.2 = 2 by decide] at hsq4
              have h2ne : (2 : MvPolynomial Var20 K) ≠ 0 := by norm_num
              have hsq4' := (mul_eq_zero.mp hsq4).resolve_left h2ne
              have hg_no02 : ∀ j : Fin 5, pderiv (Sum.inr (upEdge5 4 p02)) (zPoly g j) = 0 := by
                intro j; by_cases hin : inStar5 j (upEdge5 4 p02) = false
                · exact pderiv_inr_zPoly_eq_zero hin g
                · have htr : inStar5 j (upEdge5 4 p02) = true := Bool.eq_true_of_not_eq_false hin
                  obtain ⟨q, hq⟩ : ∃ q : Fin 4, upEdge5 4 p02 = starEdge5 j q := comb_exists_q_upEdge5_4_p02 j htr
                  rw [hq, pderiv_inr_starEdge5_zPoly, (degreeOf_eq_zero_iff_pderiv_eq_zero _ g).mp (hg_noDz q)]
                  simp [zPoly]
              have hd02 := congrArg (pderiv (Sum.inr (upEdge5 4 p02))) hsq4'
              simp only [map_zero, map_add, Derivation.leibniz, smul_eq_mul,
                hg_no02 1, hg_no02 2, mul_zero, zero_mul, add_zero, zero_add] at hd02
              have hup_d02 : ∀ R : MvPolynomial Var14 K, pderiv (Sum.inr (upEdge5 4 p02)) (upperPoly P₀ R 4) =
                  upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) R) 4 +
                    upperPoly P₀ (pderiv (Sum.inr (Sum.inr 0)) R) 4 * zPoly g 0 := by
                intro R
                rw [pderiv_inr_upEdge5_upperPoly 4 p02 R,
                  show slot5 ((4 : Fin 5).succAbove p02.val.1) ((4 : Fin 5).succAbove p02.val.2) = 1 by decide,
                  show slot5 ((4 : Fin 5).succAbove p02.val.2) ((4 : Fin 5).succAbove p02.val.1) = 0 by decide,
                  show (4 : Fin 5).succAbove p02.val.1 = 0 by decide,
                  hQZ_off 0 (by decide), show zPoly (0 : MvPolynomial Var10 K) _ = 0 by simp [zPoly],
                  mul_zero, add_zero]
              rw [hup_d02, hup_d02, hup_d02] at hd02
              -- Split each `upperPoly` term into its top `zDeg` piece + low-`zDeg` remainder!
              set p12_1 := pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 1)) F)
              set p12_2 := pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) F)
              set F_12 := pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 2)) F)
              -- Key vanishing identities:
              have hF123 : iterZDeriv ({1, 2, 3} : Finset (Fin 4)) F = 0 := hkill_no0 ({1, 2, 3} : Finset (Fin 4)) (by decide) (by decide)
              have hK2_MA : ∀ u, K2.degreeOf u ≤ 1 := hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA)))
              have hK3_eq : K3 = -K2 := by linear_combination hsum0
              -- 1) `∂_{p02} p12_1 = R1 + X Z_0 * X Z_3 * ∂_{p02} K3` with `zDeg R1 ≤ 1`
              set R1 := pderiv (Sum.inr (Sum.inl p02)) p12_1 -
                X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3
              have hR1_z1 : ∀ m ∈ R1.support, zDeg14 m ≤ 1 := by
                intro m hm; dsimp only [R1] at hm
                have hMA1 : ∀ u, (pderiv (Sum.inr (Sum.inl p02)) p12_1).degreeOf u ≤ 1 :=
                  hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA))
                have hle2 : ∀ s ∈ (pderiv (Sum.inr (Sum.inl p02)) p12_1).support, zDeg14 s ≤ 2 := by
                  intro s hs
                  have hne' := mem_support_iff.mp hs; rw [coeff_pderiv] at hne'
                  have h1' := mem_support_iff.mpr (left_ne_zero_of_mul hne')
                  have hne'' := mem_support_iff.mp h1'; rw [coeff_pderiv] at hne''
                  have h2' := mem_support_iff.mpr (left_ne_zero_of_mul hne'')
                  have hle := hlift_z 1 F 3 hlek _ h2'
                  have hzeq : zDeg14 (s + Finsupp.single (Sum.inr (Sum.inl p02)) 1 + Finsupp.single (Sum.inr (Sum.inl p12)) 1) = zDeg14 s := by
                    unfold zDeg14; simp [Finsupp.single_eq_of_ne]
                  omega
                have hterm_z2 : ∀ s ∈ (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3).support,
                    zDeg14 s ≤ 2 := by
                  intro s hs; have hne' := mem_support_iff.mp hs
                  rw [mul_assoc, coeff_X_mul_ite] at hne'; split_ifs at hne' with h0'
                  · rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                    · have hmem := mem_support_iff.mpr hne'
                      have hnoZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p02)) K3).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
                          (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3_noZ r), map_zero]
                      have h0r : ∀ r : Fin 4, (s - Finsupp.single (Sum.inr (Sum.inr 0)) 1 - Finsupp.single (Sum.inr (Sum.inr 3)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr r)) = 0 :=
                        fun r ↦ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hmem).trans (hnoZ r).le)
                      unfold zDeg14; rw [Fin.sum_univ_four]
                      have h0a := h0r 0; have h1a := h0r 1; have h2a := h0r 2; have h3a := h0r 3
                      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at h0a h1a h2a h3a
                      have hne01 : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 1) := by decide
                      have hne02 : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 2) := by decide
                      have hne03 : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 3) := by decide
                      have hne31 : (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 1) := by decide
                      have hne32 : (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 2) := by decide
                      simp [hne01, hne02, hne03, hne03.symm, hne31, hne32] at h0a h1a h2a h3a; omega
                    · exact absurd rfl hne'
                  · exact absurd rfl hne'
                have hm_le2 : zDeg14 m ≤ 2 := by
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                  · exact hle2 m h
                  · exact hterm_z2 m h
                by_contra hgt; have hm2 : zDeg14 m = 2 := by omega
                -- Show `coeff m R1 = 0`, contradicting `hm`!
                apply mem_support_iff.mp hm
                rw [coeff_sub]
                have hm1_0 : m (Sum.inr (Sum.inr 1)) = 0 := by
                  by_contra hne
                  have h1_zero : (pderiv (Sum.inr (Sum.inl p02)) p12_1).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
                    rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_1]
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                  have h2_zero : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
                    rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
                      pderiv_X, pderiv_X, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide),
                      pderiv_comm_gen, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3_noZ 1), map_zero]
                    simp
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                  · exact hne (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans h1_zero.le))
                  · exact hne (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans h2_zero.le))
                have hm_le1 : ∀ r : Fin 4, m (Sum.inr (Sum.inr r)) ≤ 1 := by
                  intro r
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                  · exact (monomial_le_degreeOf _ h).trans (hMA1 _)
                  · have hMA2 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3).degreeOf (Sum.inr (Sum.inr r)) ≤ 1 := by
                      have hK3d : (pderiv (Sum.inr (Sum.inl p02)) K3).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
                        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3_noZ r), map_zero]
                      refine (degreeOf_mul_le _ _ _).trans ?_
                      rw [hK3d, add_zero]
                      refine (degreeOf_mul_le _ _ _).trans ?_
                      rw [degreeOf_X, degreeOf_X]
                      fin_cases r <;> decide
                    exact (monomial_le_degreeOf _ h).trans hMA2
                have hz4 := hm2; unfold zDeg14 at hz4; rw [Fin.sum_univ_four, hm1_0] at hz4
                have h0_le := hm_le1 0; have h2_le := hm_le1 2; have h3_le := hm_le1 3
                by_cases hm03 : m (Sum.inr (Sum.inr 0)) = 1 ∧ m (Sum.inr (Sum.inr 3)) = 1
                · have hK3_eq' : pderiv (Sum.inr (Sum.inl p02)) K3 =
                      pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) p12_1)) := by
                    dsimp only [K3, H₁, p12_1]
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1))]
                  have hsub1 : (m - Finsupp.single (Sum.inr (Sum.inr 0)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr 3)) = 1 := by
                    simp [hm03.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)]
                  rw [hK3_eq', mul_assoc, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                    hcoeff_single_z 3 _ (hpd_MA _ _ hMA1 _) _ hsub1]
                  conv_lhs =>
                    rw [← hcoeff_single_z 0 _ (hMA1 _) m hm03.1, coeff_X_mul_ite,
                      if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0)))]
                  exact sub_self _
                · -- Otherwise `(m 0, m 2, m 3)` is `(1, 1, 0)` or `(0, 1, 1)`: BOTH terms have `coeff m = 0`!
                  have h2nd_0 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3).coeff m = 0 := by
                    rw [mul_assoc, coeff_X_mul_ite]; split_ifs with h0'
                    · rw [coeff_X_mul_ite]; split_ifs with h3'
                      · exfalso; apply hm03; simp only [Finsupp.tsub_apply, Finsupp.single_apply,
                          show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 0) by decide, ↓reduceIte, Nat.sub_zero] at h3'; omega
                      · rfl
                    · rfl
                  rw [h2nd_0, sub_zero]
                  by_cases hm0 : m (Sum.inr (Sum.inr 0)) = 1
                  · have hm2' : m (Sum.inr (Sum.inr 2)) = 1 := by omega
                    have h0_eq : pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) p12_1)) = 0 := by
                      dsimp only [p12_1]
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1))]
                      exact (congrArg (pderiv (Sum.inr (Sum.inl p02))) hFp12_2).trans (map_zero _)
                    rw [← hcoeff_single_z 0 _ (hMA1 _) m hm0, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                      ← hcoeff_single_z 2 _ (hpd_MA _ _ hMA1 _) _ (by simp [hm2', Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 2) by decide)]),
                      h0_eq, mul_zero]; rfl
                  · have hm2' : m (Sum.inr (Sum.inr 2)) = 1 := by omega
                    have hm3' : m (Sum.inr (Sum.inr 3)) = 1 := by omega
                    have h0_eq : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p02)) p12_1)) = 0 := by
                      dsimp only [p12_1]
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12))]
                      have h123' : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 1)) F)) =
                          iterZDeriv ({1, 2, 3} : Finset (Fin 4)) F :=
                        (iterZDeriv_triple (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide) F).symm
                      rw [h123', hF123, map_zero, map_zero]
                    rw [← hcoeff_single_z 2 _ (hMA1 _) m hm2', coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 2))),
                      ← hcoeff_single_z 3 _ (hpd_MA _ _ hMA1 _) _ (by simp [hm3', Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)]),
                      h0_eq, mul_zero]; rfl
              -- 2) `∂_{Z_0} p12_1 = R2 + X Z_3 * K3` with `zDeg R2 = 0`
              set R2 := pderiv (Sum.inr (Sum.inr 0)) p12_1 - X (Sum.inr (Sum.inr 3)) * K3
              have hR2_z0 : ∀ m ∈ R2.support, zDeg14 m ≤ 0 := by
                intro m hm; dsimp only [R2] at hm; by_contra hgt
                have hne := mem_support_iff.mp hm; apply hne; rw [coeff_sub]
                have hMA2 : ∀ u, (pderiv (Sum.inr (Sum.inr 0)) p12_1).degreeOf u ≤ 1 := hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA))
                have hno0 : (pderiv (Sum.inr (Sum.inr 0)) p12_1).degreeOf (Sum.inr (Sum.inr 0)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_1]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)),
                    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                have hno1 : (pderiv (Sum.inr (Sum.inr 0)) p12_1).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_1]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 0)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                have hno2 : (pderiv (Sum.inr (Sum.inr 0)) p12_1).degreeOf (Sum.inr (Sum.inr 2)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_1]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1))]
                  exact hFp12_2
                have hm_z : m (Sum.inr (Sum.inr 3)) = 1 := by
                  have h0' : m (Sum.inr (Sum.inr 0)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno0.le)
                    · have hne' : (X (Sum.inr (Sum.inr 3)) * K3).coeff m ≠ 0 := mem_support_iff.mp h
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 0)) (mem_support_iff.mpr hne')).trans (hK3_noZ 0).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 0) by decide)] at this; exact this
                      · exact absurd rfl hne'
                  have h1' : m (Sum.inr (Sum.inr 1)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno1.le)
                    · have hne' : (X (Sum.inr (Sum.inr 3)) * K3).coeff m ≠ 0 := mem_support_iff.mp h
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 1)) (mem_support_iff.mpr hne')).trans (hK3_noZ 1).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 1) by decide)] at this; exact this
                      · exact absurd rfl hne'
                  have h2' : m (Sum.inr (Sum.inr 2)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno2.le)
                    · have hne' : (X (Sum.inr (Sum.inr 3)) * K3).coeff m ≠ 0 := mem_support_iff.mp h
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 2)) (mem_support_iff.mpr hne')).trans (hK3_noZ 2).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 2) by decide)] at this; exact this
                      · exact absurd rfl hne'
                  have h3le : m (Sum.inr (Sum.inr 3)) ≤ 1 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact (monomial_le_degreeOf _ h).trans (hMA2 _)
                    · have hne' : (X (Sum.inr (Sum.inr 3)) * K3).coeff m ≠ 0 := mem_support_iff.mp h
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 3)) (mem_support_iff.mpr hne')).trans (hK3_noZ 3).le)
                        simp at this; omega
                      · exact absurd rfl hne'
                  unfold zDeg14 at hgt; rw [Fin.sum_univ_four, h0', h1', h2'] at hgt; omega
                have hK3_eq' : K3 = pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) p12_1) := by
                  dsimp only [K3, H₁, p12_1]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1))]
                rw [hK3_eq', hcoeff_single_z 3 _ (hMA2 _) m hm_z, sub_self]
              -- 3) `∂_{p02} p12_2` has `zDeg ≤ 1`, and `∂_{Z_0} p12_2` has `zDeg = 0`!
              have hp12_2_z1 : ∀ m ∈ (pderiv (Sum.inr (Sum.inl p02)) p12_2).support, zDeg14 m ≤ 1 := by
                intro m hm
                have hMA' : ∀ u, (pderiv (Sum.inr (Sum.inl p02)) p12_2).degreeOf u ≤ 1 :=
                  hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA))
                have hle2 : zDeg14 m ≤ 2 := by
                  have hne' := mem_support_iff.mp hm; rw [coeff_pderiv] at hne'
                  have h1' := mem_support_iff.mpr (left_ne_zero_of_mul hne')
                  have hne'' := mem_support_iff.mp h1'; rw [coeff_pderiv] at hne''
                  have h2' := mem_support_iff.mpr (left_ne_zero_of_mul hne'')
                  have hle := hlift_z 2 F 3 hlek _ h2'
                  have hzeq : zDeg14 (m + Finsupp.single (Sum.inr (Sum.inl p02)) 1 + Finsupp.single (Sum.inr (Sum.inl p12)) 1) = zDeg14 m := by
                    unfold zDeg14; simp [Finsupp.single_eq_of_ne]
                  omega
                have hno2 : (pderiv (Sum.inr (Sum.inl p02)) p12_2).degreeOf (Sum.inr (Sum.inr 2)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_2]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p02)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                have hm2_0 : m (Sum.inr (Sum.inr 2)) = 0 :=
                  Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hno2.le)
                by_contra hgt; have hm2 : zDeg14 m = 2 := by omega
                apply mem_support_iff.mp hm
                have h0_le := (monomial_le_degreeOf (Sum.inr (Sum.inr 0)) hm).trans (hMA' _)
                have h1_le := (monomial_le_degreeOf (Sum.inr (Sum.inr 1)) hm).trans (hMA' _)
                have h3_le := (monomial_le_degreeOf (Sum.inr (Sum.inr 3)) hm).trans (hMA' _)
                unfold zDeg14 at hm2; rw [Fin.sum_univ_four, hm2_0] at hm2
                by_cases h01 : m (Sum.inr (Sum.inr 0)) = 1 ∧ m (Sum.inr (Sum.inr 1)) = 1
                · have h0_eq : pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) p12_2)) = 0 := by
                    dsimp only [p12_2]
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))]
                    exact (congrArg (pderiv (Sum.inr (Sum.inl p02))) hFp12_2).trans (map_zero _)
                  rw [← hcoeff_single_z 0 _ (hMA' _) m h01.1, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                    ← hcoeff_single_z 1 _ (hpd_MA _ _ hMA' _) _ (by simp [h01.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 1) by decide)]),
                    h0_eq, mul_zero]; rfl
                · by_cases h03 : m (Sum.inr (Sum.inr 0)) = 1 ∧ m (Sum.inr (Sum.inr 3)) = 1
                  · have h0_eq : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) p12_2)) = 0 := by
                      dsimp only [p12_2]
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12))]
                      have h023' : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) F)) =
                          iterZDeriv ({0, 2, 3} : Finset (Fin 4)) F := by
                        rw [iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2))]
                      rw [h023', hF023, map_zero, map_zero]
                    rw [← hcoeff_single_z 0 _ (hMA' _) m h03.1, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                      ← hcoeff_single_z 3 _ (hpd_MA _ _ hMA' _) _ (by simp [h03.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)]),
                      h0_eq, mul_zero]; rfl
                  · have h13 : m (Sum.inr (Sum.inr 1)) = 1 ∧ m (Sum.inr (Sum.inr 3)) = 1 := by omega
                    have h0_eq : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inl p02)) p12_2)) = 0 := by
                      dsimp only [p12_2]
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12))]
                      have h123' : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 2)) F)) =
                          iterZDeriv ({1, 2, 3} : Finset (Fin 4)) F := by
                        rw [iterZDeriv_triple (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))]
                      rw [h123', hF123, map_zero, map_zero]
                    rw [← hcoeff_single_z 1 _ (hMA' _) m h13.1, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 1))),
                      ← hcoeff_single_z 3 _ (hpd_MA _ _ hMA' _) _ (by simp [h13.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 1) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)]),
                      h0_eq, mul_zero]; rfl
              have hp12_2_z0 : ∀ m ∈ (pderiv (Sum.inr (Sum.inr 0)) p12_2).support, zDeg14 m ≤ 0 := by
                intro m hm; unfold zDeg14; rw [Fin.sum_univ_four]
                have hno : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inr 0)) p12_2).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
                  intro r; rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [p12_2]
                  fin_cases r
                  · change pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) F))) = 0
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)),
                      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                  · change pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) F))) = 0
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))]
                    exact hFp12_2
                  · change pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) F))) = 0
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inr 0)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                      (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                  · change pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 2)) F))) = 0
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12))]
                    have h023' : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) F)) =
                        iterZDeriv ({0, 2, 3} : Finset (Fin 4)) F := by
                      rw [iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide),
                        pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2))]
                    rw [h023', hF023, map_zero]
                have h0' := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 0)) hm).trans (hno 0).le)
                have h1' := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 1)) hm).trans (hno 1).le)
                have h2' := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 2)) hm).trans (hno 2).le)
                have h3' := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 3)) hm).trans (hno 3).le)
                omega
              -- 4) `∂_{p02} F_12 = R3 + X Z_0 * X p13 * ∂_{p02} K2` with `zDeg R3 = 0`, and `∂_{Z_0} F_12 = X p13 * K2`!
              have hF012_eq : pderiv (Sum.inr (Sum.inr 0)) F_12 = X (Sum.inr (Sum.inl p13)) * K2 := by
                dsimp only [F_12, K2, H₁]
                rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)),
                  pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 2)),
                  pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))]
                exact hfac2
              set R3 := pderiv (Sum.inr (Sum.inl p02)) F_12 -
                X (Sum.inr (Sum.inr 0)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2)
              have hR3_z0 : ∀ m ∈ R3.support, zDeg14 m ≤ 0 := by
                intro m hm; dsimp only [R3] at hm; by_contra hgt; apply mem_support_iff.mp hm; rw [coeff_sub]
                have hMA3 : ∀ u, (pderiv (Sum.inr (Sum.inl p02)) F_12).degreeOf u ≤ 1 := hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA))
                have hno1 : (pderiv (Sum.inr (Sum.inl p02)) F_12).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [F_12]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p02)),
                    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ hF_MA _), map_zero]
                have hno2 : (pderiv (Sum.inr (Sum.inl p02)) F_12).degreeOf (Sum.inr (Sum.inr 2)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [F_12]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p02)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inr 1)),
                    (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, map_zero]
                have hno3 : (pderiv (Sum.inr (Sum.inl p02)) F_12).degreeOf (Sum.inr (Sum.inr 3)) = 0 := by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [F_12]
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02))]
                  have h123' : pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 2)) F)) =
                      iterZDeriv ({1, 2, 3} : Finset (Fin 4)) F := by
                    rw [iterZDeriv_triple (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 2))]
                  rw [h123', hF123, map_zero]
                have hnoT : ∀ r : Fin 4, r ≠ 0 → (X (Sum.inr (Sum.inr 0)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
                  intro r hr0; rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
                  have hrne : (Sum.inr (Sum.inr r) : Var14) ≠ Sum.inr (Sum.inr 0) := fun h ↦ hr0 (Sum.inr.inj (Sum.inr.inj h))
                  simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hrne.symm,
                    pderiv_comm_gen (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl p02)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r)]
                have hm0 : m (Sum.inr (Sum.inr 0)) = 1 := by
                  have h1' : m (Sum.inr (Sum.inr 1)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno1.le)
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans (hnoT 1 (by decide)).le)
                  have h2' : m (Sum.inr (Sum.inr 2)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno2.le)
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans (hnoT 2 (by decide)).le)
                  have h3' : m (Sum.inr (Sum.inr 3)) = 0 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans hno3.le)
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h).trans (hnoT 3 (by decide)).le)
                  have h0le : m (Sum.inr (Sum.inr 0)) ≤ 1 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
                    · exact (monomial_le_degreeOf _ h).trans (hMA3 _)
                    · have hne' : (X (Sum.inr (Sum.inr 0)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2)).coeff m ≠ 0 := mem_support_iff.mp h
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h0'
                      · have hno0T : (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2).degreeOf (Sum.inr (Sum.inr 0)) = 0 := by
                          rw [degreeOf_eq_zero_iff_pderiv_eq_zero, Derivation.leibniz, pderiv_X,
                            Pi.single_eq_of_ne (by decide), pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                            (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ 0)]
                          simp
                        have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 0)) (mem_support_iff.mpr hne')).trans hno0T.le)
                        simp at this; omega
                      · exact absurd rfl hne'
                  unfold zDeg14 at hgt; rw [Fin.sum_univ_four, h1', h2', h3'] at hgt; omega
                have hfac_d02 : X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2 =
                    pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) F_12) := by
                  rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)), hF012_eq,
                    Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
                rw [hfac_d02, hcoeff_single_z 0 _ (hMA3 _) m hm0, sub_self]
              -- Assemble `A + B = 0` with `subDeg (dyK5Set 4) B ≤ 2` and `A = X (inr {1,3}) * pureUpper 4 K2' * g_0 * g_1^2`!
              set K2' := K2 + X (Sum.inr (Sum.inl p02)) * pderiv (Sum.inr (Sum.inl p02)) K2
              have hK2'_noZ : ∀ r : Fin 4, K2'.degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [K2']
                simp [Derivation.leibniz, pderiv_X, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r),
                  pderiv_comm_gen (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl p02))]
              set A_top : MvPolynomial Var20 K :=
                X (Sum.inr (upEdge5 4 p13)) * eval₂ C (pureUpperMap 4) K2' * zPoly g 0 * zPoly g 1 * zPoly g 1
              set B_low : MvPolynomial Var20 K :=
                upperPoly P₀ R1 4 * zPoly g 1 + upperPoly P₀ R2 4 * zPoly g 0 * zPoly g 1 +
                upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) p12_2) 4 * zPoly g 2 +
                upperPoly P₀ (pderiv (Sum.inr (Sum.inr 0)) p12_2) 4 * zPoly g 0 * zPoly g 2 +
                upperPoly P₀ R3 4 * zPoly g 1 * zPoly g 2
              have hAB : A_top + B_low = 0 := by
                have h1 : pderiv (Sum.inr (Sum.inl p02)) p12_1 =
                    R1 + X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * pderiv (Sum.inr (Sum.inl p02)) K3 := by
                  dsimp only [R1]; ring
                have h2 : pderiv (Sum.inr (Sum.inr 0)) p12_1 = R2 + X (Sum.inr (Sum.inr 3)) * K3 := by
                  dsimp only [R2]; ring
                have h3 : pderiv (Sum.inr (Sum.inl p02)) F_12 =
                    R3 + X (Sum.inr (Sum.inr 0)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2) := by
                  dsimp only [R3]; ring
                rw [h1, h2, h3, hF012_eq] at hd02
                have hup_add : ∀ P Q : MvPolynomial Var14 K, upperPoly P₀ (P + Q) 4 = upperPoly P₀ P 4 + upperPoly P₀ Q 4 := by
                  intro P Q; simp [upperPoly, eval₂_add]
                have hup_mul : ∀ P Q : MvPolynomial Var14 K, upperPoly P₀ (P * Q) 4 = upperPoly P₀ P 4 * upperPoly P₀ Q 4 := by
                  intro P Q; simp [upperPoly, eval₂_mul]
                have hup_Z0 : upperPoly P₀ (X (Sum.inr (Sum.inr 0))) 4 = X (Sum.inr (upEdge5 4 p02)) * zPoly g 0 := by
                  simp only [upperPoly, eval₂_X, upperEvalMap, show (4 : Fin 5).succAbove 0 = 0 by decide,
                    hzPoly_eq 0, show starEdge5 0 1 = upEdge5 4 p02 by decide]
                have hup_Z3 : upperPoly P₀ (X (Sum.inr (Sum.inr 3))) 4 = X (Sum.inr (upEdge5 4 p13)) * zPoly g 3 := by
                  simp only [upperPoly, eval₂_X, upperEvalMap, show (4 : Fin 5).succAbove 3 = 3 by decide,
                    hzPoly_eq 3, show starEdge5 3 1 = upEdge5 4 p13 by decide]
                have hup_p13 : upperPoly P₀ (X (Sum.inr (Sum.inl p13))) 4 = X (Sum.inr (upEdge5 4 p13)) := by
                  simp [upperPoly, upperEvalMap]
                have hup_K2 : upperPoly P₀ K2 4 = eval₂ C (pureUpperMap 4) K2 := upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2_noZ
                have hup_dK2 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) K2) 4 =
                    eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2) :=
                  upperPoly_eq_pureUpper_of_noZ P₀ 4 fun r ↦ by
                    rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
                      (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r), map_zero]
                have hup_K3 : upperPoly P₀ K3 4 = -(eval₂ C (pureUpperMap 4) K2) := by
                  rw [hK3_eq]; simp [upperPoly, eval₂_neg, ← upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2_noZ]
                have hup_dK3 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) K3) 4 =
                    -(eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2)) := by
                  rw [hK3_eq, map_neg]; simp [upperPoly, eval₂_neg, ← hup_dK2]
                have hK2'_pure : eval₂ C (pureUpperMap 4) K2' =
                    eval₂ C (pureUpperMap 4) K2 + X (Sum.inr (upEdge5 4 p02)) * eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2) := by
                  dsimp only [K2']; simp [eval₂_add, eval₂_mul, eval₂_X, pureUpperMap]
                have hg_def : pderiv (Sum.inr 1) P₀ = g := rfl
                simp only [hg_def, hg_no02, mul_zero, zero_mul, zero_add, add_zero, hup_add, hup_mul, hup_Z0, hup_Z3, hup_p13, hup_K2, hup_dK2, hup_K3, hup_dK3] at hd02
                dsimp only [A_top, B_low]; rw [hK2'_pure]
                linear_combination hd02 + (X (Sum.inr (upEdge5 4 p13)) * eval₂ C (pureUpperMap 4) K2 * zPoly g 0 * zPoly g 1 +
                  X (Sum.inr (upEdge5 4 p13)) * X (Sum.inr (upEdge5 4 p02)) * eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2) * zPoly g 0 * zPoly g 1) * (-hg23_eq)
              have hsub_add_le : ∀ P Q : MvPolynomial Var20 K, subDeg (dyK5Set 4) (P + Q) ≤ max (subDeg (dyK5Set 4) P) (subDeg (dyK5Set 4) Q) := by
                intro P Q; unfold subDeg; rw [map_add]; exact Polynomial.natDegree_add_le _ _
              have hsub_mul_le : ∀ P Q : MvPolynomial Var20 K, subDeg (dyK5Set 4) (P * Q) ≤ subDeg (dyK5Set 4) P + subDeg (dyK5Set 4) Q := by
                intro P Q; unfold subDeg; rw [map_mul]; exact Polynomial.natDegree_mul_le
              have hB_le2 : subDeg (dyK5Set 4) B_low ≤ 2 := by
                have ht1 : subDeg (dyK5Set 4) (upperPoly P₀ R1 4 * zPoly g 1) ≤ 2 :=
                  (hsub_mul_le _ _).trans (by have := hsub_up4_le 1 R1 hR1_z1; have := hsub_gj 1 (by decide); omega)
                have ht2 : subDeg (dyK5Set 4) (upperPoly P₀ R2 4 * zPoly g 0 * zPoly g 1) ≤ 2 :=
                  (hsub_mul_le _ _).trans ((Nat.add_le_add_right (hsub_mul_le _ _) _).trans
                    (by have := hsub_up4_le 0 R2 hR2_z0; have := hsub_gj 0 (by decide); have := hsub_gj 1 (by decide); omega))
                have ht3 : subDeg (dyK5Set 4) (upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) p12_2) 4 * zPoly g 2) ≤ 2 :=
                  (hsub_mul_le _ _).trans (by have := hsub_up4_le 1 _ hp12_2_z1; have := hsub_gj 2 (by decide); omega)
                have ht4 : subDeg (dyK5Set 4) (upperPoly P₀ (pderiv (Sum.inr (Sum.inr 0)) p12_2) 4 * zPoly g 0 * zPoly g 2) ≤ 2 :=
                  (hsub_mul_le _ _).trans ((Nat.add_le_add_right (hsub_mul_le _ _) _).trans
                    (by have := hsub_up4_le 0 _ hp12_2_z0; have := hsub_gj 0 (by decide); have := hsub_gj 2 (by decide); omega))
                have ht5 : subDeg (dyK5Set 4) (upperPoly P₀ R3 4 * zPoly g 1 * zPoly g 2) ≤ 2 :=
                  (hsub_mul_le _ _).trans ((Nat.add_le_add_right (hsub_mul_le _ _) _).trans
                    (by have := hsub_up4_le 0 R3 hR3_z0; have := hsub_gj 1 (by decide); have := hsub_gj 2 (by decide); omega))
                dsimp only [B_low]
                exact (hsub_add_le _ _).trans (max_le ((hsub_add_le _ _).trans (max_le
                  ((hsub_add_le _ _).trans (max_le ((hsub_add_le _ _).trans (max_le ht1 ht2)) ht3)) ht4)) ht5)
              have hA0 : A_top = 0 := by
                refine hkill_by_subDeg4 2 A_top B_low hAB hB_le2 fun hAne ↦ ?_
                have hXne : (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hg0ne : zPoly g 0 ≠ 0 := (zPoly_eq_zero_iff 0 g).not.mpr hg_ne
                have hg1ne : zPoly g 1 ≠ 0 := (zPoly_eq_zero_iff 1 g).not.mpr hg_ne
                have hKne : eval₂ C (pureUpperMap 4) K2' ≠ 0 := fun h ↦ hAne (by simp [A_top, h])
                have hsubX : subDeg (dyK5Set 4) (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) = 0 := by
                  have hnot : (Sum.inr (upEdge5 4 p13) : Var20) ∉ dyK5Set 4 := by simp [dyK5Set]
                  unfold subDeg; simp [scalePoly, coe_eval₂Hom, hnot]
                dsimp only [A_top]
                rw [subDeg_mul (dyK5Set 4) (mul_ne_zero (mul_ne_zero (mul_ne_zero hXne hKne) hg0ne) hg1ne) hg1ne,
                  subDeg_mul (dyK5Set 4) (mul_ne_zero (mul_ne_zero hXne hKne) hg0ne) hg1ne,
                  subDeg_mul (dyK5Set 4) (mul_ne_zero hXne hKne) hg0ne,
                  subDeg_mul (dyK5Set 4) hXne hKne, hsubX, subDeg_dyK5Set_pureUpper_eq_zero 4 hK2'_noZ,
                  hsub_gj 0 (by decide), hsub_gj 1 (by decide)]
                omega
              have hK2'_up0 : eval₂ C (pureUpperMap 4) K2' = 0 := by
                have hXne : (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hg0ne : zPoly g 0 ≠ 0 := (zPoly_eq_zero_iff 0 g).not.mpr hg_ne
                have hg1ne : zPoly g 1 ≠ 0 := (zPoly_eq_zero_iff 1 g).not.mpr hg_ne
                dsimp only [A_top] at hA0
                have h1 := (mul_eq_zero.mp hA0).resolve_right hg1ne
                have h2 := (mul_eq_zero.mp h1).resolve_right hg1ne
                have h3 := (mul_eq_zero.mp h2).resolve_right hg0ne
                exact (mul_eq_zero.mp h3).resolve_left hXne
              have hK2'_0 : K2' = 0 := by
                rw [← upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2'_noZ, upperPoly_eq_zero_iff_of_noZ P₀ 4 hK2'_noZ] at hK2'_up0
                exact hK2'_up0
              have hK2_0 : K2 = 0 := hkill_plus_X_pderiv (Sum.inr (Sum.inl p02)) K2 (hK2_MA _) hK2'_0
              have hK3_0 : K3 = 0 := by linear_combination hsum0 - hK2_0
              exact ⟨hK2_0, hK3_0⟩
          have hS012 : iterZDeriv ({0, 1, 2} : Finset (Fin 4)) F = 0 := by
            have h1 : iterZDeriv ({0, 1, 2} : Finset (Fin 4)) F = pderiv (Sum.inr (Sum.inr 2)) H₁ :=
              iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) F
            rw [h1, hfac2, hK2K3_0.1, mul_zero]
          have hS013 : iterZDeriv ({0, 1, 3} : Finset (Fin 4)) F = 0 := by
            have h1 : iterZDeriv ({0, 1, 3} : Finset (Fin 4)) F = pderiv (Sum.inr (Sum.inr 3)) H₁ :=
              iterZDeriv_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) F
            rw [h1, hfac3, hK2K3_0.2, mul_zero]
          have hcases : S = ({0, 1, 2} : Finset (Fin 4)) ∨ S = ({0, 1, 3} : Finset (Fin 4)) ∨ S = ({0, 2, 3} : Finset (Fin 4)) := by
            have hex_miss : ∃ q : Fin 4, q ∉ S := by
              by_contra hall; push Not at hall
              have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
              rw [this] at hSc; simp at hSc
            obtain ⟨q, hq⟩ := hex_miss
            have hSeq : S = Finset.univ.erase q := by
              refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hq (h ▸ hx), Finset.mem_univ x⟩) ?_
              rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin, hSc]
            fin_cases q
            · exact absurd h0 hq
            · right; right; rw [hSeq]; decide
            · right; left; rw [hSeq]; decide
            · left; rw [hSeq]; decide
          rcases hcases with rfl | rfl | rfl
          · exact hS012
          · exact hS013
          · exact hF023
        · -- `k = 2`!
          have hk2 : k = 2 := by omega
          subst hk2
          have hH_no0 : (pderiv (Sum.inr (Sum.inr 0)) F).degreeOf (Sum.inr (Sum.inr 0)) = 0 :=
            (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _))
          have hH_no1 : (pderiv (Sum.inr (Sum.inr 0)) F).degreeOf (Sum.inr (Sum.inr 1)) = 0 := by
            rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
            have h01 : pderiv (Sum.inr (Sum.inr 1)) (pderiv (Sum.inr (Sum.inr 0)) F) = iterZDeriv ({0, 1} : Finset (Fin 4)) F :=
              (iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 1) F).symm
            rw [h01]; exact hkill_01 rfl
          have hH_z2 : ∀ m ∈ (pderiv (Sum.inr (Sum.inr 0)) F).support, zDeg14 m ≤ 2 :=
            fun m hm ↦ (hlift_z 0 F 2 hlek m hm).trans (by omega)
          obtain ⟨_, _, hFp12_2, hFp13_3, hQ2_eq, hfac2, hfac3⟩ :=
            hQ2_analyze _ (hpd_MA _ _ hF_MA) hH_z2 hH_no0 hH_no1 hQ2_kill0
          set H₀ := pderiv (Sum.inr (Sum.inr 0)) F
          set K2 := pderiv (Sum.inr (Sum.inl p13)) (pderiv (Sum.inr (Sum.inr 2)) H₀)
          set K3 := pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inr 3)) H₀)
          have hA0_noZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p12)) (pderiv (Sum.inr (Sum.inl p13)) H₀)).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            by_cases hr2 : r = 2
            · subst hr2; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p12)),
                pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p13)),
                pderiv_comm_gen (Sum.inr (Sum.inl p12)) (Sum.inr (Sum.inl p13)), hFp12_2, map_zero]
            · by_cases hr3 : r = 3
              · subst hr3; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                  pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p12)),
                  pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p13)), hFp13_3, map_zero]
              · by_cases hr0 : r = 0
                · subst hr0; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p13)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hH_no0, map_zero, map_zero]
                · have hr1 : r = 1 := by fin_cases r <;> first | rfl | exact absurd rfl hr0 | exact absurd rfl hr2 | exact absurd rfl hr3
                  subst hr1; rw [degreeOf_eq_zero_iff_pderiv_eq_zero,
                    pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p12)),
                    pderiv_comm_gen (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl p13)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hH_no1, map_zero, map_zero]
          have hK2_noZ : ∀ r : Fin 4, K2.degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            have hS02 : pderiv (Sum.inr (Sum.inr 2)) H₀ = iterZDeriv ({0, 2} : Finset (Fin 4)) F :=
              (iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 2) F).symm
            dsimp only [K2]; rw [hS02, degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
              (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek (by decide) r), map_zero]
          have hK3_noZ : ∀ r : Fin 4, K3.degreeOf (Sum.inr (Sum.inr r)) = 0 := by
            intro r
            have hS03 : pderiv (Sum.inr (Sum.inr 3)) H₀ = iterZDeriv ({0, 3} : Finset (Fin 4)) F :=
              (iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 3) F).symm
            dsimp only [K3]; rw [hS03, degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
              (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek (by decide) r), map_zero]
          have hK2K3_0 : K2 = 0 ∧ K3 = 0 := by
            by_cases hp03_ne : g.degreeOf (Sum.inl p03) ≠ 0
            · exact (hkill_K2K3_of_Q2_eq _ K2 K3 hA0_noZ hK2_noZ hK3_noZ hQ2_eq).1 hp03_ne
            · push Not at hp03_ne
              have hsum0 := (hkill_K2K3_of_Q2_eq _ K2 K3 hA0_noZ hK2_noZ hK3_noZ hQ2_eq).2 hp03_ne
              obtain ⟨hg23_eq, hsub_gj, hsub_up4_le⟩ := hg_p03_zero_facts hp03_ne
              -- Use `hQ4_02 : pderiv (inr (upEdge5 4 p02)) (upperPoly P₀ F 4) = 0` directly!
              have hQ4_eq : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) F) 4 + upperPoly P₀ H₀ 4 * zPoly g 0 = 0 := by
                have h := hQ4_02
                rw [pderiv_inr_upEdge5_upperPoly 4 p02 F,
                  show slot5 ((4 : Fin 5).succAbove p02.val.1) ((4 : Fin 5).succAbove p02.val.2) = 1 by decide,
                  show slot5 ((4 : Fin 5).succAbove p02.val.2) ((4 : Fin 5).succAbove p02.val.1) = 0 by decide,
                  show (4 : Fin 5).succAbove p02.val.1 = 0 by decide,
                  hQZ_off 0 (by decide), show zPoly (0 : MvPolynomial Var10 K) _ = 0 by simp [zPoly],
                  mul_zero, add_zero] at h
                exact h
              have hK2_MA : ∀ u, K2.degreeOf u ≤ 1 := hpd_MA _ _ (hpd_MA _ _ (hpd_MA _ _ hF_MA))
              have hK3_eq : K3 = -K2 := by linear_combination hsum0
              -- Split `∂_{p02} F` and `H₀` into their top `zDeg` parts + low-`zDeg` remainders!
              set R_A := pderiv (Sum.inr (Sum.inl p02)) F -
                X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2) -
                X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3)
              set R_B := H₀ - X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * K2) -
                X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * K3)
              have hRA_z1 : ∀ m ∈ R_A.support, zDeg14 m ≤ 1 := by
                intro m hm; dsimp only [R_A] at hm
                have hMA' : ∀ u, (pderiv (Sum.inr (Sum.inl p02)) F).degreeOf u ≤ 1 := hpd_MA _ _ hF_MA
                have hnoZ_T2 : ∀ r : Fin 4, (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; simp [Derivation.leibniz, pderiv_X,
                    pderiv_comm_gen (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl p02)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r)]
                have hnoZ_T3 : ∀ r : Fin 4, (X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; simp [Derivation.leibniz, pderiv_X,
                    pderiv_comm_gen (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl p02)),
                    (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3_noZ r)]
                have hterm_le2 : ∀ (q : Fin 4) (hq : q ≠ 0) (T : MvPolynomial Var14 K),
                    (∀ r : Fin 4, T.degreeOf (Sum.inr (Sum.inr r)) = 0) →
                    ∀ s ∈ (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr q)) * T).support,
                      zDeg14 s = 2 ∧ s (Sum.inr (Sum.inr 0)) = 1 ∧ s (Sum.inr (Sum.inr q)) = 1 := by
                  intro q hq T hT s hs
                  have hne' := mem_support_iff.mp hs; rw [mul_assoc, coeff_X_mul_ite] at hne'
                  split_ifs at hne' with h0'
                  · rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with hq'
                    · have hmem := mem_support_iff.mpr hne'
                      have h0r : ∀ r : Fin 4, (s - Finsupp.single (Sum.inr (Sum.inr 0)) 1 - Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr r)) = 0 :=
                        fun r ↦ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hmem).trans (hT r).le)
                      have hne0q : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr q) := fun h ↦ hq (Sum.inr.inj (Sum.inr.inj h)).symm
                      have h0a := h0r 0; have hqa := h0r q
                      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne0q,
                        Finsupp.single_eq_of_ne hne0q.symm, Nat.sub_zero] at h0a hqa
                      have hs0 : s (Sum.inr (Sum.inr 0)) = 1 := by omega
                      have hsq : s (Sum.inr (Sum.inr q)) = 1 := by
                        simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne0q, Nat.sub_zero] at hq'; omega
                      have hother : ∀ r : Fin 4, r ≠ 0 → r ≠ q → s (Sum.inr (Sum.inr r)) = 0 := by
                        intro r hr0 hrq
                        have hr := h0r r
                        have hne1 : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr r) := fun h ↦ hr0 (Sum.inr.inj (Sum.inr.inj h)).symm
                        have hne2 : (Sum.inr (Sum.inr q) : Var14) ≠ Sum.inr (Sum.inr r) := fun h ↦ hrq (Sum.inr.inj (Sum.inr.inj h)).symm
                        simp [Finsupp.tsub_apply, Finsupp.single_apply, hr0.symm, hrq.symm] at hr; exact hr
                      refine ⟨?_, hs0, hsq⟩
                      unfold zDeg14; rw [← Finset.sum_subset (show ({0, q} : Finset (Fin 4)) ⊆ Finset.univ from Finset.subset_univ _)]
                      · rw [Finset.sum_pair hq.symm, hs0, hsq]
                      · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                        exact hother r hr.1 hr.2
                    · exact absurd rfl hne'
                  · exact absurd rfl hne'
                have hm_le2 : zDeg14 m ≤ 2 := by
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h3
                  · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h0 | h2
                    · have hne' : (pderiv (Sum.inr (Sum.inl p02)) F).coeff m ≠ 0 := mem_support_iff.mp h0
                      rw [coeff_pderiv] at hne'
                      have hle := hlek _ (mem_support_iff.mpr (left_ne_zero_of_mul hne'))
                      have hzeq : zDeg14 (m + Finsupp.single (Sum.inr (Sum.inl p02)) 1) = zDeg14 m := by
                        unfold zDeg14; simp [Finsupp.single_eq_of_ne]
                      omega
                    · exact (hterm_le2 2 (by decide) _ hnoZ_T2 m h2).1.le
                  · exact (hterm_le2 3 (by decide) _ hnoZ_T3 m h3).1.le
                by_contra hgt; have hm2 : zDeg14 m = 2 := by omega
                apply mem_support_iff.mp hm; rw [coeff_sub, coeff_sub]
                have hle1 : ∀ r : Fin 4, m (Sum.inr (Sum.inr r)) ≤ 1 := by
                  intro r
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h3
                  · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h0 | h2
                    · exact (monomial_le_degreeOf _ h0).trans (hMA' _)
                    · have h := hterm_le2 2 (by decide) _ hnoZ_T2 m h2
                      have hz := h.1; have h0s := h.2.1; have h2s := h.2.2
                      unfold zDeg14 at hz; rw [Fin.sum_univ_four] at hz; fin_cases r <;> dsimp <;> omega
                  · have h := hterm_le2 3 (by decide) _ hnoZ_T3 m h3
                    have hz := h.1; have h0s := h.2.1; have h3s := h.2.2
                    unfold zDeg14 at hz; rw [Fin.sum_univ_four] at hz; fin_cases r <;> dsimp <;> omega
                by_cases h02 : m (Sum.inr (Sum.inr 0)) = 1 ∧ m (Sum.inr (Sum.inr 2)) = 1
                · have hm3 : m (Sum.inr (Sum.inr 3)) = 0 := by unfold zDeg14 at hm2; rw [Fin.sum_univ_four] at hm2; omega
                  have h3_0 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3)).coeff m = 0 := by
                    by_contra hne; have := (hterm_le2 3 (by decide) _ hnoZ_T3 m (mem_support_iff.mpr hne)).2.2; omega
                  have h2_eq : X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2 =
                      pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) F)) := by
                    rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                      pderiv_comm_gen (Sum.inr (Sum.inr 2)) (Sum.inr (Sum.inl p02))]
                    change _ = pderiv (Sum.inr (Sum.inl p02)) (pderiv (Sum.inr (Sum.inr 2)) H₀)
                    rw [hfac2, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
                  rw [h3_0, sub_zero, h2_eq, mul_assoc, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                    hcoeff_single_z 2 _ (hpd_MA _ _ hMA' _) _ (by simp [h02.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 2) by decide)])]
                  conv_lhs =>
                    rw [← hcoeff_single_z 0 _ (hMA' _) m h02.1, coeff_X_mul_ite,
                      if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0)))]
                  exact sub_self _
                · by_cases h03 : m (Sum.inr (Sum.inr 0)) = 1 ∧ m (Sum.inr (Sum.inr 3)) = 1
                  · have hm2' : m (Sum.inr (Sum.inr 2)) = 0 := by unfold zDeg14 at hm2; rw [Fin.sum_univ_four] at hm2; omega
                    have h2_0 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2)).coeff m = 0 := by
                      by_contra hne; have := (hterm_le2 2 (by decide) _ hnoZ_T2 m (mem_support_iff.mpr hne)).2.2; omega
                    have h3_eq : X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3 =
                        pderiv (Sum.inr (Sum.inr 3)) (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inl p02)) F)) := by
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr 3)) (Sum.inr (Sum.inl p02))]
                      change _ = pderiv (Sum.inr (Sum.inl p02)) (pderiv (Sum.inr (Sum.inr 3)) H₀)
                      rw [hfac3, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne (by decide), smul_zero, add_zero]
                    rw [h2_0, sub_zero, h3_eq, mul_assoc, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0))),
                      hcoeff_single_z 3 _ (hpd_MA _ _ hMA' _) _ (by simp [h03.2, Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)])]
                    conv_lhs =>
                      rw [← hcoeff_single_z 0 _ (hMA' _) m h03.1, coeff_X_mul_ite,
                        if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr 0)))]
                    exact sub_self _
                  · -- Any other 2-subset (`{0,1}`, `{1,2}`, `{1,3}`, `{2,3}`) has `iterZDeriv = 0`!
                    have h2_0 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2)).coeff m = 0 := by
                      by_contra hne; exact h02 (hterm_le2 2 (by decide) _ hnoZ_T2 m (mem_support_iff.mpr hne)).2
                    have h3_0 : (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3)).coeff m = 0 := by
                      by_contra hne; exact h03 (hterm_le2 3 (by decide) _ hnoZ_T3 m (mem_support_iff.mpr hne)).2
                    rw [h2_0, h3_0, sub_zero, sub_zero]
                    obtain ⟨a, b, hab, ha1, hb1⟩ : ∃ a b : Fin 4, a ≠ b ∧ m (Sum.inr (Sum.inr a)) = 1 ∧ m (Sum.inr (Sum.inr b)) = 1 := by
                      have h0l := hle1 0; have h1l := hle1 1; have h2l := hle1 2; have h3l := hle1 3
                      unfold zDeg14 at hm2; rw [Fin.sum_univ_four] at hm2
                      by_cases h0' : m (Sum.inr (Sum.inr 0)) = 1
                      · exact ⟨0, 1, by decide, h0', by omega⟩
                      · by_cases h1' : m (Sum.inr (Sum.inr 1)) = 1
                        · by_cases h2' : m (Sum.inr (Sum.inr 2)) = 1
                          · exact ⟨1, 2, by decide, h1', h2'⟩
                          · exact ⟨1, 3, by decide, h1', by omega⟩
                        · exact ⟨2, 3, by decide, by omega, by omega⟩
                    have hSab0 : iterZDeriv ({a, b} : Finset (Fin 4)) F = 0 := by
                      by_cases ha0 : a = 0 ∨ b = 0
                      · have h01 : ({a, b} : Finset (Fin 4)) = {0, 1} := by
                          rcases ha0 with rfl | rfl
                          · fin_cases b
                            · exact absurd rfl hab
                            · rfl
                            · exact absurd ⟨ha1, hb1⟩ h02
                            · exact absurd ⟨ha1, hb1⟩ h03
                          · fin_cases a
                            · exact absurd rfl hab
                            · decide
                            · exact absurd ⟨hb1, ha1⟩ h02
                            · exact absurd ⟨hb1, ha1⟩ h03
                        rw [h01]; exact hkill_01 rfl
                      · push Not at ha0
                        exact hkill_no0 {a, b} (Finset.card_pair hab) (by simp [ha0.1.symm, ha0.2.symm])
                    have hpd_ab0 : pderiv (Sum.inr (Sum.inr b)) (pderiv (Sum.inr (Sum.inr a)) (pderiv (Sum.inr (Sum.inl p02)) F)) = 0 := by
                      rw [pderiv_comm_gen (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl p02)),
                        pderiv_comm_gen (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl p02))]
                      have hab' : pderiv (Sum.inr (Sum.inr b)) (pderiv (Sum.inr (Sum.inr a)) F) = iterZDeriv ({a, b} : Finset (Fin 4)) F :=
                        (iterZDeriv_pair hab F).symm
                      rw [hab', hSab0, map_zero]
                    rw [← hcoeff_single_z a _ (hMA' _) m ha1, coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr a))),
                      ← hcoeff_single_z b _ (hpd_MA _ _ hMA' _) _ (by
                        have hne : (Sum.inr (Sum.inr a) : Var14) ≠ Sum.inr (Sum.inr b) := fun h ↦ hab (Sum.inr.inj (Sum.inr.inj h))
                        simp [hb1, Finsupp.single_eq_of_ne hne.symm]),
                      hpd_ab0, mul_zero]; rfl
              have hRB_z0 : ∀ m ∈ R_B.support, zDeg14 m ≤ 0 := by
                intro m hm; dsimp only [R_B] at hm; by_contra hgt; apply mem_support_iff.mp hm; rw [coeff_sub, coeff_sub]
                have hno2T : ∀ r : Fin 4, (X (Sum.inr (Sum.inl p13)) * K2).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; simp [Derivation.leibniz, pderiv_X, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r)]
                have hno3T : ∀ r : Fin 4, (X (Sum.inr (Sum.inl p12)) * K3).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                  rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; simp [Derivation.leibniz, pderiv_X, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK3_noZ r)]
                have hH0_z1 : ∀ s ∈ H₀.support, zDeg14 s ≤ 1 := hlift_z 0 F 2 hlek
                have hm0 : m (Sum.inr (Sum.inr 0)) = 0 := by
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h3
                  · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h0 | h2
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h0).trans hH_no0.le)
                    · have hne' : (X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * K2)).coeff m ≠ 0 := mem_support_iff.mp h2
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h2'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 0)) (mem_support_iff.mpr hne')).trans (hno2T 0).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inr 0) by decide)] at this; exact this
                      · exact absurd rfl hne'
                  · have hne' : (X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * K3)).coeff m ≠ 0 := mem_support_iff.mp h3
                    rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                    · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 0)) (mem_support_iff.mpr hne')).trans (hno3T 0).le)
                      simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 0) by decide)] at this; exact this
                    · exact absurd rfl hne'
                have hm1 : m (Sum.inr (Sum.inr 1)) = 0 := by
                  rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h3
                  · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h0 | h2
                    · exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ h0).trans hH_no1.le)
                    · have hne' : (X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * K2)).coeff m ≠ 0 := mem_support_iff.mp h2
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h2'
                      · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 1)) (mem_support_iff.mpr hne')).trans (hno2T 1).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inr 1) by decide)] at this; exact this
                      · exact absurd rfl hne'
                  · have hne' : (X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * K3)).coeff m ≠ 0 := mem_support_iff.mp h3
                    rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                    · have := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 1)) (mem_support_iff.mpr hne')).trans (hno3T 1).le)
                      simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 1) by decide)] at this; exact this
                    · exact absurd rfl hne'
                have hm_z1 : zDeg14 m = 1 := by
                  have hle1 : zDeg14 m ≤ 1 := by
                    rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h3
                    · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h0 | h2
                      · exact hH0_z1 m h0
                      · have hne' : (X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * K2)).coeff m ≠ 0 := mem_support_iff.mp h2
                        rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h2'
                        · have h20 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 2)) (mem_support_iff.mpr hne')).trans (hno2T 2).le)
                          have h30 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 3)) (mem_support_iff.mpr hne')).trans (hno2T 3).le)
                          simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inr 3) by decide)] at h20 h30
                          unfold zDeg14; rw [Fin.sum_univ_four, hm0, hm1]; omega
                        · exact absurd rfl hne'
                    · have hne' : (X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * K3)).coeff m ≠ 0 := mem_support_iff.mp h3
                      rw [coeff_X_mul_ite] at hne'; split_ifs at hne' with h3'
                      · have h20 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 2)) (mem_support_iff.mpr hne')).trans (hno3T 2).le)
                        have h30 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr (Sum.inr 3)) (mem_support_iff.mpr hne')).trans (hno3T 3).le)
                        simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr 3) : Var14) ≠ Sum.inr (Sum.inr 2) by decide)] at h20 h30
                        unfold zDeg14; rw [Fin.sum_univ_four, hm0, hm1]; omega
                      · exact absurd rfl hne'
                  omega
                unfold zDeg14 at hm_z1; rw [Fin.sum_univ_four, hm0, hm1] at hm_z1
                by_cases hm2 : m (Sum.inr (Sum.inr 2)) = 1
                · have hm3 : m (Sum.inr (Sum.inr 3)) = 0 := by omega
                  rw [coeff_X_mul_ite (Sum.inr (Sum.inr 3)), if_neg (by omega : ¬ 1 ≤ m (Sum.inr (Sum.inr 3))), sub_zero,
                    ← hfac2, hcoeff_single_z 2 H₀ (hpd_MA _ _ hF_MA _) m hm2, sub_self]
                · have hm3 : m (Sum.inr (Sum.inr 3)) = 1 := by omega
                  rw [coeff_X_mul_ite (Sum.inr (Sum.inr 2)), if_neg (by omega : ¬ 1 ≤ m (Sum.inr (Sum.inr 2))), sub_zero,
                    ← hfac3, hcoeff_single_z 3 H₀ (hpd_MA _ _ hF_MA _) m hm3, sub_self]
              -- Assemble `A_top + B_low = 0` with `subDeg (dyK5Set 4) B_low ≤ 1` and `subDeg A_top = 2`!
              set K2' := K2 + X (Sum.inr (Sum.inl p02)) * pderiv (Sum.inr (Sum.inl p02)) K2
              have hK2'_noZ : ∀ r : Fin 4, K2'.degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
                rw [degreeOf_eq_zero_iff_pderiv_eq_zero]; dsimp only [K2']
                simp [Derivation.leibniz, pderiv_X, (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r),
                  pderiv_comm_gen (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl p02))]
              set A_top : MvPolynomial Var20 K :=
                X (Sum.inr (upEdge5 4 p12)) * X (Sum.inr (upEdge5 4 p13)) * eval₂ C (pureUpperMap 4) K2' * zPoly g 0 * zPoly g 1
              set B_low : MvPolynomial Var20 K := upperPoly P₀ R_A 4 + upperPoly P₀ R_B 4 * zPoly g 0
              have hAB : A_top + B_low = 0 := by
                have h1 : pderiv (Sum.inr (Sum.inl p02)) F = R_A +
                    X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * pderiv (Sum.inr (Sum.inl p02)) K2) +
                    X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * pderiv (Sum.inr (Sum.inl p02)) K3) := by
                  dsimp only [R_A]; ring
                have h2 : H₀ = R_B + X (Sum.inr (Sum.inr 2)) * (X (Sum.inr (Sum.inl p13)) * K2) +
                    X (Sum.inr (Sum.inr 3)) * (X (Sum.inr (Sum.inl p12)) * K3) := by
                  dsimp only [R_B]; ring
                rw [h1, h2] at hQ4_eq
                have hup_add : ∀ P Q : MvPolynomial Var14 K, upperPoly P₀ (P + Q) 4 = upperPoly P₀ P 4 + upperPoly P₀ Q 4 := by
                  intro P Q; simp [upperPoly, eval₂_add]
                have hup_mul : ∀ P Q : MvPolynomial Var14 K, upperPoly P₀ (P * Q) 4 = upperPoly P₀ P 4 * upperPoly P₀ Q 4 := by
                  intro P Q; simp [upperPoly, eval₂_mul]
                have hup_Z0 : upperPoly P₀ (X (Sum.inr (Sum.inr 0))) 4 = X (Sum.inr (upEdge5 4 p02)) * zPoly g 0 := by
                  simp only [upperPoly, eval₂_X, upperEvalMap, show (4 : Fin 5).succAbove 0 = 0 by decide,
                    hzPoly_eq 0, show starEdge5 0 1 = upEdge5 4 p02 by decide]
                have hup_Z2 : upperPoly P₀ (X (Sum.inr (Sum.inr 2))) 4 = X (Sum.inr (upEdge5 4 p12)) * zPoly g 2 := by
                  simp only [upperPoly, eval₂_X, upperEvalMap, show (4 : Fin 5).succAbove 2 = 2 by decide,
                    hzPoly_eq 2, show starEdge5 2 1 = upEdge5 4 p12 by decide]
                have hup_Z3 : upperPoly P₀ (X (Sum.inr (Sum.inr 3))) 4 = X (Sum.inr (upEdge5 4 p13)) * zPoly g 3 := by
                  simp only [upperPoly, eval₂_X, upperEvalMap, show (4 : Fin 5).succAbove 3 = 3 by decide,
                    hzPoly_eq 3, show starEdge5 3 1 = upEdge5 4 p13 by decide]
                have hup_p12 : upperPoly P₀ (X (Sum.inr (Sum.inl p12))) 4 = X (Sum.inr (upEdge5 4 p12)) := by
                  simp [upperPoly, upperEvalMap]
                have hup_p13 : upperPoly P₀ (X (Sum.inr (Sum.inl p13))) 4 = X (Sum.inr (upEdge5 4 p13)) := by
                  simp [upperPoly, upperEvalMap]
                have hup_K2 : upperPoly P₀ K2 4 = eval₂ C (pureUpperMap 4) K2 := upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2_noZ
                have hup_dK2 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) K2) 4 =
                    eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2) :=
                  upperPoly_eq_pureUpper_of_noZ P₀ 4 fun r ↦ by
                    rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
                      (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (hK2_noZ r), map_zero]
                have hup_K3 : upperPoly P₀ K3 4 = -(eval₂ C (pureUpperMap 4) K2) := by
                  rw [hK3_eq]; simp [upperPoly, eval₂_neg, ← upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2_noZ]
                have hup_dK3 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p02)) K3) 4 =
                    -(eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2)) := by
                  rw [hK3_eq, map_neg]; simp [upperPoly, eval₂_neg, ← hup_dK2]
                have hK2'_pure : eval₂ C (pureUpperMap 4) K2' =
                    eval₂ C (pureUpperMap 4) K2 + X (Sum.inr (upEdge5 4 p02)) * eval₂ C (pureUpperMap 4) (pderiv (Sum.inr (Sum.inl p02)) K2) := by
                  dsimp only [K2']; simp [eval₂_add, eval₂_mul, eval₂_X, pureUpperMap]
                simp only [hup_add, hup_mul, hup_Z0, hup_Z2, hup_Z3, hup_p12, hup_p13, hup_K2, hup_dK2, hup_K3, hup_dK3] at hQ4_eq
                dsimp only [A_top, B_low]; rw [hK2'_pure, ← hg23_eq]
                linear_combination hQ4_eq
              have hB_le1 : subDeg (dyK5Set 4) B_low ≤ 1 := by
                have h1 := hsub_up4_le 1 R_A hRA_z1
                have h2 : subDeg (dyK5Set 4) (upperPoly P₀ R_B 4 * zPoly g 0) ≤ 1 := by
                  unfold subDeg; rw [map_mul]
                  exact (Polynomial.natDegree_mul_le).trans (by
                    have := hsub_up4_le 0 R_B hRB_z0; have := hsub_gj 0 (by decide); unfold subDeg at *; omega)
                dsimp only [B_low]; unfold subDeg; rw [map_add]
                exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
              have hA0 : A_top = 0 := by
                refine hkill_by_subDeg4 1 A_top B_low hAB hB_le1 fun hAne ↦ ?_
                have hX12 : (X (Sum.inr (upEdge5 4 p12)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hX13 : (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hg0ne : zPoly g 0 ≠ 0 := (zPoly_eq_zero_iff 0 g).not.mpr hg_ne
                have hg1ne : zPoly g 1 ≠ 0 := (zPoly_eq_zero_iff 1 g).not.mpr hg_ne
                have hKne : eval₂ C (pureUpperMap 4) K2' ≠ 0 := fun h ↦ hAne (by simp [A_top, h])
                have hsubX12 : subDeg (dyK5Set 4) (X (Sum.inr (upEdge5 4 p12)) : MvPolynomial Var20 K) = 0 := by
                  have hnot : (Sum.inr (upEdge5 4 p12) : Var20) ∉ dyK5Set 4 := by simp [dyK5Set]
                  unfold subDeg; simp [scalePoly, coe_eval₂Hom, hnot]
                have hsubX13 : subDeg (dyK5Set 4) (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) = 0 := by
                  have hnot : (Sum.inr (upEdge5 4 p13) : Var20) ∉ dyK5Set 4 := by simp [dyK5Set]
                  unfold subDeg; simp [scalePoly, coe_eval₂Hom, hnot]
                dsimp only [A_top]
                rw [subDeg_mul (dyK5Set 4) (mul_ne_zero (mul_ne_zero (mul_ne_zero hX12 hX13) hKne) hg0ne) hg1ne,
                  subDeg_mul (dyK5Set 4) (mul_ne_zero (mul_ne_zero hX12 hX13) hKne) hg0ne,
                  subDeg_mul (dyK5Set 4) (mul_ne_zero hX12 hX13) hKne,
                  subDeg_mul (dyK5Set 4) hX12 hX13, hsubX12, hsubX13,
                  subDeg_dyK5Set_pureUpper_eq_zero 4 hK2'_noZ,
                  hsub_gj 0 (by decide), hsub_gj 1 (by decide)]
                omega
              have hK2'_up0 : eval₂ C (pureUpperMap 4) K2' = 0 := by
                have hX12 : (X (Sum.inr (upEdge5 4 p12)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hX13 : (X (Sum.inr (upEdge5 4 p13)) : MvPolynomial Var20 K) ≠ 0 := X_ne_zero _
                have hg0ne : zPoly g 0 ≠ 0 := (zPoly_eq_zero_iff 0 g).not.mpr hg_ne
                have hg1ne : zPoly g 1 ≠ 0 := (zPoly_eq_zero_iff 1 g).not.mpr hg_ne
                dsimp only [A_top] at hA0
                have h1 := (mul_eq_zero.mp hA0).resolve_right hg1ne
                have h2 := (mul_eq_zero.mp h1).resolve_right hg0ne
                exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hX12 hX13)
              have hK2'_0 : K2' = 0 := by
                rw [← upperPoly_eq_pureUpper_of_noZ P₀ 4 hK2'_noZ, upperPoly_eq_zero_iff_of_noZ P₀ 4 hK2'_noZ] at hK2'_up0
                exact hK2'_up0
              have hK2_0 : K2 = 0 := hkill_plus_X_pderiv (Sum.inr (Sum.inl p02)) K2 (hK2_MA _) hK2'_0
              have hK3_0 : K3 = 0 := by linear_combination hsum0 - hK2_0
              exact ⟨hK2_0, hK3_0⟩
          have hS02 : iterZDeriv ({0, 2} : Finset (Fin 4)) F = 0 := by
            have h1 : iterZDeriv ({0, 2} : Finset (Fin 4)) F = pderiv (Sum.inr (Sum.inr 2)) H₀ :=
              iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 2) F
            rw [h1, hfac2, hK2K3_0.1, mul_zero]
          have hS03 : iterZDeriv ({0, 3} : Finset (Fin 4)) F = 0 := by
            have h1 : iterZDeriv ({0, 3} : Finset (Fin 4)) F = pderiv (Sum.inr (Sum.inr 3)) H₀ :=
              iterZDeriv_pair (by decide : (0 : Fin 4) ≠ 3) F
            rw [h1, hfac3, hK2K3_0.2, mul_zero]
          have hcases : S = ({0, 1} : Finset (Fin 4)) ∨ S = ({0, 2} : Finset (Fin 4)) ∨ S = ({0, 3} : Finset (Fin 4)) := by
            obtain ⟨q, hq⟩ : ∃ q ∈ S, q ≠ 0 := by
              have h1 : 1 < S.card := by omega
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
              by_cases ha0 : a = 0
              · exact ⟨b, hb, fun h ↦ hab (ha0.trans h.symm)⟩
              · exact ⟨a, ha, ha0⟩
            have hSeq : S = ({0, q} : Finset (Fin 4)) := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> [exact h0; exact hq.1]
              · rw [Finset.card_pair hq.2.symm, hSc]
            fin_cases q
            · exact absurd rfl hq.2
            · left; exact hSeq
            · right; left; exact hSeq
            · right; right; exact hSeq
          rcases hcases with rfl | rfl | rfl
          · exact hkill_01 rfl
          · exact hS02
          · exact hS03
    · exact hkill_no0 S hSc h0

/-- **Phase 1 (all `Q_Z`, `k ≥ 2`):** for every `S` of cardinality `k` that contains at least one
`q` with `pderiv (inr q) P₀ = 0`, we have `iterZDeriv S F = 0`. -/
private theorem pure_scalar_kmax_ge2_offQZ [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    {d₀ r₀ k : ℕ} (hd₀ : 1 ≤ d₀) (hr₀ : 1 ≤ r₀) (hk : 2 ≤ k)
    (hP₀_ne : P₀ ≠ 0) (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1)
    (hP₀_dy : ∀ m ∈ P₀.support, ∑ p : Pair4, m (Sum.inl p) = d₀)
    (hP₀_dz : ∀ m ∈ P₀.support, ∑ q : Fin 4, m (Sum.inr q) = r₀)
    (hP₀_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0)
    (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hlek : ∀ m ∈ F.support, zDeg14 m ≤ k)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    ∀ S : Finset (Fin 4), S.card = k → (∃ q ∈ S, pderiv (Sum.inr q) P₀ = 0) → iterZDeriv S F = 0 := by
  classical
  -- Helper: if `m : Fin 5` satisfies `∀ r : Fin 4, pderiv (inr (slot5 (m.succAbove r) m)) P₀ ≠ 0`,
  -- then ANY `S` with `|S| = k` containing `q₀` (`pderiv (inr q₀) P₀ = 0`) has `iterZDeriv S F = 0`!
  have hkill_via_m : ∀ (m : Fin 5),
      (∀ r : Fin 4, pderiv (Sum.inr (slot5 (m.succAbove r) m)) P₀ ≠ 0) →
      ∀ S : Finset (Fin 4), S.card = k → (∃ q ∈ S, pderiv (Sum.inr q) P₀ = 0) → iterZDeriv S F = 0 := by
    intro m hm S hSc ⟨q₀, hq₀S, hq₀0⟩
    let i₀ : Fin 5 := m.succAbove q₀
    have hmi₀ : i₀ ≠ m := Fin.succAbove_ne m q₀
    have hslot_m : slot5 m i₀ = q₀ := comb_slot5_succAbove m q₀
    have hedge : starEdge5 m q₀ = mkEdge5 i₀ m hmi₀ := comb_starEdge5_eq_mkEdge5_succAbove m q₀
    have hpd0 : pderiv (Sum.inr (starEdge5 m q₀)) (upperPoly P₀ F i₀) = 0 := by
      rw [hedge, pderiv_inr_mkEdge5_upperPoly hmi₀, hslot_m, hq₀0]
      simp [zPoly]
    have hit0 : iterStarDzDeriv m S (upperPoly P₀ F i₀) = 0 := by
      rw [← Finset.insert_erase hq₀S, iterStarDzDeriv_insert_mem m (Finset.notMem_erase q₀ S),
        ← iterStarDzDeriv_pderiv_comm, hpd0, iterStarDzDeriv_zero]
    have hmeq : upperPoly P₀ F m = upperPoly P₀ F i₀ := by rw [hinv m, hinv i₀]
    rw [← hmeq, iterStarDzDeriv_upperPoly P₀ m S F] at hit0
    have hprod_ne : (∏ r ∈ S, zPoly (pderiv (Sum.inr (slot5 (m.succAbove r) m)) P₀) (m.succAbove r)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
      exact (zPoly_eq_zero_iff (m.succAbove r) _).not.mpr (hm r)
    have hup0 : upperPoly P₀ (iterZDeriv S F) m = 0 := (mul_eq_zero.mp hit0).resolve_right hprod_ne
    have hnoZ : ∀ r : Fin 4, (iterZDeriv S F).degreeOf (Sum.inr (Sum.inr r)) = 0 :=
      iterZDeriv_noZ_of_card_eq hlek hSc
    exact (upperPoly_eq_zero_iff_of_noZ P₀ m hnoZ).mp hup0
  -- Case split on `0 ∈ Q_Z`, `3 ∈ Q_Z`, `1 ∈ Q_Z ∧ 2 ∈ Q_Z`, `Q_Z = {1}`, `Q_Z = {2}`!
  by_cases h0 : pderiv (Sum.inr (0 : Fin 4)) P₀ ≠ 0
  · exact hkill_via_m 0 (fun r ↦ by
      have : slot5 ((0 : Fin 5).succAbove r) 0 = 0 := comb_slot5_0_succAbove r
      rw [this]; exact h0)
  · push Not at h0
    by_cases h3 : pderiv (Sum.inr (3 : Fin 4)) P₀ ≠ 0
    · exact hkill_via_m 4 (fun r ↦ by
        have : slot5 ((4 : Fin 5).succAbove r) 4 = 3 := comb_slot5_4_succAbove r
        rw [this]; exact h3)
    · push Not at h3
      by_cases h12 : pderiv (Sum.inr (1 : Fin 4)) P₀ ≠ 0 ∧ pderiv (Sum.inr (2 : Fin 4)) P₀ ≠ 0
      · exact hkill_via_m 2 (fun r ↦ by
          have : slot5 ((2 : Fin 5).succAbove r) 2 = 1 ∨ slot5 ((2 : Fin 5).succAbove r) 2 = 2 := comb_slot5_2_succAbove r
          rcases this with h | h <;> rw [h]
          · exact h12.1
          · exact h12.2)
      · -- Since `P₀ ≠ 0` and `r₀ ≥ 1`, at least one `q ∈ {1, 2}` has `pderiv (inr q) P₀ ≠ 0`!
        have hex : pderiv (Sum.inr (1 : Fin 4)) P₀ ≠ 0 ∨ pderiv (Sum.inr (2 : Fin 4)) P₀ ≠ 0 := by
          obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
          have hsum := hP₀_dz m hm
          have h0m : m (Sum.inr 0) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans
            ((degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr h0).le)
          have h3m : m (Sum.inr 3) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans
            ((degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr h3).le)
          rw [Fin.sum_univ_four, h0m, h3m] at hsum
          by_cases hm1 : m (Sum.inr 1) ≠ 0
          · left; intro h10
            exact hm1 (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans
              ((degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr h10).le))
          · right; intro h20
            have hm2 : m (Sum.inr 2) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans
              ((degreeOf_eq_zero_iff_pderiv_eq_zero _ P₀).mpr h20).le)
            omega
        rcases hex with h1ne | h2ne
        · -- `Q_Z = {1}`!
          have h20 : pderiv (Sum.inr (2 : Fin 4)) P₀ = 0 := by
            by_contra h2; exact h12 ⟨h1ne, h2⟩
          intro S hSc _
          exact pure_scalar_kmax_ge2_QZ1 hd₀ hr₀ hk hP₀_MA hP₀_dy hP₀_dz hP₀_c1 h1ne
            (fun q hq1 ↦ by fin_cases q <;> simp_all) hF_MA hlek hinv S hSc
        · -- `Q_Z = {2}`! Apply `Fin.rev` (`revVar10` / `revVar14` / `revVar20`) to reduce to `Q_Z = {1}`!
          have h10 : pderiv (Sum.inr (1 : Fin 4)) P₀ = 0 := by
            by_contra h1; exact h12 ⟨h1, h2ne⟩
          set P₀' := rename revVar10 P₀
          set F' := rename revVar14 F
          have hP₀'_MA : ∀ u, P₀'.degreeOf u ≤ 1 := by
            intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
            have hne := mem_support_iff.mp hs
            have heq : P₀'.coeff s = P₀.coeff (Finsupp.mapDomain revVar10 s) :=
              coeff_rename_invol revVar10 revVar10_invol P₀ s
            have hmem : Finsupp.mapDomain revVar10 s ∈ P₀.support := mem_support_iff.mpr (heq ▸ hne)
            have hle := (monomial_le_degreeOf (revVar10 u) hmem).trans (hP₀_MA (revVar10 u))
            have hval : (Finsupp.mapDomain revVar10 s) (revVar10 u) = s u :=
              mapDomain_apply_invol revVar10 revVar10_invol s u
            omega
          have hP₀'_dy : ∀ m ∈ P₀'.support, ∑ p : Pair4, m (Sum.inl p) = d₀ := by
            intro m hm
            have hmem : Finsupp.mapDomain revVar10 m ∈ P₀.support :=
              mem_support_iff.mpr ((coeff_rename_invol revVar10 revVar10_invol P₀ m) ▸ mem_support_iff.mp hm)
            have h1 := hP₀_dy _ hmem
            rw [← h1]
            refine Fintype.sum_equiv (Equiv.ofBijective revPair4 (Function.Involutive.bijective comb_revPair4_invol)) _ _ fun p ↦ ?_
            change m (Sum.inl p) = (Finsupp.mapDomain revVar10 m) (revVar10 (Sum.inl p))
            exact (mapDomain_apply_invol revVar10 revVar10_invol m (Sum.inl p)).symm
          have hP₀'_dz : ∀ m ∈ P₀'.support, ∑ q : Fin 4, m (Sum.inr q) = r₀ := by
            intro m hm
            have hmem : Finsupp.mapDomain revVar10 m ∈ P₀.support :=
              mem_support_iff.mpr ((coeff_rename_invol revVar10 revVar10_invol P₀ m) ▸ mem_support_iff.mp hm)
            have h1 := hP₀_dz _ hmem
            rw [← h1]
            refine Fintype.sum_equiv (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_involutive)) _ _ fun q ↦ ?_
            change m (Sum.inr q) = (Finsupp.mapDomain revVar10 m) (revVar10 (Sum.inr q))
            exact (mapDomain_apply_invol revVar10 revVar10_invol m (Sum.inr q)).symm
          have hP₀'_c1 : ∀ dz : Fin 4 → K,
              MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀' = 0 := by
            intro dz; dsimp only [P₀']; rw [eval_rename]
            have hfun : ((fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) ∘ revVar10) =
                (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q.rev) := by
              ext u; cases u <;> rfl
            rw [hfun]; exact hP₀_c1 (fun q ↦ dz q.rev)
          have hP₀'_QZ1 : pderiv (Sum.inr (1 : Fin 4)) P₀' ≠ 0 := by
            dsimp only [P₀']; rw [pderiv_rename_invol revVar10 revVar10_invol]
            intro h0'; apply h2ne
            have h := congrArg (rename revVar10) h0'
            rw [rename_rename, map_zero] at h
            have hid : revVar10 ∘ revVar10 = id := funext revVar10_invol
            rw [hid, rename_id] at h; exact h
          have hP₀'_off : ∀ q : Fin 4, q ≠ 1 → pderiv (Sum.inr q) P₀' = 0 := by
            intro q hq1; dsimp only [P₀']; rw [pderiv_rename_invol revVar10 revVar10_invol]
            have hrev : revVar10 (Sum.inr q) = Sum.inr q.rev := rfl
            rw [hrev]
            have hq2 : q.rev ≠ 2 := fun h ↦ hq1 (by have := congrArg Fin.rev h; simpa using this)
            have h0q : pderiv (Sum.inr q.rev) P₀ = 0 := by
              fin_cases q <;> simp_all
            rw [h0q, map_zero]
          have hF'_MA : ∀ u, F'.degreeOf u ≤ 1 := by
            intro u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
            have hmem : Finsupp.mapDomain revVar14 s ∈ F.support :=
              mem_support_iff.mpr ((coeff_rename_invol revVar14 revVar14_invol F s) ▸ mem_support_iff.mp hs)
            have hle := (monomial_le_degreeOf (revVar14 u) hmem).trans (hF_MA (revVar14 u))
            have hval : (Finsupp.mapDomain revVar14 s) (revVar14 u) = s u :=
              mapDomain_apply_invol revVar14 revVar14_invol s u
            omega
          have hF'_lek : ∀ m ∈ F'.support, zDeg14 m ≤ k := by
            intro m hm
            have hmem : Finsupp.mapDomain revVar14 m ∈ F.support :=
              mem_support_iff.mpr ((coeff_rename_invol revVar14 revVar14_invol F m) ▸ mem_support_iff.mp hm)
            have h1 := hlek _ hmem
            have hzeq : zDeg14 (Finsupp.mapDomain revVar14 m) = zDeg14 m := by
              unfold zDeg14
              refine (Fintype.sum_equiv (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_involutive)) _ _ fun q ↦ ?_).symm
              change m (Sum.inr (Sum.inr q)) = (Finsupp.mapDomain revVar14 m) (revVar14 (Sum.inr (Sum.inr q)))
              exact (mapDomain_apply_invol revVar14 revVar14_invol m (Sum.inr (Sum.inr q))).symm
            omega
          have hinv' : ∀ i : Fin 5, upperPoly P₀' F' i = upperPoly P₀' F' 0 := by
            intro i; dsimp only [P₀', F']
            rw [upperPoly_rename_revVar14, upperPoly_rename_revVar14, hinv i.rev, hinv (0 : Fin 5).rev]
          intro S hSc _
          have hS'_card : (S.image Fin.rev).card = k := by
            rw [Finset.card_image_of_injective _ (Function.Involutive.injective Fin.rev_involutive), hSc]
          have h0' := pure_scalar_kmax_ge2_QZ1 hd₀ hr₀ hk hP₀'_MA hP₀'_dy hP₀'_dz hP₀'_c1
            hP₀'_QZ1 hP₀'_off hF'_MA hF'_lek hinv' (S.image Fin.rev) hS'_card
          have hit_rev : ∀ T : Finset (Fin 4),
              iterZDeriv (T.image Fin.rev) (rename revVar14 F) = rename revVar14 (iterZDeriv T F) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp [iterZDeriv_empty]
            | @insert q T' hq ih =>
              have hq' : q.rev ∉ T'.image Fin.rev := by
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨a, ha, heq⟩
                exact hq ((Fin.rev_involutive.injective heq) ▸ ha)
              rw [Finset.image_insert, iterZDeriv_insert_mem hq', iterZDeriv_insert_mem hq, ih,
                pderiv_rename_invol revVar14 revVar14_invol (Sum.inr (Sum.inr q.rev))]
              change rename revVar14 (pderiv (Sum.inr (Sum.inr q.rev.rev)) (iterZDeriv T' F)) = _
              rw [Fin.rev_rev]
          rw [show iterZDeriv (S.image Fin.rev) F' = rename revVar14 (iterZDeriv S F) from hit_rev S] at h0'
          have h := congrArg (rename revVar14) h0'
          rw [rename_rename, map_zero] at h
          have hid : revVar14 ∘ revVar14 = id := funext revVar14_invol
          rw [hid, rename_id] at h; exact h

/-- Finite combinatorial witness table for `pure_scalar_kmax_ge2_inQZ`:
for every `(Q_Z, S)` with `S ⊆ Q_Z`, `2 ≤ |S|`, EXCEPT the two mirror pairs
`({0, 1, 3}, {1, 3})` and `({0, 2, 3}, {0, 2})`, there exist `r₁ < r₂` in `S` and distinct `m₁, m₂ : Fin 5`
giving the exact same `(svu, suv) ∈ Q_Z × Q_Z`, distinct `(slot5 u m, slot5 v m)`,
and all other `q ∈ Q_Z \ {r₁, r₂}` having `slot5 (m.succAbove q) m ∈ Q_Z` at both `m₁` and `m₂`. -/
private theorem witness_table_inQZ (QZ S : Finset (Fin 4)) (hsub : S ⊆ QZ) (hcard : 2 ≤ S.card)
    (hne1 : ¬ (QZ = {0, 1, 3} ∧ S = {1, 3})) (hne2 : ¬ (QZ = {0, 2, 3} ∧ S = {0, 2})) :
    ∃ r₁ r₂ : Fin 4, ∃ m₁ m₂ : Fin 5,
      r₁ < r₂ ∧ r₁ ∈ S ∧ r₂ ∈ S ∧ m₁ ≠ m₂ ∧
      slot5 (m₁.succAbove r₁) (m₁.succAbove r₂) = slot5 (m₂.succAbove r₁) (m₂.succAbove r₂) ∧
      slot5 (m₁.succAbove r₂) (m₁.succAbove r₁) = slot5 (m₂.succAbove r₂) (m₂.succAbove r₁) ∧
      slot5 (m₁.succAbove r₁) (m₁.succAbove r₂) ∈ QZ ∧
      slot5 (m₁.succAbove r₂) (m₁.succAbove r₁) ∈ QZ ∧
      slot5 (m₁.succAbove r₁) m₁ ≠ slot5 (m₂.succAbove r₁) m₂ ∧
      slot5 (m₁.succAbove r₂) m₁ ≠ slot5 (m₂.succAbove r₂) m₂ ∧
      (∀ q ∈ QZ, q ≠ r₁ → q ≠ r₂ →
        slot5 (m₁.succAbove q) m₁ ∈ QZ ∧ slot5 (m₂.succAbove q) m₂ ∈ QZ) := by
  let toMask (T : Finset (Fin 4)) : Fin 16 :=
    ⟨(if (0 : Fin 4) ∈ T then 1 else 0) + (if (1 : Fin 4) ∈ T then 2 else 0) +
     (if (2 : Fin 4) ∈ T then 4 else 0) + (if (3 : Fin 4) ∈ T then 8 else 0), by split_ifs <;> omega⟩
  have hmaskBit : ∀ (T : Finset (Fin 4)) (q : Fin 4), maskBit4 (toMask T) q = decide (q ∈ T) := by
    intro T q
    fin_cases q <;>
      by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
      by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
      simp [maskBit4, toMask, h0, h1, h2, h3]
  have hcard' : 2 ≤ (if maskBit4 (toMask S) 0 then 1 else 0) + (if maskBit4 (toMask S) 1 then 1 else 0) +
      (if maskBit4 (toMask S) 2 then 1 else 0) + (if maskBit4 (toMask S) 3 then 1 else 0) := by
    have hsum : S.card = ∑ q : Fin 4, if q ∈ S then 1 else 0 := by simp
    rw [Fin.sum_univ_four] at hsum
    simp only [hmaskBit, decide_eq_true_eq]; omega
  have hne1' : ¬ ((toMask QZ).val = 11 ∧ (toMask S).val = 10) := by
    intro ⟨h1, h2⟩; apply hne1
    have hQZ' : ∀ q : Fin 4, q ∈ QZ ↔ q ∈ ({0, 1, 3} : Finset (Fin 4)) := fun q ↦ by
      have hm := hmaskBit QZ q; rw [show toMask QZ = ⟨11, by decide⟩ from Fin.ext h1] at hm
      fin_cases q <;> simp [maskBit4] at hm ⊢ <;> tauto
    have hS' : ∀ q : Fin 4, q ∈ S ↔ q ∈ ({1, 3} : Finset (Fin 4)) := fun q ↦ by
      have hm := hmaskBit S q; rw [show toMask S = ⟨10, by decide⟩ from Fin.ext h2] at hm
      fin_cases q <;> simp [maskBit4] at hm ⊢ <;> tauto
    exact ⟨Finset.ext hQZ', Finset.ext hS'⟩
  have hne2' : ¬ ((toMask QZ).val = 13 ∧ (toMask S).val = 5) := by
    intro ⟨h1, h2⟩; apply hne2
    have hQZ' : ∀ q : Fin 4, q ∈ QZ ↔ q ∈ ({0, 2, 3} : Finset (Fin 4)) := fun q ↦ by
      have hm := hmaskBit QZ q; rw [show toMask QZ = ⟨13, by decide⟩ from Fin.ext h1] at hm
      fin_cases q <;> simp [maskBit4] at hm ⊢ <;> tauto
    have hS' : ∀ q : Fin 4, q ∈ S ↔ q ∈ ({0, 2} : Finset (Fin 4)) := fun q ↦ by
      have hm := hmaskBit S q; rw [show toMask S = ⟨5, by decide⟩ from Fin.ext h2] at hm
      fin_cases q <;> simp [maskBit4] at hm ⊢ <;> tauto
    exact ⟨Finset.ext hQZ', Finset.ext hS'⟩
  have hw := comb_witness_table_inQZ_mask (toMask QZ) (toMask S)
      (fun q hq ↦ by rw [hmaskBit] at hq ⊢; exact decide_eq_true (hsub (of_decide_eq_true hq))) hcard' hne1' hne2'
  dsimp only at hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw
  simp only [hmaskBit, decide_eq_true_eq] at h2 h3 h7 h8 h11
  exact ⟨(witnessOfMask (toMask QZ) (toMask S)).1, (witnessOfMask (toMask QZ) (toMask S)).2.1,
    (witnessOfMask (toMask QZ) (toMask S)).2.2.1, (witnessOfMask (toMask QZ) (toMask S)).2.2.2,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

set_option maxHeartbeats 800000 in
/-- **Phase 2 (`S ⊆ Q_Z`, `k ≥ 2`):** kills `iterZDeriv S F = 0` for ALL `S` of cardinality `k`! -/
private theorem pure_scalar_kmax_ge2 [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    {d₀ r₀ k : ℕ} (hd₀ : 1 ≤ d₀) (hr₀ : 1 ≤ r₀) (hk : 2 ≤ k)
    (hP₀_ne : P₀ ≠ 0) (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1)
    (hP₀_dy : ∀ m ∈ P₀.support, ∑ p : Pair4, m (Sum.inl p) = d₀)
    (hP₀_dz : ∀ m ∈ P₀.support, ∑ q : Fin 4, m (Sum.inr q) = r₀)
    (hP₀_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0)
    (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hlek : ∀ m ∈ F.support, zDeg14 m ≤ k)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    ∀ S : Finset (Fin 4), S.card = k → iterZDeriv S F = 0 := by
  classical
  have hoff := pure_scalar_kmax_ge2_offQZ hd₀ hr₀ hk hP₀_ne hP₀_MA hP₀_dy hP₀_dz hP₀_c1 hF_MA hlek hinv
  let QZ : Finset (Fin 4) := Finset.univ.filter fun q ↦ pderiv (Sum.inr q) P₀ ≠ 0
  have hQZ_iff : ∀ q : Fin 4, q ∈ QZ ↔ pderiv (Sum.inr q) P₀ ≠ 0 := by
    intro q; simp [QZ]
  have h2ne : (2 : MvPolynomial Var20 K) ≠ 0 := by norm_num
  have h6ne : (6 : MvPolynomial Var20 K) ≠ 0 := by norm_num
  have hpd_MA : ∀ (w : Var14) (R : MvPolynomial Var14 K), (∀ u, R.degreeOf u ≤ 1) → ∀ u, (pderiv w R).degreeOf u ≤ 1 := by
    intro w R hR u; rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
    have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    exact (show s u ≤ (s + Finsupp.single w 1 : Var14 →₀ ℕ) u by simp).trans ((monomial_le_degreeOf u hmem).trans (hR u))
  have hiter_MA : ∀ (T : Finset (Fin 4)) (R : MvPolynomial Var14 K),
      (∀ u, R.degreeOf u ≤ 1) → ∀ u, (iterZDeriv T R).degreeOf u ≤ 1 := by
    intro T R hR
    have step (q : Fin 4) (G : MvPolynomial Var14 K) (hG : ∀ u', G.degreeOf u' ≤ 1) :
        ∀ u', (if q ∈ T then pderiv (Sum.inr (Sum.inr q)) G else G).degreeOf u' ≤ 1 := by
      split_ifs <;> [exact hpd_MA _ G hG; exact hG]
    unfold iterZDeriv; exact step 3 _ (step 2 _ (step 1 _ (step 0 _ hR)))
  -- Helper: `pderiv (inr q) P₀` inherits multiaffineness, `dy`-degree `≥ 1`, and `eval (const 1) = 0`.
  have hG_props : ∀ q ∈ QZ,
      (pderiv (Sum.inr q) P₀ ≠ 0) ∧
      (∀ u, (pderiv (Sum.inr q) P₀).degreeOf u ≤ 1) ∧
      (∀ m ∈ (pderiv (Sum.inr q) P₀).support, 1 ≤ ∑ p : Pair4, m (Sum.inl p)) ∧
      (∀ dz : Fin 4 → K,
        MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => dz r)
          (pderiv (Sum.inr q) P₀) = 0) := by
    intro q hq
    have hqne := (hQZ_iff q).mp hq
    refine ⟨hqne, fun u ↦ ?_, fun m hm ↦ ?_, fun dz ↦ ?_⟩
    · rw [degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
      have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      exact (show s u ≤ (s + Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ) u by simp).trans ((monomial_le_degreeOf u hmem).trans (hP₀_MA u))
    · have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
      have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h1 := hP₀_dy _ hmem; simp at h1; omega
    · -- Differentiate `eval (const 1, dz) P₀ = 0` wrt `dz q`!
      have hlin : ∀ t : K, MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr r => if r = q then t else dz r) P₀ = 0 :=
        fun t ↦ hP₀_c1 (fun r ↦ if r = q then t else dz r)
      have h0 := hlin 0; have h1 := hlin 1
      have hsplit : P₀ = eval₂ C (Function.update X (Sum.inr q) 0) P₀ + X (Sum.inr q) * pderiv (Sum.inr q) P₀ := by
        ext m; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_ite]
        have hkill_m : (eval₂ C (Function.update X (Sum.inr q) 0) P₀).coeff m =
            if m (Sum.inr q) = 0 then P₀.coeff m else 0 := by
          conv_lhs => rw [P₀.as_sum, eval₂_sum, coeff_sum]
          split_ifs with hmq
          · by_cases hm : m ∈ P₀.support
            · rw [Finset.sum_eq_single m]
              · rw [eval₂_monomial]
                have hpr : (m.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = monomial m 1 := by
                  rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                  simp [Function.update_of_ne (show u ≠ Sum.inr q from fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hmq))]
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
              · intro s hs hne; rw [eval₂_monomial]
                by_cases hsq : s (Sum.inr q) = 0
                · have hpr : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = monomial s 1 := by
                    rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                    simp [Function.update_of_ne (show u ≠ Sum.inr q from fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hsq))]
                  rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
                · have hpr0 : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = 0 := by
                    rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsq) (by simp [zero_pow hsq])
                  simp [hpr0]
              · intro hnot; exact absurd hm hnot
            · rw [notMem_support_iff.mp hm]; refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [eval₂_monomial]
              by_cases hsq : s (Sum.inr q) = 0
              · have hpr : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = monomial s 1 := by
                  rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                  simp [Function.update_of_ne (show u ≠ Sum.inr q from fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hsq))]
                have hne : s ≠ m := fun h ↦ hm (h ▸ hs)
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
              · have hpr0 : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = 0 := by
                  rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsq) (by simp [zero_pow hsq])
                simp [hpr0]
          · refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [eval₂_monomial]
            by_cases hsq : s (Sum.inr q) = 0
            · have hpr : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = monomial s 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                simp [Function.update_of_ne (show u ≠ Sum.inr q from fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hsq))]
              have hne : s ≠ m := fun h ↦ hmq (h ▸ hsq)
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
            · have hpr0 : (s.prod fun u d ↦ Function.update (X : Var10 → MvPolynomial Var10 K) (Sum.inr q) 0 u ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsq) (by simp [zero_pow hsq])
              simp [hpr0]
        rw [hkill_m]
        by_cases hmq : m (Sum.inr q) = 0
        · simp [hmq]
        · rw [if_neg hmq, if_pos (by omega : 1 ≤ m (Sum.inr q)), zero_add, coeff_pderiv]
          have hadd : (m - Finsupp.single (Sum.inr q) 1) + Finsupp.single (Sum.inr q) 1 = m := by
            ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hu
            · subst hu; omega
            · simp
          rw [hadd]
          by_cases hm : m ∈ P₀.support
          · have hle := (monomial_le_degreeOf (Sum.inr q) hm).trans (hP₀_MA _)
            have hmq1 : m (Sum.inr q) = 1 := by omega
            have hs0 : ((m - Finsupp.single (Sum.inr q) 1 : Var10 →₀ ℕ)) (Sum.inr q) = 0 := by simp [hmq1]
            rw [hs0]; simp
          · rw [notMem_support_iff.mp hm, zero_mul]
      -- Evaluate `hsplit` at `t = 0` and `t = 1`!
      let ev0 : Var10 → K := fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr r => if r = q then 0 else dz r
      let ev1 : Var10 → K := fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr r => if r = q then 1 else dz r
      let evd : Var10 → K := fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr r => dz r
      have hev_kill : eval ev1 (eval₂ C (Function.update X (Sum.inr q) 0) P₀) = eval ev0 P₀ := by
        conv_lhs => rw [P₀.as_sum, eval₂_sum, eval_sum]
        conv_rhs => rw [P₀.as_sum, eval_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial, map_mul, eval_C, map_finsuppProd, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun u _ ↦ ?_
        rw [map_pow]; congr 1
        cases u with
        | inl p => simp [ev0, ev1]
        | inr r =>
          by_cases hrq : r = q
          · subst hrq; simp [ev0]
          · simp [ev0, ev1, Function.update_of_ne (show (Sum.inr r : Var10) ≠ Sum.inr q from fun h ↦ hrq (Sum.inr.inj h)), hrq]
      have hev_pd : eval ev1 (pderiv (Sum.inr q) P₀) = eval evd (pderiv (Sum.inr q) P₀) := by
        have hnoq : (pderiv (Sum.inr q) P₀).degreeOf (Sum.inr q) = 0 :=
          (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mpr ((degreeOf_le_one_iff_pderiv_sq_eq_zero _ P₀).mp (hP₀_MA _))
        conv_lhs => rw [(pderiv (Sum.inr q) P₀).as_sum, eval_sum]
        conv_rhs => rw [(pderiv (Sum.inr q) P₀).as_sum, eval_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun u hu ↦ ?_
        cases u with
        | inl p => rfl
        | inr r =>
          have hrq : r ≠ q := fun h ↦ by
            subst h; exact Finsupp.mem_support_iff.mp hu (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hnoq.le))
          simp [ev1, evd, hrq]
      have he1 : eval ev1 P₀ = 0 := h1
      rw [hsplit, map_add, map_mul, eval_X, hev_kill, h0, zero_add] at he1
      simp only [ev1, ↓reduceIte, one_mul] at he1
      rw [← hev_pd]; exact he1
  -- **Core killing step:** given `S ⊆ QZ` (`|S| = k`) and `(r₁, r₂, m₁, m₂)` such that every
  -- `w ∉ S` EITHER has `iterZDeriv (S' ∪ {r₁, w}) F = 0 ∧ iterZDeriv (S' ∪ {r₂, w}) F = 0`
  -- OR satisfies `slot5 (m.succAbove w) m ∈ QZ` at both `m₁` and `m₂`, we get `iterZDeriv S F = 0`!
  have hkill_core : ∀ (S : Finset (Fin 4)) (hSc : S.card = k) (r₁ r₂ : Fin 4) (hr₁₂ : r₁ < r₂)
      (hr₁S : r₁ ∈ S) (hr₂S : r₂ ∈ S) (m₁ m₂ : Fin 5) (hm₁₂ : m₁ ≠ m₂)
      (hsvu_eq : slot5 (m₁.succAbove r₁) (m₁.succAbove r₂) = slot5 (m₂.succAbove r₁) (m₂.succAbove r₂))
      (hsuv_eq : slot5 (m₁.succAbove r₂) (m₁.succAbove r₁) = slot5 (m₂.succAbove r₂) (m₂.succAbove r₁))
      (hsvu_QZ : slot5 (m₁.succAbove r₁) (m₁.succAbove r₂) ∈ QZ)
      (hsuv_QZ : slot5 (m₁.succAbove r₂) (m₁.succAbove r₁) ∈ QZ)
      (hsu_ne : slot5 (m₁.succAbove r₁) m₁ ≠ slot5 (m₂.succAbove r₁) m₂)
      (hsv_ne : slot5 (m₁.succAbove r₂) m₁ ≠ slot5 (m₂.succAbove r₂) m₂)
      (hS'_QZ : ∀ q ∈ S, q ≠ r₁ → q ≠ r₂ →
        slot5 (m₁.succAbove q) m₁ ∈ QZ ∧ slot5 (m₂.succAbove q) m₂ ∈ QZ)
      (hW_kill : ∀ w : Fin 4, w ∉ S →
        (slot5 (m₁.succAbove w) m₁ ∈ QZ ∧ slot5 (m₂.succAbove w) m₂ ∈ QZ) ∨
        (iterZDeriv (insert w (S.erase r₂)) F = 0 ∧ iterZDeriv (insert w (S.erase r₁)) F = 0)),
      iterZDeriv S F = 0 := by
    intro S hSc r₁ r₂ hr₁₂ hr₁S hr₂S m₁ m₂ hm₁₂ hsvu_eq hsuv_eq hsvu_QZ hsuv_QZ hsu_ne hsv_ne hS'_QZ hW_kill
    let p : Pair4 := ⟨(r₁, r₂), hr₁₂⟩
    let S' : Finset (Fin 4) := (S.erase r₁).erase r₂
    have hr₁_ne_r₂ : r₁ ≠ r₂ := ne_of_lt hr₁₂
    have hS'_card : S'.card = k - 2 := by
      dsimp only [S']
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr₁_ne_r₂.symm, hr₂S⟩),
        Finset.card_erase_of_mem hr₁S, hSc]; omega
    have hR_zDeg : ∀ (r : Fin 4) (hr : r ∈ S),
        ∀ m ∈ (iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F))).support,
          zDeg14 m ≤ 1 := by
      intro r hr m hm
      have hdpF : ∀ s ∈ (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F)).support, zDeg14 s ≤ k - 1 := by
        intro s hs
        have hne1 := mem_support_iff.mp hs; rw [coeff_pderiv] at hne1
        have hne2 := mem_support_iff.mp (mem_support_iff.mpr (left_ne_zero_of_mul hne1)); rw [coeff_pderiv] at hne2
        have hle := hlek _ (mem_support_iff.mpr (left_ne_zero_of_mul hne2))
        have hadd : zDeg14 (s + Finsupp.single (Sum.inr (Sum.inl p)) 1 + Finsupp.single (Sum.inr (Sum.inr r)) 1) = zDeg14 s + 1 := by
          unfold zDeg14; simp only [Finsupp.add_apply, Finset.sum_add_distrib]
          have h0p : ∑ x : Fin 4, (Finsupp.single (Sum.inr (Sum.inl p)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr x)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by simp [Finsupp.single_eq_of_ne]
          rw [h0p, add_zero]; congr 1
          rw [Finset.sum_eq_single r]
          · simp
          · intro x _ hne'
            simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr x) : Var14) ≠ Sum.inr (Sum.inr r) from fun h ↦ hne' (Sum.inr.inj (Sum.inr.inj h)))]
          · intro h; exact absurd (Finset.mem_univ r) h
        omega
      have := iterZDeriv_zDeg_le S' _ (k - 1) hdpF m hm; omega
    -- Also `iterStarDzDeriv m S'` commutes with `upperPoly` even when `zDeg ≤ |S'| + 1`!
    have hiter_up_gen : ∀ (m : Fin 5) (T : Finset (Fin 4)) (R : MvPolynomial Var14 K),
        iterStarDzDeriv m T (upperPoly P₀ R m) =
          upperPoly P₀ (iterZDeriv T R) m * ∏ q ∈ T, zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q) :=
      fun m T R ↦ iterStarDzDeriv_upperPoly P₀ m T R
    -- Define `R₁, R₂` and their `Z`-free parts `H₁_noZ, H₂_noZ` (independent of `m`!):
    let R₁ : MvPolynomial Var14 K := iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r₁)) F))
    let R₂ : MvPolynomial Var14 K := iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r₂)) F))
    let killZ : MvPolynomial Var14 K →+* MvPolynomial Var14 K :=
      eval₂Hom C (fun u : Var14 ↦ match u with | Sum.inr (Sum.inr _) => 0 | _ => X u)
    let H₁_noZ : MvPolynomial Var14 K := killZ R₁
    let H₂_noZ : MvPolynomial Var14 K := killZ R₂
    have hkillZ_noZ : ∀ (R : MvPolynomial Var14 K) (r : Fin 4), (killZ R).degreeOf (Sum.inr (Sum.inr r)) = 0 := by
      intro R r; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
      have hne := mem_support_iff.mp hs; dsimp only [killZ] at hne
      rw [coe_eval₂Hom, R.as_sum, eval₂_sum, coeff_sum] at hne
      obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [eval₂_monomial] at htn
      by_cases hzt : ∃ q : Fin 4, t (Sum.inr (Sum.inr q)) ≠ 0
      · obtain ⟨q, hq⟩ := hzt
        have hpr0 : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = 0 := by
          rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
        rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at htn; exact absurd rfl htn
      · push Not at hzt
        have hpr : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = monomial t 1 := by
          rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
          cases u with
          | inl _ => rfl
          | inr u' => cases u' with
            | inl _ => rfl
            | inr q => exact absurd (hzt q) (Finsupp.mem_support_iff.mp hu)
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at htn
        split_ifs at htn with hts
        · rw [← hts]; exact Nat.le_of_eq (hzt r)
        · exact absurd rfl htn
    have hR_split : ∀ (R : MvPolynomial Var14 K), (∀ m ∈ R.support, zDeg14 m ≤ 1) →
        R = killZ R + ∑ w : Fin 4, X (Sum.inr (Sum.inr w)) * pderiv (Sum.inr (Sum.inr w)) R := by
      intro R hRz; ext m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum]
      have hkill_m : (killZ R).coeff m = if zDeg14 m = 0 then R.coeff m else 0 := by
        conv_lhs => dsimp only [killZ]; rw [coe_eval₂Hom, R.as_sum, eval₂_sum, coeff_sum]
        split_ifs with hzm
        · have h0r : ∀ q : Fin 4, m (Sum.inr (Sum.inr q)) = 0 := fun q ↦ by
            have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr (Sum.inr x)))) (Finset.mem_univ q)
            unfold zDeg14 at hzm; omega
          by_cases hm : m ∈ R.support
          · rw [Finset.sum_eq_single m]
            · rw [eval₂_monomial]
              have hpr : (m.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = monomial m 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                cases u with
                | inl _ => rfl
                | inr u' => cases u' with
                  | inl _ => rfl
                  | inr q => exact absurd (h0r q) (Finsupp.mem_support_iff.mp hu)
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
            · intro t ht hne; rw [eval₂_monomial]
              by_cases hzt : ∃ q : Fin 4, t (Sum.inr (Sum.inr q)) ≠ 0
              · obtain ⟨q, hq⟩ := hzt
                have hpr0 : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = 0 := by
                  rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
                simp [hpr0]
              · push Not at hzt
                have hpr : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = monomial t 1 := by
                  rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                  cases u with
                  | inl _ => rfl
                  | inr u' => cases u' with
                    | inl _ => rfl
                    | inr q => exact absurd (hzt q) (Finsupp.mem_support_iff.mp hu)
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
            · intro hnot; exact absurd hm hnot
          · rw [notMem_support_iff.mp hm]; refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [eval₂_monomial]
            by_cases hzt : ∃ q : Fin 4, t (Sum.inr (Sum.inr q)) ≠ 0
            · obtain ⟨q, hq⟩ := hzt
              have hpr0 : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = 0 := by
                rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
              simp [hpr0]
            · push Not at hzt
              have hpr : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
                cases u with
                | inl _ => rfl
                | inr u' => cases u' with
                  | inl _ => rfl
                  | inr q => exact absurd (hzt q) (Finsupp.mem_support_iff.mp hu)
              have hne : t ≠ m := fun h ↦ hm (h ▸ ht)
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial]; simp [hne]
        · refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [eval₂_monomial]
          by_cases hzt : ∃ q : Fin 4, t (Sum.inr (Sum.inr q)) ≠ 0
          · obtain ⟨q, hq⟩ := hzt
            have hpr0 : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = 0 := by
              rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
            simp [hpr0]
          · push Not at hzt
            have hpr : (t.prod fun u d ↦ (match u with | Sum.inr (Sum.inr _) => (0 : MvPolynomial Var14 K) | _ => X u) ^ d) = monomial t 1 := by
              rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun u hu ↦ ?_
              cases u with
              | inl _ => rfl
              | inr u' => cases u' with
                | inl _ => rfl
                | inr q => exact absurd (hzt q) (Finsupp.mem_support_iff.mp hu)
            have hne : t ≠ m := fun h ↦ by
              apply hzm; subst h; unfold zDeg14; exact Finset.sum_eq_zero fun q _ ↦ hzt q
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial, if_neg hne]
      rw [hkill_m]
      by_cases hzm : zDeg14 m = 0
      · rw [if_pos hzm]
        have h0s : ∑ w : Fin 4, (X (Sum.inr (Sum.inr w)) * pderiv (Sum.inr (Sum.inr w)) R).coeff m = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          have hmw : m (Sum.inr (Sum.inr w)) = 0 := by
            have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr (Sum.inr x)))) (Finset.mem_univ w)
            unfold zDeg14 at hzm; omega
          rw [coeff_X_mul_ite, if_neg (by omega)]
        rw [h0s, add_zero]
      · rw [if_neg hzm, zero_add]
        by_cases hzm1 : zDeg14 m = 1
        · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin 4, m (Sum.inr (Sum.inr w₀)) = 1 := by
            by_contra hall; push Not at hall
            have : zDeg14 m = 0 := by
              unfold zDeg14; refine Finset.sum_eq_zero fun w _ ↦ ?_
              have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr (Sum.inr x)))) (Finset.mem_univ w)
              have := hall w; unfold zDeg14 at hzm1; omega
            omega
          have hother : ∀ w : Fin 4, w ≠ w₀ → m (Sum.inr (Sum.inr w)) = 0 := by
            intro w hne
            have hsum := hzm1; unfold zDeg14 at hsum
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), hw₀] at hsum
            have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr (Sum.inr x)))) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩)
            omega
          rw [Finset.sum_eq_single w₀]
          · rw [coeff_X_mul_ite, if_pos (by omega : 1 ≤ m (Sum.inr (Sum.inr w₀))), coeff_pderiv]
            have hadd : (m - Finsupp.single (Sum.inr (Sum.inr w₀)) 1) + Finsupp.single (Sum.inr (Sum.inr w₀)) 1 = m := by
              ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs with hu
              · subst hu; omega
              · simp
            have hs0 : ((m - Finsupp.single (Sum.inr (Sum.inr w₀)) 1 : Var14 →₀ ℕ)) (Sum.inr (Sum.inr w₀)) = 0 := by simp [hw₀]
            rw [hadd, hs0]; simp
          · intro w _ hne; rw [coeff_X_mul_ite, if_neg (by rw [hother w hne]; omega)]
          · intro h; exact absurd (Finset.mem_univ w₀) h
        · -- `zDeg14 m ≥ 2`: both sides are `0`!
          have hL0 : R.coeff m = 0 := by
            by_contra hne; have := hRz m (mem_support_iff.mpr hne); omega
          rw [hL0]
          symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [coeff_X_mul_ite]; split_ifs with h1
          · rw [coeff_pderiv]
            have hadd : (m - Finsupp.single (Sum.inr (Sum.inr w)) 1) + Finsupp.single (Sum.inr (Sum.inr w)) 1 = m := by
              ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs with hu
              · subst hu; omega
              · simp
            rw [hadd, hL0, zero_mul]
          · rfl
    -- Step A: `pderiv (inr (inl p)) (iterZDeriv S F) = 0` via `pderiv_inr_upEdge5_cube_upperPoly` at `m₁`!
    have hdpFS : pderiv (Sum.inr (Sum.inl p)) (iterZDeriv S F) = 0 := by
      have hcube : pderiv (Sum.inr (upEdge5 m₁ p))
          (pderiv (Sum.inr (upEdge5 m₁ p)) (pderiv (Sum.inr (upEdge5 m₁ p)) (upperPoly P₀ F m₁))) = 0 := by
        rw [pderiv_inr_sq_upperPoly_eq_zero hP₀_MA hF_MA hinv m₁ (upEdge5 m₁ p), map_zero]
      rw [pderiv_inr_upEdge5_cube_upperPoly hP₀_MA hF_MA m₁ p] at hcube
      have hcube' := (mul_eq_zero.mp hcube).resolve_left h6ne
      have hit := congrArg (iterStarDzDeriv m₁ S') hcube'
      rw [iterStarDzDeriv_zero] at hit
      have hdisj_u : ∀ q ∈ S', pderiv (Sum.inr (starEdge5 m₁ q))
          (zPoly (pderiv (Sum.inr (slot5 (m₁.succAbove r₁) (m₁.succAbove r₂))) P₀) (m₁.succAbove r₁)) = 0 := by
        intro q hq
        have hqr : q ≠ r₁ := fun h ↦ by subst h; simp [S'] at hq
        refine pderiv_inr_zPoly_eq_zero ?_ _
        have : inStar5 (m₁.succAbove r₁) (starEdge5 m₁ q) = false := comb_inStar5_succAbove_starEdge5_false m₁ q r₁ hqr
        exact this
      have hdisj_v : ∀ q ∈ S', pderiv (Sum.inr (starEdge5 m₁ q))
          (zPoly (pderiv (Sum.inr (slot5 (m₁.succAbove r₂) (m₁.succAbove r₁))) P₀) (m₁.succAbove r₂)) = 0 := by
        intro q hq
        have hqr : q ≠ r₂ := fun h ↦ by subst h; simp [S'] at hq
        refine pderiv_inr_zPoly_eq_zero ?_ _
        have : inStar5 (m₁.succAbove r₂) (starEdge5 m₁ q) = false := comb_inStar5_succAbove_starEdge5_false m₁ q r₂ hqr
        exact this
      rw [iterStarDzDeriv_mul_of_pderiv_zero m₁ S' _ _ hdisj_v,
        iterStarDzDeriv_mul_of_pderiv_zero m₁ S' _ _ hdisj_u, hiter_up_gen] at hit
      have hS_eq : iterZDeriv S' (pderiv (Sum.inr (Sum.inl p))
          (pderiv (Sum.inr (Sum.inr r₁)) (pderiv (Sum.inr (Sum.inr r₂)) F))) =
          pderiv (Sum.inr (Sum.inl p)) (iterZDeriv S F) := by
        rw [iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm,
          ← iterZDeriv_insert_mem (show r₂ ∉ S' by simp [S']),
          ← iterZDeriv_insert_mem (show r₁ ∉ insert r₂ S' by simp [S', hr₁_ne_r₂])]
        congr 2; ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
        by_cases h1 : x = r₁
        · subst h1; simp [hr₁S]
        · by_cases h2 : x = r₂
          · subst h2; simp [hr₂S]
          · simp [h1, h2]
      rw [hS_eq] at hit
      have hGu_ne : zPoly (pderiv (Sum.inr (slot5 (m₁.succAbove r₁) (m₁.succAbove r₂))) P₀) (m₁.succAbove r₁) ≠ 0 :=
        (zPoly_eq_zero_iff _ _).not.mpr ((hQZ_iff _).mp hsvu_QZ)
      have hGv_ne : zPoly (pderiv (Sum.inr (slot5 (m₁.succAbove r₂) (m₁.succAbove r₁))) P₀) (m₁.succAbove r₂) ≠ 0 :=
        (zPoly_eq_zero_iff _ _).not.mpr ((hQZ_iff _).mp hsuv_QZ)
      have hP_ne : (∏ q ∈ S', zPoly (pderiv (Sum.inr (slot5 (m₁.succAbove q) m₁)) P₀) (m₁.succAbove q)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
        have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
        have hq1 : q ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1
        have hq2 : q ≠ r₂ := (Finset.mem_erase.mp hq).1
        exact (zPoly_eq_zero_iff _ _).not.mpr ((hQZ_iff _).mp (hS'_QZ q hqS hq1 hq2).1)
      have hup0 : upperPoly P₀ (pderiv (Sum.inr (Sum.inl p)) (iterZDeriv S F)) m₁ = 0 := by
        have h1 := (mul_eq_zero.mp hit).resolve_right hGv_ne
        have h2 := (mul_eq_zero.mp h1).resolve_right hGu_ne
        exact (mul_eq_zero.mp h2).resolve_right hP_ne
      have hnoZ : ∀ r : Fin 4, (pderiv (Sum.inr (Sum.inl p)) (iterZDeriv S F)).degreeOf (Sum.inr (Sum.inr r)) = 0 := fun r ↦ by
        rw [degreeOf_eq_zero_iff_pderiv_eq_zero, pderiv_comm_gen,
          (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp (iterZDeriv_noZ_of_card_eq hlek hSc r), map_zero]
      exact (upperPoly_eq_zero_iff_of_noZ P₀ m₁ hnoZ).mp hup0
    -- Step B: For EACH `m ∈ {m₁, m₂}`, derive the pure 3-term equation
    -- `pureUpper m F_S * G_u * G_v + pureUpper m H₁_noZ * G_u + pureUpper m H₂_noZ * G_v = 0`!
    have hthree_at : ∀ (m : Fin 5),
        (slot5 (m.succAbove r₁) (m.succAbove r₂) ∈ QZ) →
        (slot5 (m.succAbove r₂) (m.succAbove r₁) ∈ QZ) →
        (∀ q ∈ S, q ≠ r₁ → q ≠ r₂ → slot5 (m.succAbove q) m ∈ QZ) →
        (∀ w : Fin 4, w ∉ S → slot5 (m.succAbove w) m ∈ QZ ∨
          (iterZDeriv (insert w (S.erase r₂)) F = 0 ∧ iterZDeriv (insert w (S.erase r₁)) F = 0)) →
        eval₂ C (pureUpperMap m) (iterZDeriv S F) *
            zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₁) (m.succAbove r₂))) P₀) (m.succAbove r₁) *
            zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₂) (m.succAbove r₁))) P₀) (m.succAbove r₂) +
          eval₂ C (pureUpperMap m) H₁_noZ *
            zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₁) (m.succAbove r₂))) P₀) (m.succAbove r₁) +
          eval₂ C (pureUpperMap m) H₂_noZ *
            zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₂) (m.succAbove r₁))) P₀) (m.succAbove r₂) = 0 := by
      intro m hmu hmv hmS' hmW
      set Gu := zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₁) (m.succAbove r₂))) P₀) (m.succAbove r₁)
      set Gv := zPoly (pderiv (Sum.inr (slot5 (m.succAbove r₂) (m.succAbove r₁))) P₀) (m.succAbove r₂)
      have hsq := pderiv_inr_sq_upperPoly_eq_zero hP₀_MA hF_MA hinv m (upEdge5 m p)
      rw [pderiv_inr_upEdge5_sq_upperPoly hP₀_MA hF_MA m p] at hsq
      have hsq' := (mul_eq_zero.mp hsq).resolve_left h2ne
      have hit := congrArg (iterStarDzDeriv m S') hsq'
      rw [iterStarDzDeriv_zero, iterStarDzDeriv_add, iterStarDzDeriv_add] at hit
      have hdisj_u : ∀ q ∈ S', pderiv (Sum.inr (starEdge5 m q)) Gu = 0 := by
        intro q hq; have hqr : q ≠ r₁ := fun h ↦ by subst h; simp [S'] at hq
        refine pderiv_inr_zPoly_eq_zero ?_ _
        have : inStar5 (m.succAbove r₁) (starEdge5 m q) = false := comb_inStar5_succAbove_starEdge5_false m q r₁ hqr
        exact this
      have hdisj_v : ∀ q ∈ S', pderiv (Sum.inr (starEdge5 m q)) Gv = 0 := by
        intro q hq; have hqr : q ≠ r₂ := fun h ↦ by subst h; simp [S'] at hq
        refine pderiv_inr_zPoly_eq_zero ?_ _
        have : inStar5 (m.succAbove r₂) (starEdge5 m q) = false := comb_inStar5_succAbove_starEdge5_false m q r₂ hqr
        exact this
      rw [iterStarDzDeriv_mul_of_pderiv_zero m S' _ Gu hdisj_u,
        iterStarDzDeriv_mul_of_pderiv_zero m S' _ Gv hdisj_v,
        iterStarDzDeriv_mul_of_pderiv_zero m S' _ Gv hdisj_v,
        iterStarDzDeriv_mul_of_pderiv_zero m S' _ Gu hdisj_u,
        hiter_up_gen, hiter_up_gen, hiter_up_gen] at hit
      have hP_ne : (∏ q ∈ S', zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
        have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
        have hq1 : q ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1
        have hq2 : q ≠ r₂ := (Finset.mem_erase.mp hq).1
        exact (zPoly_eq_zero_iff _ _).not.mpr ((hQZ_iff _).mp (hmS' q hqS hq1 hq2))
      have hfact : (upperPoly P₀ R₁ m * Gu + upperPoly P₀ R₂ m * Gv +
          upperPoly P₀ (iterZDeriv S F) m * Gu * Gv) *
          (∏ q ∈ S', zPoly (pderiv (Sum.inr (slot5 (m.succAbove q) m)) P₀) (m.succAbove q)) = 0 := by
        have hS12 : iterZDeriv S' (pderiv (Sum.inr (Sum.inr r₁)) (pderiv (Sum.inr (Sum.inr r₂)) F)) = iterZDeriv S F := by
          rw [iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm,
            ← iterZDeriv_insert_mem (show r₂ ∉ S' by simp [S']),
            ← iterZDeriv_insert_mem (show r₁ ∉ insert r₂ S' by simp [S', hr₁_ne_r₂])]
          congr 1; ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
          by_cases h1 : x = r₁
          · subst h1; simp [hr₁S]
          · by_cases h2 : x = r₂
            · subst h2; simp [hr₂S]
            · simp [h1, h2]
        rw [← hS12]; dsimp only [R₁, R₂, Gu, Gv] at hit ⊢; linear_combination hit
      have hmain : upperPoly P₀ R₁ m * Gu + upperPoly P₀ R₂ m * Gv +
          eval₂ C (pureUpperMap m) (iterZDeriv S F) * Gu * Gv = 0 := by
        have h := (mul_eq_zero.mp hfact).resolve_right hP_ne
        rw [upperPoly_eq_pureUpper_of_noZ P₀ m (iterZDeriv_noZ_of_card_eq hlek hSc)] at h; exact h
      -- Expand `R₁` and `R₂` via `hR_split`!
      have hR1_z := hR_zDeg r₁ hr₁S
      have hR2_z := hR_zDeg r₂ hr₂S
      have hR_pd_inS : ∀ w ∈ S, pderiv (Sum.inr (Sum.inr w)) R₁ = 0 ∧ pderiv (Sum.inr (Sum.inr w)) R₂ = 0 := by
        intro w hw
        have hkill_pair : ∀ (r : Fin 4) (hr : r = r₁ ∨ r = r₂),
            pderiv (Sum.inr (Sum.inr w)) (iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F))) = 0 := by
          intro r hr
          by_cases hwr : w = r
          · subst hwr; rw [← iterZDeriv_pderiv_comm, pderiv_comm_gen (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl p)),
              (degreeOf_le_one_iff_pderiv_sq_eq_zero _ F).mp (hF_MA _), map_zero, show iterZDeriv S' (0 : MvPolynomial Var14 K) = 0 by
                unfold iterZDeriv; split_ifs <;> simp]
          · by_cases hwS' : w ∈ S'
            · have hno : (iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F))).degreeOf (Sum.inr (Sum.inr w)) = 0 := by
                rw [degreeOf_eq_zero_iff_pderiv_eq_zero]
                have hcomm : pderiv (Sum.inr (Sum.inr w)) (iterZDeriv S' (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F))) =
                    iterZDeriv (S'.erase w) (pderiv (Sum.inr (Sum.inr w)) (pderiv (Sum.inr (Sum.inr w)) (pderiv (Sum.inr (Sum.inl p)) (pderiv (Sum.inr (Sum.inr r)) F)))) := by
                  conv_lhs => rw [← Finset.insert_erase hwS', iterZDeriv_insert_mem (Finset.notMem_erase w S')]
                  rw [← iterZDeriv_pderiv_comm, ← iterZDeriv_pderiv_comm]
                rw [hcomm, (degreeOf_le_one_iff_pderiv_sq_eq_zero _ _).mp (hpd_MA _ _ (hpd_MA _ _ hF_MA) _)]
                unfold iterZDeriv; split_ifs <;> simp
              exact (degreeOf_eq_zero_iff_pderiv_eq_zero _ _).mp hno
            · -- `w ∈ S, w ≠ r, w ∉ S'` ⇒ `{r, w} = {r₁, r₂}`!
              have hT_eq : insert w (insert r S') = S := by
                ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
                rcases hr with hr1 | hr2
                · have hwr2 : w = r₂ := by
                    by_contra hne; exact hwS' (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hr1 ▸ hwr, hw⟩⟩)
                  by_cases h1 : x = r₁
                  · subst h1; simp [hr1, hr₁S]
                  · by_cases h2 : x = r₂
                    · subst h2; simp [hwr2, hr₂S]
                    · simp [hr1, hwr2, h1, h2]
                · have hwr1 : w = r₁ := by
                    by_contra hne; exact hwS' (Finset.mem_erase.mpr ⟨hr2 ▸ hwr, Finset.mem_erase.mpr ⟨hne, hw⟩⟩)
                  by_cases h1 : x = r₁
                  · subst h1; simp [hwr1, hr₁S]
                  · by_cases h2 : x = r₂
                    · subst h2; simp [hr2, hr₂S]
                    · simp [hr2, hwr1, h1, h2]
              rw [← iterZDeriv_pderiv_comm, pderiv_comm_gen (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl p)),
                iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm, ← iterZDeriv_insert_mem (show w ∉ S' from hwS'),
                iterZDeriv_pderiv_comm,
                ← iterZDeriv_insert_mem (show r ∉ insert w S' by
                  simp only [Finset.mem_insert, not_or]; refine ⟨Ne.symm hwr, ?_⟩
                  rcases hr with rfl | rfl <;> simp [S'])]
              have hsw : insert r (insert w S') = S := by rw [Finset.insert_comm, hT_eq]
              rw [hsw]; exact hdpFS
        exact ⟨hkill_pair r₁ (Or.inl rfl), hkill_pair r₂ (Or.inr rfl)⟩
      -- Expand `upperPoly P₀ R₁ m * Gu + upperPoly P₀ R₂ m * Gv`!
      have hup_R : ∀ (R : MvPolynomial Var14 K), (∀ s ∈ R.support, zDeg14 s ≤ 1) →
          (∀ w ∈ S, pderiv (Sum.inr (Sum.inr w)) R = 0) →
          upperPoly P₀ R m = eval₂ C (pureUpperMap m) (killZ R) +
            ∑ w ∈ Finset.univ.filter (· ∉ S),
              zPoly P₀ (m.succAbove w) * eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R) := by
        intro R hRz hRinS
        have h1 : upperPoly P₀ R m = upperPoly P₀ (killZ R) m +
            ∑ w : Fin 4, zPoly P₀ (m.succAbove w) * upperPoly P₀ (pderiv (Sum.inr (Sum.inr w)) R) m := by
          conv_lhs => rw [hR_split R hRz]
          unfold upperPoly
          rw [eval₂_add, eval₂_sum]
          congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [eval₂_mul, eval₂_X]; rfl
        rw [h1, upperPoly_eq_pureUpper_of_noZ P₀ m (hkillZ_noZ R)]
        congr 1
        rw [← Finset.sum_subset (Finset.filter_subset (fun w : Fin 4 ↦ w ∉ S) Finset.univ)]
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hpd_noZ : ∀ q : Fin 4, (pderiv (Sum.inr (Sum.inr w)) R).degreeOf (Sum.inr (Sum.inr q)) = 0 := by
            intro q; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
            have hle := hRz _ (mem_support_iff.mpr (left_ne_zero_of_mul hne))
            have hadd : zDeg14 (s + Finsupp.single (Sum.inr (Sum.inr w)) 1) = zDeg14 s + 1 := by
              unfold zDeg14; simp only [Finsupp.add_apply, Finset.sum_add_distrib]; congr 1
              rw [Finset.sum_eq_single w]
              · simp
              · intro x _ hne'
                simp [Finsupp.single_eq_of_ne (show (Sum.inr (Sum.inr x) : Var14) ≠ Sum.inr (Sum.inr w) from fun h ↦ hne' (Sum.inr.inj (Sum.inr.inj h)))]
              · intro h; exact absurd (Finset.mem_univ w) h
            have hs0 : zDeg14 s = 0 := by omega
            have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (s (Sum.inr (Sum.inr x)))) (Finset.mem_univ q)
            unfold zDeg14 at hs0; omega
          rw [upperPoly_eq_pureUpper_of_noZ P₀ m hpd_noZ]
        · intro w _ hw
          have hwS : w ∈ S := by simpa using hw
          unfold upperPoly; rw [hRinS w hwS, eval₂_zero, mul_zero]
      rw [hup_R R₁ hR1_z (fun w hw ↦ (hR_pd_inS w hw).1),
        hup_R R₂ hR2_z (fun w hw ↦ (hR_pd_inS w hw).2)] at hmain
      have hmain2 : (eval₂ C (pureUpperMap m) (iterZDeriv S F) * Gu * Gv +
          eval₂ C (pureUpperMap m) H₁_noZ * Gu + eval₂ C (pureUpperMap m) H₂_noZ * Gv) +
          ∑ w ∈ Finset.univ.filter (· ∉ S),
            zPoly P₀ (m.succAbove w) *
              (eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₁) * Gu +
               eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₂) * Gv) = 0 := by
        dsimp only [H₁_noZ, H₂_noZ]
        have hdist : (∑ w ∈ Finset.univ.filter (· ∉ S), zPoly P₀ (m.succAbove w) * eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₁)) * Gu +
            (∑ w ∈ Finset.univ.filter (· ∉ S), zPoly P₀ (m.succAbove w) * eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₂)) * Gv =
            ∑ w ∈ Finset.univ.filter (· ∉ S), zPoly P₀ (m.succAbove w) *
              (eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₁) * Gu +
               eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₂) * Gv) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        linear_combination hmain - hdist
      -- Kill EVERY `w ∉ S` term in the sum!
      have hkill_sum : ∑ w ∈ Finset.univ.filter (· ∉ S),
          zPoly P₀ (m.succAbove w) *
            (eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₁) * Gu +
             eval₂ C (pureUpperMap m) (pderiv (Sum.inr (Sum.inr w)) R₂) * Gv) = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw_notS : w ∉ S := (Finset.mem_filter.mp hw).2
        rcases hmW w hw_notS with hwQZ | ⟨hw1, hw2⟩
        · -- Differentiate `hmain2` by `starEdge5 m w`!
          have hd := congrArg (pderiv (Sum.inr (starEdge5 m w))) hmain2
          rw [map_zero, map_add, map_add, map_add, map_sum] at hd
          have hpu0 : ∀ A : MvPolynomial Var14 K, pderiv (Sum.inr (starEdge5 m w)) (eval₂ C (pureUpperMap m) A) = 0 :=
            fun A ↦ pderiv_inr_pureUpper_eq_zero m (inStar5_starEdge5 m w) A
          have hGu0 : pderiv (Sum.inr (starEdge5 m w)) Gu = 0 := by
            have hwr : w ≠ r₁ := fun h ↦ hw_notS (h ▸ hr₁S)
            refine pderiv_inr_zPoly_eq_zero ?_ _
            have : inStar5 (m.succAbove r₁) (starEdge5 m w) = false := comb_inStar5_succAbove_starEdge5_false m w r₁ hwr
            exact this
          have hGv0 : pderiv (Sum.inr (starEdge5 m w)) Gv = 0 := by
            have hwr : w ≠ r₂ := fun h ↦ hw_notS (h ▸ hr₂S)
            refine pderiv_inr_zPoly_eq_zero ?_ _
            have : inStar5 (m.succAbove r₂) (starEdge5 m w) = false := comb_inStar5_succAbove_starEdge5_false m w r₂ hwr
            exact this
          have hz_other : ∀ w' : Fin 4, w' ≠ w → pderiv (Sum.inr (starEdge5 m w)) (zPoly P₀ (m.succAbove w')) = 0 := by
            intro w' hne; refine pderiv_inr_zPoly_eq_zero ?_ _
            have : inStar5 (m.succAbove w') (starEdge5 m w) = false := comb_inStar5_succAbove_starEdge5_false m w w' hne.symm
            exact this
          have hz_self : pderiv (Sum.inr (starEdge5 m w)) (zPoly P₀ (m.succAbove w)) =
              zPoly (pderiv (Sum.inr (slot5 (m.succAbove w) m)) P₀) (m.succAbove w) := by
            have he : starEdge5 m w = starEdge5 (m.succAbove w) (slot5 (m.succAbove w) m) := comb_starEdge5_symm_succAbove m w
            rw [he, pderiv_inr_starEdge5_zPoly]
          simp only [map_add, Derivation.leibniz, smul_eq_mul, hpu0, hGu0, hGv0, mul_zero, zero_mul, add_zero, zero_add] at hd
          rw [Finset.sum_eq_single w] at hd
          · rw [hz_self] at hd
            have hGw_ne : zPoly (pderiv (Sum.inr (slot5 (m.succAbove w) m)) P₀) (m.succAbove w) ≠ 0 :=
              (zPoly_eq_zero_iff _ _).not.mpr ((hQZ_iff _).mp hwQZ)
            have hlin0 := (mul_eq_zero.mp hd).resolve_right hGw_ne
            rw [hlin0, mul_zero]
          · intro w' _ hne; rw [hz_other w' hne, mul_zero]
          · intro hnot; exact absurd hw hnot
        · -- `iterZDeriv (insert w (S.erase r₂)) F = 0` and `iterZDeriv (insert w (S.erase r₁)) F = 0`!
          have h1 : pderiv (Sum.inr (Sum.inr w)) R₁ = 0 := by
            dsimp only [R₁]
            rw [← iterZDeriv_pderiv_comm, pderiv_comm_gen (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl p)),
              iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm,
              ← iterZDeriv_insert_mem (show w ∉ S' from fun h ↦ hw_notS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))),
              iterZDeriv_pderiv_comm,
              ← iterZDeriv_insert_mem (show r₁ ∉ insert w S' by simp [S', show r₁ ≠ w from fun h ↦ hw_notS (h ▸ hr₁S)])]
            have hset : insert r₁ (insert w S') = insert w (S.erase r₂) := by
              ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : x = r₁
              · rw [h1]; simp [hr₁S, hr₁_ne_r₂]
              · by_cases h2 : x = r₂
                · rw [h2]; simp [hr₁_ne_r₂.symm, show r₂ ≠ w from fun h ↦ hw_notS (h ▸ hr₂S)]
                · by_cases h3 : x = w <;> simp [h1, h2, h3]
            rw [hset, hw1, map_zero]
          have h2 : pderiv (Sum.inr (Sum.inr w)) R₂ = 0 := by
            dsimp only [R₂]
            rw [← iterZDeriv_pderiv_comm, pderiv_comm_gen (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl p)),
              iterZDeriv_pderiv_comm, iterZDeriv_pderiv_comm,
              ← iterZDeriv_insert_mem (show w ∉ S' from fun h ↦ hw_notS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))),
              iterZDeriv_pderiv_comm,
              ← iterZDeriv_insert_mem (show r₂ ∉ insert w S' by simp [S', hr₁_ne_r₂.symm, show r₂ ≠ w from fun h ↦ hw_notS (h ▸ hr₂S)])]
            have hset : insert r₂ (insert w S') = insert w (S.erase r₁) := by
              ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : x = r₁
              · rw [h1]; simp [hr₁_ne_r₂, show r₁ ≠ w from fun h ↦ hw_notS (h ▸ hr₁S)]
              · by_cases h2 : x = r₂
                · rw [h2]; simp [hr₂S, hr₁_ne_r₂.symm]
                · by_cases h3 : x = w <;> simp [h1, h2, h3]
            rw [hset, hw2, map_zero]
          rw [h1, h2, eval₂_zero, zero_mul, zero_add, zero_mul, mul_zero]
      rw [hkill_sum, add_zero] at hmain2; exact hmain2
    -- Apply `hthree_at` at BOTH `m₁` and `m₂`, and finish with `three_term_subDeg_kill`!
    have heq1 := hthree_at m₁ hsvu_QZ hsuv_QZ (fun q hq h1 h2 ↦ (hS'_QZ q hq h1 h2).1)
      (fun w hw ↦ (hW_kill w hw).imp (fun h ↦ h.1) id)
    have heq2 := hthree_at m₂ (hsvu_eq ▸ hsvu_QZ) (hsuv_eq ▸ hsuv_QZ) (fun q hq h1 h2 ↦ (hS'_QZ q hq h1 h2).2)
      (fun w hw ↦ (hW_kill w hw).imp (fun h ↦ h.2) id)
    set g₁ := pderiv (Sum.inr (slot5 (m₁.succAbove r₁) (m₁.succAbove r₂))) P₀
    set g₂ := pderiv (Sum.inr (slot5 (m₁.succAbove r₂) (m₁.succAbove r₁))) P₀
    have hg1 := hG_props _ hsvu_QZ
    have hg2 := hG_props _ hsuv_QZ
    have hpos_u : 1 ≤ subDeg (dyK5Set m₁) (zPoly g₁ (m₁.succAbove r₁)) ∨
        1 ≤ subDeg (dyK5Set m₂) (zPoly g₁ (m₂.succAbove r₁)) := by
      rw [subDeg_dyK5Set_zPoly m₁ (m₁.succAbove r₁) (Fin.succAbove_ne m₁ r₁).symm g₁,
        subDeg_dyK5Set_zPoly m₂ (m₂.succAbove r₁) (Fin.succAbove_ne m₂ r₁).symm g₁]
      exact exists_pos_oppPairSet_of_eval_const_one hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2 hsu_ne
    have hpos_v : 1 ≤ subDeg (dyK5Set m₁) (zPoly g₂ (m₁.succAbove r₂)) ∨
        1 ≤ subDeg (dyK5Set m₂) (zPoly g₂ (m₂.succAbove r₂)) := by
      rw [subDeg_dyK5Set_zPoly m₁ (m₁.succAbove r₂) (Fin.succAbove_ne m₁ r₂).symm g₂,
        subDeg_dyK5Set_zPoly m₂ (m₂.succAbove r₂) (Fin.succAbove_ne m₂ r₂).symm g₂]
      exact exists_pos_oppPairSet_of_eval_const_one hg2.1 hg2.2.1 hg2.2.2.1 hg2.2.2.2 hsv_ne
    have hFS_noZ := iterZDeriv_noZ_of_card_eq hlek hSc
    have hH1_noZ := hkillZ_noZ R₁
    have hH2_noZ := hkillZ_noZ R₂
    have htk1 := three_term_subDeg_kill (dyK5Set m₁)
      (subDeg_dyK5Set_pureUpper_eq_zero m₁ hFS_noZ)
      (subDeg_dyK5Set_pureUpper_eq_zero m₁ hH1_noZ)
      (subDeg_dyK5Set_pureUpper_eq_zero m₁ hH2_noZ)
      ((zPoly_eq_zero_iff _ _).not.mpr hg1.1) ((zPoly_eq_zero_iff _ _).not.mpr hg2.1) heq1
    have htk2 := three_term_subDeg_kill (dyK5Set m₂)
      (subDeg_dyK5Set_pureUpper_eq_zero m₂ hFS_noZ)
      (subDeg_dyK5Set_pureUpper_eq_zero m₂ hH1_noZ)
      (subDeg_dyK5Set_pureUpper_eq_zero m₂ hH2_noZ)
      ((zPoly_eq_zero_iff _ _).not.mpr hg1.1) ((zPoly_eq_zero_iff _ _).not.mpr hg2.1)
      (by rwa [← hsvu_eq, ← hsuv_eq] at heq2)
    have hFS_of_pu : ∀ (m : Fin 5), eval₂ C (pureUpperMap m) (iterZDeriv S F) = 0 → iterZDeriv S F = 0 := by
      intro m hpu; rw [← upperPoly_eq_pureUpper_of_noZ P₀ m hFS_noZ, upperPoly_eq_zero_iff_of_noZ P₀ m hFS_noZ] at hpu; exact hpu
    by_cases hu1 : 1 ≤ subDeg (dyK5Set m₁) (zPoly g₁ (m₁.succAbove r₁))
    · by_cases hv1 : 1 ≤ subDeg (dyK5Set m₁) (zPoly g₂ (m₁.succAbove r₂))
      · exact hFS_of_pu m₁ (htk1.1 hu1 hv1)
      · have hv10 : subDeg (dyK5Set m₁) (zPoly g₂ (m₁.succAbove r₂)) = 0 := by omega
        have hv2 : 1 ≤ subDeg (dyK5Set m₂) (zPoly g₂ (m₂.succAbove r₂)) := hpos_v.resolve_left hv1
        by_cases hu2 : 1 ≤ subDeg (dyK5Set m₂) (zPoly g₁ (m₂.succAbove r₁))
        · exact hFS_of_pu m₂ (htk2.1 hu2 hv2)
        · have hu20 : subDeg (dyK5Set m₂) (zPoly g₁ (m₂.succAbove r₁)) = 0 := by omega
          have hH1_up2 := (htk2.2.1 hu20 hv2).1
          have hH1_0 : killZ R₁ = 0 := by
            rw [← upperPoly_eq_pureUpper_of_noZ P₀ m₂ hH1_noZ, upperPoly_eq_zero_iff_of_noZ P₀ m₂ hH1_noZ] at hH1_up2; exact hH1_up2
          have hH1_eq := (htk1.2.2 hu1 hv10).2
          rw [hH1_0, eval₂_zero] at hH1_eq
          have hmul0 : eval₂ C (pureUpperMap m₁) (iterZDeriv S F) * zPoly g₂ (m₁.succAbove r₂) = 0 :=
            neg_eq_zero.mp hH1_eq.symm
          exact hFS_of_pu m₁ ((mul_eq_zero.mp hmul0).resolve_right ((zPoly_eq_zero_iff _ _).not.mpr hg2.1))
    · have hu10 : subDeg (dyK5Set m₁) (zPoly g₁ (m₁.succAbove r₁)) = 0 := by omega
      have hu2 : 1 ≤ subDeg (dyK5Set m₂) (zPoly g₁ (m₂.succAbove r₁)) := hpos_u.resolve_left hu1
      by_cases hv2 : 1 ≤ subDeg (dyK5Set m₂) (zPoly g₂ (m₂.succAbove r₂))
      · exact hFS_of_pu m₂ (htk2.1 hu2 hv2)
      · have hv20 : subDeg (dyK5Set m₂) (zPoly g₂ (m₂.succAbove r₂)) = 0 := by omega
        have hv1 : 1 ≤ subDeg (dyK5Set m₁) (zPoly g₂ (m₁.succAbove r₂)) := hpos_v.resolve_right hv2
        have hH2_up2 := (htk2.2.2 hu2 hv20).1
        have hH2_0 : killZ R₂ = 0 := by
          rw [← upperPoly_eq_pureUpper_of_noZ P₀ m₂ hH2_noZ, upperPoly_eq_zero_iff_of_noZ P₀ m₂ hH2_noZ] at hH2_up2; exact hH2_up2
        have hH2_eq := (htk1.2.1 hu10 hv1).2
        rw [hH2_0, eval₂_zero] at hH2_eq
        have hmul0 : eval₂ C (pureUpperMap m₁) (iterZDeriv S F) * zPoly g₁ (m₁.succAbove r₁) = 0 :=
          neg_eq_zero.mp hH2_eq.symm
        exact hFS_of_pu m₁ ((mul_eq_zero.mp hmul0).resolve_right ((zPoly_eq_zero_iff _ _).not.mpr hg1.1))
  -- Now kill ALL `S` with `S.card = k`:
  -- First kill every `S` EXCEPT the two mirror exceptions `(QZ = {0,1,3}, S = {1,3})` and `(QZ = {0,2,3}, S = {0,2})`!
  have hkill_normal : ∀ (S : Finset (Fin 4)), S.card = k →
      ¬ (QZ = {0, 1, 3} ∧ S = {1, 3}) → ¬ (QZ = {0, 2, 3} ∧ S = {0, 2}) → iterZDeriv S F = 0 := by
    intro S hSc hne1 hne2
    by_cases hsub : S ⊆ QZ
    · obtain ⟨r₁, r₂, m₁, m₂, hr₁₂, hr₁S, hr₂S, hm₁₂, hsvu_eq, hsuv_eq, hsvu_QZ, hsuv_QZ, hsu_ne, hsv_ne, hall⟩ :=
        witness_table_inQZ QZ S hsub (hSc.symm ▸ hk) hne1 hne2
      refine hkill_core S hSc r₁ r₂ hr₁₂ hr₁S hr₂S m₁ m₂ hm₁₂ hsvu_eq hsuv_eq hsvu_QZ hsuv_QZ hsu_ne hsv_ne
        (fun q hq h1 h2 ↦ hall q (hsub hq) h1 h2) (fun w hw ↦ ?_)
      by_cases hwQZ : w ∈ QZ
      · exact Or.inl (hall w hwQZ (fun h ↦ hw (h ▸ hr₁S)) (fun h ↦ hw (h ▸ hr₂S)))
      · right
        have hw0 : pderiv (Sum.inr w) P₀ = 0 := by
          by_contra hne; exact hwQZ ((hQZ_iff w).mpr hne)
        have hc1 : (insert w (S.erase r₂)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hr₂S, hSc]; omega
        have hc2 : (insert w (S.erase r₁)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hr₁S, hSc]; omega
        exact ⟨hoff _ hc1 ⟨w, Finset.mem_insert_self _ _, hw0⟩, hoff _ hc2 ⟨w, Finset.mem_insert_self _ _, hw0⟩⟩
    · obtain ⟨q, hqS, hqnot⟩ := Finset.not_subset.mp hsub
      have hq0 : pderiv (Sum.inr q) P₀ = 0 := by by_contra hne; exact hqnot ((hQZ_iff q).mpr hne)
      exact hoff S hSc ⟨q, hqS, hq0⟩
  -- Finally handle any `S` (including the 2 mirror exceptions, where `w = 0` or `w = 3` is ALREADY killed by `hkill_normal`!)
  intro S hSc
  by_cases h1 : QZ = {0, 1, 3} ∧ S = {1, 3}
  · obtain ⟨hQZ, hS⟩ := h1
    subst hS
    have hk2 : k = 2 := by simpa using hSc.symm
    have h01 : iterZDeriv ({0, 1} : Finset (Fin 4)) F = 0 :=
      hkill_normal {0, 1} (by simp [hk2]) (by intro h; exact absurd h.2 (by decide)) (by intro h; exact absurd h.2 (by decide))
    have h03 : iterZDeriv ({0, 3} : Finset (Fin 4)) F = 0 :=
      hkill_normal {0, 3} (by simp [hk2]) (by intro h; exact absurd h.2 (by decide)) (by intro h; exact absurd h.2 (by decide))
    refine hkill_core {1, 3} hSc 1 3 (by decide) (by decide) (by decide) 2 3 (by decide)
      (by decide) (by decide) (by rw [hQZ]; decide) (by rw [hQZ]; decide) (by decide) (by decide)
      (fun q hq h1' h2' ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> contradiction) (fun w hw ↦ ?_)
    fin_cases w
    · right
      change iterZDeriv (insert (0 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 3)) F = 0 ∧
        iterZDeriv (insert (0 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 1)) F = 0
      have he1 : insert (0 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 3) = {0, 1} := by decide
      have he2 : insert (0 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 1) = {0, 3} := by decide
      rw [he1, he2]; exact ⟨h01, h03⟩
    · exact absurd (by decide) hw
    · right
      change iterZDeriv (insert (2 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 3)) F = 0 ∧
        iterZDeriv (insert (2 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 1)) F = 0
      have h20 : pderiv (Sum.inr (2 : Fin 4)) P₀ = 0 := by
        by_contra hne; have : (2 : Fin 4) ∈ QZ := (hQZ_iff 2).mpr hne; rw [hQZ] at this; exact absurd this (by decide)
      have he1 : (insert (2 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 3)).card = k := by rw [hk2]; decide
      have he2 : (insert (2 : Fin 4) (({1, 3} : Finset (Fin 4)).erase 1)).card = k := by rw [hk2]; decide
      exact ⟨hoff _ he1 ⟨2, Finset.mem_insert_self _ _, h20⟩, hoff _ he2 ⟨2, Finset.mem_insert_self _ _, h20⟩⟩
    · exact absurd (by decide) hw
  · by_cases h2 : QZ = {0, 2, 3} ∧ S = {0, 2}
    · obtain ⟨hQZ, hS⟩ := h2
      subst hS
      have hk2 : k = 2 := by simpa using hSc.symm
      have h03 : iterZDeriv ({0, 3} : Finset (Fin 4)) F = 0 :=
        hkill_normal {0, 3} (by simp [hk2]) (by intro h; exact absurd h.2 (by decide)) (by intro h; exact absurd h.2 (by decide))
      have h23 : iterZDeriv ({2, 3} : Finset (Fin 4)) F = 0 :=
        hkill_normal {2, 3} (by simp [hk2]) (by intro h; exact absurd h.2 (by decide)) (by intro h; exact absurd h.2 (by decide))
      refine hkill_core {0, 2} hSc 0 2 (by decide) (by decide) (by decide) 1 2 (by decide)
        (by decide) (by decide) (by rw [hQZ]; decide) (by rw [hQZ]; decide) (by decide) (by decide)
        (fun q hq h1' h2' ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> contradiction) (fun w hw ↦ ?_)
      fin_cases w
      · exact absurd (by decide) hw
      · right
        change iterZDeriv (insert (1 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 2)) F = 0 ∧
          iterZDeriv (insert (1 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 0)) F = 0
        have h10 : pderiv (Sum.inr (1 : Fin 4)) P₀ = 0 := by
          by_contra hne; have : (1 : Fin 4) ∈ QZ := (hQZ_iff 1).mpr hne; rw [hQZ] at this; exact absurd this (by decide)
        have he1 : (insert (1 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 2)).card = k := by rw [hk2]; decide
        have he2 : (insert (1 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 0)).card = k := by rw [hk2]; decide
        exact ⟨hoff _ he1 ⟨1, Finset.mem_insert_self _ _, h10⟩, hoff _ he2 ⟨1, Finset.mem_insert_self _ _, h10⟩⟩
      · exact absurd (by decide) hw
      · right
        change iterZDeriv (insert (3 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 2)) F = 0 ∧
          iterZDeriv (insert (3 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 0)) F = 0
        have he1 : insert (3 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 2) = {0, 3} := by decide
        have he2 : insert (3 : Fin 4) (({0, 2} : Finset (Fin 4)).erase 0) = {2, 3} := by decide
        rw [he1, he2]; exact ⟨h03, h23⟩
    · exact hkill_normal S hSc h1 h2

/-- **Main Pure-Scalar Bi-Homogeneous Zero Theorem (`pure_scalar_dy_dz_eq_zero`):**
If `P₀ ∈ K[Var10]` is multiaffine, bi-homogeneous of positive `(dy, dz)`-degrees `(d₀, r₀)`,
and vanishes on `dy = const 1`, and `F ∈ K[Var14]` is multiaffine with:
1. every monomial of `F` with `zDeg = 0` has positive `Pair4`-degree (no pure-`star(i)` terms when `Z = 0`),
2. every monomial of `F` has `(star_dy, Pair4)`-degree ≥ 1 (i.e. `(P1)` kills pure-`Z` monomials),
3. `upperPoly P₀ F i = upperPoly P₀ F 0` for all `i : Fin 5`,
then **`F = 0`**! -/
theorem pure_scalar_dy_dz_eq_zero [CharZero K]
    {P₀ : MvPolynomial Var10 K} {F : MvPolynomial Var14 K}
    {d₀ r₀ : ℕ} (hd₀ : 1 ≤ d₀) (hr₀ : 1 ≤ r₀)
    (hP₀_ne : P₀ ≠ 0) (hP₀_MA : ∀ u, P₀.degreeOf u ≤ 1)
    (hP₀_dy : ∀ m ∈ P₀.support, ∑ p : Pair4, m (Sum.inl p) = d₀)
    (hP₀_dz : ∀ m ∈ P₀.support, ∑ q : Fin 4, m (Sum.inr q) = r₀)
    (hP₀_c1 : ∀ dz : Fin 4 → K,
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0)
    (hF_MA : ∀ u, F.degreeOf u ≤ 1)
    (hF_noPureStar : ∀ m ∈ F.support, zDeg14 m = 0 → ∃ p : Pair4, m (Sum.inr (Sum.inl p)) ≠ 0)
    (hF_P1 : ∀ m ∈ F.support, (∀ q, m (Sum.inl q) = 0) → (∀ p, m (Sum.inr (Sum.inl p)) = 0) → False)
    (hinv : ∀ i : Fin 5, upperPoly P₀ F i = upperPoly P₀ F 0) :
    F = 0 := by
  classical
  -- Prove by descending induction on `k` (`k = 4, 3, 2, 1, 0`) that `∀ m ∈ F.support, zDeg14 m ≤ k`!
  have hle_all : ∀ k : ℕ, (∀ m ∈ F.support, zDeg14 m ≤ k) → F = 0 := by
    intro k
    induction k with
    | zero =>
      intro hle0
      have hnoZ : ∀ q : Fin 4, F.degreeOf (Sum.inr (Sum.inr q)) = 0 := by
        intro q; rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        have h0 := hle0 m hm
        have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr (Sum.inr x)))) (Finset.mem_univ q)
        unfold zDeg14 at h0; omega
      have hMz : ∀ m ∈ F.support, ∃ p : Pair4, m (Sum.inr (Sum.inl p)) ≠ 0 :=
        fun m hm ↦ hF_noPureStar m hm (Nat.eq_zero_of_le_zero (hle0 m hm))
      exact pure_scalar_kmax0 hnoZ hMz hinv
    | succ k ih =>
      intro hles
      refine ih fun m hm ↦ ?_
      by_contra hgt
      have hmeq : zDeg14 m = k + 1 := by have := hles m hm; omega
      by_cases hk0 : k = 0
      · subst hk0
        have hpd0 := pure_scalar_kmax1 hd₀ hr₀ hP₀_ne hP₀_MA hP₀_dy hP₀_dz hP₀_c1 hF_MA hF_P1 hles hinv
        have hex : ∃ q : Fin 4, m (Sum.inr (Sum.inr q)) ≠ 0 := by
          by_contra hall; push Not at hall
          have : zDeg14 m = 0 := Finset.sum_eq_zero fun q _ ↦ hall q
          omega
        obtain ⟨q, hq⟩ := hex
        have hd0 := (degreeOf_eq_zero_iff_pderiv_eq_zero _ F).mpr (hpd0 q)
        exact hq (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hd0.le))
      · have hge2 : 2 ≤ k + 1 := by omega
        have hall0 := pure_scalar_kmax_ge2 hd₀ hr₀ hge2 hP₀_ne hP₀_MA hP₀_dy hP₀_dz hP₀_c1 hF_MA hles hinv
        let S : Finset (Fin 4) := Finset.univ.filter fun q ↦ m (Sum.inr (Sum.inr q)) = 1
        have hle1 : ∀ q : Fin 4, m (Sum.inr (Sum.inr q)) ≤ 1 :=
          fun q ↦ (monomial_le_degreeOf _ hm).trans (hF_MA _)
        have hSc : S.card = k + 1 := by
          have hsum : ∑ q : Fin 4, m (Sum.inr (Sum.inr q)) = S.card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have := hle1 q; split_ifs with h <;> omega
          unfold zDeg14 at hmeq; omega
        have hS0 := hall0 S hSc
        -- Show `coeff (m - ∑ q ∈ S, single (inr (inr q)) 1) (iterZDeriv S F) = coeff m F ≠ 0`, contradiction!
        have hcoeff_iter : ∀ (T : Finset (Fin 4)) (R : MvPolynomial Var14 K) (s : Var14 →₀ ℕ),
            (∀ q ∈ T, s (Sum.inr (Sum.inr q)) = 1) →
            (∀ q ∈ T, R.degreeOf (Sum.inr (Sum.inr q)) ≤ 1) →
            (iterZDeriv T R).coeff (s - ∑ q ∈ T, Finsupp.single (Sum.inr (Sum.inr q)) 1) = R.coeff s := by
          intro T R s hsT hRT
          have hstep : ∀ (q : Fin 4) (R' : MvPolynomial Var14 K) (t : Var14 →₀ ℕ),
              t (Sum.inr (Sum.inr q)) = 1 →
              (pderiv (Sum.inr (Sum.inr q)) R').coeff (t - Finsupp.single (Sum.inr (Sum.inr q)) 1) = R'.coeff t := by
            intro q R' t ht1
            rw [coeff_pderiv]
            have hadd : (t - Finsupp.single (Sum.inr (Sum.inr q)) 1) + Finsupp.single (Sum.inr (Sum.inr q)) 1 = t := by
              ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hu
              · subst hu; omega
              · simp
            have hs0 : ((t - Finsupp.single (Sum.inr (Sum.inr q)) 1 : Var14 →₀ ℕ)) (Sum.inr (Sum.inr q)) = 0 := by simp [ht1]
            rw [hadd, hs0]; simp
          -- Induct over `T` using `Finset.induction`!
          induction T using Finset.induction with
          | empty => simp [iterZDeriv]
          | @insert q T' hq ih =>
            rw [Finset.sum_insert hq, iterZDeriv_insert_mem hq, tsub_add_eq_tsub_tsub]
            have hq1 : ((s - ∑ x ∈ T', Finsupp.single (Sum.inr (Sum.inr x)) 1 : Var14 →₀ ℕ)) (Sum.inr (Sum.inr q)) = 1 := by
              have h0sum : (∑ x ∈ T', Finsupp.single (Sum.inr (Sum.inr x)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inr q)) = 0 := by
                rw [Finsupp.finsetSum_apply]; refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hne : (Sum.inr (Sum.inr x) : Var14) ≠ Sum.inr (Sum.inr q) := fun h ↦ hq (Sum.inr.inj (Sum.inr.inj h) ▸ hx)
                exact Finsupp.single_eq_of_ne hne.symm
              simp [Finsupp.tsub_apply, h0sum, hsT q (Finset.mem_insert_self q T')]
            rw [tsub_right_comm, hstep q _ _ hq1]
            exact ih (fun x hx ↦ hsT x (Finset.mem_insert_of_mem hx)) (fun x hx ↦ hRT x (Finset.mem_insert_of_mem hx))
        have hceq := hcoeff_iter S F m (fun q hq ↦ (Finset.mem_filter.mp hq).2) (fun q _ ↦ hF_MA _)
        rw [hS0, AddMonoidAlgebra.coeff_zero] at hceq
        exact mem_support_iff.mp hm hceq.symm
  -- Since `F` is multiaffine, every `m ∈ F.support` has `zDeg14 m ≤ 4`!
  refine hle_all 4 fun m hm ↦ ?_
  unfold zDeg14
  calc ∑ q : Fin 4, m (Sum.inr (Sum.inr q))
      ≤ ∑ _q : Fin 4, 1 := Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hm).trans (hF_MA _)
    _ = 4 := by simp

end PureScalarKill

end IntegrableSystems.BHCC.GlobalO1Branch2W2

