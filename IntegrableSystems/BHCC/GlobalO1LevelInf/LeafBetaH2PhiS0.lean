module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.JetProportional
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaLemma9
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaCaseBEmpty

/-!
# Leaf `(β)`, Hypothesis `H₂` (`y₀` dead on `S₁`): unconditional reductions (`LeafBetaH2PhiS0`)

Pure-kernel reductions for Target 2.2 (`H₂`: `y₀` dead on `S₁`, `P ≢ 0` on `S₁`) over ANY infinite
field `K` of arbitrary characteristic:

1. **`not_yDZero` and `not_yZero` (§8.1 Branch 1):** No `AllDegCandidate P` vanishes identically
   on `Y_D = {y₀ = y₁ = y₂ = y₃}` (nor on `Y = {y₁ = y₂ = y₃}`). Immediate via `complementPoly P`
   and `JetProportional.gapRegimeI1`.
2. **`exists_s1_classA_factor` (Class `(A)` factorization):** For every `AllDegCandidate P` with
   `y₀` dead on `S₁` and `rename s1Collapse4 (topASub P) ≠ 0`, `P|_{S₁} = hS * (α x + β)` with
   `hS ≠ 0`, `α ≠ 0`, `(α, β)` coprime, and `α.vars, β.vars ⊆ {w1Sub 1, w2Sub 1 2}` (`U, W` only).
3. **`s1_lambda23_clearTwoSlots_of_classAnc` (Proposition A3, `Λ₂₃`):** In Class `(A-nc)`
   (`α.vars.Nonempty ∨ β.vars.Nonempty`, i.e. nonconstant `S₁`-solve `f(U, W)`), `P` vanishes
   identically on `Λ₂₃ = H₂₃ ∩ {y₀ = y₁ = f(b, u₂)}`:
   `clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ R = 0` for `R ∈ {topASub P, topBSub P}`.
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

section LeafBetaH2PhiS0

variable {K : Type*} [Field K]

/-! ## 1. §8.1 Branch 1: `P ≢ 0` on `Y_D = {y₀ = y₁ = y₂ = y₃}` and `Y = {y₁ = y₂ = y₃}` -/

/-- **No `AllDegCandidate` vanishes identically on `Y_D = {y₀ = y₁ = y₂ = y₃}`.**
Under `complementPoly`, `Y_D` maps to `D = {u₀ = u₁ = u₂ = u₃}` (`InRegimeI1`), which is empty by
`JetProportional.gapRegimeI1`. -/
theorem not_yDZero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hY : ∀ x : Vertex 4 → K,
      (∀ v : Vertex 4, Cube.weight v = 3 → x v = x ![false, true, true, true]) → eval x P = 0) :
    False := by
  refine gapRegimeI1 (complementPoly P) (allDegCandidate_complementPoly h) fun y hy ↦ ?_
  rw [eval_complementPoly]
  refine hY (fun v ↦ y (vertexComplement v)) fun v hv ↦ ?_
  have hw1 : Cube.weight (vertexComplement v) = 1 := by
    have hsum := weight_vertexComplement v; omega
  have hc : vertexComplement (![false, true, true, true] : Vertex 4) =
      ![true, false, false, false] := by decide
  rw [hc]
  exact hy (vertexComplement v) hw1

/-- **§8.1 Branch 1 (`P ≢ 0` on `Y = {y₁ = y₂ = y₃}`).** Immediate specialization of `not_yDZero`. -/
theorem not_yZero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hY : ∀ x : Vertex 4 → K,
      (∀ v : Vertex 4, Cube.weight v = 3 → v ≠ ![false, true, true, true] →
        x v = x ![true, false, true, true]) → eval x P = 0) :
    False := by
  refine not_yDZero h fun x hx ↦ hY x fun v hv _ ↦ ?_
  have h1 : Cube.weight (![true, false, true, true] : Vertex 4) = 3 := by decide
  rw [hx v hv, hx _ h1]

/-! ## 2. Class `(A)` factorization on `S₁` when `y₀` is dead -/

/-- The two variables `{U, W} = {w1Sub 1, w2Sub 1 2}` of Class `(A)` on `S₁`. -/
def s1ClassAVars : Finset NonTop4 := {w1Sub 1, w2Sub 1 2 (by decide)}

private theorem s1_classA_partition : ∀ v : NonTop4, v ∈ s1ClassAVars ∨
    v ∉ Set.range s1Collapse4 ∨
    (v ∈ ({bSub, w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 0 3 (by decide),
      w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧
      ∀ y, s1Collapse4 y = v ↔ y = v) := by
  decide

private theorem rename_wronskianSub_eq_s1_h2 {P : MvPolynomial (Vertex 4) K}
    {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
    rename s1Collapse4 (wronskianSub P v) =
      pderiv v (rename s1Collapse4 (topASub P)) * rename s1Collapse4 (topBSub P) -
        rename s1Collapse4 (topASub P) * pderiv v (rename s1Collapse4 (topBSub P)) := by
  have hpd (R : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (pderiv v R) = pderiv v (rename s1Collapse4 R) := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    conv_lhs => rw [R.as_sum, map_sum, map_sum]
    conv_rhs => rw [R.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pderiv_monomial, rename_monomial, rename_monomial, pderiv_monomial]
    have hdv : (Finsupp.mapDomain s1Collapse4 d) v = d v := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
      · simp [hcvv]
      · intro x _ hxv
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ((hcv x).mp h) hxv)]
      · intro hv'; simp [Finsupp.notMem_support_iff.mp hv']
    rw [hdv]
    by_cases h0 : d v = 0
    · simp [h0]
    · congr 1
      refine congrArg monomial ?_
      have hadd : (d - Finsupp.single v 1) + Finsupp.single v 1 = d := by
        ext w
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp only [ite_true]; omega
        · simp [hw]
      have hmd : Finsupp.mapDomain s1Collapse4 d =
          Finsupp.mapDomain s1Collapse4 (d - Finsupp.single v 1) + Finsupp.single v 1 := by
        conv_lhs => rw [← hadd]
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcvv]
      rw [hmd, add_tsub_cancel_right]
  rw [wronskianSub, map_sub, map_mul, map_mul, hpd, hpd]

/-- **Class `(A)` factorization on `S₁`.** For every `AllDegCandidate P` over an infinite field
with `y₀` dead on `S₁` and `rename s1Collapse4 (topASub P) ≠ 0`, `P|_{S₁} = hS * (α x + β)` with
`(α, β)` coprime and `α, β ∈ K[U, W]` (`vars ⊆ s1ClassAVars`). -/
theorem exists_s1_classA_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0)
    (hAS : rename s1Collapse4 (topASub P) ≠ 0) :
    ∃ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 ∧ α ≠ 0 ∧
      rename s1Collapse4 (topASub P) = hS * α ∧
      rename s1Collapse4 (topBSub P) = hS * β ∧
      (∀ q, q ∣ α → q ∣ β → IsUnit q) ∧
      α.vars ⊆ s1ClassAVars ∧ β.vars ⊆ s1ClassAVars := by
  classical
  have hMA := h.multiAffine
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop⟩ :=
    exists_coprime_factor (rename s1Collapse4 (topASub P)) (rename s1Collapse4 (topBSub P)) hAS
  obtain ⟨hb, hu0, hw01, hw02, hw03, hy1, hy2, hy3⟩ := s1AllDead_of_dead_y0 h hy0
  have hdead_9 : ∀ v ∈ ({bSub, w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
      w2Sub 0 3 (by decide), w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4),
      rename s1Collapse4 (wronskianSub P v) = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb
    · exact hu0
    · exact hw01
    · exact hw02
    · exact hw03
    · exact hy0
    · exact hy1
    · exact hy2
    · exact hy3
  have hwron_fac {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      rename s1Collapse4 (wronskianSub P v) = -(hS ^ 2 * (α * pderiv v β - β * pderiv v α)) := by
    rw [rename_wronskianSub_eq_s1_h2 hcv, hAeq, hBeq, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hdeg_uncoll {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub P)).degreeOf v ≤ 1 ∧
        (rename s1Collapse4 (topBSub P)).degreeOf v ≤ 1 := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le
        (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v)
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le hMA v)
  have hall (v : NonTop4) (hv : v ∉ s1ClassAVars) : v ∉ α.vars ∧ v ∉ β.vars := by
    rcases s1_classA_partition v with h1 | h2 | ⟨hmem, hcv⟩
    · exact absurd h1 hv
    · have hnotA : v ∉ (rename s1Collapse4 (topASub P)).vars := fun hmem ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 _ hmem)
        exact h2 ⟨u, rfl⟩
      have hnotB : v ∉ (rename s1Collapse4 (topBSub P)).vars := fun hmem ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 _ hmem)
        exact h2 ⟨u, rfl⟩
      refine ⟨notMem_vars_of_dvd hAS ⟨hS, by rw [hAeq, mul_comm]⟩ hnotA, ?_⟩
      by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
      · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq.symm.trans hB0)).resolve_left hhS
        rw [hβ0, vars_0]; exact Finset.notMem_empty v
      · exact notMem_vars_of_dvd hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ hnotB
    · have hW0 : α * pderiv v β - β * pderiv v α = 0 := by
        have h1 := hdead_9 v hmem
        rw [hwron_fac hcv, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hhS)
      have hdeg := hdeg_uncoll hcv
      have hα1 : α.degreeOf v ≤ 1 :=
        (degreeOf_dvd_le hAS ⟨hS, by rw [hAeq, mul_comm]⟩ v).trans hdeg.1
      have hβ1 : β.degreeOf v ≤ 1 := by
        by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
        · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq.symm.trans hB0)).resolve_left hhS
          rw [hβ0]; simp
        · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ v).trans hdeg.2
      exact notMem_vars_of_coprime_wron_zero hα hcop hα1 hβ1 (sub_eq_zero.mp hW0)
  refine ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra hnot; exact (hall v hnot).1 hv
  · by_contra hnot; exact (hall v hnot).2 hv

/-! ## 3. Proposition A3 (`Λ₂₃`): `P ≡ 0` on `H₂₃ ∩ {y₀ = y₁ = f(b, u₂)}` in Class `(A-nc)` -/

/-- Coordinate shift from `S₁`'s `(U, W) = (w1Sub 1, w2Sub 1 2)` to `H₂₃`'s `(b, u₂) = (bSub, w1Sub 2)`. -/
def shiftS1ToH23 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then bSub
  else if v = w2Sub 1 2 (by decide) then w1Sub 2
  else v

/-- Inclusion of `NonTop4` into `InitialVertex 4` realizing upper `0` of `φ₁` (plus 3 disjoint
auxiliary vertices for `y₁, y₂, y₃` disjoint from `{w1Init 2, w2Init 2 3}`). -/
private def inclPhi1Up0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    phi1Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 1
  else if u = w3Sub 2 then w2Init 1 2 (by decide)
  else w2Init 1 3 (by decide)

private theorem inclPhi1Up0_inj_off_y0 : ∀ u v : NonTop4, u ≠ w3Sub 0 → v ≠ w3Sub 0 →
    inclPhi1Up0 u = inclPhi1Up0 v → u = v := by decide

private theorem inclPhi1Up0_ne_UW : ∀ u : NonTop4, u ≠ w3Sub 0 →
    inclPhi1Up0 u ≠ w1Init 2 ∧ inclPhi1Up0 u ≠ w2Init 2 3 (by decide) := by decide

private theorem phi1_lower1_UW :
    phi1Collapse5 (lowerInitSub 1 (w1Sub 1)) = w1Init 2 ∧
    phi1Collapse5 (lowerInitSub 1 (w2Sub 1 2 (by decide))) = w2Init 2 3 (by decide) := by decide

private theorem phi1_lower0_eq_lower1_UW : ∀ v ∈ s1ClassAVars,
    phi1Collapse5 (lowerInitSub 0 v) = phi1Collapse5 (lowerInitSub 1 v) := by decide

/-- Inclusion of `NonTop4` into `InitialVertex 4` realizing upper `2` of `φ₁` (for `Λ₂₃`). -/
private def inclPhi1Up2 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 then
    phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 1
  else w2Init 0 1 (by decide)

private def projPhi1Up2 (w : InitialVertex 4) : NonTop4 :=
  if w = w1Init 2 then bSub
  else if w = w2Init 0 2 (by decide) then w1Sub 0
  else if w = w2Init 1 2 (by decide) then w1Sub 1
  else if w = w2Init 2 3 (by decide) then w1Sub 2
  else if w = edgeY5 3 4 (by decide) then w2Sub 0 1 (by decide)
  else if w = edgeY5 1 4 (by decide) then w2Sub 0 2 (by decide)
  else if w = edgeY5 1 3 (by decide) then w2Sub 0 3 (by decide)
  else if w = edgeY5 0 4 (by decide) then w2Sub 1 2 (by decide)
  else if w = edgeY5 0 3 (by decide) then w2Sub 1 3 (by decide)
  else if w = edgeY5 0 1 (by decide) then w2Sub 2 3 (by decide)
  else if w = emptyInit then w3Sub 0
  else if w = w1Init 0 then w3Sub 1
  else if w = w1Init 1 then w3Sub 2
  else if w = w2Init 0 1 (by decide) then w3Sub 3
  else bSub

private theorem projPhi1Up2_incl : ∀ u : NonTop4,
    projPhi1Up2 (inclPhi1Up2 u) = pairCollapse23 u := by decide

private theorem projPhi1Up2_lower1 : ∀ v ∈ s1ClassAVars,
    projPhi1Up2 (phi1Collapse5 (lowerInitSub 1 v)) = shiftS1ToH23 v := by decide

private theorem upSlot_2_0_eq : upSlot 2 0 = w3Sub 0 := by decide
private theorem upSlot_2_1_eq : upSlot 2 1 = w3Sub 1 := by decide

private theorem not_mem_vars_wronskianSub [Infinite K] (P : MvPolynomial (Vertex 4) K) (s : NonTop4)
    (hMA : IsMultiAffine P) : s ∉ (wronskianSub P s).vars := by
  have hA : (topASub P).degreeOf s ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) s
  have hB : (topBSub P).degreeOf s ≤ 1 := degreeOf_restrictNonTop_le hMA s
  rw [wronskianSub]
  have hAeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hA
  have hBeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hB
  set A0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topASub P)
  set B0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P)
  have heq : pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P) =
      pderiv s (topASub P) * B0 - A0 * pderiv s (topBSub P) := by
    calc pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P)
        = pderiv s (topASub P) * (B0 + X s * pderiv s (topBSub P)) -
            (A0 + X s * pderiv s (topASub P)) * pderiv s (topBSub P) := by rw [← hAeq, ← hBeq]
      _ = _ := by ring
  rw [heq]
  have hpd_not (R : MvPolynomial NonTop4 K) (hR : R.degreeOf s ≤ 1) : s ∉ (pderiv s R).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, not_not]
    refine Nat.eq_zero_of_le_zero ?_
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hne : R.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle := (monomial_le_degreeOf s (mem_support_iff.mpr hne)).trans hR
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  have h0_not (R : MvPolynomial NonTop4 K) :
      s ∉ (aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) R).vars := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      intro hmem
      rcases Finset.mem_union.mp (vars_add_subset _ _ (by simpa [map_add] using hmem)) with h | h
      · exact hp h
      · exact hq h
    | mul_X p w ih =>
      intro hmem
      rw [map_mul, aeval_X] at hmem
      rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h | h
      · exact ih h
      · by_cases hws : w = s
        · subst hws; simp at h
        · simp [hws] at h; exact hws h.symm
  intro hmem
  have hsub := Finset.mem_union.mp (vars_sub_subset _ hmem)
  rcases hsub with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact hpd_not _ hA ha
    · exact h0_not _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact h0_not _ ha
    · exact hpd_not _ hB hb

/-- Nonconstant coprime pair `(α, β)` avoids every constant ratio `c : K`. -/
private theorem add_C_mul_ne_zero_of_nonconst {α β : MvPolynomial NonTop4 K}
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) (c : K) : β + C c * α ≠ 0 := by
  intro h0
  have hβ : β = -(C c) * α := by linear_combination h0
  have hu : IsUnit α := hcop α dvd_rfl ⟨-(C c), by rw [hβ, mul_comm]⟩
  have ha := eq_C_of_isUnit hu
  have hαv : α.vars = ∅ := by rw [ha, vars_C]
  have hβv : β.vars = ∅ := by rw [hβ, ha, ← map_neg, ← map_mul, vars_C]
  rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [hαv] at hv; exact Finset.notMem_empty v hv
  · rw [hβv] at hv; exact Finset.notMem_empty v hv

/-- **Clearing a degree-`≤ 2` variable `σ` by a ratio `-βg / αg` (characteristic-free).** -/
private def clearDeg2Slot {τ : Type*} (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) (F : MvPolynomial NonTop4 K) : MvPolynomial τ K :=
  ∑ d ∈ F.support,
    C (F.coeff d) *
      ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) *
      (-βg) ^ (d σ) * αg ^ (2 - d σ)

private theorem eval_clearDeg2Slot {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) {F : MvPolynomial NonTop4 K} (hF : F.degreeOf σ ≤ 2)
    (a : τ → K) (hαa : eval a αg ≠ 0) :
    eval a (clearDeg2Slot incl σ αg βg F) =
      (eval a αg) ^ 2 * eval (update (a ∘ incl) σ (-eval a βg / eval a αg)) F := by
  classical
  unfold clearDeg2Slot
  rw [map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd2 : d σ ≤ 2 := (monomial_le_degreeOf σ hd).trans hF
  simp only [map_mul, eval_C, map_pow, map_neg, eval_monomial]
  have hprod : d.prod (fun v e ↦ (update (a ∘ incl) σ (-eval a βg / eval a αg) v) ^ e) =
      ((d.erase σ).prod fun v e ↦ (a (incl v)) ^ e) * (-eval a βg / eval a αg) ^ (d σ) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hσ : σ ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hσ, update_self, mul_comm]
      congr 1
      have hsupp : (d.erase σ).support = d.support.erase σ := Finsupp.support_erase
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := (Finset.mem_erase.mp hv).1
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
    · have h0 : d σ = 0 := Finsupp.notMem_support_iff.mp hσ
      rw [h0, pow_zero, mul_one]
      have hsupp : (d.erase σ).support = d.support := by
        rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hσ]
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := fun heq ↦ hσ (heq ▸ hv)
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
  rw [hprod]
  have hmap_prod : eval a ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) =
      (d.erase σ).prod fun v e ↦ (a (incl v)) ^ e := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ by simp
  rw [hmap_prod]
  have hdiv : (eval a αg) ^ 2 * (-eval a βg / eval a αg) ^ (d σ) =
      (-eval a βg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
    rw [div_pow]
    have hpow : (eval a αg) ^ 2 = (eval a αg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
      rw [← pow_add, Nat.add_sub_cancel' hd2]
    rw [hpow]
    field_simp [pow_ne_zero (d σ) hαa]
  calc F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)
      = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        ((-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)) := by ring
    _ = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (eval a αg ^ 2 * (-eval a βg / eval a αg) ^ (d σ)) := by rw [← hdiv]
    _ = eval a αg ^ 2 * (F.coeff d *
        (((d.erase σ).prod fun v e ↦ a (incl v) ^ e) * (-eval a βg / eval a αg) ^ (d σ))) := by
        ring

set_option maxHeartbeats 800000 in
/-- **Proposition A3 (`Λ₂₃`):** In Class `(A-nc)` (`f(U, W) = -β/α` nonconstant on `S₁`), `P`
vanishes identically on `Λ₂₃ = H₂₃ ∩ {y₀ = y₁ = f(b, u₂)}`. -/
theorem s1_lambda23_clearTwoSlots_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0 ∧
    clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := by
    rw [hAeq]; exact mul_ne_zero hhS hα
  have hAP : rename pairCollapse23 (topASub P) ≠ 0 :=
    pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hlowA (m : Fin 5) : rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    fin_cases m
    · exact phi1_lowerA_ne_zero_S hMA hAS 0 (by decide)
    · exact phi1_lowerA_ne_zero_S hMA hAS 1 (by decide)
    · exact phi1_lowerA_ne_zero_P hMA hAP 2 (by decide)
    · exact phi1_lowerA_ne_zero_P hMA hAP 3 (by decide)
    · exact phi1_lowerA_ne_zero_P hMA hAP 4 (by decide)
  have hlow1_facS : ∀ u : NonTop4,
      phi1Collapse5 (lowerInitSub 1 u) = phi1Collapse5 (lowerInitSub 1 (s1Collapse4 u)) := by
    decide
  have hlow0_facS : ∀ u : NonTop4,
      phi1Collapse5 (lowerInitSub 0 u) = phi1Collapse5 (lowerInitSub 0 (s1Collapse4 u)) := by
    decide
  set αg := rename (phi1Collapse5 ∘ lowerInitSub 1) α with hαg_def
  set βg := rename (phi1Collapse5 ∘ lowerInitSub 1) β with hβg_def
  have hαg_ne : αg ≠ 0 := by
    have hfac : ∀ u : NonTop4, u ∈ α.vars →
        (phi1Collapse5 ∘ lowerInitSub 1) u = collEmb phi1Collapse5 s1Collapse4 1 u := by
      intro u hu
      have hmem := hα_sub hu
      have hfix_all : ∀ v ∈ s1ClassAVars, s1Collapse4 v = v := by decide
      have hfix : s1Collapse4 u = u := hfix_all u hmem
      simpa [Function.comp_apply, hfix] using phi1_lower_facS 1 (by decide) u
    have heq : αg = rename (collEmb phi1Collapse5 s1Collapse4 1) α :=
      rename_eq_of_eq_on_vars hfac
    rw [heq]
    exact (map_ne_zero_iff _ (rename_injective _ (collEmb_phi1S_injective 1 (by decide)))).mpr hα
  -- Helper: at any `a` with `lowerA4 0 ≠ 0`, `lowerA4 1 ≠ 0`, `αg(a) ≠ 0`, `Z₀ = Z₁ = -βg/αg`
  have hZ01_eq (a : InitialData 4 K)
      (hA0a : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
      (hA1a : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) ≠ 0)
      (hαa : eval a αg ≠ 0) :
      lowerZ P phi1Collapse5 a 0 = -eval a βg / eval a αg ∧
      lowerZ P phi1Collapse5 a 1 = -eval a βg / eval a αg := by
    have hlow_eq (k : Fin 5) (hfac : ∀ u, phi1Collapse5 (lowerInitSub k u) =
        phi1Collapse5 (lowerInitSub k (s1Collapse4 u))) (R : MvPolynomial NonTop4 K) :
        rename (phi1Collapse5 ∘ lowerInitSub k) R =
          rename (phi1Collapse5 ∘ lowerInitSub k) (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ hfac u
    have hα01 : rename (phi1Collapse5 ∘ lowerInitSub 0) α = αg :=
      rename_eq_of_eq_on_vars fun u hu ↦ phi1_lower0_eq_lower1_UW u (hα_sub hu)
    have hβ01 : rename (phi1Collapse5 ∘ lowerInitSub 0) β = βg :=
      rename_eq_of_eq_on_vars fun u hu ↦ phi1_lower0_eq_lower1_UW u (hβ_sub hu)
    have hZ_k (k : Fin 5) (hfac : ∀ u, phi1Collapse5 (lowerInitSub k u) =
        phi1Collapse5 (lowerInitSub k (s1Collapse4 u)))
        (hαk : rename (phi1Collapse5 ∘ lowerInitSub k) α = αg)
        (hβk : rename (phi1Collapse5 ∘ lowerInitSub k) β = βg)
        (hAka : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) k) ≠ 0) :
        lowerZ P phi1Collapse5 a k = -eval a βg / eval a αg := by
      have hA_val : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) k) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub k) hS) * eval a αg := by
        have h1 : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) k) =
            eval a (rename (phi1Collapse5 ∘ lowerInitSub k) (topASub P)) := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
        rw [h1, hlow_eq k hfac (topASub P), hAeq, map_mul, map_mul, hαk]
      have hB_val : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) k) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub k) hS) * eval a βg := by
        have h1 : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) k) =
            eval a (rename (phi1Collapse5 ∘ lowerInitSub k) (topBSub P)) := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
        rw [h1, hlow_eq k hfac (topBSub P), hBeq, map_mul, map_mul, hβk]
      have hhSa : eval a (rename (phi1Collapse5 ∘ lowerInitSub k) hS) ≠ 0 :=
        left_ne_zero_of_mul (hA_val ▸ hAka)
      unfold lowerZ; rw [hA_val, hB_val]; field_simp [hhSa, hαa]
    exact ⟨hZ_k 0 hlow0_facS hα01 hβ01 hA0a, hZ_k 1 hlow1_facS rfl rfl hA1a⟩
  -- Step 1: `clearedUpperW P phi1Collapse5 0 (w3Sub 1) ≠ 0`
  have hW_ne : wronskianSub P (w3Sub 1) ≠ 0 :=
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA (w3Sub 1)
  have hW_deg0 : (wronskianSub P (w3Sub 1)).degreeOf (w3Sub 0) ≤ 2 := by
    have hA1 : (topASub P).degreeOf (w3Sub 0) ≤ 1 :=
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
    have hB1 : (topBSub P).degreeOf (w3Sub 0) ≤ 1 := degreeOf_restrictNonTop_le hMA _
    have hAp : (pderiv (w3Sub 1) (topASub P)).degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_pderiv_le' _ _ _).trans hA1
    have hBp : (pderiv (w3Sub 1) (topBSub P)).degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_pderiv_le' _ _ _).trans hB1
    rw [wronskianSub]
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le _ _ _).trans (by omega)
    · exact (degreeOf_mul_le _ _ _).trans (by omega)
  have hW_no_y1 : w3Sub 1 ∉ (wronskianSub P (w3Sub 1)).vars :=
    not_mem_vars_wronskianSub P (w3Sub 1) hMA
  have hUp0W_ne : clearedUpperW P phi1Collapse5 0 (w3Sub 1) ≠ 0 := by
    intro hUp0W_zero
    set G0 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
      rename (phi1Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
      rename (phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) * αg
    have hG0_ne : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlowA m)
        (phi1_lowerW_ne_zero_P 3 (by decide) (w3Sub 0) (pairAlive_y0 h)))
        (phi1_lowerW_ne_zero_P 4 (by decide) (w3Sub 0) (pairAlive_y0 h))) hαg_ne
    -- Prove `clearDeg2Slot inclPhi1Up0 (w3Sub 0) αg βg (wronskianSub P (w3Sub 1)) = 0`
    have hClear0 : clearDeg2Slot inclPhi1Up0 (w3Sub 0) αg βg (wronskianSub P (w3Sub 1)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG0_ne fun a ha ↦ ?_
      dsimp only [G0] at ha
      rw [map_mul, map_mul, map_mul, map_prod] at ha
      have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).2
      have h123 := (mul_ne_zero_iff.mp ha).1
      have hW4a : eval (a ∘ phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) ≠ 0 := by
        have := (mul_ne_zero_iff.mp h123).2; rwa [eval_rename] at this
      have hW3a : eval (a ∘ phi1Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) ≠ 0 := by
        have := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h123).1).2; rwa [eval_rename] at this
      have hlowAa (m : Fin 5) : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
        have := (Finset.prod_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h123).1).1) m (Finset.mem_univ m)
        rwa [eval_rename] at this
      -- At any `b` with all `lowerA4 m ≠ 0`, `eval (collapseUpperProf P phi1Collapse5 b 0) W = 0`
      have hW_at (b : InitialData 4 K)
          (hb : ∀ m : Fin 5, eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0) :
          eval (collapseUpperProf P phi1Collapse5 b 0) (wronskianSub P (w3Sub 1)) = 0 := by
        have hev := congrArg (MvPolynomial.eval b) hUp0W_zero
        rw [map_zero, eval_clearedUpperW hMA phi1Collapse5 0 (w3Sub 1) b (fun m _ ↦ hb m)] at hev
        have hprod : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
            eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hb m)
        exact (mul_eq_zero.mp hev).resolve_left hprod
      -- Sweep `Z₄` (`w3Sub 3`) using `edgeY5 0 4`, then `Z₃` (`w3Sub 2`) using `edgeY5 0 3`
      have h_sweep4 (b : InitialData 4 K)
          (hbA : ∀ m : Fin 5, eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0)
          (hbW4 : eval (b ∘ phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) ≠ 0)
          (y₃ : K) :
          eval (update (collapseUpperProf P phi1Collapse5 b 0) (w3Sub 3) y₃)
            (wronskianSub P (w3Sub 1)) = 0 := by
        set G4 : MvPolynomial (InitialVertex 4) K :=
          ∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)
        have hG4b : eval b G4 ≠ 0 := by
          dsimp only [G4]; rw [map_prod]
          exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [eval_rename]; exact hbA m
        set T : Set K := {t : K | eval (update b (edgeY5 0 4 (by decide)) t) G4 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G4 b (edgeY5 0 4 (by decide)) hG4b).infinite_compl
        have hslot4 : ∀ u : NonTop4,
            phi1Collapse5 (lowerInitSub 4 u) = edgeY5 0 4 (by decide) ↔ u = w3Sub 0 := by decide
        have hinj : Set.InjOn
            (fun t : K ↦ lowerZ P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) 4) T := by
          intro t ht t' ht' heq
          have htA (m : Fin 5) :
              eval (update b (edgeY5 0 4 (by decide)) t ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
            have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at this
            rw [map_prod] at this
            have h1 := Finset.prod_ne_zero_iff.mp this m (Finset.mem_univ m)
            rwa [eval_rename] at h1
          have ht'A (m : Fin 5) :
              eval (update b (edgeY5 0 4 (by decide)) t' ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
            have := ht'; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at this
            rw [map_prod] at this
            have h1 := Finset.prod_ne_zero_iff.mp this m (Finset.mem_univ m)
            rwa [eval_rename] at h1
          exact lowerZ_update_inj hMA phi1Collapse5 b 4 (edgeY5 0 4 (by decide)) (w3Sub 0) hslot4
            hbW4 (htA 4) (ht'A 4) heq
        have hprof (t : K) :
            collapseUpperProf P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) 0 =
              update (collapseUpperProf P phi1Collapse5 b 0) (w3Sub 3)
                (lowerZ P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) 4) := by
          have hnotup : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
              phi1Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide) := by decide
          have hZ : lowerZ P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) =
              update (update (lowerZ P phi1Collapse5 b) 0
                (lowerZ P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) 0)) 4
                (lowerZ P phi1Collapse5 (update b (edgeY5 0 4 (by decide)) t) 4) := by
            funext m
            fin_cases m
            · simp
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 1 (edgeY5 0 4 (by decide)) t
                (by decide)
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 2 (edgeY5 0 4 (by decide)) t
                (by decide)
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 3 (edgeY5 0 4 (by decide)) t
                (by decide)
            · simp
          rw [collapseUpperProf_eq_sweepProf, hZ,
            sweepProf_update_data_of_not_up phi1Collapse5 b 0 _ (edgeY5 0 4 (by decide)) t hnotup,
            sweepProf_update phi1Collapse5 b 0 _ (by decide), sweepProf_update_self,
            ← collapseUpperProf_eq_sweepProf]
          have hu4 : upSlot 0 4 = w3Sub 3 := by decide
          rw [hu4, update_self]
        have hQ0 : uniSlice (w3Sub 3) (collapseUpperProf P phi1Collapse5 b 0)
            (wronskianSub P (w3Sub 1)) = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 3) _ _).eval _ = 0
          rw [uniSlice_eval, ← hprof]
          refine hW_at _ fun m ↦ ?_
          have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at this
          rw [map_prod] at this
          have h1 := Finset.prod_ne_zero_iff.mp this m (Finset.mem_univ m)
          rwa [eval_rename] at h1
        have := congrArg (Polynomial.eval y₃) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval] at this
      -- Now sweep `Z₃` (`w3Sub 2`) using `edgeY5 0 3`
      have h_sweep34 (y₂ y₃ : K) :
          eval (update (update (collapseUpperProf P phi1Collapse5 a 0) (w3Sub 2) y₂) (w3Sub 3) y₃)
            (wronskianSub P (w3Sub 1)) = 0 := by
        set G3 : MvPolynomial (InitialVertex 4) K :=
          (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
          rename (phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
        have hG3a : eval a G3 ≠ 0 := by
          dsimp only [G3]; rw [map_mul, map_prod]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [eval_rename]; exact hlowAa m)
            (by rw [eval_rename]; exact hW4a)
        set T : Set K := {t : K | eval (update a (edgeY5 0 3 (by decide)) t) G3 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G3 a (edgeY5 0 3 (by decide)) hG3a).infinite_compl
        have hslot3 : ∀ u : NonTop4,
            phi1Collapse5 (lowerInitSub 3 u) = edgeY5 0 3 (by decide) ↔ u = w3Sub 0 := by decide
        have hinj : Set.InjOn
            (fun t : K ↦ lowerZ P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) 3) T := by
          intro t ht t' ht' heq
          have htA (m : Fin 5) :
              eval (update a (edgeY5 0 3 (by decide)) t ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
            have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at this
            rw [map_mul, map_prod] at this
            have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp this).1 m (Finset.mem_univ m)
            rwa [eval_rename] at h1
          have ht'A (m : Fin 5) :
              eval (update a (edgeY5 0 3 (by decide)) t' ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
            have := ht'; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at this
            rw [map_mul, map_prod] at this
            have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp this).1 m (Finset.mem_univ m)
            rwa [eval_rename] at h1
          exact lowerZ_update_inj hMA phi1Collapse5 a 3 (edgeY5 0 3 (by decide)) (w3Sub 0) hslot3
            hW3a (htA 3) (ht'A 3) heq
        have hprof (t : K) :
            collapseUpperProf P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) 0 =
              update (collapseUpperProf P phi1Collapse5 a 0) (w3Sub 2)
                (lowerZ P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) 3) := by
          have hnotup : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
              phi1Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 3 (by decide) := by decide
          have hZ : lowerZ P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) =
              update (update (lowerZ P phi1Collapse5 a) 0
                (lowerZ P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) 0)) 3
                (lowerZ P phi1Collapse5 (update a (edgeY5 0 3 (by decide)) t) 3) := by
            funext m
            fin_cases m
            · simp
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 1 (edgeY5 0 3 (by decide)) t
                (by decide)
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 2 (edgeY5 0 3 (by decide)) t
                (by decide)
            · simp
            · rw [update_of_ne (by decide), update_of_ne (by decide)]
              exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 4 (edgeY5 0 3 (by decide)) t
                (by decide)
          rw [collapseUpperProf_eq_sweepProf, hZ,
            sweepProf_update_data_of_not_up phi1Collapse5 a 0 _ (edgeY5 0 3 (by decide)) t hnotup,
            sweepProf_update phi1Collapse5 a 0 _ (by decide), sweepProf_update_self,
            ← collapseUpperProf_eq_sweepProf]
          have hu3 : upSlot 0 3 = w3Sub 2 := by decide
          rw [hu3, update_self]
        have hQ0 : uniSlice (w3Sub 2)
            (update (collapseUpperProf P phi1Collapse5 a 0) (w3Sub 3) y₃)
            (wronskianSub P (w3Sub 1)) = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 2) _ _).eval _ = 0
          rw [uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2), ← hprof]
          have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at this
          rw [map_mul, map_prod] at this
          refine h_sweep4 _ (fun m ↦ ?_) ?_ y₃
          · have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp this).1 m (Finset.mem_univ m)
            rwa [eval_rename] at h1
          · have h1 := (mul_ne_zero_iff.mp this).2
            rwa [eval_rename] at h1
        have := congrArg (Polynomial.eval y₂) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
      -- Compare `update (a ∘ inclPhi1Up0) (w3Sub 0) (-eval a βg / eval a αg)` with `h_sweep34`
      rw [eval_clearDeg2Slot inclPhi1Up0 (w3Sub 0) αg βg hW_deg0 a hαa]
      have hZ1 := (hZ01_eq a (hlowAa 0) (hlowAa 1) hαa).2
      have heq_on_vars : eval (update (a ∘ inclPhi1Up0) (w3Sub 0) (-eval a βg / eval a αg))
          (wronskianSub P (w3Sub 1)) =
          eval (update (update (collapseUpperProf P phi1Collapse5 a 0)
            (w3Sub 2) (a (inclPhi1Up0 (w3Sub 2)))) (w3Sub 3) (a (inclPhi1Up0 (w3Sub 3))))
            (wronskianSub P (w3Sub 1)) := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu1 : u ≠ w3Sub 1 := fun h1 ↦ hW_no_y1 (h1 ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0)]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2
            simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0
              rw [update_self, update_of_ne (by decide), update_of_ne (by decide)]
              have hw0 : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
              have hm0 : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
              rw [← hZ1]; unfold collapseUpperProf; rw [dite_eq_right hw0, hm0]; rfl
            · rw [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2]
              have hlt_all : ∀ v : NonTop4, v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by decide
              have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                hlt_all u hu0 hu1 hu2 hu3
              unfold collapseUpperProf inclPhi1Up0
              simp only [comp_apply, dite_eq_left hlt]
      rw [heq_on_vars, h_sweep34, mul_zero]
    -- Contradict `hClear0` by plugging any `g` with `eval g W ≠ 0` and varying `(U, W)`
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
    set q : Polynomial K := uniSlice (w3Sub 0) g (wronskianSub P (w3Sub 1))
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (g (w3Sub 0))) h0
      rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at this
      exact hg this
    set Qprod : MvPolynomial NonTop4 K := α * ∏ r ∈ q.roots.toFinset, (β + C r * α)
    have hQprod_ne : Qprod ≠ 0 :=
      mul_ne_zero hα (Finset.prod_ne_zero_iff.mpr fun r _ ↦
        add_C_mul_ne_zero_of_nonconst hcop hnc r)
    obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQprod_ne
    dsimp only [Qprod] at hp
    rw [map_mul, map_prod] at hp
    have hαp : eval p α ≠ 0 := (mul_ne_zero_iff.mp hp).1
    have hnotroot : ∀ r ∈ q.roots.toFinset, eval p β + r * eval p α ≠ 0 := by
      intro r hr
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2 r hr
      simpa [map_add, map_mul, eval_C] using h1
    -- Build `a : InitialData 4 K` sending `inclPhi1Up0 u ↦ g u` (`u ≠ y₀`) and `(U, W) ↦ p(U, W)`
    let a : InitialData 4 K := fun w ↦
      if w = w1Init 2 then p (w1Sub 1)
      else if w = w2Init 2 3 (by decide) then p (w2Sub 1 2 (by decide))
      else if hmem : ∃ u : NonTop4, u ≠ w3Sub 0 ∧ inclPhi1Up0 u = w then g (Classical.choose hmem)
      else 0
    have ha_α : eval a αg = eval p α := by
      rw [hαg_def, eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hmem := hα_sub hu
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp [a, phi1_lower1_UW.1]
      · have hne : w2Init 2 3 (by decide) ≠ w1Init 2 := by decide
        simp [a, phi1_lower1_UW.2, hne]
    have ha_β : eval a βg = eval p β := by
      rw [hβg_def, eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hmem := hβ_sub hu
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp [a, phi1_lower1_UW.1]
      · have hne : w2Init 2 3 (by decide) ≠ w1Init 2 := by decide
        simp [a, phi1_lower1_UW.2, hne]
    have ha_incl (u : NonTop4) (hu : u ≠ w3Sub 0) : a (inclPhi1Up0 u) = g u := by
      have hne := inclPhi1Up0_ne_UW u hu
      have hex : ∃ v : NonTop4, v ≠ w3Sub 0 ∧ inclPhi1Up0 v = inclPhi1Up0 u := ⟨u, hu, rfl⟩
      simp only [a, hne.1, hne.2, ite_false, dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      rw [inclPhi1Up0_inj_off_y0 _ _ hspec.1 hu hspec.2]
    have hev0 := congrArg (MvPolynomial.eval a) hClear0
    rw [map_zero, eval_clearDeg2Slot inclPhi1Up0 (w3Sub 0) αg βg hW_deg0 a (ha_α ▸ hαp),
      ha_α, ha_β] at hev0
    have hW0 := (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero 2 hαp)
    have hprof_eq : update (a ∘ inclPhi1Up0) (w3Sub 0) (-eval p β / eval p α) =
        update g (w3Sub 0) (-eval p β / eval p α) := by
      funext u
      by_cases hu : u = w3Sub 0
      · subst hu; simp
      · simp [update_of_ne hu, ha_incl u hu]
    rw [hprof_eq] at hW0
    have hroot : (-eval p β / eval p α) ∈ q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, uniSlice_eval]
      exact hW0
    have hnr := hnotroot _ hroot
    apply hnr
    field_simp [hαp]; ring
  -- Step 2: pointwise `A = B = 0` at `upper 2` on `φ₁`, sweeping `Z₃, Z₄` via `a₀₁₄, a₀₁₃`
  set G : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
    clearedUpperW P phi1Collapse5 0 (w3Sub 1) *
    rename (phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) *
    rename (phi1Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 2)) *
    rename (phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 2)) * αg
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlowA m) hUp0W_ne)
      (phi1_lowerW_ne_zero_P 2 (by decide) (w3Sub 0) (pairAlive_y0 h)))
      (phi1_lowerW_ne_zero_P 3 (by decide) (w3Sub 2) (pairAlive_y2 h)))
      (phi1_lowerW_ne_zero_P 4 (by decide) (w3Sub 2) (pairAlive_y2 h))) hαg_ne
  -- First show: at any `b` where `lowerA4 m ≠ 0`, `clearedUpperW 0 y₁ ≠ 0`, `W_{y₀}(lower 2) ≠ 0`, `αg ≠ 0`:
  -- `A(upper 2) = 0 ∧ B(upper 2) = 0`!
  have hUp2_deg (b : InitialData 4 K)
      (hbA : ∀ m : Fin 5, eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0)
      (hbW0 : eval b (clearedUpperW P phi1Collapse5 0 (w3Sub 1)) ≠ 0)
      (hbW2 : eval (b ∘ phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) ≠ 0)
      (hbα : eval b αg ≠ 0) :
      eval (collapseUpperProf P phi1Collapse5 b 2) (topASub P) = 0 ∧
      eval (collapseUpperProf P phi1Collapse5 b 2) (topBSub P) = 0 := by
    have hUp0_W : eval (collapseUpperProf P phi1Collapse5 b 0) (wronskianSub P (w3Sub 1)) ≠ 0 := by
      rw [eval_clearedUpperW hMA phi1Collapse5 0 (w3Sub 1) b (fun m _ ↦ hbA m)] at hbW0
      exact right_ne_zero_of_mul hbW0
    -- Move `e := edgeY5 0 2` (slot `y₀` of lower 2; NOT in upper 2, NOT in lowers 1, 3, 4;
    -- lower 0 stays at `-βg/αg` because `e ∉ {w1Init 2, w2Init 2 3}`)
    set e : InitialVertex 4 := edgeY5 0 2 (by decide)
    set Ge : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) * αg
    have hGeb : eval b Ge ≠ 0 := by
      dsimp only [Ge]; rw [map_mul, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [eval_rename]; exact hbA m) hbα
    set T : Set K := {t : K | eval (update b e t) Ge = 0}ᶜ
    have hTinf : T.Infinite := (finite_bad_line Ge b e hGeb).infinite_compl
    have hslot2 : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 2 u) = e ↔ u = w3Sub 0 := by decide
    have ht_lowA (t : K) (ht : t ∈ T) (m : Fin 5) :
        eval (update b e t ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Ge] at ht
      rw [map_mul, map_prod] at ht
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1 m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have ht_α (t : K) (ht : t ∈ T) : eval (update b e t) αg ≠ 0 := by
      simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Ge] at ht
      rw [map_mul] at ht
      exact (mul_ne_zero_iff.mp ht).2
    have hinj : Set.InjOn (fun t : K ↦ lowerZ P phi1Collapse5 (update b e t) 2) T := fun t ht t' ht' heq ↦
      lowerZ_update_inj hMA phi1Collapse5 b 2 e (w3Sub 0) hslot2 hbW2 (ht_lowA t ht 2)
        (ht_lowA t' ht' 2) heq
    -- `αg` and `βg` do not depend on `e = edgeY5 0 2`
    have he_ne_UW : e ≠ w1Init 2 ∧ e ≠ w2Init 2 3 (by decide) := by decide
    have hα_upd (t : K) : eval (update b e t) αg = eval b αg := by
      rw [hαg_def, eval_rename, eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hmem := hα_sub hu
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp [phi1_lower1_UW.1, he_ne_UW.1.symm]
      · simp [phi1_lower1_UW.2, he_ne_UW.2.symm]
    have hβ_upd (t : K) : eval (update b e t) βg = eval b βg := by
      rw [hβg_def, eval_rename, eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hmem := hβ_sub hu
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp [phi1_lower1_UW.1, he_ne_UW.1.symm]
      · simp [phi1_lower1_UW.2, he_ne_UW.2.symm]
    -- Upper `2` is FIXED when `e` moves!
    have hprof2 (t : K) (ht : t ∈ T) :
        collapseUpperProf P phi1Collapse5 (update b e t) 2 =
          collapseUpperProf P phi1Collapse5 b 2 := by
      have hnotup2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
          phi1Collapse5 ⟨Fin.insertNth 2 true u.1, hw⟩ ≠ e := by decide
      have hZ : ∀ m : Fin 5, m ≠ 2 →
          lowerZ P phi1Collapse5 (update b e t) m = lowerZ P phi1Collapse5 b m := by
        intro m hm
        fin_cases m
        · change lowerZ P phi1Collapse5 (update b e t) 0 = lowerZ P phi1Collapse5 b 0
          rw [(hZ01_eq (update b e t) (ht_lowA t ht 0) (ht_lowA t ht 1) (ht_α t ht)).1,
            (hZ01_eq b (hbA 0) (hbA 1) hbα).1, hα_upd, hβ_upd]
        · exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 1 e t (by decide)
        · exact absurd rfl hm
        · exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 3 e t (by decide)
        · exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 4 e t (by decide)
      funext u
      unfold collapseUpperProf
      split_ifs with hw
      · exact update_of_ne (hnotup2 u hw) _ _
      · have hm2 : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v.1) < 4 →
            missCoord (Fin.insertNth (2 : Fin 5) true v.1) ≠ 2 := by decide
        exact hZ _ (hm2 u hw)
    -- Upper `0` moves ONLY at slot `y₁` (`upSlot 0 2 = w3Sub 1`)!
    have hprof0 (t : K) :
        collapseUpperProf P phi1Collapse5 (update b e t) 0 =
          update (collapseUpperProf P phi1Collapse5 b 0) (w3Sub 1)
            (lowerZ P phi1Collapse5 (update b e t) 2) := by
      have hnotup0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
          phi1Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e := by decide
      have hZ : lowerZ P phi1Collapse5 (update b e t) =
          update (update (lowerZ P phi1Collapse5 b) 0
            (lowerZ P phi1Collapse5 (update b e t) 0)) 2
            (lowerZ P phi1Collapse5 (update b e t) 2) := by
        funext m
        fin_cases m
        · simp
        · rw [update_of_ne (by decide), update_of_ne (by decide)]
          exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 1 e t (by decide)
        · simp
        · rw [update_of_ne (by decide), update_of_ne (by decide)]
          exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 3 e t (by decide)
        · rw [update_of_ne (by decide), update_of_ne (by decide)]
          exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 4 e t (by decide)
      rw [collapseUpperProf_eq_sweepProf, hZ,
        sweepProf_update_data_of_not_up phi1Collapse5 b 0 _ e t hnotup0,
        sweepProf_update phi1Collapse5 b 0 _ (by decide), sweepProf_update_self,
        ← collapseUpperProf_eq_sweepProf]
      have hu2 : upSlot 0 2 = w3Sub 1 := by decide
      rw [hu2, update_self]
    -- Pick two distinct `t₁, t₂ ∈ T` so `z₁ ≠ z₂`, giving two linearly independent upper-0 pairs!
    obtain ⟨t₁, ht₁⟩ := hTinf.nonempty
    obtain ⟨t₂, ht₂, ht12⟩ := (hTinf.sdiff (Set.finite_singleton t₁)).nonempty
    have hne_z : lowerZ P phi1Collapse5 (update b e t₁) 2 ≠
        lowerZ P phi1Collapse5 (update b e t₂) 2 := fun heq ↦
      ht12 (Set.mem_singleton_iff.mpr (hinj ht₂ ht₁ heq.symm))
    have hcross_at (t : K) (ht : t ∈ T) :
        eval (collapseUpperProf P phi1Collapse5 (update b e t) 0) (topASub P) *
          eval (collapseUpperProf P phi1Collapse5 b 2) (topBSub P) =
        eval (collapseUpperProf P phi1Collapse5 (update b e t) 0) (topBSub P) *
          eval (collapseUpperProf P phi1Collapse5 b 2) (topASub P) := by
      have hcr := congrArg (MvPolynomial.eval (update b e t ∘ phi1Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 2)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero,
        eval_upperA4_of_lowerA4_ne_zero hMA _ 0 (fun m _ ↦ ht_lowA t ht m),
        eval_upperB4_of_lowerA4_ne_zero hMA _ 0 (fun m _ ↦ ht_lowA t ht m),
        eval_upperA4_of_lowerA4_ne_zero hMA _ 2 (fun m _ ↦ ht_lowA t ht m),
        eval_upperB4_of_lowerA4_ne_zero hMA _ 2 (fun m _ ↦ ht_lowA t ht m)] at hcr
      have hprod0 : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
          eval (update b e t ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ ht_lowA t ht m
      have hprod2 : (∏ m ∈ Finset.univ.erase (2 : Fin 5),
          eval (update b e t ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ ht_lowA t ht m
      have hmul : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
          eval (update b e t ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) *
          (∏ m ∈ Finset.univ.erase (2 : Fin 5),
          eval (update b e t ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) *
          (eval (collapseUpperProf P phi1Collapse5 (update b e t) 0) (topASub P) *
            eval (collapseUpperProf P phi1Collapse5 (update b e t) 2) (topBSub P) -
          eval (collapseUpperProf P phi1Collapse5 (update b e t) 0) (topBSub P) *
            eval (collapseUpperProf P phi1Collapse5 (update b e t) 2) (topASub P)) = 0 := by
        unfold collapseUpperProf
        simp only [Function.comp_apply] at hcr ⊢
        linear_combination -hcr
      have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hprod0 hprod2)
      rw [hprof2 t ht, sub_eq_zero] at hsub
      exact hsub
    have hc1 := hcross_at t₁ ht₁
    have hc2 := hcross_at t₂ ht₂
    rw [hprof0 t₁] at hc1
    rw [hprof0 t₂] at hc2
    set p0 := collapseUpperProf P phi1Collapse5 b 0
    set z₁ := lowerZ P phi1Collapse5 (update b e t₁) 2
    set z₂ := lowerZ P phi1Collapse5 (update b e t₂) 2
    have hdet_ne : eval (update p0 (w3Sub 1) z₁) (topASub P) *
        eval (update p0 (w3Sub 1) z₂) (topBSub P) -
        eval (update p0 (w3Sub 1) z₂) (topASub P) *
        eval (update p0 (w3Sub 1) z₁) (topBSub P) ≠ 0 := by
      have hA1 : (topASub P).degreeOf (w3Sub 1) ≤ 1 :=
        degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
      have hB1 : (topBSub P).degreeOf (w3Sub 1) ≤ 1 := degreeOf_restrictNonTop_le hMA _
      have hW_rel : eval (update p0 (w3Sub 1) z₁) (topASub P) *
          eval (update p0 (w3Sub 1) z₂) (topBSub P) -
          eval (update p0 (w3Sub 1) z₂) (topASub P) *
          eval (update p0 (w3Sub 1) z₁) (topBSub P) =
          (z₁ - z₂) * eval p0 (wronskianSub P (w3Sub 1)) := by
        rw [eval_update_of_degreeOf_le_one hA1 p0 z₁, eval_update_of_degreeOf_le_one hA1 p0 z₂,
          eval_update_of_degreeOf_le_one hB1 p0 z₁, eval_update_of_degreeOf_le_one hB1 p0 z₂,
          wronskianSub, map_sub, map_mul, map_mul]
        have hAp := eval_update_of_degreeOf_le_one hA1 p0 (p0 (w3Sub 1))
        have hBp := eval_update_of_degreeOf_le_one hB1 p0 (p0 (w3Sub 1))
        rw [update_eq_self] at hAp hBp
        rw [hAp, hBp]; ring
      rw [hW_rel]
      exact mul_ne_zero (sub_ne_zero.mpr hne_z) hUp0_W
    constructor
    · refine (mul_eq_zero.mp (?_ : _ * eval (collapseUpperProf P phi1Collapse5 b 2) (topASub P) = 0)).resolve_left hdet_ne
      linear_combination eval (update p0 (w3Sub 1) z₂) (topASub P) * hc1 -
        eval (update p0 (w3Sub 1) z₁) (topASub P) * hc2
    · refine (mul_eq_zero.mp (?_ : _ * eval (collapseUpperProf P phi1Collapse5 b 2) (topBSub P) = 0)).resolve_left hdet_ne
      linear_combination eval (update p0 (w3Sub 1) z₂) (topBSub P) * hc1 -
        eval (update p0 (w3Sub 1) z₁) (topBSub P) * hc2
  -- Step 3: sweep `Z₄` (`a₀₁₃ = edgeY5 2 4`) and `Z₃` (`a₀₁₄ = edgeY5 2 3`) of `upper 2`
  have hpt : ∀ a : InitialData 4 K, eval a G ≠ 0 →
      lowerZ P phi1Collapse5 a 0 = lowerZ P phi1Collapse5 a 1 ∧
      ∀ z : Fin 5 → K, z 1 = lowerZ P phi1Collapse5 a 1 → z 0 = lowerZ P phi1Collapse5 a 0 →
        eval (sweepProf phi1Collapse5 a 2 z) (topASub P) = 0 ∧
        eval (sweepProf phi1Collapse5 a 2 z) (topBSub P) = 0 := by
    intro a ha
    dsimp only [G] at ha
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_prod] at ha
    have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have h1 := (mul_ne_zero_iff.mp ha).1
    have hW4a : eval (a ∘ phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 2)) ≠ 0 := by
      have := (mul_ne_zero_iff.mp h1).2; rwa [eval_rename] at this
    have h2 := (mul_ne_zero_iff.mp h1).1
    have hW3a : eval (a ∘ phi1Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 2)) ≠ 0 := by
      have := (mul_ne_zero_iff.mp h2).2; rwa [eval_rename] at this
    have h3 := (mul_ne_zero_iff.mp h2).1
    have hW2a : eval (a ∘ phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) ≠ 0 := by
      have := (mul_ne_zero_iff.mp h3).2; rwa [eval_rename] at this
    have h4 := (mul_ne_zero_iff.mp h3).1
    have hW0a : eval a (clearedUpperW P phi1Collapse5 0 (w3Sub 1)) ≠ 0 := (mul_ne_zero_iff.mp h4).2
    have hlowAa (m : Fin 5) : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h4).1 m (Finset.mem_univ m)
      rwa [eval_rename] at this
    have hZ01 := hZ01_eq a (hlowAa 0) (hlowAa 1) hαa
    refine ⟨hZ01.1.trans hZ01.2.symm, fun z hz1 hz0 ↦ ?_⟩
    -- Sweep `Z₄` (`w3Sub 3`) using `e4 := edgeY5 2 4` (slot `y₂` of lower 4; NOT in upper 2,
    -- NOT in lowers 0, 1, 2, 3!)
    have h_sw4 (b : InitialData 4 K)
        (hbA : ∀ m : Fin 5, eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0)
        (hbW0 : eval b (clearedUpperW P phi1Collapse5 0 (w3Sub 1)) ≠ 0)
        (hbW2 : eval (b ∘ phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) ≠ 0)
        (hbW4 : eval (b ∘ phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 2)) ≠ 0)
        (hbα : eval b αg ≠ 0) (y₃ : K) :
        eval (update (collapseUpperProf P phi1Collapse5 b 2) (w3Sub 3) y₃) (topASub P) = 0 ∧
        eval (update (collapseUpperProf P phi1Collapse5 b 2) (w3Sub 3) y₃) (topBSub P) = 0 := by
      set e4 : InitialVertex 4 := edgeY5 2 4 (by decide)
      set G4 : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
        clearedUpperW P phi1Collapse5 0 (w3Sub 1) *
        rename (phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) * αg
      have hG4b : eval b G4 ≠ 0 := by
        dsimp only [G4]; rw [map_mul, map_mul, map_mul, map_prod]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [eval_rename]; exact hbA m) hbW0)
          (by rw [eval_rename]; exact hbW2)) hbα
      set T : Set K := {t : K | eval (update b e4 t) G4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G4 b e4 hG4b).infinite_compl
      have hslot4 : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 4 u) = e4 ↔ u = w3Sub 2 := by decide
      have hinj : Set.InjOn (fun t : K ↦ lowerZ P phi1Collapse5 (update b e4 t) 4) T := by
        intro t ht t' ht' heq
        have htA (s : K) (hs : s ∈ T) :
            eval (update b e4 s ∘ phi1Collapse5) (lowerA4 (polyFn P) 4) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at hs
          rw [map_mul, map_mul, map_mul, map_prod] at hs
          have h1 := Finset.prod_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).1).1).1 4
            (Finset.mem_univ 4)
          rwa [eval_rename] at h1
        exact lowerZ_update_inj hMA phi1Collapse5 b 4 e4 (w3Sub 2) hslot4 hbW4 (htA t ht)
          (htA t' ht') heq
      have hprof (t : K) :
          collapseUpperProf P phi1Collapse5 (update b e4 t) 2 =
            update (collapseUpperProf P phi1Collapse5 b 2) (w3Sub 3)
              (lowerZ P phi1Collapse5 (update b e4 t) 4) := by
        have hnotup : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
            phi1Collapse5 ⟨Fin.insertNth 2 true u.1, hw⟩ ≠ e4 := by decide
        have hZ : lowerZ P phi1Collapse5 (update b e4 t) =
            update (update (lowerZ P phi1Collapse5 b) 2
              (lowerZ P phi1Collapse5 (update b e4 t) 2)) 4
              (lowerZ P phi1Collapse5 (update b e4 t) 4) := by
          funext m
          fin_cases m
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 0 e4 t (by decide)
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 1 e4 t (by decide)
          · simp
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 b 3 e4 t (by decide)
          · simp
        rw [collapseUpperProf_eq_sweepProf, hZ,
          sweepProf_update_data_of_not_up phi1Collapse5 b 2 _ e4 t hnotup,
          sweepProf_update phi1Collapse5 b 2 _ (by decide), sweepProf_update_self,
          ← collapseUpperProf_eq_sweepProf]
        have hu4 : upSlot 2 4 = w3Sub 3 := by decide
        rw [hu4, update_self]
      have hkill (R : MvPolynomial NonTop4 K)
          (hR : ∀ s ∈ T, eval (collapseUpperProf P phi1Collapse5 (update b e4 s) 2) R = 0) :
          eval (update (collapseUpperProf P phi1Collapse5 b 2) (w3Sub 3) y₃) R = 0 := by
        have hQ0 : uniSlice (w3Sub 3) (collapseUpperProf P phi1Collapse5 b 2) R = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 3) _ _).eval _ = 0
          rw [uniSlice_eval, ← hprof]
          exact hR t ht
        have := congrArg (Polynomial.eval y₃) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval] at this
      have hAB (t : K) (ht : t ∈ T) :
          eval (collapseUpperProf P phi1Collapse5 (update b e4 t) 2) (topASub P) = 0 ∧
          eval (collapseUpperProf P phi1Collapse5 (update b e4 t) 2) (topBSub P) = 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht
        rw [map_mul, map_mul, map_mul, map_prod] at ht
        refine hUp2_deg _ (fun m ↦ ?_) (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2
          ?_ (mul_ne_zero_iff.mp ht).2
        · have h1 := Finset.prod_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1 m
            (Finset.mem_univ m)
          rwa [eval_rename] at h1
        · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2
          rwa [eval_rename] at h1
      exact ⟨hkill _ (fun t ht ↦ (hAB t ht).1), hkill _ (fun t ht ↦ (hAB t ht).2)⟩
    -- Now sweep `Z₃` (`w3Sub 2`) using `e3 := edgeY5 2 3` (slot `y₂` of lower 3; NOT in upper 2,
    -- NOT in lowers 0, 1, 2, 4!)
    have h_sw34 (y₂ y₃ : K) :
        eval (update (update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 2) y₂) (w3Sub 3) y₃)
          (topASub P) = 0 ∧
        eval (update (update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 2) y₂) (w3Sub 3) y₃)
          (topBSub P) = 0 := by
      set e3 : InitialVertex 4 := edgeY5 2 3 (by decide)
      set G3 : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
        clearedUpperW P phi1Collapse5 0 (w3Sub 1) *
        rename (phi1Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) *
        rename (phi1Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 2)) * αg
      have hG3a : eval a G3 ≠ 0 := by
        dsimp only [G3]; rw [map_mul, map_mul, map_mul, map_mul, map_prod]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [eval_rename]; exact hlowAa m) hW0a)
          (by rw [eval_rename]; exact hW2a)) (by rw [eval_rename]; exact hW4a)) hαa
      set T : Set K := {t : K | eval (update a e3 t) G3 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G3 a e3 hG3a).infinite_compl
      have hslot3 : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 3 u) = e3 ↔ u = w3Sub 2 := by decide
      have hinj : Set.InjOn (fun t : K ↦ lowerZ P phi1Collapse5 (update a e3 t) 3) T := by
        intro t ht t' ht' heq
        have htA (s : K) (hs : s ∈ T) :
            eval (update a e3 s ∘ phi1Collapse5) (lowerA4 (polyFn P) 3) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at hs
          rw [map_mul, map_mul, map_mul, map_mul, map_prod] at hs
          have h1 := Finset.prod_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp hs).1).1).1).1 3 (Finset.mem_univ 3)
          rwa [eval_rename] at h1
        exact lowerZ_update_inj hMA phi1Collapse5 a 3 e3 (w3Sub 2) hslot3 hW3a (htA t ht)
          (htA t' ht') heq
      have hprof (t : K) :
          collapseUpperProf P phi1Collapse5 (update a e3 t) 2 =
            update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 2)
              (lowerZ P phi1Collapse5 (update a e3 t) 3) := by
        have hnotup : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4),
            phi1Collapse5 ⟨Fin.insertNth 2 true u.1, hw⟩ ≠ e3 := by decide
        have hZ : lowerZ P phi1Collapse5 (update a e3 t) =
            update (update (lowerZ P phi1Collapse5 a) 2
              (lowerZ P phi1Collapse5 (update a e3 t) 2)) 3
              (lowerZ P phi1Collapse5 (update a e3 t) 3) := by
          funext m
          fin_cases m
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 0 e3 t (by decide)
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 1 e3 t (by decide)
          · simp
          · simp
          · rw [update_of_ne (by decide), update_of_ne (by decide)]
            exact lowerZ_update_of_not_mem hMA phi1Collapse5 a 4 e3 t (by decide)
        rw [collapseUpperProf_eq_sweepProf, hZ,
          sweepProf_update_data_of_not_up phi1Collapse5 a 2 _ e3 t hnotup,
          sweepProf_update phi1Collapse5 a 2 _ (by decide), sweepProf_update_self,
          ← collapseUpperProf_eq_sweepProf]
        have hu3 : upSlot 2 3 = w3Sub 2 := by decide
        rw [hu3, update_self]
      have hkill (R : MvPolynomial NonTop4 K)
          (hR : ∀ s ∈ T, eval (update (collapseUpperProf P phi1Collapse5 (update a e3 s) 2)
            (w3Sub 3) y₃) R = 0) :
          eval (update (update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 2) y₂) (w3Sub 3) y₃)
            R = 0 := by
        have hQ0 : uniSlice (w3Sub 2)
            (update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 3) y₃) R = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 2) _ _).eval _ = 0
          rw [uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2), ← hprof]
          exact hR t ht
        have := congrArg (Polynomial.eval y₂) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
      have hAB (t : K) (ht : t ∈ T) :
          eval (update (collapseUpperProf P phi1Collapse5 (update a e3 t) 2) (w3Sub 3) y₃)
            (topASub P) = 0 ∧
          eval (update (collapseUpperProf P phi1Collapse5 (update a e3 t) 2) (w3Sub 3) y₃)
            (topBSub P) = 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
        rw [map_mul, map_mul, map_mul, map_mul, map_prod] at ht
        have hαt := (mul_ne_zero_iff.mp ht).2
        have ht1 := (mul_ne_zero_iff.mp ht).1
        have hW4t : eval (update a e3 t ∘ phi1Collapse5 ∘ lowerInitSub 4)
            (wronskianSub P (w3Sub 2)) ≠ 0 := by
          have := (mul_ne_zero_iff.mp ht1).2; rwa [eval_rename] at this
        have ht2 := (mul_ne_zero_iff.mp ht1).1
        have hW2t : eval (update a e3 t ∘ phi1Collapse5 ∘ lowerInitSub 2)
            (wronskianSub P (w3Sub 0)) ≠ 0 := by
          have := (mul_ne_zero_iff.mp ht2).2; rwa [eval_rename] at this
        have ht3 := (mul_ne_zero_iff.mp ht2).1
        have hW0t := (mul_ne_zero_iff.mp ht3).2
        refine h_sw4 _ (fun m ↦ ?_) hW0t hW2t hW4t hαt y₃
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht3).1 m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      exact ⟨hkill _ (fun t ht ↦ (hAB t ht).1), hkill _ (fun t ht ↦ (hAB t ht).2)⟩
    -- Match `sweepProf phi1Collapse5 a 2 z` with `h_sw34 (z 3) (z 4)`
    have hsw_eq : sweepProf phi1Collapse5 a 2 z =
        update (update (collapseUpperProf P phi1Collapse5 a 2) (w3Sub 2) (z 3)) (w3Sub 3) (z 4) := by
      funext u
      by_cases hu3 : u = w3Sub 3
      · subst hu3
        have hw : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true (w3Sub 3).1) < 4 := by decide
        have hm : missCoord (Fin.insertNth (2 : Fin 5) true (w3Sub 3).1) = 4 := by decide
        rw [update_self]; unfold sweepProf; rw [dite_eq_right hw, hm]
      · by_cases hu2 : u = w3Sub 2
        · subst hu2
          have hw : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true (w3Sub 2).1) < 4 := by decide
          have hm : missCoord (Fin.insertNth (2 : Fin 5) true (w3Sub 2).1) = 3 := by decide
          rw [update_of_ne hu3, update_self]; unfold sweepProf; rw [dite_eq_right hw, hm]
        · rw [update_of_ne hu3, update_of_ne hu2]
          unfold sweepProf collapseUpperProf
          split_ifs with hw
          · rfl
          · have hm : missCoord (Fin.insertNth (2 : Fin 5) true u.1) = 0 ∨
                missCoord (Fin.insertNth (2 : Fin 5) true u.1) = 1 := by
              revert u hw hu2 hu3; decide
            rcases hm with h0 | h1
            · rw [h0, hz0]; rfl
            · rw [h1, hz1]; rfl
    rw [hsw_eq]
    exact h_sw34 (z 3) (z 4)
  -- Step 4: invoke `LeafBetaLemma9.clearTwoSlots_eq_zero_of_s1_pointwise` and project by `projPhi1Up2`
  obtain ⟨hCA, hCB⟩ := clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS hα hAeq hBeq
    phi1Collapse5 2 1 0 (by decide) (by decide) (by decide) hlow1_facS (hlowA 1) hαg_ne
    inclPhi1Up2 (fun u hw ↦ by unfold inclPhi1Up2; rw [dite_eq_left hw]) G hG_ne hpt
  rw [upSlot_2_1_eq, upSlot_2_0_eq, clearTwoSlots_comm _ _ _ (by decide)] at hCA hCB
  have hprojA := congrArg (rename projPhi1Up2) hCA
  have hprojB := congrArg (rename projPhi1Up2) hCB
  rw [map_zero, rename_clearTwoSlots] at hprojA hprojB
  have hcomp_incl : projPhi1Up2 ∘ inclPhi1Up2 = pairCollapse23 := funext projPhi1Up2_incl
  have hproj_α : rename projPhi1Up2 αg = rename shiftS1ToH23 α := by
    rw [hαg_def, rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi1Up2_lower1 u (hα_sub hu)
  have hproj_β : rename projPhi1Up2 βg = rename shiftS1ToH23 β := by
    rw [hβg_def, rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi1Up2_lower1 u (hβ_sub hu)
  rw [hcomp_incl, hproj_α, hproj_β] at hprojA hprojB
  exact ⟨hprojA, hprojB⟩

end LeafBetaH2PhiS0

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
