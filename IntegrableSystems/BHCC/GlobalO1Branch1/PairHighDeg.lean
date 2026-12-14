module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairJetBridge
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairHighDegData

/-!
# Complete All-Torus Pair High-Degree Injectivity (`d ≥ 5`, ALL `r ∈ (Kˣ)⁴`)

Proves unconditionally over EVERY field `K` of characteristic zero and EVERY Segre gradient
`r : Fin 4 → K` with `∀ i, r i ≠ 0` (covering the entire 4-torus `(Kˣ)⁴`, ALL 7 mixed projective
sign corners, AND the projective diagonal corner `(1, 1, 1, 1)` simultaneously!) that for EVERY
degree `d ≥ 5`:

  `pair_high_deg_injective`:
    if `Flo, Fup : MvPolynomial (Vertex 4) K` are homogeneous squarefree of degree `d ≥ 5` and
    `∀ e face, pairConsecDefect r Flo Fup e face = 0`, then `Flo = 0 ∧ Fup = 0`.

Proof architecture (100% weight-independent, zero matrices, zero case splits on `r`):
1. The 24 pair adjacent-pair lowering rules `pairCleanRulesList` (12 same-side `LL` rules +
   12 cross-face `LU` rules, proved uniformly from `PairJetBridge.pair_dirDeriv_LL_faceEq` +
   `cond12_LL_of_faceEq` and `pair_dirDeriv_LU_faceEq` + `cond12_cross_LU_of_pairEq`) act
   PURELY on `Flo` alone, giving for every triggered `(d-1)`-subset `T` a 4-vertex relation
     `∑_{v ∈ Q \ T} w_v * Flo.coeff(T ∪ {v}) = 0`
   with ALL 4 weights `w_v ≠ 0`.
2. **Stage 0 (`pair_stage0_zero`)**: if `|S ∩ Q| ≥ 3` and `S \ Q` satisfies the trigger, then
   `Flo.coeff(S) = 0`.
3. **Degrees `d ≥ 9` (`pair_ge9_lo_eq_zero`)**: 5-line Pigeonhole Principle on the 4 parallel
   `j = 0` 2-faces immediately triggers `pair_stage0_zero` for every `S` of size `d ≥ 9`.
4. **Degrees `d = 5, 6, 7, 8`**: pure-`Bool` depth-16 `PairMaskTrie` verification of the compact
   4,261-step unit-propagation (+ 1 triangle at `d = 5`) witness lists in `PairHighDegData`.
5. **Antipodal transfer (`pairConsecDefect_anti`)**: immediately yields `Fup = 0` as well!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.GlobalO1Branch1.PairHighDegData

/-! ## 1. The 24 pair adjacent-pair lowering rules (12 `LL` + 12 cross-face `LU`) -/

/-- A clean pair adjacent-pair lowering rule acting purely on `Flo`:
- `isCross = false` (`LL`): `adjSol` vanishes on `U_k, U_{k+1}` and agrees on `L_k, L_{k+1}` (`tBad = true`);
- `isCross = true` (`LU`): `adjSol` vanishes on `U_k, L_{k+1}` (`tBad = false`). -/
structure PairCleanRule where
  j : Fin 4
  b0 : Bool
  b1 : Bool
  b2 : Bool
  isCross : Bool
  k : Fin 4
  q0 : Fin 16
  q1 : Fin 16
  q2 : Fin 16
  q3 : Fin 16
  tAxis : Fin 4
  tBad : Bool
  deriving DecidableEq

def PairCleanRule.b (R : PairCleanRule) : Fin 3 → Bool := ![R.b0, R.b1, R.b2]
def PairCleanRule.qList (R : PairCleanRule) : List (Fin 16) := [R.q0, R.q1, R.q2, R.q3]
def PairCleanRule.qMask (R : PairCleanRule) : ℕ :=
  (1 <<< R.q0.val) ||| (1 <<< R.q1.val) ||| (1 <<< R.q2.val) ||| (1 <<< R.q3.val)
def PairCleanRule.qFinset (R : PairCleanRule) : Finset (Vertex 4) :=
  {vtx R.q0, vtx R.q1, vtx R.q2, vtx R.q3}

def pairCleanRulesList : List PairCleanRule := [
  ⟨0, false, false, false, false, 2, 0, 1, 2, 3, 2, true⟩,
  ⟨0, false, false, false, false, 3, 0, 1, 2, 3, 3, true⟩,
  ⟨0, false, false, true, false, 2, 8, 9, 10, 11, 2, true⟩,
  ⟨0, false, false, true, true, 3, 8, 9, 10, 11, 3, false⟩,
  ⟨0, false, true, false, true, 2, 4, 5, 6, 7, 2, false⟩,
  ⟨0, false, true, true, true, 2, 12, 13, 14, 15, 2, false⟩,
  ⟨0, true, false, false, false, 3, 4, 5, 6, 7, 3, true⟩,
  ⟨0, true, false, true, true, 3, 12, 13, 14, 15, 3, false⟩,
  ⟨1, false, false, false, false, 3, 0, 2, 4, 6, 3, true⟩,
  ⟨1, false, false, true, true, 3, 8, 10, 12, 14, 3, false⟩,
  ⟨1, true, false, false, false, 3, 1, 3, 5, 7, 3, true⟩,
  ⟨1, true, false, true, true, 3, 9, 11, 13, 15, 3, false⟩,
  ⟨2, false, false, false, false, 0, 0, 2, 4, 6, 0, true⟩,
  ⟨2, false, false, true, false, 0, 8, 10, 12, 14, 0, true⟩,
  ⟨2, false, true, false, true, 0, 1, 3, 5, 7, 0, false⟩,
  ⟨2, false, true, true, true, 0, 9, 11, 13, 15, 0, false⟩,
  ⟨3, false, false, false, false, 0, 0, 4, 8, 12, 0, true⟩,
  ⟨3, false, false, false, false, 1, 0, 4, 8, 12, 1, true⟩,
  ⟨3, false, false, true, false, 0, 2, 6, 10, 14, 0, true⟩,
  ⟨3, false, false, true, true, 1, 2, 6, 10, 14, 1, false⟩,
  ⟨3, false, true, false, true, 0, 1, 5, 9, 13, 0, false⟩,
  ⟨3, false, true, true, true, 0, 3, 7, 11, 15, 0, false⟩,
  ⟨3, true, false, false, false, 1, 1, 5, 9, 13, 1, true⟩,
  ⟨3, true, false, true, true, 1, 3, 7, 11, 15, 1, false⟩
]

theorem pairCleanRulesList_length : pairCleanRulesList.length = 24 := by decide

def pairCleanRule (idx : Fin 24) : PairCleanRule :=
  pairCleanRulesList[idx.val]'(by rw [pairCleanRulesList_length]; exact idx.isLt)

/-- Boolean support predicate for `adjSol r j b`. -/
def pairAdjSupp (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) : Bool :=
  let v := vtx5 w
  (v (otherCoords j 0) == b 0) && (v (otherCoords j 1) == b 1) && (v (otherCoords j 2) == b 2)

/-- Verify all combinatorial properties of the 24 pair clean rules in one `decide +kernel` check! -/
private def checkPairCleanRule (R : PairCleanRule) : Bool :=
  let b := R.b
  -- 1. `U_k` is always empty!
  (List.finRange 16).all (fun v ↦ !pairAdjSupp R.j b (insertBit v R.k.castSucc true)) &&
  -- 2. If `isCross = false` (`LL`): `U_{k+1}` is empty and `L_k = L_{k+1}` with matching exponents;
  --    If `isCross = true` (`LU`): `L_{k+1}` is empty.
  (if R.isCross then
    (List.finRange 16).all (fun v ↦
      !pairAdjSupp R.j b (insertBit v R.k.succ false) &&
      (pairAdjSupp R.j b (insertBit v R.k.castSucc false) == R.qList.elem v))
   else
    (List.finRange 16).all (fun v ↦
      let w0 := insertBit v R.k.castSucc false
      let w1 := insertBit v R.k.succ false
      let s0 := pairAdjSupp R.j b w0
      let s1 := pairAdjSupp R.j b w1
      let e0 := (if vtx5 w0 R.j.castSucc then 1 else 0) + (if vtx5 w0 R.j.succ then 1 else 0)
      let e1 := (if vtx5 w1 R.j.castSucc then 1 else 0) + (if vtx5 w1 R.j.succ then 1 else 0)
      !pairAdjSupp R.j b (insertBit v R.k.succ true) &&
      (s0 == s1) && (!s0 || e0 == e1) && (s0 == R.qList.elem v))) &&
  -- 3. `q0 < q1 < q2 < q3`, `tAxis == k`, `tBad == !isCross`
  (R.q0 < R.q1) && (R.q1 < R.q2) && (R.q2 < R.q3) &&
  (R.tAxis == R.k) && (R.tBad == !R.isCross)

private theorem all_pairCleanRules_ok : pairCleanRulesList.all checkPairCleanRule = true := by
  decide +kernel

/-! ## 2. Soundness of the 24 pair rules on `Flo` alone -/

private theorem degreeOf_homogSqPart_le_one {K : Type*} [CommRing K]
    (d : ℕ) (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (homogSqPart d F).degreeOf v ≤ 1 := by
  classical
  unfold homogSqPart
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

private theorem coeff_dirDeriv_sqExp' {K : Type*} [CommRing K]
    (w : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K} (hF : ∀ v, F.degreeOf v ≤ 1)
    (T : Finset (Vertex 4)) :
    (dirDeriv w F).coeff (sqExp T) =
      ∑ v : Vertex 4, if v ∈ T then 0 else w v * F.coeff (sqExp (insert v T)) := by
  classical
  unfold dirDeriv
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coeff_C_mul, coeff_pderiv]
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv]
    have hgt : 1 < (sqExp T + Finsupp.single v 1 : Vertex 4 →₀ ℕ) v := by simp [sqExp_apply, hv]
    have hnot : sqExp T + Finsupp.single v 1 ∉ F.support := by
      intro hmem; have hle := (monomial_le_degreeOf v hmem).trans (hF v); omega
    rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
  · rw [ite_eq_right hv]
    have hsq : sqExp T + Finsupp.single v 1 = sqExp (insert v T) := by
      ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv, Ne.symm huv]
    rw [hsq, show (sqExp T v : ℕ) = 0 by simp [sqExp_apply, hv]]; simp

private theorem degreeOf_dirDeriv_le_one' {K : Type*} [CommRing K]
    (w : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K} (hF : ∀ v, F.degreeOf v ≤ 1)
    (u : Vertex 4) : (dirDeriv w F).degreeOf u ≤ 1 := by
  unfold dirDeriv
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  have hpd : (pderiv v F).degreeOf u ≤ F.degreeOf u := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : (pderiv v F).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hne' : F.coeff (m + Finsupp.single v 1) ≠ 0 := fun h ↦ hne (by simp [h])
    have hmem : m + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr hne'
    have hle : m u ≤ (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) u := by simp
    exact hle.trans (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) hmem)
  exact hpd.trans (hF u)

/-- **Master 24-Rule Pair Condition 1 & 2 on `Flo` ALONE (with explicit weights):**
For every `r ∈ (Kˣ)⁴`, every multiaffine pair `(Flo, Fup)` with `pairConsecDefect r Flo Fup = 0`,
and every rule `idx : Fin 24`, let `R := pairCleanRule idx` and
`w := faceEval (adjSol r R.j R.b) R.k.castSucc false`. Then:
1. `∀ v ∈ R.qFinset, w v ≠ 0` and `∀ v ∉ R.qFinset, w v = 0`;
2. **Condition 1:** for every `T` with `≥ 2` vertices having `v R.tAxis = R.tBad`,
   `∑ v ∈ R.qFinset, (if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T))) = 0`;
3. **Condition 2:** for every `T` with all vertices having `v R.tAxis ≠ R.tBad`, and any `u₁, u₂`
   having `u₁ R.tAxis = R.tBad` and `u₂ R.tAxis = R.tBad`,
   `segreGrad r (vtxBit u₂) * (∑ v ∈ R.qFinset, if v ∈ insert u₁ T then 0 else w v * Flo.coeff (sqExp (insert v (insert u₁ T)))) =`
   `segreGrad r (vtxBit u₁) * (∑ v ∈ R.qFinset, if v ∈ insert u₂ T then 0 else w v * Flo.coeff (sqExp (insert v (insert u₂ T))))`. -/
theorem pairCleanRule_cond12 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) :
    let R := pairCleanRule idx
    let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc false
    (∀ v ∈ R.qFinset, w v ≠ 0) ∧
    (∀ T : Finset (Vertex 4),
      2 ≤ (T.filter fun v ↦ v R.tAxis = R.tBad).card →
      ∑ v ∈ R.qFinset, (if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T))) = 0) ∧
    (∀ (T : Finset (Vertex 4)), (∀ x ∈ T, x R.tAxis = !R.tBad) →
      ∀ u₁ u₂ : Vertex 4, u₁ R.tAxis = R.tBad → u₂ R.tAxis = R.tBad →
        segreGrad r (vtxBit u₂) *
          (∑ v ∈ R.qFinset, if v ∈ insert u₁ T then 0 else w v * Flo.coeff (sqExp (insert v (insert u₁ T)))) =
        segreGrad r (vtxBit u₁) *
          (∑ v ∈ R.qFinset, if v ∈ insert u₂ T then 0 else w v * Flo.coeff (sqExp (insert v (insert u₂ T))))) := by
  have _ := hUpMA
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set R := pairCleanRule idx
  have hR_ok : checkPairCleanRule R = true :=
    (List.all_eq_true.mp all_pairCleanRules_ok) R (List.getElem_mem _)
  unfold checkPairCleanRule at hR_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hR_ok
  obtain ⟨⟨⟨⟨⟨⟨hUk0, hmid⟩, _⟩, _⟩, _⟩, htAx⟩, htBad⟩ := hR_ok
  let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc false
  have hadj_iff : ∀ u : Fin 32, pairAdjSupp R.j R.b u = true ↔
      (vtx5 u (otherCoords R.j 0) = R.b 0 ∧
       vtx5 u (otherCoords R.j 1) = R.b 1 ∧
       vtx5 u (otherCoords R.j 2) = R.b 2) := by
    intro u; simp [pairAdjSupp, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hadj_zero : ∀ u : Fin 32, pairAdjSupp R.j R.b u = false → adjSol r R.j R.b u = 0 := by
    intro u hu; unfold adjSol; rw [ite_eq_right]
    intro h; have := (hadj_iff u).mpr h; rw [hu] at this; exact Bool.noConfusion this
  have hadj_ne : ∀ u : Fin 32, pairAdjSupp R.j R.b u = true → adjSol r R.j R.b u ≠ 0 := by
    intro u hu; unfold adjSol; rw [ite_eq_left ((hadj_iff u).mp hu)]
    exact pow_ne_zero _ (neg_ne_zero.mpr (hr R.j))
  have hu0 : ∀ v : Vertex 4, faceEval (adjSol r R.j R.b) R.k.castSucc true v = 0 := fun v ↦
    hadj_zero _ (hUk0 (vtxBit v) (List.mem_finRange _))
  have hw_supp : ∀ v : Fin 16, pairAdjSupp R.j R.b (insertBit v R.k.castSucc false) = R.qList.elem v := by
    intro v
    cases hC : R.isCross with
    | true =>
      simp only [hC, ite_true, List.all_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hmid
      exact (hmid v (List.mem_finRange _)).2
    | false =>
      simp only [hC, Bool.false_eq_true, ite_false, List.all_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hmid
      exact (hmid v (List.mem_finRange _)).2
  have hw_mem_iff : ∀ v : Vertex 4, v ∈ R.qFinset ↔ pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false) = true := by
    intro v; rw [hw_supp (vtxBit v)]
    simp only [PairCleanRule.qFinset, PairCleanRule.qList, List.elem_eq_mem, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp [vtxBit_vtx]
    · rintro (h | h | h | h)
      · left; rw [← vtx_vtxBit v, h]
      · right; left; rw [← vtx_vtxBit v, h]
      · right; right; left; rw [← vtx_vtxBit v, h]
      · right; right; right; rw [← vtx_vtxBit v, h]
  have hsum_eq : ∀ S : Finset (Vertex 4),
      (∑ v ∈ R.qFinset, if v ∈ S then 0 else w v * Flo.coeff (sqExp (insert v S))) =
        (dirDeriv w Flo).coeff (sqExp S) := fun S ↦ by
    rw [coeff_dirDeriv_sqExp' w hLoMA]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
    have hsuppF : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false) = false := by
      cases h : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false)
      · rfl
      · exact absurd ((hw_mem_iff v).mpr h) hvnot
    have hw0 : w v = 0 := hadj_zero _ hsuppF
    split_ifs <;> simp [hw0]
  have hG12 :
      (∀ S : Finset (Vertex 4), 2 ≤ (S.filter fun v ↦ v R.tAxis = R.tBad).card →
        (dirDeriv w Flo).coeff (sqExp S) = 0) ∧
      (∀ (T : Finset (Vertex 4)), (∀ x ∈ T, x R.tAxis = !R.tBad) →
        ∀ u₁ u₂ : Vertex 4, u₁ R.tAxis = R.tBad → u₂ R.tAxis = R.tBad →
          segreGrad r (vtxBit u₂) * (dirDeriv w Flo).coeff (sqExp (insert u₁ T)) =
            segreGrad r (vtxBit u₁) * (dirDeriv w Flo).coeff (sqExp (insert u₂ T))) := by
    rw [htAx, htBad]
    cases hC : R.isCross with
    | false =>
      simp only [Bool.not_false, Bool.not_true]
      simp only [hC, Bool.false_eq_true, ite_false, List.all_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hmid
      have hu1 : ∀ v : Vertex 4, faceEval (adjSol r R.j R.b) R.k.succ true v = 0 := fun v ↦
        hadj_zero _ (hmid (vtxBit v) (List.mem_finRange _)).1.1.1
      have hl : faceEval (adjSol r R.j R.b) R.k.castSucc false = faceEval (adjSol r R.j R.b) R.k.succ false := by
        funext v
        have hm := hmid (vtxBit v) (List.mem_finRange _)
        have hs01 : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false) =
            pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.succ false) := hm.1.1.2
        cases h0 : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false)
        · have h1 : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.succ false) = false := by rw [← hs01, h0]
          simp only [faceEval, hadj_zero _ h0, hadj_zero _ h1]
        · have h1 : pairAdjSupp R.j R.b (insertBit (vtxBit v) R.k.succ false) = true := by rw [← hs01, h0]
          have hexp := hm.1.2.resolve_left (by simp [h0])
          unfold faceEval adjSol
          rw [ite_eq_left ((hadj_iff _).mp h0), ite_eq_left ((hadj_iff _).mp h1), hexp]
      have hfeq : ∀ e : Fin 26 → K,
          eval (faceEval (linSolTorus r e) R.k.castSucc false) (dirDeriv w Flo) =
          eval (faceEval (linSolTorus r e) R.k.succ false) (dirDeriv w Flo) := fun e ↦
        pair_dirDeriv_LL_faceEq hdef R.j R.b R.k (hr R.k) hu0 hu1 hl e
      exact cond12_LL_of_faceEq hr (degreeOf_dirDeriv_le_one' w hLoMA) hfeq
    | true =>
      simp only [Bool.not_true, Bool.not_false]
      simp only [hC, ite_true, List.all_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hmid
      have hl1 : ∀ v : Vertex 4, faceEval (adjSol r R.j R.b) R.k.succ false v = 0 := fun v ↦
        hadj_zero _ (hmid (vtxBit v) (List.mem_finRange _)).1
      let wU : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.succ true
      have hpair : ∀ e : Fin 26 → K,
          r R.k * eval (faceEval (linSolTorus r e) R.k.castSucc false) (dirDeriv w Flo) =
            eval (faceEval (linSolTorus r e) R.k.succ true) (dirDeriv wU Fup) := fun e ↦
        pair_dirDeriv_LU_faceEq hdef R.j R.b R.k hu0 hl1 e
      exact cond12_cross_LU_of_pairEq hr (degreeOf_dirDeriv_le_one' w hLoMA) hpair
  refine ⟨fun v hv ↦ hadj_ne _ ((hw_mem_iff v).mp hv),
    fun T hT ↦ (hsum_eq T).trans (hG12.1 T hT),
    fun T hT u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  rw [hsum_eq (insert u₁ T), hsum_eq (insert u₂ T)]
  exact hG12.2 T hT u₁ u₂ hu₁ hu₂

/-- **Master 24-Rule Pair Linear Relation on `Flo` ALONE (existential form):** -/
theorem pairCleanRule_relation {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) :
    ∃ w : Vertex 4 → K,
      (∀ v ∈ (pairCleanRule idx).qFinset, w v ≠ 0) ∧
      ∀ T : Finset (Vertex 4),
        2 ≤ (T.filter fun v ↦ v (pairCleanRule idx).tAxis = (pairCleanRule idx).tBad).card →
        ∑ v ∈ (pairCleanRule idx).qFinset,
          (if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T))) = 0 :=
  let h := pairCleanRule_cond12 hr hLoMA hUpMA hdef idx
  ⟨_, h.1, h.2.1⟩

/-! ## 3. Universal Stage 0, `d ≥ 9` Pigeonhole, and `MaskTrie` Pure-`Bool` Engine -/

theorem pair_stage0_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) {S : Finset (Vertex 4)}
    (hcard : 3 ≤ (S ∩ (pairCleanRule idx).qFinset).card)
    (htrig : 2 ≤ ((S \ (pairCleanRule idx).qFinset).filter fun v ↦
      v (pairCleanRule idx).tAxis = (pairCleanRule idx).tBad).card) :
    Flo.coeff (sqExp S) = 0 := by
  classical
  obtain ⟨w, hw_ne, hrel⟩ := pairCleanRule_relation hr hLoMA hUpMA hdef idx
  set Q := (pairCleanRule idx).qFinset
  have hQ4 : Q.card = 4 := by
    have hR_ok := (List.all_eq_true.mp all_pairCleanRules_ok) (pairCleanRule idx) (List.getElem_mem _)
    unfold checkPairCleanRule at hR_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_ok
    obtain ⟨⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩, _⟩ := hR_ok
    have hne01 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
    have hne02 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
    have hne03 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
    have hne12 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
    have hne13 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
    have hne23 : vtx (pairCleanRule idx).q2 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
    simp only [Q, PairCleanRule.qFinset]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
  have htrig_mono : ∀ T : Finset (Vertex 4), S \ Q ⊆ T →
      2 ≤ (T.filter fun v ↦ v (pairCleanRule idx).tAxis = (pairCleanRule idx).tBad).card :=
    fun T hsub ↦ htrig.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  have hle4 : (S ∩ Q).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans hQ4.le
  rcases Nat.eq_or_lt_of_le hle4 with h4 | hlt4
  · have hQS : Q ⊆ S := by
      have heq : S ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heq ▸ Finset.inter_subset_left
    have hvQ : vtx (pairCleanRule idx).q0 ∈ Q := by simp [Q, PairCleanRule.qFinset]
    let v := vtx (pairCleanRule idx).q0
    have hvS : v ∈ S := hQS hvQ
    have hsub : S \ Q ⊆ S.erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hvQ), (Finset.mem_sdiff.mp hx).1⟩
    have h0 := hrel (S.erase v) (htrig_mono _ hsub)
    rw [Finset.sum_eq_single v] at h0
    · rw [ite_eq_right (Finset.notMem_erase v S), Finset.insert_erase hvS] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hw_ne v hvQ)
    · intro u hu huv; rw [ite_eq_left (Finset.mem_erase.mpr ⟨huv, hQS hu⟩)]
    · intro h; exact absurd hvQ h
  · have hcard3 : (S ∩ Q).card = 3 := by omega
    have hdiff1 : (Q \ S).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter Q S
      rw [Finset.inter_comm, hcard3, hQ4] at h; omega
    obtain ⟨d4, hd4_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hd4Q : d4 ∈ Q := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).1
    have hd4S : d4 ∉ S := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).2
    obtain ⟨a, _, hrest2⟩ := Finset.card_eq_succ.mp hcard3
    obtain ⟨b, c, hbc, hrest_eq⟩ := Finset.card_eq_two.mp hrest2.2.2
    have hSQ_eq : S ∩ Q = {a, b, c} := by rw [← hrest2.2.1, hrest_eq]
    have hab : a ≠ b := fun h ↦ hrest2.1 (by rw [hrest_eq, h]; simp)
    have hac : a ≠ c := fun h ↦ hrest2.1 (by rw [hrest_eq, h]; simp)
    have haSQ : a ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have hbSQ : b ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have hcSQ : c ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have haS := (Finset.mem_inter.mp haSQ).1; have haQ := (Finset.mem_inter.mp haSQ).2
    have hbS := (Finset.mem_inter.mp hbSQ).1; have hbQ := (Finset.mem_inter.mp hbSQ).2
    have hcS := (Finset.mem_inter.mp hcSQ).1; have hcQ := (Finset.mem_inter.mp hcSQ).2
    have had4 : a ≠ d4 := fun h ↦ hd4S (h ▸ haS)
    have hbd4 : b ≠ d4 := fun h ↦ hd4S (h ▸ hbS)
    have hcd4 : c ≠ d4 := fun h ↦ hd4S (h ▸ hcS)
    have hQ_eq : Q = {a, b, c, d4} := by
      have hsub : {a, b, c, d4} ⊆ Q := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({a, b, c, d4} : Finset (Vertex 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had4]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd4]), Finset.card_pair hcd4]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let U := S \ Q
    have hS_eq : S = insert a (insert b (insert c U)) := by
      ext x; simp only [U, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hxQ : x ∈ Q
        · have hxSQ : x ∈ S ∩ Q := Finset.mem_inter.mpr ⟨hx, hxQ⟩
          rw [hSQ_eq] at hxSQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxSQ; tauto
        · right; right; right; exact ⟨hx, hxQ⟩
      · rintro (rfl | rfl | rfl | ⟨hx, _⟩) <;> assumption
    have hU_disj : ∀ x ∈ Q, x ∉ U := fun x hx h ↦ (Finset.mem_sdiff.mp h).2 hx
    have hrel2 : ∀ (p1 p2 p3 p4 : Vertex 4),
        Q = {p1, p2, p3, p4} →
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        w p3 * Flo.coeff (sqExp (insert p3 (insert p1 (insert p2 U)))) +
        w p4 * Flo.coeff (sqExp (insert p4 (insert p1 (insert p2 U)))) = 0 := by
      intro p1 p2 p3 p4 hQp h12 h13 h14 h23 h24 h34
      let T := insert p1 (insert p2 U)
      have h0 := hrel T (htrig_mono T (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
      rw [hQp, Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34] at h0
      have hp1T : p1 ∈ T := Finset.mem_insert_self _ _
      have hp2T : p2 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp3T : p3 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h13.symm, h23.symm, hU_disj p3 (by rw [hQp]; simp)⟩
      have hp4T : p4 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h14.symm, h24.symm, hU_disj p4 (by rw [hQp]; simp)⟩
      simp only [hp1T, hp2T, hp3T, hp4T, ite_true, ite_false, zero_add] at h0; exact h0
    have heq1 := hrel2 a b c d4 hQ_eq hab hac had4 hbc hbd4 hcd4
    have heq2 := hrel2 a c b d4 (by rw [hQ_eq, Finset.insert_comm b c]) hac hab had4 hbc.symm hcd4 hbd4
    have heq3 := hrel2 a d4 b c (by
      rw [hQ_eq, Finset.pair_comm c d4, Finset.insert_comm b d4 {c}]) had4 hab hac hbd4.symm hcd4.symm hbc
    have hs_abc : insert c (insert a (insert b U)) = S := by
      rw [hS_eq, Finset.insert_comm c a, Finset.insert_comm c b]
    have hs_abc2 : insert b (insert a (insert c U)) = S := by
      rw [hS_eq, Finset.insert_comm b a]
    have hs_abd : insert d4 (insert a (insert b U)) = insert b (insert a (insert d4 U)) := by
      rw [Finset.insert_comm d4 a, Finset.insert_comm d4 b, Finset.insert_comm a b]
    have hs_acd : insert d4 (insert a (insert c U)) = insert c (insert a (insert d4 U)) := by
      rw [Finset.insert_comm d4 a, Finset.insert_comm d4 c, Finset.insert_comm a c]
    rw [hs_abc, hs_abd] at heq1; rw [hs_abc2, hs_acd] at heq2
    have h2S : (2 : K) * w b * w c * Flo.coeff (sqExp S) = 0 := by
      linear_combination w b * heq1 + w c * heq2 - w d4 * heq3
    exact (mul_eq_zero.mp h2S).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (hw_ne b hbQ)) (hw_ne c hcQ))

/-- **Degrees `d ≥ 9` Universal Pair `Flo = 0` (5-line Pigeonhole Proof!):** -/
theorem pair_ge9_lo_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 9 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 := by
  classical
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hLo]; exact fun v ↦ degreeOf_homogSqPart_le_one d Flo v
  rw [← hLo]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcardS : S.card = d := (Finset.mem_powersetCard.mp hS).2
  let Q0 := (pairCleanRule 0).qFinset
  let Q1 := (pairCleanRule 4).qFinset
  let Q2 := (pairCleanRule 2).qFinset
  let Q3 := (pairCleanRule 5).qFinset
  have hcov : ∀ v : Vertex 4, v ∈ Q0 ∨ v ∈ Q1 ∨ v ∈ Q2 ∨ v ∈ Q3 := by
    intro v; rw [← vtx_vtxBit v]; generalize vtxBit v = x; revert x; decide +kernel
  have hsum_ge : S.card ≤ (S ∩ Q0).card + (S ∩ Q1).card + (S ∩ Q2).card + (S ∩ Q3).card := by
    have hsub : S ⊆ ((S ∩ Q0) ∪ (S ∩ Q1)) ∪ ((S ∩ Q2) ∪ (S ∩ Q3)) := by
      intro v hv; simp only [Finset.mem_union, Finset.mem_inter]; rcases hcov v with h | h | h | h <;> tauto
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) |>.trans (by omega))
  have hkill_pair : ∀ (i1 i2 : Fin 24),
      (pairCleanRule i1).qFinset = (pairCleanRule i2).qFinset →
      (∀ v : Vertex 4, v ∉ (pairCleanRule i1).qFinset →
        v (pairCleanRule i1).tAxis = (pairCleanRule i1).tBad ∨ v (pairCleanRule i2).tAxis = (pairCleanRule i2).tBad) →
      3 ≤ (S ∩ (pairCleanRule i1).qFinset).card →
      Flo.coeff (sqExp S) = 0 := by
    intro i1 i2 hQeq hdisj hge3
    set U := S \ (pairCleanRule i1).qFinset
    have hQle4 : (pairCleanRule i1).qFinset.card ≤ 4 := by
      simp only [PairCleanRule.qFinset]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    have hUge5 : 5 ≤ U.card := by
      have hS9 : 9 ≤ S.card := by omega
      have h := Finset.card_sdiff_add_card_inter S (pairCleanRule i1).qFinset
      change U.card + (S ∩ (pairCleanRule i1).qFinset).card = S.card at h
      have hinter : (S ∩ (pairCleanRule i1).qFinset).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hQle4
      omega
    have hUcov : U.card ≤
        (U.filter fun v ↦ v (pairCleanRule i1).tAxis = (pairCleanRule i1).tBad).card +
        (U.filter fun v ↦ v (pairCleanRule i2).tAxis = (pairCleanRule i2).tBad).card := by
      have hsub : U ⊆ (U.filter fun v ↦ v (pairCleanRule i1).tAxis = (pairCleanRule i1).tBad) ∪
          (U.filter fun v ↦ v (pairCleanRule i2).tAxis = (pairCleanRule i2).tBad) := by
        intro v hv; simp only [Finset.mem_union, Finset.mem_filter]
        rcases hdisj v (Finset.mem_sdiff.mp hv).2 with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases h1 : 2 ≤ (U.filter fun v ↦ v (pairCleanRule i1).tAxis = (pairCleanRule i1).tBad).card
    · exact pair_stage0_zero hr hLoMA hUpMA hdef i1 hge3 h1
    · have h2 : 2 ≤ ((S \ (pairCleanRule i2).qFinset).filter fun v ↦
          v (pairCleanRule i2).tAxis = (pairCleanRule i2).tBad).card := by
        rw [← hQeq]
        change 2 ≤ (U.filter fun v ↦ v (pairCleanRule i2).tAxis = (pairCleanRule i2).tBad).card
        omega
      exact pair_stage0_zero hr hLoMA hUpMA hdef i2 (hQeq ▸ hge3) h2
  have hc0 : Flo.coeff (sqExp S) = 0 := by
    by_cases h0 : 3 ≤ (S ∩ Q0).card
    · exact hkill_pair 0 1 rfl (fun v hv ↦ by
        rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h0
    · by_cases h1 : 3 ≤ (S ∩ Q1).card
      · exact hkill_pair 4 6 rfl (fun v hv ↦ by
          rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h1
      · by_cases h2 : 3 ≤ (S ∩ Q2).card
        · exact hkill_pair 2 3 rfl (fun v hv ↦ by
            rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h2
        · have h3 : 3 ≤ (S ∩ Q3).card := by omega
          exact hkill_pair 5 7 rfl (fun v hv ↦ by
            rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h3
  rw [hc0, map_zero, zero_mul]

/-! ## 4. Pure-`Bool` depth-16 `PairMaskTrie` verifier for `d = 5, 6, 7, 8` -/

private def pMaskOf (S : Finset (Vertex 4)) : ℕ :=
  ∑ v ∈ S, 1 <<< (vtxBit v).val

private def pFinsetOfMask (m : ℕ) : Finset (Vertex 4) :=
  (Finset.univ : Finset (Fin 16)).filter (fun u ↦ m.testBit u.val) |>.image vtx

private theorem mem_pFinsetOfMask (m : ℕ) (v : Vertex 4) :
    v ∈ pFinsetOfMask m ↔ m.testBit (vtxBit v).val = true := by
  classical
  simp only [pFinsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [vtxBit_vtx]
  · intro h; exact ⟨vtxBit v, h, vtx_vtxBit v⟩

private theorem pTestBit_add_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) (i : ℕ) :
    (a + b).testBit i = (a.testBit i || b.testBit i) := by
  induction i generalizing a b with
  | zero =>
    have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega
  | succ k ih =>
    have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
    have hcarry : (a + b) / 2 = a / 2 + b / 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega
    have hdiv : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      have hj := congrArg (fun x ↦ x.testBit (j + 1)) h
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hj
      rw [Nat.testBit_and, Nat.zero_testBit]; exact hj
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hcarry]
    exact ih hdiv

private theorem pTestBit_sum_pow2 (S : Finset (Fin 16)) (u : Fin 16) :
    (∑ x ∈ S, 1 <<< x.val).testBit u.val = decide (u ∈ S) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (1 <<< a.val) &&& (∑ x ∈ S, 1 <<< x.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
      by_cases hia : i = a.val
      · subst hia; have := ih a; simp only [ha, decide_false] at this; simp [this]
      · by_cases hle : a.val ≤ i
        · have hpos : i - a.val ≠ 0 := by omega
          have h0 : Nat.testBit 1 (i - a.val) = false := by
            cases hsub : i - a.val with
            | zero => exact absurd hsub hpos
            | succ k => simp [Nat.testBit_succ]
          simp [hle, h0]
        · simp [hle]
    rw [pTestBit_add_of_and_eq_zero hdisj, ih]
    by_cases hua : u = a
    · subst hua; simp
    · have hne : a.val ≠ u.val := fun h ↦ hua (Fin.ext h.symm)
      have h0 : (1 <<< a.val).testBit u.val = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : a.val ≤ u.val
        · have hpos : u.val - a.val ≠ 0 := by omega
          cases hsub : u.val - a.val with
          | zero => exact absurd hsub hpos
          | succ k => simp [hle, Nat.testBit_succ]
        · simp [hle]
      simp [h0, hua]

private theorem pFinsetOfMask_pMaskOf (S : Finset (Vertex 4)) : pFinsetOfMask (pMaskOf S) = S := by
  classical
  ext v; rw [mem_pFinsetOfMask]
  have hm : pMaskOf S = ∑ x ∈ S.image vtxBit, 1 <<< x.val := by
    unfold pMaskOf; rw [Finset.sum_image (fun a _ b _ h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]
  rw [hm, pTestBit_sum_pow2]; simp only [Finset.mem_image, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [show u = v by rw [← vtx_vtxBit u, ← vtx_vtxBit v, heq]] at hu,
         fun hv ↦ ⟨v, hv, rfl⟩⟩

private theorem pMaskOf_lt_65536 (S : Finset (Vertex 4)) : pMaskOf S < 65536 := by
  classical
  have hm : pMaskOf S = ∑ x ∈ S.image vtxBit, 1 <<< x.val := by
    unfold pMaskOf; rw [Finset.sum_image (fun a _ b _ h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]
  rw [hm]
  have hle : ∑ x ∈ S.image vtxBit, 1 <<< x.val ≤ ∑ x : Fin 16, 1 <<< x.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have htot : ∑ x : Fin 16, 1 <<< x.val = 65535 := by decide +kernel
  omega

private theorem pCard_filter_maskOf (S : Finset (Vertex 4)) :
    (Finset.univ.filter fun u : Fin 16 ↦ 0 ≤ u.val ∧ (pMaskOf S).testBit u.val = true).card = S.card := by
  classical
  have h1 : (Finset.univ.filter fun u : Fin 16 ↦ 0 ≤ u.val ∧ (pMaskOf S).testBit u.val = true) = S.image vtxBit := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and, Finset.mem_image]
    have hm := mem_pFinsetOfMask (pMaskOf S) (vtx u)
    rw [pFinsetOfMask_pMaskOf, vtxBit_vtx] at hm
    rw [← hm]
    exact ⟨fun h ↦ ⟨vtx u, h, vtxBit_vtx u⟩, fun ⟨v, hv, heq⟩ ↦ by rwa [← heq, vtx_vtxBit]⟩
  rw [h1, Finset.card_image_of_injective _ (fun a b h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]

inductive PairMaskTrie where
  | empty : PairMaskTrie
  | leaf : PairMaskTrie
  | node : PairMaskTrie → PairMaskTrie → PairMaskTrie

def PairMaskTrie.get : ℕ → PairMaskTrie → ℕ → Bool
  | _, .empty, _ => false
  | _, .leaf, _ => true
  | 0, _, _ => false
  | d + 1, .node l r, m =>
    if m &&& 1 == 0 then PairMaskTrie.get d l (m >>> 1) else PairMaskTrie.get d r (m >>> 1)

def PairMaskTrie.set : ℕ → PairMaskTrie → ℕ → PairMaskTrie
  | 0, _, _ => .leaf
  | d + 1, .empty, m =>
    if m &&& 1 == 0 then .node (PairMaskTrie.set d .empty (m >>> 1)) .empty
    else .node .empty (PairMaskTrie.set d .empty (m >>> 1))
  | _ + 1, .leaf, _ => .leaf
  | d + 1, .node l r, m =>
    if m &&& 1 == 0 then .node (PairMaskTrie.set d l (m >>> 1)) r
    else .node l (PairMaskTrie.set d r (m >>> 1))

private theorem PairMaskTrie.get_empty (d m : ℕ) : PairMaskTrie.get d .empty m = false := by
  cases d <;> rfl

private theorem PairMaskTrie.get_set_iff (d : ℕ) (t : PairMaskTrie) (k m : ℕ) :
    PairMaskTrie.get d (PairMaskTrie.set d t k) m = true ↔
      (k % 2 ^ d = m % 2 ^ d) ∨ PairMaskTrie.get d t m = true := by
  induction d generalizing t k m with
  | zero => simp [PairMaskTrie.set, PairMaskTrie.get, Nat.mod_one]
  | succ d ih =>
    have hbit : ∀ x : ℕ, (x &&& 1 == 0) = decide (x % 2 = 0) := fun x ↦ by
      rw [Nat.and_one_is_mod]; cases hx : x % 2 <;> simp
    have hmod : ∀ x : ℕ, x % 2 ^ (d + 1) = (x / 2) % 2 ^ d * 2 + x % 2 := fun x ↦ by
      have hdiv := Nat.div_add_mod x 2
      have hdiv2 := Nat.div_add_mod (x / 2) (2 ^ d)
      have hlt1 : x % 2 < 2 := Nat.mod_lt x (by omega)
      have hlt2 : (x / 2) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
      have hEq : x = 2 ^ (d + 1) * ((x / 2) / 2 ^ d) + ((x / 2) % 2 ^ d * 2 + x % 2) := by
        rw [h2]; nlinarith
      conv_lhs => rw [hEq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [h2]; omega)]
    have hshr : ∀ x : ℕ, x >>> 1 = x / 2 := fun x ↦ by rw [Nat.shiftRight_eq_div_pow, pow_one]
    cases t with
    | empty =>
      simp only [PairMaskTrie.set, hbit]
      by_cases hk : k % 2 = 0 <;> by_cases hm : m % 2 = 0
      · simp only [hk, hm, decide_true, ↓reduceIte, PairMaskTrie.get, hbit, ih, hshr, PairMaskTrie.get_empty,
          Bool.false_eq_true, or_false]; rw [hmod k, hmod m, hk, hm]; omega
      · simp only [hk, hm, decide_true, decide_false, ↓reduceIte, PairMaskTrie.get,
          hbit, PairMaskTrie.get_empty, Bool.false_eq_true, or_false, false_iff]
        rw [hmod k, hmod m, hk]; omega
      · simp only [hk, hm, decide_true, decide_false, ↓reduceIte, PairMaskTrie.get,
          hbit, PairMaskTrie.get_empty, Bool.false_eq_true, or_false, false_iff]
        rw [hmod k, hmod m, hm]; omega
      · simp only [hk, hm, decide_false, ↓reduceIte, Bool.false_eq_true, PairMaskTrie.get, hbit, ih,
          hshr, PairMaskTrie.get_empty, or_false]; rw [hmod k, hmod m]; omega
    | leaf => simp [PairMaskTrie.set, PairMaskTrie.get]
    | node l r =>
      simp only [PairMaskTrie.set, hbit]
      by_cases hk : k % 2 = 0 <;> by_cases hm : m % 2 = 0
      · simp only [hk, hm, decide_true, ↓reduceIte, PairMaskTrie.get, hbit, ih, hshr]
        rw [hmod k, hmod m, hk, hm]; constructor <;> rintro (h | h) <;> first | (left; omega) | exact Or.inr h
      · simp only [hk, hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, PairMaskTrie.get, hbit, hshr]
        rw [hmod k, hmod m, hk]; constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · omega
          · exact h
      · simp only [hk, hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, PairMaskTrie.get, hbit, hshr]
        rw [hmod k, hmod m, hm]; constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · omega
          · exact h
      · simp only [hk, hm, decide_false, ↓reduceIte, Bool.false_eq_true, PairMaskTrie.get, hbit, ih, hshr]
        rw [hmod k, hmod m]; constructor <;> rintro (h | h) <;> first | (left; omega) | exact Or.inr h

private def pAxisBitMask (tAxis : Fin 4) (tBad : Bool) : ℕ :=
  match tAxis.val, tBad with
  | 0, false => 0x5555 | 0, true => 0xAAAA
  | 1, false => 0x3333 | 1, true => 0xCCCC
  | 2, false => 0x0F0F | 2, true => 0xF0F0
  | _, false => 0x00FF | _, true => 0xFF00

private theorem pAxisBitMask_testBit (tAxis : Fin 4) (tBad : Bool) (v : Fin 16) :
    (pAxisBitMask tAxis tBad).testBit v.val = decide (vtx v tAxis = tBad) := by
  revert tAxis tBad v; decide +kernel

private def pTrigMaskOk (m : ℕ) (tAxis : Fin 4) (tBad : Bool) : Bool :=
  let x := m &&& pAxisBitMask tAxis tBad
  (x &&& (x - 1)) != 0

private def pInterCard4 (m : ℕ) (R : PairCleanRule) : ℕ :=
  (if m.testBit R.q0.val then 1 else 0) +
  (if m.testBit R.q1.val then 1 else 0) +
  (if m.testBit R.q2.val then 1 else 0) +
  (if m.testBit R.q3.val then 1 else 0)

private def pIsStage0Mask (m : ℕ) : Bool :=
  pairCleanRulesList.any fun R ↦
    decide (3 ≤ pInterCard4 m R) && pTrigMaskOk (m &&& (65535 - R.qMask)) R.tAxis R.tBad

private def pCheckUnitStep (trie : PairMaskTrie) (step : ℕ) : Bool :=
  let m := step >>> 9
  let ridx := (step >>> 4) &&& 31
  let v := step &&& 15
  if hr : ridx < 24 then
    let R := pairCleanRule ⟨ridx, hr⟩
    let T := m &&& (65535 - (1 <<< v))
    (m < 65536) &&
    (R.qList.any fun q ↦ q.val == v) &&
    m.testBit v &&
    pTrigMaskOk T R.tAxis R.tBad &&
    R.qList.all fun u ↦
      (u.val == v) || T.testBit u.val ||
        let m' := T ||| (1 <<< u.val)
        pIsStage0Mask m' || PairMaskTrie.get 16 trie m'
  else false

private def pRunUnitSteps (trie : PairMaskTrie) : List ℕ → Option PairMaskTrie
  | [] => some trie
  | s :: rest =>
    if pCheckUnitStep trie s then
      pRunUnitSteps (PairMaskTrie.set 16 trie (s >>> 9)) rest
    else none

private def pAllMasksOfCardOkAux : ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, rem, _, acc, check => if rem == 0 then check acc else true
  | n + 1, rem, bit, acc, check =>
    if rem == 0 then check acc
    else if n + 1 < rem then true
    else pAllMasksOfCardOkAux n (rem - 1) (bit + 1) (acc ||| (1 <<< bit)) check &&
         pAllMasksOfCardOkAux n rem (bit + 1) acc check

private def pAllMasksOfCardOk (rem bit acc : ℕ) (check : ℕ → Bool) : Bool :=
  pAllMasksOfCardOkAux (16 - bit) rem bit acc check

private def pVerifyDegUnit (d : ℕ) (steps : List ℕ) : Bool :=
  match pRunUnitSteps .empty steps with
  | none => false
  | some trie => pAllMasksOfCardOk d 0 0 fun m ↦ pIsStage0Mask m || PairMaskTrie.get 16 trie m

private def pVerifyDeg5 : Bool :=
  match pRunUnitSteps .empty pairStepsD5Pre with
  | none => false
  | some t1 =>
    let U := (1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)
    let dead1 (m : ℕ) := pIsStage0Mask m || PairMaskTrie.get 16 t1 m
    let triOk :=
      dead1 (U ||| (1 <<< 0) ||| (1 <<< 3)) &&
      dead1 (U ||| (1 <<< 1) ||| (1 <<< 3)) &&
      dead1 (U ||| (1 <<< 2) ||| (1 <<< 3))
    if !triOk then false
    else
      let t2 := PairMaskTrie.set 16 (PairMaskTrie.set 16 (PairMaskTrie.set 16 t1
        (U ||| (1 <<< 0) ||| (1 <<< 1)))
        (U ||| (1 <<< 1) ||| (1 <<< 2)))
        (U ||| (1 <<< 0) ||| (1 <<< 2))
      match pRunUnitSteps t2 pairStepsD5Post with
      | none => false
      | some t3 => pAllMasksOfCardOk 5 0 0 fun m ↦ pIsStage0Mask m || PairMaskTrie.get 16 t3 m

private theorem pTrigMaskOk_sound (m : ℕ) (tAxis : Fin 4) (tBad : Bool)
    (h : pTrigMaskOk m tAxis tBad = true) :
    2 ≤ ((pFinsetOfMask m).filter fun v ↦ v tAxis = tBad).card := by
  classical
  set x := m &&& pAxisBitMask tAxis tBad
  have hx_ne : (x &&& (x - 1)) ≠ 0 := by simpa [pTrigMaskOk, x] using h
  have hlt_mask : pAxisBitMask tAxis tBad < 65536 :=
    (by decide +kernel : ∀ a b, pAxisBitMask a b < 65536) tAxis tBad
  have hx_lt : x < 65536 := (Nat.and_le_right).trans_lt hlt_mask
  have hx_finset : pFinsetOfMask x = (pFinsetOfMask m).filter fun v ↦ v tAxis = tBad := by
    ext v; simp only [mem_pFinsetOfMask, Finset.mem_filter, x, Nat.testBit_and, Bool.and_eq_true]
    have hbit := pAxisBitMask_testBit tAxis tBad (vtxBit v); rw [vtx_vtxBit] at hbit; simp [hbit]
  rw [← hx_finset]; by_contra hlt2; push Not at hlt2
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : (pFinsetOfMask x).card ≤ 1) with ⟨v0, hv0⟩
  by_cases hempty : pFinsetOfMask x = ∅
  · have hx0 : x = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
      by_cases hi : i < 16
      · have hnot : vtx ⟨i, hi⟩ ∉ pFinsetOfMask x := by rw [hempty]; simp
        rw [mem_pFinsetOfMask, vtxBit_vtx] at hnot
        cases htb : x.testBit i
        · rfl
        · exact absurd htb hnot
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega))
    rw [hx0] at hx_ne; exact hx_ne rfl
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have heq_u : u = v0 := Finset.mem_singleton.mp (hv0 hu); subst heq_u
    have hsingle : pFinsetOfMask x = {u} := Finset.Subset.antisymm hv0 (Finset.singleton_subset_iff.mpr hu)
    have hx_pow : x = 2 ^ (vtxBit u).val := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_two_pow]
      by_cases hi : i < 16
      · have hiff : x.testBit i = true ↔ vtx ⟨i, hi⟩ = u := by
          have := mem_pFinsetOfMask x (vtx ⟨i, hi⟩)
          rw [vtxBit_vtx, hsingle, Finset.mem_singleton] at this; exact this.symm
        by_cases heq : (vtxBit u).val = i
        · subst heq; simp only [decide_true]; exact hiff.mpr (by rw [Fin.eta, vtx_vtxBit])
        · simp only [decide_eq_false heq]
          cases htb : x.testBit i
          · rfl
          · exfalso; exact heq (by rw [← hiff.mp htb, vtxBit_vtx])
      · have hne : (vtxBit u).val ≠ i := by have := (vtxBit u).isLt; omega
        rw [decide_eq_false hne]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega))
    have hzero : ∀ k : Fin 16, (2 ^ k.val &&& (2 ^ k.val - 1)) = 0 := by decide +kernel
    rw [hx_pow] at hx_ne; exact hx_ne (hzero (vtxBit u))

private theorem pTestBit_pow2_sub_one_sub (n : ℕ) :
    ∀ (x i : ℕ), x < 2 ^ n → i < n → (2 ^ n - 1 - x).testBit i = !(x.testBit i) := by
  induction n with
  | zero => intro x i _ hi; omega
  | succ n ih =>
    intro x i hx hi
    have hlt : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    have hsub : 2 ^ (n + 1) - 1 - x = 2 * (2 ^ n - 1 - x / 2) + (1 - x % 2) := by rw [pow_succ']; omega
    cases i with
    | zero =>
      rw [hsub, Nat.testBit_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ k =>
      have hdiv : (2 * (2 ^ n - 1 - x / 2) + (1 - x % 2)) / 2 = 2 ^ n - 1 - x / 2 := by omega
      rw [hsub, Nat.testBit_succ, Nat.testBit_succ, hdiv]; exact ih (x / 2) k hlt (by omega)

private theorem pIsStage0Mask_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (m : ℕ) (hm : pIsStage0Mask m = true) :
    Flo.coeff (sqExp (pFinsetOfMask m)) = 0 := by
  classical
  unfold pIsStage0Mask at hm; rw [List.any_eq_true] at hm
  obtain ⟨R, hRmem, hRok⟩ := hm
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRmem
  let idx : Fin 24 := ⟨k, by rwa [← pairCleanRulesList_length]⟩
  have hR_eq : pairCleanRulesList[k]'hk = pairCleanRule idx := rfl
  rw [hR_eq] at hRok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRok
  obtain ⟨hcard3, htrig⟩ := hRok
  have hR_check := (List.all_eq_true.mp all_pairCleanRules_ok) (pairCleanRule idx) (List.getElem_mem _)
  unfold checkPairCleanRule at hR_check; simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_check
  obtain ⟨⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩, _⟩ := hR_check
  have hq01 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
  have hq02 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
  have hq03 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
  have hq12 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
  have hq13 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
  have hq23 : vtx (pairCleanRule idx).q2 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
  have hinter_eq : (pFinsetOfMask m ∩ (pairCleanRule idx).qFinset).card = pInterCard4 m (pairCleanRule idx) := by
    rw [Finset.inter_comm]
    have h4 : ∀ (a b c d : Vertex 4) (S : Finset (Vertex 4)),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (({a, b, c, d} : Finset (Vertex 4)) ∩ S).card =
          (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
          (if c ∈ S then 1 else 0) + (if d ∈ S then 1 else 0) := by
      intro a b c d S hab hac had hbc hbd hcd
      have hfilt : ({a, b, c, d} : Finset (Vertex 4)) ∩ S = ({a, b, c, d} : Finset (Vertex 4)).filter (· ∈ S) := by
        ext x; simp
      rw [hfilt, Finset.card_filter, Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; omega
    have he := h4 (vtx (pairCleanRule idx).q0) (vtx (pairCleanRule idx).q1) (vtx (pairCleanRule idx).q2)
      (vtx (pairCleanRule idx).q3) (pFinsetOfMask m) hq01 hq02 hq03 hq12 hq13 hq23
    have hrw : ∀ q : Fin 16, (vtx q ∈ pFinsetOfMask m) ↔ m.testBit q.val = true := fun q ↦ by
      rw [mem_pFinsetOfMask, vtxBit_vtx]
    simp only [hrw] at he; simpa [PairCleanRule.qFinset, pInterCard4] using he
  have hqmask_lt : (pairCleanRule idx).qMask < 65536 :=
    (by decide +kernel : ∀ i : Fin 24, (pairCleanRule i).qMask < 65536) idx
  have hqmask_bit : ∀ u : Fin 16, (pairCleanRule idx).qMask.testBit u.val =
      decide (vtx u ∈ (pairCleanRule idx).qFinset) := by
    have hall : ∀ (idx' : Fin 24) (u : Fin 16),
        (pairCleanRule idx').qMask.testBit u.val =
        ((u == (pairCleanRule idx').q0) || (u == (pairCleanRule idx').q1) ||
         (u == (pairCleanRule idx').q2) || (u == (pairCleanRule idx').q3)) := by decide +kernel
    intro u; rw [hall idx u]
    simp only [PairCleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton, vtx_injective.eq_iff]
    cases hu0 : u == (pairCleanRule idx).q0 <;> cases hu1 : u == (pairCleanRule idx).q1 <;>
      cases hu2 : u == (pairCleanRule idx).q2 <;> cases hu3 : u == (pairCleanRule idx).q3 <;> simp_all
  have hsdiff_eq : pFinsetOfMask (m &&& (65535 - (pairCleanRule idx).qMask)) =
      pFinsetOfMask m \ (pairCleanRule idx).qFinset := by
    ext v
    rw [mem_pFinsetOfMask, Finset.mem_sdiff, mem_pFinsetOfMask, Nat.testBit_and,
      show (65535 : ℕ) = 2 ^ 16 - 1 from rfl,
      pTestBit_pow2_sub_one_sub 16 _ _ hqmask_lt (vtxBit v).isLt, hqmask_bit (vtxBit v), vtx_vtxBit]
    cases m.testBit (vtxBit v).val <;> by_cases hv : v ∈ (pairCleanRule idx).qFinset <;> simp [hv]
  have htr := pTrigMaskOk_sound _ _ _ htrig; rw [hsdiff_eq] at htr
  exact pair_stage0_zero hr hLoMA hUpMA hdef idx (by omega) htr

private theorem pCheckUnitStep_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (trie : PairMaskTrie)
    (htrie : ∀ m : ℕ, m < 65536 → PairMaskTrie.get 16 trie m = true → Flo.coeff (sqExp (pFinsetOfMask m)) = 0)
    (step : ℕ) (hok : pCheckUnitStep trie step = true) :
    (step >>> 9) < 65536 ∧ Flo.coeff (sqExp (pFinsetOfMask (step >>> 9))) = 0 := by
  classical
  unfold pCheckUnitStep at hok; dsimp only at hok
  split_ifs at hok with hri
  · simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hm_lt, ⟨q, hqmem, hqv⟩⟩, hmv⟩, htrig⟩, hall⟩ := hok
    set m := step >>> 9
    let idx : Fin 24 := ⟨(step >>> 4) &&& 31, hri⟩
    set R := pairCleanRule idx
    set v : Fin 16 := q
    have hv_val : v.val = step &&& 15 := hqv
    set Tmask := m &&& (65535 - (1 <<< v.val))
    have hv_lt : (1 <<< v.val) < 65536 := by
      rw [Nat.shiftLeft_eq, one_mul]
      calc 2 ^ v.val < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) v.isLt
        _ = 65536 := by norm_num
    have hT_eq : pFinsetOfMask Tmask = (pFinsetOfMask m).erase (vtx v) := by
      ext u
      rw [mem_pFinsetOfMask, Finset.mem_erase, mem_pFinsetOfMask, Nat.testBit_and,
        show (65535 : ℕ) = 2 ^ 16 - 1 from rfl,
        pTestBit_pow2_sub_one_sub 16 _ _ hv_lt (vtxBit u).isLt]
      have hbit : (1 <<< v.val).testBit (vtxBit u).val = decide (u = vtx v) := by
        have h1 : (1 <<< v.val).testBit (vtxBit u).val = decide (v.val = (vtxBit u).val) := by
          rw [Nat.testBit_shiftLeft]
          by_cases hle : v.val ≤ (vtxBit u).val
          · by_cases heq : v.val = (vtxBit u).val
            · simp [heq]
            · have hpos : (vtxBit u).val - v.val ≠ 0 := by omega
              cases hsub : (vtxBit u).val - v.val with
              | zero => exact absurd hsub hpos
              | succ k => simp [hle, heq, Nat.testBit_succ]
          · have hne : v.val ≠ (vtxBit u).val := by omega
            simp [hle, hne]
        rw [h1]
        by_cases h : u = vtx v
        · subst h; simp [vtxBit_vtx]
        · have hne : v.val ≠ (vtxBit u).val := fun heq ↦ h (by rw [← vtx_vtxBit u, ← Fin.ext heq])
          simp [h, hne]
      rw [hbit]; by_cases huv : u = vtx v <;> cases m.testBit (vtxBit u).val <;> simp [huv]
    have hv_in_m : vtx v ∈ pFinsetOfMask m := by rw [mem_pFinsetOfMask, vtxBit_vtx, hv_val]; exact hmv
    have hv_in_Q : vtx v ∈ R.qFinset := by
      simp only [PairCleanRule.qList, List.mem_cons, List.not_mem_nil, or_false] at hqmem
      simp only [PairCleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hqmem with h | h | h | h <;> rw [h] <;> simp
    obtain ⟨w, hw_ne, hrel⟩ := pairCleanRule_relation hr hLoMA hUpMA hdef idx
    have htr := pTrigMaskOk_sound Tmask R.tAxis R.tBad (by simpa [Tmask, hv_val] using htrig)
    have hsum0 := hrel (pFinsetOfMask Tmask) htr
    rw [Finset.sum_eq_single (vtx v)] at hsum0
    · rw [hT_eq, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hv_in_m] at hsum0
      exact ⟨hm_lt, (mul_eq_zero.mp hsum0).resolve_left (hw_ne (vtx v) hv_in_Q)⟩
    · intro u hu huv
      have hu_qlist : vtxBit u ∈ R.qList := by
        simp only [PairCleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [PairCleanRule.qList, List.mem_cons, List.not_mem_nil, or_false]
        rcases hu with rfl | rfl | rfl | rfl <;> simp [R, vtxBit_vtx]
      have hu_ok := hall (vtxBit u) hu_qlist
      by_cases huT : u ∈ pFinsetOfMask Tmask
      · rw [ite_eq_left huT]
      · rw [ite_eq_right huT]
        have hne_val : (vtxBit u).val ≠ step &&& 15 := fun heq ↦ huv (by
          rw [← vtx_vtxBit u]; congr 1; exact Fin.ext (heq.trans hv_val.symm))
        have hT_false : Tmask.testBit (vtxBit u).val = false := by
          cases h : Tmask.testBit (vtxBit u).val
          · rfl
          · exact absurd ((mem_pFinsetOfMask Tmask u).mpr h) huT
        have hdead : pIsStage0Mask (Tmask ||| (1 <<< (vtxBit u).val)) = true ∨
            PairMaskTrie.get 16 trie (Tmask ||| (1 <<< (vtxBit u).val)) = true := by
          rw [← hv_val] at hu_ok
          rcases hu_ok with (h1 | h2) | h3
          · exact absurd (h1.trans hv_val) hne_val
          · change Tmask.testBit (vtxBit u).val = true at h2
            rw [hT_false] at h2; exact Bool.noConfusion h2
          · exact h3
        have hins_eq : pFinsetOfMask (Tmask ||| (1 <<< (vtxBit u).val)) = insert u (pFinsetOfMask Tmask) := by
          ext x; rw [mem_pFinsetOfMask, Finset.mem_insert, mem_pFinsetOfMask, Nat.testBit_or]
          have hbit : (1 <<< (vtxBit u).val).testBit (vtxBit x).val = decide (x = u) := by
            have h1 : (1 <<< (vtxBit u).val).testBit (vtxBit x).val = decide ((vtxBit u).val = (vtxBit x).val) := by
              rw [Nat.testBit_shiftLeft]
              by_cases hle : (vtxBit u).val ≤ (vtxBit x).val
              · by_cases heq : (vtxBit u).val = (vtxBit x).val
                · simp [heq]
                · have hpos : (vtxBit x).val - (vtxBit u).val ≠ 0 := by omega
                  cases hsub : (vtxBit x).val - (vtxBit u).val with
                  | zero => exact absurd hsub hpos
                  | succ k => simp [hle, heq, Nat.testBit_succ]
              · have hne : (vtxBit u).val ≠ (vtxBit x).val := by omega
                simp [hle, hne]
            rw [h1]
            by_cases h : x = u
            · subst h; simp
            · have hne : (vtxBit u).val ≠ (vtxBit x).val := fun heq ↦ h (by
                rw [← vtx_vtxBit x, ← vtx_vtxBit u, Fin.ext heq])
              simp [h, hne]
          rw [hbit]; by_cases hx : x = u <;> cases Tmask.testBit (vtxBit x).val <;> simp [hx]
        have hm'_lt : (Tmask ||| (1 <<< (vtxBit u).val)) < 65536 := by
          have hT_lt : Tmask < 65536 := (Nat.and_le_left).trans_lt hm_lt
          have hu_lt : (1 <<< (vtxBit u).val) < 65536 := by
            rw [Nat.shiftLeft_eq, one_mul]
            calc 2 ^ (vtxBit u).val < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) (vtxBit u).isLt
              _ = 65536 := by norm_num
          exact Nat.or_lt_two_pow (show Tmask < 2 ^ 16 by omega)
            (show (1 <<< (vtxBit u).val) < 2 ^ 16 by omega)
        have hcoeff0 : Flo.coeff (sqExp (insert u (pFinsetOfMask Tmask))) = 0 := by
          rw [← hins_eq]
          rcases hdead with hs0 | htr'
          · exact pIsStage0Mask_sound hr hLoMA hUpMA hdef _ hs0
          · exact htrie _ hm'_lt htr'
        rw [hcoeff0, mul_zero]
    · intro h; exact absurd hv_in_Q h

private theorem pRunUnitSteps_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    ∀ (steps : List ℕ) (t0 t1 : PairMaskTrie),
      (∀ m : ℕ, m < 65536 → PairMaskTrie.get 16 t0 m = true → Flo.coeff (sqExp (pFinsetOfMask m)) = 0) →
      pRunUnitSteps t0 steps = some t1 →
      ∀ m : ℕ, m < 65536 → PairMaskTrie.get 16 t1 m = true → Flo.coeff (sqExp (pFinsetOfMask m)) = 0
  | [], t0, t1, ht0, heq => by simp only [pRunUnitSteps, Option.some.injEq] at heq; subst heq; exact ht0
  | s :: rest, t0, t1, ht0, heq => by
    unfold pRunUnitSteps at heq; split_ifs at heq with hchk
    have ⟨hs_lt, hs0⟩ := pCheckUnitStep_sound hr hLoMA hUpMA hdef t0 ht0 s hchk
    refine pRunUnitSteps_sound hr hLoMA hUpMA hdef rest (PairMaskTrie.set 16 t0 (s >>> 9)) t1 ?_ heq
    intro m hm hget; rw [PairMaskTrie.get_set_iff] at hget
    rcases hget with hmod | hold
    · have hmeq : s >>> 9 = m := by
        have h1 : (s >>> 9) % 2 ^ 16 = s >>> 9 := Nat.mod_eq_of_lt (by omega)
        have h2 : m % 2 ^ 16 = m := Nat.mod_eq_of_lt (by omega); omega
      rwa [← hmeq]
    · exact ht0 m hm hold

private theorem pAllMasksOfCardOk_sound (check : ℕ → Bool) :
    ∀ (rem bit acc : ℕ), bit ≤ 16 → (∀ i, bit ≤ i → acc.testBit i = false) →
      pAllMasksOfCardOk rem bit acc check = true →
      ∀ m : ℕ, m < 65536 → (∀ i, i < bit → m.testBit i = acc.testBit i) →
        ((Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card = rem) →
        check m = true := by
  have hgen : ∀ (n : ℕ) (rem bit acc : ℕ), 16 - bit = n → bit ≤ 16 →
      (∀ i, bit ≤ i → acc.testBit i = false) → pAllMasksOfCardOkAux n rem bit acc check = true →
      ∀ m : ℕ, m < 65536 → (∀ i, i < bit → m.testBit i = acc.testBit i) →
        ((Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card = rem) →
        check m = true := by
    intro n; induction n with
    | zero =>
      intro rem bit acc h16 hle hacc hok m hm hagree hcard
      have hbit16 : bit = 16 := by omega
      subst hbit16
      have hrem0 : rem = 0 := by
        rw [← hcard]; apply Finset.card_eq_zero.mpr; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have := u.isLt; omega
      subst hrem0; simp only [pAllMasksOfCardOkAux, beq_self_eq_true, ite_true] at hok
      have hmeq : m = acc := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 16
        · exact hagree i hi
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
            have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)), hacc i (by omega)]
      rwa [hmeq]
    | succ n ih =>
      intro rem bit acc h16 hle hacc hok m hm hagree hcard
      simp only [pAllMasksOfCardOkAux] at hok
      by_cases hrem0 : rem = 0
      · subst hrem0; simp only [beq_self_eq_true, ite_true] at hok
        have hmeq : m = acc := by
          apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < bit
          · exact hagree i hi
          · by_cases hi16 : i < 16
            · have hm0 : m.testBit i = false := by
                by_contra h1
                have htrue : m.testBit i = true := by cases h : m.testBit i <;> simp_all
                have hmem : (⟨i, hi16⟩ : Fin 16) ∈ Finset.univ.filter (fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true) := by
                  simp [show bit ≤ i by omega, htrue]
                have hpos := Finset.card_pos.mpr ⟨_, hmem⟩; omega
              rw [hm0, hacc i (by omega)]
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
                have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)), hacc i (by omega)]
        rwa [hmeq]
      · simp only [beq_false_of_ne hrem0, Bool.false_eq_true, ite_false] at hok
        have hnot_lt : ¬ (n + 1 < rem) := by
          have hsub : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true) ⊆
              Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val := fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
          have hle_card : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val).card ≤ 16 - bit := by
            have hinj : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val).image (fun u : Fin 16 ↦ u.val - bit) ⊆
                Finset.range (16 - bit) := by
              intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
              have hbu := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr (by omega)
            have hc := Finset.card_le_card hinj
            rw [Finset.card_range, Finset.card_image_of_injOn] at hc
            · exact hc
            · intro u1 hu1 u2 hu2 heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hu1).2
              have h2 := (Finset.mem_filter.mp hu2).2
              exact Fin.ext (by omega)
          have := (Finset.card_le_card hsub).trans hle_card
          omega
        simp only [hnot_lt, ite_false, Bool.and_eq_true] at hok
        let ub : Fin 16 := ⟨bit, by omega⟩
        have hsplit_card :
            (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card =
            (if m.testBit bit = true then 1 else 0) +
            (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true).card := by
          have hunion : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true) =
              (if m.testBit bit = true then {ub} else ∅) ∪
              (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            split_ifs with hmb
            · simp only [Finset.mem_singleton]
              exact ⟨fun ⟨hge, hmu⟩ ↦ (Nat.eq_or_lt_of_le hge).elim (fun h ↦ Or.inl (Fin.ext h.symm)) (fun h ↦ Or.inr ⟨by omega, hmu⟩),
                     fun h ↦ h.elim (fun h ↦ h ▸ ⟨le_rfl, hmb⟩) (fun ⟨hgt, hmu⟩ ↦ ⟨by omega, hmu⟩)⟩
            · simp only [Finset.notMem_empty, false_or]
              exact ⟨fun ⟨hge, hmu⟩ ↦ (Nat.eq_or_lt_of_le hge).elim (fun h ↦ absurd (h ▸ hmu) hmb) (fun h ↦ ⟨by omega, hmu⟩),
                     fun ⟨hgt, hmu⟩ ↦ ⟨by omega, hmu⟩⟩
          have hdisj : Disjoint (if m.testBit bit = true then ({ub} : Finset (Fin 16)) else ∅)
              (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true) := by
            split_ifs
            · rw [Finset.disjoint_singleton_left]; simp [ub]
            · exact Finset.disjoint_empty_left _
          rw [hunion, Finset.card_union_of_disjoint hdisj]; split_ifs <;> simp
        cases hmb : m.testBit bit
        · refine ih rem (bit + 1) acc (by omega) (by omega) (fun i hi ↦ hacc i (by omega)) hok.2 m hm ?_ ?_
          · intro i hi
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
            · exact hagree i hlt'
            · rw [heq, hmb, hacc bit le_rfl]
          · simp only [hmb, Bool.false_eq_true, ite_false, zero_add] at hsplit_card; omega
        · refine ih (rem - 1) (bit + 1) (acc ||| (1 <<< bit)) (by omega) (by omega) ?_ hok.1 m hm ?_ ?_
          · intro i hi
            rw [Nat.testBit_or, hacc i (by omega), Bool.false_or, Nat.testBit_shiftLeft]
            have hle' : bit ≤ i := by omega
            have hpos : i - bit ≠ 0 := by omega
            cases hsub : i - bit with
            | zero => exact absurd hsub hpos
            | succ k => simp [hle', Nat.testBit_succ]
          · intro i hi; rw [Nat.testBit_or]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
            · rw [hagree i hlt', Nat.testBit_shiftLeft]; simp [show ¬ (bit ≤ i) by omega]
            · rw [heq, hmb, Nat.testBit_shiftLeft]; simp
          · simp only [hmb, ite_true] at hsplit_card; omega
  exact fun rem bit acc ↦ hgen (16 - bit) rem bit acc rfl

private theorem pair_lo_eq_zero_of_verifyDegUnit {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (d : ℕ) (steps : List ℕ) (hok : pVerifyDegUnit d steps = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 := by
  classical
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hLo]; exact fun v ↦ degreeOf_homogSqPart_le_one d Flo v
  unfold pVerifyDegUnit at hok
  cases hrun : pRunUnitSteps .empty steps with
  | none => rw [hrun] at hok; simp at hok
  | some trie =>
    rw [hrun] at hok
    have htrie := pRunUnitSteps_sound hr hLoMA hUpMA hdef steps .empty trie
      (fun _ _ h ↦ by simp [PairMaskTrie.get_empty] at h) hrun
    rw [← hLo]; unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hchk := pAllMasksOfCardOk_sound (fun m ↦ pIsStage0Mask m || PairMaskTrie.get 16 trie m)
      d 0 0 (by omega) (fun _ _ ↦ by simp) hok (pMaskOf S) (pMaskOf_lt_65536 S)
      (fun _ hi ↦ by omega) (by rw [pCard_filter_maskOf, hcard])
    rw [Bool.or_eq_true] at hchk
    have hc0 : Flo.coeff (sqExp S) = 0 := by
      rw [← pFinsetOfMask_pMaskOf S]
      rcases hchk with hs0 | htr
      · exact pIsStage0Mask_sound hr hLoMA hUpMA hdef _ hs0
      · exact htrie _ (pMaskOf_lt_65536 S) htr
    rw [hc0, map_zero, zero_mul]

private theorem pair_d5_triangle_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (h03 : Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 3)))) = 0)
    (h13 : Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 3)))) = 0)
    (h23 : Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 2) ||| (1 <<< 3)))) = 0) :
    Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 1)))) = 0 ∧
    Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 2)))) = 0 ∧
    Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 2)))) = 0 := by
  classical
  obtain ⟨w, hw_ne, hrel⟩ := pairCleanRule_relation hr hLoMA hUpMA hdef 0
  set U := pFinsetOfMask ((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15))
  have hQ0 : (pairCleanRule 0).qFinset = {vtx 0, vtx 1, vtx 2, vtx 3} := rfl
  have hne : ∀ (a b : Fin 16), a ≠ b → vtx a ≠ vtx b := fun a b h ↦ vtx_injective.ne h
  have hU_eq : U = {vtx 5, vtx 8, vtx 15} := by
    ext v; rw [mem_pFinsetOfMask, ← vtx_vtxBit v]; generalize vtxBit v = x; revert x; decide +kernel
  have hmask_pair : ∀ (a b : Fin 16),
      pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< a.val) ||| (1 <<< b.val)) =
      insert (vtx a) (insert (vtx b) U) := by
    intro a b; ext v; rw [mem_pFinsetOfMask, hU_eq, ← vtx_vtxBit v]; generalize vtxBit v = x; revert a b x; decide +kernel
  have h03' : Flo.coeff (sqExp (insert (vtx 0) (insert (vtx 3) U))) = 0 := by
    rw [← hmask_pair 0 3]; exact h03
  have h13' : Flo.coeff (sqExp (insert (vtx 1) (insert (vtx 3) U))) = 0 := by
    rw [← hmask_pair 1 3]; exact h13
  have h23' : Flo.coeff (sqExp (insert (vtx 2) (insert (vtx 3) U))) = 0 := by
    rw [← hmask_pair 2 3]; exact h23
  change Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< (0 : Fin 16).val) ||| (1 <<< (1 : Fin 16).val)))) = 0 ∧
    Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< (1 : Fin 16).val) ||| (1 <<< (2 : Fin 16).val)))) = 0 ∧
    Flo.coeff (sqExp (pFinsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< (0 : Fin 16).val) ||| (1 <<< (2 : Fin 16).val)))) = 0
  rw [hmask_pair 0 1, hmask_pair 1 2, hmask_pair 0 2]
  have htrig : ∀ a : Fin 16,
      2 ≤ ((insert (vtx a) U).filter fun v ↦ v (pairCleanRule 0).tAxis = (pairCleanRule 0).tBad).card := by
    intro a
    have hsub : ({vtx 5, vtx 15} : Finset (Vertex 4)) ⊆
        (insert (vtx a) U).filter fun v ↦ v (pairCleanRule 0).tAxis = (pairCleanRule 0).tBad := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (by rw [hU_eq]; rcases hv with rfl | rfl <;> simp), ?_⟩
      rcases hv with rfl | rfl <;> decide
    have h2 : ({vtx 5, vtx 15} : Finset (Vertex 4)).card = 2 := Finset.card_pair (hne 5 15 (by decide))
    exact h2 ▸ Finset.card_le_card hsub
  have heq0 := hrel (insert (vtx 0) U) (htrig 0)
  have heq1 := hrel (insert (vtx 1) U) (htrig 1)
  have heq2 := hrel (insert (vtx 2) U) (htrig 2)
  rw [hQ0, Finset.sum_insert (by simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]),
      Finset.sum_insert (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]),
      Finset.sum_pair (hne 2 3 (by decide))] at heq0 heq1 heq2
  have hmemU : ∀ q : Fin 16, q.val < 4 → vtx q ∉ U := by
    intro q hq; rw [hU_eq]; revert q hq; decide +kernel
  simp only [Finset.mem_insert, hmemU 0 (by decide), hmemU 1 (by decide), hmemU 2 (by decide),
    hmemU 3 (by decide), or_false, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide),
    hne 1 2 (by decide), hne 2 0 (by decide), hne 2 1 (by decide), hne 3 0 (by decide),
    hne 3 1 (by decide), hne 3 2 (by decide), ite_true, ite_false, zero_add] at heq0 heq1 heq2
  have hcomm : ∀ (a b : Vertex 4), insert a (insert b U) = insert b (insert a U) := fun a b ↦ Finset.insert_comm a b U
  rw [hcomm (vtx 1) (vtx 0), hcomm (vtx 2) (vtx 0), hcomm (vtx 3) (vtx 0), h03', mul_zero, add_zero] at heq0
  rw [hcomm (vtx 2) (vtx 1), hcomm (vtx 3) (vtx 1), h13', mul_zero, add_zero] at heq1
  rw [hcomm (vtx 3) (vtx 2), h23', mul_zero, add_zero] at heq2
  have hw0 : w (vtx 0) ≠ 0 := hw_ne _ (by simp [hQ0])
  have hw1 : w (vtx 1) ≠ 0 := hw_ne _ (by simp [hQ0])
  have hw2 : w (vtx 2) ≠ 0 := hw_ne _ (by simp [hQ0])
  have h01_2 : (2 : K) * w (vtx 0) * w (vtx 1) * Flo.coeff (sqExp (insert (vtx 0) (insert (vtx 1) U))) = 0 := by
    linear_combination w (vtx 0) * heq0 + w (vtx 1) * heq1 - w (vtx 2) * heq2
  have h01 : Flo.coeff (sqExp (insert (vtx 0) (insert (vtx 1) U))) = 0 :=
    (mul_eq_zero.mp h01_2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hw0) hw1)
  rw [h01, mul_zero, zero_add] at heq0 heq1
  exact ⟨h01, (mul_eq_zero.mp heq1).resolve_left hw2, (mul_eq_zero.mp heq0).resolve_left hw2⟩

private theorem pair_d5_lo_eq_zero_of_verify {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hok : pVerifyDeg5 = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 5 Flo = Flo) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 := by
  classical
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hLo]; exact fun v ↦ degreeOf_homogSqPart_le_one 5 Flo v
  unfold pVerifyDeg5 at hok
  cases hrun1 : pRunUnitSteps .empty pairStepsD5Pre with
  | none => rw [hrun1] at hok; simp at hok
  | some t1 =>
    rw [hrun1] at hok; dsimp only at hok
    set U := (1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)
    have ht1 := pRunUnitSteps_sound hr hLoMA hUpMA hdef pairStepsD5Pre .empty t1
      (fun _ _ h ↦ by simp [PairMaskTrie.get_empty] at h) hrun1
    split_ifs at hok with htri_not
    have htri : ((pIsStage0Mask (U ||| (1 <<< 0) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 0) ||| (1 <<< 3))) &&
        (pIsStage0Mask (U ||| (1 <<< 1) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 1) ||| (1 <<< 3))) &&
        (pIsStage0Mask (U ||| (1 <<< 2) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 2) ||| (1 <<< 3)))) = true := by
      cases hb : ((pIsStage0Mask (U ||| (1 <<< 0) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 0) ||| (1 <<< 3))) &&
        (pIsStage0Mask (U ||| (1 <<< 1) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 1) ||| (1 <<< 3))) &&
        (pIsStage0Mask (U ||| (1 <<< 2) ||| (1 <<< 3)) || PairMaskTrie.get 16 t1 (U ||| (1 <<< 2) ||| (1 <<< 3))))
      · exfalso; apply htri_not; rw [hb]; rfl
      · rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true] at htri
    have hdead1 : ∀ m : ℕ, m < 65536 →
        (pIsStage0Mask m = true ∨ PairMaskTrie.get 16 t1 m = true) →
        Flo.coeff (sqExp (pFinsetOfMask m)) = 0 := fun m hm h ↦
      h.elim (pIsStage0Mask_sound hr hLoMA hUpMA hdef m) (ht1 m hm)
    have ⟨h01, h12, h02⟩ := pair_d5_triangle_zero hr hLoMA hUpMA hdef
      (hdead1 _ (by decide) htri.1.1) (hdead1 _ (by decide) htri.1.2) (hdead1 _ (by decide) htri.2)
    let t2 := PairMaskTrie.set 16 (PairMaskTrie.set 16 (PairMaskTrie.set 16 t1
      (U ||| (1 <<< 0) ||| (1 <<< 1))) (U ||| (1 <<< 1) ||| (1 <<< 2))) (U ||| (1 <<< 0) ||| (1 <<< 2))
    have ht2 : ∀ m : ℕ, m < 65536 → PairMaskTrie.get 16 t2 m = true → Flo.coeff (sqExp (pFinsetOfMask m)) = 0 := by
      intro m hm hget; simp only [t2, PairMaskTrie.get_set_iff] at hget
      have hmod_m : m % 2 ^ 16 = m := Nat.mod_eq_of_lt (by omega)
      rcases hget with h1 | h2 | h3 | h4
      · have : m = U ||| (1 <<< 0) ||| (1 <<< 2) := by
          have : (U ||| (1 <<< 0) ||| (1 <<< 2)) % 2 ^ 16 = U ||| (1 <<< 0) ||| (1 <<< 2) := by decide
          omega
        rwa [this]
      · have : m = U ||| (1 <<< 1) ||| (1 <<< 2) := by
          have : (U ||| (1 <<< 1) ||| (1 <<< 2)) % 2 ^ 16 = U ||| (1 <<< 1) ||| (1 <<< 2) := by decide
          omega
        rwa [this]
      · have : m = U ||| (1 <<< 0) ||| (1 <<< 1) := by
          have : (U ||| (1 <<< 0) ||| (1 <<< 1)) % 2 ^ 16 = U ||| (1 <<< 0) ||| (1 <<< 1) := by decide
          omega
        rwa [this]
      · exact ht1 m hm h4
    cases hrun2 : pRunUnitSteps t2 pairStepsD5Post with
    | none => rw [hrun2] at hok; simp at hok
    | some t3 =>
      rw [hrun2] at hok
      have ht3 := pRunUnitSteps_sound hr hLoMA hUpMA hdef pairStepsD5Post t2 t3 ht2 hrun2
      rw [← hLo]; unfold homogSqPart
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hcard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
      have hchk := pAllMasksOfCardOk_sound (fun m ↦ pIsStage0Mask m || PairMaskTrie.get 16 t3 m)
        5 0 0 (by omega) (fun _ _ ↦ by simp) hok (pMaskOf S) (pMaskOf_lt_65536 S)
        (fun _ hi ↦ by omega) (by rw [pCard_filter_maskOf, hcard])
      rw [Bool.or_eq_true] at hchk
      have hc0 : Flo.coeff (sqExp S) = 0 := by
        rw [← pFinsetOfMask_pMaskOf S]
        rcases hchk with hs0 | htr
        · exact pIsStage0Mask_sound hr hLoMA hUpMA hdef _ hs0
        · exact ht3 _ (pMaskOf_lt_65536 S) htr
      rw [hc0, map_zero, zero_mul]

/-! ## 5. Pure-kernel verification for `d = 5, 6, 7, 8` and Master Theorem (`d ≥ 5`) -/

set_option maxRecDepth 200000 in
private theorem pair_verify_d8_ok : pVerifyDegUnit 8 pairStepsD8 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem pair_verify_d7_ok : pVerifyDegUnit 7 pairStepsD7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem pair_verify_d6_ok : pVerifyDegUnit 6 pairStepsD6 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem pair_verify_d5_ok : pVerifyDeg5 = true := by decide +kernel

/-- For EVERY `r ∈ (Kˣ)⁴` and EVERY `d ≥ 5`, `pairConsecDefect r Flo Fup = 0` forces `Flo = 0`! -/
theorem pair_high_deg_lo_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 5 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 := by
  by_cases h5 : d = 5
  · subst h5; exact pair_d5_lo_eq_zero_of_verify hr pair_verify_d5_ok hLo hUpMA hdef
  · by_cases h6 : d = 6
    · subst h6; exact pair_lo_eq_zero_of_verifyDegUnit hr 6 pairStepsD6 pair_verify_d6_ok hLo hUpMA hdef
    · by_cases h7 : d = 7
      · subst h7; exact pair_lo_eq_zero_of_verifyDegUnit hr 7 pairStepsD7 pair_verify_d7_ok hLo hUpMA hdef
      · by_cases h8 : d = 8
        · subst h8; exact pair_lo_eq_zero_of_verifyDegUnit hr 8 pairStepsD8 pair_verify_d8_ok hLo hUpMA hdef
        · exact pair_ge9_lo_eq_zero hr (by omega) hLo hUpMA hdef

theorem homogSqPart_rename_anti4V {K : Type*} [CommRing K] (d : ℕ)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    homogSqPart d (rename anti4V F) = rename anti4V F := by
  classical
  have hinv : ∀ v : Vertex 4, anti4V (anti4V v) = v := fun v ↦ by funext i; simp [anti4V]
  have hR_eq : rename anti4V F = ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
      C (F.coeff (sqExp S)) * ∏ v ∈ S.image anti4V, X v := by
    conv_lhs => rw [← hF]
    unfold homogSqPart; rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, rename_C, map_prod]; simp_rw [rename_X]
    rw [Finset.prod_image (fun a _ b _ h ↦ anti4V_bijective.1 h)]
  rw [hR_eq]
  have hcoeff : ∀ T : Finset (Vertex 4),
      (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        C (F.coeff (sqExp S)) * ∏ v ∈ S.image anti4V, X v).coeff (sqExp T) =
      if T.card = d then F.coeff (sqExp (T.image anti4V)) else 0 := by
    intro T; rw [coeff_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (C (F.coeff (sqExp S)) * ∏ v ∈ S.image anti4V, X v).coeff (sqExp T) =
        if S = T.image anti4V then F.coeff (sqExp (T.image anti4V)) else 0 := by
      intro S _
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      have hiff : sqExp (S.image anti4V) = sqExp T ↔ S = T.image anti4V := by
        constructor
        · intro h
          have himg := sqExp_injective h
          ext v; simp only [Finset.mem_image]
          constructor
          · intro hv; exact ⟨anti4V v, himg ▸ Finset.mem_image_of_mem _ hv, hinv v⟩
          · rintro ⟨u, hu, rfl⟩
            have : u ∈ S.image anti4V := himg.symm ▸ hu
            obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp this
            have : w = anti4V u := by rw [← hwv, hinv]
            rwa [← this]
        · rintro rfl
          congr 1; ext v; simp only [Finset.mem_image]
          exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, hinv]; exact hw,
                 fun hv ↦ ⟨anti4V v, ⟨v, hv, rfl⟩, hinv v⟩⟩
      by_cases h : S = T.image anti4V
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h, mul_one]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hTd : T.card = d
    · rw [ite_eq_left hTd, Finset.sum_eq_single (T.image anti4V)]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective _ anti4V_bijective.1).trans hTd⟩
    · rw [ite_eq_right hTd]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ T.image anti4V := fun h ↦ hTd (by
        have h1 := (Finset.mem_powersetCard.mp hS).2
        rw [h, Finset.card_image_of_injective _ anti4V_bijective.1] at h1; exact h1)
      simp [hne]
  have himg_invol : ∀ T : Finset (Vertex 4), (T.image anti4V).image anti4V = T := fun T ↦ by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, hinv]; exact hw,
           fun hv ↦ ⟨anti4V v, ⟨v, hv, rfl⟩, hinv v⟩⟩
  unfold homogSqPart
  refine Finset.sum_bij (fun T _ ↦ T.image anti4V) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ anti4V_bijective.1).trans (Finset.mem_powersetCard.mp hT).2⟩
  · intro T1 _ T2 _ h
    ext v; have := congrArg (anti4V v ∈ ·) h
    simpa [Finset.mem_image, anti4V_bijective.1.eq_iff] using this
  · intro S hS
    exact ⟨S.image anti4V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ anti4V_bijective.1).trans (Finset.mem_powersetCard.mp hS).2⟩,
      himg_invol S⟩
  · intro T hT
    rw [hcoeff T, ite_eq_left (Finset.mem_powersetCard.mp hT).2, himg_invol T]

/-- **Master All-Torus Pair High-Degree Injectivity Theorem (`d ≥ 5`, ALL `r ∈ (Kˣ)⁴`):**
Over EVERY field `K` of characteristic zero and EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0`
(including the open torus, ALL 7 mixed sign corners, AND `(1, 1, 1, 1)`!), if `Flo, Fup` are
homogeneous squarefree of degree `d ≥ 5` and `∀ e face, pairConsecDefect r Flo Fup e face = 0`,
then `Flo = 0 ∧ Fup = 0`! -/
theorem pair_high_deg_injective {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 5 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUp : homogSqPart d Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hLo]; exact fun v ↦ degreeOf_homogSqPart_le_one d Flo v
  have hUpMA : ∀ v, Fup.degreeOf v ≤ 1 := by rw [← hUp]; exact fun v ↦ degreeOf_homogSqPart_le_one d Fup v
  constructor
  · exact pair_high_deg_lo_eq_zero hr hd hLo hUpMA hdef
  · have hLo' : homogSqPart d (rename anti4V Fup) = rename anti4V Fup := homogSqPart_rename_anti4V d hUp
    have hUp' : homogSqPart d (rename anti4V Flo) = rename anti4V Flo := homogSqPart_rename_anti4V d hLo
    have hUpMA' : ∀ v, (rename anti4V Flo).degreeOf v ≤ 1 := by
      rw [← hUp']; exact fun v ↦ degreeOf_homogSqPart_le_one d _ v
    have hanti := pair_high_deg_lo_eq_zero (fun i ↦ inv_ne_zero (hr i)) hd hLo' hUpMA'
      (pairConsecDefect_anti hr hdef)
    have hback := congrArg (rename anti4V) hanti
    rw [map_zero, rename_rename] at hback
    have hid : anti4V ∘ anti4V = id := by funext v i; simp [anti4V]
    rwa [hid, rename_id] at hback

end IntegrableSystems.BHCC.GlobalO1Branch1
