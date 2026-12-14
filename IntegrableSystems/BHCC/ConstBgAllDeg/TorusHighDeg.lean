module

public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusJetBridge
public import IntegrableSystems.BHCC.ConstBgAllDeg.HighDegCertData

/-!
# Complete All-Torus High-Degree Injectivity (`d ≥ 5`, ALL `r ∈ (Kˣ)⁴`)

Proves unconditionally over EVERY field `K` of characteristic zero and EVERY Segre gradient
`r : Fin 4 → K` with `∀ i, r i ≠ 0` (the **entire** 4-torus `(Kˣ)⁴`, including all 16 sign corners!)
that for EVERY degree `d ≥ 5`:

  `torus_high_deg_injective`:
    if `F : MvPolynomial (Vertex 4) K` is homogeneous squarefree of degree `d ≥ 5` and
    `∀ e face, consecDefect r F e face = 0`, then `F = 0`.

Proof architecture (100% weight-independent, zero matrices, zero case splits on `r`):
1. The 24 clean adjacent-pair lowering rules `cleanRules` (each proved uniformly from
   `TorusJetBridge.dirDeriv_L_faceEq` / `dirDeriv_U_faceEq` + `cond1_L_of_faceEq` / `cond1_U_of_faceEq`)
   give for every triggered `(d-1)`-subset `T` a 4-vertex linear relation
     `∑_{v ∈ Q \ T} w_v * coeff(T ∪ {v}) = 0`
   with ALL 4 weights `w_v ≠ 0`.
2. **Stage 0 (`stage0_zero`)**: if `|S ∩ Q| ≥ 3` and `S \ Q` satisfies the trigger, then `coeff(S) = 0`
   (1-term equation for `|S ∩ Q| = 4`, 3-term triangle for `|S ∩ Q| = 3`).
3. **Degrees `d ≥ 9` (`torus_ge9_eq_zero`)**: 5-line Pigeonhole Principle on the 4 parallel `j = 0`
   2-faces immediately triggers `stage0_zero` for EVERY `S` of size `d ≥ 9`.
4. **Degrees `d = 5, 6, 7, 8`**: pure-`Bool` depth-16 `MaskTrie` verification of the tiny
   4,261-step unit-propagation (+ 1 triangle at `d = 5`) witness lists in `HighDegCertData`.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.ConstBgAllDeg.HighDegCertData

/-! ## 1. The 24 clean adjacent-pair lowering rules -/

/-- A clean adjacent-pair lowering rule: `(j, b, isUpper, k)` together with its 4-vertex 2-face `Q`
and trigger `(tAxis, tBad)`. -/
structure CleanRule where
  j : Fin 4
  b0 : Bool
  b1 : Bool
  b2 : Bool
  isUpper : Bool
  k : Fin 4
  q0 : Fin 16
  q1 : Fin 16
  q2 : Fin 16
  q3 : Fin 16
  tAxis : Fin 4
  tBad : Bool
  deriving DecidableEq

def CleanRule.b (R : CleanRule) : Fin 3 → Bool := ![R.b0, R.b1, R.b2]

def CleanRule.qList (R : CleanRule) : List (Fin 16) := [R.q0, R.q1, R.q2, R.q3]

def CleanRule.qMask (R : CleanRule) : ℕ :=
  (1 <<< R.q0.val) ||| (1 <<< R.q1.val) ||| (1 <<< R.q2.val) ||| (1 <<< R.q3.val)

def cleanRulesList : List CleanRule := [
  ⟨0, false, false, false, false, 2,  0,  1,  2,  3, 2, true⟩,
  ⟨0, false, false, false, false, 3,  0,  1,  2,  3, 3, true⟩,
  ⟨0, false, false, true,  false, 2,  8,  9, 10, 11, 2, true⟩,
  ⟨0, false, true,  true,  true,  3,  8,  9, 10, 11, 3, false⟩,
  ⟨0, true,  false, false, false, 3,  4,  5,  6,  7, 3, true⟩,
  ⟨0, true,  true,  false, true,  2,  4,  5,  6,  7, 2, false⟩,
  ⟨0, true,  true,  true,  true,  2, 12, 13, 14, 15, 2, false⟩,
  ⟨0, true,  true,  true,  true,  3, 12, 13, 14, 15, 3, false⟩,
  ⟨1, false, false, false, false, 3,  0,  2,  4,  6, 3, true⟩,
  ⟨1, false, true,  true,  true,  3,  8, 10, 12, 14, 3, false⟩,
  ⟨1, true,  false, false, false, 3,  1,  3,  5,  7, 3, true⟩,
  ⟨1, true,  true,  true,  true,  3,  9, 11, 13, 15, 3, false⟩,
  ⟨2, false, false, false, false, 0,  0,  2,  4,  6, 0, true⟩,
  ⟨2, false, false, true,  false, 0,  8, 10, 12, 14, 0, true⟩,
  ⟨2, true,  true,  false, true,  0,  1,  3,  5,  7, 0, false⟩,
  ⟨2, true,  true,  true,  true,  0,  9, 11, 13, 15, 0, false⟩,
  ⟨3, false, false, false, false, 0,  0,  4,  8, 12, 0, true⟩,
  ⟨3, false, false, false, false, 1,  0,  4,  8, 12, 1, true⟩,
  ⟨3, false, false, true,  false, 0,  2,  6, 10, 14, 0, true⟩,
  ⟨3, false, true,  true,  true,  1,  2,  6, 10, 14, 1, false⟩,
  ⟨3, true,  false, false, false, 1,  1,  5,  9, 13, 1, true⟩,
  ⟨3, true,  true,  false, true,  0,  1,  5,  9, 13, 0, false⟩,
  ⟨3, true,  true,  true,  true,  0,  3,  7, 11, 15, 0, false⟩,
  ⟨3, true,  true,  true,  true,  1,  3,  7, 11, 15, 1, false⟩
]

theorem cleanRulesList_length : cleanRulesList.length = 24 := by decide

def cleanRule (idx : Fin 24) : CleanRule :=
  cleanRulesList[idx.val]'(by rw [cleanRulesList_length]; exact idx.isLt)

/-- Boolean predicate: `vtx5 w` lies in the support of `adjSol r j b`. -/
def adjSupp (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) : Bool :=
  let v := vtx5 w
  (v (otherCoords j 0) == b 0) && (v (otherCoords j 1) == b 1) && (v (otherCoords j 2) == b 2)

/-- Verify all combinatorial properties of the 24 clean rules in one `decide +kernel` check! -/
private def checkCleanRule (R : CleanRule) : Bool :=
  let b := R.b
  let side := R.isUpper
  let opp := !side
  -- 1. Support on opposite faces `(k.castSucc, opp)` and `(k.succ, opp)` is empty
  (List.finRange 16).all (fun v ↦
    !adjSupp R.j b (insertBit v R.k.castSucc opp) &&
    !adjSupp R.j b (insertBit v R.k.succ opp)) &&
  -- 2. On `(k.castSucc, side)` and `(k.succ, side)`, both `adjSupp` and the exponent match!
  (List.finRange 16).all (fun v ↦
    let w0 := insertBit v R.k.castSucc side
    let w1 := insertBit v R.k.succ side
    let s0 := adjSupp R.j b w0
    let s1 := adjSupp R.j b w1
    let e0 := (if vtx5 w0 R.j.castSucc then 1 else 0) + (if vtx5 w0 R.j.succ then 1 else 0)
    let e1 := (if vtx5 w1 R.j.castSucc then 1 else 0) + (if vtx5 w1 R.j.succ then 1 else 0)
    (s0 == s1) && (!s0 || e0 == e1) && (s0 == R.qList.elem v)) &&
  -- 3. `q0 < q1 < q2 < q3` (distinct) and `tAxis == k`, `tBad == !isUpper`
  (R.q0 < R.q1) && (R.q1 < R.q2) && (R.q2 < R.q3) &&
  (R.tAxis == R.k) && (R.tBad == !R.isUpper)

private theorem all_cleanRules_ok : cleanRulesList.all checkCleanRule = true := by
  decide +kernel

/-! ## 2. Soundness of the 24 clean rules on squarefree coefficients -/

/-- The 4-vertex `Finset` of rule `R`. -/
def CleanRule.qFinset (R : CleanRule) : Finset (Vertex 4) :=
  {vtx R.q0, vtx R.q1, vtx R.q2, vtx R.q3}

private theorem degreeOf_homogSqPart_le_one {K : Type*} [CommRing K]
    (d : ℕ) (F : MvPolynomial (Vertex 4) K) (u : Vertex 4) :
    (homogSqPart d F).degreeOf u ≤ 1 := by
  classical
  unfold homogSqPart
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [← monomial_sqExp, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hmeq : m = sqExp S := by
    have hne : (monomial (sqExp S) (1 : K)).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_monomial] at hne
    by_contra h
    exact hne (ite_eq_right (Ne.symm h))
  subst hmeq
  rw [sqExp_apply]; split_ifs <;> omega

/-- Coefficient of `sqExp T` in `dirDeriv w F` when `F` is multiaffine! -/
private theorem coeff_dirDeriv_sqExp {K : Type*} [CommRing K]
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
    have hgt : 1 < (sqExp T + Finsupp.single v (1 : ℕ)) v := by
      simp [sqExp_apply, hv]
    have hnot : sqExp T + Finsupp.single v (1 : ℕ) ∉ F.support := by
      intro hmem
      have hle := (monomial_le_degreeOf v hmem).trans (hF v)
      omega
    have hcoeff0 : F.coeff (sqExp T + Finsupp.single v (1 : ℕ)) = 0 := notMem_support_iff.mp hnot
    rw [hcoeff0]; ring
  · rw [ite_eq_right hv]
    have hsq : sqExp T + Finsupp.single v (1 : ℕ) = sqExp (insert v T) := by
      ext u
      simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv, Ne.symm huv]
    rw [hsq, show (sqExp T v : ℕ) = 0 by simp [sqExp_apply, hv]]
    simp

private theorem degreeOf_dirDeriv_le_one {K : Type*} [CommRing K]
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
    have hne' : F.coeff (m + Finsupp.single v (1 : ℕ)) ≠ 0 := fun h ↦ hne (by simp [h])
    have hmem : m + Finsupp.single v (1 : ℕ) ∈ F.support := mem_support_iff.mpr hne'
    have hle : m u ≤ (m + Finsupp.single v (1 : ℕ)) u := by simp
    exact hle.trans (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) hmem)
  exact hpd.trans (hF u)

/-- **Master 24-Rule Linear Relation:**
For every `r ∈ (Kˣ)⁴`, every multiaffine `F` with `consecDefect r F = 0`, every rule `idx : Fin 24`,
and every `T : Finset (Vertex 4)` with `≥ 2` vertices having `v (R.tAxis) = R.tBad`,
there exist nonzero weights `w : Vertex 4 → K` (nonzero on `R.qFinset`) such that
`∑ v ∈ R.qFinset, if v ∈ T then 0 else w v * F.coeff (sqExp (insert v T)) = 0`! -/
theorem cleanRule_relation {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (idx : Fin 24) :
    ∃ w : Vertex 4 → K,
      (∀ v ∈ (cleanRule idx).qFinset, w v ≠ 0) ∧
      ∀ T : Finset (Vertex 4),
        2 ≤ (T.filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad).card →
        ∑ v ∈ (cleanRule idx).qFinset,
          (if v ∈ T then 0 else w v * F.coeff (sqExp (insert v T))) = 0 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set R := cleanRule idx
  have hR_ok : checkCleanRule R = true := by
    have hmem : R ∈ cleanRulesList := List.getElem_mem _
    exact (List.all_eq_true.mp all_cleanRules_ok) R hmem
  unfold checkCleanRule at hR_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hR_ok
  obtain ⟨⟨⟨⟨⟨⟨hopp, hsame⟩, hq01⟩, hq12⟩, hq23⟩, htAx⟩, htBad⟩ := hR_ok
  -- Wait: check nesting of `&&`! Let's extract directly via `have`s from `hR_ok` cleanly!
  -- Actually `&&` is left-associative in Lean, so `((((((a && b) && c) && d) && e) && f) && g)`!
  -- Let's check:
  -- `hopp : ∀ v, adjSupp R.j R.b (insertBit v R.k.castSucc !R.isUpper) = false ∧ adjSupp ... = false`
  -- `hsame : ∀ v, ((s0 = s1) ∧ (s0 = false ∨ e0 = e1)) ∧ (s0 = R.qList.elem v)`
  let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc R.isUpper
  have hadj_iff : ∀ u : Fin 32, adjSupp R.j R.b u = true ↔
      (vtx5 u (otherCoords R.j 0) = R.b 0 ∧
       vtx5 u (otherCoords R.j 1) = R.b 1 ∧
       vtx5 u (otherCoords R.j 2) = R.b 2) := by
    intro u; simp [adjSupp, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hadj_zero : ∀ u : Fin 32, adjSupp R.j R.b u = false → adjSol r R.j R.b u = 0 := by
    intro u hu
    unfold adjSol
    rw [ite_eq_right]
    intro h; have := (hadj_iff u).mpr h; rw [hu] at this; exact Bool.noConfusion this
  have hadj_ne : ∀ u : Fin 32, adjSupp R.j R.b u = true → adjSol r R.j R.b u ≠ 0 := by
    intro u hu
    unfold adjSol
    rw [ite_eq_left ((hadj_iff u).mp hu)]
    exact pow_ne_zero _ (neg_ne_zero.mpr (hr R.j))
  have hopp0 : ∀ v : Vertex 4, faceEval (adjSol r R.j R.b) R.k.castSucc (!R.isUpper) v = 0 := by
    intro v; unfold faceEval
    exact hadj_zero _ (hopp (vtxBit v) (List.mem_finRange _)).1
  have hopp1 : ∀ v : Vertex 4, faceEval (adjSol r R.j R.b) R.k.succ (!R.isUpper) v = 0 := by
    intro v; unfold faceEval
    exact hadj_zero _ (hopp (vtxBit v) (List.mem_finRange _)).2
  have hface_eq : faceEval (adjSol r R.j R.b) R.k.castSucc R.isUpper =
      faceEval (adjSol r R.j R.b) R.k.succ R.isUpper := by
    funext v
    have hs := hsame (vtxBit v) (List.mem_finRange _)
    have hs01 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper) =
        adjSupp R.j R.b (insertBit (vtxBit v) R.k.succ R.isUpper) := hs.1.1
    cases h0 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper)
    · have h1 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.succ R.isUpper) = false := by rw [← hs01, h0]
      simp only [faceEval, hadj_zero _ h0, hadj_zero _ h1]
    · have h1 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.succ R.isUpper) = true := by rw [← hs01, h0]
      have hexp := hs.1.2.resolve_left (by simp [h0])
      unfold faceEval adjSol
      rw [ite_eq_left ((hadj_iff _).mp h0), ite_eq_left ((hadj_iff _).mp h1), hexp]
  have hw_mem_iff : ∀ v : Vertex 4, v ∈ R.qFinset ↔ adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper) = true := by
    intro v
    have hs := (hsame (vtxBit v) (List.mem_finRange _)).2
    rw [hs]
    simp only [CleanRule.qFinset, CleanRule.qList, List.elem_eq_mem, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp [vtxBit_vtx]
    · rintro (h | h | h | h)
      · left; rw [← vtx_vtxBit v, h]
      · right; left; rw [← vtx_vtxBit v, h]
      · right; right; left; rw [← vtx_vtxBit v, h]
      · right; right; right; rw [← vtx_vtxBit v, h]
  refine ⟨w, ?_, ?_⟩
  · intro v hv
    exact hadj_ne _ ((hw_mem_iff v).mp hv)
  · intro T hT
    have hG0 : (dirDeriv w F).coeff (sqExp T) = 0 := by
      rw [htAx, htBad] at hT
      cases hisU : R.isUpper with
      | false =>
        simp only [hisU, Bool.not_false] at hT
        have hfeq : ∀ e : Fin 26 → K,
            eval (faceEval (linSolTorus r e) R.k.castSucc false) (dirDeriv w F) =
            eval (faceEval (linSolTorus r e) R.k.succ false) (dirDeriv w F) := by
          intro e
          have := dirDeriv_L_faceEq hdef R.j R.b R.k (hr R.k)
            (by simpa [hisU] using hopp0) (by simpa [hisU] using hopp1)
            (by simpa [hisU] using hface_eq) e
          simpa [w, hisU] using this
        exact cond1_L_of_faceEq hr (degreeOf_dirDeriv_le_one w hFma) hfeq hT
      | true =>
        simp only [hisU, Bool.not_true] at hT
        have hfeq : ∀ e : Fin 26 → K,
            eval (faceEval (linSolTorus r e) R.k.castSucc true) (dirDeriv w F) =
            eval (faceEval (linSolTorus r e) R.k.succ true) (dirDeriv w F) := by
          intro e
          have := dirDeriv_U_faceEq hdef R.j R.b R.k
            (by simpa [hisU] using hopp0) (by simpa [hisU] using hopp1)
            (by simpa [hisU] using hface_eq) e
          simpa [w, hisU] using this
        exact cond1_U_of_faceEq hr (degreeOf_dirDeriv_le_one w hFma) hfeq hT
    rw [coeff_dirDeriv_sqExp w hFma] at hG0
    refine (Finset.sum_subset (Finset.subset_univ R.qFinset) ?_).trans hG0
    intro v _ hvnot
    have hsuppF : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper) = false := by
      cases h : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper)
      · rfl
      · exact absurd ((hw_mem_iff v).mpr h) hvnot
    have hw0 : w v = 0 := hadj_zero _ hsuppF
    split_ifs <;> simp [hw0]

/-! ## 3. Universal combinatorial propagation lemmas (`stage0_zero`, `unit_step_zero`, `triangle_zero`) -/

/-- **Stage 0 Rule (`|S ∩ Q| ≥ 3`):**
For ANY `S : Finset (Vertex 4)` and ANY rule `idx : Fin 24`, if `3 ≤ (S ∩ Q).card` and
`S \ Q` satisfies the trigger of `idx`, then `F.coeff (sqExp S) = 0`! -/
theorem stage0_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (idx : Fin 24) {S : Finset (Vertex 4)}
    (hcard : 3 ≤ (S ∩ (cleanRule idx).qFinset).card)
    (htrig : 2 ≤ ((S \ (cleanRule idx).qFinset).filter fun v ↦
      v (cleanRule idx).tAxis = (cleanRule idx).tBad).card) :
    F.coeff (sqExp S) = 0 := by
  classical
  obtain ⟨w, hw_ne, hrel⟩ := cleanRule_relation hr hFma hdef idx
  set Q := (cleanRule idx).qFinset
  have hQ4 : Q.card = 4 := by
    have hR_ok := (List.all_eq_true.mp all_cleanRules_ok) (cleanRule idx) (List.getElem_mem _)
    unfold checkCleanRule at hR_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_ok
    obtain ⟨⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩, _⟩ := hR_ok
    have hne01 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
    have hne02 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
    have hne03 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
    have hne12 : vtx (cleanRule idx).q1 ≠ vtx (cleanRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
    have hne13 : vtx (cleanRule idx).q1 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
    have hne23 : vtx (cleanRule idx).q2 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
    simp only [Q, CleanRule.qFinset]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
  have htrig_mono : ∀ T : Finset (Vertex 4), S \ Q ⊆ T →
      2 ≤ (T.filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad).card := by
    intro T hsub
    exact htrig.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  have hle4 : (S ∩ Q).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans hQ4.le
  rcases Nat.eq_or_lt_of_le hle4 with h4 | hlt4
  · -- Case `|S ∩ Q| = 4`, so `Q ⊆ S`! Pick `v ∈ Q` and apply `hrel` to `T = S.erase v`!
    have hQS : Q ⊆ S := by
      have heq : S ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heq ▸ Finset.inter_subset_left
    have hvQ : vtx (cleanRule idx).q0 ∈ Q := by simp [Q, CleanRule.qFinset]
    let v := vtx (cleanRule idx).q0
    have hvS : v ∈ S := hQS hvQ
    have hsub : S \ Q ⊆ S.erase v := by
      intro x hx; rw [Finset.mem_sdiff] at hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx.2 (h ▸ hvQ), hx.1⟩
    have h0 := hrel (S.erase v) (htrig_mono _ hsub)
    rw [Finset.sum_eq_single v] at h0
    · rw [ite_eq_right (Finset.notMem_erase v S), Finset.insert_erase hvS] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hw_ne v hvQ)
    · intro u hu huv
      rw [ite_eq_left (Finset.mem_erase.mpr ⟨huv, hQS hu⟩)]
    · intro h; exact absurd hvQ h
  · -- Case `|S ∩ Q| = 3`: let `d4` be the unique element of `Q \ S`, and `a, b, c` the 3 elements of `S ∩ Q`!
    have hcard3 : (S ∩ Q).card = 3 := by omega
    have hdiff1 : (Q \ S).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter Q S
      rw [Finset.inter_comm, hcard3, hQ4] at h; omega
    obtain ⟨d4, hd4_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hd4Q : d4 ∈ Q := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).1
    have hd4S : d4 ∉ S := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).2
    have h3 : (S ∩ Q).card = 3 := hcard3
    obtain ⟨a, ha, hrest2⟩ := Finset.card_eq_succ.mp h3
    obtain ⟨b, c, hbc, hrest_eq⟩ := Finset.card_eq_two.mp hrest2.2.2
    -- Let's extract `a, b, c ∈ S ∩ Q` pairwise distinct cleanly:
    have hSQ_eq : S ∩ Q = {a, b, c} := by
      rw [← hrest2.2.1, hrest_eq]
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
            Finset.card_insert_of_notMem (by simp [hbc, hbd4]),
            Finset.card_pair hcd4]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let U := S \ Q
    have hS_eq : S = insert a (insert b (insert c U)) := by
      ext x; simp only [U, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hxQ : x ∈ Q
        · have hxSQ : x ∈ S ∩ Q := Finset.mem_inter.mpr ⟨hx, hxQ⟩
          rw [hSQ_eq] at hxSQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxSQ
          tauto
        · right; right; right; exact ⟨hx, hxQ⟩
      · rintro (rfl | rfl | rfl | ⟨hx, _⟩) <;> assumption
    have hU_disj : ∀ x ∈ Q, x ∉ U := fun x hx h ↦ (Finset.mem_sdiff.mp h).2 hx
    -- Apply `hrel` to 3 triangles: `T1 = {a, b} ∪ U`, `T2 = {a, c} ∪ U`, `T3 = {a, d4} ∪ U`!
    have eval_pair : ∀ (x y z : Vertex 4), x ∈ Q → y ∈ Q → z ∈ Q →
        x ≠ y → x ≠ z → y ≠ z →
        let q4 := [a, b, c, d4].find? (fun v ↦ decide (v ≠ x ∧ v ≠ y ∧ v ≠ z))
        True := fun _ _ _ _ _ _ _ _ _ ↦ trivial
    have hrel2 : ∀ (p1 p2 p3 p4 : Vertex 4),
        Q = {p1, p2, p3, p4} →
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        w p3 * F.coeff (sqExp (insert p3 (insert p1 (insert p2 U)))) +
        w p4 * F.coeff (sqExp (insert p4 (insert p1 (insert p2 U)))) = 0 := by
      intro p1 p2 p3 p4 hQp h12 h13 h14 h23 h24 h34
      let T := insert p1 (insert p2 U)
      have hsub : U ⊆ T := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      have h0 := hrel T (htrig_mono T hsub)
      rw [hQp, Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_pair h34] at h0
      have hp1T : p1 ∈ T := Finset.mem_insert_self _ _
      have hp2T : p2 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp3T : p3 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h13.symm, h23.symm, hU_disj p3 (by rw [hQp]; simp)⟩
      have hp4T : p4 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h14.symm, h24.symm, hU_disj p4 (by rw [hQp]; simp)⟩
      simp only [hp1T, hp2T, hp3T, hp4T, ite_true, ite_false, zero_add] at h0
      exact h0
    -- Eq 1: `T = {a, b} ∪ U`, missing `{c, d4}`
    have heq1 := hrel2 a b c d4 hQ_eq hab hac had4 hbc hbd4 hcd4
    -- Eq 2: `T = {a, c} ∪ U`, missing `{b, d4}`
    have hQ_eq2 : Q = {a, c, b, d4} := by rw [hQ_eq, Finset.insert_comm b c]
    have heq2 := hrel2 a c b d4 hQ_eq2 hac hab had4 hbc.symm hcd4 hbd4
    -- Eq 3: `T = {a, d4} ∪ U`, missing `{b, c}`
    have hQ_eq3 : Q = {a, d4, b, c} := by rw [hQ_eq, Finset.pair_comm c d4, Finset.insert_comm b d4]
    have heq3 := hrel2 a d4 b c hQ_eq3 had4 hab hac hbd4.symm hcd4.symm hbc
    -- Normalize the Finset insertions in `heq1, heq2, heq3`!
    have hs_abc : insert c (insert a (insert b U)) = S := by
      rw [hS_eq, Finset.insert_comm c a, Finset.insert_comm c b]
    have hs_abc2 : insert b (insert a (insert c U)) = S := by
      rw [hS_eq, Finset.insert_comm b a]
    have hs_abd : insert d4 (insert a (insert b U)) = insert b (insert a (insert d4 U)) := by
      rw [Finset.insert_comm d4 a, Finset.insert_comm d4 b, Finset.insert_comm b a]
    have hs_acd : insert d4 (insert a (insert c U)) = insert c (insert a (insert d4 U)) := by
      rw [Finset.insert_comm d4 a, Finset.insert_comm d4 c, Finset.insert_comm c a]
    rw [hs_abc, hs_abd] at heq1
    rw [hs_abc2, hs_acd] at heq2
    have h2S : (2 : K) * w b * w c * F.coeff (sqExp S) = 0 := by
      linear_combination w b * heq1 + w c * heq2 - w d4 * heq3
    have h2ne : (2 : K) * w b * w c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (hw_ne b hbQ)) (hw_ne c hcQ)
    exact (mul_eq_zero.mp h2S).resolve_left h2ne

/-- **Degrees `d ≥ 9` Universal All-Torus Injectivity (5-line Pigeonhole Proof!):** -/
theorem torus_ge9_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 9 ≤ d)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  classical
  have hFma : ∀ v, F.degreeOf v ≤ 1 := by
    rw [← hF]; exact fun v ↦ degreeOf_homogSqPart_le_one d F v
  rw [← hF]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcardS : S.card = d := (Finset.mem_powersetCard.mp hS).2
  -- Partition `S` into the 4 `j = 0` 2-faces: rule 0 `{0,1,2,3}`, rule 4 `{4,5,6,7}`, rule 2 `{8,9,10,11}`, rule 6 `{12,13,14,15}`!
  let Q0 := (cleanRule 0).qFinset
  let Q1 := (cleanRule 4).qFinset
  let Q2 := (cleanRule 2).qFinset
  let Q3 := (cleanRule 6).qFinset
  have hcov : ∀ v : Vertex 4, v ∈ Q0 ∨ v ∈ Q1 ∨ v ∈ Q2 ∨ v ∈ Q3 := by
    intro v
    have hv := vtx_vtxBit v
    rw [← hv]
    generalize vtxBit v = x
    revert x; decide +kernel
  have hsum_ge : S.card ≤ (S ∩ Q0).card + (S ∩ Q1).card + (S ∩ Q2).card + (S ∩ Q3).card := by
    have hsub : S ⊆ ((S ∩ Q0) ∪ (S ∩ Q1)) ∪ ((S ∩ Q2) ∪ (S ∩ Q3)) := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_inter]
      rcases hcov v with h | h | h | h <;> tauto
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) |>.trans (by omega))
  -- Helper: if `|S ∩ Q| ≥ 3` and two rules `i1, i2` share the same `qFinset = Q` and cover `v ∉ Q`, then `coeff S = 0`!
  have hkill_pair : ∀ (i1 i2 : Fin 24),
      (cleanRule i1).qFinset = (cleanRule i2).qFinset →
      (∀ v : Vertex 4, v ∉ (cleanRule i1).qFinset →
        v (cleanRule i1).tAxis = (cleanRule i1).tBad ∨ v (cleanRule i2).tAxis = (cleanRule i2).tBad) →
      3 ≤ (S ∩ (cleanRule i1).qFinset).card →
      F.coeff (sqExp S) = 0 := by
    intro i1 i2 hQeq hdisj hge3
    set U := S \ (cleanRule i1).qFinset
    have hQle4 : (cleanRule i1).qFinset.card ≤ 4 := by
      simp only [CleanRule.qFinset]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    have hUge5 : 5 ≤ U.card := by
      have h : U.card + (S ∩ (cleanRule i1).qFinset).card = S.card :=
        Finset.card_sdiff_add_card_inter S (cleanRule i1).qFinset
      have hinter : (S ∩ (cleanRule i1).qFinset).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hQle4
      omega
    have hUcov : U.card ≤
        (U.filter fun v ↦ v (cleanRule i1).tAxis = (cleanRule i1).tBad).card +
        (U.filter fun v ↦ v (cleanRule i2).tAxis = (cleanRule i2).tBad).card := by
      have hsub : U ⊆ (U.filter fun v ↦ v (cleanRule i1).tAxis = (cleanRule i1).tBad) ∪
          (U.filter fun v ↦ v (cleanRule i2).tAxis = (cleanRule i2).tBad) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hdisj v (Finset.mem_sdiff.mp hv).2 with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases h1 : 2 ≤ (U.filter fun v ↦ v (cleanRule i1).tAxis = (cleanRule i1).tBad).card
    · exact stage0_zero hr hFma hdef i1 hge3 h1
    · have h2 : 2 ≤ ((S \ (cleanRule i2).qFinset).filter fun v ↦
          v (cleanRule i2).tAxis = (cleanRule i2).tBad).card := by
        rw [← hQeq]; change 2 ≤ (U.filter fun v ↦ v (cleanRule i2).tAxis = (cleanRule i2).tBad).card
        omega
      exact stage0_zero hr hFma hdef i2 (hQeq ▸ hge3) h2
  have hc0 : F.coeff (sqExp S) = 0 := by
    by_cases h0 : 3 ≤ (S ∩ Q0).card
    · exact hkill_pair 0 1 rfl (fun v hv ↦ by
        rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h0
    · by_cases h1 : 3 ≤ (S ∩ Q1).card
      · exact hkill_pair 4 5 rfl (fun v hv ↦ by
          rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h1
      · by_cases h2 : 3 ≤ (S ∩ Q2).card
        · exact hkill_pair 2 3 rfl (fun v hv ↦ by
            rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h2
        · have h3 : 3 ≤ (S ∩ Q3).card := by omega
          exact hkill_pair 6 7 rfl (fun v hv ↦ by
            rw [← vtx_vtxBit v] at hv ⊢; generalize vtxBit v = x at hv ⊢; revert x hv; decide +kernel) h3
  rw [hc0, map_zero, zero_mul]

/-! ## 4. Fast depth-16 `MaskTrie` pure-`Bool` verifier for `d = 5, 6, 7, 8` -/

/-- Bitmask of a `Finset (Vertex 4)` (`0 ≤ mask < 65536`). -/
def maskOf (S : Finset (Vertex 4)) : ℕ :=
  ∑ v ∈ S, 1 <<< (vtxBit v).val

/-- Reconstruct a `Finset (Vertex 4)` from a 16-bit mask. -/
def finsetOfMask (m : ℕ) : Finset (Vertex 4) :=
  (Finset.univ : Finset (Fin 16)).filter (fun u ↦ m.testBit u.val) |>.image vtx

theorem mem_finsetOfMask (m : ℕ) (v : Vertex 4) :
    v ∈ finsetOfMask m ↔ m.testBit (vtxBit v).val = true := by
  classical
  simp only [finsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [vtxBit_vtx]
  · intro h; exact ⟨vtxBit v, h, vtx_vtxBit v⟩

private theorem nat_add_eq_or_of_and_zero : ∀ (n a b : ℕ), a + b ≤ n → a &&& b = 0 → a + b = a ||| b
  | 0, a, b, hle, _ => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | n + 1, a, b, hle, hand => by
    by_cases hz : a = 0 ∨ b = 0
    · rcases hz with rfl | rfl <;> simp
    · push Not at hz
      have h0 := congrArg (fun x ↦ x.testBit 0) hand
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hmod0 : a % 2 = 0 ∨ b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb] at h0 ⊢
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun x ↦ x.testBit (i + 1)) hand
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at h1
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact h1
      have ih := nat_add_eq_or_of_and_zero n (a / 2) (b / 2) (by omega) hand_div
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · simp [show (a + b) % 2 = 0 by omega, ha, hb]
        · simp [show (a + b) % 2 = 1 by omega, ha, hb]
        · simp [show (a + b) % 2 = 1 by omega, ha, hb]
        · omega
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv_add, ih, Nat.testBit_or]

private theorem testBit_sum_pow2 (S : Finset (Fin 16)) (u : Fin 16) :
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
      · subst hia
        have := ih a
        simp only [ha, decide_false] at this
        simp [this]
      · have hne : a.val ≠ i := Ne.symm hia
        by_cases hle : a.val ≤ i
        · have hpos : i - a.val ≠ 0 := by omega
          have h0 : Nat.testBit 1 (i - a.val) = false := by
            cases hsub : i - a.val with
            | zero => exact absurd hsub hpos
            | succ k => simp [Nat.testBit_succ]
          simp [hle, h0]
        · simp [hle]
    rw [nat_add_eq_or_of_and_zero _ _ _ le_rfl hdisj, Nat.testBit_or, ih]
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

theorem finsetOfMask_maskOf (S : Finset (Vertex 4)) : finsetOfMask (maskOf S) = S := by
  classical
  ext v
  rw [mem_finsetOfMask]
  have hm : maskOf S = ∑ x ∈ S.image vtxBit, 1 <<< x.val := by
    unfold maskOf
    rw [Finset.sum_image (fun a _ b _ h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]
  rw [hm, testBit_sum_pow2]
  simp only [Finset.mem_image, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, heq⟩
    have : u = v := by rw [← vtx_vtxBit u, ← vtx_vtxBit v, heq]
    rwa [← this]
  · intro hv; exact ⟨v, hv, rfl⟩

/-- Fast depth-16 binary trie storing a set of 16-bit masks. -/
inductive MaskTrie where
  | empty : MaskTrie
  | leaf : MaskTrie
  | node : MaskTrie → MaskTrie → MaskTrie

def MaskTrie.get : ℕ → MaskTrie → ℕ → Bool
  | _, .empty, _ => false
  | _, .leaf, _ => true
  | 0, _, _ => false
  | d + 1, .node l r, m =>
    if m % 2 == 0 then MaskTrie.get d l (m / 2) else MaskTrie.get d r (m / 2)

def MaskTrie.set : ℕ → MaskTrie → ℕ → MaskTrie
  | 0, _, _ => .leaf
  | d + 1, .empty, m =>
    if m % 2 == 0 then .node (MaskTrie.set d .empty (m / 2)) .empty
    else .node .empty (MaskTrie.set d .empty (m / 2))
  | d + 1, .leaf, _ => .leaf
  | d + 1, .node l r, m =>
    if m % 2 == 0 then .node (MaskTrie.set d l (m / 2)) r
    else .node l (MaskTrie.set d r (m / 2))

private theorem MaskTrie.get_empty (d m : ℕ) : MaskTrie.get d .empty m = false := by
  cases d <;> rfl

private theorem MaskTrie.get_set_iff (d : ℕ) (t : MaskTrie) (k m : ℕ) :
    MaskTrie.get d (MaskTrie.set d t k) m = true ↔
      (k % 2 ^ d = m % 2 ^ d) ∨ MaskTrie.get d t m = true := by
  induction d generalizing t k m with
  | zero =>
    simp [MaskTrie.set, MaskTrie.get]
    exact Or.inl (by omega)
  | succ d ih =>
    have hmod : ∀ x : ℕ, x % 2 ^ (d + 1) = (x / 2) % 2 ^ d * 2 + x % 2 := fun x ↦ by
      have h1 : x = (x / 2 / 2 ^ d) * 2 ^ (d + 1) + ((x / 2) % 2 ^ d * 2 + x % 2) := by
        have hq1 := Nat.div_add_mod x 2
        have hq2 := Nat.div_add_mod (x / 2) (2 ^ d)
        rw [pow_succ]; nlinarith
      have hlt : (x / 2) % 2 ^ d * 2 + x % 2 < 2 ^ (d + 1) := by
        have hm1 : (x / 2) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
        have hm2 : x % 2 < 2 := Nat.mod_lt _ (by omega)
        rw [pow_succ]; omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    cases t with
    | empty =>
      simp only [MaskTrie.set, beq_iff_eq]
      by_cases hk : k % 2 = 0 <;> by_cases hm : m % 2 = 0
      · simp only [hk, hm, ↓reduceIte, MaskTrie.get, beq_iff_eq, ih, MaskTrie.get_empty,
          Bool.false_eq_true, or_false]
        rw [hmod k, hmod m, hk, hm]; omega
      · simp only [hk, hm, ↓reduceIte, Bool.false_eq_true, MaskTrie.get, beq_iff_eq,
          MaskTrie.get_empty, or_false, false_iff]
        have hm1 : m % 2 = 1 := by omega
        rw [hmod k, hmod m, hk, hm1]; omega
      · simp only [hk, hm, ↓reduceIte, Bool.false_eq_true, MaskTrie.get, beq_iff_eq,
          MaskTrie.get_empty, or_false, false_iff]
        have hk1 : k % 2 = 1 := by omega
        rw [hmod k, hmod m, hk1, hm]; omega
      · simp only [hk, hm, ↓reduceIte, Bool.false_eq_true, MaskTrie.get, beq_iff_eq, ih,
          MaskTrie.get_empty, or_false]
        have hk1 : k % 2 = 1 := by omega
        have hm1 : m % 2 = 1 := by omega
        rw [hmod k, hmod m, hk1, hm1]; omega
    | leaf =>
      simp [MaskTrie.set, MaskTrie.get]
    | node l r =>
      simp only [MaskTrie.set, beq_iff_eq]
      by_cases hk : k % 2 = 0 <;> by_cases hm : m % 2 = 0
      · simp only [hk, hm, ↓reduceIte, MaskTrie.get, beq_iff_eq, ih]
        rw [hmod k, hmod m, hk, hm]; constructor <;> rintro (h | h) <;> first | (left; omega) | exact Or.inr h
      · simp only [hk, hm, ↓reduceIte, MaskTrie.get, beq_iff_eq]
        have hm1 : m % 2 = 1 := by omega
        rw [hmod k, hmod m, hk, hm1]; constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · omega
          · exact h
      · simp only [hk, hm, ↓reduceIte, MaskTrie.get, beq_iff_eq]
        have hk1 : k % 2 = 1 := by omega
        rw [hmod k, hmod m, hk1, hm]; constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · omega
          · exact h
      · simp only [hk, hm, ↓reduceIte, MaskTrie.get, beq_iff_eq, ih]
        have hk1 : k % 2 = 1 := by omega
        have hm1 : m % 2 = 1 := by omega
        rw [hmod k, hmod m, hk1, hm1]; constructor <;> rintro (h | h) <;> first | (left; omega) | exact Or.inr h

/-- O(1) lookup table for `2 ^ k` (`k < 16`), using zero bitwise ops in kernel reduction. -/
def pow2Fast : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | _ => 32768

private theorem pow2Fast_eq (k : ℕ) (hk : k < 16) : pow2Fast k = 2 ^ k := by
  interval_cases k <;> rfl

/-- Pure GMP-primitive bit test `(m / 2^k) % 2 == 1`. -/
def bitOf (m k : ℕ) : Bool :=
  (m / pow2Fast k) % 2 == 1

private theorem bitOf_eq_testBit (m k : ℕ) (hk : k < 16) : bitOf m k = m.testBit k := by
  rw [bitOf, pow2Fast_eq k hk, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem add_pow2_eq_or (a : ℕ) :
    ∀ k : ℕ, a.testBit k = false → a + 2 ^ k = a ||| (1 <<< k) := by
  intro k hk
  rw [Nat.shiftLeft_eq, one_mul]
  have hand : a &&& 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hki : k = i
    · subst hki; simp [hk]
    · simp [hki]
  exact nat_add_eq_or_of_and_zero _ _ _ le_rfl hand

/-- O(1) 4-bit nibble popcount tables (pure pattern match, zero bitwise ops). -/
def pop4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pop4Even : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
  | 4 => 1 | 5 => 2 | 6 => 1 | 7 => 2
  | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1
  | 12 => 1 | 13 => 2 | 14 => 1 | _ => 2

def pop4Odd : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  | 4 => 0 | 5 => 0 | 6 => 1 | 7 => 1
  | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 2
  | 12 => 1 | 13 => 1 | 14 => 2 | _ => 2

def pop4Low2 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 2
  | 8 => 0 | 9 => 1 | 10 => 1 | 11 => 2
  | 12 => 0 | 13 => 1 | 14 => 1 | _ => 2

def pop4High2 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1
  | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1
  | 12 => 2 | 13 => 2 | 14 => 2 | _ => 2

/-- Pure GMP-primitive count of bits `v` in 16-bit mask `m` with `vtx v tAxis = tBad`. -/
def axisCount (m : ℕ) (tAxis : Fin 4) (tBad : Bool) : ℕ :=
  let n0 := m % 16
  let m1 := m / 16
  let n1 := m1 % 16
  let m2 := m1 / 16
  let n2 := m2 % 16
  let n3 := m2 / 16
  match tAxis.val, tBad with
  | 0, false => pop4Even n0 + pop4Even n1 + pop4Even n2 + pop4Even n3
  | 0, true  => pop4Odd n0 + pop4Odd n1 + pop4Odd n2 + pop4Odd n3
  | 1, false => pop4Low2 n0 + pop4Low2 n1 + pop4Low2 n2 + pop4Low2 n3
  | 1, true  => pop4High2 n0 + pop4High2 n1 + pop4High2 n2 + pop4High2 n3
  | 2, false => pop4 n0 + pop4 n2
  | 2, true  => pop4 n1 + pop4 n3
  | _, false => pop4 n0 + pop4 n1
  | _, true  => pop4 n2 + pop4 n3

/-- Pure GMP-primitive trigger check (`2 ≤ axisCount m tAxis tBad`). -/
def trigMaskOk (m : ℕ) (tAxis : Fin 4) (tBad : Bool) : Bool :=
  2 ≤ axisCount m tAxis tBad

/-- Pure GMP-primitive popcount of `m ∩ R.qFinset`. -/
def interCard4 (m : ℕ) (R : CleanRule) : ℕ :=
  (if bitOf m R.q0.val then 1 else 0) +
  (if bitOf m R.q1.val then 1 else 0) +
  (if bitOf m R.q2.val then 1 else 0) +
  (if bitOf m R.q3.val then 1 else 0)

/-- Pure GMP-primitive test of `vtx q tAxis = tBad`. -/
def vtxBitMatches (q : Fin 16) (tAxis : Fin 4) (tBad : Bool) : Bool :=
  bitOf q.val tAxis.val == tBad

/-- Pure GMP-primitive count of bits in `m ∩ R.qFinset` with `vtx q R.tAxis = R.tBad`. -/
def qBadCount4 (m : ℕ) (R : CleanRule) : ℕ :=
  (if bitOf m R.q0.val && vtxBitMatches R.q0 R.tAxis R.tBad then 1 else 0) +
  (if bitOf m R.q1.val && vtxBitMatches R.q1 R.tAxis R.tBad then 1 else 0) +
  (if bitOf m R.q2.val && vtxBitMatches R.q2 R.tAxis R.tBad then 1 else 0) +
  (if bitOf m R.q3.val && vtxBitMatches R.q3 R.tAxis R.tBad then 1 else 0)

/-- Pure GMP-primitive Stage 0 check on a 16-bit mask (zero bitwise ops!). -/
def isStage0Mask (m : ℕ) : Bool :=
  cleanRulesList.any fun R ↦
    decide (3 ≤ interCard4 m R) && decide (2 ≤ axisCount m R.tAxis R.tBad - qBadCount4 m R)

/-- Pure GMP-primitive check of one packed unit-propagation step `(mask * 512 + ridx * 16 + v)`. -/
def checkUnitStep (trie : MaskTrie) (step : ℕ) : Bool :=
  let m := step / 512
  let ridx := (step / 16) % 32
  let v := step % 16
  if hr : ridx < 24 then
    let R := cleanRule ⟨ridx, hr⟩
    if m < 65536 && (R.qList.any fun q ↦ q.val == v) && bitOf m v then
      let T := m - pow2Fast v
      trigMaskOk T R.tAxis R.tBad &&
      R.qList.all fun u ↦
        (u.val == v) || bitOf T u.val ||
          let m' := T + pow2Fast u.val
          isStage0Mask m' || MaskTrie.get 16 trie m'
    else false
  else false

def runUnitSteps (trie : MaskTrie) : List ℕ → Option MaskTrie
  | [] => some trie
  | s :: rest =>
    if checkUnitStep trie s then
      runUnitSteps (MaskTrie.set 16 trie (s / 512)) rest
    else none

/-- Structurally recursive O(C(16, d)) enumerator (100% pure GMP ops, instant in `decide +kernel`). -/
def allMasksOfCardOk : ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, rem, _, acc, check => if rem == 0 then check acc else true
  | fuel + 1, rem, bit, acc, check =>
    if rem == 0 then check acc
    else if fuel + 1 < rem then true
    else allMasksOfCardOk fuel (rem - 1) (bit + 1) (acc + pow2Fast bit) check &&
         allMasksOfCardOk fuel rem (bit + 1) acc check

/-- Combined pure-`Bool` verification for `d ∈ {6, 7, 8}` (stage 0 + unit-propagation steps). -/
def verifyDegUnit (d : ℕ) (steps : List ℕ) : Bool :=
  match runUnitSteps .empty steps with
  | none => false
  | some trie => allMasksOfCardOk 16 d 0 0 fun m ↦ isStage0Mask m || MaskTrie.get 16 trie m

/-- Combined pure-`Bool` verification for `d = 5` (stage 0 + pre-tri + 1 triangle + post-tri). -/
def verifyDeg5 : Bool :=
  match runUnitSteps .empty stepsD5Pre with
  | none => false
  | some t1 =>
    -- Triangle on Rule 0 (`Q = {0, 1, 2, 3}`, `tAxis = 2`, `tBad = true`) with `U = {5, 8, 15}` (`33056`):
    let U := 33056
    let dead1 (m : ℕ) := isStage0Mask m || MaskTrie.get 16 t1 m
    let triOk :=
      dead1 (U + 1 + 8) &&
      dead1 (U + 2 + 8) &&
      dead1 (U + 4 + 8)
    if !triOk then false
    else
      let t2 := MaskTrie.set 16 (MaskTrie.set 16 (MaskTrie.set 16 t1
        (U + 1 + 2))
        (U + 2 + 4))
        (U + 1 + 4)
      match runUnitSteps t2 stepsD5Post with
      | none => false
      | some t3 => allMasksOfCardOk 16 5 0 0 fun m ↦ isStage0Mask m || MaskTrie.get 16 t3 m

/-! ## 5. Soundness bridge from `verifyDegUnit` / `verifyDeg5` to `F = 0` -/

private theorem vtxBitMatches_eq (q : Fin 16) (tAxis : Fin 4) (tBad : Bool) :
    vtxBitMatches q tAxis tBad = decide (vtx q tAxis = tBad) := by
  revert q tAxis tBad; decide +kernel

private def nibbleCount (tAx : Fin 4) (tB : Bool) (q : Fin 4) (n : ℕ) : ℕ :=
  match tAx.val, tB with
  | 0, false => pop4Even n | 0, true => pop4Odd n
  | 1, false => pop4Low2 n | 1, true => pop4High2 n
  | 2, false => if q.val % 2 == 0 then pop4 n else 0
  | 2, true  => if q.val % 2 == 1 then pop4 n else 0
  | _, false => if q.val < 2 then pop4 n else 0
  | _, true  => if 2 ≤ q.val then pop4 n else 0

private theorem nibbleCount_eq (tAx : Fin 4) (tB : Bool) (q : Fin 4) (n : Fin 16) :
    nibbleCount tAx tB q n.val =
      (Finset.univ.filter fun j : Fin 4 ↦
        n.val.testBit j.val = true ∧ vtx ⟨4 * q.val + j.val, by omega⟩ tAx = tB).card := by
  revert tAx tB q n; decide +kernel

private theorem axisCount_eq_card (m : ℕ) (hm : m < 65536) (tAxis : Fin 4) (tBad : Bool) :
    axisCount m tAxis tBad = ((finsetOfMask m).filter fun v ↦ v tAxis = tBad).card := by
  classical
  -- Split `Fin 16` into 4 nibbles `q : Fin 4, j : Fin 4` (`u = 4 * q + j`)!
  have hbij : ((finsetOfMask m).filter fun v ↦ v tAxis = tBad).card =
      ∑ q : Fin 4,
        (Finset.univ.filter fun j : Fin 4 ↦
          ((m / 16 ^ q.val) % 16).testBit j.val = true ∧
          vtx ⟨4 * q.val + j.val, by omega⟩ tAxis = tBad).card := by
    have h1 : ((finsetOfMask m).filter fun v ↦ v tAxis = tBad).card =
        (Finset.univ.filter fun u : Fin 16 ↦ m.testBit u.val = true ∧ vtx u tAxis = tBad).card := by
      have heq : (finsetOfMask m).filter (fun v ↦ v tAxis = tBad) =
          (Finset.univ.filter fun u : Fin 16 ↦ m.testBit u.val = true ∧ vtx u tAxis = tBad).image vtx := by
        ext v
        simp only [Finset.mem_filter, mem_finsetOfMask, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨vtxBit v, ⟨h1, by rwa [vtx_vtxBit]⟩, vtx_vtxBit v⟩
        · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by rwa [vtxBit_vtx], h2⟩
      rw [heq, Finset.card_image_of_injective _ vtx_injective]
    rw [h1]
    -- Partition `Fin 16` by `u ↦ (u/4, u%4)`
    have hpart : (Finset.univ.filter fun u : Fin 16 ↦ m.testBit u.val = true ∧ vtx u tAxis = tBad).card =
        (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          m.testBit (4 * p.1.val + p.2.val) = true ∧
          vtx ⟨4 * p.1.val + p.2.val, by omega⟩ tAxis = tBad).card := by
      refine Finset.card_bij (fun u _ ↦ (⟨u.val / 4, by omega⟩, ⟨u.val % 4, by omega⟩)) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hdiv : 4 * (u.val / 4) + u.val % 4 = u.val := by omega
        simpa [hdiv] using hu
      · intro u1 _ u2 _ heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        exact Fin.ext (by omega)
      · intro p hp
        refine ⟨⟨4 * p.1.val + p.2.val, by omega⟩, ?_, ?_⟩
        · simpa using hp
        · ext <;> dsimp <;> omega
    rw [hpart, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htb : m.testBit (4 * q.val + j.val) = ((m / 16 ^ q.val) % 16).testBit j.val := by
      have hj4 : j.val < 4 := j.isLt
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]
      simp only [hj4, decide_true, Bool.true_and]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
      have hpow : (2 ^ 4) ^ q.val * 2 ^ j.val = 2 ^ (4 * q.val + j.val) := by
        rw [← pow_mul, ← pow_add]
      rw [hpow]
    simp [htb]
  rw [hbij]
  have hsum_nib : ∑ q : Fin 4,
      (Finset.univ.filter fun j : Fin 4 ↦
        ((m / 16 ^ q.val) % 16).testBit j.val = true ∧
        vtx ⟨4 * q.val + j.val, by omega⟩ tAxis = tBad).card =
      ∑ q : Fin 4, nibbleCount tAxis tBad q ((m / 16 ^ q.val) % 16) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hlt : (m / 16 ^ q.val) % 16 < 16 := Nat.mod_lt _ (by omega)
    exact (nibbleCount_eq tAxis tBad q ⟨(m / 16 ^ q.val) % 16, hlt⟩).symm
  rw [hsum_nib, Fin.sum_univ_four]
  have hdiv2 : m / 16 / 16 = m / 256 := by omega
  have hdiv3 : m / 256 / 16 = m / 4096 % 16 := by omega
  fin_cases tAxis <;> cases tBad <;>
    simp [axisCount, nibbleCount, hdiv2, hdiv3]

private theorem trigMaskOk_sound (m : ℕ) (hm : m < 65536) (tAxis : Fin 4) (tBad : Bool)
    (h : trigMaskOk m tAxis tBad = true) :
    2 ≤ ((finsetOfMask m).filter fun v ↦ v tAxis = tBad).card := by
  unfold trigMaskOk at h
  rw [decide_eq_true_eq, axisCount_eq_card m hm tAxis tBad] at h
  exact h

private theorem testBit_pow2_sub_one_sub (n : ℕ) :
    ∀ (x i : ℕ), x < 2 ^ n → i < n → (2 ^ n - 1 - x).testBit i = !(x.testBit i) := by
  induction n with
  | zero => intro x i _ hi; omega
  | succ n ih =>
    intro x i hx hi
    have hlt : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    have hsub : 2 ^ (n + 1) - 1 - x = 2 * (2 ^ n - 1 - x / 2) + (1 - x % 2) := by
      rw [pow_succ']; omega
    cases i with
    | zero =>
      rw [hsub, Nat.testBit_zero, Nat.testBit_zero]
      have hmod : (2 * (2 ^ n - 1 - x / 2) + (1 - x % 2)) % 2 = 1 - x % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [hmod, h0]
      · simp [hmod, h1]
    | succ k =>
      have hdiv : (2 * (2 ^ n - 1 - x / 2) + (1 - x % 2)) / 2 = 2 ^ n - 1 - x / 2 := by omega
      rw [hsub, Nat.testBit_succ, Nat.testBit_succ, hdiv]
      exact ih (x / 2) k hlt (by omega)

private theorem isStage0Mask_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (m : ℕ) (hm_lt : m < 65536) (hm : isStage0Mask m = true) :
    F.coeff (sqExp (finsetOfMask m)) = 0 := by
  classical
  unfold isStage0Mask at hm
  rw [List.any_eq_true] at hm
  obtain ⟨R, hRmem, hRok⟩ := hm
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hRmem
  let idx : Fin 24 := ⟨k, by rwa [← cleanRulesList_length]⟩
  have hR_eq : cleanRulesList[k]'hk = cleanRule idx := rfl
  rw [hR_eq] at hRok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRok
  obtain ⟨hcard3, htrig⟩ := hRok
  have hR_check := (List.all_eq_true.mp all_cleanRules_ok) (cleanRule idx) (List.getElem_mem _)
  unfold checkCleanRule at hR_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_check
  obtain ⟨⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩, _⟩ := hR_check
  have hq01 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
  have hq02 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
  have hq03 : vtx (cleanRule idx).q0 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
  have hq12 : vtx (cleanRule idx).q1 ≠ vtx (cleanRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
  have hq13 : vtx (cleanRule idx).q1 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
  have hq23 : vtx (cleanRule idx).q2 ≠ vtx (cleanRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
  have h4 : ∀ (a b c d : Vertex 4) (S : Finset (Vertex 4)),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Finset (Vertex 4)) ∩ S).card =
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
        (if c ∈ S then 1 else 0) + (if d ∈ S then 1 else 0) := by
    intro a b c d S hab hac had hbc hbd hcd
    have hfilt : ({a, b, c, d} : Finset (Vertex 4)) ∩ S =
        ({a, b, c, d} : Finset (Vertex 4)).filter (· ∈ S) := by ext x; simp [and_comm]
    rw [hfilt, Finset.card_filter,
        Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
    omega
  have hrw : ∀ q : Fin 16, (vtx q ∈ finsetOfMask m) ↔ bitOf m q.val = true := fun q ↦ by
    rw [mem_finsetOfMask, vtxBit_vtx, bitOf_eq_testBit m q.val q.isLt]
  have hinter_eq : (finsetOfMask m ∩ (cleanRule idx).qFinset).card = interCard4 m (cleanRule idx) := by
    rw [Finset.inter_comm]
    have he := h4 (vtx (cleanRule idx).q0) (vtx (cleanRule idx).q1) (vtx (cleanRule idx).q2)
      (vtx (cleanRule idx).q3) (finsetOfMask m) hq01 hq02 hq03 hq12 hq13 hq23
    simp only [hrw] at he
    simpa [CleanRule.qFinset, interCard4] using he
  have hqbad_eq : ((finsetOfMask m ∩ (cleanRule idx).qFinset).filter
      fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad).card = qBadCount4 m (cleanRule idx) := by
    have heq_f : (finsetOfMask m ∩ (cleanRule idx).qFinset).filter
        (fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) =
        (cleanRule idx).qFinset ∩ ((finsetOfMask m).filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) := by
      ext v; simp; tauto
    rw [heq_f]
    have he := h4 (vtx (cleanRule idx).q0) (vtx (cleanRule idx).q1) (vtx (cleanRule idx).q2)
      (vtx (cleanRule idx).q3) ((finsetOfMask m).filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad)
      hq01 hq02 hq03 hq12 hq13 hq23
    have hrw2 : ∀ q : Fin 16, (vtx q ∈ (finsetOfMask m).filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) ↔
        (bitOf m q.val && vtxBitMatches q (cleanRule idx).tAxis (cleanRule idx).tBad) = true := fun q ↦ by
      rw [Finset.mem_filter, hrw, vtxBitMatches_eq, Bool.and_eq_true, decide_eq_true_eq]
    simp only [hrw2] at he
    simpa [CleanRule.qFinset, qBadCount4] using he
  have hsdiff_card : ((finsetOfMask m \ (cleanRule idx).qFinset).filter
      fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad).card =
      axisCount m (cleanRule idx).tAxis (cleanRule idx).tBad - qBadCount4 m (cleanRule idx) := by
    rw [axisCount_eq_card m hm_lt, ← hqbad_eq]
    set A := (finsetOfMask m).filter fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad
    have hdisj : Disjoint ((finsetOfMask m \ (cleanRule idx).qFinset).filter
        fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad)
        ((finsetOfMask m ∩ (cleanRule idx).qFinset).filter
        fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2; simp at hv1 hv2; exact hv1.1.2 hv2.1.2
    have hunion : ((finsetOfMask m \ (cleanRule idx).qFinset).filter
        fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) ∪
        ((finsetOfMask m ∩ (cleanRule idx).qFinset).filter
        fun v ↦ v (cleanRule idx).tAxis = (cleanRule idx).tBad) = A := by
      ext v; simp [A]; tauto
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hadd
    omega
  exact stage0_zero hr hFma hdef idx (by omega) (by omega)

private theorem checkUnitStep_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (trie : MaskTrie)
    (htrie : ∀ m : ℕ, m < 65536 → MaskTrie.get 16 trie m = true → F.coeff (sqExp (finsetOfMask m)) = 0)
    (step : ℕ) (hok : checkUnitStep trie step = true) :
    (step / 512) < 65536 ∧ F.coeff (sqExp (finsetOfMask (step / 512))) = 0 := by
  classical
  unfold checkUnitStep at hok
  dsimp only at hok
  split_ifs at hok with hri hcond
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨hm_lt, ⟨q, hqmem, hqv⟩⟩, hmv⟩ := hcond
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨htrig, hall⟩ := hok
  set m := step / 512
  let idx : Fin 24 := ⟨(step / 16) % 32, hri⟩
  set R := cleanRule idx
  set v : Fin 16 := q
  have hv_val : v.val = step % 16 := hqv
  have hmv_tb : m.testBit v.val = true := by
    rw [← bitOf_eq_testBit m v.val v.isLt, hv_val]; exact hmv
  set Tmask := m - pow2Fast v.val
  have hTmask_eq_and : Tmask = m &&& (65535 - (1 <<< v.val)) := by
    have hv_lt : (1 <<< v.val) < 65536 := by
      have : v.val < 16 := v.isLt; rw [Nat.shiftLeft_eq, one_mul]
      calc 2 ^ v.val < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) this
        _ = 65536 := by norm_num
    set A := m &&& (65535 - (1 <<< v.val))
    have h65535 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
    have hA_bit : A.testBit v.val = false := by
      rw [Nat.testBit_and, h65535, testBit_pow2_sub_one_sub 16 _ _ hv_lt v.isLt, Nat.testBit_shiftLeft]
      simp
    have hA_or : A ||| (1 <<< v.val) = m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_and]
      by_cases hi : i < 16
      · rw [h65535, testBit_pow2_sub_one_sub 16 _ _ hv_lt hi, Nat.testBit_shiftLeft]
        by_cases hvi : v.val = i
        · subst hvi; simp [hmv_tb]
        · have hfalse : (v.val ≤ i && (1 : ℕ).testBit (i - v.val)) = false := by
            by_cases hle : v.val ≤ i
            · cases hsub : i - v.val with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ]
            · simp [hle]
          simp [hfalse]
      · have h1 : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega))
        have h2 : (1 <<< v.val).testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt (by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega))
        simp [h1, h2]
    have hsum : A + 2 ^ v.val = m := by rw [add_pow2_eq_or A v.val hA_bit, hA_or]
    rw [show Tmask = m - pow2Fast v.val from rfl, pow2Fast_eq v.val v.isLt]
    omega
  have hT_lt : Tmask < 65536 := by
    rw [hTmask_eq_and]; exact (Nat.and_le_left).trans_lt hm_lt
  have hv_lt : (1 <<< v.val) < 65536 := by
    have : v.val < 16 := v.isLt; rw [Nat.shiftLeft_eq, one_mul]
    calc 2 ^ v.val < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) this
      _ = 65536 := by norm_num
  have hT_eq : finsetOfMask Tmask = (finsetOfMask m).erase (vtx v) := by
    rw [hTmask_eq_and]
    have h65535 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
    ext u
    rw [mem_finsetOfMask, Finset.mem_erase, mem_finsetOfMask, Nat.testBit_and,
      h65535, testBit_pow2_sub_one_sub 16 _ _ hv_lt (vtxBit u).isLt]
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
    rw [hbit]
    by_cases huv : u = vtx v <;> cases m.testBit (vtxBit u).val <;> simp [huv]
  have hv_in_m : vtx v ∈ finsetOfMask m := by
    rw [mem_finsetOfMask, vtxBit_vtx]; exact hmv_tb
  have hv_in_Q : vtx v ∈ R.qFinset := by
    simp only [CleanRule.qList, List.mem_cons, List.not_mem_nil, or_false] at hqmem
    simp only [CleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hqmem with rfl | rfl | rfl | rfl <;> tauto
  obtain ⟨w, hw_ne, hrel⟩ := cleanRule_relation hr hFma hdef idx
  have htr := trigMaskOk_sound Tmask hT_lt R.tAxis R.tBad (by simpa [Tmask, hv_val] using htrig)
  have hsum0 := hrel (finsetOfMask Tmask) htr
  rw [Finset.sum_eq_single (vtx v)] at hsum0
  · rw [hT_eq, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hv_in_m] at hsum0
    exact ⟨hm_lt, (mul_eq_zero.mp hsum0).resolve_left (hw_ne (vtx v) hv_in_Q)⟩
  · intro u hu huv
    have hu_qlist : vtxBit u ∈ R.qList := by
      simp only [CleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [CleanRule.qList, List.mem_cons, List.not_mem_nil, or_false]
      rcases hu with rfl | rfl | rfl | rfl <;> rw [vtxBit_vtx] <;> tauto
    have hu_ok := hall (vtxBit u) hu_qlist
    by_cases huT : u ∈ finsetOfMask Tmask
    · rw [ite_eq_left huT]
    · rw [ite_eq_right huT]
      have hne_val : (vtxBit u).val ≠ step % 16 := fun heq ↦ huv (by
        rw [← vtx_vtxBit u]; congr 1; exact Fin.ext (heq.trans hv_val.symm))
      have hT_false : Tmask.testBit (vtxBit u).val = false := by
        cases h : Tmask.testBit (vtxBit u).val
        · rfl
        · exact absurd ((mem_finsetOfMask Tmask u).mpr h) huT
      have hT_bitOf_false : bitOf Tmask (vtxBit u).val = false := by
        rw [bitOf_eq_testBit _ _ (vtxBit u).isLt]; exact hT_false
      have hadd_eq_or : Tmask + pow2Fast (vtxBit u).val = Tmask ||| (1 <<< (vtxBit u).val) := by
        rw [pow2Fast_eq _ (vtxBit u).isLt]
        exact add_pow2_eq_or Tmask (vtxBit u).val hT_false
      have hdead : isStage0Mask (Tmask ||| (1 <<< (vtxBit u).val)) = true ∨
          MaskTrie.get 16 trie (Tmask ||| (1 <<< (vtxBit u).val)) = true := by
        rw [← hadd_eq_or]
        rw [← hv_val] at hu_ok
        have hne_v : (vtxBit u).val ≠ v.val := by rwa [hv_val]
        rcases hu_ok with (h1 | h2) | (h3 | h4)
        · exact absurd h1 hne_v
        · exact absurd h2 (by rw [show m - pow2Fast v.val = Tmask from rfl, hT_bitOf_false]; decide)
        · exact Or.inl h3
        · exact Or.inr h4
      have hins_eq : finsetOfMask (Tmask ||| (1 <<< (vtxBit u).val)) = insert u (finsetOfMask Tmask) := by
        ext x
        rw [mem_finsetOfMask, Finset.mem_insert, mem_finsetOfMask, Nat.testBit_or]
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
        rw [hbit]
        by_cases hx : x = u <;> cases Tmask.testBit (vtxBit x).val <;> simp [hx]
      have hm'_lt : (Tmask ||| (1 <<< (vtxBit u).val)) < 65536 := by
        have hu_lt : (1 <<< (vtxBit u).val) < 2 ^ 16 := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) (vtxBit u).isLt
        exact Nat.or_lt_two_pow (n := 16) (by omega) hu_lt
      have hcoeff0 : F.coeff (sqExp (insert u (finsetOfMask Tmask))) = 0 := by
        rw [← hins_eq]
        rcases hdead with hs0 | htr'
        · exact isStage0Mask_sound hr hFma hdef _ hm'_lt hs0
        · exact htrie _ hm'_lt htr'
      rw [hcoeff0, mul_zero]
  · intro h; exact absurd hv_in_Q h

private theorem runUnitSteps_sound {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    ∀ (steps : List ℕ) (t0 t1 : MaskTrie),
      (∀ m : ℕ, m < 65536 → MaskTrie.get 16 t0 m = true → F.coeff (sqExp (finsetOfMask m)) = 0) →
      runUnitSteps t0 steps = some t1 →
      ∀ m : ℕ, m < 65536 → MaskTrie.get 16 t1 m = true → F.coeff (sqExp (finsetOfMask m)) = 0
  | [], t0, t1, ht0, heq => by
    simp only [runUnitSteps, Option.some.injEq] at heq
    subst heq; exact ht0
  | s :: rest, t0, t1, ht0, heq => by
    unfold runUnitSteps at heq
    split_ifs at heq with hchk
    have ⟨hs_lt, hs0⟩ := checkUnitStep_sound hr hFma hdef t0 ht0 s hchk
    refine runUnitSteps_sound hr hFma hdef rest (MaskTrie.set 16 t0 (s / 512)) t1 ?_ heq
    intro m hm hget
    rw [MaskTrie.get_set_iff] at hget
    rcases hget with hmod | hold
    · have hmeq : s / 512 = m := by
        have h1 : (s / 512) % 2 ^ 16 = s / 512 := Nat.mod_eq_of_lt (by omega)
        have h2 : m % 2 ^ 16 = m := Nat.mod_eq_of_lt (by omega)
        omega
      rwa [← hmeq]
    · exact ht0 m hm hold

private theorem allMasksOfCardOk_sound (check : ℕ → Bool) :
    ∀ (fuel rem bit acc : ℕ),
      fuel + bit = 16 →
      (∀ i, bit ≤ i → acc.testBit i = false) →
      allMasksOfCardOk fuel rem bit acc check = true →
      ∀ m : ℕ, m < 65536 →
        (∀ i, i < bit → m.testBit i = acc.testBit i) →
        ((Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card = rem) →
        check m = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem bit acc h16 hacc hok m hm hagree hcard
    have hbit16 : bit = 16 := by omega
    subst hbit16
    have hrem0 : rem = 0 := by
      rw [← hcard]; apply Finset.card_eq_zero.mpr; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := u.isLt; omega
    subst hrem0
    simp only [allMasksOfCardOk, beq_self_eq_true, ite_true] at hok
    have hmeq : m = acc := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 16
      · exact hagree i hi
      · have h2le : 65536 ≤ 2 ^ i := by
          rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm h2le)
        rw [hm0, hacc i (by omega)]
    rwa [hmeq]
  | succ fuel ih =>
    intro rem bit acc h16 hacc hok m hm hagree hcard
    unfold allMasksOfCardOk at hok
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp only [beq_self_eq_true, ite_true] at hok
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
              have hpos : 0 < (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card :=
                Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            rw [hm0, hacc i (by omega)]
          · have h2le : 65536 ≤ 2 ^ i := by
              rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm h2le)
            rw [hm0, hacc i (by omega)]
      rwa [hmeq]
    · have hbit_lt : bit < 16 := by omega
      have hrem_b : (rem == 0) = false := beq_false_of_ne hrem0
      have hrem_le : rem ≤ fuel + 1 := by
        have hsub : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true) ⊆
            (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val) := by
          intro u hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
        have hcard_le := Finset.card_le_card hsub
        have hge : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val).card = 16 - bit := by
          have hbij : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val).card = (Finset.Ico bit 16).card := by
            refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.mem_Ico.mpr ⟨hu, u.isLt⟩
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro k hk
              have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
              exact ⟨⟨k, hk2⟩, by simp [hk1], rfl⟩
          rw [hbij, Nat.card_Ico]
        omega
      have hnot_lt : ¬ (fuel + 1 < rem) := by omega
      simp only [hrem_b, Bool.false_eq_true, ite_false, hnot_lt, Bool.and_eq_true] at hok
      let ub : Fin 16 := ⟨bit, hbit_lt⟩
      have hsplit_card :
          (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true).card =
          (if m.testBit bit = true then 1 else 0) +
          (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true).card := by
        have hunion : (Finset.univ.filter fun u : Fin 16 ↦ bit ≤ u.val ∧ m.testBit u.val = true) =
            (if m.testBit bit = true then {ub} else ∅) ∪
            (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hmb
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hge, hmu⟩
              rcases Nat.eq_or_lt_of_le hge with heq | hgt
              · left; exact Fin.ext heq.symm
              · right; exact ⟨by omega, hmu⟩
            · rintro (rfl | ⟨hgt, hmu⟩)
              · exact ⟨le_rfl, hmb⟩
              · exact ⟨by omega, hmu⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hge, hmu⟩
              rcases Nat.eq_or_lt_of_le hge with heq | hgt
              · exfalso; rw [← heq] at hmu; exact hmb hmu
              · exact ⟨by omega, hmu⟩
            · rintro ⟨hgt, hmu⟩; exact ⟨by omega, hmu⟩
        have hdisj : Disjoint (if m.testBit bit = true then ({ub} : Finset (Fin 16)) else ∅)
            (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left]; simp [ub]
          · exact Finset.disjoint_empty_left _
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      cases hmb : m.testBit bit
      · have hcard_next : (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true).card = rem := by
          rw [hmb] at hsplit_card
          simp only [Bool.false_eq_true, ite_false, zero_add] at hsplit_card
          omega
        refine ih rem (bit + 1) acc (by omega) (fun i hi ↦ hacc i (by omega)) hok.2 m hm ?_ hcard_next
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
        · exact hagree i hlt'
        · rw [heq, hmb, hacc bit le_rfl]
      · have hcard_next : (Finset.univ.filter fun u : Fin 16 ↦ bit + 1 ≤ u.val ∧ m.testBit u.val = true).card = rem - 1 := by
          rw [hmb] at hsplit_card
          simp only [ite_true] at hsplit_card
          omega
        have hadd_or : acc + pow2Fast bit = acc ||| (1 <<< bit) := by
          rw [pow2Fast_eq bit hbit_lt]
          exact add_pow2_eq_or acc bit (hacc bit le_rfl)
        rw [hadd_or] at hok
        refine ih (rem - 1) (bit + 1) (acc ||| (1 <<< bit)) (by omega) ?_ hok.1 m hm ?_ hcard_next
        · intro i hi
          rw [Nat.testBit_or, hacc i (by omega), Bool.false_or, Nat.testBit_shiftLeft]
          have hle' : bit ≤ i := by omega
          have hpos : i - bit ≠ 0 := by omega
          cases hsub : i - bit with
          | zero => exact absurd hsub hpos
          | succ k => simp [hle', Nat.testBit_succ]
        · intro i hi
          rw [Nat.testBit_or]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
          · rw [hagree i hlt', Nat.testBit_shiftLeft]
            have hnot : ¬ (bit ≤ i) := by omega
            simp [hnot]
          · rw [heq, hmb, Nat.testBit_shiftLeft]; simp

private theorem maskOf_lt_65536 (S : Finset (Vertex 4)) : maskOf S < 65536 := by
  classical
  have hm : maskOf S = ∑ x ∈ S.image vtxBit, 1 <<< x.val := by
    unfold maskOf
    rw [Finset.sum_image (fun a _ b _ h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]
  rw [hm]
  have hle : ∑ x ∈ S.image vtxBit, 1 <<< x.val ≤ ∑ x : Fin 16, 1 <<< x.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have htot : ∑ x : Fin 16, 1 <<< x.val = 65535 := by decide +kernel
  omega

private theorem card_filter_maskOf (S : Finset (Vertex 4)) :
    (Finset.univ.filter fun u : Fin 16 ↦ 0 ≤ u.val ∧ (maskOf S).testBit u.val = true).card = S.card := by
  classical
  have hbij : (Finset.univ.filter fun u : Fin 16 ↦ 0 ≤ u.val ∧ (maskOf S).testBit u.val = true) =
      S.image vtxBit := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and, Finset.mem_image]
    have h1 : (maskOf S).testBit u.val = true ↔ vtx u ∈ finsetOfMask (maskOf S) := by
      rw [mem_finsetOfMask, vtxBit_vtx]
    rw [h1, finsetOfMask_maskOf]
    constructor
    · intro h; exact ⟨vtx u, h, vtxBit_vtx u⟩
    · rintro ⟨v, hv, rfl⟩; rwa [vtx_vtxBit]
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]

private theorem torus_eq_zero_of_verifyDegUnit {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (d : ℕ) (steps : List ℕ) (hok : verifyDegUnit d steps = true)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  classical
  have hFma : ∀ v, F.degreeOf v ≤ 1 := by
    rw [← hF]; exact fun v ↦ degreeOf_homogSqPart_le_one d F v
  unfold verifyDegUnit at hok
  cases hrun : runUnitSteps .empty steps with
  | none => rw [hrun] at hok; simp at hok
  | some trie =>
    rw [hrun] at hok
    have htrie := runUnitSteps_sound hr hFma hdef steps .empty trie
      (fun _ _ h ↦ by simp [MaskTrie.get_empty] at h) hrun
    rw [← hF]; unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hchk := allMasksOfCardOk_sound (fun m ↦ isStage0Mask m || MaskTrie.get 16 trie m)
      16 d 0 0 (by omega) (fun _ _ ↦ by simp) hok (maskOf S) (maskOf_lt_65536 S)
      (fun _ hi ↦ by omega) (by rw [card_filter_maskOf, hcard])
    rw [Bool.or_eq_true] at hchk
    have hc0 : F.coeff (sqExp S) = 0 := by
      rw [← finsetOfMask_maskOf S]
      rcases hchk with hs0 | htr
      · exact isStage0Mask_sound hr hFma hdef _ (maskOf_lt_65536 S) hs0
      · exact htrie _ (maskOf_lt_65536 S) htr
    rw [hc0, map_zero, zero_mul]

/-- Pure-kernel triangle lemma for `d = 5` on Rule 0 (`Q = {0, 1, 2, 3}`, `U = {5, 8, 15}`). -/
private theorem d5_triangle_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (h03 : F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 3)))) = 0)
    (h13 : F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 3)))) = 0)
    (h23 : F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 2) ||| (1 <<< 3)))) = 0) :
    F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 1)))) = 0 ∧
    F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 2)))) = 0 ∧
    F.coeff (sqExp (finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 2)))) = 0 := by
  classical
  obtain ⟨w, hw_ne, hrel⟩ := cleanRule_relation hr hFma hdef 0
  set U := finsetOfMask ((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15))
  have hQ0 : (cleanRule 0).qFinset = {vtx 0, vtx 1, vtx 2, vtx 3} := rfl
  have hne : ∀ (a b : Fin 16), a ≠ b → vtx a ≠ vtx b := fun a b h ↦ vtx_injective.ne h
  have hU_eq : U = {vtx 5, vtx 8, vtx 15} := by
    ext v; rw [mem_finsetOfMask]
    rw [← vtx_vtxBit v]; generalize vtxBit v = x; revert x; decide +kernel
  have hmask_pair : ∀ (a b : Fin 16),
      finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< a.val) ||| (1 <<< b.val)) =
      insert (vtx a) (insert (vtx b) U) := by
    intro a b; ext v; rw [mem_finsetOfMask, hU_eq]
    rw [← vtx_vtxBit v]; generalize vtxBit v = x; revert a b x; decide +kernel
  rw [show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 3)) =
        insert (vtx 0) (insert (vtx 3) U) from hmask_pair 0 3] at h03
  rw [show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 3)) =
        insert (vtx 1) (insert (vtx 3) U) from hmask_pair 1 3] at h13
  rw [show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 2) ||| (1 <<< 3)) =
        insert (vtx 2) (insert (vtx 3) U) from hmask_pair 2 3] at h23
  rw [show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 1)) =
        insert (vtx 0) (insert (vtx 1) U) from hmask_pair 0 1,
      show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 2)) =
        insert (vtx 1) (insert (vtx 2) U) from hmask_pair 1 2,
      show finsetOfMask (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 2)) =
        insert (vtx 0) (insert (vtx 2) U) from hmask_pair 0 2]
  have htrig : ∀ a : Fin 16,
      2 ≤ ((insert (vtx a) U).filter fun v ↦ v (cleanRule 0).tAxis = (cleanRule 0).tBad).card := by
    intro a
    have hsub : ({vtx 5, vtx 15} : Finset (Vertex 4)) ⊆
        (insert (vtx a) U).filter fun v ↦ v (cleanRule 0).tAxis = (cleanRule 0).tBad := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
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
    hmemU 3 (by decide), or_false, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
    hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 2 0 (by decide),
    hne 2 1 (by decide), hne 2 3 (by decide), hne 3 0 (by decide), hne 3 1 (by decide),
    hne 3 2 (by decide), ite_true, ite_false, zero_add, add_zero] at heq0 heq1 heq2
  have hcomm : ∀ (a b : Vertex 4), insert a (insert b U) = insert b (insert a U) := fun a b ↦ by
    ext x; simp; tauto
  rw [hcomm (vtx 1) (vtx 0), hcomm (vtx 2) (vtx 0), hcomm (vtx 3) (vtx 0), h03, mul_zero, add_zero] at heq0
  rw [hcomm (vtx 2) (vtx 1), hcomm (vtx 3) (vtx 1), h13, mul_zero, add_zero] at heq1
  rw [hcomm (vtx 3) (vtx 2), h23, mul_zero, add_zero] at heq2
  have hw0 : w (vtx 0) ≠ 0 := hw_ne _ (by simp [hQ0])
  have hw1 : w (vtx 1) ≠ 0 := hw_ne _ (by simp [hQ0])
  have hw2 : w (vtx 2) ≠ 0 := hw_ne _ (by simp [hQ0])
  have h01_2 : (2 : K) * w (vtx 0) * w (vtx 1) * F.coeff (sqExp (insert (vtx 0) (insert (vtx 1) U))) = 0 := by
    linear_combination w (vtx 0) * heq0 + w (vtx 1) * heq1 - w (vtx 2) * heq2
  have h01 : F.coeff (sqExp (insert (vtx 0) (insert (vtx 1) U))) = 0 :=
    (mul_eq_zero.mp h01_2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hw0) hw1)
  rw [h01, mul_zero, zero_add] at heq0 heq1
  have h02 : F.coeff (sqExp (insert (vtx 0) (insert (vtx 2) U))) = 0 :=
    (mul_eq_zero.mp heq0).resolve_left hw2
  have h12 : F.coeff (sqExp (insert (vtx 1) (insert (vtx 2) U))) = 0 :=
    (mul_eq_zero.mp heq1).resolve_left hw2
  exact ⟨h01, h12, h02⟩

private theorem torus_d5_eq_zero_of_verify {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hok : verifyDeg5 = true)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 5 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  classical
  have hFma : ∀ v, F.degreeOf v ≤ 1 := by
    rw [← hF]; exact fun v ↦ degreeOf_homogSqPart_le_one 5 F v
  unfold verifyDeg5 at hok
  cases hrun1 : runUnitSteps .empty stepsD5Pre with
  | none => rw [hrun1] at hok; simp at hok
  | some t1 =>
    rw [hrun1] at hok
    dsimp only at hok
    let U := 33056
    have ht1 := runUnitSteps_sound hr hFma hdef stepsD5Pre .empty t1
      (fun _ _ h ↦ by simp [MaskTrie.get_empty] at h) hrun1
    split_ifs at hok with htri_not
    have htri : ((isStage0Mask (U + 1 + 8) || MaskTrie.get 16 t1 (U + 1 + 8)) &&
        (isStage0Mask (U + 2 + 8) || MaskTrie.get 16 t1 (U + 2 + 8)) &&
        (isStage0Mask (U + 4 + 8) || MaskTrie.get 16 t1 (U + 4 + 8))) = true := by
      cases hval : ((isStage0Mask (U + 1 + 8) || MaskTrie.get 16 t1 (U + 1 + 8)) &&
        (isStage0Mask (U + 2 + 8) || MaskTrie.get 16 t1 (U + 2 + 8)) &&
        (isStage0Mask (U + 4 + 8) || MaskTrie.get 16 t1 (U + 4 + 8)))
      · exfalso; simp [U, hval] at htri_not
      · rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true] at htri
    have hdead1 : ∀ m : ℕ, m < 65536 →
        (isStage0Mask m = true ∨ MaskTrie.get 16 t1 m = true) →
        F.coeff (sqExp (finsetOfMask m)) = 0 := fun m hm h ↦
      h.elim (isStage0Mask_sound hr hFma hdef m hm) (ht1 m hm)
    have ⟨h01, h12, h02⟩ := d5_triangle_zero hr hFma hdef
      ((congrArg finsetOfMask (by decide : 33056 + 1 + 8 = (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 3)))) ▸ hdead1 _ (by decide) htri.1.1)
      ((congrArg finsetOfMask (by decide : 33056 + 2 + 8 = (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 3)))) ▸ hdead1 _ (by decide) htri.1.2)
      ((congrArg finsetOfMask (by decide : 33056 + 4 + 8 = (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 2) ||| (1 <<< 3)))) ▸ hdead1 _ (by decide) htri.2)
    let t2 := MaskTrie.set 16 (MaskTrie.set 16 (MaskTrie.set 16 t1
      (U + 1 + 2))
      (U + 2 + 4))
      (U + 1 + 4)
    have ht2 : ∀ m : ℕ, m < 65536 → MaskTrie.get 16 t2 m = true → F.coeff (sqExp (finsetOfMask m)) = 0 := by
      intro m hm hget
      simp only [t2, MaskTrie.get_set_iff] at hget
      have hmod_m : m % 2 ^ 16 = m := Nat.mod_eq_of_lt (by omega)
      rcases hget with h1 | h2 | h3 | h4
      · have : m = U + 1 + 4 := by
          have : (U + 1 + 4) % 2 ^ 16 = U + 1 + 4 := by decide
          omega
        rw [this]
        exact (congrArg finsetOfMask (by decide : (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 2)) = 33056 + 1 + 4)) ▸ h02
      · have : m = U + 2 + 4 := by
          have : (U + 2 + 4) % 2 ^ 16 = U + 2 + 4 := by decide
          omega
        rw [this]
        exact (congrArg finsetOfMask (by decide : (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 1) ||| (1 <<< 2)) = 33056 + 2 + 4)) ▸ h12
      · have : m = U + 1 + 2 := by
          have : (U + 1 + 2) % 2 ^ 16 = U + 1 + 2 := by decide
          omega
        rw [this]
        exact (congrArg finsetOfMask (by decide : (((1 <<< 5) ||| (1 <<< 8) ||| (1 <<< 15)) ||| (1 <<< 0) ||| (1 <<< 1)) = 33056 + 1 + 2)) ▸ h01
      · exact ht1 m hm h4
    cases hrun2 : runUnitSteps t2 stepsD5Post with
    | none => rw [hrun2] at hok; simp at hok
    | some t3 =>
      rw [hrun2] at hok
      have ht3 := runUnitSteps_sound hr hFma hdef stepsD5Post t2 t3 ht2 hrun2
      rw [← hF]; unfold homogSqPart
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hcard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
      have hchk := allMasksOfCardOk_sound (fun m ↦ isStage0Mask m || MaskTrie.get 16 t3 m)
        16 5 0 0 (by omega) (fun _ _ ↦ by simp) hok (maskOf S) (maskOf_lt_65536 S)
        (fun _ hi ↦ by omega) (by rw [card_filter_maskOf, hcard])
      rw [Bool.or_eq_true] at hchk
      have hc0 : F.coeff (sqExp S) = 0 := by
        rw [← finsetOfMask_maskOf S]
        rcases hchk with hs0 | htr
        · exact isStage0Mask_sound hr hFma hdef _ (maskOf_lt_65536 S) hs0
        · exact ht3 _ (maskOf_lt_65536 S) htr
      rw [hc0, map_zero, zero_mul]

/-! ## 6. Pure-kernel verification for `d = 5, 6, 7, 8` and Master Theorem (`d ≥ 5`) -/

set_option maxRecDepth 200000 in
private theorem verify_d8_ok : verifyDegUnit 8 stepsD8 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verify_d7_ok : verifyDegUnit 7 stepsD7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verify_d6_ok : verifyDegUnit 6 stepsD6 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verify_d5_ok : verifyDeg5 = true := by decide +kernel

/-- **Master All-Torus High-Degree Injectivity Theorem (`d ≥ 5`, ALL `r ∈ (Kˣ)⁴`):**
Over EVERY field `K` of characteristic zero and EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0`
(including all 16 sign corners!), if `F : MvPolynomial (Vertex 4) K` is homogeneous squarefree
of degree `d ≥ 5` and `∀ e face, consecDefect r F e face = 0`, then `F = 0`. -/
theorem torus_high_deg_injective {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 5 ≤ d)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  by_cases h5 : d = 5
  · subst h5; exact torus_d5_eq_zero_of_verify hr verify_d5_ok hF hdef
  · by_cases h6 : d = 6
    · subst h6; exact torus_eq_zero_of_verifyDegUnit hr 6 stepsD6 verify_d6_ok hF hdef
    · by_cases h7 : d = 7
      · subst h7; exact torus_eq_zero_of_verifyDegUnit hr 7 stepsD7 verify_d7_ok hF hdef
      · by_cases h8 : d = 8
        · subst h8; exact torus_eq_zero_of_verifyDegUnit hr 8 stepsD8 verify_d8_ok hF hdef
        · exact torus_ge9_eq_zero hr (by omega) hF hdef

/-- **All-Torus High-Degree Vanishing for `Consistent5` Polynomials:**
For EVERY `r ∈ (Kˣ)⁴` and EVERY multiaffine `Consistent5` polynomial `P` with `P(0) = 0`,
`∇P(0) = segreGrad r`, and `homogSqPart 2 P = homogSqPart 3 P = homogSqPart 4 P = 0`,
we have `homogSqPart d P = 0` for ALL `d ≥ 5`, and hence `P` is purely linear (`P = ∑ v, g_v X_v`)! -/
theorem torus_eq_linear_of_low_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0)
    (h3 : homogSqPart 3 P = 0)
    (h4 : homogSqPart 4 P = 0) :
    P = ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v := by
  have hall : ∀ d : ℕ, 2 ≤ d → homogSqPart d P = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd2
      by_cases hd5 : 5 ≤ d
      · exact torus_high_deg_injective hr hd5 (homogSqPart_homogSqPart d P)
          (consecDefect_eq_zero_of_consistent5 (by omega) hP hc h0 hg (fun k hk1 hk2 ↦ ih k hk2 hk1))
      · have h234 : d = 2 ∨ d = 3 ∨ d = 4 := by omega
        rcases h234 with rfl | rfl | rfl
        · exact h2
        · exact h3
        · exact h4
  rw [← sum_homogSqPart_of_multiaffine hP]
  have h16 : Fintype.card (Vertex 4) = 16 := by decide
  rw [h16, Finset.sum_eq_single 1]
  · rw [homogSqPart_one_deg]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hg v]
  · intro d _ hne1
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rw [homogSqPart_zero_deg, h0, map_zero]
    · exact hall d (by omega)
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end IntegrableSystems.BHCC.ConstBgAllDeg
