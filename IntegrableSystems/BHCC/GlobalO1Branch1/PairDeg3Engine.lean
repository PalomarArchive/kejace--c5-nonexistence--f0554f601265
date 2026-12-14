module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg2Engine
public import IntegrableSystems.BHCC.AllDegConstBg.SignCornerE1

/-!
# Degree-3 Pair Engine, `e_3` Newton-Identity Kill, and `QSign` Edge-Section Obstruction (`PairDeg3Engine`)

Provides the complete degree-3 engine for Branch I (`allDegDisc P ≠ 0`):
1. **Triple Indexing (`tripleIdxSorted`, `tripleIdx3`) and Y-Coordinates (`yLo3`, `yPair3`):**
   O(1) arithmetic triple indexing matching `AllDegConstBg.TorusDeg3.tripleOf` on `0..559`,
   and Y-coordinates `yLo3 r Flo` (`0..559`) / `yPair3 r Flo Fup` (`0..1119`).
2. **Degree-3 Elementary Symmetric Polynomial `e3Segre r` & 2-Basis Newton-Identity Kill
   (`e3Segre_pair_kill`):**
   - Proves `3 * eval x (e3Segre r) = ∑_v (g_v * x_v)^3` on any face with `∑_v g_v x_v = 0`;
   - Evaluates `pairConsecDefect r (C cLo * e3Segre r) (C cUp * e3Segre r)` on the explicit
     2-basis vectors `e_7 ± e_11`, `e_7 ± e_18`, `e_11 ± e_23`, `e_14 ± e_25`, proving
     `cLo = cUp` EVERYWHERE on `(Kˣ)³` and `(p² - 1) * cUp = (q² - 1) * cUp = (s² - 1) * cUp = 0`!
3. **Degree-3 Y-Coordinate Row Builders & Master Chart Theorems:**
   - `D3LoInitSpec` (`cond1`, `cond2`) on 560 cols (`freeCols = [559]`): proves `Flo = C cLo * e3Segre r`
     (used on `D3_3D` and `D3_2D_R0` `(1,a,1,b)`!).
   - `D3PairInitSpec` (`loCond1`, `loCond2`, `upCond1`, `upCond2`, `polar`) on 1120 cols:
     - `pair_deg3_eq_zero_of_cert` (`freeCols = []`, used on residual 2D planes & 1D open lines!);
     - `pair_deg3_eq_zero_of_col559_cert` (`freeCols = [559]`, used on all 5 mixed sign corner orbits!).
4. **Universal `QSign` Edge-Section Obstruction (`edgeSectionMinorsZero_QSign`):**
   Proves `∀ (s : Fin 4 → Bool) (κ : K) (w : Vertex 3), EdgeSectionMinorsZero (QSign s κ) 0 w`
   directly from `QuadExt` factorization at `t = 0`, giving
   `not_e1Edge_mobiusLevel_QSign` for EVERY coordinate-wise Möbius transform `mobiusLevel a (QSign s κ)`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. O(1) Triple Indexing (`0..559`) and Degree-3 Y-Coordinates -/

section TripleIndexing

def _p_GlobalO1Branch1_PairDeg3Engine_binom3' (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6
def _p_GlobalO1Branch1_PairDeg3Engine_binom2' (n : ℕ) : ℕ := n * (n - 1) / 2

/-- O(1) lexicographic index in `0..559` of a strictly increasing triple `0 ≤ a < b < c < 16`. -/
def tripleIdxSorted (a b c : ℕ) : ℕ :=
  (560 - _p_GlobalO1Branch1_PairDeg3Engine_binom3' (16 - a)) + (_p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - a) - _p_GlobalO1Branch1_PairDeg3Engine_binom2' (16 - b)) + (c - b - 1)

/-- Sort 3 `Fin 16` values into ascending order. -/
def sort3 (a b c : Fin 16) : Fin 16 × Fin 16 × Fin 16 :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

theorem sort3_spec (a b c : Fin 16) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let t := sort3 a b c
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ({t.1, t.2.1, t.2.2} : Finset (Fin 16)) = {a, b, c} := by
  have hlt : ∀ x0 x1 x2 : Fin 16, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      (sort3 x0 x1 x2).1 < (sort3 x0 x1 x2).2.1 ∧ (sort3 x0 x1 x2).2.1 < (sort3 x0 x1 x2).2.2 := by
    decide +kernel
  have hmem : ∀ x0 x1 x2 z : Fin 16,
      (z = (sort3 x0 x1 x2).1 ∨ z = (sort3 x0 x1 x2).2.1 ∨ z = (sort3 x0 x1 x2).2.2) ↔
      (z = x0 ∨ z = x1 ∨ z = x2) := by
    decide +kernel
  refine ⟨(hlt a b c hab hac hbc).1, (hlt a b c hab hac hbc).2, ?_⟩
  ext z; simpa using hmem a b c z

/-- O(1) column index in `0..559` of an unordered triple of distinct elements in `Fin 16`. -/
def tripleIdx3 (a b c : Fin 16) : ℕ :=
  let t := sort3 a b c
  tripleIdxSorted t.1.val t.2.1.val t.2.2.val

/-- Antipodal vertex index `15 - v` on `Fin 16`. -/
def anti16 (v : Fin 16) : Fin 16 := vtxBit (anti4V (vtx v))

theorem anti16_invol (v : Fin 16) : anti16 (anti16 v) = v := by revert v; decide +kernel
theorem anti16_injective : Function.Injective anti16 := fun a b h ↦ by
  have := congrArg anti16 h; rwa [anti16_invol, anti16_invol] at this

private def checkAllTriplesIdx : Bool :=
  let rec go (idx : ℕ) : List (Fin 16 × Fin 16 × Fin 16) → Bool
    | [] => idx == 560
    | (a, b, c) :: rest =>
      decide (a < b) && decide (b < c) && (tripleIdxSorted a.val b.val c.val == idx) && go (idx + 1) rest
  go 0 allTriplesList

set_option maxRecDepth 200000 in
private theorem allTriplesIdx_ok : checkAllTriplesIdx = true := by decide +kernel

theorem tripleOf_idx (k : Fin 560) :
    tripleIdxSorted (tripleOf k).1.val (tripleOf k).2.1.val (tripleOf k).2.2.val = k.val := by
  have hgo : ∀ (ls : List (Fin 16 × Fin 16 × Fin 16)) (idx : ℕ), checkAllTriplesIdx.go idx ls = true →
      ∀ (j : ℕ) (hj : j < ls.length),
        tripleIdxSorted (ls[j]'hj).1.val (ls[j]'hj).2.1.val (ls[j]'hj).2.2.val = idx + j := by
    intro ls
    induction ls with
    | nil => intro _ _ j hj; simp at hj
    | cons t rest ih =>
      intro idx hok j hj
      simp only [checkAllTriplesIdx.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      cases j with
      | zero => simpa using hok.1.2
      | succ j' =>
        have h := ih (idx + 1) hok.2 j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have h := hgo allTriplesList 0 allTriplesIdx_ok k.val (by rw [allTriplesList_length]; exact k.isLt)
  simpa [tripleOf] using h

theorem tripleIdxSorted_lt_560 {a b c : Fin 16} (hab : a < b) (hbc : b < c) :
    tripleIdxSorted a.val b.val c.val < 560 := by
  have hall : ∀ a b c : Fin 16, a < b → b < c → tripleIdxSorted a.val b.val c.val < 560 := by decide +kernel
  exact hall a b c hab hbc

theorem tripleOf_tripleIdxSorted {a b c : Fin 16} (hab : a < b) (hbc : b < c) :
    tripleOf ⟨tripleIdxSorted a.val b.val c.val, tripleIdxSorted_lt_560 hab hbc⟩ = (a, b, c) := by
  have hinj : ∀ a1 b1 c1 a2 b2 c2 : Fin 16,
      a1 < b1 → b1 < c1 → a2 < b2 → b2 < c2 →
      tripleIdxSorted a1.val b1.val c1.val = tripleIdxSorted a2.val b2.val c2.val →
      (a1, b1, c1) = (a2, b2, c2) := by
    intro a1 b1 c1 a2 b2 c2 h1 h2 h3 h4 heq
    have hma : ∀ x y : Fin 16, x < y →
        560 - _p_GlobalO1Branch1_PairDeg3Engine_binom3' (16 - x.val) + _p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - x.val) ≤ 560 - _p_GlobalO1Branch1_PairDeg3Engine_binom3' (16 - y.val) := by decide +kernel
    have hlb : ∀ x y z : Fin 16, x < y → y < z →
        (_p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - x.val) - _p_GlobalO1Branch1_PairDeg3Engine_binom2' (16 - y.val)) + (z.val - y.val - 1) < _p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - x.val) := by decide +kernel
    have hmb : ∀ x y1 y2 z1 : Fin 16, x < y1 → y1 < y2 → y1 < z1 →
        (_p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - x.val) - _p_GlobalO1Branch1_PairDeg3Engine_binom2' (16 - y1.val)) + (z1.val - y1.val - 1) <
          _p_GlobalO1Branch1_PairDeg3Engine_binom2' (15 - x.val) - _p_GlobalO1Branch1_PairDeg3Engine_binom2' (16 - y2.val) := by decide +kernel
    have ha : a1 = a2 := by
      rcases lt_trichotomy a1 a2 with hlt | he | hgt
      · exfalso; have := hma a1 a2 hlt; have := hlb a1 b1 c1 h1 h2; unfold tripleIdxSorted at heq; omega
      · exact he
      · exfalso; have := hma a2 a1 hgt; have := hlb a2 b2 c2 h3 h4; unfold tripleIdxSorted at heq; omega
    subst ha
    have hb : b1 = b2 := by
      rcases lt_trichotomy b1 b2 with hlt | he | hgt
      · exfalso; have := hmb a1 b1 b2 c1 h1 hlt h2; unfold tripleIdxSorted at heq; omega
      · exact he
      · exfalso; have := hmb a1 b2 b1 c2 h3 hgt h4; unfold tripleIdxSorted at heq; omega
    subst hb
    have hc : c1 = c2 := Fin.ext (by unfold tripleIdxSorted at heq; have : b1.val < c1.val := h2; have : b1.val < c2.val := h4; omega)
    subst hc; rfl
  let k : Fin 560 := ⟨tripleIdxSorted a.val b.val c.val, tripleIdxSorted_lt_560 hab hbc⟩
  have hlt := tripleOf_lt k
  exact hinj _ _ _ a b c hlt.1 hlt.2 hab hbc (tripleOf_idx k)

/-- Y-coordinate vector `yLo3 r Flo : ℕ → K` (`0..559`). -/
noncomputable def yLo3 {K : Type*} [Field K] (r : Fin 4 → K)
    (Flo : MvPolynomial (Vertex 4) K) (k : ℕ) : K :=
  if h : k < 560 then
    let t := tripleOf ⟨k, h⟩
    (segreGrad r t.1 * segreGrad r t.2.1 * segreGrad r t.2.2)⁻¹ *
      Flo.coeff (sqExp ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4)))
  else 0

/-- Combined pair Y-coordinate vector `yPair3 r Flo Fup : ℕ → K` (`0..559 = Flo`, `560..1119 = Fup`). -/
noncomputable def yPair3 {K : Type*} [Field K] (r : Fin 4 → K)
    (Flo Fup : MvPolynomial (Vertex 4) K) (k : ℕ) : K :=
  if k < 560 then yLo3 r Flo k
  else if k < 1120 then yLo3 r Fup (k - 560)
  else 0

theorem tripleIdx3_lt_560 {a b c : Fin 16} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleIdx3 a b c < 560 :=
  tripleIdxSorted_lt_560 (sort3_spec a b c hab hac hbc).1 (sort3_spec a b c hab hac hbc).2.1

private theorem tripleOf_eq_of_set_eq {k1 k2 : Fin 560}
    (heq : ({(tripleOf k1).1, (tripleOf k1).2.1, (tripleOf k1).2.2} : Finset (Fin 16)) =
           {(tripleOf k2).1, (tripleOf k2).2.1, (tripleOf k2).2.2}) : k1 = k2 := by
  have h1 := tripleOf_lt k1; have h2 := tripleOf_lt k2
  have hm : ∀ z : Fin 16, (z = (tripleOf k1).1 ∨ z = (tripleOf k1).2.1 ∨ z = (tripleOf k1).2.2) ↔
      (z = (tripleOf k2).1 ∨ z = (tripleOf k2).2.1 ∨ z = (tripleOf k2).2.2) := fun z ↦ by
    have h := congrArg (z ∈ ·) heq; simpa using h.to_iff
  have h1a := (hm _).mp (Or.inl rfl); have h1b := (hm _).mp (Or.inr (Or.inl rfl))
  have h1c := (hm _).mp (Or.inr (Or.inr rfl)); have h2a := (hm _).mpr (Or.inl rfl)
  have h2c := (hm _).mpr (Or.inr (Or.inr rfl))
  have h11 : (tripleOf k1).1.val < (tripleOf k1).2.1.val := h1.1
  have h12 : (tripleOf k1).2.1.val < (tripleOf k1).2.2.val := h1.2
  have h21 : (tripleOf k2).1.val < (tripleOf k2).2.1.val := h2.1
  have h22 : (tripleOf k2).2.1.val < (tripleOf k2).2.2.val := h2.2
  have ha : (tripleOf k1).1 = (tripleOf k2).1 := Fin.ext (by
    rcases h1a with h | h | h <;> rcases h2a with g | g | g <;>
      (have := congrArg Fin.val h) <;> (have := congrArg Fin.val g) <;> omega)
  have hc : (tripleOf k1).2.2 = (tripleOf k2).2.2 := Fin.ext (by
    rcases h1c with h | h | h <;> rcases h2c with g | g | g <;>
      (have := congrArg Fin.val h) <;> (have := congrArg Fin.val g) <;> omega)
  have hb : (tripleOf k1).2.1 = (tripleOf k2).2.1 := Fin.ext (by
    have ha' := congrArg Fin.val ha; have hc' := congrArg Fin.val hc
    rcases h1b with h | h | h <;> (have := congrArg Fin.val h) <;> omega)
  exact tripleOf_injective (Prod.ext ha (Prod.ext hb hc))

theorem yLo3_tripleIdx3 {K : Type*} [Field K] {r : Fin 4 → K}
    (Flo : MvPolynomial (Vertex 4) K) {a b c : Fin 16}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    yLo3 r Flo (tripleIdx3 a b c) =
      (segreGrad r a * segreGrad r b * segreGrad r c)⁻¹ *
        Flo.coeff (sqExp ({vtx a, vtx b, vtx c} : Finset (Vertex 4))) := by
  obtain ⟨h1, h2, hset⟩ := sort3_spec a b c hab hac hbc
  set t := sort3 a b c
  have hlt : tripleIdx3 a b c < 560 := tripleIdxSorted_lt_560 h1 h2
  unfold yLo3; rw [dite_eq_left hlt]; dsimp only
  have ht : tripleOf ⟨tripleIdx3 a b c, hlt⟩ = t := tripleOf_tripleIdxSorted h1 h2
  rw [ht]
  have hfin : ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4)) = {vtx a, vtx b, vtx c} := by
    have := congrArg (Finset.image vtx) hset
    simpa [Finset.image_insert, Finset.image_singleton] using this
  have hprod : segreGrad r t.1 * segreGrad r t.2.1 * segreGrad r t.2.2 =
      segreGrad r a * segreGrad r b * segreGrad r c := by
    have hp := congrArg (fun S : Finset (Fin 16) ↦ ∏ x ∈ S, segreGrad r x) hset
    rw [Finset.prod_insert (by simp [ne_of_lt h1, ne_of_lt (lt_trans h1 h2)]), Finset.prod_pair (ne_of_lt h2),
        Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc] at hp
    linear_combination hp
  rw [hfin, hprod]

theorem homogSqPart_three_eq_zero_of_yLo3 {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo : MvPolynomial (Vertex 4) K} (hLo : homogSqPart 3 Flo = Flo)
    (hy : ∀ k < 560, yLo3 r Flo k = 0) : Flo = 0 := by
  rw [← hLo, homogSqPart_three_eq_sum_triples]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := hy k.val k.isLt
  unfold yLo3 at hk; rw [dite_eq_left k.isLt] at hk
  have hne : (segreGrad r (tripleOf k).1 * segreGrad r (tripleOf k).2.1 * segreGrad r (tripleOf k).2.2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr _) (pSegreGrad_ne_zero hr _)) (pSegreGrad_ne_zero hr _))
  have hc0 : cubicCoeffs Flo k = 0 := (mul_eq_zero.mp hk).resolve_left hne
  rw [hc0, map_zero, zero_mul]

end TripleIndexing

/-! ## 2. Segre Cubic `e3Segre r` and the 2-Basis Newton-Identity Kill (`e3Segre_pair_kill`) -/

section E3SegreKill

/-- Weighted elementary symmetric cubic `e3Segre r = ∑_{|S|=3} (∏_{v ∈ S} g_v) ∏_{v ∈ S} X_v`. -/
noncomputable def e3Segre {K : Type*} [CommRing K] (r : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
    C (∏ v ∈ S, segreGrad r (vtxBit v)) * ∏ v ∈ S, X v

theorem coeff_e3Segre_sqExp {K : Type*} [CommRing K] (r : Fin 4 → K) (S : Finset (Vertex 4)) :
    (e3Segre r).coeff (sqExp S) = if S.card = 3 then ∏ v ∈ S, segreGrad r (vtxBit v) else 0 := by
  classical
  unfold e3Segre; rw [coeff_sum]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
      (C (∏ v ∈ T, segreGrad r (vtxBit v)) * ∏ v ∈ T, X v).coeff (sqExp S) =
        if T = S then ∏ v ∈ S, segreGrad r (vtxBit v) else 0 := by
    intro T _
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
    by_cases h : T = S
    · subst h; simp
    · rw [ite_eq_right (fun heq ↦ h (sqExp_injective heq)), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases h3 : S.card = 3
  · rw [ite_eq_left h3, Finset.sum_eq_single S]
    · simp
    · intro T _ hne; exact ite_eq_right hne
    · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩) hnot
  · rw [ite_eq_right h3]
    refine Finset.sum_eq_zero fun T hT ↦ ite_eq_right (fun h : T = S ↦ h3 (by rw [← h]; exact (Finset.mem_powersetCard.mp hT).2))

theorem homogSqPart_three_e3Segre {K : Type*} [CommRing K] (r : Fin 4 → K) :
    homogSqPart 3 (e3Segre r) = e3Segre r := by
  unfold homogSqPart
  conv_rhs => unfold e3Segre
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [coeff_e3Segre_sqExp, ite_eq_left (Finset.mem_powersetCard.mp hS).2]

theorem yLo3_sub_e3Segre {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (Flo : MvPolynomial (Vertex 4) K) (c0 : K) {k : ℕ} (hk : k < 560) :
    yLo3 r (Flo - C c0 * e3Segre r) k = yLo3 r Flo k - c0 := by
  unfold yLo3; rw [dite_eq_left hk, dite_eq_left hk]; dsimp only
  set t := tripleOf ⟨k, hk⟩
  have hlt := tripleOf_lt ⟨k, hk⟩
  have h12 : vtx t.1 ≠ vtx t.2.1 := vtx_injective.ne (ne_of_lt hlt.1)
  have h13 : vtx t.1 ≠ vtx t.2.2 := vtx_injective.ne (ne_of_lt (lt_trans hlt.1 hlt.2))
  have h23 : vtx t.2.1 ≠ vtx t.2.2 := vtx_injective.ne (ne_of_lt hlt.2)
  have hc3 : ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [coeff_sub, coeff_C_mul, coeff_e3Segre_sqExp, ite_eq_left hc3,
    Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, vtxBit_vtx, vtxBit_vtx, vtxBit_vtx]
  have hg1 := pSegreGrad_ne_zero hr t.1
  have hg2 := pSegreGrad_ne_zero hr t.2.1
  have hg3 := pSegreGrad_ne_zero hr t.2.2
  field_simp

/-- Newton's cubic identity on 16 variables: whenever `∑_v a_v = 0`, `3 * e_3(a) = ∑_v a_v^3`! -/
theorem three_mul_eval_e3Segre_eq_sum_cube {K : Type*} [CommRing K]
    (r : Fin 4 → K) (x : Vertex 4 → K)
    (hsum0 : ∑ v : Fin 16, segreGrad r v * x (vtx v) = 0) :
    3 * eval x (e3Segre r) = ∑ v : Fin 16, (segreGrad r v * x (vtx v)) ^ 3 := by
  classical
  let a : Fin 16 → K := fun v ↦ segreGrad r v * x (vtx v)
  have he3 : eval x (e3Segre r) = ∑ k : Fin 560, a (tripleOf k).1 * a (tripleOf k).2.1 * a (tripleOf k).2.2 := by
    rw [← homogSqPart_three_e3Segre, homogSqPart_three_eq_sum_triples]
    simp only [map_sum, map_mul, eval_C, eval_X, cubicCoeffs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt := tripleOf_lt k
    have h12 : vtx (tripleOf k).1 ≠ vtx (tripleOf k).2.1 := vtx_injective.ne (ne_of_lt hlt.1)
    have h13 : vtx (tripleOf k).1 ≠ vtx (tripleOf k).2.2 := vtx_injective.ne (ne_of_lt (lt_trans hlt.1 hlt.2))
    have h23 : vtx (tripleOf k).2.1 ≠ vtx (tripleOf k).2.2 := vtx_injective.ne (ne_of_lt hlt.2)
    have hc3 : ({vtx (tripleOf k).1, vtx (tripleOf k).2.1, vtx (tripleOf k).2.2} : Finset (Vertex 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    rw [coeff_e3Segre_sqExp, ite_eq_left hc3, Finset.prod_insert (by simp [h12, h13]),
      Finset.prod_pair h23, vtxBit_vtx, vtxBit_vtx, vtxBit_vtx]
    simp only [a]; ring
  -- Standard Newton identity on any `Finset (Fin 16)`:
  -- `∑_{v ∈ S} a_v^3 - 3 * ∑_{T ⊆ S, |T|=3} ∏_{v ∈ T} a_v = (∑_{v ∈ S} a_v)^3 - 3*(∑_{v ∈ S} a_v)*(∑_{P ⊆ S, |P|=2} ∏_{v ∈ P} a_v)`!
  have hnewton : ∀ S : Finset (Fin 16),
      (∑ v ∈ S, a v ^ 3) - 3 * (∑ T ∈ S.powersetCard 3, ∏ v ∈ T, a v) =
      (∑ v ∈ S, a v) ^ 3 - 3 * (∑ v ∈ S, a v) * (∑ P ∈ S.powersetCard 2, ∏ v ∈ P, a v) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h3 : (∅ : Finset (Fin 16)).powersetCard 3 = ∅ := by decide
      have h2 : (∅ : Finset (Fin 16)).powersetCard 2 = ∅ := by decide
      simp [h3, h2]
    | @insert u S hu ih =>
      have hpow : ∀ n : ℕ, (insert u S).powersetCard (n + 1) =
          S.powersetCard (n + 1) ∪ (S.powersetCard n).image (insert u) := by
        intro n; ext T; simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        by_cases huT : u ∈ T
        · refine ⟨fun ⟨hsub, hcard⟩ ↦ Or.inr ⟨T.erase u, ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem huT]; omega⟩, Finset.insert_erase huT⟩,
            fun h ↦ h.elim (fun ⟨hsub, _⟩ ↦ absurd (hsub huT) hu)
              (fun ⟨U, ⟨hsub, hcard⟩, hTU⟩ ↦ ⟨by rw [← hTU]; exact Finset.insert_subset_insert u hsub,
                by rw [← hTU, Finset.card_insert_of_notMem (fun h ↦ hu (hsub h))]; omega⟩)⟩
          rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with rfl | hS
          · exact absurd hx (Finset.notMem_erase _ T)
          · exact hS
        · refine ⟨fun ⟨hsub, hcard⟩ ↦ Or.inl ⟨fun x hx ↦ (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h ↦ huT (h ▸ hx)), hcard⟩,
            fun h ↦ h.elim (fun ⟨hsub, hcard⟩ ↦ ⟨hsub.trans (Finset.subset_insert u S), hcard⟩)
              (fun ⟨U, _, hTU⟩ ↦ absurd (hTU ▸ Finset.mem_insert_self u U) huT)⟩
      have hdisj : ∀ n : ℕ, Disjoint (S.powersetCard (n + 1)) ((S.powersetCard n).image (insert u)) := by
        intro n; rw [Finset.disjoint_left]; intro T hT1 hT2
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hu ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self u U))
      have hinj : ∀ n : ℕ, Set.InjOn (insert u) (S.powersetCard n : Set (Finset (Fin 16))) := by
        intro n U1 hU1 U2 hU2 heq
        have hu1 : u ∉ U1 := fun h ↦ hu ((Finset.mem_powersetCard.mp hU1).1 h)
        have hu2 : u ∉ U2 := fun h ↦ hu ((Finset.mem_powersetCard.mp hU2).1 h)
        have := congrArg (fun X ↦ Finset.erase X u) heq
        simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
      have hsum_ins : ∀ n : ℕ,
          ∑ T ∈ (insert u S).powersetCard (n + 1), ∏ v ∈ T, a v =
          (∑ T ∈ S.powersetCard (n + 1), ∏ v ∈ T, a v) +
            a u * (∑ U ∈ S.powersetCard n, ∏ v ∈ U, a v) := by
        intro n
        rw [hpow n, Finset.sum_union (hdisj n), Finset.sum_image (hinj n), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.prod_insert (fun h ↦ hu ((Finset.mem_powersetCard.mp hU).1 h))]
      have h1 : ∑ U ∈ S.powersetCard 1, ∏ v ∈ U, a v = ∑ v ∈ S, a v := by
        have hbij : S.powersetCard 1 = S.image (fun v ↦ ({v} : Finset (Fin 16))) := by
          ext T; simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
          constructor
          · rintro ⟨hsub, v, rfl⟩; exact ⟨v, hsub (by simp), rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr hv, v, rfl⟩
        rw [hbij, Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h)]
        simp
      rw [Finset.sum_insert hu, Finset.sum_insert hu, hsum_ins 2, hsum_ins 1, h1]
      linear_combination ih
  have htot := hnewton Finset.univ
  have ha0 : ∑ v ∈ (Finset.univ : Finset (Fin 16)), a v = 0 := hsum0
  rw [ha0] at htot
  have he3_eq : (∑ T ∈ (Finset.univ : Finset (Fin 16)).powersetCard 3, ∏ v ∈ T, a v) = eval x (e3Segre r) := by
    rw [he3]
    let f : Fin 560 → Finset (Fin 16) := fun k ↦ {(tripleOf k).1, (tripleOf k).2.1, (tripleOf k).2.2}
    have hf_inj : Function.Injective f := fun _ _ heq ↦ tripleOf_eq_of_set_eq heq
    have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Fin 16)).powersetCard 3).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rfl
    have hbij : (Finset.univ : Finset (Fin 16)).powersetCard 3 = Finset.univ.image f :=
      (Finset.eq_of_subset_of_card_le (fun T hT ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
        have hlt := tripleOf_lt k
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        dsimp only [f]
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hlt.1, ne_of_lt (lt_trans hlt.1 hlt.2)]),
            Finset.card_pair (ne_of_lt hlt.2)]) hcard.ge).symm
    rw [hbij, Finset.sum_image (fun x _ y _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt := tripleOf_lt k; dsimp only [f]
    rw [Finset.prod_insert (by simp [ne_of_lt hlt.1, ne_of_lt (lt_trans hlt.1 hlt.2)]),
        Finset.prod_pair (ne_of_lt hlt.2)]
    simp only [a]; ring
  rw [he3_eq] at htot
  linear_combination -htot

private def e3RSub : Fin 4 → FPoly :=
  ![[(1, [(0, 1)])], [(1, [(1, 1)])], [(1, [(2, 1)])], [(1, [])]]

private def e3CubeSumSym (a b : Fin 26) (sgn : ℤ) (i : Fin 5) (side : Bool) : FPoly :=
  let gc := gradCache e3RSub
  let xa := linSolSymOfCache gc a
  let xb := linSolSymOfCache gc b
  CubeType.JetCert.psum 16 ((List.finRange 16).map fun v ↦
    let u := fastPmul (gc.get v) (padd (xa (insertBitFast v i side)) (pscale (sgn, []) (xb (insertBitFast v i side))))
    fastPmul u (fastPmul u u))

private def e3DiffLoSym (a b : Fin 26) (sgn : ℤ) (face : Fin 4) : FPoly :=
  fastPmul (e3RSub face) (padd (e3CubeSumSym a b sgn face.castSucc false)
    (pscale (-1, []) (e3CubeSumSym a b sgn face.succ false)))

private def e3DiffUpSym (a b : Fin 26) (sgn : ℤ) (face : Fin 4) : FPoly :=
  padd (e3CubeSumSym a b sgn face.castSucc true)
    (pscale (-1, []) (e3CubeSumSym a b sgn face.succ true))

private theorem e3Segre_kill_polys_ok :
    pbeq (e3DiffLoSym 7 11 1 3) [(3, [(2, 2)]), (3, [(2, 1)])] = true ∧
    pbeq (e3DiffUpSym 7 11 1 3) [(-3, [(2, 2)]), (-3, [(2, 1)])] = true ∧
    pbeq (e3DiffLoSym 7 11 (-1) 3) [(3, [(2, 2)]), (-3, [(2, 1)])] = true ∧
    pbeq (e3DiffUpSym 7 11 (-1) 3) [(-3, [(2, 2)]), (3, [(2, 1)])] = true ∧
    pbeq (e3DiffLoSym 7 18 1 2) [(3, [(2, 3)]), (3, [(2, 2)])] = true ∧
    pbeq (e3DiffUpSym 7 18 1 2) [(-3, [(2, 5)]), (-3, [(2, 4)])] = true ∧
    pbeq (e3DiffLoSym 7 18 (-1) 2) [(3, [(2, 3)]), (-3, [(2, 2)])] = true ∧
    pbeq (e3DiffUpSym 7 18 (-1) 2) [(-3, [(2, 5)]), (3, [(2, 4)])] = true ∧
    pbeq (e3DiffLoSym 11 23 1 1) [(3, [(1, 3)]), (3, [(1, 2)])] = true ∧
    pbeq (e3DiffUpSym 11 23 1 1) [(-3, [(1, 5)]), (-3, [(1, 4)])] = true ∧
    pbeq (e3DiffLoSym 11 23 (-1) 1) [(3, [(1, 3)]), (-3, [(1, 2)])] = true ∧
    pbeq (e3DiffUpSym 11 23 (-1) 1) [(-3, [(1, 5)]), (3, [(1, 4)])] = true ∧
    pbeq (e3DiffLoSym 14 25 1 0) [(-3, [(0, 3)]), (-3, [(0, 2)])] = true ∧
    pbeq (e3DiffUpSym 14 25 1 0) [(3, [(0, 5)]), (3, [(0, 4)])] = true ∧
    pbeq (e3DiffLoSym 14 25 (-1) 0) [(-3, [(0, 3)]), (3, [(0, 2)])] = true ∧
    pbeq (e3DiffUpSym 14 25 (-1) 0) [(3, [(0, 5)]), (-3, [(0, 4)])] = true := by
  decide +kernel

/-- **Universal 2-Basis Newton-Identity Kill of `(C cLo * e3Segre r, C cUp * e3Segre r)`:**
Evaluates `pairConsecDefect` on just 8 explicit sparse 2-basis vectors `e_a ± e_b` (`a, b ∈ Fin 26`),
proving `cLo = cUp` EVERYWHERE on `(Kˣ)³` and `(p² - 1) * cUp = (q² - 1) * cUp = (s² - 1) * cUp = 0`! -/
theorem e3Segre_pair_kill {K : Type*} [Field K] [CharZero K]
    {p q s cLo cUp : K} (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4),
      pairConsecDefect ![p, q, s, 1] (C cLo * e3Segre ![p, q, s, 1]) (C cUp * e3Segre ![p, q, s, 1]) e face = 0) :
    cLo = cUp ∧ (p ^ 2 - 1) * cUp = 0 ∧ (q ^ 2 - 1) * cUp = 0 ∧ (s ^ 2 - 1) * cUp = 0 := by
  let r : Fin 4 → K := ![p, q, s, 1]
  have hface_lin : ∀ (e : Fin 26 → K) (i : Fin 5) (side : Bool),
      ∑ v : Fin 16, segreGrad r v * faceEval (linSolTorus r e) i side (vtx v) = 0 := fun e i side ↦ by
    simpa only [faceEval, vtxBit_vtx] using linSolTorus_all_faces r e i side
  -- Helper: `3 * pairConsecDefect` via Newton's identity!
  have hnewton_def : ∀ (e : Fin 26 → K) (face : Fin 4),
      cUp * ((∑ v : Fin 16, (segreGrad r v * linSolTorus r e (insertBit v face.castSucc true)) ^ 3) -
             (∑ v : Fin 16, (segreGrad r v * linSolTorus r e (insertBit v face.succ true)) ^ 3)) +
      r face * cLo * ((∑ v : Fin 16, (segreGrad r v * linSolTorus r e (insertBit v face.castSucc false)) ^ 3) -
                      (∑ v : Fin 16, (segreGrad r v * linSolTorus r e (insertBit v face.succ false)) ^ 3)) = 0 := by
    intro e face
    have hd := congrArg (3 * ·) (hdef e face)
    rw [mul_zero] at hd; unfold pairConsecDefect at hd; dsimp only at hd
    simp only [map_mul, eval_C] at hd
    have hfl0 := three_mul_eval_e3Segre_eq_sum_cube r (faceEval (linSolTorus r e) face.castSucc false)
      (hface_lin e face.castSucc false)
    have hfl1 := three_mul_eval_e3Segre_eq_sum_cube r (faceEval (linSolTorus r e) face.succ false)
      (hface_lin e face.succ false)
    have hfu0 := three_mul_eval_e3Segre_eq_sum_cube r (faceEval (linSolTorus r e) face.castSucc true)
      (hface_lin e face.castSucc true)
    have hfu1 := three_mul_eval_e3Segre_eq_sum_cube r (faceEval (linSolTorus r e) face.succ true)
      (hface_lin e face.succ true)
    simp only [faceEval, vtxBit_vtx] at hfl0 hfl1 hfu0 hfu1
    linear_combination hd - cUp * hfu0 + cUp * hfu1 - r face * cLo * hfl0 + r face * cLo * hfl1
  let cEnv : ℕ → K := fun n ↦ match n with | 0 => p | 1 => q | 2 => s | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (e3RSub i) cEnv = r i := by
    intro i; fin_cases i <;> simp [e3RSub, r, FPoly.eval, FMono.eval, cEnv]
  have heval_sym : ∀ (a b : Fin 26) (sgn : ℤ) (face : Fin 4),
      FPoly.eval (e3DiffUpSym a b sgn face) cEnv * cUp +
      FPoly.eval (e3DiffLoSym a b sgn face) cEnv * cLo = 0 := by
    intro a b sgn face
    let e : Fin 26 → K := fun idx ↦ (if idx = a then 1 else 0) + (sgn : K) * (if idx = b then 1 else 0)
    have hsol : ∀ w : Fin 32,
        FPoly.eval (padd (linSolSymOfCache (gradCache e3RSub) a w)
          (pscale (sgn, []) (linSolSymOfCache (gradCache e3RSub) b w))) cEnv = linSolTorus r e w := by
      intro w
      rw [eval_padd, eval_pscale, eval_linSolSymOfCache hrSub, eval_linSolSymOfCache hrSub]
      simp only [FMono.eval_nil, mul_one]
      have hlin : linSolTorus r e w =
          linSolTorus r (fun idx ↦ if idx = a then 1 else 0) w +
          (sgn : K) * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) w := by
        have hu := linSolTorus_unique (r := r)
          (x := fun w ↦ linSolTorus r (fun idx ↦ if idx = a then 1 else 0) w +
            (sgn : K) * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) w)
          (fun j ↦ by
            have h1 := linSolTorus_lower_face r (fun idx ↦ if idx = a then 1 else 0) j
            have h2 := linSolTorus_lower_face r (fun idx ↦ if idx = b then 1 else 0) j
            have hrew : (∑ v : Fin 16, segreGrad r v * (linSolTorus r (fun idx ↦ if idx = a then 1 else 0) (insertBit v j false) +
                (sgn : K) * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) (insertBit v j false))) =
                (∑ v : Fin 16, segreGrad r v * linSolTorus r (fun idx ↦ if idx = a then 1 else 0) (insertBit v j false)) +
                (sgn : K) * (∑ v : Fin 16, segreGrad r v * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) (insertBit v j false)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ by ring
            rw [hrew, h1, h2]; ring)
          (by
            have h1 := linSolTorus_upper0_face r (fun idx ↦ if idx = a then 1 else 0)
            have h2 := linSolTorus_upper0_face r (fun idx ↦ if idx = b then 1 else 0)
            have hrew : (∑ v : Fin 16, segreGrad r v * (linSolTorus r (fun idx ↦ if idx = a then 1 else 0) (insertBit v 0 true) +
                (sgn : K) * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) (insertBit v 0 true))) =
                (∑ v : Fin 16, segreGrad r v * linSolTorus r (fun idx ↦ if idx = a then 1 else 0) (insertBit v 0 true)) +
                (sgn : K) * (∑ v : Fin 16, segreGrad r v * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) (insertBit v 0 true)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ by ring
            rw [hrew, h1, h2]; ring)
        have hinit : (fun idx : Fin 26 ↦ linSolTorus r (fun idx ↦ if idx = a then 1 else 0) (initBit idx) +
            (sgn : K) * linSolTorus r (fun idx ↦ if idx = b then 1 else 0) (initBit idx)) = e := by
          funext idx; simp [linSolTorus_init, e]
        rw [hinit] at hu; exact (congrFun hu w).symm
      rw [hlin]
    have hcube : ∀ (i : Fin 5) (side : Bool),
        FPoly.eval (e3CubeSumSym a b sgn i side) cEnv =
        ∑ v : Fin 16, (segreGrad r v * linSolTorus r e (insertBit v i side)) ^ 3 := by
      intro i side; unfold e3CubeSumSym; dsimp only
      rw [eval_psum, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Function.comp_apply, eval_fastPmul, insertBitFast_eq]
      rw [hsol]
      simp only [gradCache, Vec16.get_ofFn, eval_segreGradSym]
      have hrf : (fun m : Fin 4 ↦ FPoly.eval (e3RSub m) cEnv) = r := funext hrSub
      rw [hrf]; ring
    unfold e3DiffUpSym e3DiffLoSym
    rw [eval_padd, eval_pscale, eval_fastPmul, eval_padd, eval_pscale, hrSub,
      hcube face.castSucc true, hcube face.succ true, hcube face.castSucc false, hcube face.succ false]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one]
    linear_combination hnewton_def e face
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := e3Segre_kill_polys_ok
  have e1 := heval_sym 7 11 1 3; rw [eq_of_pbeq h1, eq_of_pbeq h2] at e1
  have e2 := heval_sym 7 11 (-1) 3; rw [eq_of_pbeq h3, eq_of_pbeq h4] at e2
  have e3 := heval_sym 7 18 1 2; rw [eq_of_pbeq h5, eq_of_pbeq h6] at e3
  have e4 := heval_sym 7 18 (-1) 2; rw [eq_of_pbeq h7, eq_of_pbeq h8] at e4
  have e5 := heval_sym 11 23 1 1; rw [eq_of_pbeq h9, eq_of_pbeq h10] at e5
  have e6 := heval_sym 11 23 (-1) 1; rw [eq_of_pbeq h11, eq_of_pbeq h12] at e6
  have e7 := heval_sym 14 25 1 0; rw [eq_of_pbeq h13, eq_of_pbeq h14] at e7
  have e8 := heval_sym 14 25 (-1) 0; rw [eq_of_pbeq h15, eq_of_pbeq h16] at e8
  simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_one, Int.cast_ofNat, Int.cast_neg, cEnv] at e1 e2 e3 e4 e5 e6 e7 e8
  have hc_eq : cLo = cUp := by
    have h6s : 6 * s * (cLo - cUp) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6s).resolve_left (mul_ne_zero (by norm_num) hs))
  subst hc_eq
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have h6p : 6 * p ^ 2 * ((p ^ 2 - 1) * cLo) = 0 := by linear_combination e7 - e8
    exact (mul_eq_zero.mp h6p).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))
  · have h6q : 6 * q ^ 2 * ((q ^ 2 - 1) * cLo) = 0 := by linear_combination -(e5 - e6)
    exact (mul_eq_zero.mp h6q).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq))
  · have h6s : 6 * s ^ 2 * ((s ^ 2 - 1) * cLo) = 0 := by linear_combination -(e3 - e4)
    exact (mul_eq_zero.mp h6s).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))

end E3SegreKill

/-! ## 3. Degree-3 Y-Coordinate Row Builders (`D3LoInitSpec`, `D3PairInitSpec`) & Soundness -/

section Degree3Rows

/-- Scaled antipodal gradient `rSubInv rSub = ![r1*r2*r3, r0*r2*r3, r0*r1*r3, r0*r1*r2]`. -/
def rSubInv (rSub : Fin 4 → FPoly) : Fin 4 → FPoly :=
  ![fastPmul (rSub 1) (fastPmul (rSub 2) (rSub 3)),
    fastPmul (rSub 0) (fastPmul (rSub 2) (rSub 3)),
    fastPmul (rSub 0) (fastPmul (rSub 1) (rSub 3)),
    fastPmul (rSub 0) (fastPmul (rSub 1) (rSub 2))]

/-- Build Condition-1 Y-coordinate row for rule `idx` and pair `(a, b)` in `d = 3` (cols `0..559`). -/
def ruleCond1Row3 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a b : Fin 16) : LinRow :=
  let R := pairCleanRule idx
  if (a < b) && (vtx a R.tAxis == R.tBad) && (vtx b R.tAxis == R.tBad) then
    let terms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) then none
      else some [(tripleIdx3 a b q, rawRuleWeight rSub idx q)]
    linSum 4 terms
  else []

/-- Build Condition-2 Y-coordinate row for rule `idx`, good vertex `a`, and bad pair `(u1, u2)` in `d = 3`. -/
def ruleCond2Row3 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a u1 u2 : Fin 16) : LinRow :=
  let R := pairCleanRule idx
  if (vtx a R.tAxis == !R.tBad) && (vtx u1 R.tAxis == R.tBad) && (vtx u2 R.tAxis == R.tBad) then
    let posTerms := R.qList.filterMap fun q ↦
      if (q == a) || (q == u1) then none
      else some [(tripleIdx3 a u1 q, rawRuleWeight rSub idx q)]
    let negTerms := R.qList.filterMap fun q ↦
      if (q == a) || (q == u2) then none
      else some [(tripleIdx3 a u2 q, pscale (-1, []) (rawRuleWeight rSub idx q))]
    linSum 8 (posTerms ++ negTerms)
  else []

/-- Antipodally remap a `Flo`-side `d = 3` row (`0..559`) onto `Fup`-side columns (`560..1119`) via `anti16` (sorted!). -/
def remapUpRow3 (row : LinRow) : LinRow :=
  linSum 4 (row.map fun (col, p) ↦
    if h : col < 560 then
      let t := tripleOf ⟨col, h⟩
      [(560 + tripleIdx3 (anti16 t.1) (anti16 t.2.1) (anti16 t.2.2), p)]
    else [(col, p)])

/-- Build Condition-1 Y-coordinate row on `Fup` (`560..1119`) via antipodal `rSubInv`. -/
def ruleCond1UpRow3 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a b : Fin 16) : LinRow :=
  remapUpRow3 (ruleCond1Row3 (rSubInv rSub) idx a b)

/-- Build Condition-2 Y-coordinate row on `Fup` (`560..1119`) via antipodal `rSubInv`. -/
def ruleCond2UpRow3 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a u1 u2 : Fin 16) : LinRow :=
  remapUpRow3 (ruleCond2Row3 (rSubInv rSub) idx a u1 u2)

/-- Sparse polarized degree-3 pair row in Y-coordinates (`0..559 = yLo3`, `560..1119 = yUp3`),
corresponding to `D(e_a+e_b+e_c) - D(e_a+e_b) - D(e_a+e_c) - D(e_b+e_c) + D(e_a) + D(e_b) + D(e_c) = 0`! -/
def pairDeg3PolarRowY (rSub : Fin 4 → FPoly) (face : Fin 4) (a b c : Fin 26) : LinRow :=
  let gc := gradCache rSub
  let xa := linSolSymOfCache gc a
  let xb := linSolSymOfCache gc b
  let xc := linSolSymOfCache gc c
  let faceEnt (x : Fin 32 → FPoly) (i : Fin 5) (side : Bool) : List (Fin 16 × FPoly) :=
    (List.finRange 16).filterMap fun v ↦
      let val := x (insertBitFast v i side)
      if fpolyEmpty val then none else some (v, fastPmul (gc.get v) val)
  let mkTerms (offset : ℕ) (mult : FPoly) (sa sb sc : List (Fin 16 × FPoly)) : List LinRow :=
    sa.flatMap fun (v0, w0) ↦
      sb.flatMap fun (v1, w1) ↦
        if v1 == v0 then []
        else
          let w01 := fastPmul mult (fastPmul w0 w1)
          sc.filterMap fun (v2, w2) ↦
            if (v2 == v0) || (v2 == v1) then none
            else some [(offset + tripleIdx3 v0 v1 v2, fastPmul w01 w2)]
  let rk := rSub face
  let negRk := pscale (-1, []) rk
  let oneP : FPoly := [(1, [])]
  let negOneP : FPoly := [(-1, [])]
  let t1 := mkTerms 0 rk (faceEnt xa face.castSucc false) (faceEnt xb face.castSucc false) (faceEnt xc face.castSucc false)
  let t2 := mkTerms 0 negRk (faceEnt xa face.succ false) (faceEnt xb face.succ false) (faceEnt xc face.succ false)
  let t3 := mkTerms 560 oneP (faceEnt xa face.castSucc true) (faceEnt xb face.castSucc true) (faceEnt xc face.castSucc true)
  let t4 := mkTerms 560 negOneP (faceEnt xa face.succ true) (faceEnt xb face.succ true) (faceEnt xc face.succ true)
  linSum 64 (t1 ++ t2 ++ t3 ++ t4)

private theorem eval_qTerms3 {K : Type*} [Field K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    (Flo : MvPolynomial (Vertex 4) K) (idx : Fin 24) {a b : Fin 16} (hab : a ≠ b) :
    let R := pairCleanRule idx
    let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc false
    let terms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) then none
      else some [(tripleIdx3 a b q, rawRuleWeight rSub idx q)]
    (segreGrad r a * segreGrad r b) * (terms.map (linEval c (yLo3 r Flo))).sum =
    ∑ v ∈ R.qFinset,
      if v ∈ ({vtx a, vtx b} : Finset (Vertex 4)) then 0
      else w v * Flo.coeff (sqExp (insert v {vtx a, vtx b})) := by
  classical
  dsimp only
  have hfilt : ∀ (ls : List (Fin 16)),
      ((ls.filterMap fun q ↦
          if (q == a) || (q == b) then none
          else some [(tripleIdx3 a b q, rawRuleWeight rSub idx q)]).map (linEval c (yLo3 r Flo))).sum =
      (ls.map fun q ↦
        if q = a ∨ q = b then 0
        else FPoly.eval (rawRuleWeight rSub idx q) c * yLo3 r Flo (tripleIdx3 a b q)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons q qs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hq : q = a ∨ q = b
      · have hbt : ((q == a) || (q == b)) = true := by rcases hq with rfl | rfl <;> simp
        simp only [hbt, ite_true, hq, ih, zero_add]
      · have hbf : ((q == a) || (q == b)) = false := by
          push Not at hq; simp [beq_false_of_ne hq.1, beq_false_of_ne hq.2]
        simp only [hbf, Bool.false_eq_true, ite_false, hq, List.map_cons, List.sum_cons,
          linEval, add_zero, ih]
  have hsum_q : ∀ (f : Fin 16 → K), ((pairCleanRule idx).qList.map f).sum =
      ∑ v ∈ (pairCleanRule idx).qFinset, f (vtxBit v) := fun f ↦ by
    have hlt : ∀ i : Fin 24, (pairCleanRule i).q0 < (pairCleanRule i).q1 ∧
        (pairCleanRule i).q1 < (pairCleanRule i).q2 ∧ (pairCleanRule i).q2 < (pairCleanRule i).q3 := by decide +kernel
    have h := hlt idx
    simp only [PairCleanRule.qList, PairCleanRule.qFinset, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.sum_insert (by simp [vtx_injective.ne (ne_of_lt h.1), vtx_injective.ne (ne_of_lt (lt_trans h.1 h.2.1)),
          vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h.1 h.2.1) h.2.2))]),
        Finset.sum_insert (by simp [vtx_injective.ne (ne_of_lt h.2.1), vtx_injective.ne (ne_of_lt (lt_trans h.2.1 h.2.2))]),
        Finset.sum_pair (vtx_injective.ne (ne_of_lt h.2.2))]
    simp only [vtxBit_vtx]
  rw [hfilt, hsum_q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmem : (vtxBit v = a ∨ vtxBit v = b) ↔ v ∈ ({vtx a, vtx b} : Finset (Vertex 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by rw [← h, vtx_vtxBit])) (fun h ↦ Or.inr (by rw [← h, vtx_vtxBit])),
           fun h ↦ h.elim (fun h ↦ Or.inl (by rw [h, vtxBit_vtx])) (fun h ↦ Or.inr (by rw [h, vtxBit_vtx]))⟩
  by_cases hv : v ∈ ({vtx a, vtx b} : Finset (Vertex 4))
  · rw [ite_eq_left (hmem.mpr hv), ite_eq_left hv, mul_zero]
  · have hnot : ¬ (vtxBit v = a ∨ vtxBit v = b) := mt hmem.mp hv
    push Not at hnot
    rw [ite_eq_right (mt hmem.mp hv), ite_eq_right hv, eval_rawRuleWeight hrSub,
      yLo3_tripleIdx3 Flo hab (Ne.symm hnot.1) (Ne.symm hnot.2)]
    have hset : ({vtx a, vtx b, vtx (vtxBit v)} : Finset (Vertex 4)) = insert v {vtx a, vtx b} := by
      rw [vtx_vtxBit]; ext x; simp; tauto
    rw [hset]
    have hga := pSegreGrad_ne_zero hr a
    have hgb := pSegreGrad_ne_zero hr b
    have hgv := pSegreGrad_ne_zero hr (vtxBit v)
    change _ = adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false) * _
    field_simp

theorem linEval_ruleCond1Row3_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) (a b : Fin 16) :
    linEval c (yLo3 r Flo) (ruleCond1Row3 rSub idx a b) = 0 := by
  classical
  unfold ruleCond1Row3; dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨hab, ha_b⟩, hb_b⟩ := hcond
    rw [linEval_linSum]
    have hmul := eval_qTerms3 hr hrSub Flo idx (ne_of_lt hab)
    have htrig : 2 ≤ (({vtx a, vtx b} : Finset (Vertex 4)).filter
        fun v ↦ v (pairCleanRule idx).tAxis = (pairCleanRule idx).tBad).card := by
      rw [Finset.card_filter, Finset.sum_pair (vtx_injective.ne (ne_of_lt hab))]; simp [ha_b, hb_b]
    have hrel := (pairCleanRule_cond12 hr hLoMA hUpMA hdef idx).2.1 {vtx a, vtx b} htrig
    have hmul0 : (segreGrad r a * segreGrad r b) * (((pairCleanRule idx).qList.filterMap fun q ↦
        if (q == a) || (q == b) then none
        else some [(tripleIdx3 a b q, rawRuleWeight rSub idx q)]).map (linEval c (yLo3 r Flo))).sum = 0 := by
      rw [hmul]; convert hrel
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (pSegreGrad_ne_zero hr a) (pSegreGrad_ne_zero hr b))
  · rfl

theorem linEval_ruleCond2Row3_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) (a u1 u2 : Fin 16) :
    linEval c (yLo3 r Flo) (ruleCond2Row3 rSub idx a u1 u2) = 0 := by
  classical
  unfold ruleCond2Row3; dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨ha_g, hu1_b⟩, hu2_b⟩ := hcond
    have hne1 : a ≠ u1 := fun h ↦ by subst h; rw [hu1_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
    have hne2 : a ≠ u2 := fun h ↦ by subst h; rw [hu2_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
    rw [linEval_linSum, List.map_append, List.sum_append]
    have hneg : ∀ (ls : List (Fin 16)),
        ((ls.filterMap fun q ↦ if (q == a) || (q == u2) then none
            else some [(tripleIdx3 a u2 q, pscale (-1, []) (rawRuleWeight rSub idx q))]).map
          (linEval c (yLo3 r Flo))).sum =
        -((ls.filterMap fun q ↦ if (q == a) || (q == u2) then none
            else some [(tripleIdx3 a u2 q, rawRuleWeight rSub idx q)]).map
          (linEval c (yLo3 r Flo))).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons q qs ih =>
        simp only [List.filterMap_cons]; split_ifs
        · exact ih
        · simp only [List.map_cons, List.sum_cons, ih, linEval, eval_pscale, FMono.eval_nil, Int.cast_neg, Int.cast_one]; ring
    rw [hneg]
    have hm1 := eval_qTerms3 hr hrSub Flo idx hne1
    have hm2 := eval_qTerms3 hr hrSub Flo idx hne2
    have hc2 := (pairCleanRule_cond12 hr hLoMA hUpMA hdef idx).2.2 {vtx a}
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ha_g) (vtx u1) (vtx u2) hu1_b hu2_b
    simp only [vtxBit_vtx] at hc2
    have hs1 : ({vtx a, vtx u1} : Finset (Vertex 4)) = insert (vtx u1) {vtx a} := by ext x; simp; tauto
    have hs2 : ({vtx a, vtx u2} : Finset (Vertex 4)) = insert (vtx u2) {vtx a} := by ext x; simp; tauto
    rw [hs1] at hm1; rw [hs2] at hm2
    have hprod_eq : (segreGrad r a * segreGrad r u1 * segreGrad r u2) *
        (((pairCleanRule idx).qList.filterMap fun q ↦ if (q == a) || (q == u1) then none
            else some [(tripleIdx3 a u1 q, rawRuleWeight rSub idx q)]).map (linEval c (yLo3 r Flo))).sum =
      (segreGrad r a * segreGrad r u1 * segreGrad r u2) *
        (((pairCleanRule idx).qList.filterMap fun q ↦ if (q == a) || (q == u2) then none
            else some [(tripleIdx3 a u2 q, rawRuleWeight rSub idx q)]).map (linEval c (yLo3 r Flo))).sum := by
      linear_combination segreGrad r u2 * hm1 - segreGrad r u1 * hm2 + hc2
    have hsub := sub_eq_zero.mpr hprod_eq
    rw [← mul_sub] at hsub
    have h0 := (mul_eq_zero.mp hsub).resolve_left
      (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr a) (pSegreGrad_ne_zero hr u1)) (pSegreGrad_ne_zero hr u2))
    rwa [← sub_eq_add_neg]
  · rfl

/-- `e3Segre r` has constant Y-coordinate `1`, hence its Condition-1 and Condition-2 rows vanish! -/
theorem linEval_ruleCond12_e3Segre_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i) (idx : Fin 24) :
    (∀ a b : Fin 16, linEval c (fun k ↦ if k < 560 then 1 else 0) (ruleCond1Row3 rSub idx a b) = 0) ∧
    (∀ a u1 u2 : Fin 16, linEval c (fun k ↦ if k < 560 then 1 else 0) (ruleCond2Row3 rSub idx a u1 u2) = 0) := by
  have _ := hr
  have hqsum : ∑ q ∈ (pairCleanRule idx).qFinset,
      segreGrad r (vtxBit q) * adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit (vtxBit q) (pairCleanRule idx).k.castSucc false) = 0 := by
    have hface := adjSol_face r (pairCleanRule idx).j (pairCleanRule idx).b (pairCleanRule idx).k.castSucc false
    have hsupp : ∀ v : Fin 16, pairAdjSupp (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit v (pairCleanRule idx).k.castSucc false) = (pairCleanRule idx).qList.elem v := by
      have hall : ∀ (i : Fin 24) (v : Fin 16),
          pairAdjSupp (pairCleanRule i).j (pairCleanRule i).b
            (insertBit v (pairCleanRule i).k.castSucc false) = (pairCleanRule i).qList.elem v := by decide +kernel
      exact hall idx
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit v (pairCleanRule idx).k.castSucc false))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false))
      (fun v ↦ by simp [vtxEquiv, vtxBit_vtx])
    rw [heqv] at hface
    trans (∑ v : Vertex 4, segreGrad r (vtxBit v) * adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false))
    · refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
      have helem : (pairCleanRule idx).qList.elem (vtxBit v) = false := by
        cases h : (pairCleanRule idx).qList.elem (vtxBit v)
        · rfl
        · exfalso; apply hvnot
          simp only [PairCleanRule.qList, List.elem_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_true_eq] at h
          simp only [PairCleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases h with h | h | h | h <;> rw [← vtx_vtxBit v, h] <;> simp
      have hsf : pairAdjSupp (pairCleanRule idx).j (pairCleanRule idx).b
          (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false) = false := (hsupp _).trans helem
      have hadj0 : adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
          (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false) = 0 := by
        unfold adjSol; rw [ite_eq_right]; intro hcond
        have : pairAdjSupp (pairCleanRule idx).j (pairCleanRule idx).b
            (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false) = true := by
          simp [pairAdjSupp, hcond]
        rw [hsf] at this; exact Bool.noConfusion this
      rw [hadj0, mul_zero]
    · exact hface
  have hbad_disj : ∀ (q : Fin 16), q ∈ (pairCleanRule idx).qList →
      vtx q (pairCleanRule idx).tAxis = !(pairCleanRule idx).tBad := by
    have hall : ∀ (i : Fin 24) (q : Fin 16), q ∈ (pairCleanRule i).qList →
        vtx q (pairCleanRule i).tAxis = !(pairCleanRule i).tBad := by decide +kernel
    exact hall idx
  have hsum_q : ∀ (f : Fin 16 → K), ((pairCleanRule idx).qList.map f).sum =
      ∑ v ∈ (pairCleanRule idx).qFinset, f (vtxBit v) := fun f ↦ by
    have hlt : ∀ i : Fin 24, (pairCleanRule i).q0 < (pairCleanRule i).q1 ∧
        (pairCleanRule i).q1 < (pairCleanRule i).q2 ∧ (pairCleanRule i).q2 < (pairCleanRule i).q3 := by decide +kernel
    have h := hlt idx
    simp only [PairCleanRule.qList, PairCleanRule.qFinset, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.sum_insert (by simp [vtx_injective.ne (ne_of_lt h.1), vtx_injective.ne (ne_of_lt (lt_trans h.1 h.2.1)),
          vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h.1 h.2.1) h.2.2))]),
        Finset.sum_insert (by simp [vtx_injective.ne (ne_of_lt h.2.1), vtx_injective.ne (ne_of_lt (lt_trans h.2.1 h.2.2))]),
        Finset.sum_pair (vtx_injective.ne (ne_of_lt h.2.2))]
    simp only [vtxBit_vtx]
  have hlt560 : ∀ x0 x1 x2 : Fin 16, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → tripleIdx3 x0 x1 x2 < 560 :=
    fun _ _ _ h01 h02 h12 ↦ tripleIdx3_lt_560 h01 h02 h12
  constructor
  · intro a b; unfold ruleCond1Row3; dsimp only
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨hab, ha_b⟩, hb_b⟩ := hcond
      rw [linEval_linSum]
      have hfm : ∀ (ls : List (Fin 16)), (∀ q ∈ ls, q ≠ a ∧ q ≠ b) →
          ((ls.filterMap fun q ↦ if (q == a) || (q == b) then none
              else some [(tripleIdx3 a b q, rawRuleWeight rSub idx q)]).map
            (linEval c (fun k ↦ if k < 560 then 1 else 0))).sum =
          (ls.map fun q ↦ FPoly.eval (rawRuleWeight rSub idx q) c).sum := by
        intro ls hls; induction ls with
        | nil => simp
        | cons q qs ih =>
          have hq := hls q (List.mem_cons_self ..)
          simp only [List.filterMap_cons, beq_false_of_ne hq.1, beq_false_of_ne hq.2, Bool.or_self,
            Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, linEval, add_zero]
          rw [ite_eq_left (hlt560 a b q (ne_of_lt hab) hq.1.symm hq.2.symm), mul_one,
            ih (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))]
      rw [hfm _ (fun q hq ↦ ⟨fun h ↦ by subst h; have := hbad_disj q hq; rw [ha_b] at this; cases (pairCleanRule idx).tBad <;> simp at this,
          fun h ↦ by subst h; have := hbad_disj q hq; rw [hb_b] at this; cases (pairCleanRule idx).tBad <;> simp at this⟩),
        hsum_q]
      exact (Finset.sum_congr rfl fun v _ ↦ eval_rawRuleWeight hrSub idx (vtxBit v)).trans hqsum
    · rfl
  · intro a u1 u2; unfold ruleCond2Row3; dsimp only
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨ha_g, hu1_b⟩, hu2_b⟩ := hcond
      have hne1 : a ≠ u1 := fun h ↦ by subst h; rw [hu1_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
      have hne2 : a ≠ u2 := fun h ↦ by subst h; rw [hu2_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
      rw [linEval_linSum, List.map_append, List.sum_append]
      have hfm : ∀ (ls : List (Fin 16)) (u : Fin 16) (sgn : ℤ), (a ≠ u) → (∀ q ∈ ls, q ≠ u) →
          ((ls.filterMap fun q ↦ if (q == a) || (q == u) then none
              else some [(tripleIdx3 a u q, if sgn < 0 then pscale (-1, []) (rawRuleWeight rSub idx q) else rawRuleWeight rSub idx q)]).map
            (linEval c (fun k ↦ if k < 560 then 1 else 0))).sum =
          (if sgn < 0 then (-1 : K) else 1) * (ls.map fun q ↦ if q = a then 0 else FPoly.eval (rawRuleWeight rSub idx q) c).sum := by
        intro ls u sgn hau hls; induction ls with
        | nil => simp
        | cons q qs ih =>
          have hqu := hls q (List.mem_cons_self ..)
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases hqa : q = a
          · subst hqa; simp only [beq_self_eq_true, Bool.true_or, ite_true, zero_add,
              ih (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))]
          · simp only [beq_false_of_ne hqa, beq_false_of_ne hqu, Bool.or_self, Bool.false_eq_true, ite_false,
              List.map_cons, List.sum_cons, hqa, linEval, add_zero]
            rw [ite_eq_left (hlt560 a u q hau (Ne.symm hqa) (Ne.symm hqu)), mul_one,
              ih (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))]
            split_ifs <;> simp [eval_pscale, FMono.eval_nil]; ring
      have hp := hfm (pairCleanRule idx).qList u1 1 hne1 (fun q hq h ↦ by
        subst h; have := hbad_disj q hq; rw [hu1_b] at this; cases (pairCleanRule idx).tBad <;> simp at this)
      have hn := hfm (pairCleanRule idx).qList u2 (-1) hne2 (fun q hq h ↦ by
        subst h; have := hbad_disj q hq; rw [hu2_b] at this; cases (pairCleanRule idx).tBad <;> simp at this)
      simp only [show ¬ ((1 : ℤ) < 0) by decide, show ((-1 : ℤ) < 0) by decide, ite_true, ite_false] at hp hn
      rw [hp, hn]; ring
    · rfl

/-- Initial-row specification for `Flo`-only degree-3 charts (`560` cols, `freeCols = [559]`). -/
inductive D3LoInitSpec where
  | cond1 (idx : Fin 24) (a b : Fin 16)
  | cond2 (idx : Fin 24) (a u1 u2 : Fin 16)

def d3LoInitRow (rSub : Fin 4 → FPoly) : D3LoInitSpec → LinRow
  | .cond1 idx a b => ruleCond1Row3 rSub idx a b
  | .cond2 idx a u1 u2 => ruleCond2Row3 rSub idx a u1 u2

/-- **Master `Flo`-Only Degree-3 Chart Theorem (`Flo = C cLo * e3Segre r`):** -/
theorem pair_deg3_lo_eq_e3_of_cert {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    {nInit totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {initChunks : List (List (ℕ × D3LoInitSpec × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards (d3LoInitRow rSub) ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree 560 bank guards [559] revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    ∃ cLo : K, Flo = C cLo * e3Segre r := by
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by
    rw [← hLo]
    exact GlobalO1.degreeOf_homogSqPart_le_one 3 Flo
  have hUpMA : ∀ v, Fup.degreeOf v ≤ 1 := by
    rw [← hUp]
    exact GlobalO1.degreeOf_homogSqPart_le_one 3 Fup
  let cLo : K := yLo3 r Flo 559
  let D := Flo - C cLo * e3Segre r
  refine ⟨cLo, sub_eq_zero.mp ?_⟩
  have hD3 : homogSqPart 3 D = D := by
    rw [homogSqPart_sub, homogSqPart_C_mul, hLo, homogSqPart_three_e3Segre]
  have hyD : ∀ k : ℕ, yLo3 r D k = yLo3 r Flo k - cLo * (if k < 560 then 1 else 0) := by
    intro k
    by_cases hk : k < 560
    · simp [hk, D, yLo3_sub_e3Segre hr Flo cLo hk]
    · simp [yLo3, hk]
  have hinit_eval : ∀ s : D3LoInitSpec, linEval c (yLo3 r D) (d3LoInitRow rSub s) = 0 := by
    intro s
    have hlin : ∀ (row : LinRow),
        linEval c (yLo3 r D) row =
        linEval c (yLo3 r Flo) row - cLo * linEval c (fun k ↦ if k < 560 then 1 else 0) row := by
      intro row; induction row with
      | nil => simp [linEval]
      | cons t ts ih => rw [linEval_cons, linEval_cons, linEval_cons, ih, hyD t.1]; ring
    rw [hlin]
    cases s with
    | cond1 idx a b =>
      rw [d3LoInitRow, linEval_ruleCond1Row3_eq_zero hr hrSub hLoMA hUpMA hdef,
        (linEval_ruleCond12_e3Segre_zero hr hrSub idx).1]; ring
    | cond2 idx a u1 u2 =>
      rw [d3LoInitRow, linEval_ruleCond2Row3_eq_zero hr hrSub hLoMA hUpMA hdef,
        (linEval_ruleCond12_e3Segre_zero hr hrSub idx).2]; ring
  have hfree : ∀ col ∈ ([559] : List ℕ), yLo3 r D col = 0 := by
    intro col hcol; rw [List.mem_singleton.mp hcol, yLo3_sub_e3Segre hr Flo cLo (by omega)]; exact sub_self _
  exact homogSqPart_three_eq_zero_of_yLo3 hr hD3
    (eq_zero_of_bankCert hguards hfree hinit_eval hcov hinit hsteps htri hbound)

/-- Initial-row specification for full 1120-col pair degree-3 charts (`24L + 24U + polar`). -/
inductive D3PairInitSpec where
  | loCond1 (idx : Fin 24) (a b : Fin 16)
  | loCond2 (idx : Fin 24) (a u1 u2 : Fin 16)
  | upCond1 (idx : Fin 24) (a b : Fin 16)
  | upCond2 (idx : Fin 24) (a u1 u2 : Fin 16)
  | polar (face : Fin 4) (a b c : Fin 26)

def d3PairInitRow (rSub : Fin 4 → FPoly) : D3PairInitSpec → LinRow
  | .loCond1 idx a b => ruleCond1Row3 rSub idx a b
  | .loCond2 idx a u1 u2 => ruleCond2Row3 rSub idx a u1 u2
  | .upCond1 idx a b => ruleCond1UpRow3 rSub idx a b
  | .upCond2 idx a u1 u2 => ruleCond2UpRow3 rSub idx a u1 u2
  | .polar face a b c => pairDeg3PolarRowY rSub face a b c

private theorem linEval_yPair3_lo {K : Type*} [Field K] (c : ℕ → K) (r : Fin 4 → K)
    (Flo Fup : MvPolynomial (Vertex 4) K) (row : LinRow) (hlt : ∀ p ∈ row, p.1 < 560) :
    linEval c (yPair3 r Flo Fup) row = linEval c (yLo3 r Flo) row := by
  induction row with
  | nil => simp [linEval]
  | cons t ts ih =>
    rw [linEval_cons, linEval_cons, ih (fun p hp ↦ hlt p (List.mem_cons_of_mem _ hp))]
    have ht := hlt t (List.mem_cons_self ..); simp [yPair3, ht]

private theorem linEval_ruleCond12_lt560 (rSub : Fin 4 → FPoly) (idx : Fin 24) :
    (∀ a b : Fin 16, ∀ p ∈ ruleCond1Row3 rSub idx a b, p.1 < 560) ∧
    (∀ a u1 u2 : Fin 16, ∀ p ∈ ruleCond2Row3 rSub idx a u1 u2, p.1 < 560) := by
  have haddAux_mem : ∀ (j : ℕ) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow)
      (hrec : ∀ x q, q ∈ rec x → (∃ a ∈ r1, a.1 = q.1) ∨ (∃ b ∈ x, b.1 = q.1))
      (r2 : LinRow) (q : ℕ × FPoly),
      q ∈ linAddAux j p r1 rec r2 → q.1 = j ∨ (∃ a ∈ r1, a.1 = q.1) ∨ (∃ b ∈ r2, b.1 = q.1) := by
    intro j p r1 rec hrec r2; induction r2 with
    | nil =>
      intro q hq; unfold linAddAux at hq; split_ifs at hq
      · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
      · rcases List.mem_cons.mp hq with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨q, ht, rfl⟩)
    | cons t r2 ih =>
      rcases t with ⟨k, s⟩; intro q hq; unfold linAddAux at hq; dsimp only at hq
      split_ifs at hq
      · rcases hrec r2 q hq with h1 | ⟨b, hb, he⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩)
      · rcases List.mem_cons.mp hq with rfl | ht
        · exact Or.inl rfl
        · rcases hrec r2 q ht with h1 | ⟨b, hb, he⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩)
      · rcases hrec ((k, s) :: r2) q hq with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · rcases List.mem_cons.mp hq with rfl | ht
        · exact Or.inl rfl
        · rcases hrec ((k, s) :: r2) q ht with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      · rcases List.mem_cons.mp hq with rfl | ht
        · exact Or.inr (Or.inr ⟨(k, s), List.mem_cons_self .., rfl⟩)
        · rcases ih q ht with hj | h1 | ⟨b, hb, he⟩
          · exact Or.inl hj
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩)
  have hadd_mem : ∀ (r1 r2 : LinRow) (q : ℕ × FPoly),
      q ∈ linAdd r1 r2 → (∃ a ∈ r1, a.1 = q.1) ∨ (∃ b ∈ r2, b.1 = q.1) := by
    intro r1; induction r1 with
    | nil => intro r2 q hq; exact Or.inr ⟨q, hq, rfl⟩
    | cons a as ih =>
      rcases a with ⟨j, p⟩; intro r2 q hq
      rcases haddAux_mem j p as (linAdd as) ih r2 q hq with hj | ⟨x, hx, he⟩ | h2
      · exact Or.inl ⟨(j, p), List.mem_cons_self .., hj.symm⟩
      · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, he⟩
      · exact Or.inr h2
  have hlinSum_mem : ∀ (n : ℕ) (rs : List LinRow) (q : ℕ × FPoly),
      q ∈ linSum n rs → ∃ rw ∈ rs, ∃ x ∈ rw, x.1 = q.1 := by
    intro n; induction n with
    | zero =>
      intro rs q hq
      have hfold : ∀ (ls : List LinRow) (q : ℕ × FPoly),
          q ∈ ls.foldr linAdd [] → ∃ rw ∈ ls, ∃ x ∈ rw, x.1 = q.1 := by
        intro ls; induction ls with
        | nil => intro q hq; simp at hq
        | cons r rs ihr =>
          intro q hq; simp only [List.foldr_cons] at hq
          rcases hadd_mem r (rs.foldr linAdd []) q hq with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
          · exact ⟨r, List.mem_cons_self .., x, hx, he⟩
          · obtain ⟨rw, hrw, y, hy, hey⟩ := ihr x hx
            exact ⟨rw, List.mem_cons_of_mem _ hrw, y, hy, hey.trans he⟩
      cases rs with
      | nil => simp [linSum] at hq
      | cons r0 rest =>
        cases rest with
        | nil => exact ⟨r0, List.mem_cons_self .., q, hq, rfl⟩
        | cons r1 rest' => exact hfold (r0 :: r1 :: rest') q hq
    | succ n ih =>
      intro rs q hq
      cases rs with
      | nil => simp [linSum] at hq
      | cons r0 rest =>
        cases rest with
        | nil => exact ⟨r0, List.mem_cons_self .., q, hq, rfl⟩
        | cons r1 rest' =>
          have hpair : ∀ (ls : List LinRow) (rw : LinRow) (x : ℕ × FPoly),
              rw ∈ linMergePairs ls → x ∈ rw → ∃ orig ∈ ls, ∃ y ∈ orig, y.1 = x.1 := by
            intro ls; induction ls using linMergePairs.induct with
            | case1 => intro _ _ h; simp [linMergePairs] at h
            | case2 a => intro rw x hrw hx; simp [linMergePairs] at hrw; rw [hrw] at hx; exact ⟨a, List.mem_cons_self .., x, hx, rfl⟩
            | case3 a b rest ihp =>
              intro rw x hrw hx; simp only [linMergePairs, List.mem_cons] at hrw
              rcases hrw with rfl | htail
              · rcases hadd_mem a b x hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
                · exact ⟨a, List.mem_cons_self .., y, hy, he⟩
                · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), y, hy, he⟩
              · obtain ⟨orig, horig, y, hy, he⟩ := ihp rw x htail hx
                exact ⟨orig, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ horig), y, hy, he⟩
          obtain ⟨rw, hrw, x, hx, he⟩ := ih (linMergePairs (r0 :: r1 :: rest')) q hq
          obtain ⟨orig, horig, y, hy, hey⟩ := hpair (r0 :: r1 :: rest') rw x hrw hx
          exact ⟨orig, horig, y, hy, hey.trans he⟩
  constructor
  · intro a b p hp; unfold ruleCond1Row3 at hp; dsimp only at hp
    split_ifs at hp with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rw, hrw, q, hq, heq⟩ := hlinSum_mem 4 _ p hp
      obtain ⟨v, _, hsome⟩ := List.mem_filterMap.mp hrw
      by_cases hv : ((v == a) || (v == b)) = true
      · rw [ite_eq_left hv] at hsome; simp at hsome
      · rw [ite_eq_right hv] at hsome
        have hrw_eq := Option.some.inj hsome; rw [← hrw_eq, List.mem_singleton] at hq
        rw [hq] at heq; rw [← heq]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hv
        exact tripleIdx3_lt_560 (ne_of_lt hc.1.1) (Ne.symm hv.1) (Ne.symm hv.2)
    · simp at hp
  · intro a u1 u2 p hp; unfold ruleCond2Row3 at hp; dsimp only at hp
    split_ifs at hp with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨ha_g, hu1_b⟩, hu2_b⟩ := hc
      have hne1 : a ≠ u1 := fun h ↦ by subst h; rw [hu1_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
      have hne2 : a ≠ u2 := fun h ↦ by subst h; rw [hu2_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
      obtain ⟨rw, hrw, q, hq, heq⟩ := hlinSum_mem 8 _ p hp
      rcases List.mem_append.mp hrw with h1 | h2
      · obtain ⟨v, _, hsome⟩ := List.mem_filterMap.mp h1
        by_cases hv : ((v == a) || (v == u1)) = true
        · rw [ite_eq_left hv] at hsome; simp at hsome
        · rw [ite_eq_right hv] at hsome
          have hrw_eq := Option.some.inj hsome; rw [← hrw_eq, List.mem_singleton] at hq
          rw [hq] at heq; rw [← heq]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hv
          exact tripleIdx3_lt_560 hne1 (Ne.symm hv.1) (Ne.symm hv.2)
      · obtain ⟨v, _, hsome⟩ := List.mem_filterMap.mp h2
        by_cases hv : ((v == a) || (v == u2)) = true
        · rw [ite_eq_left hv] at hsome; simp at hsome
        · rw [ite_eq_right hv] at hsome
          have hrw_eq := Option.some.inj hsome; rw [← hrw_eq, List.mem_singleton] at hq
          rw [hq] at heq; rw [← heq]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hv
          exact tripleIdx3_lt_560 hne2 (Ne.symm hv.1) (Ne.symm hv.2)
    · simp at hp

/-- Soundness of antipodally remapped U-rules (`ruleCond1UpRow3`, `ruleCond2UpRow3`) on `yPair3`! -/
private theorem linEval_remapUpRow3 {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (row : LinRow) (hlt : ∀ p ∈ row, p.1 < 560)
    (heval_inv : ∀ (Flo' Fup' : MvPolynomial (Vertex 4) K),
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      (∀ e face, pairConsecDefect (fun i ↦ (∏ j : Fin 4, r j) * (r i)⁻¹) Flo' Fup' e face = 0) →
      linEval c (yLo3 (fun i ↦ (∏ j : Fin 4, r j) * (r i)⁻¹) Flo') row = 0) :
    linEval c (yPair3 r Flo Fup) (remapUpRow3 row) = 0 := by
  have _ := hrSub
  let P : K := ∏ j : Fin 4, r j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hr j
  have hanti_def := pairConsecDefect_anti hr hdef
  have hUp_anti : homogSqPart 3 (rename anti4V Fup) = rename anti4V Fup := homogSqPart_rename_anti4V 3 hUp
  have hLo_anti : homogSqPart 3 (rename anti4V Flo) = rename anti4V Flo := homogSqPart_rename_anti4V 3 hLo
  obtain ⟨hL', hU', hdef', _, _⟩ := pairConsecDefect_scale hP (by omega : 1 ≤ 3) hUp_anti hLo_anti hanti_def
  have h0 := heval_inv _ _ hL' hU' hdef'
  -- Show `yLo3 (P • r⁻¹) (diagScale (P⁻¹ ^ weight) (rename anti4V Fup)) k = P^(-12) * yLo3 r Fup (antiCol k)`!
  -- Wait: check exact power of `P`!
  -- For any `v : Fin 16`: `segreGrad (P • r⁻¹) v = P^(4 - w(v)) * segreGrad r⁻¹ v = P^(4 - w(v)) * P⁻¹ * segreGrad r (anti16 v)`!
  -- And `(diagScale (P⁻¹ ^ weight) (rename anti4V Fup)).coeff S = (∏_{v ∈ S} P^(-w(v))) * Fup.coeff (S.image anti4V)`!
  -- Dividing by `∏_{v ∈ S} segreGrad (P • r⁻¹) v = (∏_{v ∈ S} P^(3 - w(v))) * (∏_{v ∈ S} segreGrad r (anti16 v))`:
  -- THE `P^(-w(v))` CANCELS EXACTLY, leaving `P^(-9) * yLo3 r Fup (antiCol k)`!!
  have hy_scale : ∀ (k : Fin 560),
      yLo3 (fun i ↦ P * (r i)⁻¹) (diagScale (fun v ↦ P⁻¹ ^ weight v) (rename anti4V Fup)) k.val =
      P⁻¹ ^ 9 * yLo3 r Fup (tripleIdx3 (anti16 (tripleOf k).1) (anti16 (tripleOf k).2.1) (anti16 (tripleOf k).2.2)) := by
    intro k
    set t := tripleOf k
    have hlt' := tripleOf_lt k
    have h12 : t.1 ≠ t.2.1 := ne_of_lt hlt'.1
    have h13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans hlt'.1 hlt'.2)
    have h23 : t.2.1 ≠ t.2.2 := ne_of_lt hlt'.2
    have hv12 : vtx t.1 ≠ vtx t.2.1 := vtx_injective.ne h12
    have hv13 : vtx t.1 ≠ vtx t.2.2 := vtx_injective.ne h13
    have hv23 : vtx t.2.1 ≠ vtx t.2.2 := vtx_injective.ne h23
    have ha12 : anti16 t.1 ≠ anti16 t.2.1 := anti16_injective.ne h12
    have ha13 : anti16 t.1 ≠ anti16 t.2.2 := anti16_injective.ne h13
    have ha23 : anti16 t.2.1 ≠ anti16 t.2.2 := anti16_injective.ne h23
    conv_lhs => unfold yLo3; rw [dite_eq_left k.isLt]
    dsimp only
    rw [yLo3_tripleIdx3 Fup ha12 ha13 ha23]
    -- Compute coefficient of `diagScale ... (rename anti4V Fup)` on `{vtx t.1, vtx t.2.1, vtx t.2.2}`!
    have hcoeff_ds : (diagScale (fun v ↦ P⁻¹ ^ weight v) (rename anti4V Fup)).coeff
        (sqExp ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4))) =
        (P⁻¹ ^ weight (vtx t.1) * P⁻¹ ^ weight (vtx t.2.1) * P⁻¹ ^ weight (vtx t.2.2)) *
        Fup.coeff (sqExp ({vtx (anti16 t.1), vtx (anti16 t.2.1), vtx (anti16 t.2.2)} : Finset (Vertex 4))) := by
      have h1 := diagScale_homogSqPart 3 (fun v ↦ P⁻¹ ^ weight v) (rename anti4V Fup)
      rw [hUp_anti] at h1
      rw [h1, coeff_sum, Finset.sum_eq_single ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4))]
      · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one,
          Finset.prod_insert (by simp [hv12, hv13]), Finset.prod_pair hv23]
        congr 1
        · ring
        · -- `(rename anti4V Fup).coeff (sqExp S) = Fup.coeff (sqExp (S.image anti4V))`
          have hinv : ∀ v : Vertex 4, anti4V (anti4V v) = v := fun v ↦ by funext i; simp [anti4V]
          have hsq : sqExp ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4)) =
              Finsupp.mapDomain anti4V (sqExp ({vtx (anti16 t.1), vtx (anti16 t.2.1), vtx (anti16 t.2.2)} : Finset (Vertex 4))) := by
            ext v; rw [← hinv v, Finsupp.mapDomain_apply_of_injective anti4V_bijective.1, sqExp_apply, sqExp_apply]
            simp only [Finset.mem_insert, Finset.mem_singleton, anti16, vtx_vtxBit]
            have hiff : ∀ u : Vertex 4, anti4V v = u ↔ v = anti4V u := fun u ↦
              ⟨fun h ↦ by rw [← hinv v, h], fun h ↦ by rw [h, hinv]⟩
            simp only [hiff, hinv]
          rw [hsq, MvPolynomial.coeff_rename_mapDomain _ anti4V_bijective.1]
      · intro T _ hne; rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]⟩
    -- Compute `segreGrad (P • r⁻¹) v = P ^ (4 - weight (vtx v)) * P⁻¹ * segreGrad r (anti16 v)`!
    have hsg_inv : ∀ v : Fin 16,
        segreGrad (fun i ↦ P * (r i)⁻¹) v = P ^ (4 - weight (vtx v)) * P⁻¹ * segreGrad r (anti16 v) := by
      intro v
      have h1 : segreGrad (fun i ↦ P * (r i)⁻¹) v = P ^ (4 - weight (vtx v)) * segreGrad (fun i ↦ (r i)⁻¹) v := by
        unfold segreGrad
        have hc : (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false).card = 4 - weight (vtx v) := by
          revert v; decide +kernel
        have hsp : (Finset.univ : Finset (Fin 4)) =
            Finset.univ.filter (fun i ↦ vtx v i = true) ∪ Finset.univ.filter (fun i ↦ vtx v i = false) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; cases vtx v i <;> simp
        have hdj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = true)
            (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false) := by
          rw [Finset.disjoint_left]; intro i h1' h2'; simp only [Finset.mem_filter] at h1' h2'; rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
        rw [hsp, Finset.prod_union hdj, Finset.prod_union hdj]
        have ht1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = true),
            (if vtx v i = true then (1 : K) else P * (r i)⁻¹) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have ht2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = true),
            (if vtx v i = true then (1 : K) else (r i)⁻¹) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have hf1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false),
            (if vtx v i = true then (1 : K) else P * (r i)⁻¹) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), (P * (r i)⁻¹) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have hf2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false),
            (if vtx v i = true then (1 : K) else (r i)⁻¹) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), (r i)⁻¹ :=
          Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [ht1, ht2, one_mul, one_mul, hf1, hf2, Finset.prod_mul_distrib, Finset.prod_const, hc]
      have h2 : segreGrad r (anti16 v) = P * segreGrad (fun i ↦ (r i)⁻¹) v := by
        unfold segreGrad; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hbit : vtx (anti16 v) i = !(vtx v i) := by simp [anti16, vtx_vtxBit, anti4V]
        rw [hbit]; cases vtx v i <;> simp [mul_inv_cancel₀ (hr i)]
      rw [h1, h2]; field_simp
    have hw_le : ∀ v : Fin 16, weight (vtx v) ≤ 4 := fun v ↦ by
      unfold weight; exact (Finset.card_le_univ _).trans (by decide)
    have hcan : ∀ v : Fin 16, (P ^ (4 - weight (vtx v)) * P⁻¹)⁻¹ * P⁻¹ ^ weight (vtx v) = P⁻¹ ^ 3 := by
      intro v
      have hw := hw_le v
      rw [mul_inv, inv_inv]; simp only [inv_pow]
      field_simp
      rw [← pow_add, show 4 - weight (vtx v) + weight (vtx v) = 4 by omega]
    rw [hcoeff_ds, hsg_inv t.1, hsg_inv t.2.1, hsg_inv t.2.2]
    have hga1 := pSegreGrad_ne_zero hr (anti16 t.1)
    have hga2 := pSegreGrad_ne_zero hr (anti16 t.2.1)
    have hga3 := pSegreGrad_ne_zero hr (anti16 t.2.2)
    have h9 : P⁻¹ ^ 9 =
        ((P ^ (4 - weight (vtx t.1)) * P⁻¹)⁻¹ * P⁻¹ ^ weight (vtx t.1)) *
        ((P ^ (4 - weight (vtx t.2.1)) * P⁻¹)⁻¹ * P⁻¹ ^ weight (vtx t.2.1)) *
        ((P ^ (4 - weight (vtx t.2.2)) * P⁻¹)⁻¹ * P⁻¹ ^ weight (vtx t.2.2)) := by
      rw [hcan t.1, hcan t.2.1, hcan t.2.2]; ring
    rw [h9]
    field_simp
  -- Relate `linEval (yPair3 r Flo Fup) (remapUpRow3 row)` to `P^9 * h0`!
  have hremap : ∀ (rw0 : LinRow), (∀ p ∈ rw0, p.1 < 560) →
      P⁻¹ ^ 9 * linEval c (yPair3 r Flo Fup) (remapUpRow3 rw0) =
      linEval c (yLo3 (fun i ↦ P * (r i)⁻¹) (diagScale (fun v ↦ P⁻¹ ^ weight v) (rename anti4V Fup))) rw0 := by
    intro rw0 hrw0
    unfold remapUpRow3; rw [linEval_linSum]
    induction rw0 with
    | nil => simp [linEval]
    | cons p ps ih =>
      have hp : p.1 < 560 := hrw0 p (List.mem_cons_self ..)
      rw [List.map_cons, List.map_cons, List.sum_cons, linEval_cons, mul_add,
        ih (fun q hq ↦ hrw0 q (List.mem_cons_of_mem _ hq))]
      congr 1; dsimp only; rw [dite_eq_left hp, linEval_cons, linEval, add_zero]
      have hlt560 : tripleIdx3 (anti16 (tripleOf ⟨p.1, hp⟩).1) (anti16 (tripleOf ⟨p.1, hp⟩).2.1)
          (anti16 (tripleOf ⟨p.1, hp⟩).2.2) < 560 := by
        have hlt' := tripleOf_lt ⟨p.1, hp⟩
        exact tripleIdx3_lt_560 (anti16_injective.ne (ne_of_lt hlt'.1))
          (anti16_injective.ne (ne_of_lt (lt_trans hlt'.1 hlt'.2)))
          (anti16_injective.ne (ne_of_lt hlt'.2))
      have hyp : yPair3 r Flo Fup (560 + tripleIdx3 (anti16 (tripleOf ⟨p.1, hp⟩).1)
          (anti16 (tripleOf ⟨p.1, hp⟩).2.1) (anti16 (tripleOf ⟨p.1, hp⟩).2.2)) =
          yLo3 r Fup (tripleIdx3 (anti16 (tripleOf ⟨p.1, hp⟩).1)
          (anti16 (tripleOf ⟨p.1, hp⟩).2.1) (anti16 (tripleOf ⟨p.1, hp⟩).2.2)) := by
        unfold yPair3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      rw [hyp, hy_scale ⟨p.1, hp⟩]; ring
  have hmul := hremap row hlt
  rw [h0] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 9 (inv_ne_zero hP))

/-- 3-variable polarization soundness of `pairDeg3PolarRowY`! -/
theorem linEval_pairDeg3PolarRowY_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (face : Fin 4) (a b c0 : Fin 26) :
    linEval c (yPair3 r Flo Fup) (pairDeg3PolarRowY rSub face a b c0) = 0 := by
  classical
  let ea : Fin 26 → K := fun idx ↦ if idx = a then 1 else 0
  let eb : Fin 26 → K := fun idx ↦ if idx = b then 1 else 0
  let ec : Fin 26 → K := fun idx ↦ if idx = c0 then 1 else 0
  let xa : Fin 32 → K := linSolTorus r ea
  let xb : Fin 32 → K := linSolTorus r eb
  let xc : Fin 32 → K := linSolTorus r ec
  -- 7-point cubic polarization identity:
  -- `F(x+y+z) - F(x+y) - F(x+z) - F(y+z) + F(x) + F(y) + F(z) = ∑_{v0,v1,v2 distinct} F_{v0,v1,v2} x_{v0} y_{v1} z_{v2}`!
  have hpol3 : ∀ (P : MvPolynomial (Vertex 4) K), homogSqPart 3 P = P →
      ∀ (i : Fin 5) (side : Bool),
        eval (faceEval (linSolTorus r (ea + eb + ec)) i side) P -
        eval (faceEval (linSolTorus r (ea + eb)) i side) P -
        eval (faceEval (linSolTorus r (ea + ec)) i side) P -
        eval (faceEval (linSolTorus r (eb + ec)) i side) P +
        eval (faceEval xa i side) P + eval (faceEval xb i side) P + eval (faceEval xc i side) P =
        ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16,
          if v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 then
            P.coeff (sqExp ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4))) *
              (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
          else 0 := by
    intro P hP i side
    have hadd : ∀ e1 e2 w, linSolTorus r (e1 + e2) w = linSolTorus r e1 w + linSolTorus r e2 w := fun e1 e2 w ↦ by
      have hu := linSolTorus_unique (r := r) (x := fun w ↦ linSolTorus r e1 w + linSolTorus r e2 w)
        (fun j ↦ by simp only [mul_add, Finset.sum_add_distrib, linSolTorus_lower_face, add_zero])
        (by simp only [mul_add, Finset.sum_add_distrib, linSolTorus_upper0_face, add_zero])
      have hinit : (fun idx : Fin 26 ↦ linSolTorus r e1 (initBit idx) + linSolTorus r e2 (initBit idx)) = e1 + e2 := by
        funext idx; simp [linSolTorus_init]
      rw [hinit] at hu; exact (congrFun hu w).symm
    conv_lhs => rw [← hP, homogSqPart_three_eq_sum_triples]
    simp only [map_sum, map_mul, eval_C, eval_X, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin 560,
        let t := tripleOf k
        let f (e : Fin 26 → K) := linSolTorus r e (insertBit t.1 i side) *
          linSolTorus r e (insertBit t.2.1 i side) * linSolTorus r e (insertBit t.2.2 i side)
        cubicCoeffs P k * f (ea + eb + ec) - cubicCoeffs P k * f (ea + eb) -
        cubicCoeffs P k * f (ea + ec) - cubicCoeffs P k * f (eb + ec) +
        cubicCoeffs P k * (xa (insertBit t.1 i side) * xa (insertBit t.2.1 i side) * xa (insertBit t.2.2 i side)) +
        cubicCoeffs P k * (xb (insertBit t.1 i side) * xb (insertBit t.2.1 i side) * xb (insertBit t.2.2 i side)) +
        cubicCoeffs P k * (xc (insertBit t.1 i side) * xc (insertBit t.2.1 i side) * xc (insertBit t.2.2 i side)) =
        ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16,
          if (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1) ∧
             ({v0, v1, v2} : Finset (Fin 16)) = {t.1, t.2.1, t.2.2} then
            P.coeff (sqExp ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4))) *
              (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
          else 0 := by
      intro k; dsimp only
      set u0 := (tripleOf k).1; set u1 := (tripleOf k).2.1; set u2 := (tripleOf k).2.2
      have hlt := tripleOf_lt k
      have h01 : u0 ≠ u1 := ne_of_lt hlt.1
      have h02 : u0 ≠ u2 := ne_of_lt (lt_trans hlt.1 hlt.2)
      have h12 : u1 ≠ u2 := ne_of_lt hlt.2
      have hrhs : (∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16,
          if (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1) ∧ ({v0, v1, v2} : Finset (Fin 16)) = {u0, u1, u2} then
            P.coeff (sqExp ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4))) *
              (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
          else 0) =
        ∑ v0 ∈ ({u0, u1, u2} : Finset (Fin 16)), ∑ v1 ∈ ({u0, u1, u2} : Finset (Fin 16)),
        ∑ v2 ∈ ({u0, u1, u2} : Finset (Fin 16)),
          if v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 then
            cubicCoeffs P k * (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
          else 0 := by
        have hsub : ({u0, u1, u2} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
        have hm3 : ∀ v0 v1 v2 : Fin 16, (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1) →
            (({v0, v1, v2} : Finset (Fin 16)) = {u0, u1, u2} ↔
              v0 ∈ ({u0, u1, u2} : Finset (Fin 16)) ∧ v1 ∈ ({u0, u1, u2} : Finset (Fin 16)) ∧ v2 ∈ ({u0, u1, u2} : Finset (Fin 16))) := by
          intro v0 v1 v2 hd; constructor
          · intro he; exact ⟨he ▸ by simp, he ▸ by simp, he ▸ by simp⟩
          · rintro ⟨m0, m1, m2⟩
            have hss : ({v0, v1, v2} : Finset (Fin 16)) ⊆ {u0, u1, u2} := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hc3a : ({v0, v1, v2} : Finset (Fin 16)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hd.1.symm, hd.2.1.symm]), Finset.card_pair hd.2.2.symm]
            have hc3b : ({u0, u1, u2} : Finset (Fin 16)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
            exact Finset.eq_of_subset_of_card_le hss (by omega)
        refine Finset.sum_subset hsub (fun v0 _ hv0 ↦ Finset.sum_eq_zero fun v1 _ ↦ Finset.sum_eq_zero fun v2 _ ↦
          ite_eq_right fun ⟨hd, he⟩ ↦ hv0 ((hm3 v0 v1 v2 hd).mp he).1) |>.symm.trans (Finset.sum_congr rfl fun v0 hv0 ↦ ?_)
        refine Finset.sum_subset hsub (fun v1 _ hv1 ↦ Finset.sum_eq_zero fun v2 _ ↦
          ite_eq_right fun ⟨hd, he⟩ ↦ hv1 ((hm3 v0 v1 v2 hd).mp he).2.1) |>.symm.trans (Finset.sum_congr rfl fun v1 hv1 ↦ ?_)
        refine Finset.sum_subset hsub (fun v2 _ hv2 ↦
          ite_eq_right fun ⟨hd, he⟩ ↦ hv2 ((hm3 v0 v1 v2 hd).mp he).2.2) |>.symm.trans (Finset.sum_congr rfl fun v2 hv2 ↦ ?_)
        by_cases hd : v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1
        · have heq := (hm3 v0 v1 v2 hd).mpr ⟨hv0, hv1, hv2⟩
          have hfin : ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4)) = {vtx u0, vtx u1, vtx u2} := by
            have := congrArg (Finset.image vtx) heq; simpa [Finset.image_insert, Finset.image_singleton] using this
          simp [hd, heq, hfin, cubicCoeffs, u0, u1, u2]
        · simp [hd]
      rw [hrhs]
      simp only [hadd,
        Finset.sum_insert (by simp [h01, h02] : u0 ∉ ({u1, u2} : Finset (Fin 16))),
        Finset.sum_pair h12, h01, h02, h12, h01.symm, h02.symm, h12.symm,
        ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false,
        add_zero, zero_add]
      change _ = _
      ring
    have hlhs_eq : (∑ k : Fin 560,
        (cubicCoeffs P k * (faceEval (linSolTorus r (ea + eb + ec)) i side (vtx (tripleOf k).1) *
            faceEval (linSolTorus r (ea + eb + ec)) i side (vtx (tripleOf k).2.1) *
            faceEval (linSolTorus r (ea + eb + ec)) i side (vtx (tripleOf k).2.2)) -
         cubicCoeffs P k * (faceEval (linSolTorus r (ea + eb)) i side (vtx (tripleOf k).1) *
            faceEval (linSolTorus r (ea + eb)) i side (vtx (tripleOf k).2.1) *
            faceEval (linSolTorus r (ea + eb)) i side (vtx (tripleOf k).2.2)) -
         cubicCoeffs P k * (faceEval (linSolTorus r (ea + ec)) i side (vtx (tripleOf k).1) *
            faceEval (linSolTorus r (ea + ec)) i side (vtx (tripleOf k).2.1) *
            faceEval (linSolTorus r (ea + ec)) i side (vtx (tripleOf k).2.2)) -
         cubicCoeffs P k * (faceEval (linSolTorus r (eb + ec)) i side (vtx (tripleOf k).1) *
            faceEval (linSolTorus r (eb + ec)) i side (vtx (tripleOf k).2.1) *
            faceEval (linSolTorus r (eb + ec)) i side (vtx (tripleOf k).2.2)) +
         cubicCoeffs P k * (faceEval xa i side (vtx (tripleOf k).1) *
            faceEval xa i side (vtx (tripleOf k).2.1) * faceEval xa i side (vtx (tripleOf k).2.2)) +
         cubicCoeffs P k * (faceEval xb i side (vtx (tripleOf k).1) *
            faceEval xb i side (vtx (tripleOf k).2.1) * faceEval xb i side (vtx (tripleOf k).2.2)) +
         cubicCoeffs P k * (faceEval xc i side (vtx (tripleOf k).1) *
            faceEval xc i side (vtx (tripleOf k).2.1) * faceEval xc i side (vtx (tripleOf k).2.2)))) =
      ∑ k : Fin 560, ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16,
        if (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1) ∧ ({v0, v1, v2} : Finset (Fin 16)) = {(tripleOf k).1, (tripleOf k).2.1, (tripleOf k).2.2} then
          P.coeff (sqExp ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4))) *
            (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
        else 0 := Finset.sum_congr rfl fun k _ ↦ by simpa [faceEval, vtxBit_vtx] using hterm k
    rw [hlhs_eq, Finset.sum_comm]
    conv_lhs => arg 2; ext v0; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext v0; arg 2; ext v1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v0 _ ↦ Finset.sum_congr rfl fun v1 _ ↦ Finset.sum_congr rfl fun v2 _ ↦ ?_
    by_cases hd : v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1
    · rw [ite_eq_left hd]
      have hsort := sort3_spec v0 v1 v2 hd.1.symm hd.2.1.symm hd.2.2.symm
      let k0 : Fin 560 := ⟨tripleIdx3 v0 v1 v2, tripleIdxSorted_lt_560 hsort.1 hsort.2.1⟩
      have hk0 : ({(tripleOf k0).1, (tripleOf k0).2.1, (tripleOf k0).2.2} : Finset (Fin 16)) = {v0, v1, v2} := by
        dsimp only [k0, tripleIdx3]; rw [tripleOf_tripleIdxSorted hsort.1 hsort.2.1]; exact hsort.2.2
      rw [Finset.sum_eq_single k0]
      · simp [hd, hk0.symm]
      · intro k _ hne; refine ite_eq_right fun ⟨_, heq⟩ ↦ hne (tripleOf_eq_of_set_eq (heq.symm.trans hk0.symm))
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    · rw [ite_eq_right hd]; exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hd h.1
  -- Combine 7 `pairConsecDefect = 0` calls!
  have hcomb : pairConsecDefect r Flo Fup (ea + eb + ec) face - pairConsecDefect r Flo Fup (ea + eb) face -
      pairConsecDefect r Flo Fup (ea + ec) face - pairConsecDefect r Flo Fup (eb + ec) face +
      pairConsecDefect r Flo Fup ea face + pairConsecDefect r Flo Fup eb face + pairConsecDefect r Flo Fup ec face = 0 := by
    rw [hdef, hdef, hdef, hdef, hdef, hdef, hdef]; ring
  unfold pairConsecDefect at hcomb; dsimp only at hcomb
  have hre : ∀ (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 l6 l7 m1 m2 m3 m4 m5 m6 m7 rf : K),
      (u1 - v1 + rf * (l1 - m1)) - (u2 - v2 + rf * (l2 - m2)) - (u3 - v3 + rf * (l3 - m3)) -
      (u4 - v4 + rf * (l4 - m4)) + (u5 - v5 + rf * (l5 - m5)) + (u6 - v6 + rf * (l6 - m6)) +
      (u7 - v7 + rf * (l7 - m7)) =
      (u1 - u2 - u3 - u4 + u5 + u6 + u7) - (v1 - v2 - v3 - v4 + v5 + v6 + v7) +
      rf * ((l1 - l2 - l3 - l4 + l5 + l6 + l7) - (m1 - m2 - m3 - m4 + m5 + m6 + m7)) := by intros; ring
  rw [hre, hpol3 Fup hUp face.castSucc true, hpol3 Fup hUp face.succ true,
      hpol3 Flo hLo face.castSucc false, hpol3 Flo hLo face.succ false] at hcomb
  -- Evaluate `pairDeg3PolarRowY` and match term-for-term!
  have hmk : ∀ (offset : ℕ) (P : MvPolynomial (Vertex 4) K) (mult : FPoly) (i : Fin 5) (side : Bool),
      (∀ k < 560, yPair3 r Flo Fup (offset + k) = yLo3 r P k) →
      let gc := gradCache rSub
      let faceEnt (x : Fin 32 → FPoly) := (List.finRange 16).filterMap fun v ↦
        let val := x (insertBitFast v i side)
        if fpolyEmpty val then none else some (v, fastPmul (gc.get v) val)
      let terms := (faceEnt (linSolSymOfCache gc a)).flatMap fun (v0, w0) ↦
        (faceEnt (linSolSymOfCache gc b)).flatMap fun (v1, w1) ↦
          if v1 == v0 then []
          else
            let w01 := fastPmul mult (fastPmul w0 w1)
            (faceEnt (linSolSymOfCache gc c0)).filterMap fun (v2, w2) ↦
              if (v2 == v0) || (v2 == v1) then none
              else some [(offset + tripleIdx3 v0 v1 v2, fastPmul w01 w2)]
      (terms.map (linEval c (yPair3 r Flo Fup))).sum =
      FPoly.eval mult c * ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16,
        if v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 then
          P.coeff (sqExp ({vtx v0, vtx v1, vtx v2} : Finset (Vertex 4))) *
            (xa (insertBit v0 i side) * xb (insertBit v1 i side) * xc (insertBit v2 i side))
        else 0 := by
    intro offset P mult i side hyoff
    dsimp only
    have hflat : ∀ {α β : Type} (ls : List α) (g : α → List β) (f : β → K),
        ((ls.flatMap g).map f).sum = (ls.map fun x ↦ ((g x).map f).sum).sum := by
      intro α β ls g f; induction ls with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have hfold : ∀ (x : Fin 32 → FPoly) (f : Fin 16 → FPoly → K),
        (∀ v p, FPoly.eval p c = 0 → f v p = 0) →
        (((List.finRange 16).filterMap fun v ↦
            let val := x (insertBitFast v i side)
            if fpolyEmpty val then none else some (v, fastPmul ((gradCache rSub).get v) val)).map fun p ↦ f p.1 p.2).sum =
        ∑ v : Fin 16, f v (fastPmul ((gradCache rSub).get v) (x (insertBitFast v i side))) := by
      intro x f hf0
      have hfm : ∀ ls : List (Fin 16),
          ((ls.filterMap fun v ↦ let val := x (insertBitFast v i side); if fpolyEmpty val then none else some (v, fastPmul ((gradCache rSub).get v) val)).map fun p ↦ f p.1 p.2).sum =
          (ls.map fun v ↦ f v (fastPmul ((gradCache rSub).get v) (x (insertBitFast v i side)))).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons v vs ih =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          split_ifs with he
          · rw [hf0 v _ (by rw [eval_fastPmul, eval_eq_zero_of_fpolyEmpty he c, mul_zero]), zero_add, ih]
          · simp [ih]
      rw [hfm, ← Fin.sum_univ_def]
    rw [hflat]
    rw [hfold (linSolSymOfCache (gradCache rSub) a)
      (fun v0 p0 ↦ ((((List.finRange 16).filterMap fun v ↦
        let val := linSolSymOfCache (gradCache rSub) b (insertBitFast v i side)
        if fpolyEmpty val then none else some (v, fastPmul ((gradCache rSub).get v) val)).flatMap fun x ↦
          if x.1 == v0 then []
          else
            let w01 := fastPmul mult (fastPmul p0 x.2)
            ((List.finRange 16).filterMap fun v ↦
              let val := linSolSymOfCache (gradCache rSub) c0 (insertBitFast v i side)
              if fpolyEmpty val then none else some (v, fastPmul ((gradCache rSub).get v) val)).filterMap fun y ↦
                if (y.1 == v0) || (y.1 == x.1) then none
                else some [(offset + tripleIdx3 v0 x.1 y.1, fastPmul w01 y.2)]).map (linEval c (yPair3 r Flo Fup))).sum)
      (fun v0 p0 hp0 ↦ by
        rw [hflat]; refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨⟨v1, p1⟩, _, rfl⟩ := List.mem_map.mp hx; split_ifs
        · rfl
        · refine List.sum_eq_zero fun z hz ↦ ?_
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hz
          obtain ⟨⟨v2, p2⟩, _, hs⟩ := List.mem_filterMap.mp hr0
          by_cases h2 : ((v2 == v0) || (v2 == v1)) = true
          · simp only [h2, ite_true] at hs; simp at hs
          · simp only [h2] at hs
            have hr0_eq := Option.some.inj hs; rw [← hr0_eq]; simp [linEval, eval_fastPmul, hp0])]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v0 _ ↦ ?_
    rw [hflat]
    rw [hfold (linSolSymOfCache (gradCache rSub) b)
      (fun v1 p1 ↦ ((if v1 == v0 then []
        else
          let w01 := fastPmul mult (fastPmul (fastPmul ((gradCache rSub).get v0)
            (linSolSymOfCache (gradCache rSub) a (insertBitFast v0 i side))) p1)
          ((List.finRange 16).filterMap fun v ↦
            let val := linSolSymOfCache (gradCache rSub) c0 (insertBitFast v i side)
            if fpolyEmpty val then none else some (v, fastPmul ((gradCache rSub).get v) val)).filterMap fun y ↦
              if (y.1 == v0) || (y.1 == v1) then none
              else some [(offset + tripleIdx3 v0 v1 y.1, fastPmul w01 y.2)]).map (linEval c (yPair3 r Flo Fup))).sum)
      (fun v1 p1 hp1 ↦ by
        split_ifs
        · rfl
        · refine List.sum_eq_zero fun z hz ↦ ?_
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hz
          obtain ⟨⟨v2, p2⟩, _, hs⟩ := List.mem_filterMap.mp hr0
          by_cases h2 : ((v2 == v0) || (v2 == v1)) = true
          · simp only [h2, ite_true] at hs; simp at hs
          · simp only [h2] at hs
            have hr0_eq := Option.some.inj hs; rw [← hr0_eq]; simp [linEval, eval_fastPmul, hp1])]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v1 _ ↦ ?_
    by_cases h10 : v1 = v0
    · subst h10; simp
    · simp only [beq_false_of_ne h10, Bool.false_eq_true, ite_false]
      have hfm2 : ∀ (ls : List (Fin 16 × FPoly)),
          ((ls.filterMap fun y ↦ if (y.1 == v0) || (y.1 == v1) then none
              else some [(offset + tripleIdx3 v0 v1 y.1, fastPmul (fastPmul mult (fastPmul
                (fastPmul ((gradCache rSub).get v0) (linSolSymOfCache (gradCache rSub) a (insertBitFast v0 i side)))
                (fastPmul ((gradCache rSub).get v1) (linSolSymOfCache (gradCache rSub) b (insertBitFast v1 i side))))) y.2)]).map
            (linEval c (yPair3 r Flo Fup))).sum =
          (ls.map fun y ↦ if y.1 = v0 ∨ y.1 = v1 then 0
            else FPoly.eval mult c *
              (FPoly.eval (fastPmul ((gradCache rSub).get v0) (linSolSymOfCache (gradCache rSub) a (insertBitFast v0 i side))) c *
               FPoly.eval (fastPmul ((gradCache rSub).get v1) (linSolSymOfCache (gradCache rSub) b (insertBitFast v1 i side))) c *
               FPoly.eval y.2 c) * yPair3 r Flo Fup (offset + tripleIdx3 v0 v1 y.1)).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons p ps ih =>
          rcases p with ⟨v2, w2⟩; simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases h2 : v2 = v0 ∨ v2 = v1
          · have hb2 : ((v2 == v0) || (v2 == v1)) = true := by rcases h2 with rfl | rfl <;> simp
            simp only [hb2, ite_true, h2, zero_add, ih]
          · push Not at h2
            have hb2 : ((v2 == v0) || (v2 == v1)) = false := by simp [beq_false_of_ne h2.1, beq_false_of_ne h2.2]
            simp only [hb2, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, ih]
            rw [ite_eq_right (show ¬ (v2 = v0 ∨ v2 = v1) by tauto)]
            simp only [linEval, add_zero, eval_fastPmul]; ring
      rw [hfm2]
      rw [hfold (linSolSymOfCache (gradCache rSub) c0)
        (fun v2 p2 ↦ if v2 = v0 ∨ v2 = v1 then 0
          else FPoly.eval mult c *
            (FPoly.eval (fastPmul ((gradCache rSub).get v0) (linSolSymOfCache (gradCache rSub) a (insertBitFast v0 i side))) c *
             FPoly.eval (fastPmul ((gradCache rSub).get v1) (linSolSymOfCache (gradCache rSub) b (insertBitFast v1 i side))) c *
             FPoly.eval p2 c) * yPair3 r Flo Fup (offset + tripleIdx3 v0 v1 v2))
        (fun v2 p2 hp2 ↦ by split_ifs <;> simp [hp2]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v2 _ ↦ ?_
      by_cases h2 : v2 = v0 ∨ v2 = v1
      · have hnot : ¬ (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1) := by tauto
        rw [ite_eq_left h2, ite_eq_right hnot, mul_zero]
      · push Not at h2
        have hd : v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 := ⟨h10, h2.1, h2.2⟩
        rw [ite_eq_right (show ¬ (v2 = v0 ∨ v2 = v1) by tauto), ite_eq_left hd]
        have hlt560 : tripleIdx3 v0 v1 v2 < 560 := tripleIdx3_lt_560 (Ne.symm h10) h2.1.symm h2.2.symm
        rw [hyoff _ hlt560, yLo3_tripleIdx3 P (Ne.symm h10) h2.1.symm h2.2.symm]
        have hgc : ∀ u : Fin 16, FPoly.eval ((gradCache rSub).get u) c = segreGrad r u := fun u ↦ by
          simp only [gradCache, Vec16.get_ofFn, eval_segreGradSym]
          rw [show (fun m ↦ FPoly.eval (rSub m) c) = r from funext hrSub]
        simp only [eval_fastPmul, hgc, insertBitFast_eq, eval_linSolSymOfCache hrSub]
        have hg0 := pSegreGrad_ne_zero hr v0; have hg1 := pSegreGrad_ne_zero hr v1; have hg2 := pSegreGrad_ne_zero hr v2
        change _ = FPoly.eval mult c * _
        field_simp
        simp only [xa, xb, xc, ea, eb, ec]; ring
  unfold pairDeg3PolarRowY
  rw [linEval_linSum, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append,
      hmk 0 Flo (rSub face) face.castSucc false (fun k hk ↦ by simp [yPair3, hk]),
      hmk 0 Flo (pscale (-1, []) (rSub face)) face.succ false (fun k hk ↦ by simp [yPair3, hk]),
      hmk 560 Fup [(1, [])] face.castSucc true (fun k hk ↦ by unfold yPair3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp),
      hmk 560 Fup [(-1, [])] face.succ true (fun k hk ↦ by unfold yPair3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp)]
  rw [eval_pscale, hrSub]
  simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_one, Int.cast_neg, Int.cast_one]
  linear_combination hcomb

theorem linEval_d3PairInitRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (s : D3PairInitSpec) :
    linEval c (yPair3 r Flo Fup) (d3PairInitRow rSub s) = 0 := by
  have hma : ∀ F : MvPolynomial (Vertex 4) K, homogSqPart 3 F = F → ∀ v, F.degreeOf v ≤ 1 := by
    intro F hF
    rw [← hF]
    exact GlobalO1.degreeOf_homogSqPart_le_one 3 F
  have hLoMA := hma Flo hLo; have hUpMA := hma Fup hUp
  have hrInvSub : ∀ i : Fin 4, FPoly.eval (rSubInv rSub i) c = (∏ j : Fin 4, r j) * (r i)⁻¹ := by
    intro i; fin_cases i <;>
      (dsimp [rSubInv]; rw [eval_fastPmul, eval_fastPmul, hrSub, hrSub, hrSub, Fin.prod_univ_four];
       field_simp [hr 0, hr 1, hr 2, hr 3])
  have hrInv_ne : ∀ i : Fin 4, (∏ j : Fin 4, r j) * (r i)⁻¹ ≠ 0 := fun i ↦
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hr j) (inv_ne_zero (hr i))
  cases s with
  | loCond1 idx a b =>
    rw [d3PairInitRow, linEval_yPair3_lo c r Flo Fup _ ((linEval_ruleCond12_lt560 rSub idx).1 a b)]
    exact linEval_ruleCond1Row3_eq_zero hr hrSub hLoMA hUpMA hdef idx a b
  | loCond2 idx a u1 u2 =>
    rw [d3PairInitRow, linEval_yPair3_lo c r Flo Fup _ ((linEval_ruleCond12_lt560 rSub idx).2 a u1 u2)]
    exact linEval_ruleCond2Row3_eq_zero hr hrSub hLoMA hUpMA hdef idx a u1 u2
  | upCond1 idx a b =>
    exact linEval_remapUpRow3 hr hrSub hLo hUp hdef _ ((linEval_ruleCond12_lt560 (rSubInv rSub) idx).1 a b)
      fun Flo' Fup' hL' hU' hd' ↦ linEval_ruleCond1Row3_eq_zero hrInv_ne hrInvSub (hma Flo' hL') (hma Fup' hU') hd' idx a b
  | upCond2 idx a u1 u2 =>
    exact linEval_remapUpRow3 hr hrSub hLo hUp hdef _ ((linEval_ruleCond12_lt560 (rSubInv rSub) idx).2 a u1 u2)
      fun Flo' Fup' hL' hU' hd' ↦ linEval_ruleCond2Row3_eq_zero hrInv_ne hrInvSub (hma Flo' hL') (hma Fup' hU') hd' idx a u1 u2
  | polar face a b c0 =>
    exact linEval_pairDeg3PolarRowY_eq_zero hr hrSub hLo hUp hdef face a b c0

/-- **Master 1120-Col Full-Rank Degree-3 Pair Chart Theorem (`Flo = 0 ∧ Fup = 0`):** -/
theorem pair_deg3_eq_zero_of_cert {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    {nInit totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {initChunks : List (List (ℕ × D3PairInitSpec × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards (d3PairInitRow rSub) ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree 1120 bank guards [] revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    Flo = 0 ∧ Fup = 0 := by
  have hall := eq_zero_of_bankCert hguards (fun _ h ↦ by simp at h)
    (linEval_d3PairInitRow_eq_zero hr hrSub hLo hUp hdef) hcov hinit hsteps htri hbound
  exact ⟨homogSqPart_three_eq_zero_of_yLo3 hr hLo (fun k hk ↦ by simpa [yPair3, hk] using hall k (by omega)),
         homogSqPart_three_eq_zero_of_yLo3 hr hUp (fun k hk ↦ by
           have h := hall (560 + k) (by omega)
           unfold yPair3 at h; rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
           simpa using h)⟩

/-- **Master 1119/1120-Col Sign-Corner Degree-3 Chart Theorem (`yLo3 r Flo 559 = 0 → Flo = 0 ∧ Fup = 0`):** -/
theorem pair_deg3_eq_zero_of_col559_cert {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 r Flo 559 = 0)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    {nInit totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {initChunks : List (List (ℕ × D3PairInitSpec × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards (d3PairInitRow rSub) ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree 1120 bank guards [559] revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    Flo = 0 ∧ Fup = 0 := by
  have hfree : ∀ col ∈ ([559] : List ℕ), yPair3 r Flo Fup col = 0 := by
    intro col hcol; rw [List.mem_singleton.mp hcol]; simp [yPair3, h559]
  have hall := eq_zero_of_bankCert hguards hfree
    (linEval_d3PairInitRow_eq_zero hr hrSub hLo hUp hdef) hcov hinit hsteps htri hbound
  exact ⟨homogSqPart_three_eq_zero_of_yLo3 hr hLo (fun k hk ↦ by simpa [yPair3, hk] using hall k (by omega)),
         homogSqPart_three_eq_zero_of_yLo3 hr hUp (fun k hk ↦ by
           have h := hall (560 + k) (by omega)
           unfold yPair3 at h; rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
           simpa using h)⟩

end Degree3Rows

/-! ## 4. Universal `QSign` Edge-Section Obstruction (`edgeSectionMinorsZero_QSign`) -/

section QSignObstruction

/-- Direct `QuadExt` evaluation formula for `QSign s κ` (zero-Möbius specialization of `SignCornerE1`). -/
private theorem eval_QSign_eq_prod_snd {K : Type*} [CommRing K]
    (s : Fin 4 → Bool) (κ : K) (f : Vertex 4 → K) :
    eval f (QSign s κ) =
      (∏ v : Vertex 4,
        ((1 : QuadExt K κ) + QuadExt.s * QuadExt.ofR (signGrad s v * f v))).snd := by
  classical
  have hprod :
      (∏ v : Vertex 4, ((1 : QuadExt K κ) + QuadExt.s * QuadExt.ofR (signGrad s v * f v))) =
      ∑ S : Finset (Vertex 4),
        (QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ v ∈ S, signGrad s v * f v) := by
    have hcomm : ∀ v : Vertex 4,
        ((1 : QuadExt K κ) + QuadExt.s * QuadExt.ofR (signGrad s v * f v)) =
        QuadExt.s * QuadExt.ofR (signGrad s v * f v) + 1 := fun _ ↦ add_comm _ _
    rw [Finset.prod_congr rfl fun v _ ↦ hcomm v, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [hprod, QuadExt.sum_snd]
  have hQ : QSign s κ = ∑ S : Finset (Vertex 4),
      C ((QSign s κ).coeff (sqExp S)) * ∏ v ∈ S, X v := eq_sum_sqExp_of_multiaffine (degreeOf_QSign_le_one s κ)
  conv_lhs => rw [hQ]; simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcQ : (QSign s κ).coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ v ∈ S, signGrad s v else 0 := by
    have h0 := congrArg (fun P ↦ P.coeff (sqExp S)) (mobiusTransform_zero (degreeOf_QSign_le_one s κ))
    -- Compute directly from `QSign`:
    classical
    simp only [QSign, coeff_sum, coeff_C_mul]
    have hterm : ∀ r ∈ Finset.range 8,
        κ ^ r * (elemSymSign (R := K) s (2 * r + 1)).coeff (sqExp S) =
          if S.card = 2 * r + 1 then κ ^ r * ∏ v ∈ S, signGrad s v else 0 := by
      intro r _; unfold elemSymSign; rw [coeff_sum]
      have ht : ∀ T ∈ (Finset.univ : Finset (Vertex 4)).powersetCard (2 * r + 1),
          (∏ v ∈ T, (C (signGrad (R := K) s v) * X v)).coeff (sqExp S) =
            if T = S then ∏ v ∈ S, signGrad s v else 0 := by
        intro T _; rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
        by_cases h : T = S
        · subst h; simp
        · rw [ite_eq_right (fun heq ↦ h (sqExp_injective heq)), ite_eq_right h, mul_zero]
      rw [Finset.sum_congr rfl ht]
      by_cases hd : S.card = 2 * r + 1
      · rw [ite_eq_left hd, Finset.sum_eq_single S]
        · simp
        · intro T _ hne; exact ite_eq_right hne
        · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hd⟩) hnot
      · rw [ite_eq_right hd, Finset.sum_eq_zero (fun T hT ↦ ite_eq_right (fun h : T = S ↦ hd (by rw [← h]; exact (Finset.mem_powersetCard.mp hT).2))), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hle : S.card ≤ 16 := (Finset.card_le_univ S).trans (by decide)
    by_cases hodd : S.card % 2 = 1
    · rw [ite_eq_left hodd, Finset.sum_eq_single (S.card / 2)]
      · rw [ite_eq_left (by omega)]
      · intro r _ hne; exact ite_eq_right (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hodd]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  rw [hcQ]
  by_cases hodd : S.card % 2 = 1
  · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
    rw [ite_eq_left hodd]
    conv_rhs => rw [hcard, QuadExt.s_pow_odd]
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add, Finset.prod_mul_distrib]
    ring
  · have hcard : S.card = 2 * (S.card / 2) := by omega
    rw [ite_eq_right hodd, zero_mul]
    conv_rhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]

/-- **Universal Edge-Section Minor Obstruction for `QSign s κ`:**
For EVERY sign corner `s : Fin 4 → Bool`, EVERY `κ : K`, and EVERY direction-0 edge `w : Vertex 3`,
all four `3 × 3` minors of `edgeCoeffs 0 w (QSign s κ)` vanish identically! -/
theorem edgeSectionMinorsZero_QSign {K : Type*} [Field K]
    (s : Fin 4 → Bool) (κ : K) (w : Vertex 3) :
    EdgeSectionMinorsZero (QSign s κ) 0 w := by
  classical
  let u0 : Vertex 4 := Fin.insertNth 0 false w
  let u1 : Vertex 4 := Fin.insertNth 0 true w
  have hu01 : u0 ≠ u1 := fun h ↦ by
    have := congrFun h 0; simp [u0, u1] at this
  let s0 : K := signGrad s u0
  let s1 : K := signGrad s u1
  -- For EVERY off-edge assignment `f`, `edgeCoeffs 0 w (QSign s κ) f` has proportional cols (0,3) and (1,2)!
  have hcoeffs : ∀ f : Vertex 4 → K, ∃ A B : K,
      edgeCoeffs 0 w (QSign s κ) f = ![B * κ * s0 * s1, A * s0, A * s1, B] := by
    intro f
    let P_rest : QuadExt K κ :=
      ∏ v ∈ (Finset.univ : Finset (Vertex 4)) \ {u0, u1},
        ((1 : QuadExt K κ) + QuadExt.s * QuadExt.ofR (signGrad s v * f v))
    refine ⟨P_rest.fst, P_rest.snd, ?_⟩
    have hev : ∀ x y : K,
        bil (edgeCoeffs 0 w (QSign s κ) f) x y =
        (P_rest.snd * κ * s0 * s1) * x * y + (P_rest.fst * s0) * x + (P_rest.fst * s1) * y + P_rest.snd := by
      intro x y
      have hbe := (edgeBilinear_eval 0 w (QSign s κ) (degreeOf_QSign_le_one s κ u0)
        (degreeOf_QSign_le_one s κ u1)).1 f ![x, y]
      have hre : eval (replaceEdge 0 w f ![x, y]) (QSign s κ) =
          (P_rest.snd * κ * s0 * s1) * x * y + (P_rest.fst * s0) * x + (P_rest.fst * s1) * y + P_rest.snd := by
        rw [eval_QSign_eq_prod_snd]
        have hsplit : (Finset.univ : Finset (Vertex 4)) =
            {u0, u1} ∪ ((Finset.univ : Finset (Vertex 4)) \ {u0, u1}) := by
          ext v; simp
        have hdisj : Disjoint ({u0, u1} : Finset (Vertex 4)) ((Finset.univ : Finset (Vertex 4)) \ {u0, u1}) :=
          Finset.disjoint_sdiff
        rw [hsplit, Finset.prod_union hdisj, Finset.prod_pair hu01]
        have hrest : (∏ v ∈ (Finset.univ : Finset (Vertex 4)) \ {u0, u1},
            ((1 : QuadExt K κ) + QuadExt.s * QuadExt.ofR (signGrad s v * replaceEdge 0 w f ![x, y] v))) = P_rest := by
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hnot : v ≠ u0 ∧ v ≠ u1 := by simpa [Finset.mem_sdiff, not_or] using hv
          have hrep : replaceEdge 0 w f ![x, y] v = f v := by
            unfold replaceEdge; simp [u0, u1] at hnot; simp [hnot.1, hnot.2]
          rw [hrep]
        have h0 : replaceEdge 0 w f ![x, y] u0 = x := by simp [replaceEdge, u0]
        have h1 : replaceEdge 0 w f ![x, y] u1 = y := by simp [replaceEdge, u1]
        rw [hrest, h0, h1]
        simp only [QuadExt.mul_snd, QuadExt.mul_fst, QuadExt.add_fst, QuadExt.add_snd,
          QuadExt.one_fst, QuadExt.one_snd, QuadExt.s_fst, QuadExt.s_snd,
          QuadExt.ofR_fst, QuadExt.ofR_snd, s0, s1]
        ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbe
      rw [← hbe]; exact hre
    have h00 := hev 0 0; have h10 := hev 1 0; have h01 := hev 0 1; have h11 := hev 1 1
    simp only [bil] at h00 h10 h01 h11
    funext i; fin_cases i
    · change edgeCoeffs 0 w (QSign s κ) f 0 = P_rest.snd * κ * s0 * s1
      linear_combination h11 - h10 - h01 + h00
    · change edgeCoeffs 0 w (QSign s κ) f 1 = P_rest.fst * s0
      linear_combination h10 - h00
    · change edgeCoeffs 0 w (QSign s κ) f 2 = P_rest.fst * s1
      linear_combination h01 - h00
    · change edgeCoeffs 0 w (QSign s κ) f 3 = P_rest.snd
      linear_combination h00
  intro f
  obtain ⟨A0, B0, hc0⟩ := hcoeffs (f 0)
  obtain ⟨A1, B1, hc1⟩ := hcoeffs (f 1)
  obtain ⟨A2, B2, hc2⟩ := hcoeffs (f 2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [coefficientMinor, Matrix.det_fin_three, Matrix.of_apply,
      hc0, hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

end QSignObstruction

end IntegrableSystems.BHCC.GlobalO1Branch1
