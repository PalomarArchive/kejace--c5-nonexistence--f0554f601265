module

public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Data

/-!
# Pure-kernel Degree 2 & Degree 3 Jet Verification (`ZMod 3` + exact ℤ kernel + Veronese algebra)

Proves the third-jet normal form (`allminus_third_jet_normal_form_of_certs`) over any
`[Field K] [CharZero K]` from:
1. A `109 × 109` mod-3 inverse certificate for the degree-2 operator on the 109 dependent pairs,
   together with exact `ℤ` annihilation of the 11 kernel basis vectors `HBasisZ[0..10]` on those
   109 integer rows.
2. A `614 × 614` mod-3 inverse certificate for the joint degree-3 operator `[D_3 | B]` on the
   614 dependent columns (`559` triples excluding `(0,1,2)` + `55` forcing pairs `(a,b)` with
   `1 ≤ a ≤ b < 11`), together with exact `ℤ` annihilation of the 12 kernel vectors `(G, 0)` and
   `(N(H_r), R(e_r))` on those 614 integer rows.
3. Elementary Veronese algebra (`(m_0 u_b - m_b u_0)^2 = 0 → u = t m, w = (t^2/2) m`).

Zero `native_decide`, zero `sorry`, pure kernel reduction!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

set_option maxRecDepth 200000

open ZMod3Engine BlockVerify Deg23Data

/-! ## Canonical index lists and basic combinatorial facts -/

def allPairs16 : List (Nat × Nat) :=
  (List.range 16).flatMap fun a ↦
    ((List.range 16).filter (a < ·)).map fun b ↦ (a, b)

def allTriples16 : List (Nat × Nat × Nat) :=
  (List.range 16).flatMap fun a ↦
    ((List.range 16).filter (a < ·)).flatMap fun b ↦
      ((List.range 16).filter (b < ·)).map fun c ↦ (a, b, c)

def allParamPairs11 : List (Nat × Nat) :=
  (List.range 11).flatMap fun a ↦
    ((List.range 11).filter (a ≤ ·)).map fun b ↦ (a, b)

def depPairIndices : List Nat :=
  (List.range 120).filter fun j ↦ !freeHessianIdx.contains j

def depPairs16 : List (Nat × Nat) :=
  depPairIndices.map fun j ↦ allPairs16.getD j (0, 0)

def depTriples16 : List (Nat × Nat × Nat) := allTriples16.tail

def depParamPairs11 : List (Nat × Nat) := allParamPairs11.drop 11

theorem allPairs16_length : allPairs16.length = 120 := rfl
theorem allTriples16_length : allTriples16.length = 560 := rfl
theorem allParamPairs11_length : allParamPairs11.length = 66 := rfl
theorem depPairIndices_length : depPairIndices.length = 109 := rfl
theorem depPairs16_length : depPairs16.length = 109 := rfl
theorem depTriples16_length : depTriples16.length = 559 := rfl
theorem depParamPairs11_length : depParamPairs11.length = 55 := rfl

theorem allPairs16_lt : ∀ j : Fin 120,
    (allPairs16.getD j.val (0, 0)).1 < (allPairs16.getD j.val (0, 0)).2 ∧
    (allPairs16.getD j.val (0, 0)).2 < 16 := by
  have hall : allPairs16.all (fun (a, b) ↦ decide (a < b ∧ b < 16)) = true := rfl
  intro j
  have hj : j.val < allPairs16.length := by rw [allPairs16_length]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hj))

theorem allTriples16_lt : ∀ j : Fin 560,
    (allTriples16.getD j.val (0, 0, 0)).1 < (allTriples16.getD j.val (0, 0, 0)).2.1 ∧
    (allTriples16.getD j.val (0, 0, 0)).2.1 < (allTriples16.getD j.val (0, 0, 0)).2.2 ∧
    (allTriples16.getD j.val (0, 0, 0)).2.2 < 16 := by
  have hall : allTriples16.all (fun (a, b, c) ↦ decide (a < b ∧ b < c ∧ c < 16)) = true := rfl
  intro j
  have hj : j.val < allTriples16.length := by rw [allTriples16_length]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hj))

theorem allParamPairs11_lt : ∀ k : Fin 66,
    (allParamPairs11.getD k.val (0, 0)).1 ≤ (allParamPairs11.getD k.val (0, 0)).2 ∧
    (allParamPairs11.getD k.val (0, 0)).2 < 11 := by
  have hall : allParamPairs11.all (fun (a, b) ↦ decide (a ≤ b ∧ b < 11)) = true := rfl
  intro k
  have hk : k.val < allParamPairs11.length := by rw [allParamPairs11_length]; exact k.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hk))

theorem depPairs16_getD (k : Fin 109) :
    depPairs16.getD k.val (0, 0) = allPairs16.getD (depPairIndices.getD k.val 0) (0, 0) := by
  have hk : k.val < depPairIndices.length := by rw [depPairIndices_length]; exact k.isLt
  simp only [depPairs16, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

theorem depTriples16_getD (k : Fin 559) :
    depTriples16.getD k.val (0, 0, 0) = allTriples16.getD (k.val + 1) (0, 0, 0) := by
  unfold depTriples16
  have hne : allTriples16 ≠ [] := by
    intro h; have := allTriples16_length; rw [h] at this; simp at this
  obtain ⟨hd, tl, heq⟩ := List.exists_cons_of_ne_nil hne
  simp [heq]

theorem depParamPairs11_getD (k : Fin 55) :
    depParamPairs11.getD k.val (0, 0) = allParamPairs11.getD (k.val + 11) (0, 0) := by
  unfold depParamPairs11
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]

theorem allTriples16_inj : Function.Injective (fun j : Fin 560 ↦ allTriples16.getD j.val (0, 0, 0)) := by
  have hmono : (allTriples16.zip allTriples16.tail).all (fun (t1, t2) ↦
      decide (t1.1 * 256 + t1.2.1 * 16 + t1.2.2 < t2.1 * 256 + t2.2.1 * 16 + t2.2.2)) = true := rfl
  let key : Fin 560 → Nat := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    t.1 * 256 + t.2.1 * 16 + t.2.2
  have hstep1 : ∀ k : Fin 559, key ⟨k.val, by omega⟩ < key ⟨k.val + 1, by omega⟩ := by
    intro k
    have hlt_zip : k.val < (allTriples16.zip allTriples16.tail).length := by
      rw [List.length_zip, List.length_tail, allTriples16_length]; omega
    have hmem := List.all_eq_true.mp hmono _ (List.getElem_mem hlt_zip)
    have h1 : k.val < allTriples16.length := by rw [allTriples16_length]; omega
    have h2 : k.val + 1 < allTriples16.length := by rw [allTriples16_length]; omega
    have htail : allTriples16.tail[k.val]'(by rw [List.length_tail, allTriples16_length]; omega) =
        allTriples16[k.val + 1]'h2 := by simp
    simp only [List.getElem_zip, htail] at hmem
    have hget1 : allTriples16.getD k.val (0, 0, 0) = allTriples16[k.val]'h1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have hget2 : allTriples16.getD (k.val + 1) (0, 0, 0) = allTriples16[k.val + 1]'h2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    dsimp only [key]
    rw [hget1, hget2]
    exact of_decide_eq_true hmem
  have hsm : StrictMono key := by
    intro a b hab
    have hstep : ∀ n : Nat, ∀ ha : a.val + n + 1 < 560,
        key a < key ⟨a.val + n + 1, ha⟩ := by
      intro n; induction n with
      | zero => intro ha; exact hstep1 ⟨a.val, by omega⟩
      | succ n ih => intro ha; exact lt_trans (ih (by omega)) (hstep1 ⟨a.val + n + 1, by omega⟩)
    have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hb]; exact hstep (b.val - a.val - 1) (by omega)
  intro a b h
  exact hsm.injective (by dsimp only [key] at h ⊢; rw [h])

/-- Symmetric lookup of `HBasisZ[r]` at pair `(p, q)` (`0` if `p = q`). -/
def pairIndex16 (p q : Nat) : Nat :=
  let a := min p q
  let b := max p q
  a * (31 - a) / 2 + (b - a - 1)

theorem pairIndex16_spec : ∀ j : Fin 120,
    let p := allPairs16.getD j.val (0, 0)
    pairIndex16 p.1 p.2 = j.val ∧ pairIndex16 p.2 p.1 = j.val := by
  have hall : (allPairs16.zipIdx).all (fun ((p, q), j) ↦
      decide (pairIndex16 p q = j ∧ pairIndex16 q p = j)) = true := rfl
  intro j
  have hj : j.val < (allPairs16.zipIdx).length := by simp [allPairs16_length, j.isLt]
  have hmem := List.all_eq_true.mp hall _ (List.getElem_mem hj)
  have hj1 : j.val < allPairs16.length := by rw [allPairs16_length]; exact j.isLt
  simp only [List.getElem_zipIdx, Nat.zero_add] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
  exact of_decide_eq_true hmem

theorem pairIndex16_inv : ∀ p q : Fin 16, p.val < q.val →
    pairIndex16 p.val q.val < 120 ∧
    allPairs16.getD (pairIndex16 p.val q.val) (0, 0) = (p.val, q.val) := by
  have hall : allPairs16.all (fun (a, b) ↦ decide (a < 16 ∧ b < 16)) = true := rfl
  -- Direct single-pass check over `allPairs16` covering all `p < q < 16`:
  have hcov : ((List.range 16).all fun p ↦ (List.range 16).all fun q ↦
      !(p < q) || (pairIndex16 p q < 120 && allPairs16.getD (pairIndex16 p q) (0, 0) == (p, q))) = true := rfl
  intro p q hpq
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq] at hcov
  rcases hcov p.val (List.mem_range.mpr p.isLt) q.val (List.mem_range.mpr q.isLt) with hnot | hok
  · exact absurd hpq hnot
  · exact hok

def HEntryZ (r p q : Nat) : Int :=
  if p == q then 0 else (HBasisZ.getD r []).getD (pairIndex16 p q) 0

theorem HBasisZ_free : ∀ a b : Fin 11,
    (HBasisZ.getD a.val []).getD (freeHessianIdx.getD b.val 0) 0 =
      if a = b then 1 else 0 := by
  have hok : ((List.range 11).all fun a ↦ (List.range 11).all fun b ↦
      (HBasisZ.getD a []).getD (freeHessianIdx.getD b 0) 0 == (if a == b then 1 else 0)) = true := rfl
  intro a b
  simp only [List.all_eq_true, beq_iff_eq] at hok
  have h := hok a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
  by_cases hab : a = b
  · subst hab; simpa using h
  · have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    simpa [hab, hne] using h

theorem HBasisZ_mobius : ∀ j : Fin 120,
    ∑ a : Fin 11, mobiusU.getD a.val 0 * (HBasisZ.getD a.val []).getD j.val 0 =
      let p := allPairs16.getD j.val (0, 0)
      g4MaskZ p.1 + g4MaskZ p.2 := by
  have hok : ((List.range 120).all fun j ↦
      let p := allPairs16.getD j (0, 0)
      (List.range 11).foldl (fun acc a ↦ acc + mobiusU.getD a 0 * (HBasisZ.getD a []).getD j 0) 0 ==
        g4MaskZ p.1 + g4MaskZ p.2) = true := rfl
  intro j
  simp only [List.all_eq_true, beq_iff_eq] at hok
  have h := hok j.val (List.mem_range.mpr j.isLt)
  have hfold : ∀ (n : Nat) (f : Nat → Int),
      (List.range n).foldl (fun acc a ↦ acc + f a) 0 = ∑ a ∈ Finset.range n, f a := by
    intro n f
    have h1 : ∀ (ls : List Nat) (init : Int),
        ls.foldl (fun acc a ↦ acc + f a) init = init + (ls.map f).sum := by
      intro ls; induction ls with
      | nil => intro init; simp
      | cons x rest ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
    rw [h1, zero_add]
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ mobiusU.getD a 0 * (HBasisZ.getD a []).getD j.val 0), ← hfold]
  exact h

/-- Cubic lift `N(H_r)_{a,b,c} = H_r(a,b) + H_r(a,c) + H_r(b,c)`. -/
def NHZ (r a b c : Nat) : Int :=
  HEntryZ r a b + HEntryZ r a c + HEntryZ r b c

/-- Polarized forcing vector `R(e_r)_{(a,b)}`: `2 m_r` if `a=b=r`, `m_b` if `a=r<b`, `m_a` if `a<b=r`, else `0`. -/
def RBasisZ (r a b : Nat) : Int :=
  if a == b then
    if a == r then 2 * mobiusU.getD r 0 else 0
  else
    (if a == r then mobiusU.getD b 0 else 0) + (if b == r then mobiusU.getD a 0 else 0)

theorem NHZ_mobius : ∀ j : Fin 560,
    let t := allTriples16.getD j.val (0, 0, 0)
    ∑ r : Fin 11, mobiusU.getD r.val 0 * NHZ r.val t.1 t.2.1 t.2.2 =
      2 * (g4MaskZ t.1 + g4MaskZ t.2.1 + g4MaskZ t.2.2) := by
  intro j
  have h1 := HBasisZ_mobius
  have hlt := allTriples16_lt j
  set t := allTriples16.getD j.val (0, 0, 0)
  have hpair : ∀ p q, p < q → q < 16 →
      ∑ r : Fin 11, mobiusU.getD r.val 0 * HEntryZ r.val p q = g4MaskZ p + g4MaskZ q := by
    intro p q hpq hq16
    have hex : ∃ idx : Fin 120, allPairs16.getD idx.val (0, 0) = (p, q) := by
      have h' := pairIndex16_inv ⟨p, by omega⟩ ⟨q, hq16⟩ hpq
      exact ⟨⟨pairIndex16 p q, h'.1⟩, h'.2⟩
    obtain ⟨idx, hidx⟩ := hex
    have hpidx : pairIndex16 p q = idx.val := by
      have := pairIndex16_spec idx
      rw [hidx] at this
      exact this.1
    have hne : (p == q) = false := by simp; omega
    have hsum := h1 idx
    rw [hidx] at hsum
    simpa [HEntryZ, hne, hpidx] using hsum
  simp only [NHZ, mul_add, Finset.sum_add_distrib]
  rw [hpair t.1 t.2.1 hlt.1 (by omega), hpair t.1 t.2.2 (by omega) hlt.2.2,
    hpair t.2.1 t.2.2 hlt.2.1 hlt.2.2]
  ring

/-! ## Generic bit-sliced vector builder (`listToBS`) and concatenation (`bsConcat`) -/

def listToBSGo : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, hi, lo => (hi, lo)
  | d :: rest, bit, hi, lo =>
    let hi' := if d == 2 then hi ||| bit else hi
    let lo' := if d == 1 then lo ||| bit else lo
    listToBSGo rest (bit + bit) hi' lo'

def listToBS (ls : List Nat) : Nat × Nat := listToBSGo ls 1 0 0

private theorem testBit_pow2_self (n k : Nat) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem testBit_false_of_lt {x k : Nat} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem listToBSGo_spec : ∀ (ls : List Nat) (pos hi lo : Nat),
    (∀ d ∈ ls, d < 3) →
    hi < 1 <<< pos → lo < 1 <<< pos →
    (∀ k, ¬(hi.testBit k = true ∧ lo.testBit k = true)) →
    BSValid (pos + ls.length) (listToBSGo ls (1 <<< pos) hi lo) ∧
    (∀ k < pos, bsGet (listToBSGo ls (1 <<< pos) hi lo) k = bsGet (hi, lo) k) ∧
    (∀ k < ls.length, bsGet (listToBSGo ls (1 <<< pos) hi lo) (pos + k) = ((ls.getD k 0 : Nat) : ZMod 3)) := by
  intro ls
  induction ls with
  | nil =>
    intro pos hi lo _ hhi hlo hdisj
    refine ⟨⟨by simpa [listToBSGo] using hhi, by simpa [listToBSGo] using hlo,
      by simpa [listToBSGo] using hdisj⟩, fun _ _ ↦ rfl, fun k hk ↦ by simp at hk⟩
  | cons d rest ih =>
    intro pos hi lo hall hhi hlo hdisj
    have hd : d < 3 := hall d (by simp)
    have hrest : ∀ x ∈ rest, x < 3 := fun x hx ↦ hall x (by simp [hx])
    have hstep : (1 <<< pos) + (1 <<< pos) = 1 <<< (pos + 1) := by
      simp only [Nat.shiftLeft_eq, one_mul, Nat.pow_succ]; omega
    set hi' := if d == 2 then hi ||| (1 <<< pos) else hi
    set lo' := if d == 1 then lo ||| (1 <<< pos) else lo
    have hbit_lt : ∀ x, x < 1 <<< pos → (x ||| (1 <<< pos)) < 1 <<< (pos + 1) := by
      intro x hx
      simp only [Nat.shiftLeft_eq, one_mul] at hx ⊢
      exact Nat.or_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        (by rw [Nat.pow_succ]; omega)
    have hhi_le : hi < 1 <<< (pos + 1) := lt_of_lt_of_le hhi
      (by simp only [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hlo_le : lo < 1 <<< (pos + 1) := lt_of_lt_of_le hlo
      (by simp only [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hhi' : hi' < 1 <<< (pos + 1) := by
      dsimp only [hi']; split_ifs; exact hbit_lt hi hhi; exact hhi_le
    have hlo' : lo' < 1 <<< (pos + 1) := by
      dsimp only [lo']; split_ifs; exact hbit_lt lo hlo; exact hlo_le
    have hhi_pos : hi.testBit pos = false :=
      testBit_false_of_lt (by simpa [Nat.shiftLeft_eq] using hhi)
    have hlo_pos : lo.testBit pos = false :=
      testBit_false_of_lt (by simpa [Nat.shiftLeft_eq] using hlo)
    have h12f : (1 == 2) = false := rfl
    have h21f : (2 == 1) = false := rfl
    have hdisj' : ∀ k, ¬(hi'.testBit k = true ∧ lo'.testBit k = true) := by
      intro k
      dsimp only [hi', lo']
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · simpa using hdisj k
      · simp only [beq_self_eq_true, h12f, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, testBit_pow2_self]
        rintro ⟨h1, h2⟩
        rcases Bool.or_eq_true _ _ |>.mp h2 with h2 | h2
        · exact hdisj k ⟨h1, h2⟩
        · have heq : pos = k := of_decide_eq_true h2
          subst heq; rw [hhi_pos] at h1; exact Bool.noConfusion h1
      · simp only [beq_self_eq_true, h21f, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, testBit_pow2_self]
        rintro ⟨h1, h2⟩
        rcases Bool.or_eq_true _ _ |>.mp h1 with h1 | h1
        · exact hdisj k ⟨h1, h2⟩
        · have heq : pos = k := of_decide_eq_true h1
          subst heq; rw [hlo_pos] at h2; exact Bool.noConfusion h2
    have hih := ih (pos + 1) hi' lo' hrest hhi' hlo' hdisj'
    simp only [listToBSGo, hstep]
    refine ⟨?_, ?_, ?_⟩
    · have heq : pos + (d :: rest).length = pos + 1 + rest.length := by simp; omega
      rw [heq]; exact hih.1
    · intro k hk
      rw [hih.2.1 k (by omega)]
      have hne : pos ≠ k := by omega
      dsimp only [hi', lo']
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · rfl
      · simp only [bsGet, bsDigit, beq_self_eq_true, h12f, Bool.false_eq_true, ↓reduceIte,
          Nat.testBit_or, testBit_pow2_self, decide_eq_false hne, Bool.or_false]
      · simp only [bsGet, bsDigit, beq_self_eq_true, h21f, Bool.false_eq_true, ↓reduceIte,
          Nat.testBit_or, testBit_pow2_self, decide_eq_false hne, Bool.or_false]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        rw [hih.2.1 pos (by omega)]
        dsimp only [hi', lo']
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
        · simp [bsGet, bsDigit, hhi_pos, hlo_pos]
        · simp [bsGet, bsDigit, Nat.testBit_or, hhi_pos, hlo_pos]
        · simp [bsGet, bsDigit, Nat.testBit_or, hhi_pos]
      | succ k' =>
        simp only [List.length_cons] at hk
        have hidx : pos + (k' + 1) = (pos + 1) + k' := by omega
        rw [hidx, hih.2.2 k' (by omega), List.getD_cons_succ]

theorem listToBS_valid_and_get {ls : List Nat} (h : ∀ d ∈ ls, d < 3) :
    BSValid ls.length (listToBS ls) ∧
    ∀ k < ls.length, bsGet (listToBS ls) k = ((ls.getD k 0 : Nat) : ZMod 3) := by
  have hspec := listToBSGo_spec ls 0 0 0 h (by decide) (by decide) (by intro k; simp)
  simp only [Nat.zero_add, Nat.shiftLeft_zero] at hspec
  exact ⟨hspec.1, hspec.2.2⟩

/-- Concatenate two bit-sliced vectors of lengths `M1` and `M2`. -/
def bsConcat (M1 : Nat) (a b : Nat × Nat) : Nat × Nat :=
  (a.1 ||| (b.1 <<< M1), a.2 ||| (b.2 <<< M1))

theorem bsConcat_valid_and_get {M1 M2 : Nat} {a b : Nat × Nat}
    (ha : BSValid M1 a) (hb : BSValid M2 b) :
    BSValid (M1 + M2) (bsConcat M1 a b) ∧
    (∀ k < M1, bsGet (bsConcat M1 a b) k = bsGet a k) ∧
    (∀ k < M2, bsGet (bsConcat M1 a b) (M1 + k) = bsGet b k) := by
  have hlt : ∀ x y, x < 1 <<< M1 → y < 1 <<< M2 → (x ||| (y <<< M1)) < 1 <<< (M1 + M2) := by
    intro x y hx hy
    simp only [Nat.shiftLeft_eq, one_mul] at hx hy ⊢
    have hpow : 2 ^ (M1 + M2) = 2 ^ M1 * 2 ^ M2 := Nat.pow_add 2 M1 M2
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [hpow, Nat.mul_comm (2 ^ M1)]; exact Nat.mul_lt_mul_of_pos_right hy (by positivity)
  have htb : ∀ x y k, (x ||| (y <<< M1)).testBit k =
      (x.testBit k || (decide (M1 ≤ k) && y.testBit (k - M1))) := by
    intro x y k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlow : ∀ x, x < 1 <<< M1 → ∀ k, M1 ≤ k → x.testBit k = false := fun x hx k hk ↦
    testBit_false_of_lt (lt_of_lt_of_le (by simpa [Nat.shiftLeft_eq] using hx)
      (Nat.pow_le_pow_right (by decide) hk))
  refine ⟨⟨hlt _ _ ha.1 hb.1, hlt _ _ ha.2.1 hb.2.1, fun k h ↦ ?_⟩, ?_, ?_⟩
  · simp only [bsConcat, htb] at h
    by_cases hk : M1 ≤ k
    · rw [hlow _ ha.1 k hk, hlow _ ha.2.1 k hk] at h
      simp only [Bool.false_or, decide_eq_true hk, Bool.true_and] at h
      exact hb.2.2 (k - M1) h
    · simp only [decide_eq_false hk, Bool.false_and, Bool.or_false] at h
      exact ha.2.2 k h
  · intro k hk
    have hge : ¬ M1 ≤ k := by omega
    simp [bsGet, bsDigit, bsConcat, htb, hge]
  · intro k _
    have hge : M1 ≤ M1 + k := by omega
    simp [bsGet, bsDigit, bsConcat, htb, hge, hlow _ ha.1 (M1 + k) hge, hlow _ ha.2.1 (M1 + k) hge]

/-- Four-face bit-sliced `ZMod 3` defect `a - b - c + d` on length `M`. -/
def bsDefect4 (M : Nat) (a b c d : Nat × Nat) : Nat × Nat :=
  let allOnes := (1 <<< M) - 1
  bsAdd allOnes (bsAdd allOnes (bsAdd allOnes a (bsNeg b)) (bsNeg c)) d

theorem bsDefect4_valid_and_get {M : Nat} {a b c d : Nat × Nat}
    (ha : BSValid M a) (hb : BSValid M b) (hc : BSValid M c) (hd : BSValid M d) :
    BSValid M (bsDefect4 M a b c d) ∧
    ∀ k < M, bsGet (bsDefect4 M a b c d) k = bsGet a k - bsGet b k - bsGet c k + bsGet d k := by
  have hnb := bsValid_neg hb
  have hnc := bsValid_neg hc
  have h1 := bsValid_add ha hnb
  have h2 := bsValid_add h1 hnc
  have h3 := bsValid_add h2 hd
  refine ⟨h3, fun k hk ↦ ?_⟩
  unfold bsDefect4
  rw [bsGet_add h2 hd hk, bsGet_add h1 hnc hk, bsGet_add ha hnb hk,
    bsGet_neg hb k, bsGet_neg hc k]
  ring

/-! ## Degree 2 exact definitions and pure-kernel verifier -/

def defectPairZ (a b : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  let l0 := linLowerFaceZ pt 0
  let li := linLowerFaceZ pt faceIdx
  let u0 := linUpperFaceZ pt lowTops 0
  let ui := linUpperFaceZ pt lowTops faceIdx
  li.getD a 0 * li.getD b 0 - l0.getD a 0 * l0.getD b 0 -
    ui.getD a 0 * ui.getD b 0 + u0.getD a 0 * u0.getD b 0

/-- Sparse representation of a 120-entry quadratic form: list of `(p, q, coeff)` with `coeff ≠ 0`. -/
def toSparsePairs (row : List Int) : List (Nat × Nat × Int) :=
  (allPairs16.zip row).filterMap fun ((p, q), c) ↦ if c == 0 then none else some (p, q, c)

def HBasisSparse : List (List (Nat × Nat × Int)) :=
  HBasisZ.map toSparsePairs

def evalQuadSparse (sp : List (Nat × Nat × Int)) (face : List Int) : Int :=
  sp.foldl (fun acc (p, q, c) ↦ acc + c * face.getD p 0 * face.getD q 0) 0

def evalQuadDense (row : List Int) (face : List Int) : Int :=
  ∑ j : Fin 120,
    let p := allPairs16.getD j.val (0, 0)
    row.getD j.val 0 * face.getD p.1 0 * face.getD p.2 0

private theorem foldl_add_init {α : Type*} (ls : List α) (f : α → Int) (init : Int) :
    ls.foldl (fun acc x ↦ acc + f x) init = init + (ls.map f).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f x)]; ring

private theorem filterMap_sum_eq (ls : List ((Nat × Nat) × Int)) (face : List Int) :
    ((ls.filterMap fun ((p, q), c) ↦ if c == 0 then none else some (p, q, c)).map
      fun (p, q, c) ↦ c * face.getD p 0 * face.getD q 0).sum =
    (ls.map fun ((p, q), c) ↦ c * face.getD p 0 * face.getD q 0).sum := by
  induction ls with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨⟨p, q⟩, c⟩
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hc : c = 0
    · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, zero_add]; exact ih
    · have hne : (c == 0) = false := by simp [hc]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]

private theorem list_zip_sum_eq_fin_sum {α β : Type*} [Inhabited α] [Inhabited β]
    {n : Nat} (l1 : List α) (l2 : List β) (h1 : l1.length = n) (h2 : l2.length = n)
    (f : α → β → Int) :
    ((l1.zip l2).map fun (a, b) ↦ f a b).sum =
      ∑ j : Fin n, f (l1.getD j.val default) (l2.getD j.val default) := by
  have hzip_len : (l1.zip l2).length = n := by rw [List.length_zip, h1, h2, min_self]
  rw [← List.sum_ofFn (f := fun j : Fin n ↦ f (l1.getD j.val default) (l2.getD j.val default))]
  congr 1
  apply List.ext_getElem
  · simp [hzip_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    have hin : i < n := by simpa [hzip_len] using hi1
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < l1.length by rw [h1]; exact hin),
      List.getElem?_eq_getElem (show i < l2.length by rw [h2]; exact hin),
      Option.getD_some]

theorem evalQuadSparse_eq_dense {row : List Int} (hlen : row.length = 120) (face : List Int) :
    evalQuadSparse (toSparsePairs row) face = evalQuadDense row face := by
  unfold evalQuadSparse toSparsePairs evalQuadDense
  rw [foldl_add_init, zero_add, filterMap_sum_eq]
  exact list_zip_sum_eq_fin_sum allPairs16 row allPairs16_length hlen
    (fun (p, q) c ↦ c * face.getD p 0 * face.getD q 0)

theorem HBasisZ_lengths : ∀ r : Fin 11, (HBasisZ.getD r.val []).length = 120 := by
  have hok : ((List.range 11).all fun r ↦ (HBasisZ.getD r []).length == 120) = true := rfl
  intro r
  simp only [List.all_eq_true, beq_iff_eq] at hok
  exact hok r.val (List.mem_range.mpr r.isLt)

theorem evalQuadSparse_HBasis (r : Fin 11) (face : List Int) :
    evalQuadSparse (HBasisSparse.getD r.val []) face =
      evalQuadDense (HBasisZ.getD r.val []) face := by
  have hsp : HBasisSparse.getD r.val [] = toSparsePairs (HBasisZ.getD r.val []) := by
    have hr : r.val < HBasisZ.length := r.isLt
    simp only [HBasisSparse, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
  rw [hsp]
  exact evalQuadSparse_eq_dense (HBasisZ_lengths r) face

def evalDepPairsMod3 (pf : Nat) : List Nat :=
  depPairs16.map fun (p, q) ↦ (((pf >>> (2 * p)) &&& 3) * ((pf >>> (2 * q)) &&& 3)) % 3

def evalDepPairsBS (pf : Nat) : Nat × Nat :=
  listToBS (evalDepPairsMod3 pf)

theorem evalDepPairsBS_valid_and_get (face : List Int) :
    BSValid 109 (evalDepPairsBS (packFaceMod3 face)) ∧
    ∀ k : Fin 109, bsGet (evalDepPairsBS (packFaceMod3 face)) k.val =
      let p := allPairs16.getD (depPairIndices.getD k.val 0) (0, 0)
      ((face.getD p.1 0 * face.getD p.2 0 : Int) : ZMod 3) := by
  have hlt : ∀ d ∈ evalDepPairsMod3 (packFaceMod3 face), d < 3 := by
    intro d hd
    simp only [evalDepPairsMod3, List.mem_map] at hd
    obtain ⟨⟨p, q⟩, _, rfl⟩ := hd
    exact Nat.mod_lt _ (by decide)
  have hlen : (evalDepPairsMod3 (packFaceMod3 face)).length = 109 := by
    simp [evalDepPairsMod3, depPairs16_length]
  have hspec := listToBS_valid_and_get hlt
  rw [hlen] at hspec
  refine ⟨hspec.1, fun k ↦ ?_⟩
  unfold evalDepPairsBS
  rw [hspec.2 k.val k.isLt]
  have hk_lt : k.val < depPairs16.length := by rw [depPairs16_length]; exact k.isLt
  have hget : (evalDepPairsMod3 (packFaceMod3 face)).getD k.val 0 =
      let pq := depPairs16.getD k.val (0, 0)
      (((packFaceMod3 face >>> (2 * pq.1)) &&& 3) * ((packFaceMod3 face >>> (2 * pq.2)) &&& 3)) % 3 := by
    simp only [evalDepPairsMod3, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some]
  rw [hget, depPairs16_getD k]
  set idx := depPairIndices.getD k.val 0
  have hidx_lt : idx < 120 := by
    have hk_lt2 : k.val < depPairIndices.length := depPairIndices_length.symm ▸ k.isLt
    have hmem : idx ∈ depPairIndices := by
      dsimp only [idx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt2, Option.getD_some]
      exact List.getElem_mem hk_lt2
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  have hp_lt := allPairs16_lt ⟨idx, hidx_lt⟩
  set pq := allPairs16.getD idx (0, 0)
  rw [ZMod.natCast_mod, Nat.cast_mul,
    faceGet_packFaceMod3_zmod3 face pq.1 (by omega),
    faceGet_packFaceMod3_zmod3 face pq.2 hp_lt.2]
  push_cast; rfl

def checkDeg2ChunkAux (N : Nat) (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsZ pt
    let l0 := linLowerFaceZ pt 0
    let u0 := linUpperFaceZ pt lowTops 0
    let pl0 := evalDepPairsBS (packFaceMod3 l0)
    let pu0 := evalDepPairsBS (packFaceMod3 u0)
    let h0_l0 := HBasisSparse.map fun sp ↦ evalQuadSparse sp l0
    let h0_u0 := HBasisSparse.map fun sp ↦ evalQuadSparse sp u0
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := linLowerFaceZ pt faceIdx
      let ui := linUpperFaceZ pt lowTops faceIdx
      let pli := evalDepPairsBS (packFaceMod3 li)
      let pui := evalDepPairsBS (packFaceMod3 ui)
      let row := bsDefect4 N pli pl0 pui pu0
      let h_ok := (List.range 11).all fun r ↦
        let sp := HBasisSparse.getD r []
        evalQuadSparse sp li - h0_l0.getD r 0 - evalQuadSparse sp ui + h0_u0.getD r 0 == 0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0) && h_ok

def checkDeg2Chunk (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  checkDeg2ChunkAux 109 tables chunk

private theorem row_dot_from_check {N : Nat} {bGroups : List (Nat × Nat × Nat × Nat)}
    {row : Nat × Nat} {rowIdx q : Nat}
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true) (hrow : BSValid N row)
    (hqlt : q < 1 <<< (laneW * N)) (hqmask : (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) = 0)
    (hmul : 3 * q + (1 <<< (laneW * rowIdx)) = mulRowFour (buildTables bGroups) row.1 row.2 0)
    (j : Fin N) :
    (∑ k : Fin N, bsGet row k.val *
      ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)) =
      if rowIdx = j.val then 1 else 0 :=
  row_dot_eq_delta hN hsmall hb hrow.1 hrow.2.1 hqlt (beq_iff_eq.mpr hqmask) hmul j

theorem checkDeg2Chunk_sound {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN : 109 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 109 bGroups = true)
    (hchk : checkDeg2Chunk (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hpt : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) :
    (∀ j : Fin 109,
      (∑ k : Fin 109,
        let pq := allPairs16.getD (depPairIndices.getD k.val 0) (0, 0)
        ((defectPairZ pq.1 pq.2 pt faceIdx : Int) : ZMod 3) *
          ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)) =
        if rowIdx = j.val then 1 else 0) ∧
    (∀ r : Fin 11,
      (∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (HBasisZ.getD r.val []).getD j.val 0 * defectPairZ pq.1 pq.2 pt faceIdx) = 0) := by
  set lowTops := linLowerTopsZ pt
  set l0 := linLowerFaceZ pt 0
  set u0 := linUpperFaceZ pt lowTops 0
  set li := linLowerFaceZ pt faceIdx
  set ui := linUpperFaceZ pt lowTops faceIdx
  have h1 : ∀ N : Nat, checkDeg2ChunkAux N (buildTables bGroups) chunk = true →
      let row := bsDefect4 N (evalDepPairsBS (packFaceMod3 li)) (evalDepPairsBS (packFaceMod3 l0))
        (evalDepPairsBS (packFaceMod3 ui)) (evalDepPairsBS (packFaceMod3 u0))
      q < 1 <<< (laneW * N) ∧
      (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) = 0 ∧
      3 * q + (1 <<< (laneW * rowIdx)) = mulRowFour (buildTables bGroups) row.1 row.2 0 ∧
      ∀ r ∈ List.range 11,
        evalQuadSparse (HBasisSparse.getD r []) li -
        (HBasisSparse.map fun sp ↦ evalQuadSparse sp l0).getD r 0 -
        evalQuadSparse (HBasisSparse.getD r []) ui +
        (HBasisSparse.map fun sp ↦ evalQuadSparse sp u0).getD r 0 = 0 := by
    intro N hNchk
    simp only [checkDeg2ChunkAux, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hNchk
    obtain ⟨⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩, hker⟩ := hNchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    exact ⟨hqlt, hqmask, hmul, hker⟩
  obtain ⟨hqlt, hqmask, hmul, hker⟩ := h1 109 hchk
  have hpl0 := evalDepPairsBS_valid_and_get l0
  have hpu0 := evalDepPairsBS_valid_and_get u0
  have hpli := evalDepPairsBS_valid_and_get li
  have hpui := evalDepPairsBS_valid_and_get ui
  have hrow := bsDefect4_valid_and_get hpli.1 hpl0.1 hpui.1 hpu0.1
  constructor
  · intro j
    have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
    refine Eq.trans ?_ hdot
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine congrArg (· * _) ?_
    have hbit := hrow.2 k.val k.isLt
    rw [hpli.2 k, hpl0.2 k, hpui.2 k, hpu0.2 k] at hbit
    dsimp only at hbit ⊢
    rw [hbit]
    have hcast : ∀ a b c d : Int,
        ((a - b - c + d : Int) : ZMod 3) = (a : ZMod 3) - (b : ZMod 3) - (c : ZMod 3) + (d : ZMod 3) :=
      fun _ _ _ _ ↦ by push_cast; rfl
    exact hcast _ _ _ _
  · intro r
    have hr := hker r.val (List.mem_range.mpr r.isLt)
    have hget_l0 : (HBasisSparse.map fun sp ↦ evalQuadSparse sp l0).getD r.val 0 =
        evalQuadSparse (HBasisSparse.getD r.val []) l0 := by
      have hlen : r.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact r.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some]
    have hget_u0 : (HBasisSparse.map fun sp ↦ evalQuadSparse sp u0).getD r.val 0 =
        evalQuadSparse (HBasisSparse.getD r.val []) u0 := by
      have hlen : r.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact r.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some]
    rw [hget_l0, hget_u0, evalQuadSparse_HBasis r li, evalQuadSparse_HBasis r l0,
      evalQuadSparse_HBasis r ui, evalQuadSparse_HBasis r u0] at hr
    unfold evalQuadDense at hr
    refine Eq.trans ?_ hr
    simp only [defectPairZ, lowTops, l0, li, u0, ui]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private theorem checkChunkCoverage_spec {N : Nat}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hcov : checkChunkCoverage N chunks = true) :
    (flattenChunks chunks).length = N ∧
    (∀ i : Fin N, ((flattenChunks chunks)[i.val]'(by
      simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq] at hcov
      have := congrArg List.length hcov.1
      simp only [List.length_map, List.length_range] at this
      omega)).1 = i.val) ∧
    (∀ r ∈ flattenChunks chunks, r.2.1.length = 26 ∧ 1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 4) := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid⟩ := hcov
  have hlen : (flattenChunks chunks).length = N := by
    have := congrArg List.length hrange
    simpa using this
  refine ⟨hlen, fun i ↦ ?_, fun r hr ↦ ?_⟩
  · have hi_lt : i.val < (flattenChunks chunks).length := hlen.symm ▸ i.isLt
    have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
    rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt, List.getElem?_range i.isLt] at h1
    simpa using h1
  · have h := hvalid r hr
    exact ⟨h.1.1, h.1.2, h.2⟩

private theorem depPairIndices_lt (k : Fin 109) : depPairIndices.getD k.val 0 < 120 := by
  have hk_lt2 : k.val < depPairIndices.length := depPairIndices_length.symm ▸ k.isLt
  have hmem : depPairIndices.getD k.val 0 ∈ depPairIndices := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt2, Option.getD_some]
    exact List.getElem_mem hk_lt2
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

private theorem depPairIndices_inj :
    Function.Injective (fun k : Fin 109 ↦ (⟨depPairIndices.getD k.val 0, depPairIndices_lt k⟩ : Fin 120)) := by
  have hmono : (depPairIndices.zip depPairIndices.tail).all (fun (a, b) ↦ decide (a < b)) = true := rfl
  have hstep1 : ∀ k : Fin 108, depPairIndices.getD k.val 0 < depPairIndices.getD (k.val + 1) 0 := by
    intro k
    have hlt_zip : k.val < (depPairIndices.zip depPairIndices.tail).length := by
      rw [List.length_zip, List.length_tail, depPairIndices_length]; omega
    have hmem := List.all_eq_true.mp hmono _ (List.getElem_mem hlt_zip)
    have h1 : k.val < depPairIndices.length := by rw [depPairIndices_length]; omega
    have h2 : k.val + 1 < depPairIndices.length := by rw [depPairIndices_length]; omega
    have htail : depPairIndices.tail[k.val]'(by rw [List.length_tail, depPairIndices_length]; omega) =
        depPairIndices[k.val + 1]'h2 := by simp
    simp only [List.getElem_zip, htail] at hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    exact of_decide_eq_true hmem
  have hsm : StrictMono (fun k : Fin 109 ↦ depPairIndices.getD k.val 0) := by
    intro a b hab
    have hstep : ∀ n : Nat, ∀ ha : a.val + n + 1 < 109,
        depPairIndices.getD a.val 0 < depPairIndices.getD (a.val + n + 1) 0 := by
      intro n; induction n with
      | zero => intro ha; exact hstep1 ⟨a.val, by omega⟩
      | succ n ih => intro ha; exact lt_trans (ih (by omega)) (hstep1 ⟨a.val + n + 1, by omega⟩)
    have hb : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
    dsimp only
    rw [hb]; exact hstep (b.val - a.val - 1) (by omega)
  intro a b h
  exact hsm.injective (congrArg Fin.val h)

/-- Master Degree 2 kernel classification from a verified `109 × 109` certificate over `ZMod 3`. -/
theorem deg2_kernel_of_chunks
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : 109 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 109 bGroups = true)
    (hcov : checkChunkCoverage 109 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg2Chunk (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (h : Fin 120 → K)
    (hh : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (defectPairZ pq.1 pq.2 pt faceIdx : K) * h j) = 0) :
    ∃ u : Fin 11 → K, ∀ j : Fin 120, h j = ∑ a : Fin 11, u a * ((HBasisZ.getD a.val []).getD j.val 0 : K) := by
  have hbi : ∀ j : Fin 120,
      (∃ k : Fin 109, depPairIndices.getD k.val 0 = j.val) ∨
      (∃ a : Fin 11, freeHessianIdx.getD a.val 0 = j.val) := by
    intro j
    by_cases hf : freeHessianIdx.contains j.val
    · right
      have hmem : j.val ∈ freeHessianIdx := List.contains_iff_mem.mp hf
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      have hlen_f : freeHessianIdx.length = 11 := rfl
      refine ⟨⟨idx, hlen_f ▸ hidx⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
    · left
      have hmem : j.val ∈ depPairIndices := by
        unfold depPairIndices
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr j.isLt, by simp [show j.val ∉ freeHessianIdx from fun h ↦ hf (List.contains_iff_mem.mpr h)]⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨idx, depPairIndices_length ▸ hidx⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
  have hfree_lt : ∀ a : Fin 11, freeHessianIdx.getD a.val 0 < 120 := by decide
  let u : Fin 11 → K := fun a ↦ h ⟨freeHessianIdx.getD a.val 0, hfree_lt a⟩
  refine ⟨u, ?_⟩
  let h' : Fin 120 → K := fun j ↦ h j - ∑ a : Fin 11, u a * ((HBasisZ.getD a.val []).getD j.val 0 : K)
  have hh'_free : ∀ a : Fin 11, h' ⟨freeHessianIdx.getD a.val 0, hfree_lt a⟩ = 0 := by
    intro a
    dsimp only [h', u]
    have hsum : ∑ b : Fin 11,
        h ⟨freeHessianIdx.getD b.val 0, hfree_lt b⟩ *
          ((HBasisZ.getD b.val []).getD (freeHessianIdx.getD a.val 0) 0 : K) =
        h ⟨freeHessianIdx.getD a.val 0, hfree_lt a⟩ := by
      have : ∀ b : Fin 11,
          ((HBasisZ.getD b.val []).getD (freeHessianIdx.getD a.val 0) 0 : K) =
            if b = a then 1 else 0 := by
        intro b
        rw [HBasisZ_free b a]
        split_ifs <;> simp
      simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp
    rw [hsum, sub_self]
  -- Extract the 109 certificate rows
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkChunkCoverage_spec hcov
  set flat := flattenChunks chunks
  let M : Matrix (Fin 109) (Fin 109) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    let pq := allPairs16.getD (depPairIndices.getD k.val 0) (0, 0)
    defectPairZ pq.1 pq.2 r.2.1 r.2.2.1
  let B : Matrix (Fin 109) (Fin 109) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  let c : Fin 109 → K := fun k ↦ h' ⟨depPairIndices.getD k.val 0, depPairIndices_lt k⟩
  have hc_zero : ∀ k : Fin 109, c k = 0 := by
    apply injective_of_zmod3_inv M B
    · intro i j
      have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
      set r := flat[i.val]'hi_lt with hr_def
      have hr_row : r.1 = i.val := hrow_idx i
      have hr_mem : r ∈ flat := List.getElem_mem hi_lt
      simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hdot := (checkDeg2Chunk_sound hN hsmall hb (hchunks ch hch) hpt hsf).1 j
      have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
      have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
      have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
      simpa only [M, B, hpt_eq, hface_eq, hrow_eq, Fin.ext_iff] using hdot
    · intro i
      have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
      set r := flat[i.val]'hi_lt with hr_def
      have hok := hvalid_rows r (List.getElem_mem hi_lt)
      have hr_mem : r ∈ flat := List.getElem_mem hi_lt
      simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hker := (checkDeg2Chunk_sound hN hsmall hb (hchunks ch hch) hpt hsf).2
      have hpt_eq : r.2.1 = pt := by rw [← heq]
      have hface_eq : r.2.2.1 = faceIdx := by rw [← heq]
      -- First show ∑_{j : Fin 120} defectPairZ_j * h' j = 0 on this row
      have hh'_row : (∑ j : Fin 120,
          let pq := allPairs16.getD j.val (0, 0)
          (defectPairZ pq.1 pq.2 pt faceIdx : K) * h' j) = 0 := by
        have h0 := hh pt faceIdx (hpt_eq ▸ hok.1) (hface_eq ▸ hok.2.1) (hface_eq ▸ hok.2.2)
        have h1 : ∀ a : Fin 11, (∑ j : Fin 120,
            let pq := allPairs16.getD j.val (0, 0)
            (defectPairZ pq.1 pq.2 pt faceIdx : K) * ((HBasisZ.getD a.val []).getD j.val 0 : K)) = 0 := by
          intro a
          have hz := congrArg (Int.cast (R := K)) (hker a)
          push_cast at hz
          simpa [mul_comm] using hz
        simp only [h', mul_sub, Finset.sum_sub_distrib, h0, zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have : ∑ j : Fin 120,
            (defectPairZ (allPairs16.getD j.val (0, 0)).1 (allPairs16.getD j.val (0, 0)).2 pt faceIdx : K) *
              (u a * ((HBasisZ.getD a.val []).getD j.val 0 : K)) =
            u a * ∑ j : Fin 120,
              (defectPairZ (allPairs16.getD j.val (0, 0)).1 (allPairs16.getD j.val (0, 0)).2 pt faceIdx : K) *
                ((HBasisZ.getD a.val []).getD j.val 0 : K) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [this, h1 a, mul_zero]
      -- Now restrict sum over Fin 120 to the 109 dependent indices (since h' = 0 on free indices)
      have hsum_eq : ∑ k : Fin 109, (M i k : K) * c k =
          ∑ j : Fin 120,
            let pq := allPairs16.getD j.val (0, 0)
            (defectPairZ pq.1 pq.2 pt faceIdx : K) * h' j := by
        let emb : Fin 109 ↪ Fin 120 := ⟨fun k ↦ ⟨depPairIndices.getD k.val 0, depPairIndices_lt k⟩, depPairIndices_inj⟩
        have hsub : ∑ k : Fin 109, (M i k : K) * c k =
            ∑ j ∈ Finset.univ.map emb,
              let pq := allPairs16.getD j.val (0, 0)
              (defectPairZ pq.1 pq.2 pt faceIdx : K) * h' j := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [M, c, emb]
          rw [← hr_def, hpt_eq, hface_eq]
          rfl
        rw [hsub]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hnot
        rcases hbi j with ⟨k, hk⟩ | ⟨a, ha⟩
        · exfalso; apply hnot
          exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, Fin.ext hk⟩
        · have hj : j = ⟨freeHessianIdx.getD a.val 0, hfree_lt a⟩ := Fin.ext ha.symm
          rw [hj, hh'_free a, mul_zero]
      rw [hsum_eq, hh'_row]
  intro j
  have hj0 : h' j = 0 := by
    rcases hbi j with ⟨k, hk⟩ | ⟨a, ha⟩
    · have := hc_zero k
      dsimp only [c] at this
      rwa [show (⟨depPairIndices.getD k.val 0, depPairIndices_lt k⟩ : Fin 120) = j from Fin.ext hk] at this
    · have := hh'_free a
      rwa [show (⟨freeHessianIdx.getD a.val 0, hfree_lt a⟩ : Fin 120) = j from Fin.ext ha] at this
  exact sub_eq_zero.mp hj0

/-! ## Degree 3 exact definitions, ℤ kernel helpers, and pure-kernel verifier -/

def defectTripleZ (a b c : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  let l0 := linLowerFaceZ pt 0
  let li := linLowerFaceZ pt faceIdx
  let u0 := linUpperFaceZ pt lowTops 0
  let ui := linUpperFaceZ pt lowTops faceIdx
  li.getD a 0 * li.getD b 0 * li.getD c 0 - l0.getD a 0 * l0.getD b 0 * l0.getD c 0 -
    ui.getD a 0 * ui.getD b 0 * ui.getD c 0 + u0.getD a 0 * u0.getD b 0 * u0.getD c 0

/-- Sparse gradient rows of `HBasisZ`: for each `r < 11` and vertex `v < 16`, the list of
`(u, HEntryZ r v u)` with nonzero entry. -/
def HGradSparse : List (List (List (Nat × Int))) :=
  (List.range 11).map fun r ↦
    (List.range 16).map fun v ↦
      (List.range 16).filterMap fun u ↦
        let c := HEntryZ r v u
        if c == 0 then none else some (u, c)

def dotSparseInt (sp : List (Nat × Int)) (face : List Int) : Int :=
  sp.foldl (fun acc (u, c) ↦ acc + c * face.getD u 0) 0

/-- The 4 weight-4 slots `(v, j)` on upper face `i`, where `insertBit5 v i true = 31 ^^^ (1 <<< j)`. -/
def upperWeight4Refs (i : Nat) : List (Nat × Nat) :=
  [(14, if 0 < i then 0 else 1),
   (13, if 1 < i then 1 else 2),
   (11, if 2 < i then 2 else 3),
   (7,  if 3 < i then 3 else 4)]

theorem upperWeight4Refs_spec : ∀ i : Fin 5, ∀ p ∈ upperWeight4Refs i.val,
    p.1 < 15 ∧ p.2 < 5 ∧ g4MaskZ p.1 = -1 ∧ insertBit5 p.1 i.val true = 31 ^^^ (1 <<< p.2) := by
  decide

/-- Compute the 5-face `low2Top` (`5 × 11`) and `low3Bilin` (`5 × 11 × 11`) tables for `pt`. -/
def computeLowData (pt : List Int) :
    List (List Int) × List (List Int) × List (List (List Int)) :=
  let lows := (List.range 5).map (linLowerFaceZ pt)
  let low2Top := lows.map fun f ↦
    HBasisSparse.map fun sp ↦ -evalQuadSparse sp f
  let lowL := lows.map fun f ↦
    (List.range 11).map fun b ↦
      dotSparseInt ((HGradSparse.getD b []).getD 15 []) f
  let low3Bilin := (low2Top.zip lowL).map fun (l2, ll) ↦
    l2.map fun l2a ↦ ll.map fun llb ↦ -(l2a * llb)
  (lows, low2Top, low3Bilin)

/-- Compute the `11 × 11` bilinear forcing matrix `up3Bilin[a][b]` on upper face `i` from precomputed lower data. -/
def computeUp3Bilin (low2Top : List (List Int)) (low3Bilin : List (List (List Int)))
    (u : List Int) (i : Nat) : List (List Int) :=
  let refs := upperWeight4Refs i
  let top2 : List Int := (List.range 11).map fun b ↦
    (refs.foldl (fun acc (_, j) ↦ acc + (low2Top.getD j []).getD b 0) 0) -
      evalQuadSparse (HBasisSparse.getD b []) u
  let slots : List (Nat × List Int) :=
    (refs.map fun (v, j) ↦ (v, low2Top.getD j [])) ++ [(15, top2)]
  (List.range 11).map fun a ↦
    let gRow := HGradSparse.getD a []
    let slotGrads := slots.map fun (v, u2v) ↦ (dotSparseInt (gRow.getD v []) u, u2v)
    (List.range 11).map fun b ↦
      let s1 := refs.foldl (fun acc (_, j) ↦ acc + ((low3Bilin.getD j []).getD a []).getD b 0) 0
      let s2 := slotGrads.foldl (fun acc (gh, u2v) ↦ acc + gh * u2v.getD b 0) 0
      s1 - s2

/-- Exact canonical bilinear forcing entry `up3BilinZ pt i a b`. -/
def up3BilinZ (pt : List Int) (i a b : Nat) : Int :=
  let (lows, low2Top, low3Bilin) := computeLowData pt
  let lowTops := lows.map fun f ↦ f.getD 15 0
  let u := linUpperFaceZ pt lowTops i
  ((computeUp3Bilin low2Top low3Bilin u i).getD a []).getD b 0

/-- Exact canonical forcing defect for parameter pair `(a, b)` with `a ≤ b`. -/
def defectForcingZ (a b : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  if a == b then
    up3BilinZ pt faceIdx a a - up3BilinZ pt 0 a a
  else
    (up3BilinZ pt faceIdx a b + up3BilinZ pt faceIdx b a) -
      (up3BilinZ pt 0 a b + up3BilinZ pt 0 b a)

/-- Fast 16-step exact integer evaluator for `G(face) = ∑_{a<b<c} g_a g_b g_c f_a f_b f_c`. -/
def evalGFaceZ.go (face : List Int) : Nat → Int → Int → Int → Int
  | 0, _, _, e3 => e3
  | n + 1, e1, e2, e3 =>
    let x := g4MaskZ n * face.getD n 0
    evalGFaceZ.go face n (e1 + x) (e2 + e1 * x) (e3 + e2 * x)

def evalGFaceZ (face : List Int) : Int := evalGFaceZ.go face 16 0 0 0

theorem evalGFaceZ_eq_sum (face : List Int) :
    evalGFaceZ face =
      ∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 *
          (face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0) := by
  set x : Nat → Int := fun v ↦ g4MaskZ v * face.getD v 0
  have hgo : ∀ (n : Nat) (e1 e2 e3 : Int),
      evalGFaceZ.go face n e1 e2 e3 =
        e3 + e2 * (∑ v ∈ Finset.range n, x v) +
        e1 * (∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, x v) +
        ∑ S ∈ (Finset.range n).powersetCard 3, ∏ v ∈ S, x v := by
    intro n
    induction n with
    | zero =>
      intro e1 e2 e3
      have h2 : Finset.powersetCard 2 (∅ : Finset Nat) = ∅ := rfl
      have h3 : Finset.powersetCard 3 (∅ : Finset Nat) = ∅ := rfl
      simp [evalGFaceZ.go, h2, h3]
    | succ n ih =>
      intro e1 e2 e3
      simp only [evalGFaceZ.go]
      rw [ih]
      have hpow : ∀ k, (Finset.range (n + 1)).powersetCard (k + 1) =
          (Finset.range n).powersetCard (k + 1) ∪
            ((Finset.range n).powersetCard k).image (insert n) := by
        intro k; ext S
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image, Finset.subset_iff,
          Finset.mem_range]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases hmem : n ∈ S
          · right
            refine ⟨S.erase n, ⟨fun v hv ↦ ?_, by rw [Finset.card_erase_of_mem hmem, hcard]; omega⟩,
              Finset.insert_erase hmem⟩
            have hlt := hsub (Finset.mem_of_mem_erase hv)
            have hne := (Finset.mem_erase.mp hv).1
            omega
          · left
            refine ⟨fun v hv ↦ ?_, hcard⟩
            have hlt := hsub hv
            have hne : v ≠ n := fun h ↦ hmem (h ▸ hv)
            omega
        · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨fun v hv ↦ by have := hsub hv; omega, hcard⟩
          · have hnot : n ∉ T := fun h ↦ by have := hsub h; omega
            refine ⟨fun v hv ↦ ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
            rcases Finset.mem_insert.mp hv with rfl | hvT
            · omega
            · have := hsub hvT; omega
      have hsum_step : ∀ k,
          ∑ S ∈ (Finset.range (n + 1)).powersetCard (k + 1), ∏ v ∈ S, x v =
          (∑ S ∈ (Finset.range n).powersetCard (k + 1), ∏ v ∈ S, x v) +
            x n * ∑ T ∈ (Finset.range n).powersetCard k, ∏ v ∈ T, x v := by
        intro k
        rw [hpow k, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hnot : n ∉ T := fun h ↦ by
              have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 h); omega
            rw [Finset.prod_insert hnot]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : n ∉ T₁ := fun h ↦ by
              have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₁).1 h); omega
            have h2 : n ∉ T₂ := fun h ↦ by
              have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₂).1 h); omega
            have := congrArg (Finset.erase · n) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))
          omega
      have hs2 := hsum_step 1
      rw [Finset.powersetCard_one, Finset.sum_map] at hs2
      simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton] at hs2
      have hs3 := hsum_step 2
      rw [Finset.sum_range_succ, hs2, hs3]
      change _ = _
      dsimp only [x]
      ring
  have h16 := hgo 16 0 0 0
  simp only [zero_add, zero_mul] at h16
  rw [evalGFaceZ, h16]
  -- Biject `Fin 560` (via `allTriples16`) with `(Finset.range 16).powersetCard 3`
  let f : Fin 560 → Finset Nat := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    {t.1, t.2.1, t.2.2}
  have htriple_inj := allTriples16_inj
  have hf_mem : ∀ j : Fin 560, f j ∈ (Finset.range 16).powersetCard 3 := by
    intro j
    have hlt : (allTriples16.getD j.val (0, 0, 0)).1 < (allTriples16.getD j.val (0, 0, 0)).2.1 ∧
        (allTriples16.getD j.val (0, 0, 0)).2.1 < (allTriples16.getD j.val (0, 0, 0)).2.2 ∧
        (allTriples16.getD j.val (0, 0, 0)).2.2 < 16 := allTriples16_lt j
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_range]
      rcases hv with rfl | rfl | rfl <;> omega
    · change ({(allTriples16.getD j.val (0, 0, 0)).1, (allTriples16.getD j.val (0, 0, 0)).2.1,
        (allTriples16.getD j.val (0, 0, 0)).2.2} : Finset Nat).card = 3
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
  have htriple_eq_of_set : ∀ {a1 b1 c1 a2 b2 c2 : Nat},
      a1 < b1 → b1 < c1 → a2 < b2 → b2 < c2 →
      ({a1, b1, c1} : Finset Nat) = {a2, b2, c2} → (a1, b1, c1) = (a2, b2, c2) := by
    intro a1 b1 c1 a2 b2 c2 h1 h2 h3 h4 heq
    have hmem : ∀ x, (x = a1 ∨ x = b1 ∨ x = c1) ↔ (x = a2 ∨ x = b2 ∨ x = c2) := fun x ↦ by
      simpa [Finset.mem_insert, Finset.mem_singleton] using congrArg (x ∈ ·) heq
    have ha1 := (hmem a1).mp (Or.inl rfl)
    have hb1 := (hmem b1).mp (Or.inr (Or.inl rfl))
    have hc1 := (hmem c1).mp (Or.inr (Or.inr rfl))
    have ha2 := (hmem a2).mpr (Or.inl rfl)
    have hb2 := (hmem b2).mpr (Or.inr (Or.inl rfl))
    have hc2 := (hmem c2).mpr (Or.inr (Or.inr rfl))
    ext <;> dsimp only <;> omega
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    have h1 := allTriples16_lt j1
    have h2 := allTriples16_lt j2
    exact htriple_inj (htriple_eq_of_set h1.1 h1.2.1 h2.1 h2.2.1 h)
  have hf_surj : ∀ S ∈ (Finset.range 16).powersetCard 3, ∃ j : Fin 560, f j = S := by
    have hcard : (Finset.univ.image f).card = ((Finset.range 16).powersetCard 3).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin,
        Finset.card_powersetCard, Finset.card_range]
      decide
    have hsub : Finset.univ.image f ⊆ (Finset.range 16).powersetCard 3 := by
      intro S hS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
      exact hf_mem j
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro S hS
    rw [← heq] at hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨j, rfl⟩
  have hbij : (Finset.range 16).powersetCard 3 = Finset.univ.image f := by
    ext S; constructor
    · intro hS; obtain ⟨j, rfl⟩ := hf_surj S hS; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
    · intro hS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt := allTriples16_lt j
  set t := allTriples16.getD j.val (0, 0, 0)
  have h12 : t.1 ≠ t.2.1 := by omega
  have h13 : t.1 ≠ t.2.2 := by omega
  have h23 : t.2.1 ≠ t.2.2 := by omega
  have hprod : ∏ v ∈ f j, x v = x t.1 * x t.2.1 * x t.2.2 := by
    change ∏ v ∈ ({t.1, t.2.1, t.2.2} : Finset Nat), x v = _
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
      Finset.prod_singleton]
    ring
  rw [hprod]
  dsimp only [x]; ring

/-- Fast sparse exact integer evaluator for `N(H_r)(face) = ∑_{a<b<c} N(H_r)_{abc} f_a f_b f_c`. -/
def evalNHFaceZ (sp : List (Nat × Nat × Int)) (face : List Int) : Int :=
  let s := (List.range 16).foldl (fun acc v ↦ acc + face.getD v 0) 0
  sp.foldl (fun acc (p, q, c) ↦ acc + c * face.getD p 0 * face.getD q 0 * (s - face.getD p 0 - face.getD q 0)) 0

set_option maxHeartbeats 4000000 in
theorem evalNHFaceZ_eq_sum (r : Fin 11) (face : List Int) :
    evalNHFaceZ (HBasisSparse.getD r.val []) face =
      ∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        NHZ r.val t.1 t.2.1 t.2.2 * (face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0) := by
  have hsp : HBasisSparse.getD r.val [] = toSparsePairs (HBasisZ.getD r.val []) := by
    have hr : r.val < HBasisZ.length := r.isLt
    simp only [HBasisSparse, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
  unfold evalNHFaceZ
  rw [hsp, foldl_add_init, zero_add]
  set s := (List.range 16).foldl (fun acc v ↦ acc + face.getD v 0) 0
  have hs_eq : s = ∑ v ∈ Finset.range 16, face.getD v 0 := by
    dsimp only [s]
    rw [foldl_add_init, zero_add]
    have : ∀ n, ((List.range n).map fun v ↦ face.getD v 0).sum = ∑ v ∈ Finset.range n, face.getD v 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    exact this 16
  have hfilt : ∀ ls : List ((Nat × Nat) × Int),
      ((ls.filterMap fun ((p, q), c) ↦ if c == 0 then none else some (p, q, c)).map
        fun (p, q, c) ↦ c * face.getD p 0 * face.getD q 0 * (s - face.getD p 0 - face.getD q 0)).sum =
      (ls.map fun ((p, q), c) ↦ c * face.getD p 0 * face.getD q 0 * (s - face.getD p 0 - face.getD q 0)).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons x rest ih =>
      rcases x with ⟨⟨p, q⟩, c⟩
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hc : c = 0
      · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, zero_add]; exact ih
      · have hne : (c == 0) = false := by simp [hc]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
  rw [toSparsePairs, hfilt]
  have hlen := HBasisZ_lengths r
  have hlhs_sum : ((allPairs16.zip (HBasisZ.getD r.val [])).map
      fun ((p, q), c) ↦ c * face.getD p 0 * face.getD q 0 * (s - face.getD p 0 - face.getD q 0)).sum =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (HBasisZ.getD r.val []).getD j.val 0 * face.getD pq.1 0 * face.getD pq.2 0 *
          (s - face.getD pq.1 0 - face.getD pq.2 0) :=
    list_zip_sum_eq_fin_sum allPairs16 (HBasisZ.getD r.val []) allPairs16_length hlen
      (fun (p, q) c ↦ c * face.getD p 0 * face.getD q 0 * (s - face.getD p 0 - face.getD q 0))
  rw [hlhs_sum]
  -- Rewrite s - f[p] - f[q] as ∑_{v ∈ range 16, v ≠ p, v ≠ q} f[v], then match each (p,q,v) with sorted triple
  have hsub_sum : ∀ p q : Nat, p < q → q < 16 →
      s - face.getD p 0 - face.getD q 0 =
        ∑ v ∈ ((Finset.range 16).erase p).erase q, face.getD v 0 := by
    intro p q hpq hq16
    have hp : p ∈ Finset.range 16 := Finset.mem_range.mpr (by omega)
    have hq : q ∈ (Finset.range 16).erase p := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hq16⟩
    rw [hs_eq, ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq]; ring
  have hrew_lhs : (∑ j : Fin 120,
      let pq := allPairs16.getD j.val (0, 0)
      (HBasisZ.getD r.val []).getD j.val 0 * face.getD pq.1 0 * face.getD pq.2 0 *
        (s - face.getD pq.1 0 - face.getD pq.2 0)) =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        HEntryZ r.val pq.1 pq.2 * face.getD pq.1 0 * face.getD pq.2 0 *
          (∑ v ∈ ((Finset.range 16).erase pq.1).erase pq.2, face.getD v 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (allPairs16.getD j.val (0, 0)).1 < (allPairs16.getD j.val (0, 0)).2 ∧
        (allPairs16.getD j.val (0, 0)).2 < 16 := allPairs16_lt j
    dsimp only
    have hpidx := (pairIndex16_spec j).1
    have hne : ((allPairs16.getD j.val (0, 0)).1 == (allPairs16.getD j.val (0, 0)).2) = false :=
      beq_false_of_ne (by omega)
    rw [hsub_sum _ _ hlt.1 hlt.2]
    simp only [HEntryZ, hne, hpidx, Bool.false_eq_true, ↓reduceIte]
  rw [hrew_lhs]
  -- Now prove the purely combinatorial identity on Fin 120 × range 16 ↔ Fin 560 × Fin 3!
  have hpair_step : ∀ j : Fin 120,
      let pq := allPairs16.getD j.val (0, 0)
      HEntryZ r.val pq.1 pq.2 * face.getD pq.1 0 * face.getD pq.2 0 *
        (∑ v ∈ ((Finset.range 16).erase pq.1).erase pq.2, face.getD v 0) =
      ∑ v : Fin 16,
        if v.val ≠ pq.1 ∧ v.val ≠ pq.2 then
          HEntryZ r.val pq.1 pq.2 * face.getD pq.1 0 * face.getD pq.2 0 * face.getD v.val 0
        else 0 := by
    intro j
    dsimp only
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun v ↦
      if v ≠ (allPairs16.getD j.val (0, 0)).1 ∧ v ≠ (allPairs16.getD j.val (0, 0)).2 then
        HEntryZ r.val (allPairs16.getD j.val (0, 0)).1 (allPairs16.getD j.val (0, 0)).2 *
          face.getD (allPairs16.getD j.val (0, 0)).1 0 *
          face.getD (allPairs16.getD j.val (0, 0)).2 0 * face.getD v 0
      else 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v; simp [and_assoc, and_comm]
  simp_rw [hpair_step]
  -- On RHS, split NHZ into its 3 summands:
  have hrhs_split : (∑ j : Fin 560,
      let t := allTriples16.getD j.val (0, 0, 0)
      NHZ r.val t.1 t.2.1 t.2.2 * (face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0)) =
      ∑ j : Fin 560, ∑ slot : Fin 3,
        let t := allTriples16.getD j.val (0, 0, 0)
        match slot.val with
        | 0 => HEntryZ r.val t.1 t.2.1 * face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0
        | 1 => HEntryZ r.val t.1 t.2.2 * face.getD t.1 0 * face.getD t.2.2 0 * face.getD t.2.1 0
        | _ => HEntryZ r.val t.2.1 t.2.2 * face.getD t.2.1 0 * face.getD t.2.2 0 * face.getD t.1 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, NHZ]
    ring
  rw [hrhs_split]
  -- Now compare the two finite sums over `Fin 120 × Fin 16` (filtered to `v ≠ p, q`) and `Fin 560 × Fin 3`!
  rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
    Finset.univ_product_univ, ← Finset.sum_filter]
  have hpidx_inv := pairIndex16_inv
  let g : Fin 560 × Fin 3 → Fin 120 × Fin 16 := fun (j, slot) ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    match slot.val with
    | 0 => (⟨pairIndex16 t.1 t.2.1 % 120, Nat.mod_lt _ (by decide)⟩, ⟨t.2.2 % 16, Nat.mod_lt _ (by decide)⟩)
    | 1 => (⟨pairIndex16 t.1 t.2.2 % 120, Nat.mod_lt _ (by decide)⟩, ⟨t.2.1 % 16, Nat.mod_lt _ (by decide)⟩)
    | _ => (⟨pairIndex16 t.2.1 t.2.2 % 120, Nat.mod_lt _ (by decide)⟩, ⟨t.1 % 16, Nat.mod_lt _ (by decide)⟩)
  have hmatch : ∀ x : Fin 560 × Fin 3,
      let (j, v) := g x
      let pq := allPairs16.getD j.val (0, 0)
      let t := allTriples16.getD x.1.val (0, 0, 0)
      match x.2.val with
      | 0 => pq = (t.1, t.2.1) ∧ v.val = t.2.2
      | 1 => pq = (t.1, t.2.2) ∧ v.val = t.2.1
      | _ => pq = (t.2.1, t.2.2) ∧ v.val = t.1 := by
    rintro ⟨j, slot⟩
    set t := allTriples16.getD j.val (0, 0, 0)
    have hlt : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 16 := allTriples16_lt j
    fin_cases slot
    · have h0 := hpidx_inv ⟨t.1, by omega⟩ ⟨t.2.1, by omega⟩ hlt.1
      refine ⟨?_, ?_⟩
      · change allPairs16.getD (pairIndex16 t.1 t.2.1 % 120) (0, 0) = (t.1, t.2.1)
        rw [Nat.mod_eq_of_lt h0.1]; exact h0.2
      · change t.2.2 % 16 = t.2.2
        exact Nat.mod_eq_of_lt hlt.2.2
    · have h1 := hpidx_inv ⟨t.1, by omega⟩ ⟨t.2.2, hlt.2.2⟩ (lt_trans hlt.1 hlt.2.1)
      refine ⟨?_, ?_⟩
      · change allPairs16.getD (pairIndex16 t.1 t.2.2 % 120) (0, 0) = (t.1, t.2.2)
        rw [Nat.mod_eq_of_lt h1.1]; exact h1.2
      · change t.2.1 % 16 = t.2.1
        exact Nat.mod_eq_of_lt (by omega)
    · have h2 := hpidx_inv ⟨t.2.1, by omega⟩ ⟨t.2.2, hlt.2.2⟩ hlt.2.1
      refine ⟨?_, ?_⟩
      · change allPairs16.getD (pairIndex16 t.2.1 t.2.2 % 120) (0, 0) = (t.2.1, t.2.2)
        rw [Nat.mod_eq_of_lt h2.1]; exact h2.2
      · change t.1 % 16 = t.1
        exact Nat.mod_eq_of_lt (by omega)
  have hg_mem : ∀ x : Fin 560 × Fin 3,
      let (j, v) := g x
      let pq := allPairs16.getD j.val (0, 0)
      v.val ≠ pq.1 ∧ v.val ≠ pq.2 := by
    rintro ⟨j, slot⟩
    have hm := hmatch (j, slot)
    have hlt := allTriples16_lt j
    fin_cases slot <;> dsimp only at hm ⊢ <;> rw [hm.1, hm.2] <;> omega
  have htriple_inj := allTriples16_inj
  have hg_inj : Function.Injective g := by
    rintro ⟨j1, s1⟩ ⟨j2, s2⟩ heq
    have hm1 := hmatch (j1, s1)
    have hm2 := hmatch (j2, s2)
    have hlt1 := allTriples16_lt j1
    have hlt2 := allTriples16_lt j2
    have hpq : allPairs16.getD (g (j1, s1)).1.val (0, 0) = allPairs16.getD (g (j2, s2)).1.val (0, 0) :=
      congrArg (fun p ↦ allPairs16.getD p.1.val (0, 0)) heq
    have hv : (g (j1, s1)).2.val = (g (j2, s2)).2.val := congrArg (fun p ↦ p.2.val) heq
    have hset : ∀ x : Fin 560 × Fin 3,
        let t := allTriples16.getD x.1.val (0, 0, 0)
        ({(allPairs16.getD (g x).1.val (0, 0)).1, (allPairs16.getD (g x).1.val (0, 0)).2, (g x).2.val} : Finset Nat) =
        {t.1, t.2.1, t.2.2} := by
      rintro ⟨j, s⟩
      have hm := hmatch (j, s)
      fin_cases s <;> dsimp only at hm ⊢ <;> rw [hm.1, hm.2] <;> ext y <;> simp <;> tauto
    have hsets_eq : ({(allTriples16.getD j1.val (0, 0, 0)).1, (allTriples16.getD j1.val (0, 0, 0)).2.1,
        (allTriples16.getD j1.val (0, 0, 0)).2.2} : Finset Nat) =
        {(allTriples16.getD j2.val (0, 0, 0)).1, (allTriples16.getD j2.val (0, 0, 0)).2.1,
        (allTriples16.getD j2.val (0, 0, 0)).2.2} := by
      rw [← hset (j1, s1), ← hset (j2, s2), hpq, hv]
    have ht_eq : allTriples16.getD j1.val (0, 0, 0) = allTriples16.getD j2.val (0, 0, 0) := by
      have hmem : ∀ y, (y = (allTriples16.getD j1.val (0, 0, 0)).1 ∨
          y = (allTriples16.getD j1.val (0, 0, 0)).2.1 ∨
          y = (allTriples16.getD j1.val (0, 0, 0)).2.2) ↔
          (y = (allTriples16.getD j2.val (0, 0, 0)).1 ∨
          y = (allTriples16.getD j2.val (0, 0, 0)).2.1 ∨
          y = (allTriples16.getD j2.val (0, 0, 0)).2.2) := fun y ↦ by
        simpa [Finset.mem_insert, Finset.mem_singleton] using congrArg (y ∈ ·) hsets_eq
      set t1 := allTriples16.getD j1.val (0, 0, 0)
      set t2 := allTriples16.getD j2.val (0, 0, 0)
      have ha1 := (hmem t1.1).mp (Or.inl rfl)
      have hb1 := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
      have hc1 := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
      have ha2 := (hmem t2.1).mpr (Or.inl rfl)
      have hb2 := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
      have hc2 := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
      ext <;> omega
    have hj_eq : j1 = j2 := htriple_inj ht_eq
    subst hj_eq
    congr 1
    fin_cases s1 <;> fin_cases s2 <;> dsimp only at hm1 hm2 <;>
      first | rfl | (exfalso; rw [hm1.2, hm2.2] at hv; omega)
  have hcard : (Finset.univ.image g).card =
      ((Finset.univ : Finset (Fin 120 × Fin 16)).filter fun x ↦
        x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).1 ∧ x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).2).card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    have hfilt_card : ((Finset.univ : Finset (Fin 120 × Fin 16)).filter fun x ↦
        x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).1 ∧ x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).2).card =
        ∑ j : Fin 120, ((Finset.univ : Finset (Fin 16)).filter fun v ↦
          v.val ≠ (allPairs16.getD j.val (0, 0)).1 ∧ v.val ≠ (allPairs16.getD j.val (0, 0)).2).card := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfilt_card]
    have h14 : ∀ j : Fin 120, ((Finset.univ : Finset (Fin 16)).filter fun v ↦
        v.val ≠ (allPairs16.getD j.val (0, 0)).1 ∧ v.val ≠ (allPairs16.getD j.val (0, 0)).2).card = 14 := by
      intro j
      have hlt := allPairs16_lt j
      set pq := allPairs16.getD j.val (0, 0)
      let p1 : Fin 16 := ⟨pq.1, by omega⟩
      let p2 : Fin 16 := ⟨pq.2, hlt.2⟩
      have hne : p1 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
      have hset : ((Finset.univ : Finset (Fin 16)).filter fun v ↦ v.val ≠ pq.1 ∧ v.val ≠ pq.2) =
          ((Finset.univ : Finset (Fin 16)).erase p1).erase p2 := by
        ext v; simp [Fin.ext_iff, p1, p2, and_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    simp only [h14, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hsub : Finset.univ.image g ⊆
      (Finset.univ : Finset (Fin 120 × Fin 16)).filter fun x ↦
        x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).1 ∧ x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).2 := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_mem x⟩
  have hset_eq : ((Finset.univ : Finset (Fin 120 × Fin 16)).filter fun x ↦
      x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).1 ∧ x.2.val ≠ (allPairs16.getD x.1.val (0, 0)).2) =
      Finset.univ.image g :=
    (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  rw [hset_eq, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hm := hmatch x
  rcases x with ⟨j, slot⟩
  fin_cases slot <;> dsimp only at hm ⊢ <;> rw [hm.1, hm.2] <;> rfl

/-- Fast exact integer evaluator for `∑_{k : Fin 66} R(e_r)_k * defectForcingZ_k`. -/
def evalForcingMobiusZ (up3i up30 : List (List Int)) (r : Nat) : Int :=
  (List.range 11).foldl (fun acc b ↦
    acc + mobiusU.getD b 0 *
      (((up3i.getD r []).getD b 0 + (up3i.getD b []).getD r 0) -
       ((up30.getD r []).getD b 0 + (up30.getD b []).getD r 0))) 0

theorem evalForcingMobiusZ_eq_sum (pt : List Int) (faceIdx : Nat) (r : Fin 11) :
    let (_, low2Top, low3Bilin) := computeLowData pt
    let lowTops := linLowerTopsZ pt
    let up3i := computeUp3Bilin low2Top low3Bilin (linUpperFaceZ pt lowTops faceIdx) faceIdx
    let up30 := computeUp3Bilin low2Top low3Bilin (linUpperFaceZ pt lowTops 0) 0
    evalForcingMobiusZ up3i up30 r.val =
      ∑ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        RBasisZ r.val ab.1 ab.2 * defectForcingZ ab.1 ab.2 pt faceIdx := by
  have hlows_eq : (computeLowData pt).1.map (fun f ↦ f.getD 15 0) = linLowerTopsZ pt := by
    simp [computeLowData, linLowerTopsZ, List.map_map, Function.comp_def]
  dsimp only
  unfold evalForcingMobiusZ
  rw [foldl_add_init, zero_add]
  have hsum11 : ((List.range 11).map fun b ↦
      mobiusU.getD b 0 *
        (((computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
            (linUpperFaceZ pt (linLowerTopsZ pt) faceIdx) faceIdx).getD r.val []).getD b 0 +
         ((computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
            (linUpperFaceZ pt (linLowerTopsZ pt) faceIdx) faceIdx).getD b []).getD r.val 0 -
         (((computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
            (linUpperFaceZ pt (linLowerTopsZ pt) 0) 0).getD r.val []).getD b 0 +
          ((computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
            (linUpperFaceZ pt (linLowerTopsZ pt) 0) 0).getD b []).getD r.val 0))).sum =
      ∑ b : Fin 11, mobiusU.getD b.val 0 *
        ((up3BilinZ pt faceIdx r.val b.val + up3BilinZ pt faceIdx b.val r.val) -
         (up3BilinZ pt 0 r.val b.val + up3BilinZ pt 0 b.val r.val)) := by
    have : ∀ n (f : Nat → Int), ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [this, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [up3BilinZ, hlows_eq]
  rw [hsum11]
  -- Match each b : Fin 11 with the unique k : Fin 66 having pair {min r b, max r b}!
  let idxOf : Fin 11 → Fin 66 := fun b ↦
    let a := min r.val b.val
    let c := max r.val b.val
    ⟨(a * (23 - a) / 2 + (c - a)) % 66, Nat.mod_lt _ (by decide)⟩
  have hidx_spec : ∀ r' : Fin 11, ∀ b : Fin 11,
      allParamPairs11.getD ((min r'.val b.val * (23 - min r'.val b.val) / 2 + (max r'.val b.val - min r'.val b.val)) % 66) (0, 0) =
        (min r'.val b.val, max r'.val b.val) := by
    have hok : ((List.range 11).all fun r' ↦ (List.range 11).all fun b ↦
        allParamPairs11.getD ((min r' b * (23 - min r' b) / 2 + (max r' b - min r' b)) % 66) (0, 0) ==
          (min r' b, max r' b)) = true := rfl
    intro r' b
    simp only [List.all_eq_true, beq_iff_eq] at hok
    exact hok r'.val (List.mem_range.mpr r'.isLt) b.val (List.mem_range.mpr b.isLt)
  have hidx_inj : Function.Injective idxOf := by
    intro b1 b2 h
    have h1 := hidx_spec r b1
    have h2 := hidx_spec r b2
    have heq : (idxOf b1).val = (idxOf b2).val := congrArg Fin.val h
    have hpair : (min r.val b1.val, max r.val b1.val) = (min r.val b2.val, max r.val b2.val) := by
      rw [← h1, ← h2]; exact congrArg (allParamPairs11.getD · (0, 0)) heq
    have hmin := congrArg Prod.fst hpair
    have hmax := congrArg Prod.snd hpair
    apply Fin.ext; omega
  have huniq : ∀ k1 k2 : Fin 66, allParamPairs11.getD k1.val (0, 0) = allParamPairs11.getD k2.val (0, 0) → k1 = k2 := by
    have hmono : (allParamPairs11.zip allParamPairs11.tail).all (fun (p1, p2) ↦
        decide (p1.1 * 16 + p1.2 < p2.1 * 16 + p2.2)) = true := rfl
    let key : Fin 66 → Nat := fun k ↦
      let ab := allParamPairs11.getD k.val (0, 0)
      ab.1 * 16 + ab.2
    have hstep1 : ∀ k : Fin 65, key ⟨k.val, by omega⟩ < key ⟨k.val + 1, by omega⟩ := by
      intro k
      have hlt_zip : k.val < (allParamPairs11.zip allParamPairs11.tail).length := by
        rw [List.length_zip, List.length_tail, allParamPairs11_length]; omega
      have hmem := List.all_eq_true.mp hmono _ (List.getElem_mem hlt_zip)
      have h1 : k.val < allParamPairs11.length := by rw [allParamPairs11_length]; omega
      have h2 : k.val + 1 < allParamPairs11.length := by rw [allParamPairs11_length]; omega
      have htail : allParamPairs11.tail[k.val]'(by rw [List.length_tail, allParamPairs11_length]; omega) =
          allParamPairs11[k.val + 1]'h2 := by simp
      simp only [List.getElem_zip, htail] at hmem
      dsimp only [key]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact of_decide_eq_true hmem
    have hsm : StrictMono key := by
      intro a b hab
      have hstep : ∀ n : Nat, ∀ ha : a.val + n + 1 < 66,
          key a < key ⟨a.val + n + 1, ha⟩ := by
        intro n; induction n with
        | zero => intro ha; exact hstep1 ⟨a.val, by omega⟩
        | succ n ih => intro ha; exact lt_trans (ih (by omega)) (hstep1 ⟨a.val + n + 1, by omega⟩)
      have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb]; exact hstep (b.val - a.val - 1) (by omega)
    intro k1 k2 heq
    exact hsm.injective (by dsimp only [key]; rw [heq])
  have hzero_out : ∀ k : Fin 66, k ∉ Finset.univ.image idxOf →
      let ab := allParamPairs11.getD k.val (0, 0)
      RBasisZ r.val ab.1 ab.2 = 0 := by
    intro k hk
    have hlt := allParamPairs11_lt k
    set ab := allParamPairs11.getD k.val (0, 0)
    have hne1 : ab.1 ≠ r.val := by
      intro h1
      apply hk; apply Finset.mem_image.mpr
      refine ⟨⟨ab.2, hlt.2⟩, Finset.mem_univ _, ?_⟩
      apply huniq
      rw [hidx_spec r ⟨ab.2, hlt.2⟩]
      dsimp only; rw [← h1, Nat.min_eq_left hlt.1, Nat.max_eq_right hlt.1]
    have hne2 : ab.2 ≠ r.val := by
      intro h2
      apply hk; apply Finset.mem_image.mpr
      refine ⟨⟨ab.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply huniq
      rw [hidx_spec r ⟨ab.1, by omega⟩]
      dsimp only; rw [← h2, Nat.min_eq_right hlt.1, Nat.max_eq_left hlt.1]
    simp [RBasisZ, hne1, hne2]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxOf))
    (fun k _ hnot ↦ by rw [hzero_out k hnot, zero_mul]),
    Finset.sum_image (fun a _ b _ h ↦ hidx_inj h)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hp := hidx_spec r b
  have hpair : (min r.val b.val, max r.val b.val) =
      allParamPairs11.getD (idxOf b).val (0, 0) := hp.symm
  have hpair' : allParamPairs11.getD (idxOf b).val (0, 0) = (min r.val b.val, max r.val b.val) := hp
  rw [hpair']
  rcases lt_trichotomy r.val b.val with hlt | heq | hgt
  · have hne : (r.val == b.val) = false := by simp; omega
    have hne' : (b.val == r.val) = false := by simp; omega
    simp only [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le, RBasisZ, defectForcingZ,
      hne, hne', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, add_zero]
  · simp only [heq, Nat.min_self, Nat.max_self, RBasisZ, defectForcingZ, beq_self_eq_true, ↓reduceIte]
    ring
  · have hne : (b.val == r.val) = false := by simp; omega
    simp only [Nat.min_eq_right hgt.le, Nat.max_eq_left hgt.le, RBasisZ, defectForcingZ,
      hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, zero_add]
    ring

def evalDepTriplesMod3 (pf : Nat) : List Nat :=
  depTriples16.map fun (a, b, c) ↦
    (((pf >>> (2 * a)) &&& 3) * ((pf >>> (2 * b)) &&& 3) * ((pf >>> (2 * c)) &&& 3)) % 3

def evalDepTriplesBS (pf : Nat) : Nat × Nat :=
  listToBS (evalDepTriplesMod3 pf)

theorem evalDepTriplesBS_valid_and_get (face : List Int) :
    BSValid 559 (evalDepTriplesBS (packFaceMod3 face)) ∧
    ∀ k : Fin 559, bsGet (evalDepTriplesBS (packFaceMod3 face)) k.val =
      let t := allTriples16.getD (k.val + 1) (0, 0, 0)
      ((face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0 : Int) : ZMod 3) := by
  have hlt : ∀ d ∈ evalDepTriplesMod3 (packFaceMod3 face), d < 3 := by
    intro d hd
    simp only [evalDepTriplesMod3, List.mem_map] at hd
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := hd
    exact Nat.mod_lt _ (by decide)
  have hlen : (evalDepTriplesMod3 (packFaceMod3 face)).length = 559 := by
    simp [evalDepTriplesMod3, depTriples16_length]
  have hspec := listToBS_valid_and_get hlt
  rw [hlen] at hspec
  refine ⟨hspec.1, fun k ↦ ?_⟩
  unfold evalDepTriplesBS
  rw [hspec.2 k.val k.isLt]
  have hk_lt : k.val < depTriples16.length := by rw [depTriples16_length]; exact k.isLt
  have hget : (evalDepTriplesMod3 (packFaceMod3 face)).getD k.val 0 =
      let t := depTriples16.getD k.val (0, 0, 0)
      (((packFaceMod3 face >>> (2 * t.1)) &&& 3) * ((packFaceMod3 face >>> (2 * t.2.1)) &&& 3) *
        ((packFaceMod3 face >>> (2 * t.2.2)) &&& 3)) % 3 := by
    simp only [evalDepTriplesMod3, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some]
  rw [hget, depTriples16_getD k]
  have ht_lt := allTriples16_lt ⟨k.val + 1, by omega⟩
  set t := allTriples16.getD (k.val + 1) (0, 0, 0)
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
    faceGet_packFaceMod3_zmod3 face t.1 (by omega),
    faceGet_packFaceMod3_zmod3 face t.2.1 (by omega),
    faceGet_packFaceMod3_zmod3 face t.2.2 ht_lt.2.2]
  push_cast; rfl

def evalDepForcingMod3 (up3i up30 : List (List Int)) : List Nat :=
  depParamPairs11.map fun (a, b) ↦
    let v : Int := if a == b then
      (up3i.getD a []).getD a 0 - (up30.getD a []).getD a 0
    else
      ((up3i.getD a []).getD b 0 + (up3i.getD b []).getD a 0) -
        ((up30.getD a []).getD b 0 + (up30.getD b []).getD a 0)
    (v.emod 3).toNat

def evalDepForcingBS (up3i up30 : List (List Int)) : Nat × Nat :=
  listToBS (evalDepForcingMod3 up3i up30)

theorem evalDepForcingBS_valid_and_get (pt : List Int) (faceIdx : Nat) :
    let (_, low2Top, low3Bilin) := computeLowData pt
    let lowTops := linLowerTopsZ pt
    let up3i := computeUp3Bilin low2Top low3Bilin (linUpperFaceZ pt lowTops faceIdx) faceIdx
    let up30 := computeUp3Bilin low2Top low3Bilin (linUpperFaceZ pt lowTops 0) 0
    BSValid 55 (evalDepForcingBS up3i up30) ∧
    ∀ k : Fin 55, bsGet (evalDepForcingBS up3i up30) k.val =
      let ab := allParamPairs11.getD (k.val + 11) (0, 0)
      ((defectForcingZ ab.1 ab.2 pt faceIdx : Int) : ZMod 3) := by
  have hlows_eq : (computeLowData pt).1.map (fun f ↦ f.getD 15 0) = linLowerTopsZ pt := by
    simp [computeLowData, linLowerTopsZ, List.map_map, Function.comp_def]
  dsimp only
  set up3i := computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
    (linUpperFaceZ pt (linLowerTopsZ pt) faceIdx) faceIdx
  set up30 := computeUp3Bilin (computeLowData pt).2.1 (computeLowData pt).2.2
    (linUpperFaceZ pt (linLowerTopsZ pt) 0) 0
  have hlt : ∀ d ∈ evalDepForcingMod3 up3i up30, d < 3 := by
    intro d hd
    simp only [evalDepForcingMod3, List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    set v : Int := if (a == b) = true then
      (up3i.getD a []).getD a 0 - (up30.getD a []).getD a 0
    else
      (up3i.getD a []).getD b 0 + (up3i.getD b []).getD a 0 -
        ((up30.getD a []).getD b 0 + (up30.getD b []).getD a 0)
    have h1 := Int.emod_nonneg v (by decide : (3 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos v (by decide : (0 : Int) < 3)
    exact (Int.toNat_lt h1).mpr h2
  have hlen : (evalDepForcingMod3 up3i up30).length = 55 := by
    simp [evalDepForcingMod3, depParamPairs11_length]
  have hspec := listToBS_valid_and_get hlt
  rw [hlen] at hspec
  refine ⟨hspec.1, fun k ↦ ?_⟩
  unfold evalDepForcingBS
  rw [hspec.2 k.val k.isLt]
  have hk_lt : k.val < depParamPairs11.length := by rw [depParamPairs11_length]; exact k.isLt
  have hget : (evalDepForcingMod3 up3i up30).getD k.val 0 =
      let ab := depParamPairs11.getD k.val (0, 0)
      let v : Int := if ab.1 == ab.2 then
        (up3i.getD ab.1 []).getD ab.1 0 - (up30.getD ab.1 []).getD ab.1 0
      else
        ((up3i.getD ab.1 []).getD ab.2 0 + (up3i.getD ab.2 []).getD ab.1 0) -
          ((up30.getD ab.1 []).getD ab.2 0 + (up30.getD ab.2 []).getD ab.1 0)
      (v.emod 3).toNat := by
    simp only [evalDepForcingMod3, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some]
  rw [hget, depParamPairs11_getD k]
  have hmod : ∀ z : Int, (((z.emod 3).toNat : Nat) : ZMod 3) = (z : ZMod 3) := by
    intro z
    have hnn : 0 ≤ z.emod 3 := Int.emod_nonneg z (by decide)
    have hcast : (((z.emod 3).toNat : Nat) : Int) = z.emod 3 := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, hcast]
    exact ZMod.intCast_mod z 3
  rw [hmod]
  simp only [defectForcingZ, up3BilinZ, hlows_eq, up3i, up30]

def checkDeg3ChunkAux (N1 N : Nat) (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let (lows, low2Top, low3Bilin) := computeLowData pt
    let lowTops := linLowerTopsZ pt
    let l0 := linLowerFaceZ pt 0
    let u0 := linUpperFaceZ pt lowTops 0
    let tl0 := evalDepTriplesBS (packFaceMod3 l0)
    let tu0 := evalDepTriplesBS (packFaceMod3 u0)
    let up30 := computeUp3Bilin low2Top low3Bilin u0 0
    let g_l0 := evalGFaceZ l0
    let g_u0 := evalGFaceZ u0
    let nh_l0 := HBasisSparse.map fun sp ↦ evalNHFaceZ sp l0
    let nh_u0 := HBasisSparse.map fun sp ↦ evalNHFaceZ sp u0
    let _ := lows
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := linLowerFaceZ pt faceIdx
      let ui := linUpperFaceZ pt lowTops faceIdx
      let tli := evalDepTriplesBS (packFaceMod3 li)
      let tui := evalDepTriplesBS (packFaceMod3 ui)
      let tRow := bsDefect4 N1 tli tl0 tui tu0
      let up3i := computeUp3Bilin low2Top low3Bilin ui faceIdx
      let fRow := evalDepForcingBS up3i up30
      let row := bsConcat N1 tRow fRow
      let g_ok := evalGFaceZ li - g_l0 - evalGFaceZ ui + g_u0 == 0
      let nh_ok := (List.range 11).all fun r ↦
        let sp := HBasisSparse.getD r []
        (evalNHFaceZ sp li - nh_l0.getD r 0 - evalNHFaceZ sp ui + nh_u0.getD r 0) +
          evalForcingMobiusZ up3i up30 r == 0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0) &&
        g_ok && nh_ok

def checkDeg3Chunk (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  checkDeg3ChunkAux 559 614 tables chunk

theorem checkDeg3Chunk_sound {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN : 614 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 614 bGroups = true)
    (hchk : checkDeg3Chunk (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hpt : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) :
    (∀ j : Fin 614,
      (∑ k : Fin 614,
        (if k.val < 559 then
          let t := allTriples16.getD (k.val + 1) (0, 0, 0)
          ((defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : Int) : ZMod 3)
        else
          let ab := allParamPairs11.getD (k.val - 559 + 11) (0, 0)
          ((defectForcingZ ab.1 ab.2 pt faceIdx : Int) : ZMod 3)) *
          ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)) =
        if rowIdx = j.val then 1 else 0) ∧
    ((∑ j : Fin 560,
      let t := allTriples16.getD j.val (0, 0, 0)
      g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 *
        defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx) = 0) ∧
    (∀ r : Fin 11,
      (∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        NHZ r.val t.1 t.2.1 t.2.2 * defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx) +
      (∑ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        RBasisZ r.val ab.1 ab.2 * defectForcingZ ab.1 ab.2 pt faceIdx) = 0) := by
  set lowTops := linLowerTopsZ pt
  set l0 := linLowerFaceZ pt 0
  set u0 := linUpperFaceZ pt lowTops 0
  set li := linLowerFaceZ pt faceIdx
  set ui := linUpperFaceZ pt lowTops faceIdx
  set lowData := computeLowData pt
  set up30 := computeUp3Bilin lowData.2.1 lowData.2.2 u0 0
  set up3i := computeUp3Bilin lowData.2.1 lowData.2.2 ui faceIdx
  have h1 : ∀ N1 N : Nat, checkDeg3ChunkAux N1 N (buildTables bGroups) chunk = true →
      let tRow := bsDefect4 N1 (evalDepTriplesBS (packFaceMod3 li)) (evalDepTriplesBS (packFaceMod3 l0))
        (evalDepTriplesBS (packFaceMod3 ui)) (evalDepTriplesBS (packFaceMod3 u0))
      let row := bsConcat N1 tRow (evalDepForcingBS up3i up30)
      q < 1 <<< (laneW * N) ∧
      (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) = 0 ∧
      3 * q + (1 <<< (laneW * rowIdx)) = mulRowFour (buildTables bGroups) row.1 row.2 0 ∧
      evalGFaceZ li - evalGFaceZ l0 - evalGFaceZ ui + evalGFaceZ u0 = 0 ∧
      ∀ r ∈ List.range 11,
        (evalNHFaceZ (HBasisSparse.getD r []) li -
         (HBasisSparse.map fun sp ↦ evalNHFaceZ sp l0).getD r 0 -
         evalNHFaceZ (HBasisSparse.getD r []) ui +
         (HBasisSparse.map fun sp ↦ evalNHFaceZ sp u0).getD r 0) +
        evalForcingMobiusZ up3i up30 r = 0 := by
    intro N1 N hNchk
    simp only [checkDeg3ChunkAux, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hNchk
    obtain ⟨⟨⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩, hg_ok⟩, hnh_ok⟩ := hNchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    exact ⟨hqlt, hqmask, hmul, hg_ok, hnh_ok⟩
  obtain ⟨hqlt, hqmask, hmul, hg_ok, hnh_ok⟩ := h1 559 614 hchk
  have htl0 := evalDepTriplesBS_valid_and_get l0
  have htu0 := evalDepTriplesBS_valid_and_get u0
  have htli := evalDepTriplesBS_valid_and_get li
  have htui := evalDepTriplesBS_valid_and_get ui
  have htRow := bsDefect4_valid_and_get htli.1 htl0.1 htui.1 htu0.1
  have hfRow := evalDepForcingBS_valid_and_get pt faceIdx
  dsimp only at hfRow
  have hrow := bsConcat_valid_and_get htRow.1 hfRow.1
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
    refine Eq.trans ?_ hdot
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine congrArg (· * _) ?_
    by_cases hk : k.val < 559
    · simp only [hk, ↓reduceIte]
      have hbit := hrow.2.1 k.val hk
      rw [htRow.2 k.val hk, htli.2 ⟨k.val, hk⟩, htl0.2 ⟨k.val, hk⟩,
        htui.2 ⟨k.val, hk⟩, htu0.2 ⟨k.val, hk⟩] at hbit
      dsimp only at hbit ⊢
      rw [hbit]
      have hcast : ∀ a b c d : Int,
          ((a - b - c + d : Int) : ZMod 3) = (a : ZMod 3) - (b : ZMod 3) - (c : ZMod 3) + (d : ZMod 3) :=
        fun _ _ _ _ ↦ by push_cast; rfl
      exact hcast _ _ _ _
    · simp only [hk, ↓reduceIte]
      have hk2 : k.val - 559 < 55 := by omega
      have hadd : 559 + (k.val - 559) = k.val := by omega
      have hbit := hrow.2.2 (k.val - 559) hk2
      rw [hadd, hfRow.2 ⟨k.val - 559, hk2⟩] at hbit
      exact hbit.symm
  · rw [evalGFaceZ_eq_sum li, evalGFaceZ_eq_sum l0, evalGFaceZ_eq_sum ui, evalGFaceZ_eq_sum u0] at hg_ok
    rw [← hg_ok]
    simp only [defectTripleZ, lowTops, l0, li, u0, ui]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · intro r
    have hr := hnh_ok r.val (List.mem_range.mpr r.isLt)
    have hget_l0 : (HBasisSparse.map fun sp ↦ evalNHFaceZ sp l0).getD r.val 0 =
        evalNHFaceZ (HBasisSparse.getD r.val []) l0 := by
      have hlen : r.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact r.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some]
    have hget_u0 : (HBasisSparse.map fun sp ↦ evalNHFaceZ sp u0).getD r.val 0 =
        evalNHFaceZ (HBasisSparse.getD r.val []) u0 := by
      have hlen : r.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact r.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some]
    rw [hget_l0, hget_u0, evalNHFaceZ_eq_sum r li, evalNHFaceZ_eq_sum r l0,
      evalNHFaceZ_eq_sum r ui, evalNHFaceZ_eq_sum r u0] at hr
    have hfm := evalForcingMobiusZ_eq_sum pt faceIdx r
    dsimp only at hfm
    rw [hfm] at hr
    rw [← hr]
    refine congrArg (· + _) ?_
    simp only [defectTripleZ, lowTops, l0, li, u0, ui]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Master Degree 3 kernel classification from a verified `614 × 614` certificate over `ZMod 3`. -/
theorem deg3_kernel_of_chunks
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : 614 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 614 bGroups = true)
    (hcov : checkChunkCoverage 614 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg3Chunk (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin 560 → K) (v : Fin 66 → K)
    (hcv : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c j) +
      (∑ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v k) = 0) :
    ∃ (lam : K) (w : Fin 11 → K),
      (∀ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        c j = lam * ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K) +
          ∑ r : Fin 11, w r * (NHZ r.val t.1 t.2.1 t.2.2 : K)) ∧
      (∀ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        v k = ∑ r : Fin 11, w r * (RBasisZ r.val ab.1 ab.2 : K)) := by
  -- Solve for w from v[0..10] (pairs (0,0), (0,1), ..., (0,10)) using mobiusU[0] = -2 ≠ 0,
  -- and lam from c[0] (triple (0,1,2) with g_0 g_1 g_2 = 1).
  have hm0 : (mobiusU.getD 0 0 : K) = (-2 : K) := by norm_num [mobiusU]
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hm0ne : (mobiusU.getD 0 0 : K) ≠ 0 := by rw [hm0]; norm_num
  let w0 : K := v ⟨0, by decide⟩ / (2 * (mobiusU.getD 0 0 : K))
  let w : Fin 11 → K := fun r ↦
    if hr : r.val = 0 then w0
    else (v ⟨r.val, by omega⟩ - (mobiusU.getD r.val 0 : K) * w0) / (mobiusU.getD 0 0 : K)
  let lam : K := c ⟨0, by decide⟩ - ∑ r : Fin 11, w r * (NHZ r.val 0 1 2 : K)
  refine ⟨lam, w, ?_⟩
  let c' : Fin 560 → K := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    c j - (lam * ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K) +
      ∑ r : Fin 11, w r * (NHZ r.val t.1 t.2.1 t.2.2 : K))
  let v' : Fin 66 → K := fun k ↦
    let ab := allParamPairs11.getD k.val (0, 0)
    v k - ∑ r : Fin 11, w r * (RBasisZ r.val ab.1 ab.2 : K)
  have hc'0 : c' ⟨0, by decide⟩ = 0 := by
    have ht0 : allTriples16.getD 0 (0, 0, 0) = (0, 1, 2) := rfl
    have hg0 : g4MaskZ 0 * g4MaskZ 1 * g4MaskZ 2 = 1 := rfl
    dsimp only [c', lam]
    rw [ht0, hg0]; push_cast; ring
  have hv'_free : ∀ b : Fin 11, v' ⟨b.val, by omega⟩ = 0 := by
    intro b
    have hab : allParamPairs11.getD b.val (0, 0) = (0, b.val) := by
      have : ∀ b' : Fin 11, allParamPairs11.getD b'.val (0, 0) = (0, b'.val) := by decide
      exact this b
    dsimp only [v']
    rw [hab]
    by_cases hb0 : b.val = 0
    · have hb_eq : b = ⟨0, by decide⟩ := Fin.ext hb0
      subst hb_eq
      have hsum : ∑ r : Fin 11, w r * (RBasisZ r.val 0 0 : K) =
          w ⟨0, by decide⟩ * (2 * (mobiusU.getD 0 0 : K)) := by
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · simp [RBasisZ]
        · intro r _ hr
          have hne : (0 == r.val) = false := by simp; exact fun h ↦ hr (Fin.ext h.symm)
          simp [RBasisZ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      dsimp only [w, w0]
      simp only [↓reduceDIte]
      field_simp [hm0ne, h2ne]
      ring
    · have hsum : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
          w ⟨0, by decide⟩ * (mobiusU.getD b.val 0 : K) + w b * (mobiusU.getD 0 0 : K) := by
        have hne0b : (⟨0, by decide⟩ : Fin 11) ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
        have hpair : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
            ∑ r ∈ ({⟨0, by decide⟩, b} : Finset (Fin 11)), w r * (RBasisZ r.val 0 b.val : K) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
          have h2 : (0 == r.val) = false := by simp; exact fun h ↦ hr.1 (Fin.ext h.symm)
          have h3 : (b.val == r.val) = false := by simp; exact fun h ↦ hr.2 (Fin.ext h.symm)
          simp [RBasisZ, h1, h2, h3]
        rw [hpair, Finset.sum_pair hne0b]
        have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
        have h2 : (b.val == 0) = false := by simp [hb0]
        simp [RBasisZ, h1, h2]
      rw [hsum]
      dsimp only [w]
      simp only [↓reduceDIte, hb0]
      field_simp [hm0ne]
      ring
  -- Now apply 614 × 614 mod-3 invertibility to (c'[1..559], v'[11..65])!
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkChunkCoverage_spec hcov
  set flat := flattenChunks chunks
  let M : Matrix (Fin 614) (Fin 614) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if k.val < 559 then
      let t := allTriples16.getD (k.val + 1) (0, 0, 0)
      defectTripleZ t.1 t.2.1 t.2.2 r.2.1 r.2.2.1
    else
      let ab := allParamPairs11.getD (k.val - 559 + 11) (0, 0)
      defectForcingZ ab.1 ab.2 r.2.1 r.2.2.1
  let B : Matrix (Fin 614) (Fin 614) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  let x : Fin 614 → K := fun k ↦
    if hk : k.val < 559 then c' ⟨k.val + 1, by omega⟩
    else v' ⟨k.val - 559 + 11, by omega⟩
  have hx_zero : ∀ k : Fin 614, x k = 0 := by
    apply injective_of_zmod3_inv M B
    · intro i j
      have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
      set r := flat[i.val]'hi_lt with hr_def
      have hr_row : r.1 = i.val := hrow_idx i
      have hr_mem : r ∈ flat := List.getElem_mem hi_lt
      simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hdot := (checkDeg3Chunk_sound hN hsmall hb (hchunks ch hch) hpt hsf).1 j
      have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
      have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
      have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
      refine Eq.trans ?_ (by simpa only [B, hrow_eq, Fin.ext_iff] using hdot)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [M]
      rw [hpt_eq, hface_eq]
      split_ifs <;> rfl
    · intro i
      have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
      set r := flat[i.val]'hi_lt with hr_def
      have hok := hvalid_rows r (List.getElem_mem hi_lt)
      have hr_mem : r ∈ flat := List.getElem_mem hi_lt
      simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hsound := checkDeg3Chunk_sound hN hsmall hb (hchunks ch hch) hpt hsf
      have hG0 := hsound.2.1
      have hNH0 := hsound.2.2
      have hpt_eq : r.2.1 = pt := by rw [← heq]
      have hface_eq : r.2.2.1 = faceIdx := by rw [← heq]
      have hcv'_row :
          (∑ j : Fin 560,
            let t := allTriples16.getD j.val (0, 0, 0)
            (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c' j) +
          (∑ k : Fin 66,
            let ab := allParamPairs11.getD k.val (0, 0)
            (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v' k) = 0 := by
        have h0 := hcv pt faceIdx (hpt_eq ▸ hok.1) (hface_eq ▸ hok.2.1) (hface_eq ▸ hok.2.2)
        have hG0K : (∑ j : Fin 560,
            let t := allTriples16.getD j.val (0, 0, 0)
            (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) *
              ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K)) = 0 := by
          have hz := congrArg (Int.cast (R := K)) hG0
          push_cast at hz
          simpa [mul_comm] using hz
        have hNH0K : ∀ r : Fin 11,
            (∑ j : Fin 560,
              let t := allTriples16.getD j.val (0, 0, 0)
              (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * (NHZ r.val t.1 t.2.1 t.2.2 : K)) +
            (∑ k : Fin 66,
              let ab := allParamPairs11.getD k.val (0, 0)
              (defectForcingZ ab.1 ab.2 pt faceIdx : K) * (RBasisZ r.val ab.1 ab.2 : K)) = 0 := by
          intro r
          have hz := congrArg (Int.cast (R := K)) (hNH0 r)
          push_cast at hz
          simpa [mul_comm] using hz
        simp only [c', v', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ j : Fin 560,
            (defectTripleZ (allTriples16.getD j.val (0, 0, 0)).1
              (allTriples16.getD j.val (0, 0, 0)).2.1
              (allTriples16.getD j.val (0, 0, 0)).2.2 pt faceIdx : K) *
            (lam * ((g4MaskZ (allTriples16.getD j.val (0, 0, 0)).1 *
              g4MaskZ (allTriples16.getD j.val (0, 0, 0)).2.1 *
              g4MaskZ (allTriples16.getD j.val (0, 0, 0)).2.2 : Int) : K)) = 0 := by
          rw [show (∑ j : Fin 560, _) = lam * ∑ j : Fin 560,
            (defectTripleZ (allTriples16.getD j.val (0, 0, 0)).1
              (allTriples16.getD j.val (0, 0, 0)).2.1
              (allTriples16.getD j.val (0, 0, 0)).2.2 pt faceIdx : K) *
            ((g4MaskZ (allTriples16.getD j.val (0, 0, 0)).1 *
              g4MaskZ (allTriples16.getD j.val (0, 0, 0)).2.1 *
              g4MaskZ (allTriples16.getD j.val (0, 0, 0)).2.2 : Int) : K) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _]
          rw [hG0K, mul_zero]
        have h2 : (∑ j : Fin 560,
            (defectTripleZ (allTriples16.getD j.val (0, 0, 0)).1
              (allTriples16.getD j.val (0, 0, 0)).2.1
              (allTriples16.getD j.val (0, 0, 0)).2.2 pt faceIdx : K) *
            ∑ r : Fin 11, w r * (NHZ r.val (allTriples16.getD j.val (0, 0, 0)).1
              (allTriples16.getD j.val (0, 0, 0)).2.1
              (allTriples16.getD j.val (0, 0, 0)).2.2 : K)) +
          (∑ k : Fin 66,
            (defectForcingZ (allParamPairs11.getD k.val (0, 0)).1
              (allParamPairs11.getD k.val (0, 0)).2 pt faceIdx : K) *
            ∑ r : Fin 11, w r * (RBasisZ r.val (allParamPairs11.getD k.val (0, 0)).1
              (allParamPairs11.getD k.val (0, 0)).2 : K)) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin 66)), ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hpull :
              (∑ j : Fin 560,
                (defectTripleZ (allTriples16.getD j.val (0, 0, 0)).1
                  (allTriples16.getD j.val (0, 0, 0)).2.1
                  (allTriples16.getD j.val (0, 0, 0)).2.2 pt faceIdx : K) *
                (w r * (NHZ r.val (allTriples16.getD j.val (0, 0, 0)).1
                  (allTriples16.getD j.val (0, 0, 0)).2.1
                  (allTriples16.getD j.val (0, 0, 0)).2.2 : K))) +
              (∑ k : Fin 66,
                (defectForcingZ (allParamPairs11.getD k.val (0, 0)).1
                  (allParamPairs11.getD k.val (0, 0)).2 pt faceIdx : K) *
                (w r * (RBasisZ r.val (allParamPairs11.getD k.val (0, 0)).1
                  (allParamPairs11.getD k.val (0, 0)).2 : K))) =
              w r * ((∑ j : Fin 560,
                (defectTripleZ (allTriples16.getD j.val (0, 0, 0)).1
                  (allTriples16.getD j.val (0, 0, 0)).2.1
                  (allTriples16.getD j.val (0, 0, 0)).2.2 pt faceIdx : K) *
                (NHZ r.val (allTriples16.getD j.val (0, 0, 0)).1
                  (allTriples16.getD j.val (0, 0, 0)).2.1
                  (allTriples16.getD j.val (0, 0, 0)).2.2 : K)) +
              (∑ k : Fin 66,
                (defectForcingZ (allParamPairs11.getD k.val (0, 0)).1
                  (allParamPairs11.getD k.val (0, 0)).2 pt faceIdx : K) *
                (RBasisZ r.val (allParamPairs11.getD k.val (0, 0)).1
                  (allParamPairs11.getD k.val (0, 0)).2 : K))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            refine congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
              (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
          rw [hpull, hNH0K r, mul_zero]
        have hcomb : ∀ a b c d e : K, a + d = 0 → b = 0 → c + e = 0 →
            (a - (b + c)) + (d - e) = 0 :=
          fun _ _ _ _ _ ha hb hc ↦ by linear_combination ha - hb - hc
        exact hcomb _ _ _ _ _ h0 h1 h2
      -- Split ∑_{k : Fin 614} into k < 559 and k ≥ 559 and match with hcv'_row!
      have hsplit : ∑ k : Fin 614, (M i k : K) * x k =
          (∑ j : Fin 559,
            let t := allTriples16.getD (j.val + 1) (0, 0, 0)
            (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c' ⟨j.val + 1, by omega⟩) +
          (∑ k : Fin 55,
            let ab := allParamPairs11.getD (k.val + 11) (0, 0)
            (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v' ⟨k.val + 11, by omega⟩) := by
        rw [Fin.sum_univ_add (a := 559) (b := 55)]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (Fin.castAdd 55 j).val < 559 := j.isLt
          dsimp only [M, x]
          rw [dite_eq_left hj, ite_eq_left hj]
          simp only [Fin.val_castAdd, ← hr_def, hpt_eq, hface_eq]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : ¬ (Fin.natAdd 559 k).val < 559 := by simp
          dsimp only [M, x]
          rw [dite_eq_right hk, ite_eq_right hk]
          simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, ← hr_def, hpt_eq, hface_eq]
      rw [hsplit]
      have hc_tail : (∑ j : Fin 560,
          let t := allTriples16.getD j.val (0, 0, 0)
          (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c' j) =
          ∑ j : Fin 559,
            let t := allTriples16.getD (j.val + 1) (0, 0, 0)
            (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c' ⟨j.val + 1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        have h0 : (0 : Fin 560) = ⟨0, by decide⟩ := rfl
        simp only [Fin.val_succ, h0, hc'0, mul_zero, zero_add]
        rfl
      have hv_tail : (∑ k : Fin 66,
          let ab := allParamPairs11.getD k.val (0, 0)
          (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v' k) =
          ∑ k : Fin 55,
            let ab := allParamPairs11.getD (k.val + 11) (0, 0)
            (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v' ⟨k.val + 11, by omega⟩ := by
        rw [Fin.sum_univ_add (a := 11) (b := 55)]
        have hfirst : (∑ k : Fin 11,
            let ab := allParamPairs11.getD (Fin.castAdd 55 k).val (0, 0)
            (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v' (Fin.castAdd 55 k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk : Fin.castAdd 55 k = ⟨k.val, by omega⟩ := rfl
          rw [hk, hv'_free k, mul_zero]
        rw [hfirst, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : Fin.natAdd 11 k = ⟨k.val + 11, by omega⟩ := Fin.ext (by simp [add_comm])
        rw [hk]
      rw [← hc_tail, ← hv_tail, hcv'_row]
  constructor
  · intro j
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by decide⟩ := Fin.ext hj0
      rw [hj]; exact sub_eq_zero.mp hc'0
    · have hx := hx_zero ⟨j.val - 1, by omega⟩
      have hlt : j.val - 1 < 559 := by omega
      simp only [x, hlt, ↓reduceDIte] at hx
      have hj : (⟨j.val - 1 + 1, by omega⟩ : Fin 560) = j := Fin.ext (by dsimp only; omega)
      rw [hj] at hx
      exact sub_eq_zero.mp hx
  · intro k
    by_cases hk11 : k.val < 11
    · have := hv'_free ⟨k.val, hk11⟩
      exact sub_eq_zero.mp this
    · have hx := hx_zero ⟨559 + (k.val - 11), by omega⟩
      have hge : ¬ (559 + (k.val - 11)) < 559 := by omega
      simp only [x, hge, ↓reduceDIte] at hx
      have hk : (⟨559 + (k.val - 11) - 559 + 11, by omega⟩ : Fin 66) = k := Fin.ext (by dsimp only; omega)
      rw [hk] at hx
      exact sub_eq_zero.mp hx

/-! ## Veronese algebra: third-jet normal form from Degree 2 + Degree 3 certificates -/

/-- The 10-line Veronese theorem: combining the Degree 2 kernel (`h = H(u)`) and Degree 3 kernel
(`v(u) = R(w), c = λ G + N(H(w))`) forces `u = t m`, `w = (t²/2) m`, hence
`h_{p,q} = t (g_p + g_q)` and `c_{a,b,c} = t² (g_a + g_b + g_c) + λ g_a g_b g_c`. -/
theorem veronese_normal_form {K : Type*} [Field K] [CharZero K]
    (h : Fin 120 → K) (c : Fin 560 → K)
    (u w : Fin 11 → K) (lam : K)
    (hh : ∀ j : Fin 120, h j = ∑ a : Fin 11, u a * ((HBasisZ.getD a.val []).getD j.val 0 : K))
    (hc : ∀ j : Fin 560,
      let t := allTriples16.getD j.val (0, 0, 0)
      c j = lam * ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K) +
        ∑ r : Fin 11, w r * (NHZ r.val t.1 t.2.1 t.2.2 : K))
    (hv : ∀ k : Fin 66,
      u ⟨(allParamPairs11.getD k.val (0, 0)).1, by have := allParamPairs11_lt k; omega⟩ *
        u ⟨(allParamPairs11.getD k.val (0, 0)).2, (allParamPairs11_lt k).2⟩ =
        ∑ r : Fin 11, w r * (RBasisZ r.val (allParamPairs11.getD k.val (0, 0)).1
          (allParamPairs11.getD k.val (0, 0)).2 : K)) :
    ∃ (t lam' : K),
      (∀ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        h j = t * ((g4MaskZ pq.1 + g4MaskZ pq.2 : Int) : K)) ∧
      (∀ j : Fin 560,
        let tr := allTriples16.getD j.val (0, 0, 0)
        c j = t ^ 2 * ((g4MaskZ tr.1 + g4MaskZ tr.2.1 + g4MaskZ tr.2.2 : Int) : K) +
          lam' * ((g4MaskZ tr.1 * g4MaskZ tr.2.1 * g4MaskZ tr.2.2 : Int) : K)) := by
  have hm0 : (mobiusU.getD 0 0 : K) = (-2 : K) := by norm_num [mobiusU]
  have hm0ne : (mobiusU.getD 0 0 : K) ≠ 0 := by rw [hm0]; norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  -- Extract diagonal `u_a^2 = 2 m_a w_a` and off-diagonal `u_0 u_b = m_0 w_b + m_b w_0` from `hv`.
  have hdiag : ∀ a : Fin 11, u a * u a = 2 * (mobiusU.getD a.val 0 : K) * w a := by
    intro a
    have hex : ∃ k : Fin 66, allParamPairs11.getD k.val (0, 0) = (a.val, a.val) := by
      have hok : ((List.range 11).all fun a' ↦
          let k := a' * (23 - a') / 2
          k < 66 && allParamPairs11.getD k (0, 0) == (a', a')) = true := rfl
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      have ha := hok a.val (List.mem_range.mpr a.isLt)
      exact ⟨⟨a.val * (23 - a.val) / 2, ha.1⟩, ha.2⟩
    obtain ⟨k, hk⟩ := hex
    have hvk := hv k
    have hsum : ∑ r : Fin 11, w r * (RBasisZ r.val a.val a.val : K) =
        2 * (mobiusU.getD a.val 0 : K) * w a := by
      rw [Finset.sum_eq_single a]
      · simp [RBasisZ]; ring
      · intro r _ hr
        have hne : (a.val == r.val) = false := by simp; exact fun h ↦ hr (Fin.ext h.symm)
        simp [RBasisZ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (⟨(allParamPairs11.getD k.val (0, 0)).1, by have := allParamPairs11_lt k; omega⟩ : Fin 11) = a :=
      Fin.ext (congrArg Prod.fst hk)
    have h2 : (⟨(allParamPairs11.getD k.val (0, 0)).2, (allParamPairs11_lt k).2⟩ : Fin 11) = a :=
      Fin.ext (congrArg Prod.snd hk)
    rw [h1, h2, hk, hsum] at hvk
    exact hvk
  have hoff : ∀ b : Fin 11, b.val ≠ 0 →
      u ⟨0, by decide⟩ * u b =
        (mobiusU.getD 0 0 : K) * w b + (mobiusU.getD b.val 0 : K) * w ⟨0, by decide⟩ := by
    intro b hb0
    have hk : allParamPairs11.getD b.val (0, 0) = (0, b.val) := by
      have : ∀ b' : Fin 11, allParamPairs11.getD b'.val (0, 0) = (0, b'.val) := by decide
      exact this b
    let kb : Fin 66 := ⟨b.val, by omega⟩
    have hvk := hv kb
    have hne0b : (⟨0, by decide⟩ : Fin 11) ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
    have hsum : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
        (mobiusU.getD 0 0 : K) * w b + (mobiusU.getD b.val 0 : K) * w ⟨0, by decide⟩ := by
      have hpair : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
          ∑ r ∈ ({⟨0, by decide⟩, b} : Finset (Fin 11)), w r * (RBasisZ r.val 0 b.val : K) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
        have h2 : (0 == r.val) = false := by simp; exact fun h ↦ hr.1 (Fin.ext h.symm)
        have h3 : (b.val == r.val) = false := by simp; exact fun h ↦ hr.2 (Fin.ext h.symm)
        simp [RBasisZ, h1, h2, h3]
      rw [hpair, Finset.sum_pair hne0b]
      have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
      have h2 : (b.val == 0) = false := by simp [hb0]
      simp [RBasisZ, h1, h2]; ring
    have h1 : (⟨(allParamPairs11.getD kb.val (0, 0)).1, by have := allParamPairs11_lt kb; omega⟩ : Fin 11) =
        ⟨0, by decide⟩ := Fin.ext (congrArg Prod.fst hk)
    have h2 : (⟨(allParamPairs11.getD kb.val (0, 0)).2, (allParamPairs11_lt kb).2⟩ : Fin 11) = b :=
      Fin.ext (congrArg Prod.snd hk)
    rw [h1, h2] at hvk
    change u ⟨0, by decide⟩ * u b = ∑ r : Fin 11, w r * (RBasisZ r.val (allParamPairs11.getD b.val (0, 0)).1
      (allParamPairs11.getD b.val (0, 0)).2 : K) at hvk
    rw [hk, hsum] at hvk
    exact hvk
  -- Veronese identity: `(m_0 u_b - m_b u_0)^2 = 0`!
  let t : K := u ⟨0, by decide⟩ / (mobiusU.getD 0 0 : K)
  have hu_eq : ∀ b : Fin 11, u b = t * (mobiusU.getD b.val 0 : K) := by
    intro b
    by_cases hb0 : b.val = 0
    · have hb : b = ⟨0, by decide⟩ := Fin.ext hb0
      subst hb; dsimp only [t]; field_simp [hm0ne]
    · have hsq : ((mobiusU.getD 0 0 : K) * u b - (mobiusU.getD b.val 0 : K) * u ⟨0, by decide⟩) ^ 2 = 0 := by
        have hd0 := hdiag ⟨0, by decide⟩
        have hdb := hdiag b
        have ho := hoff b hb0
        linear_combination (mobiusU.getD 0 0 : K) ^ 2 * hdb
          - 2 * (mobiusU.getD 0 0 : K) * (mobiusU.getD b.val 0 : K) * ho
          + (mobiusU.getD b.val 0 : K) ^ 2 * hd0
      have hlin := sq_eq_zero_iff.mp hsq
      dsimp only [t]
      field_simp [hm0ne]
      linear_combination hlin
  have hw0 : w ⟨0, by decide⟩ = t ^ 2 / 2 * (mobiusU.getD 0 0 : K) := by
    have hd0 := hdiag ⟨0, by decide⟩
    rw [hu_eq ⟨0, by decide⟩] at hd0
    have h2m0 : 2 * (mobiusU.getD 0 0 : K) ≠ 0 := mul_ne_zero h2ne hm0ne
    apply mul_left_cancel₀ h2m0
    linear_combination -hd0
  have hw_eq : ∀ b : Fin 11, w b = t ^ 2 / 2 * (mobiusU.getD b.val 0 : K) := by
    intro b
    by_cases hb0 : b.val = 0
    · have hb : b = ⟨0, by decide⟩ := Fin.ext hb0; subst hb; exact hw0
    · have ho := hoff b hb0
      rw [hu_eq ⟨0, by decide⟩, hu_eq b, hw0] at ho
      apply mul_left_cancel₀ hm0ne
      linear_combination -ho
  refine ⟨t, lam, ?_, ?_⟩
  · intro j
    rw [hh j]
    simp_rw [hu_eq]
    have hm := congrArg (Int.cast (R := K)) (HBasisZ_mobius j)
    push_cast at hm
    calc ∑ a : Fin 11, t * (mobiusU.getD a.val 0 : K) * ((HBasisZ.getD a.val []).getD j.val 0 : K)
        = t * ∑ a : Fin 11, (mobiusU.getD a.val 0 : K) * ((HBasisZ.getD a.val []).getD j.val 0 : K) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = t * ((g4MaskZ (allPairs16.getD j.val (0, 0)).1 +
            g4MaskZ (allPairs16.getD j.val (0, 0)).2 : Int) : K) := by
          rw [hm]; push_cast; rfl
  · intro j
    rw [hc j]
    simp_rw [hw_eq]
    have hnh := congrArg (Int.cast (R := K)) (NHZ_mobius j)
    push_cast at hnh
    set tr := allTriples16.getD j.val (0, 0, 0)
    have hsum : ∑ r : Fin 11, t ^ 2 / 2 * (mobiusU.getD r.val 0 : K) * (NHZ r.val tr.1 tr.2.1 tr.2.2 : K) =
        t ^ 2 * ((g4MaskZ tr.1 + g4MaskZ tr.2.1 + g4MaskZ tr.2.2 : Int) : K) := by
      calc ∑ r : Fin 11, t ^ 2 / 2 * (mobiusU.getD r.val 0 : K) * (NHZ r.val tr.1 tr.2.1 tr.2.2 : K)
          = t ^ 2 / 2 * ∑ r : Fin 11, (mobiusU.getD r.val 0 : K) * (NHZ r.val tr.1 tr.2.1 tr.2.2 : K) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = t ^ 2 / 2 * (2 * ((g4MaskZ tr.1 : K) + (g4MaskZ tr.2.1 : K) + (g4MaskZ tr.2.2 : K))) := by
            rw [hnh]
        _ = t ^ 2 * ((g4MaskZ tr.1 + g4MaskZ tr.2.1 + g4MaskZ tr.2.2 : Int) : K) := by
            push_cast; ring
    rw [hsum, add_comm]

end IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
