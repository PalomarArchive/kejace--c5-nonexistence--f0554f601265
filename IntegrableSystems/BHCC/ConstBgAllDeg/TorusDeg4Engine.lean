module

public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusHighDeg
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3Engine

/-!
# Pure-kernel degree-4 torus engine (`TorusDeg4Engine`)

Extends our all-torus `TorusJetBridge` / `TorusHighDeg` lowering framework and
`TorusDeg3Engine`'s sharded `NodeBank` / `BankStep` verifier to homogeneous degree-4
multiaffine deformations `F = homogSqPart 4 P` on the entire nonzero Segre 4-torus `(Kˣ)⁴`:
1. O(1) lexicographic indexing `allQuadsList` / `quadOf : Fin 1820 → Fin 16 × Fin 16 × Fin 16 × Fin 16`
   and `rank4` bijection;
2. Rescaled `Y`-coordinates `quadYCoeffs r F k = (∏ v ∈ quadFinset k, g_v)⁻¹ * F.coeff (sqExp (quadFinset k))`;
3. Scale-invariant symbolic Condition-1 rows `cond1YRow rSym idx t0 t1 t2` (3- or 4-term sparse rows
   over `ℤ[c₀, c₁, c₂]`) proved sound for EVERY `r ∈ (Kˣ)⁴` and EVERY `s ≠ 0` scaling `rSym ↦ s • r`;
4. Exact 4-fold mixed finite-difference polarized rows `polar4YRow rSym face a b c d` (for the
   1–8 exceptional-stratum rows) proved sound via elementary 16-term finite differences;
5. Zero-back-substitution unit-triangular checker `checkTriangular1820` reusing `TorusDeg3`'s
   `NodeBank`, `BankStep`, `checkStepChunk`, and `buildUnitPoly`;
6. Coordinate-reversal (`Fin.rev`) symmetry transfer `torus_deg4_of_rev`.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Indexing the 1,820 unordered 4-subsets of `Fin 16` -/

abbrev Quad4 := Fin 16 × Fin 16 × Fin 16 × Fin 16

/-- All 1,820 strictly increasing 4-tuples `(a, b, c, d)` in `Fin 16` in lexicographic order. -/
def allQuadsList : List Quad4 :=
  (List.finRange 16).flatMap fun a ↦
    (List.finRange 16).flatMap fun b ↦
      if a < b then
        (List.finRange 16).flatMap fun c ↦
          if b < c then
            (List.finRange 16).filterMap fun d ↦ if c < d then some (a, b, c, d) else none
          else []
      else []

set_option maxRecDepth 200000 in
theorem allQuadsList_length : allQuadsList.length = 1820 := by decide +kernel

/-- O(1) binomial lookup tables for combinatorial ranking of 4-subsets of `0..15`. -/
def _p_ConstBgAllDeg_TorusDeg4Engine_choose4 : ℕ → ℕ
  | n => if n < 4 then 0 else n * (n - 1) * (n - 2) * (n - 3) / 24

def _p_ConstBgAllDeg_TorusDeg4Engine_choose3 : ℕ → ℕ
  | n => if n < 3 then 0 else n * (n - 1) * (n - 2) / 6

def _p_ConstBgAllDeg_TorusDeg4Engine_choose2 : ℕ → ℕ
  | n => if n < 2 then 0 else n * (n - 1) / 2

/-- O(1) lexicographic rank of a strictly increasing 4-tuple `a < b < c < d` in `0..15`. -/
def rank4 (a b c d : ℕ) : ℕ :=
  (1820 - _p_ConstBgAllDeg_TorusDeg4Engine_choose4 (16 - a)) +
  (_p_ConstBgAllDeg_TorusDeg4Engine_choose3 (15 - a) - _p_ConstBgAllDeg_TorusDeg4Engine_choose3 (16 - b)) +
  (_p_ConstBgAllDeg_TorusDeg4Engine_choose2 (15 - b) - _p_ConstBgAllDeg_TorusDeg4Engine_choose2 (16 - c)) +
  (d - c - 1)

/-- Sort 4 distinct `ℕ`s into strictly increasing order and compute their `rank4`. -/
def rank4Unsorted (x0 x1 x2 x3 : ℕ) : ℕ :=
  let (a, b) := if x0 ≤ x1 then (x0, x1) else (x1, x0)
  let (c, d) := if x2 ≤ x3 then (x2, x3) else (x3, x2)
  let (a, c) := if a ≤ c then (a, c) else (c, a)
  let (b, d) := if b ≤ d then (b, d) else (d, b)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  rank4 a b c d

/-- The `k`-th strictly increasing 4-tuple `(a, b, c, d)` in `Fin 16`. -/
def quadOf (k : Fin 1820) : Quad4 :=
  allQuadsList[k.val]'(by rw [allQuadsList_length]; exact k.isLt)

/-- Verify in one `decide +kernel` pass that `allQuadsList` is strictly increasing and matches `rank4`! -/
private def checkAllQuadsAux : ℕ → List Quad4 → Bool
  | _, [] => true
  | idx, (a, b, c, d) :: rest =>
    (a < b) && (b < c) && (c < d) && (rank4 a.val b.val c.val d.val == idx) &&
    checkAllQuadsAux (idx + 1) rest

set_option maxRecDepth 200000 in
private theorem allQuadsList_check_ok : checkAllQuadsAux 0 allQuadsList = true := by
  decide +kernel

private theorem checkAllQuadsAux_getElem :
    ∀ (ls : List Quad4) (base : ℕ), checkAllQuadsAux base ls = true →
      ∀ (i : ℕ) (hi : i < ls.length),
        let q := ls[i]'hi
        q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
        rank4 q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val = base + i
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | (a, b, c, d) :: rest, base, hok, i, hi => by
    simp only [checkAllQuadsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hrk⟩, hrest⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact ⟨hab, hbc, hcd, by omega⟩
    | succ j =>
      have h1 := checkAllQuadsAux_getElem rest (base + 1) hrest j (Nat.lt_of_succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1

theorem quadOf_spec (k : Fin 1820) :
    let q := quadOf k
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    rank4 q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val = k.val := by
  have h := checkAllQuadsAux_getElem allQuadsList 0 allQuadsList_check_ok k.val
    (by rw [allQuadsList_length]; exact k.isLt)
  simpa [quadOf] using h

theorem quadOf_injective : Function.Injective quadOf := by
  intro k1 k2 heq
  have h1 := (quadOf_spec k1).2.2.2
  have h2 := (quadOf_spec k2).2.2.2
  rw [heq] at h1
  exact Fin.ext (h1.symm.trans h2)

/-- The 4-vertex `Finset (Vertex 4)` corresponding to `k : Fin 1820`. -/
def quadFinset (k : Fin 1820) : Finset (Vertex 4) :=
  let q := quadOf k
  {vtx q.1, vtx q.2.1, vtx q.2.2.1, vtx q.2.2.2}

theorem quadFinset_card (k : Fin 1820) : (quadFinset k).card = 4 := by
  have ⟨h1, h2, h3, _⟩ := quadOf_spec k
  have hne : ∀ a b : Fin 16, a < b → vtx a ≠ vtx b := fun a b h ↦ vtxEquiv.injective.ne (ne_of_lt h)
  unfold quadFinset
  rw [Finset.card_insert_of_notMem (by simp [hne _ _ h1, hne _ _ (lt_trans h1 h2), hne _ _ (lt_trans (lt_trans h1 h2) h3)]),
      Finset.card_insert_of_notMem (by simp [hne _ _ h2, hne _ _ (lt_trans h2 h3)]),
      Finset.card_pair (hne _ _ h3)]

theorem quadFinset_injective : Function.Injective quadFinset := by
  intro k1 k2 heq
  have ⟨h1a, h1b, h1c, _⟩ := quadOf_spec k1
  have ⟨h2a, h2b, h2c, _⟩ := quadOf_spec k2
  set q1 := quadOf k1; set q2 := quadOf k2
  have hmem : ∀ x : Fin 16,
      (x = q1.1 ∨ x = q1.2.1 ∨ x = q1.2.2.1 ∨ x = q1.2.2.2) ↔
      (x = q2.1 ∨ x = q2.2.1 ∨ x = q2.2.2.1 ∨ x = q2.2.2.2) := by
    intro x
    have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
    have h := congrArg (vtx x ∈ ·) heq
    simp only [quadFinset, Finset.mem_insert, Finset.mem_singleton, hvtx_inj.eq_iff] at h
    exact h.to_iff
  -- Four strictly increasing elements with the same set are identical!
  have hsort : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 : Fin 16),
      a1 < b1 → b1 < c1 → c1 < d1 → a2 < b2 → b2 < c2 → c2 < d2 →
      (∀ x, (x = a1 ∨ x = b1 ∨ x = c1 ∨ x = d1) ↔ (x = a2 ∨ x = b2 ∨ x = c2 ∨ x = d2)) →
      (a1, b1, c1, d1) = (a2, b2, c2, d2) := by
    intro a1 b1 c1 d1 a2 b2 c2 d2 ha1 hb1 hc1 ha2 hb2 hc2 hm
    have h1 : a1 = a2 := by
      have ha1' := (hm a1).mp (Or.inl rfl)
      have ha2' := (hm a2).mpr (Or.inl rfl)
      apply le_antisymm
      · rcases ha2' with rfl | rfl | rfl | rfl <;> omega
      · rcases ha1' with rfl | rfl | rfl | rfl <;> omega
    subst h1
    have h2 : b1 = b2 := by
      have hb1' := (hm b1).mp (Or.inr (Or.inl rfl))
      have hb2' := (hm b2).mpr (Or.inr (Or.inl rfl))
      apply le_antisymm
      · rcases hb2' with h | rfl | rfl | rfl <;> omega
      · rcases hb1' with h | rfl | rfl | rfl <;> omega
    subst h2
    have h3 : c1 = c2 := by
      have hc1' := (hm c1).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hc2' := (hm c2).mpr (Or.inr (Or.inr (Or.inl rfl)))
      apply le_antisymm
      · rcases hc2' with h | h | rfl | rfl <;> omega
      · rcases hc1' with h | h | rfl | rfl <;> omega
    subst h3
    have h4 : d1 = d2 := by
      have hd1' := (hm d1).mp (Or.inr (Or.inr (Or.inr rfl)))
      rcases hd1' with h | h | h | rfl <;> omega
    subst h4; rfl
  exact quadOf_injective (hsort _ _ _ _ _ _ _ _ h1a h1b h1c h2a h2b h2c hmem)

theorem exists_quadOf_of_card_four (S : Finset (Vertex 4)) (hS : S.card = 4) :
    ∃ k : Fin 1820, quadFinset k = S := by
  classical
  have himg : (Finset.univ : Finset (Fin 1820)).image quadFinset =
      (Finset.univ : Finset (Vertex 4)).powersetCard 4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, quadFinset_card k⟩
    · rw [Finset.card_image_of_injective _ quadFinset_injective, Finset.card_univ, Fintype.card_fin,
          Finset.card_powersetCard, Finset.card_univ]
      have h16 : Fintype.card (Vertex 4) = 16 := by decide
      rw [h16]; decide
  have hmem : S ∈ (Finset.univ : Finset (Fin 1820)).image quadFinset := by
    rw [himg]; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  exact ⟨k, hk⟩

theorem quadOf_rank4_eq {a b c d : Fin 16} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ h : rank4 a.val b.val c.val d.val < 1820,
      quadOf ⟨rank4 a.val b.val c.val d.val, h⟩ = (a, b, c, d) := by
  classical
  have hcard : ({vtx a, vtx b, vtx c, vtx d} : Finset (Vertex 4)).card = 4 := by
    have hne : ∀ x y : Fin 16, x < y → vtx x ≠ vtx y := fun x y h ↦ vtxEquiv.injective.ne (ne_of_lt h)
    rw [Finset.card_insert_of_notMem (by simp [hne _ _ hab, hne _ _ (lt_trans hab hbc), hne _ _ (lt_trans (lt_trans hab hbc) hcd)]),
        Finset.card_insert_of_notMem (by simp [hne _ _ hbc, hne _ _ (lt_trans hbc hcd)]),
        Finset.card_pair (hne _ _ hcd)]
  obtain ⟨k, hk⟩ := exists_quadOf_of_card_four {vtx a, vtx b, vtx c, vtx d} hcard
  have hq : quadOf k = (a, b, c, d) := by
    have ⟨h1, h2, h3, _⟩ := quadOf_spec k
    -- Same 4-element finset & both strictly increasing!
    set q := quadOf k
    have hmem : ∀ x : Fin 16,
        (x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2) ↔
        (x = a ∨ x = b ∨ x = c ∨ x = d) := by
      intro x
      have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
      have h := congrArg (vtx x ∈ ·) hk
      simp only [quadFinset, Finset.mem_insert, Finset.mem_singleton, hvtx_inj.eq_iff] at h
      exact h.to_iff
    have ha : q.1 = a := by
      have ha1 := (hmem q.1).mp (Or.inl rfl)
      have ha2 := (hmem a).mpr (Or.inl rfl)
      apply le_antisymm
      · rcases ha2 with rfl | rfl | rfl | rfl <;> omega
      · rcases ha1 with rfl | rfl | rfl | rfl <;> omega
    have hb : q.2.1 = b := by
      have hb1 := (hmem q.2.1).mp (Or.inr (Or.inl rfl))
      have hb2 := (hmem b).mpr (Or.inr (Or.inl rfl))
      apply le_antisymm
      · rcases hb2 with h | rfl | rfl | rfl <;> omega
      · rcases hb1 with h | rfl | rfl | rfl <;> omega
    have hc : q.2.2.1 = c := by
      have hc1 := (hmem q.2.2.1).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hc2 := (hmem c).mpr (Or.inr (Or.inr (Or.inl rfl)))
      apply le_antisymm
      · rcases hc2 with h | h | rfl | rfl <;> omega
      · rcases hc1 with h | h | rfl | rfl <;> omega
    have hd : q.2.2.2 = d := by
      have hd1 := (hmem q.2.2.2).mp (Or.inr (Or.inr (Or.inr rfl)))
      rcases hd1 with h | h | h | rfl <;> omega
    rcases q with ⟨q1, q2, q3, q4⟩; simp only at ha hb hc hd; subst ha hb hc hd; rfl
  have hrk := (quadOf_spec k).2.2.2
  rw [hq] at hrk
  refine ⟨hrk.symm ▸ k.isLt, ?_⟩
  have hk_eq : (⟨rank4 a.val b.val c.val d.val, hrk.symm ▸ k.isLt⟩ : Fin 1820) = k := Fin.ext hrk
  rw [hk_eq, hq]

/-! ## 2. Rescaled `Y`-coordinates on `V_4` -/

/-- Rescaled degree-4 coefficients `Y_k = (∏ v ∈ quadFinset k, g_v)⁻¹ * F.coeff (sqExp (quadFinset k))`. -/
noncomputable def quadYCoeffs {K : Type*} [Field K] (r : Fin 4 → K)
    (F : MvPolynomial (Vertex 4) K) : Fin 1820 → K := fun k ↦
  let q := quadOf k
  (segreGrad r q.1 * segreGrad r q.2.1 * segreGrad r q.2.2.1 * segreGrad r q.2.2.2)⁻¹ *
    F.coeff (sqExp (quadFinset k))

/-- Extend `y : Fin 1820 → K` to `ℕ → K` (zero outside `< 1820`). -/
def extY {K : Type*} [Zero K] (y : Fin 1820 → K) : ℕ → K :=
  fun k ↦ if h : k < 1820 then y ⟨k, h⟩ else 0

private theorem segreGrad_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) : segreGrad r v ≠ 0 := by
  unfold segreGrad
  rw [Finset.prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact one_ne_zero
  · exact hr i

theorem quadYCoeffs_mul_prod {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (F : MvPolynomial (Vertex 4) K) (k : Fin 1820) :
    F.coeff (sqExp (quadFinset k)) =
      (segreGrad r (quadOf k).1 * segreGrad r (quadOf k).2.1 *
       segreGrad r (quadOf k).2.2.1 * segreGrad r (quadOf k).2.2.2) * quadYCoeffs r F k := by
  unfold quadYCoeffs
  have hne : segreGrad r (quadOf k).1 * segreGrad r (quadOf k).2.1 *
      segreGrad r (quadOf k).2.2.1 * segreGrad r (quadOf k).2.2.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (segreGrad_ne_zero hr _) (segreGrad_ne_zero hr _))
      (segreGrad_ne_zero hr _)) (segreGrad_ne_zero hr _)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem homogSqPart_four_eq_zero_of_quadYCoeffs_eq_zero {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hy : ∀ k : Fin 1820, quadYCoeffs r F k = 0) :
    F = 0 := by
  rw [← hF]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨k, rfl⟩ := exists_quadOf_of_card_four S hcard
  rw [quadYCoeffs_mul_prod hr F k, hy k, mul_zero, map_zero, zero_mul]

/-! ## 3. Exact Condition 1 rows in `Y`-coordinates (scale-invariant in `r`!) -/

/-- Exponent of `(-r R.j)` at vertex `q` on face `(R.k.castSucc, R.isUpper)`. -/
def cleanRuleExp (R : CleanRule) (q : Fin 16) : ℕ :=
  let w := insertBit q R.k.castSucc R.isUpper
  (if vtx5 w R.j.castSucc then 1 else 0) + (if vtx5 w R.j.succ then 1 else 0)

/-- Common homogeneity degree `4 - weight(vtx q) + cleanRuleExp R q` on `R.qFinset`. -/
def cleanRuleHomDeg (idx : Fin 24) : ℕ :=
  let R := cleanRule idx
  (4 - weight (vtx R.q0)) + cleanRuleExp R R.q0

private theorem cleanRuleHomDeg_const :
    ∀ idx : Fin 24,
      (cleanRule idx).qList.all (fun q ↦
        (4 - weight (vtx q)) + cleanRuleExp (cleanRule idx) q == cleanRuleHomDeg idx) = true := by
  decide +kernel

/-- Symbolic `segreGradSym` for an arbitrary `rSym : Fin 4 → FPoly` (`∏_{i : v_i = 0} rSym i`). -/
def segreGradSym4 (rSym : Fin 4 → FPoly) (v : Fin 16) : FPoly :=
  (List.finRange 4).foldl (fun acc i ↦ if vtx v i then acc else fastPmul acc (rSym i)) [(1, [])]

theorem eval_segreGradSym4 {K : Type*} [CommRing K]
    (rSym : Fin 4 → FPoly) (c : ℕ → K) (v : Fin 16) :
    FPoly.eval (segreGradSym4 rSym v) c = segreGrad (fun i ↦ FPoly.eval (rSym i) c) v := by
  have hfold : ∀ (ls : List (Fin 4)) (acc : FPoly),
      FPoly.eval (ls.foldl (fun a i ↦ if vtx v i then a else fastPmul a (rSym i)) acc) c =
        FPoly.eval acc c * (ls.map fun i ↦ if vtx v i then (1 : K) else FPoly.eval (rSym i) c).prod := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons i rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
      split_ifs
      · ring
      · rw [eval_fastPmul]; ring
  unfold segreGradSym4 segreGrad
  rw [hfold, show FPoly.eval [(1, [])] c = 1 by simp [FPoly.eval, FMono.eval], one_mul]
  rw [← Fin.prod_univ_def]

/-- Symbolic negation `-p`. -/
def pneg (p : FPoly) : FPoly := pscale (-1, []) p

theorem eval_pneg {K : Type*} [CommRing K] (p : FPoly) (c : ℕ → K) :
    FPoly.eval (pneg p) c = -FPoly.eval p c := by
  unfold pneg
  rw [eval_pscale]
  simp [FMono.eval]

/-- Canonicalize a `LinRow` via `linSum 32 [row]`. -/
def linCanon (row : LinRow) : LinRow := linSum 32 [row]

theorem linEval_linCanon {K : Type*} [CommRing K] (c h : ℕ → K) (row : LinRow) :
    linEval c h (linCanon row) = linEval c h row := by
  unfold linCanon
  rw [linEval_linSum]
  simp

/-- Symbolic power `(-rSym j)^e` (`e ∈ {0, 1, 2}`). -/
def negPowSym (p : FPoly) : ℕ → FPoly
  | 0 => [(1, [])]
  | 1 => pneg p
  | 2 => fastPmul p p
  | n + 3 => fastPmul (pneg p) (negPowSym p (n + 2))

theorem eval_negPowSym {K : Type*} [CommRing K] (p : FPoly) (c : ℕ → K) :
    ∀ e : ℕ, FPoly.eval (negPowSym p e) c = (-FPoly.eval p c) ^ e
  | 0 => by simp [negPowSym, FPoly.eval, FMono.eval]
  | 1 => by simp [negPowSym, eval_pneg]
  | 2 => by simp [negPowSym, eval_fastPmul]; ring
  | n + 3 => by
    simp only [negPowSym, eval_fastPmul, eval_pneg, eval_negPowSym p c (n + 2), pow_succ']

/-- Exact symbolic `Y`-weight `segreGradSym4 rSym q * (-rSym R.j)^(cleanRuleExp R q)` for CleanRule `idx`. -/
def cleanRuleYWeightSym (rSym : Fin 4 → FPoly) (idx : Fin 24) (q : Fin 16) : FPoly :=
  let R := cleanRule idx
  fastPmul (segreGradSym4 rSym q) (negPowSym (rSym R.j) (cleanRuleExp R q))

/-- Build the 3- or 4-term symbolic Condition-1 `LinRow` on `Fin 1820` for rule `idx` and triple `(t0, t1, t2)`. -/
def cond1YRow (rSym : Fin 4 → FPoly) (idx : Fin 24) (t0 t1 t2 : Fin 16) : LinRow :=
  let R := cleanRule idx
  let raw := R.qList.filterMap fun q ↦
    if q == t0 || q == t1 || q == t2 then none
    else some (rank4Unsorted q.val t0.val t1.val t2.val, cleanRuleYWeightSym rSym idx q)
  linCanon raw

/-- Soundness check for a triple `(t0, t1, t2)` triggering CleanRule `idx`. -/
def cond1TriggerOk (idx : Fin 24) (t0 t1 t2 : Fin 16) : Bool :=
  let R := cleanRule idx
  (t0 < t1) && (t1 < t2) &&
  decide (2 ≤ (if vtx t0 R.tAxis == R.tBad then 1 else 0) +
              (if vtx t1 R.tAxis == R.tBad then 1 else 0) +
              (if vtx t2 R.tAxis == R.tBad then 1 else 0))

/-- Homogeneity of `segreGrad (s • r) v = s ^ (4 - weight (vtx v)) * segreGrad r v`. -/
private theorem segreGrad_scale {K : Type*} [CommRing K] (s : K) (r : Fin 4 → K) (v : Fin 16) :
    segreGrad (fun i ↦ s * r i) v = s ^ (4 - weight (vtx v)) * segreGrad r v := by
  unfold segreGrad
  have hcard : 4 - weight (vtx v) = (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false).card := by
    unfold weight
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = true)
        (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = true) ∪
        (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false) = Finset.univ := by
      ext i; simp
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [hcard]
  have hprod : ∏ i : Fin 4, (if vtx v i = true then (1 : K) else s * r i) =
      (∏ i : Fin 4, (if vtx v i = true then (1 : K) else s)) *
      (∏ i : Fin 4, (if vtx v i = true then (1 : K) else r i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hprod]
  congr 1
  rw [← Finset.prod_filter_not_mul_prod_filter _ (fun i : Fin 4 ↦ vtx v i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = true),
      (if vtx v i = true then (1 : K) else s) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (Finset.univ.filter fun i : Fin 4 ↦ ¬ vtx v i = true) =
      Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false := by
    ext i; simp
  rw [h1, mul_one, h2]
  calc ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false),
        (if vtx v i = true then (1 : K) else s)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), s :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    _ = s ^ (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false).card := by simp

/-- Helper: `rank4Unsorted` of 4 distinct vertices equals `k.val` for the unique `quadFinset k = {q, t0, t1, t2}`! -/
private theorem quadFinset_rank4Unsorted {q t0 t1 t2 : Fin 16}
    (h01 : t0 < t1) (h12 : t1 < t2) (hq0 : q ≠ t0) (hq1 : q ≠ t1) (hq2 : q ≠ t2) :
    ∃ h : rank4Unsorted q.val t0.val t1.val t2.val < 1820,
      quadFinset ⟨rank4Unsorted q.val t0.val t1.val t2.val, h⟩ =
        {vtx q, vtx t0, vtx t1, vtx t2} := by
  have hall : ∀ (q t0 t1 t2 : Fin 16), t0 < t1 → t1 < t2 → q ≠ t0 → q ≠ t1 → q ≠ t2 →
      ∃ (a b c d : Fin 16), a < b ∧ b < c ∧ c < d ∧
        rank4Unsorted q.val t0.val t1.val t2.val = rank4 a.val b.val c.val d.val ∧
        ({vtx a, vtx b, vtx c, vtx d} : Finset (Vertex 4)) = {vtx q, vtx t0, vtx t1, vtx t2} := by
    intro q t0 t1 t2 h01 h12 hq0 hq1 hq2
    by_cases hlt0 : q < t0
    · refine ⟨q, t0, t1, t2, hlt0, h01, h12, ?_, rfl⟩
      unfold rank4Unsorted; simp only [Nat.le_of_lt hlt0, Nat.le_of_lt h12, Nat.le_of_lt (lt_trans hlt0 h01),
        Nat.le_of_lt (lt_trans h01 h12), Nat.le_of_lt h01, ite_true]
    · by_cases hlt1 : q < t1
      · have h0q : t0 < q := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm hq0)
        refine ⟨t0, q, t1, t2, h0q, hlt1, h12, ?_, by rw [Finset.insert_comm (vtx t0) (vtx q)]⟩
        unfold rank4Unsorted
        have hnot : ¬ (q.val ≤ t0.val) := by omega
        simp only [hnot, ite_false, Nat.le_of_lt h12, ite_true,
          show t0.val ≤ t1.val by omega, show q.val ≤ t2.val by omega, show q.val ≤ t1.val by omega]
      · by_cases hlt2 : q < t2
        · have h1q : t1 < q := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm hq1)
          refine ⟨t0, t1, q, t2, h01, h1q, hlt2, ?_, by
            rw [Finset.insert_comm (vtx q) (vtx t0), Finset.insert_comm (vtx q) (vtx t1)]⟩
          unfold rank4Unsorted
          have hnot1 : ¬ (q.val ≤ t0.val) := by omega
          have hnot2 : ¬ (q.val ≤ t1.val) := by omega
          simp only [hnot1, hnot2, ite_false, Nat.le_of_lt h12, ite_true,
            show t0.val ≤ t1.val by omega, show q.val ≤ t2.val by omega]
        · have h2q : t2 < q := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hq2)
          refine ⟨t0, t1, t2, q, h01, h12, h2q, ?_, by
            rw [Finset.insert_comm (vtx q) (vtx t0), Finset.insert_comm (vtx q) (vtx t1), Finset.pair_comm (vtx q) (vtx t2)]⟩
          unfold rank4Unsorted
          have hnot1 : ¬ (q.val ≤ t0.val) := by omega
          have hnot3 : ¬ (q.val ≤ t2.val) := by omega
          simp only [hnot1, hnot3, ite_false, Nat.le_of_lt h12, ite_true,
            show t0.val ≤ t1.val by omega]
          split_ifs <;> first | rfl | omega
  obtain ⟨a, b, c, d, hab, hbc, hcd, hrk, hset⟩ := hall q t0 t1 t2 h01 h12 hq0 hq1 hq2
  obtain ⟨hlt, hqeq⟩ := quadOf_rank4_eq hab hbc hcd
  refine ⟨hrk.symm ▸ hlt, ?_⟩
  unfold quadFinset
  have heq_idx : (⟨rank4Unsorted q.val t0.val t1.val t2.val, hrk.symm ▸ hlt⟩ : Fin 1820) =
      ⟨rank4 a.val b.val c.val d.val, hlt⟩ := Fin.ext hrk
  rw [heq_idx, hqeq, hset]

/-- **Master Scale-Invariant Soundness of `cond1YRow`:**
For ANY `r : Fin 4 → K` (`∀ i, r i ≠ 0`), ANY `s ≠ 0`, ANY `rSym` with `FPoly.eval (rSym i) c = s * r i`,
ANY multiaffine `F` with `∀ e face, consecDefect r F e face = 0`, ANY CleanRule `idx : Fin 24`,
and ANY triple `(t0, t1, t2)` passing `cond1TriggerOk idx t0 t1 t2 = true`:
`linEval c (extY (quadYCoeffs r F)) (cond1YRow rSym idx t0 t1 t2) = 0`! -/
theorem linEval_cond1YRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {s : K} (hs : s ≠ 0)
    {rSym : Fin 4 → FPoly} {c : ℕ → K}
    (hrSym : ∀ i : Fin 4, FPoly.eval (rSym i) c = s * r i)
    {F : MvPolynomial (Vertex 4) K} (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (idx : Fin 24) (t0 t1 t2 : Fin 16)
    (htrig : cond1TriggerOk idx t0 t1 t2 = true) :
    linEval c (extY (quadYCoeffs r F)) (cond1YRow rSym idx t0 t1 t2) = 0 := by
  classical
  -- Unpack `cond1TriggerOk`
  set R := cleanRule idx
  simp only [cond1TriggerOk, Bool.and_eq_true, decide_eq_true_eq] at htrig
  obtain ⟨⟨h01, h12⟩, hcnt2⟩ := htrig
  set T : Finset (Vertex 4) := {vtx t0, vtx t1, vtx t2}
  have hne01 : vtx t0 ≠ vtx t1 := vtxEquiv.injective.ne (ne_of_lt h01)
  have hne02 : vtx t0 ≠ vtx t2 := vtxEquiv.injective.ne (ne_of_lt (lt_trans h01 h12))
  have hne12 : vtx t1 ≠ vtx t2 := vtxEquiv.injective.ne (ne_of_lt h12)
  have hT_trig : 2 ≤ (T.filter fun v ↦ v R.tAxis = R.tBad).card := by
    rw [Finset.card_filter, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
    simp only [beq_iff_eq] at hcnt2
    change 2 ≤ (if vtx t0 R.tAxis = R.tBad then 1 else 0) +
      (if vtx t1 R.tAxis = R.tBad then 1 else 0) + (if vtx t2 R.tAxis = R.tBad then 1 else 0) at hcnt2
    change 2 ≤ (if vtx t0 R.tAxis = R.tBad then 1 else 0) +
      ((if vtx t1 R.tAxis = R.tBad then 1 else 0) + (if vtx t2 R.tAxis = R.tBad then 1 else 0))
    omega
  -- Get the explicit `adjSol` directional derivative relation on `R`!
  -- Wait: use `dirDeriv_L_faceEq` / `dirDeriv_U_faceEq` + `cond1_L_of_faceEq` / `cond1_U_of_faceEq`
  -- directly on `w := faceEval (adjSol r R.j R.b) R.k.castSucc R.isUpper`!
  have hR_ok : (List.all cleanRulesList fun R' ↦
      (List.finRange 16).all (fun v ↦ !adjSupp R'.j R'.b (insertBit v R'.k.castSucc !R'.isUpper) &&
        !adjSupp R'.j R'.b (insertBit v R'.k.succ !R'.isUpper)) &&
      (List.finRange 16).all (fun v ↦
        let w0 := insertBit v R'.k.castSucc R'.isUpper
        let w1 := insertBit v R'.k.succ R'.isUpper
        let s0 := adjSupp R'.j R'.b w0
        let s1 := adjSupp R'.j R'.b w1
        let e0 := (if vtx5 w0 R'.j.castSucc then 1 else 0) + (if vtx5 w0 R'.j.succ then 1 else 0)
        let e1 := (if vtx5 w1 R'.j.castSucc then 1 else 0) + (if vtx5 w1 R'.j.succ then 1 else 0)
        (s0 == s1) && (!s0 || e0 == e1) && (s0 == R'.qList.elem v)) &&
      (R'.q0 < R'.q1) && (R'.q1 < R'.q2) && (R'.q2 < R'.q3) &&
      (R'.tAxis == R'.k) && (R'.tBad == !R'.isUpper)) = true := by decide +kernel
  have hRk := (List.all_eq_true.mp hR_ok) R (List.getElem_mem _)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hRk
  obtain ⟨⟨⟨⟨⟨⟨hopp, hsame⟩, hq01⟩, hq12⟩, hq23⟩, htAx⟩, htBad⟩ := hRk
  let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc R.isUpper
  have hadj_iff : ∀ u : Fin 32, adjSupp R.j R.b u = true ↔
      (vtx5 u (otherCoords R.j 0) = R.b 0 ∧
       vtx5 u (otherCoords R.j 1) = R.b 1 ∧
       vtx5 u (otherCoords R.j 2) = R.b 2) := by
    intro u; simp [adjSupp, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hadj_zero : ∀ u : Fin 32, adjSupp R.j R.b u = false → adjSol r R.j R.b u = 0 := by
    intro u hu; unfold adjSol; rw [ite_eq_right]; intro h
    have := (hadj_iff u).mpr h; rw [this] at hu; cases hu
  have hadj_val : ∀ u : Fin 32, adjSupp R.j R.b u = true →
      adjSol r R.j R.b u = (-r R.j) ^ ((if vtx5 u R.j.castSucc then 1 else 0) + (if vtx5 u R.j.succ then 1 else 0)) := by
    intro u hu; unfold adjSol; rw [ite_eq_left ((hadj_iff u).mp hu)]
  have hopp0 : ∀ v : Fin 16, adjSol r R.j R.b (insertBit v R.k.castSucc !R.isUpper) = 0 := fun v ↦
    hadj_zero _ (hopp v (List.mem_finRange v)).1
  have hopp1 : ∀ v : Fin 16, adjSol r R.j R.b (insertBit v R.k.succ !R.isUpper) = 0 := fun v ↦
    hadj_zero _ (hopp v (List.mem_finRange v)).2
  have hface_eq : ∀ v : Fin 16,
      adjSol r R.j R.b (insertBit v R.k.castSucc R.isUpper) =
      adjSol r R.j R.b (insertBit v R.k.succ R.isUpper) := by
    intro v
    have hv := hsame v (List.mem_finRange v)
    cases hs0 : adjSupp R.j R.b (insertBit v R.k.castSucc R.isUpper)
    · have hs1 : adjSupp R.j R.b (insertBit v R.k.succ R.isUpper) = false := by rw [← hv.1.1, hs0]
      rw [hadj_zero _ hs0, hadj_zero _ hs1]
    · have hs1 : adjSupp R.j R.b (insertBit v R.k.succ R.isUpper) = true := by rw [← hv.1.1, hs0]
      have he : (if vtx5 (insertBit v R.k.castSucc R.isUpper) R.j.castSucc then 1 else 0) +
          (if vtx5 (insertBit v R.k.castSucc R.isUpper) R.j.succ then 1 else 0) =
          (if vtx5 (insertBit v R.k.succ R.isUpper) R.j.castSucc then 1 else 0) +
          (if vtx5 (insertBit v R.k.succ R.isUpper) R.j.succ then 1 else 0) := by
        rcases hv.1.2 with h | h
        · rw [hs0] at h; cases h
        · exact h
      rw [hadj_val _ hs0, hadj_val _ hs1, he]
  have hdir_ma : ∀ u : Vertex 4, (dirDeriv w F).degreeOf u ≤ 1 := by
    intro u; unfold dirDeriv
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦
      (degreeOf_C_mul_le _ _ _).trans ?_)
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : (pderiv v F).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hmem : m + Finsupp.single v (1 : ℕ) ∈ F.support :=
      mem_support_iff.mpr fun h ↦ hne (by simp [h])
    exact ((by simp : m u ≤ (m + Finsupp.single v (1 : ℕ)) u).trans
      (monomial_le_degreeOf u hmem)).trans (hFma u)
  have hG0 : (dirDeriv w F).coeff (sqExp T) = 0 := by
    rw [htAx, htBad] at hT_trig
    cases hisU : R.isUpper
    · simp only [hisU, Bool.not_false] at hT_trig
      have hfeq : ∀ e : Fin 26 → K,
          eval (faceEval (linSolTorus r e) R.k.castSucc false) (dirDeriv w F) =
          eval (faceEval (linSolTorus r e) R.k.succ false) (dirDeriv w F) := fun e ↦ by
        have := dirDeriv_L_faceEq hdef R.j R.b R.k (hr R.k)
          (fun v ↦ by simpa [faceEval, hisU] using hopp0 (vtxBit v))
          (fun v ↦ by simpa [faceEval, hisU] using hopp1 (vtxBit v))
          (funext fun v ↦ by simpa [faceEval, hisU] using hface_eq (vtxBit v)) e
        simpa [w, hisU] using this
      exact cond1_L_of_faceEq hr hdir_ma hfeq hT_trig
    · simp only [hisU, Bool.not_true] at hT_trig
      have hfeq : ∀ e : Fin 26 → K,
          eval (faceEval (linSolTorus r e) R.k.castSucc true) (dirDeriv w F) =
          eval (faceEval (linSolTorus r e) R.k.succ true) (dirDeriv w F) := fun e ↦ by
        have := dirDeriv_U_faceEq hdef R.j R.b R.k
          (fun v ↦ by simpa [faceEval, hisU] using hopp0 (vtxBit v))
          (fun v ↦ by simpa [faceEval, hisU] using hopp1 (vtxBit v))
          (funext fun v ↦ by simpa [faceEval, hisU] using hface_eq (vtxBit v)) e
        simpa [w, hisU] using this
      exact cond1_U_of_faceEq hr hdir_ma hfeq hT_trig
  -- Expand `(dirDeriv w F).coeff (sqExp T) = 0` over `R.qList`!
  have hsum_q : (R.qList.map fun q ↦
      if q == t0 || q == t1 || q == t2 then (0 : K)
      else (-r R.j) ^ cleanRuleExp R q * F.coeff (sqExp (insert (vtx q) T))).sum = 0 := by
    have hcoeff_dd : (dirDeriv w F).coeff (sqExp T) =
        ∑ v : Vertex 4, if v ∈ T then 0 else w v * F.coeff (sqExp (insert v T)) := by
      unfold dirDeriv; rw [coeff_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [coeff_C_mul, coeff_pderiv]
      by_cases hv : v ∈ T
      · rw [ite_eq_left hv]
        have hgt : 1 < (sqExp T + Finsupp.single v (1 : ℕ)) v := by simp [sqExp_apply, hv]
        have hnot : sqExp T + Finsupp.single v (1 : ℕ) ∉ F.support := fun hmem ↦ by
          have hle := (monomial_le_degreeOf v hmem).trans (hFma v); omega
        rw [notMem_support_iff.mp hnot]; ring
      · rw [ite_eq_right hv]
        have hsq : sqExp T + Finsupp.single v (1 : ℕ) = sqExp (insert v T) := by
          ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
          by_cases huv : u = v <;> simp [huv, hv, Ne.symm]
        rw [hsq, show (sqExp T v : ℕ) = 0 by simp [sqExp_apply, hv]]; simp
    rw [hcoeff_dd] at hG0
    have hqlist_elem : ∀ (R' : CleanRule) (q : Fin 16),
        R'.qList.elem q = true ↔ q = R'.q0 ∨ q = R'.q1 ∨ q = R'.q2 ∨ q = R'.q3 := by
      intro R' q; simp [CleanRule.qList, List.elem_cons, Bool.or_eq_true, beq_iff_eq]
    have hsub : ∑ v ∈ R.qFinset, (if v ∈ T then 0 else w v * F.coeff (sqExp (insert v T))) = 0 := by
      refine (Finset.sum_subset (Finset.subset_univ R.qFinset) ?_).trans hG0
      intro v _ hvnot
      have hsuppF : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc R.isUpper) = false := by
        have hv := hsame (vtxBit v) (List.mem_finRange _)
        have hne : R.qList.elem (vtxBit v) = false := by
          cases he : R.qList.elem (vtxBit v)
          · rfl
          · exfalso; apply hvnot
            have hmem := (hqlist_elem R (vtxBit v)).mp he
            simp only [CleanRule.qFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases hmem with h | h | h | h
            · left; rw [← vtx_vtxBit v, h]
            · right; left; rw [← vtx_vtxBit v, h]
            · right; right; left; rw [← vtx_vtxBit v, h]
            · right; right; right; rw [← vtx_vtxBit v, h]
        rw [hv.2, hne]
      have hw0 : w v = 0 := hadj_zero _ hsuppF
      split_ifs <;> simp [hw0]
    have hq_val : ∀ q ∈ R.qList, w (vtx q) = (-r R.j) ^ cleanRuleExp R q := by
      intro q hq
      have hv := hsame q (List.mem_finRange q)
      have he : R.qList.elem q = true := (hqlist_elem R q).mpr (by
        simp only [CleanRule.qList, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq)
      have hs0 : adjSupp R.j R.b (insertBit q R.k.castSucc R.isUpper) = true := by rw [hv.2, he]
      simpa [w, faceEval, vtxBit_vtx, cleanRuleExp] using hadj_val _ hs0
    have hqne01 : vtx R.q0 ≠ vtx R.q1 := vtxEquiv.injective.ne (ne_of_lt hq01)
    have hqne02 : vtx R.q0 ≠ vtx R.q2 := vtxEquiv.injective.ne (ne_of_lt (lt_trans hq01 hq12))
    have hqne03 : vtx R.q0 ≠ vtx R.q3 := vtxEquiv.injective.ne (ne_of_lt (lt_trans (lt_trans hq01 hq12) hq23))
    have hqne12 : vtx R.q1 ≠ vtx R.q2 := vtxEquiv.injective.ne (ne_of_lt hq12)
    have hqne13 : vtx R.q1 ≠ vtx R.q3 := vtxEquiv.injective.ne (ne_of_lt (lt_trans hq12 hq23))
    have hqne23 : vtx R.q2 ≠ vtx R.q3 := vtxEquiv.injective.ne (ne_of_lt hq23)
    have hmem_T : ∀ q : Fin 16, (vtx q ∈ T) ↔ (q == t0 || q == t1 || q == t2) = true := fun q ↦ by
      have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
      simp only [T, Finset.mem_insert, Finset.mem_singleton, hvtx_inj.eq_iff, Bool.or_eq_true, beq_iff_eq]
      tauto
    rw [CleanRule.qFinset,
        Finset.sum_insert (by simp [hqne01, hqne02, hqne03]),
        Finset.sum_insert (by simp [hqne12, hqne13]),
        Finset.sum_pair hqne23] at hsub
    simp only [CleanRule.qList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hterm : ∀ q ∈ R.qList,
        (if (q == t0 || q == t1 || q == t2) = true then (0 : K)
          else (-r R.j) ^ cleanRuleExp R q * F.coeff (sqExp (insert (vtx q) T))) =
        (if vtx q ∈ T then (0 : K) else w (vtx q) * F.coeff (sqExp (insert (vtx q) T))) := by
      intro q hq
      rw [hq_val q hq]
      by_cases hmem : vtx q ∈ T
      · rw [ite_eq_left hmem, ite_eq_left ((hmem_T q).mp hmem)]
      · rw [ite_eq_right hmem, ite_eq_right (fun h ↦ hmem ((hmem_T q).mpr h))]
    have hq0m : R.q0 ∈ R.qList := List.mem_cons_self ..
    have hq1m : R.q1 ∈ R.qList := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hq2m : R.q2 ∈ R.qList := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hq3m : R.q3 ∈ R.qList := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [hterm R.q0 hq0m, hterm R.q1 hq1m, hterm R.q2 hq2m, hterm R.q3 hq3m]
    exact hsub
  -- Now relate `cond1YRow` directly to `s ^ cleanRuleHomDeg idx * (g_t0 * g_t1 * g_t2)⁻¹ * hsum_q`!
  unfold cond1YRow
  rw [linEval_linCanon]
  have hr_eq : (fun i : Fin 4 ↦ FPoly.eval (rSym i) c) = fun i ↦ s * r i := funext hrSym
  have hprodT_ne : segreGrad r t0 * segreGrad r t1 * segreGrad r t2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (segreGrad_ne_zero hr t0) (segreGrad_ne_zero hr t1)) (segreGrad_ne_zero hr t2)
  have hlin_sum : ∀ ls : List (Fin 16), (∀ q ∈ ls, q ∈ R.qList) →
      linEval c (extY (quadYCoeffs r F))
        (ls.filterMap fun q ↦
          if q == t0 || q == t1 || q == t2 then none
          else some (rank4Unsorted q.val t0.val t1.val t2.val, cleanRuleYWeightSym rSym idx q)) =
      s ^ cleanRuleHomDeg idx * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2)⁻¹ *
        (ls.map fun q ↦
          if q == t0 || q == t1 || q == t2 then (0 : K)
          else (-r R.j) ^ cleanRuleExp R q * F.coeff (sqExp (insert (vtx q) T))).sum := by
    intro ls hls
    induction ls with
    | nil => simp [linEval]
    | cons q rest ih =>
      have hqmem : q ∈ R.qList := hls q (List.mem_cons_self ..)
      have hrest := ih (fun x hx ↦ hls x (List.mem_cons_of_mem q hx))
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons, mul_add]
      by_cases hqt : (q == t0 || q == t1 || q == t2) = true
      · simp only [hqt, ↓reduceIte, zero_add, mul_zero, hrest]
      · simp only [hqt, Bool.false_eq_true, ↓reduceIte, linEval_cons, hrest]
        congr 1
        have hne : q ≠ t0 ∧ q ≠ t1 ∧ q ≠ t2 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hqt
          exact ⟨hqt.1.1, hqt.1.2, hqt.2⟩
        obtain ⟨hlt, hqf⟩ := quadFinset_rank4Unsorted h01 h12 hne.1 hne.2.1 hne.2.2
        have hhom := (List.all_eq_true.mp (cleanRuleHomDeg_const idx)) q hqmem
        simp only [beq_iff_eq] at hhom
        have hwt : FPoly.eval (cleanRuleYWeightSym rSym idx q) c =
            s ^ cleanRuleHomDeg idx * (segreGrad r q * (-r R.j) ^ cleanRuleExp R q) := by
          unfold cleanRuleYWeightSym
          rw [eval_fastPmul, eval_segreGradSym4, eval_negPowSym, hr_eq, segreGrad_scale, hrSym R.j,
              show -(s * r R.j) = s * (-r R.j) by ring, mul_pow, ← hhom, pow_add]
          ring
        have hprod_eq :
            segreGrad r (quadOf ⟨rank4Unsorted q.val t0.val t1.val t2.val, hlt⟩).1 *
            segreGrad r (quadOf ⟨rank4Unsorted q.val t0.val t1.val t2.val, hlt⟩).2.1 *
            segreGrad r (quadOf ⟨rank4Unsorted q.val t0.val t1.val t2.val, hlt⟩).2.2.1 *
            segreGrad r (quadOf ⟨rank4Unsorted q.val t0.val t1.val t2.val, hlt⟩).2.2.2 =
            segreGrad r q * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2) := by
          set k0 : Fin 1820 := ⟨rank4Unsorted q.val t0.val t1.val t2.val, hlt⟩
          have h1 : ∏ v ∈ quadFinset k0, segreGrad r (vtxBit v) =
              segreGrad r (quadOf k0).1 * segreGrad r (quadOf k0).2.1 *
              segreGrad r (quadOf k0).2.2.1 * segreGrad r (quadOf k0).2.2.2 := by
            have ⟨ha, hb, hc, _⟩ := quadOf_spec k0
            have hneV : ∀ x y : Fin 16, x < y → vtx x ≠ vtx y := fun x y h ↦ vtxEquiv.injective.ne (ne_of_lt h)
            unfold quadFinset
            rw [Finset.prod_insert (by simp [hneV _ _ ha, hneV _ _ (lt_trans ha hb), hneV _ _ (lt_trans (lt_trans ha hb) hc)]),
                Finset.prod_insert (by simp [hneV _ _ hb, hneV _ _ (lt_trans hb hc)]),
                Finset.prod_pair (hneV _ _ hc)]
            simp only [vtxBit_vtx]; ring
          have h2 : ∏ v ∈ ({vtx q, vtx t0, vtx t1, vtx t2} : Finset (Vertex 4)), segreGrad r (vtxBit v) =
              segreGrad r q * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2) := by
            have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
            rw [Finset.prod_insert (by simp [hvtx_inj.ne hne.1, hvtx_inj.ne hne.2.1, hvtx_inj.ne hne.2.2]),
                Finset.prod_insert (by simp [hne01, hne02]),
                Finset.prod_pair hne12]
            simp only [vtxBit_vtx]; ring
          rw [← h1, hqf, h2]
        have hY : extY (quadYCoeffs r F) (rank4Unsorted q.val t0.val t1.val t2.val) =
            (segreGrad r q * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2))⁻¹ *
              F.coeff (sqExp (insert (vtx q) T)) := by
          simp only [extY, hlt, dite_true, quadYCoeffs, hprod_eq, hqf, T]
        rw [hwt, hY]
        have hgq_ne : segreGrad r q ≠ 0 := segreGrad_ne_zero hr q
        rw [mul_inv_rev]
        calc s ^ cleanRuleHomDeg idx * (segreGrad r q * (-r R.j) ^ cleanRuleExp R q) *
              ((segreGrad r t0 * segreGrad r t1 * segreGrad r t2)⁻¹ * (segreGrad r q)⁻¹ *
                F.coeff (sqExp (insert (vtx q) T)))
            = (segreGrad r q * (segreGrad r q)⁻¹) *
              (s ^ cleanRuleHomDeg idx * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2)⁻¹ *
                ((-r R.j) ^ cleanRuleExp R q * F.coeff (sqExp (insert (vtx q) T)))) := by ring
          _ = s ^ cleanRuleHomDeg idx * (segreGrad r t0 * segreGrad r t1 * segreGrad r t2)⁻¹ *
                ((-r R.j) ^ cleanRuleExp R q * F.coeff (sqExp (insert (vtx q) T))) := by
              rw [mul_inv_cancel₀ hgq_ne, one_mul]
  rw [hlin_sum R.qList (fun _ h ↦ h), hsum_q, mul_zero]

/-! ## 4. Exact 4-fold mixed finite-difference polarized `consecDefect` rows (`polar4YRow`) -/

/-- Exact 4th-order mixed finite-difference identity:
`∑_{s0,s1,s2,s3 ∈ {0,1}} (-1)^(4 - ∑ s) ∏_{m=0}^3 (s0 A_m + s1 B_m + s2 C_m + s3 D_m) = perm(A, B, C, D)`. -/
private theorem diff4_prod_eq_perm {K : Type*} [CommRing K]
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : K) :
    let f (s0 s1 s2 s3 : K) : K :=
      (s0 * a0 + s1 * b0 + s2 * c0 + s3 * d0) *
      (s0 * a1 + s1 * b1 + s2 * c1 + s3 * d1) *
      (s0 * a2 + s1 * b2 + s2 * c2 + s3 * d2) *
      (s0 * a3 + s1 * b3 + s2 * c3 + s3 * d3)
    f 1 1 1 1 - f 0 1 1 1 - f 1 0 1 1 - f 1 1 0 1 - f 1 1 1 0
    + f 0 0 1 1 + f 0 1 0 1 + f 0 1 1 0 + f 1 0 0 1 + f 1 0 1 0 + f 1 1 0 0
    - f 0 0 0 1 - f 0 0 1 0 - f 0 1 0 0 - f 1 0 0 0 + f 0 0 0 0 =
    a0 * (b1 * (c2 * d3 + c3 * d2) + b2 * (c1 * d3 + c3 * d1) + b3 * (c1 * d2 + c2 * d1)) +
    a1 * (b0 * (c2 * d3 + c3 * d2) + b2 * (c0 * d3 + c3 * d0) + b3 * (c0 * d2 + c2 * d0)) +
    a2 * (b0 * (c1 * d3 + c3 * d1) + b1 * (c0 * d3 + c3 * d0) + b3 * (c0 * d1 + c1 * d0)) +
    a3 * (b0 * (c1 * d2 + c2 * d1) + b1 * (c0 * d2 + c2 * d0) + b2 * (c0 * d1 + c1 * d0)) := by
  dsimp only; ring

/-- Symbolic 4×4 permanent of 4 vectors `(A, B, C, D)` at indices `(v0, v1, v2, v3)`. -/
def perm4Sym (A B C D : Vec16 FPoly) (v0 v1 v2 v3 : Fin 16) : FPoly :=
  let a0 := A.get v0; let a1 := A.get v1; let a2 := A.get v2; let a3 := A.get v3
  let b0 := B.get v0; let b1 := B.get v1; let b2 := B.get v2; let b3 := B.get v3
  let c0 := C.get v0; let c1 := C.get v1; let c2 := C.get v2; let c3 := C.get v3
  let d0 := D.get v0; let d1 := D.get v1; let d2 := D.get v2; let d3 := D.get v3
  let pair (x y u w : FPoly) := padd (fastPmul x w) (fastPmul y u)
  let t0 := fastPmul a0 (padd (padd (fastPmul b1 (pair c2 c3 d2 d3)) (fastPmul b2 (pair c1 c3 d1 d3))) (fastPmul b3 (pair c1 c2 d1 d2)))
  let t1 := fastPmul a1 (padd (padd (fastPmul b0 (pair c2 c3 d2 d3)) (fastPmul b2 (pair c0 c3 d0 d3))) (fastPmul b3 (pair c0 c2 d0 d2)))
  let t2 := fastPmul a2 (padd (padd (fastPmul b0 (pair c1 c3 d1 d3)) (fastPmul b1 (pair c0 c3 d0 d3))) (fastPmul b3 (pair c0 c1 d0 d1)))
  let t3 := fastPmul a3 (padd (padd (fastPmul b0 (pair c1 c2 d1 d2)) (fastPmul b1 (pair c0 c2 d0 d2))) (fastPmul b2 (pair c0 c1 d0 d1)))
  padd (padd t0 t1) (padd t2 t3)

private theorem eval_perm4Sym {K : Type*} [CommRing K]
    (A B C D : Vec16 FPoly) (v0 v1 v2 v3 : Fin 16) (c : ℕ → K) :
    FPoly.eval (perm4Sym A B C D v0 v1 v2 v3) c =
      let a0 := FPoly.eval (A.get v0) c; let a1 := FPoly.eval (A.get v1) c
      let a2 := FPoly.eval (A.get v2) c; let a3 := FPoly.eval (A.get v3) c
      let b0 := FPoly.eval (B.get v0) c; let b1 := FPoly.eval (B.get v1) c
      let b2 := FPoly.eval (B.get v2) c; let b3 := FPoly.eval (B.get v3) c
      let c0 := FPoly.eval (C.get v0) c; let c1 := FPoly.eval (C.get v1) c
      let c2 := FPoly.eval (C.get v2) c; let c3 := FPoly.eval (C.get v3) c
      let d0 := FPoly.eval (D.get v0) c; let d1 := FPoly.eval (D.get v1) c
      let d2 := FPoly.eval (D.get v2) c; let d3 := FPoly.eval (D.get v3) c
      a0 * (b1 * (c2 * d3 + c3 * d2) + b2 * (c1 * d3 + c3 * d1) + b3 * (c1 * d2 + c2 * d1)) +
      a1 * (b0 * (c2 * d3 + c3 * d2) + b2 * (c0 * d3 + c3 * d0) + b3 * (c0 * d2 + c2 * d0)) +
      a2 * (b0 * (c1 * d3 + c3 * d1) + b1 * (c0 * d3 + c3 * d0) + b3 * (c0 * d1 + c1 * d0)) +
      a3 * (b0 * (c1 * d2 + c2 * d1) + b1 * (c0 * d2 + c2 * d0) + b2 * (c0 * d1 + c1 * d0)) := by
  simp only [perm4Sym, eval_padd, eval_fastPmul]
  ring

/-- Symbolic `Y`-face vector `v ↦ g_v * linSolTorus rSym (δ_a) (insertBit v i side)`. -/
def basisYFaceVec (g : Vec16 FPoly) (a : Fin 26) (i : Fin 5) (side : Bool) : Vec16 FPoly :=
  let L1s : Vec5 FPoly := Vec5.ofFn fun j ↦
    pneg (psum 32 ((List.finRange 16).filterMap fun v ↦
      if v == 15 then none
      else match initIdxOptFast (insertBitFast v j false) with
           | some idx => if idx == a then some (g.get v) else none
           | none => none))
  let z1val (w : Fin 32) : FPoly :=
    match initIdxOptFast w with
    | some idx => if idx == a then [(1, [])] else []
    | none => L1s.get (missBitFast w)
  let T1s : FPoly :=
    pneg (psum 32 ((List.finRange 16).filterMap fun v ↦
      if v == 15 then none
      else some (fastPmul (g.get v) (z1val (insertBitFast v 0 true)))))
  let linval (w : Fin 32) : FPoly :=
    if w == 31 then T1s else z1val w
  Vec16.ofFn fun v ↦ fastPmul (g.get v) (linval (insertBitFast v i side))

private theorem eval_basisYFaceVec {K : Type*} [CommRing K]
    (rSym : Fin 4 → FPoly) (c : ℕ → K) (a : Fin 26) (i : Fin 5) (side : Bool) (v : Fin 16) :
    let r : Fin 4 → K := fun j ↦ FPoly.eval (rSym j) c
    let g := Vec16.ofFn fun u ↦ segreGradSym4 rSym u
    let ea : Fin 26 → K := fun x ↦ if x = a then 1 else 0
    FPoly.eval ((basisYFaceVec g a i side).get v) c =
      segreGrad r v * linSolTorus r ea (insertBit v i side) := by
  intro r g ea
  have hg : ∀ u : Fin 16, FPoly.eval (g.get u) c = segreGrad r u := fun u ↦ by
    rw [Vec16.get_ofFn, eval_segreGradSym4]
  have hL1 : ∀ j : Fin 5,
      FPoly.eval (pneg (psum 32 ((List.finRange 16).filterMap fun u ↦
        if u == 15 then none
        else match initIdxOptFast (insertBitFast u j false) with
             | some idx => if idx == a then some (g.get u) else none
             | none => none))) c = L1 r ea j := by
    intro j
    rw [eval_pneg, eval_psum]
    unfold L1; congr 1
    have hsum : ∀ ls : List (Fin 16),
        ((ls.filterMap fun u ↦
          if u == 15 then none
          else match initIdxOptFast (insertBitFast u j false) with
               | some idx => if idx == a then some (g.get u) else none
               | none => none).map fun p ↦ FPoly.eval p c).sum =
        (ls.map fun u ↦
          if u == 15 then (0 : K)
          else segreGrad r u * match initIdxOpt (insertBit u j false) with | some idx => ea idx | none => 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons u rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hu : u = 15
        · subst hu
          simp only [beq_self_eq_true, ↓reduceIte, zero_add, ih]
        · have hub : (u == 15) = false := beq_false_of_ne hu
          simp only [hub, Bool.false_eq_true, ↓reduceIte]
          rw [insertBitFast_eq, initIdxOptFast_eq]
          cases hopt : initIdxOpt (insertBit u j false) with
          | none => simp only [mul_zero, zero_add, ih]
          | some idx =>
            by_cases hia : idx = a
            · subst hia
              simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hg u, ea, mul_one, ih]
            · have hiab : (idx == a) = false := beq_false_of_ne hia
              simp only [hiab, Bool.false_eq_true, ↓reduceIte, ea, hia, mul_zero, zero_add, ih]
    rw [hsum (List.finRange 16), ← Fin.sum_univ_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ (15 : Fin 16))]
    simp only [beq_self_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr (by ext u; simp) fun u hu ↦ ?_
    have hne : (u == 15) = false := beq_false_of_ne (Finset.ne_of_mem_erase hu)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hz1 : ∀ w : Fin 32, w ≠ 31 →
      FPoly.eval (match initIdxOptFast w with
        | some idx => if idx == a then [(1, [])] else []
        | none => (Vec5.ofFn fun j ↦ pneg (psum 32 ((List.finRange 16).filterMap fun u ↦
            if u == 15 then none
            else match initIdxOptFast (insertBitFast u j false) with
                 | some idx => if idx == a then some (g.get u) else none
                 | none => none))).get (missBitFast w)) c =
      z1Val r ea 0 w := by
    intro w hw31
    rw [initIdxOptFast_eq]
    unfold z1Val
    cases hopt : initIdxOpt w with
    | some idx =>
      by_cases hia : idx = a
      · subst hia
        simp only [beq_self_eq_true, ↓reduceIte, ea, FPoly.eval, FMono.eval, List.map_cons,
          List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_one, mul_one, add_zero]
      · have hiab : (idx == a) = false := beq_false_of_ne hia
        simp only [hiab, Bool.false_eq_true, ↓reduceIte, ea, hia, FPoly.eval, List.map_nil, List.sum_nil]
    | none =>
      rw [missBitFast_eq w hw31 hopt, Vec5.get_ofFn, hL1]; simp [hw31]
  have hT1 : FPoly.eval (pneg (psum 32 ((List.finRange 16).filterMap fun u ↦
      if u == 15 then none
      else some (fastPmul (g.get u) (match initIdxOptFast (insertBitFast u 0 true) with
        | some idx => if idx == a then [(1, [])] else []
        | none => (Vec5.ofFn fun j ↦ pneg (psum 32 ((List.finRange 16).filterMap fun u' ↦
            if u' == 15 then none
            else match initIdxOptFast (insertBitFast u' j false) with
                 | some idx => if idx == a then some (g.get u') else none
                 | none => none))).get (missBitFast (insertBitFast u 0 true))))))) c = T1 r ea 0 := by
    rw [eval_pneg, eval_psum]
    unfold T1; congr 1
    have hsum : ∀ ls : List (Fin 16),
        ((ls.filterMap fun u ↦
          if u == 15 then none
          else some (fastPmul (g.get u) (match initIdxOptFast (insertBitFast u 0 true) with
            | some idx => if idx == a then [(1, [])] else []
            | none => (Vec5.ofFn fun j ↦ pneg (psum 32 ((List.finRange 16).filterMap fun u' ↦
                if u' == 15 then none
                else match initIdxOptFast (insertBitFast u' j false) with
                     | some idx => if idx == a then some (g.get u') else none
                     | none => none))).get (missBitFast (insertBitFast u 0 true))))).map fun p ↦ FPoly.eval p c).sum =
        (ls.map fun u ↦ if u == 15 then (0 : K) else segreGrad r u * z1Val r ea 0 (insertBit u 0 true)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons u rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hu : u = 15
        · subst hu
          simp only [beq_self_eq_true, ↓reduceIte, zero_add, ih]
        · have hub : (u == 15) = false := beq_false_of_ne hu
          have hne31 : insertBit u 0 true ≠ 31 := by
            revert u hu; decide +kernel
          simp only [hub, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            eval_fastPmul, hg u, ih]
          rw [insertBitFast_eq, hz1 (insertBit u 0 true) hne31]
    rw [hsum (List.finRange 16), ← Fin.sum_univ_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ (15 : Fin 16))]
    simp only [beq_self_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr (by ext u; simp) fun u hu ↦ ?_
    have hne : (u == 15) = false := beq_false_of_ne (Finset.ne_of_mem_erase hu)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold basisYFaceVec
  rw [Vec16.get_ofFn, eval_fastPmul, hg v, insertBitFast_eq]
  congr 1
  unfold linSolTorus
  by_cases h31 : insertBit v i side = 31
  · simp only [h31, beq_self_eq_true, ↓reduceIte]
    exact hT1
  · have hb : (insertBit v i side == 31) = false := beq_false_of_ne h31
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have := hz1 (insertBit v i side) h31
    rw [this]; unfold z1Val
    cases initIdxOpt (insertBit v i side) <;> simp [h31]

/-- Auxiliary recursion for `polar4YRow`. -/
def polar4YRowGo (U0a U0b U0c U0d U1a U1b U1c U1d L0a L0b L0c L0d L1a L1b L1c L1d : Vec16 FPoly)
    (rf : FPoly) (idx : ℕ) : List Quad4 → LinRow
  | [] => []
  | (v0, v1, v2, v3) :: rest =>
    let pU := padd (perm4Sym U0a U0b U0c U0d v0 v1 v2 v3) (pneg (perm4Sym U1a U1b U1c U1d v0 v1 v2 v3))
    let pL := padd (perm4Sym L0a L0b L0c L0d v0 v1 v2 v3) (pneg (perm4Sym L1a L1b L1c L1d v0 v1 v2 v3))
    let coeff := padd pU (fastPmul rf pL)
    if fpolyEmpty coeff then polar4YRowGo U0a U0b U0c U0d U1a U1b U1c U1d L0a L0b L0c L0d L1a L1b L1c L1d rf (idx + 1) rest
    else (idx, coeff) :: polar4YRowGo U0a U0b U0c U0d U1a U1b U1c U1d L0a L0b L0c L0d L1a L1b L1c L1d rf (idx + 1) rest

/-- Symbolic 4-fold polarized `consecDefect` row on `Fin 1820` in `Y`-coordinates. -/
def polar4YRow (rSym : Fin 4 → FPoly) (face : Fin 4) (a b c0 d : Fin 26) : LinRow :=
  let g := Vec16.ofFn fun u ↦ segreGradSym4 rSym u
  polar4YRowGo
    (basisYFaceVec g a face.castSucc true) (basisYFaceVec g b face.castSucc true)
    (basisYFaceVec g c0 face.castSucc true) (basisYFaceVec g d face.castSucc true)
    (basisYFaceVec g a face.succ true) (basisYFaceVec g b face.succ true)
    (basisYFaceVec g c0 face.succ true) (basisYFaceVec g d face.succ true)
    (basisYFaceVec g a face.castSucc false) (basisYFaceVec g b face.castSucc false)
    (basisYFaceVec g c0 face.castSucc false) (basisYFaceVec g d face.castSucc false)
    (basisYFaceVec g a face.succ false) (basisYFaceVec g b face.succ false)
    (basisYFaceVec g c0 face.succ false) (basisYFaceVec g d face.succ false)
    (rSym face) 0 allQuadsList

set_option maxHeartbeats 800000 in
/-- **Master Soundness of `polar4YRow`:**
For ANY `r : Fin 4 → K` (`∀ i, r i ≠ 0`) with `FPoly.eval (rSym i) c = r i`, ANY `F` with
`homogSqPart 4 F = F` and `∀ e face, consecDefect r F e face = 0`, EVERY 4-fold polarized row
`polar4YRow rSym face a b c0 d` evaluates to `0` on `quadYCoeffs r F`! -/
theorem linEval_polar4YRow_eq_zero {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {rSym : Fin 4 → FPoly} {c : ℕ → K}
    (hrSym : ∀ i : Fin 4, FPoly.eval (rSym i) c = r i)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (face : Fin 4) (a b c0 d : Fin 26) :
    linEval c (extY (quadYCoeffs r F)) (polar4YRow rSym face a b c0 d) = 0 := by
  classical
  have hr_eq : (fun i : Fin 4 ↦ FPoly.eval (rSym i) c) = r := funext hrSym
  let ea : Fin 26 → K := fun x ↦ if x = a then 1 else 0
  let eb : Fin 26 → K := fun x ↦ if x = b then 1 else 0
  let ec : Fin 26 → K := fun x ↦ if x = c0 then 1 else 0
  let ed : Fin 26 → K := fun x ↦ if x = d then 1 else 0
  let eComb (s0 s1 s2 s3 : K) : Fin 26 → K := fun x ↦ s0 * ea x + s1 * eb x + s2 * ec x + s3 * ed x
  -- Express `eval (faceEval (linSolTorus r e) i side) F` in `Y`-coordinates!
  have heval_F : ∀ (e : Fin 26 → K) (i : Fin 5) (side : Bool),
      eval (faceEval (linSolTorus r e) i side) F =
        ∑ k : Fin 1820, quadYCoeffs r F k *
          ((segreGrad r (quadOf k).1 * linSolTorus r e (insertBit (quadOf k).1 i side)) *
           (segreGrad r (quadOf k).2.1 * linSolTorus r e (insertBit (quadOf k).2.1 i side)) *
           (segreGrad r (quadOf k).2.2.1 * linSolTorus r e (insertBit (quadOf k).2.2.1 i side)) *
           (segreGrad r (quadOf k).2.2.2 * linSolTorus r e (insertBit (quadOf k).2.2.2 i side))) := by
    intro e i side
    conv_lhs => rw [← hF]
    unfold homogSqPart
    rw [map_sum]
    have himg : (Finset.univ : Finset (Fin 1820)).image quadFinset =
        (Finset.univ : Finset (Vertex 4)).powersetCard 4 := by
      apply Finset.eq_of_subset_of_card_le
      · intro T hT; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, quadFinset_card k⟩
      · rw [Finset.card_image_of_injective _ quadFinset_injective, Finset.card_univ, Fintype.card_fin,
            Finset.card_powersetCard, Finset.card_univ, show Fintype.card (Vertex 4) = 16 by decide]; decide
    rw [← himg, Finset.sum_image (fun x _ y _ h ↦ quadFinset_injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, eval_C, map_prod, quadYCoeffs_mul_prod hr F k]
    have ⟨h1, h2, h3, _⟩ := quadOf_spec k
    have hne : ∀ x y : Fin 16, x < y → vtx x ≠ vtx y := fun x y h ↦ vtxEquiv.injective.ne (ne_of_lt h)
    unfold quadFinset
    rw [Finset.prod_insert (by simp [hne _ _ h1, hne _ _ (lt_trans h1 h2), hne _ _ (lt_trans (lt_trans h1 h2) h3)]),
        Finset.prod_insert (by simp [hne _ _ h2, hne _ _ (lt_trans h2 h3)]),
        Finset.prod_pair (hne _ _ h3)]
    simp only [eval_X, faceEval, vtxBit_vtx]; ring
  -- Linearity of `linSolTorus r (eComb s0 s1 s2 s3)`!
  have hlin4 : ∀ (s0 s1 s2 s3 : K) (w : Fin 32),
      linSolTorus r (eComb s0 s1 s2 s3) w =
        s0 * linSolTorus r ea w + s1 * linSolTorus r eb w +
        s2 * linSolTorus r ec w + s3 * linSolTorus r ed w := by
    intro s0 s1 s2 s3 w
    have h1 := linSolTorus_add_smul r (fun x ↦ s0 * ea x + s1 * eb x + s2 * ec x) ed s3 w
    have h2 := linSolTorus_add_smul r (fun x ↦ s0 * ea x + s1 * eb x) ec s2 w
    have h3 := linSolTorus_add_smul r (fun x ↦ s0 * ea x) eb s1 w
    have h4 := linSolTorus_add_smul r (fun _ ↦ 0) ea s0 w
    have h0 : linSolTorus r (fun _ ↦ 0) w = 0 :=
      (congrFun (linSolTorus_unique (r := r) (x := fun _ ↦ 0)
        (fun _ ↦ by simp) (by simp)) w).symm
    simp only [eComb]
    rw [h1, h2, h3]
    have hs0 : linSolTorus r (fun x ↦ s0 * ea x) w = s0 * linSolTorus r ea w := by
      have := h4; simp only [zero_add, h0] at this; exact this
    rw [hs0]
  -- Evaluate `polar4YRow` as a sum over `k : Fin 1820`!
  let g := Vec16.ofFn fun u ↦ segreGradSym4 rSym u
  let yFace (e : Fin 26 → K) (i : Fin 5) (side : Bool) (u : Fin 16) : K :=
    segreGrad r u * linSolTorus r e (insertBit u i side)
  have hrow_sum : ∀ (ls : List Quad4) (base : ℕ) (hlen : base + ls.length = 1820),
      (∀ (j : ℕ) (hj : j < ls.length), ls[j]'hj = quadOf ⟨base + j, by omega⟩) →
      linEval c (extY (quadYCoeffs r F)) (polar4YRowGo (basisYFaceVec g a face.castSucc true)
        (basisYFaceVec g b face.castSucc true) (basisYFaceVec g c0 face.castSucc true)
        (basisYFaceVec g d face.castSucc true) (basisYFaceVec g a face.succ true)
        (basisYFaceVec g b face.succ true) (basisYFaceVec g c0 face.succ true)
        (basisYFaceVec g d face.succ true) (basisYFaceVec g a face.castSucc false)
        (basisYFaceVec g b face.castSucc false) (basisYFaceVec g c0 face.castSucc false)
        (basisYFaceVec g d face.castSucc false) (basisYFaceVec g a face.succ false)
        (basisYFaceVec g b face.succ false) (basisYFaceVec g c0 face.succ false)
        (basisYFaceVec g d face.succ false) (rSym face) base ls) =
      ∑ j : Fin ls.length,
        let k : Fin 1820 := ⟨base + j.val, by omega⟩
        let q := quadOf k
        let pface (i : Fin 5) (side : Bool) : K :=
          let a0 := yFace ea i side q.1; let a1 := yFace ea i side q.2.1
          let a2 := yFace ea i side q.2.2.1; let a3 := yFace ea i side q.2.2.2
          let b0 := yFace eb i side q.1; let b1 := yFace eb i side q.2.1
          let b2 := yFace eb i side q.2.2.1; let b3 := yFace eb i side q.2.2.2
          let c0' := yFace ec i side q.1; let c1' := yFace ec i side q.2.1
          let c2' := yFace ec i side q.2.2.1; let c3' := yFace ec i side q.2.2.2
          let d0 := yFace ed i side q.1; let d1 := yFace ed i side q.2.1
          let d2 := yFace ed i side q.2.2.1; let d3 := yFace ed i side q.2.2.2
          a0 * (b1 * (c2' * d3 + c3' * d2) + b2 * (c1' * d3 + c3' * d1) + b3 * (c1' * d2 + c2' * d1)) +
          a1 * (b0 * (c2' * d3 + c3' * d2) + b2 * (c0' * d3 + c3' * d0) + b3 * (c0' * d2 + c2' * d0)) +
          a2 * (b0 * (c1' * d3 + c3' * d1) + b1 * (c0' * d3 + c3' * d0) + b3 * (c0' * d1 + c1' * d0)) +
          a3 * (b0 * (c1' * d2 + c2' * d1) + b1 * (c0' * d2 + c2' * d0) + b2 * (c0' * d1 + c1' * d0))
        (pface face.castSucc true - pface face.succ true +
          r face * (pface face.castSucc false - pface face.succ false)) * quadYCoeffs r F k := by
    intro ls
    induction ls with
    | nil => intro base _ _; simp [polar4YRowGo, linEval]
    | cons q rest ih =>
      intro base hlen hget
      rcases q with ⟨v0, v1, v2, v3⟩
      have hlen' : base + (rest.length + 1) = 1820 := by simpa [List.length_cons] using hlen
      have hq0 : (v0, v1, v2, v3) = quadOf ⟨base, by omega⟩ := hget 0 (by simp)
      have hrest := ih (base + 1) (by omega) (fun j hj ↦ by
        have := hget (j + 1) (by simp; omega)
        simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using this)
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      unfold polar4YRowGo
      have hcoeff_eval :
          FPoly.eval (padd (padd (perm4Sym (basisYFaceVec g a face.castSucc true) (basisYFaceVec g b face.castSucc true)
              (basisYFaceVec g c0 face.castSucc true) (basisYFaceVec g d face.castSucc true) v0 v1 v2 v3)
            (pneg (perm4Sym (basisYFaceVec g a face.succ true) (basisYFaceVec g b face.succ true)
              (basisYFaceVec g c0 face.succ true) (basisYFaceVec g d face.succ true) v0 v1 v2 v3)))
            (fastPmul (rSym face) (padd (perm4Sym (basisYFaceVec g a face.castSucc false) (basisYFaceVec g b face.castSucc false)
              (basisYFaceVec g c0 face.castSucc false) (basisYFaceVec g d face.castSucc false) v0 v1 v2 v3)
            (pneg (perm4Sym (basisYFaceVec g a face.succ false) (basisYFaceVec g b face.succ false)
              (basisYFaceVec g c0 face.succ false) (basisYFaceVec g d face.succ false) v0 v1 v2 v3))))) c =
          let k : Fin 1820 := ⟨base, by omega⟩
          let q := quadOf k
          let pface (i : Fin 5) (side : Bool) : K :=
            let a0 := yFace ea i side q.1; let a1 := yFace ea i side q.2.1
            let a2 := yFace ea i side q.2.2.1; let a3 := yFace ea i side q.2.2.2
            let b0 := yFace eb i side q.1; let b1 := yFace eb i side q.2.1
            let b2 := yFace eb i side q.2.2.1; let b3 := yFace eb i side q.2.2.2
            let c0' := yFace ec i side q.1; let c1' := yFace ec i side q.2.1
            let c2' := yFace ec i side q.2.2.1; let c3' := yFace ec i side q.2.2.2
            let d0 := yFace ed i side q.1; let d1 := yFace ed i side q.2.1
            let d2 := yFace ed i side q.2.2.1; let d3 := yFace ed i side q.2.2.2
            a0 * (b1 * (c2' * d3 + c3' * d2) + b2 * (c1' * d3 + c3' * d1) + b3 * (c1' * d2 + c2' * d1)) +
            a1 * (b0 * (c2' * d3 + c3' * d2) + b2 * (c0' * d3 + c3' * d0) + b3 * (c0' * d2 + c2' * d0)) +
            a2 * (b0 * (c1' * d3 + c3' * d1) + b1 * (c0' * d3 + c3' * d0) + b3 * (c0' * d1 + c1' * d0)) +
            a3 * (b0 * (c1' * d2 + c2' * d1) + b1 * (c0' * d2 + c2' * d0) + b2 * (c0' * d1 + c1' * d0))
          pface face.castSucc true - pface face.succ true +
            r face * (pface face.castSucc false - pface face.succ false) := by
        simp only [eval_padd, eval_pneg, eval_fastPmul, eval_perm4Sym, hrSym face]
        simp only [eval_basisYFaceVec rSym c, hr_eq, ← hq0, yFace, g]
        ring
      have hrest_eq : ∀ j : Fin rest.length,
          (⟨base + (j.val + 1), by omega⟩ : Fin 1820) = ⟨base + 1 + j.val, by omega⟩ := fun j ↦
        Fin.ext (by dsimp; omega)
      dsimp only
      split_ifs with hemp
      · rw [hrest]
        have h0 : FPoly.eval _ c = 0 := eval_eq_zero_of_fpolyEmpty hemp c
        rw [hcoeff_eval] at h0
        simp only [Fin.val_zero, Nat.add_zero]
        rw [h0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, hrest_eq j]
      · rw [linEval_cons, hrest, hcoeff_eval]
        simp only [extY, show base < 1820 by omega, dite_true, Fin.val_zero, Nat.add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, hrest_eq j]
  unfold polar4YRow
  rw [hrow_sum allQuadsList 0 (by rw [Nat.zero_add, allQuadsList_length]) (fun j hj ↦ by
    unfold quadOf; simp)]
  -- Reindex `Fin allQuadsList.length` to `Fin 1820` and apply `diff4_prod_eq_perm`!
  have h1820 : ∀ f : Fin 1820 → K,
      (∑ j : Fin allQuadsList.length, f ⟨0 + j.val, by rw [Nat.zero_add]; exact allQuadsList_length ▸ j.isLt⟩) =
      ∑ k : Fin 1820, f k := fun f ↦
    Fintype.sum_equiv (finCongr allQuadsList_length) _ _ fun j ↦ by
      congr 1; apply Fin.ext; simp [finCongr]
  -- Directly equate with the 16-term alternating sum of `consecDefect r F (eComb s0 s1 s2 s3) face = 0`!
  let D (s0 s1 s2 s3 : K) : K := consecDefect r F (eComb s0 s1 s2 s3) face
  have hD0 : D 1 1 1 1 - D 0 1 1 1 - D 1 0 1 1 - D 1 1 0 1 - D 1 1 1 0
      + D 0 0 1 1 + D 0 1 0 1 + D 0 1 1 0 + D 1 0 0 1 + D 1 0 1 0 + D 1 1 0 0
      - D 0 0 0 1 - D 0 0 1 0 - D 0 1 0 0 - D 1 0 0 0 + D 0 0 0 0 = 0 := by
    simp only [D, hdef]; ring
  rw [← hD0]
  -- Expand each `D s0 s1 s2 s3` using `heval_F` and `hlin4`, then match term-by-term with `diff4_prod_eq_perm`!
  have hD_exp : ∀ s0 s1 s2 s3 : K,
      D s0 s1 s2 s3 = ∑ k : Fin 1820,
        let q := quadOf k
        let f (i : Fin 5) (side : Bool) : K :=
          (s0 * yFace ea i side q.1 + s1 * yFace eb i side q.1 + s2 * yFace ec i side q.1 + s3 * yFace ed i side q.1) *
          (s0 * yFace ea i side q.2.1 + s1 * yFace eb i side q.2.1 + s2 * yFace ec i side q.2.1 + s3 * yFace ed i side q.2.1) *
          (s0 * yFace ea i side q.2.2.1 + s1 * yFace eb i side q.2.2.1 + s2 * yFace ec i side q.2.2.1 + s3 * yFace ed i side q.2.2.1) *
          (s0 * yFace ea i side q.2.2.2 + s1 * yFace eb i side q.2.2.2 + s2 * yFace ec i side q.2.2.2 + s3 * yFace ed i side q.2.2.2)
        (f face.castSucc true - f face.succ true + r face * (f face.castSucc false - f face.succ false)) *
          quadYCoeffs r F k := by
    intro s0 s1 s2 s3
    unfold D consecDefect
    dsimp only
    rw [heval_F, heval_F, heval_F, heval_F]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hlin4, yFace]; ring
  rw [h1820 (fun k ↦
    let q := quadOf k
    let pface (i : Fin 5) (side : Bool) : K :=
      let a0 := yFace ea i side q.1; let a1 := yFace ea i side q.2.1
      let a2 := yFace ea i side q.2.2.1; let a3 := yFace ea i side q.2.2.2
      let b0 := yFace eb i side q.1; let b1 := yFace eb i side q.2.1
      let b2 := yFace eb i side q.2.2.1; let b3 := yFace eb i side q.2.2.2
      let c0' := yFace ec i side q.1; let c1' := yFace ec i side q.2.1
      let c2' := yFace ec i side q.2.2.1; let c3' := yFace ec i side q.2.2.2
      let d0 := yFace ed i side q.1; let d1 := yFace ed i side q.2.1
      let d2 := yFace ed i side q.2.2.1; let d3 := yFace ed i side q.2.2.2
      a0 * (b1 * (c2' * d3 + c3' * d2) + b2 * (c1' * d3 + c3' * d1) + b3 * (c1' * d2 + c2' * d1)) +
      a1 * (b0 * (c2' * d3 + c3' * d2) + b2 * (c0' * d3 + c3' * d0) + b3 * (c0' * d2 + c2' * d0)) +
      a2 * (b0 * (c1' * d3 + c3' * d1) + b1 * (c0' * d3 + c3' * d0) + b3 * (c0' * d1 + c1' * d0)) +
      a3 * (b0 * (c1' * d2 + c2' * d1) + b1 * (c0' * d2 + c2' * d0) + b2 * (c0' * d1 + c1' * d0))
    (pface face.castSucc true - pface face.succ true +
      r face * (pface face.castSucc false - pface face.succ false)) * quadYCoeffs r F k)]
  simp only [hD_exp, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd1 := diff4_prod_eq_perm
    (yFace ea face.castSucc true (quadOf k).1) (yFace ea face.castSucc true (quadOf k).2.1)
    (yFace ea face.castSucc true (quadOf k).2.2.1) (yFace ea face.castSucc true (quadOf k).2.2.2)
    (yFace eb face.castSucc true (quadOf k).1) (yFace eb face.castSucc true (quadOf k).2.1)
    (yFace eb face.castSucc true (quadOf k).2.2.1) (yFace eb face.castSucc true (quadOf k).2.2.2)
    (yFace ec face.castSucc true (quadOf k).1) (yFace ec face.castSucc true (quadOf k).2.1)
    (yFace ec face.castSucc true (quadOf k).2.2.1) (yFace ec face.castSucc true (quadOf k).2.2.2)
    (yFace ed face.castSucc true (quadOf k).1) (yFace ed face.castSucc true (quadOf k).2.1)
    (yFace ed face.castSucc true (quadOf k).2.2.1) (yFace ed face.castSucc true (quadOf k).2.2.2)
  have hd2 := diff4_prod_eq_perm
    (yFace ea face.succ true (quadOf k).1) (yFace ea face.succ true (quadOf k).2.1)
    (yFace ea face.succ true (quadOf k).2.2.1) (yFace ea face.succ true (quadOf k).2.2.2)
    (yFace eb face.succ true (quadOf k).1) (yFace eb face.succ true (quadOf k).2.1)
    (yFace eb face.succ true (quadOf k).2.2.1) (yFace eb face.succ true (quadOf k).2.2.2)
    (yFace ec face.succ true (quadOf k).1) (yFace ec face.succ true (quadOf k).2.1)
    (yFace ec face.succ true (quadOf k).2.2.1) (yFace ec face.succ true (quadOf k).2.2.2)
    (yFace ed face.succ true (quadOf k).1) (yFace ed face.succ true (quadOf k).2.1)
    (yFace ed face.succ true (quadOf k).2.2.1) (yFace ed face.succ true (quadOf k).2.2.2)
  have hd3 := diff4_prod_eq_perm
    (yFace ea face.castSucc false (quadOf k).1) (yFace ea face.castSucc false (quadOf k).2.1)
    (yFace ea face.castSucc false (quadOf k).2.2.1) (yFace ea face.castSucc false (quadOf k).2.2.2)
    (yFace eb face.castSucc false (quadOf k).1) (yFace eb face.castSucc false (quadOf k).2.1)
    (yFace eb face.castSucc false (quadOf k).2.2.1) (yFace eb face.castSucc false (quadOf k).2.2.2)
    (yFace ec face.castSucc false (quadOf k).1) (yFace ec face.castSucc false (quadOf k).2.1)
    (yFace ec face.castSucc false (quadOf k).2.2.1) (yFace ec face.castSucc false (quadOf k).2.2.2)
    (yFace ed face.castSucc false (quadOf k).1) (yFace ed face.castSucc false (quadOf k).2.1)
    (yFace ed face.castSucc false (quadOf k).2.2.1) (yFace ed face.castSucc false (quadOf k).2.2.2)
  have hd4 := diff4_prod_eq_perm
    (yFace ea face.succ false (quadOf k).1) (yFace ea face.succ false (quadOf k).2.1)
    (yFace ea face.succ false (quadOf k).2.2.1) (yFace ea face.succ false (quadOf k).2.2.2)
    (yFace eb face.succ false (quadOf k).1) (yFace eb face.succ false (quadOf k).2.1)
    (yFace eb face.succ false (quadOf k).2.2.1) (yFace eb face.succ false (quadOf k).2.2.2)
    (yFace ec face.succ false (quadOf k).1) (yFace ec face.succ false (quadOf k).2.1)
    (yFace ec face.succ false (quadOf k).2.2.1) (yFace ec face.succ false (quadOf k).2.2.2)
    (yFace ed face.succ false (quadOf k).1) (yFace ed face.succ false (quadOf k).2.1)
    (yFace ed face.succ false (quadOf k).2.2.1) (yFace ed face.succ false (quadOf k).2.2.2)
  rw [← hd1, ← hd2, ← hd3, ← hd4]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  ring

/-! ## 5. Zero-back-substitution unit-triangular checker on `Fin 1820` -/

/-- Init-row specification for degree-4 certificates: either a scaled Condition-1 row or a 4-fold polarized row. -/
inductive Deg4InitSpec where
  | cond1 (nodeIdx : ℕ) (ruleIdx : Fin 24) (t0 t1 t2 : Fin 16) (scaleInt : ℤ) (scaleExps : List ℕ)
  | polar4 (nodeIdx : ℕ) (face : Fin 4) (a b c0 d : Fin 26) (scaleInt : ℤ) (scaleExps : List ℕ)

/-- Pure-kernel check that an init chunk of `Deg4InitSpec`s matches `bank.get nodeIdx` (up to unit factor). -/
def checkDeg4InitChunk (bank : NodeBank) (rSymRatio rSymFull : Fin 4 → FPoly) (guards : List FPoly)
    (specs : List Deg4InitSpec) : Bool :=
  specs.all fun s ↦
    match s with
    | .cond1 idx rIdx t0 t1 t2 sInt sExps =>
      cond1TriggerOk rIdx t0 t1 t2 && !izero sInt &&
      linBeq (linScale (buildUnitPoly guards sInt sExps) (bank.get idx))
             (cond1YRow rSymRatio rIdx t0 t1 t2)
    | .polar4 idx face a b c0 d sInt sExps =>
      !izero sInt &&
      linBeq (linScale (buildUnitPoly guards sInt sExps) (bank.get idx))
             (polar4YRow rSymFull face a b c0 d)

/-- Pure-kernel depth-11 `MaskTrie` triangularity check covering all 1,820 columns (`0..1819`). -/
def checkTriangular1820Go (bank : NodeBank) (guards : List FPoly) :
    List (ℕ × ℕ × ℤ × List ℕ) → MaskTrie → Option MaskTrie
  | [], dead => some dead
  | (col, nodeIdx, intC, gExps) :: rest, dead =>
    let row := bank.get nodeIdx
    let uPoly := buildUnitPoly guards intC gExps
    let rowOk :=
      (col < 1820) && !izero intC &&
      row.any (fun p ↦ (p.1 == col) && pbeq p.2 uPoly) &&
      row.all (fun p ↦ if p.1 == col then pbeq p.2 uPoly else MaskTrie.get 11 dead p.1)
    if rowOk then checkTriangular1820Go bank guards rest (MaskTrie.set 11 dead col)
    else none

/-- Check that `dead` trie contains every integer `0..1819` (`count` structural recursion). -/
def checkAll1820InTrie (dead : MaskTrie) : ℕ → Bool
  | 0 => true
  | n + 1 => MaskTrie.get 11 dead n && checkAll1820InTrie dead n

def checkTriangular1820 (bank : NodeBank) (guards : List FPoly)
    (revOrder : List (ℕ × ℕ × ℤ × List ℕ)) : Bool :=
  match checkTriangular1820Go bank guards revOrder .empty with
  | none => false
  | some dead => checkAll1820InTrie dead 1820

private theorem checkAll1820InTrie_sound (dead : MaskTrie) :
    ∀ n : ℕ, checkAll1820InTrie dead n = true → ∀ k < n, MaskTrie.get 11 dead k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, hok, k, hk => by
    simp only [checkAll1820InTrie, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact checkAll1820InTrie_sound dead n hok.2 k hlt
    · exact hok.1

private theorem eval_buildUnitPoly_ne_zero' {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {intC : ℤ} (hint : intC ≠ 0) (exps : List ℕ) :
    FPoly.eval (buildUnitPoly guards intC exps) c ≠ 0 := by
  have hpow : ∀ (acc g : FPoly) (e : ℕ),
      FPoly.eval acc c ≠ 0 → FPoly.eval g c ≠ 0 →
      FPoly.eval (buildUnitPoly.powMul acc g e) c ≠ 0 := by
    intro acc g e
    induction e generalizing acc with
    | zero => intro ha _; exact ha
    | succ n ih =>
      intro ha hg; exact ih (fastPmul acc g) (by rw [eval_fastPmul]; exact mul_ne_zero ha hg) hg
  have hgo : ∀ (gs : List FPoly) (es : List ℕ) (acc : FPoly),
      (∀ g ∈ gs, FPoly.eval g c ≠ 0) → FPoly.eval acc c ≠ 0 →
      FPoly.eval (buildUnitPoly.go acc gs es) c ≠ 0 := by
    intro gs
    induction gs with
    | nil => intro es acc _ ha; cases es <;> exact ha
    | cons g gs ih =>
      intro es acc hgs ha
      cases es with
      | nil => exact ha
      | cons e es =>
        exact ih es _ (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))
          (hpow acc g e ha (hgs g (List.mem_cons_self ..)))
  refine hgo guards exps [(intC, [])] hguards ?_
  simp [FPoly.eval, FMono.eval, hint]

/-- Target node index of a `Deg4InitSpec`. -/
def Deg4InitSpec.targetIdx : Deg4InitSpec → ℕ
  | .cond1 idx .. => idx
  | .polar4 idx .. => idx

/-- Whether a `Deg4InitSpec` is a `.polar4` row. -/
def Deg4InitSpec.isPolar4 : Deg4InitSpec → Bool
  | .cond1 .. => false
  | .polar4 .. => true

/-- Soundness of `checkDeg4InitChunk` (only requires `hrFull` when a `.polar4` spec is present). -/
theorem linEval_bank_get_of_checkDeg4InitChunk {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {s : K} (hs : s ≠ 0)
    {rSymRatio rSymFull : Fin 4 → FPoly} {c : ℕ → K}
    (hrRatio : ∀ i : Fin 4, FPoly.eval (rSymRatio i) c = s * r i)
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    {bank : NodeBank} {specs : List Deg4InitSpec}
    (hok : checkDeg4InitChunk bank rSymRatio rSymFull guards specs = true)
    {sp : Deg4InitSpec} (hsp : sp ∈ specs)
    (hrFull : sp.isPolar4 = true → ∀ i : Fin 4, FPoly.eval (rSymFull i) c = r i) :
    linEval c (extY (quadYCoeffs r F)) (bank.get sp.targetIdx) = 0 := by
  have hFma : ∀ v, F.degreeOf v ≤ 1 := by
    rw [← hF]; intro u; unfold homogSqPart
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun S _ ↦
      (degreeOf_C_mul_le _ _ _).trans ?_)
    rw [← monomial_sqExp, degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hmeq : m = sqExp S := by
      have hne := mem_support_iff.mp hm; rw [coeff_monomial] at hne
      by_contra h; exact hne (ite_eq_right (Ne.symm h))
    subst hmeq; rw [sqExp_apply]; split_ifs <;> omega
  have h1 := (List.all_eq_true.mp hok) sp hsp
  cases sp with
  | cond1 idx rIdx t0 t1 t2 sInt sExps =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have hint_ne : sInt ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp [izero] at h1
    have hu_ne := eval_buildUnitPoly_ne_zero' hguards hint_ne sExps
    have heq := linEval_of_linBeq h1.2 c (extY (quadYCoeffs r F))
    rw [linEval_linScale, linEval_cond1YRow_eq_zero hr hs hrRatio hFma hdef rIdx t0 t1 t2 h1.1.1] at heq
    exact (mul_eq_zero.mp heq).resolve_left hu_ne
  | polar4 idx face a b c0 d sInt sExps =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have hint_ne : sInt ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp [izero] at h1
    have hu_ne := eval_buildUnitPoly_ne_zero' hguards hint_ne sExps
    have heq := linEval_of_linBeq h1.2 c (extY (quadYCoeffs r F))
    rw [linEval_linScale, linEval_polar4YRow_eq_zero hr (hrFull rfl) hF hdef face a b c0 d] at heq
    exact (mul_eq_zero.mp heq).resolve_left hu_ne

/-- Pure-kernel coverage check that `initChunks` covers `0..nInit-1` and `stepChunks` covers `nInit..totalNodes-1`. -/
def checkDeg4Coverage (nInit totalNodes : ℕ)
    (initChunks : List (List Deg4InitSpec))
    (stepChunks : List (List BankStep)) : Bool :=
  let initIdxs := initChunks.flatMap (·.map Deg4InitSpec.targetIdx)
  let stepIdxs := stepChunks.flatMap (·.map BankStep.targetIdx)
  (initIdxs == List.range nInit) &&
    (stepIdxs == (List.range (totalNodes - nInit)).map (· + nInit))

private theorem maskTrie_get_set_iff :
    ∀ (d : ℕ) (t : MaskTrie) (k j : ℕ),
      MaskTrie.get d (MaskTrie.set d t k) j = true ↔
        (k % 2 ^ d = j % 2 ^ d ∨ MaskTrie.get d t j = true)
  | 0, _, _, _ => by simp [MaskTrie.get, MaskTrie.set, Nat.mod_one]
  | d + 1, t, k, j => by
    have hmod_split : ∀ a b : ℕ, a % 2 ^ (d + 1) = b % 2 ^ (d + 1) ↔
        a % 2 = b % 2 ∧ (a / 2) % 2 ^ d = (b / 2) % 2 ^ d := by
      intro a b
      have hdiv : ∀ n : ℕ, n % 2 ^ (d + 1) = n % 2 + 2 * ((n / 2) % 2 ^ d) := fun n ↦ by
        have h1 := Nat.div_add_mod (n % (2 * 2 ^ d)) 2
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
        rw [pow_succ']
        omega
      rw [hdiv a, hdiv b]
      have ha : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hb : b % 2 < 2 := Nat.mod_lt b (by omega)
      omega
    cases t with
    | empty =>
      by_cases hk : k % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [MaskTrie.set, MaskTrie.get, hk, hj, beq_self_eq_true, ↓reduceIte,
          maskTrie_get_set_iff d, hmod_split, true_and]
      · have hjb : (j % 2 == 0) = false := beq_false_of_ne hj
        simp only [MaskTrie.set, MaskTrie.get, hk, hjb, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hmod_split]
        constructor
        · intro h; cases h
        · rintro (⟨h1, _⟩ | h2)
          · exact absurd h1 (by omega)
          · cases h2
      · have hkb : (k % 2 == 0) = false := beq_false_of_ne hk
        simp only [MaskTrie.set, MaskTrie.get, hkb, hj, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hmod_split]
        constructor
        · intro h; cases h
        · rintro (⟨h1, _⟩ | h2)
          · exact absurd h1 (by omega)
          · cases h2
      · have hkb : (k % 2 == 0) = false := beq_false_of_ne hk
        have hjb : (j % 2 == 0) = false := beq_false_of_ne hj
        have hmod1 : k % 2 = j % 2 := by omega
        simp only [MaskTrie.set, MaskTrie.get, hkb, hjb, Bool.false_eq_true, ↓reduceIte,
          maskTrie_get_set_iff d, hmod_split, hmod1, true_and]
    | leaf =>
      simp only [MaskTrie.set, MaskTrie.get, or_true]
    | node l r =>
      by_cases hk : k % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [MaskTrie.set, MaskTrie.get, hk, hj, beq_self_eq_true, ↓reduceIte,
          maskTrie_get_set_iff d, hmod_split, true_and]
      · have hjb : (j % 2 == 0) = false := beq_false_of_ne hj
        simp only [MaskTrie.set, MaskTrie.get, hk, hjb, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hmod_split]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨h1, _⟩ | h2)
          · omega
          · exact h2
      · have hkb : (k % 2 == 0) = false := beq_false_of_ne hk
        simp only [MaskTrie.set, MaskTrie.get, hkb, hj, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hmod_split]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨h1, _⟩ | h2)
          · omega
          · exact h2
      · have hkb : (k % 2 == 0) = false := beq_false_of_ne hk
        have hjb : (j % 2 == 0) = false := beq_false_of_ne hj
        have hmod1 : k % 2 = j % 2 := by omega
        simp only [MaskTrie.set, MaskTrie.get, hkb, hjb, Bool.false_eq_true, ↓reduceIte,
          maskTrie_get_set_iff d, hmod_split, hmod1, true_and]

/-- **Master Soundness of `checkTriangular1820`:**
If all nodes referenced in `revOrder` vanish on `quadYCoeffs r F`, all guards are nonzero,
and `checkTriangular1820 bank guards revOrder = true`, then `F = 0`! -/
theorem deg4_eq_zero_of_checkTriangular1820 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {c : ℕ → K} {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    {bank : NodeBank} {numNodes : ℕ}
    (hbank : ∀ j < numNodes, linEval c (extY (quadYCoeffs r F)) (bank.get j) = 0)
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hbound : ∀ e ∈ revOrder, e.2.1 < numNodes)
    (htri : checkTriangular1820 bank guards revOrder = true) :
    F = 0 := by
  have hgo_sound : ∀ (ord : List (ℕ × ℕ × ℤ × List ℕ)) (t0 t1 : MaskTrie),
      (∀ e ∈ ord, e.2.1 < numNodes) →
      (∀ j < 1820, MaskTrie.get 11 t0 j = true → extY (quadYCoeffs r F) j = 0) →
      checkTriangular1820Go bank guards ord t0 = some t1 →
      ∀ j < 1820, MaskTrie.get 11 t1 j = true → extY (quadYCoeffs r F) j = 0 := by
    intro ord
    induction ord with
    | nil =>
      intro t0 t1 _ ht0 heq
      simp only [checkTriangular1820Go, Option.some.injEq] at heq
      subst heq; exact ht0
    | cons entry rest ih =>
      rcases entry with ⟨col, nodeIdx, intC, gExps⟩
      intro t0 t1 hbl ht0 heq
      unfold checkTriangular1820Go at heq
      dsimp only at heq
      split_ifs at heq with hrowOk
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.any_eq_true, List.all_eq_true, beq_iff_eq] at hrowOk
      obtain ⟨⟨⟨hcol, hnz⟩, ⟨⟨pcol, ppoly⟩, hpmem, hpcol, hppoly⟩⟩, hall⟩ := hrowOk
      subst hpcol
      have hint_ne : intC ≠ 0 := fun h0 ↦ by rw [h0] at hnz; simp [izero] at hnz
      have hu_ne := eval_buildUnitPoly_ne_zero' hguards hint_ne gExps
      have hrow0 : linEval c (extY (quadYCoeffs r F)) (bank.get nodeIdx) = 0 :=
        hbank nodeIdx (hbl _ (List.mem_cons_self ..))
      have hsplit : ∀ (row : LinRow),
          (∀ p ∈ row, if p.1 = pcol then pbeq p.2 (buildUnitPoly guards intC gExps) = true
                    else MaskTrie.get 11 t0 p.1 = true) →
          linEval c (extY (quadYCoeffs r F)) row =
            ((row.countP (fun p ↦ p.1 == pcol) : ℕ) : K) *
              (FPoly.eval (buildUnitPoly guards intC gExps) c *
                extY (quadYCoeffs r F) pcol) := by
        intro row
        induction row with
        | nil => intro _; simp [linEval]
        | cons t ts iht =>
          intro hts
          have ht := hts t (List.mem_cons_self ..)
          have hrest' := iht (fun p hp ↦ hts p (List.mem_cons_of_mem t hp))
          rw [linEval_cons, hrest', List.countP_cons]
          by_cases htc : t.1 = pcol
          · simp only [htc, ite_true] at ht
            simp only [htc, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, eq_of_pbeq ht]
            ring
          · simp only [htc, ite_false] at ht
            have ht0_val : extY (quadYCoeffs r F) t.1 = 0 := by
              by_cases hlt : t.1 < 1820
              · exact ht0 t.1 hlt ht
              · simp [extY, hlt]
            simp only [beq_false_of_ne htc, Bool.false_eq_true, ite_false, ht0_val, mul_zero,
              zero_add, add_zero]
      have hcnt_pos : 0 < (bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) :=
        List.countP_pos_iff.mpr ⟨(pcol, ppoly), hpmem, beq_self_eq_true _⟩
      have hmul0 := hsplit (bank.get nodeIdx) (fun p hp ↦ by
        have h := hall p hp
        by_cases hpc : p.1 = pcol
        · simp only [hpc, ite_true] at h ⊢; exact h
        · simp only [hpc, ite_false] at h ⊢; exact h)
      rw [hrow0] at hmul0
      have hcnt_ne : (((bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcnt_pos)
      have hpcol0 : extY (quadYCoeffs r F) pcol = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul0.symm).resolve_left hcnt_ne)).resolve_left hu_ne
      refine ih (MaskTrie.set 11 t0 pcol) t1
        (fun e he ↦ hbl e (List.mem_cons_of_mem _ he)) (fun j hj hget ↦ ?_) heq
      rw [maskTrie_get_set_iff] at hget
      rcases hget with hmod | hold
      · have hjeq : pcol = j := by
          have h1 : pcol % 2 ^ 11 = pcol := Nat.mod_eq_of_lt (by omega)
          have h2 : j % 2 ^ 11 = j := Nat.mod_eq_of_lt (by omega)
          omega
        rwa [← hjeq]
      · exact ht0 j hj hold
  unfold checkTriangular1820 at htri
  cases hgo : checkTriangular1820Go bank guards revOrder .empty with
  | none => rw [hgo] at htri; simp at htri
  | some dead =>
    rw [hgo] at htri
    have hempty : ∀ d j, MaskTrie.get d .empty j = false := fun d ↦ by
      induction d with
      | zero => intro j; simp [MaskTrie.get]
      | succ d _ => intro j; simp [MaskTrie.get]
    have hdead := hgo_sound revOrder .empty dead hbound (fun _ _ h ↦ by simp [hempty] at h) hgo
    have hall_dead := checkAll1820InTrie_sound dead 1820 htri
    refine homogSqPart_four_eq_zero_of_quadYCoeffs_eq_zero hr hF fun k ↦ ?_
    have hk := hdead k.val k.isLt (hall_dead k.val k.isLt)
    simpa [extY, k.isLt] using hk

/-- **Master Sharded Certificate Theorem for Degree-4 Torus Charts:**
Combines `checkDeg4Coverage`, `checkDeg4InitChunk`, `checkStepChunk`, and `checkTriangular1820`
into a single one-line call per chart! -/
theorem torus_deg4_of_cert {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {s : K} (hs : s ≠ 0)
    {rSymRatio rSymFull : Fin 4 → FPoly} {c : ℕ → K}
    (hrRatio : ∀ i : Fin 4, FPoly.eval (rSymRatio i) c = s * r i)
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    {bank : NodeBank} {nInit totalNodes : ℕ}
    {initChunks : List (List Deg4InitSpec)}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hcov : checkDeg4Coverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkDeg4InitChunk bank rSymRatio rSymFull guards ch = true)
    (hrFull : ∀ ch ∈ initChunks, ∀ sp ∈ ch,
      sp.isPolar4 = true → ∀ i : Fin 4, FPoly.eval (rSymFull i) c = r i)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangular1820 bank guards revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    F = 0 := by
  simp only [checkDeg4Coverage, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨hinit_range, hstep_range⟩ := hcov
  have hbank_lt : ∀ idx, idx < totalNodes →
      linEval c (extY (quadYCoeffs r F)) (bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases hi : idx < nInit
      · have hmem : idx ∈ initChunks.flatMap (·.map Deg4InitSpec.targetIdx) := by
          rw [hinit_range]; exact List.mem_range.mpr hi
        rw [List.mem_flatMap] at hmem
        obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'
        obtain ⟨sp, hsp, rfl⟩ := hmem'
        exact linEval_bank_get_of_checkDeg4InitChunk hr hs hrRatio hguards hF hdef
          (hinit ch hch) hsp (hrFull ch hch sp hsp)
      · have hge : nInit ≤ idx := Nat.not_lt.mp hi
        have hmem : idx ∈ stepChunks.flatMap (·.map BankStep.targetIdx) := by
          rw [hstep_range, List.mem_map]
          exact ⟨idx - nInit, List.mem_range.mpr (by omega), by omega⟩
        rw [List.mem_flatMap] at hmem
        obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'
        obtain ⟨st, hst, hst_eq⟩ := hmem'
        have hok := List.all_eq_true.mp (hsteps ch hch) st hst
        rw [← hst_eq]
        exact linEval_bank_get_of_checkBankStep hguards (fun j hj ↦ ih j (by omega) (by omega)) hok
  exact deg4_eq_zero_of_checkTriangular1820 hr hguards hF hbank_lt hbound htri

/-! ## 6. Coordinate-reversal (`Fin.rev`) symmetry transfer for `homogSqPart 4` -/

/-- Exact coordinate-reversal transfer (`Fin.rev`): reduces `r` to `r ∘ Fin.rev` for `homogSqPart 4`. -/
theorem torus_deg4_of_rev {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (hrev : ∀ (F' : MvPolynomial (Vertex 4) K),
      homogSqPart 4 F' = F' →
      (∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) F' e face = 0) →
      F' = 0) :
    F = 0 := by
  let eV : Vertex 4 ≃ Vertex 4 := ⟨revV4, revV4, revV4_revV4, revV4_revV4⟩
  let F' : MvPolynomial (Vertex 4) K := MvPolynomial.rename eV F
  have hhom_ren : ∀ d : ℕ, homogSqPart d F' = MvPolynomial.rename eV (homogSqPart d F) := by
    intro d
    classical
    unfold homogSqPart
    rw [map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map eV.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S1 _ S2 _ h; ext u; have := congrArg (eV u ∈ ·) h; simpa [Finset.mem_map] using this
    · intro T hT; refine ⟨T.map eV.symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext u; simp [eV]
    · intro S _; rw [map_mul, rename_C, map_prod]; congr 1
      · have hcoeff : F'.coeff (sqExp S) = F.coeff (sqExp (S.map eV.toEmbedding)) := by
          have hsq' : ∀ u, sqExp S (eV u) = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) (eV u) := by
            intro u; rw [Finsupp.mapDomain_apply_of_injective eV.injective, sqExp_apply, sqExp_apply]; simp [eV]
          have hsq_eq : sqExp S = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) := by
            ext u; have := hsq' (eV u); simpa [eV] using this
          rw [hsq_eq, MvPolynomial.coeff_rename_mapDomain _ eV.injective]
        exact congrArg C hcoeff
      · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun u _ ↦ by simp [eV]
  have hF' : homogSqPart 4 F' = F' := by rw [hhom_ren 4, hF]
  -- Transfer `consecDefect` under `Fin.rev`!
  -- Wait: `revV5 (vtx5 w)` maps lower/upper face `i` to face `i.rev` and reverses `r` to `r ∘ Fin.rev`!
  let rev32 (w : Fin 32) : Fin 32 := vtx5Bit (fun j : Fin 5 ↦ vtx5 w j.rev)
  have hrev32_invol : ∀ w : Fin 32, rev32 (rev32 w) = w := by decide +kernel
  have hrev32_insertBit : ∀ (v : Fin 16) (i : Fin 5) (b : Bool),
      rev32 (insertBit v i b) = insertBit (revBit v) i.rev b := by decide +kernel
  have hrev32_init : ∀ a : Fin 26, (initIdxOpt (rev32 (initBit a))).isSome = true := by decide +kernel
  let revInit (a : Fin 26) : Fin 26 :=
    match initIdxOpt (rev32 (initBit a)) with | some b => b | none => 0
  have hrevInit_spec : ∀ a : Fin 26, initBit (revInit a) = rev32 (initBit a) := by
    intro a
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrev32_init a)
    have h1 : revInit a = b := by simp [revInit, hb]
    rw [h1, (initIdxOpt_some_iff _ _).mp hb]
  have hdef' : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) F' e face = 0 := by
    intro e face
    let eRev : Fin 26 → K := fun a ↦ e (revInit a)
    have hlin_face_consec : ∀ (x : Fin 32 → K) (f : Fin 4),
        (∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc true)) -
        (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ true)) +
        r f * ((∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc false)) -
               (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ false))) = 0 := by
      intro x f
      have hrewrite : ∀ (i : Fin 5) (b : Bool),
          ∑ v : Fin 16, segreGrad r v * x (insertBit v i b) =
            ∑ w : Fin 32, (if vtx5 w i = b then segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) else 0) * x w := by
        intro i b
        symm
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        let e : Fin 16 ↪ Fin 32 := ⟨fun v ↦ insertBit v i b, fun v1 v2 h ↦ by
          have h5 := congrArg vtx5 h
          have hv : ∀ v : Fin 16, Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := fun v ↦ by
            rw [vtx_insertBit_eq']; simp
          exact vtxEquiv.injective (show vtx v1 = vtx v2 by rw [← hv v1, ← hv v2, h5])⟩
        have hv5_inv : ∀ w : Fin 32, vtx5Bit (vtx5 w) = w := by decide +kernel
        have hv5_inj : Function.Injective vtx5 := Function.LeftInverse.injective hv5_inv
        have hdom : Finset.univ.filter (fun w : Fin 32 ↦ vtx5 w i = b) = Finset.univ.map e := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hw; refine ⟨vtxBit (Fin.removeNth i (vtx5 w)), ?_⟩
            apply hv5_inj
            change vtx5 (insertBit (vtxBit (Fin.removeNth i (vtx5 w))) i b) = vtx5 w
            rw [vtx_insertBit_eq', vtx_vtxBit]
            ext j; by_cases hj : j = i
            · subst hj; simp [hw]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
          · rintro ⟨v, rfl⟩
            change vtx5 (insertBit v i b) i = b
            rw [vtx_insertBit_eq']; simp
        rw [hdom, Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hv : Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := by rw [vtx_insertBit_eq']; simp
        change segreGrad r (vtxBit (Fin.removeNth i (vtx5 (insertBit v i b)))) * x (insertBit v i b) =
          segreGrad r v * x (insertBit v i b)
        rw [hv, vtxBit_vtx]
      rw [hrewrite f.castSucc true, hrewrite f.succ true, hrewrite f.castSucc false, hrewrite f.succ false]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hcoeff : (if vtx5 w f.castSucc = true then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
          (if vtx5 w f.succ = true then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0) +
          r f * ((if vtx5 w f.castSucc = false then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
                 (if vtx5 w f.succ = false then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0)) = 0 := by
        have hseg_rem : ∀ (i : Fin 5), segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) =
            ∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦ by
          unfold segreGrad; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [vtx_vtxBit]; rfl
        rw [hseg_rem, hseg_rem]
        have hother : ∀ j : Fin 4, j ≠ f → f.castSucc.succAbove j = f.succ.succAbove j := by
          revert f; decide
        have hsplit : ∀ (i : Fin 5),
            (∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then (1 : K) else r j) =
            (if vtx5 w (i.succAbove f) = true then 1 else r f) *
            ∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦
          (Finset.mul_prod_erase _ _ (Finset.mem_univ f)).symm
        rw [hsplit f.castSucc, hsplit f.succ]
        have hprod_eq :
            (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.castSucc.succAbove j) = true then (1 : K) else r j) =
            (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.succ.succAbove j) = true then 1 else r j) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
        rw [hprod_eq, show f.castSucc.succAbove f = f.succ by simp [Fin.succAbove],
            show f.succ.succAbove f = f.castSucc by simp [Fin.succAbove]]
        cases vtx5 w f.castSucc <;> cases vtx5 w f.succ <;> simp <;> ring
      linear_combination x w * hcoeff
    have hupper_all : ∀ i : Fin 5, ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v i true) = 0 := by
      have hstep : ∀ f : Fin 4,
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.castSucc true) =
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.succ true) := fun f ↦ by
        have hc := hlin_face_consec (linSolTorus r eRev) f
        rw [linSolTorus_lower_face r eRev f.castSucc, linSolTorus_lower_face r eRev f.succ] at hc
        linear_combination hc
      have h0 := linSolTorus_upper0_face r eRev
      have h1 := (hstep 0).symm.trans h0
      have h2 := (hstep 1).symm.trans h1
      have h3 := (hstep 2).symm.trans h2
      have h4 := (hstep 3).symm.trans h3
      intro i; fin_cases i <;> assumption
    have hseg_comp_rev : ∀ v : Fin 16, segreGrad (r ∘ Fin.rev) v = segreGrad r (revBit v) := fun v ↦ by
      unfold segreGrad
      refine Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
      have hv : vtx (revBit v) j.rev = vtx v j := by revert v j; decide +kernel
      simp [hv]
    have hsol_rev : ∀ w : Fin 32, linSolTorus (r ∘ Fin.rev) e w = linSolTorus r eRev (rev32 w) := by
      have huniq := linSolTorus_unique (r := r ∘ Fin.rev) (x := fun w ↦ linSolTorus r eRev (rev32 w))
        (fun j ↦ by
          have hl := linSolTorus_lower_face r eRev j.rev
          rw [← hl]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev])
        (by
          have hu4 := hupper_all 4
          rw [← hu4]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev]
          rfl)
      have he_eq : (fun a ↦ linSolTorus r eRev (rev32 (initBit a))) = e := by
        funext a
        rw [← hrevInit_spec a, linSolTorus_init]
        simp only [eRev]
        have hinv : revInit (revInit a) = a := by
          apply initBit_injective
          rw [hrevInit_spec, hrevInit_spec, hrev32_invol]
        rw [hinv]
      rw [he_eq] at huniq
      intro w; exact (congrFun huniq w).symm
    have heval_rev : ∀ (i : Fin 5) (b : Bool),
        eval (faceEval (linSolTorus (r ∘ Fin.rev) e) i b) F' =
        eval (faceEval (linSolTorus r eRev) i.rev b) F := by
      intro i b
      simp only [F', eval_rename]
      refine congrArg (fun fn ↦ eval fn F) ?_
      funext v
      simp only [Function.comp_apply, faceEval, eV, Equiv.coe_fn_mk, hsol_rev, hrev32_insertBit]
      have hbit_all : ∀ u : Fin 16, revBit (vtxBit (revV4 (vtx u))) = u := by decide +kernel
      have hbit : revBit (vtxBit (revV4 v)) = vtxBit v := by
        conv_lhs => rw [← vtx_vtxBit v]
        exact hbit_all (vtxBit v)
      rw [hbit]
    have h0 := hdef eRev face.rev
    unfold consecDefect at h0 ⊢
    dsimp only at h0 ⊢
    rw [heval_rev, heval_rev, heval_rev, heval_rev]
    have hc1 : ∀ f : Fin 4, f.castSucc.rev = f.rev.succ := by decide
    have hc2 : ∀ f : Fin 4, f.succ.rev = f.rev.castSucc := by decide
    rw [hc1 face, hc2 face]
    simp only [Function.comp_apply]
    linear_combination -h0
  have hF'0 : F' = 0 := hrev F' hF' hdef'
  exact MvPolynomial.rename_injective eV eV.injective (by simpa [F'] using hF'0)

end IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4
