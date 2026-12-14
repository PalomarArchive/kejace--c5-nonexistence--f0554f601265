module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDagEngine

/-!
# Degree-2 Pair Gauge-Fixing and Polarized `NodeBank` Engine (`PairDeg2Engine`)

Provides:
1. `PairDeg2GaugeFixed Flo Fup`: vanishing of the 6 gauge-fixed quadratic coefficients
   `{lo(0,1), lo(0,3), lo(1,3), lo(3,7), lo(7,15), up(7,15)}` (columns `[0, 2, 16, 45, 91, 211]`).
2. `exists_mobiusLevel6_gaugeFixed`: explicit closed-form 6-level Möbius gauge `c : Fin 6 → K`
   (working for ALL `r ∈ (Kˣ)⁴` with zero matrices!) achieving `PairDeg2GaugeFixed`.
3. `pairDeg2PolarRow rSub face a b`: exact symbolic polarized degree-2 pair defect row (240 cols)
   and its 1-line polarization soundness `linEval_pairDeg2PolarRow_eq_zero` via
   `D(e_a + e_b) - D(e_a) - D(e_b) = 0` (uniform for `a = b` and `a ≠ b`!).
4. `pair_deg2_eq_zero_of_cert`: master degree-2 chart rigidity theorem.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. 6-Level Möbius Gauge-Fixing (`PairDeg2GaugeFixed`) -/

/-- The 6 gauge-fixed quadratic columns `{lo(0,1), lo(0,3), lo(1,3), lo(3,7), lo(7,15), up(7,15)}`. -/
def d2FreeCols : List ℕ := [0, 2, 16, 45, 91, 211]

/-- Predicate asserting that the 6 gauge-fixed degree-2 coefficients vanish on `(Flo, Fup)`. -/
def PairDeg2GaugeFixed {K : Type*} [CommRing K] (Flo Fup : MvPolynomial (Vertex 4) K) : Prop :=
  Flo.coeff (sqExp ({vtx 0, vtx 1} : Finset (Vertex 4))) = 0 ∧
  Flo.coeff (sqExp ({vtx 0, vtx 3} : Finset (Vertex 4))) = 0 ∧
  Flo.coeff (sqExp ({vtx 1, vtx 3} : Finset (Vertex 4))) = 0 ∧
  Flo.coeff (sqExp ({vtx 3, vtx 7} : Finset (Vertex 4))) = 0 ∧
  Flo.coeff (sqExp ({vtx 7, vtx 15} : Finset (Vertex 4))) = 0 ∧
  Fup.coeff (sqExp ({vtx 7, vtx 15} : Finset (Vertex 4))) = 0

private theorem coeff_homogSqPart_two_pair {K : Type*} [CommRing K] (P : MvPolynomial (Vertex 4) K)
    {u v : Vertex 4} (huv : u ≠ v) :
    (homogSqPart 2 P).coeff (sqExp ({u, v} : Finset (Vertex 4))) =
      P.coeff (sqExp ({u, v} : Finset (Vertex 4))) := by
  classical
  unfold homogSqPart
  rw [coeff_sum, Finset.sum_eq_single ({u, v} : Finset (Vertex 4))]
  · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro S _ hne
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
  · intro hnot; exfalso; apply hnot
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩

private theorem coeff_single_eq_eval_pderiv {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    P.coeff (sqExp ({v} : Finset (Vertex 4))) = eval 0 (pderiv v P) := by
  rw [eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]; simp [sqExp]

/-- **Explicit 6-Level Möbius Gauge Normalization (ALL `r ∈ (Kˣ)⁴`):**
For any multiaffine pair `(Plo, Pup)` vanishing at `0` with common Segre gradient `segreGrad r`,
there exists `c : Fin 6 → K` whose 6-level Möbius transform zeroes all 6 gauge-fixed quadratic
coefficients! -/
theorem exists_mobiusLevel6_gaugeFixed {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hLo0 : eval 0 Plo = 0) (hUp0 : eval 0 Pup = 0)
    (hLoG : ∀ v, eval 0 (pderiv v Plo) = segreGrad r (vtxBit v))
    (hUpG : ∀ v, eval 0 (pderiv v Pup) = segreGrad r (vtxBit v)) :
    ∃ c : Fin 6 → K,
      PairDeg2GaugeFixed
        (homogSqPart 2 (mobiusLevel (levelLo c) Plo))
        (homogSqPart 2 (mobiusLevel (levelUp c) Pup)) := by
  let g0 := segreGrad r 0
  let g1 := segreGrad r 1
  let g3 := segreGrad r 3
  let g7 := segreGrad r 7
  let g15 := segreGrad r 15
  have hg0 : g0 ≠ 0 := pSegreGrad_ne_zero hr 0
  have hg1 : g1 ≠ 0 := pSegreGrad_ne_zero hr 1
  have hg3 : g3 ≠ 0 := pSegreGrad_ne_zero hr 3
  have hg7 : g7 ≠ 0 := pSegreGrad_ne_zero hr 7
  let a01 := Plo.coeff (sqExp ({vtx 0, vtx 1} : Finset (Vertex 4)))
  let a03 := Plo.coeff (sqExp ({vtx 0, vtx 3} : Finset (Vertex 4)))
  let a13 := Plo.coeff (sqExp ({vtx 1, vtx 3} : Finset (Vertex 4)))
  let a37 := Plo.coeff (sqExp ({vtx 3, vtx 7} : Finset (Vertex 4)))
  let a7f := Plo.coeff (sqExp ({vtx 7, vtx 15} : Finset (Vertex 4)))
  let b7f := Pup.coeff (sqExp ({vtx 7, vtx 15} : Finset (Vertex 4)))
  let c0 : K := (-g3 * a01 - g1 * a03 + g0 * a13) / (2 * g1 * g3)
  let c1 : K := (-a01 - c0 * g1) / g0
  let c2 : K := (-a03 - c0 * g3) / g0
  let c3 : K := (-a37 - c2 * g7) / g3
  let c4 : K := (-a7f - c3 * g15) / g7
  let c5 : K := (-b7f - c4 * g15) / g7
  let c : Fin 6 → K := ![c0, c1, c2, c3, c4, c5]
  have hw0 : weight (vtx 0) = 0 := by decide
  have hw1 : weight (vtx 1) = 1 := by decide
  have hw3 : weight (vtx 3) = 2 := by decide
  have hw7 : weight (vtx 7) = 3 := by decide
  have hw15 : weight (vtx 15) = 4 := by decide
  have hlo_w : ∀ (u : Fin 16), levelLo c (vtx u) = c ⟨weight (vtx u), by
      have : weight (vtx u) ≤ 4 := by unfold weight; exact (Finset.card_le_univ _).trans (by decide)
      omega⟩ := fun _ ↦ rfl
  have hup_w : ∀ (u : Fin 16), levelUp c (vtx u) = c ⟨weight (vtx u) + 1, by
      have : weight (vtx u) ≤ 4 := by unfold weight; exact (Finset.card_le_univ _).trans (by decide)
      omega⟩ := fun _ ↦ rfl
  have hlo0 : levelLo c (vtx 0) = c0 := by rw [hlo_w]; simp [hw0, c]
  have hlo1 : levelLo c (vtx 1) = c1 := by rw [hlo_w]; simp [hw1, c]
  have hlo3 : levelLo c (vtx 3) = c2 := by rw [hlo_w]; simp [hw3, c]
  have hlo7 : levelLo c (vtx 7) = c3 := by rw [hlo_w]; simp [hw7, c]
  have hlo15 : levelLo c (vtx 15) = c4 := by rw [hlo_w]; simp [hw15, c]
  have hup7 : levelUp c (vtx 7) = c4 := by rw [hup_w]; simp [hw7, c]
  have hup15 : levelUp c (vtx 15) = c5 := by rw [hup_w]; simp [hw15, c]
  have hgl : ∀ u : Fin 16, Plo.coeff (sqExp ({vtx u} : Finset (Vertex 4))) = segreGrad r u := fun u ↦ by
    rw [coeff_single_eq_eval_pderiv, hLoG, vtxBit_vtx]
  have hgu : ∀ u : Fin 16, Pup.coeff (sqExp ({vtx u} : Finset (Vertex 4))) = segreGrad r u := fun u ↦ by
    rw [coeff_single_eq_eval_pderiv, hUpG, vtxBit_vtx]
  have hne : ∀ u v : Fin 16, u ≠ v → vtx u ≠ vtx v := fun u v h ↦ vtx_injective.ne h
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_homogSqPart_two_pair _ (hne 0 1 (by decide)),
      coeff_mobiusLevel_pair _ hLo0 (hne 0 1 (by decide)), hlo0, hlo1, hgl 0, hgl 1]
    change a01 + c1 * g0 + c0 * g1 = 0
    dsimp only [c1]; field_simp; ring
  · rw [coeff_homogSqPart_two_pair _ (hne 0 3 (by decide)),
      coeff_mobiusLevel_pair _ hLo0 (hne 0 3 (by decide)), hlo0, hlo3, hgl 0, hgl 3]
    change a03 + c2 * g0 + c0 * g3 = 0
    dsimp only [c2]; field_simp; ring
  · rw [coeff_homogSqPart_two_pair _ (hne 1 3 (by decide)),
      coeff_mobiusLevel_pair _ hLo0 (hne 1 3 (by decide)), hlo1, hlo3, hgl 1, hgl 3]
    change a13 + c2 * g1 + c1 * g3 = 0
    dsimp only [c1, c2, c0]; field_simp; ring
  · rw [coeff_homogSqPart_two_pair _ (hne 3 7 (by decide)),
      coeff_mobiusLevel_pair _ hLo0 (hne 3 7 (by decide)), hlo3, hlo7, hgl 3, hgl 7]
    change a37 + c3 * g3 + c2 * g7 = 0
    dsimp only [c3]; field_simp; ring
  · rw [coeff_homogSqPart_two_pair _ (hne 7 15 (by decide)),
      coeff_mobiusLevel_pair _ hLo0 (hne 7 15 (by decide)), hlo7, hlo15, hgl 7, hgl 15]
    change a7f + c4 * g7 + c3 * g15 = 0
    dsimp only [c4]; field_simp; ring
  · rw [coeff_homogSqPart_two_pair _ (hne 7 15 (by decide)),
      coeff_mobiusLevel_pair _ hUp0 (hne 7 15 (by decide)), hup7, hup15, hgu 7, hgu 15]
    change b7f + c5 * g7 + c4 * g15 = 0
    dsimp only [c5]; field_simp; ring

/-! ## 2. Indexing the 120 pairs (`240` pair columns) & `pairDeg2PolarRow` -/

/-- All 120 strictly increasing pairs `(u, v)` in `Fin 16` in lexicographic order. -/
def allPairsList : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun u ↦
    (List.finRange 16).filterMap fun v ↦ if u < v then some (u, v) else none

theorem allPairsList_length : allPairsList.length = 120 := by decide +kernel

/-- The `k`-th strictly increasing pair `(u, v)` in `Fin 16`. -/
def pairOf (k : Fin 120) : Fin 16 × Fin 16 :=
  allPairsList[k.val]'(by rw [allPairsList_length]; exact k.isLt)

/-- O(1) lexicographic index in `0..119` for `0 ≤ u < v < 16`. -/
def pairIdxSorted (u v : ℕ) : ℕ :=
  (120 - (16 - u) * (15 - u) / 2) + (v - u - 1)

private def checkAllPairsIdx : Bool :=
  let rec go (idx : ℕ) : List (Fin 16 × Fin 16) → Bool
    | [] => idx == 120
    | (u, v) :: rest => decide (u < v) && (pairIdxSorted u.val v.val == idx) && go (idx + 1) rest
  go 0 allPairsList

private theorem allPairsIdx_ok : checkAllPairsIdx = true := by decide +kernel

theorem pairOf_spec (k : Fin 120) :
    (pairOf k).1 < (pairOf k).2 ∧ pairIdxSorted (pairOf k).1.val (pairOf k).2.val = k.val := by
  have hgo : ∀ (ls : List (Fin 16 × Fin 16)) (idx : ℕ), checkAllPairsIdx.go idx ls = true →
      ∀ (j : ℕ) (hj : j < ls.length), (ls[j]'hj).1 < (ls[j]'hj).2 ∧
        pairIdxSorted (ls[j]'hj).1.val (ls[j]'hj).2.val = idx + j := by
    intro ls
    induction ls with
    | nil => intro _ _ j hj; simp at hj
    | cons p rest ih =>
      intro idx hok j hj
      simp only [checkAllPairsIdx.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      cases j with
      | zero => exact ⟨hok.1.1, by simpa using hok.1.2⟩
      | succ j' =>
        have h := ih (idx + 1) hok.2 j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have h := hgo allPairsList 0 allPairsIdx_ok k.val (by rw [allPairsList_length]; exact k.isLt)
  simpa [pairOf] using h

private theorem pairOf_free_vals :
    pairOf 0 = (0, 1) ∧ pairOf 2 = (0, 3) ∧ pairOf 16 = (1, 3) ∧
    pairOf 45 = (3, 7) ∧ pairOf 91 = (7, 15) := by decide +kernel

/-- Coefficient vector `pairCoeffs2 Flo Fup : ℕ → K` (`0..119 = Flo`, `120..239 = Fup`). -/
noncomputable def pairCoeffs2 {K : Type*} [CommRing K]
    (Flo Fup : MvPolynomial (Vertex 4) K) (k : ℕ) : K :=
  if h1 : k < 120 then
    let p := pairOf ⟨k, h1⟩
    Flo.coeff (sqExp ({vtx p.1, vtx p.2} : Finset (Vertex 4)))
  else if h2 : k < 240 then
    let p := pairOf ⟨k - 120, by omega⟩
    Fup.coeff (sqExp ({vtx p.1, vtx p.2} : Finset (Vertex 4)))
  else 0

theorem pairCoeffs2_free_zero {K : Type*} [CommRing K]
    {Flo Fup : MvPolynomial (Vertex 4) K} (hgf : PairDeg2GaugeFixed Flo Fup) :
    ∀ col ∈ d2FreeCols, pairCoeffs2 Flo Fup col = 0 := by
  obtain ⟨h01, h03, h13, h37, h7f, hu7f⟩ := hgf
  obtain ⟨hp0, hp2, hp16, hp45, hp91⟩ := pairOf_free_vals
  intro col hcol
  simp only [d2FreeCols, List.mem_cons, List.not_mem_nil, or_false] at hcol
  rcases hcol with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pairCoeffs2, hp0, hp2, hp16, hp45, hp91, h01, h03, h13, h37, h7f, hu7f]

theorem homogSqPart_two_eq_sum_pairs {K : Type*} [CommRing K] (P : MvPolynomial (Vertex 4) K) :
    homogSqPart 2 P = ∑ k : Fin 120,
      C (P.coeff (sqExp ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset (Vertex 4)))) *
        (X (vtx (pairOf k).1) * X (vtx (pairOf k).2)) := by
  classical
  unfold homogSqPart
  let f : Fin 120 → Finset (Vertex 4) := fun k ↦ {vtx (pairOf k).1, vtx (pairOf k).2}
  have hf_ne : ∀ k : Fin 120, vtx (pairOf k).1 ≠ vtx (pairOf k).2 := fun k ↦
    vtx_injective.ne (ne_of_lt (pairOf_spec k).1)
  have hf_inj : Function.Injective f := by
    intro k1 k2 heq
    have hlt1 := (pairOf_spec k1).1; have hlt2 := (pairOf_spec k2).1
    have h1 := (congrArg (vtx (pairOf k1).1 ∈ ·) heq).mp (by simp [f])
    have h2 := (congrArg (vtx (pairOf k1).2 ∈ ·) heq).mp (by simp [f])
    simp only [f, Finset.mem_insert, Finset.mem_singleton, vtx_injective.eq_iff] at h1 h2
    have hp : pairOf k1 = pairOf k2 := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exfalso; rw [h1a] at hlt1; rw [h2a] at hlt1; exact lt_irrefl _ hlt1
      · exact Prod.ext h1a h2b
      · exfalso; rw [h1b] at hlt1; rw [h2a] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; rw [h1b] at hlt1; rw [h2b] at hlt1; exact lt_irrefl _ hlt1
    have hi1 := (pairOf_spec k1).2; have hi2 := (pairOf_spec k2).2
    rw [hp] at hi1; exact Fin.ext (hi1.symm.trans hi2)
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 2).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ, show Fintype.card (Vertex 4) = 16 by decide]; decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 2 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (hf_ne k)⟩) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; rw [Finset.prod_pair (hf_ne k)]

/-- Symbolic 5-cube linear solution `linSolTorus r (e_a) w` for arbitrary `rSub : Fin 4 → FPoly`! -/
def linSolSymOfCache (gc : Vec16 FPoly) (a : Fin 26) : Fin 32 → FPoly :=
  let l1v := Vec5.ofFn (L1Fast gc (basisInt a))
  let t1 := T1Fast0 gc (basisInt a) l1v
  fun w ↦
    match initIdxOptFast w with
    | some idx => if idx == a then [(1, [])] else []
    | none => if w == 31 then t1 else l1v.get (missBitFast w)

/-- Exact symbolic polarized degree-2 pair defect row (cols `0..119 = Flo`, `120..239 = Fup`)! -/
def pairDeg2PolarRow (rSub : Fin 4 → FPoly) (face : Fin 4) (a b : Fin 26) : LinRow :=
  let gc := gradCache rSub
  let xa := linSolSymOfCache gc a
  let xb := linSolSymOfCache gc b
  let rk := rSub face
  let lo0a := Vec16.ofFn fun v ↦ xa (insertBitFast v face.castSucc false)
  let lo0b := Vec16.ofFn fun v ↦ xb (insertBitFast v face.castSucc false)
  let lo1a := Vec16.ofFn fun v ↦ xa (insertBitFast v face.succ false)
  let lo1b := Vec16.ofFn fun v ↦ xb (insertBitFast v face.succ false)
  let up0a := Vec16.ofFn fun v ↦ xa (insertBitFast v face.castSucc true)
  let up0b := Vec16.ofFn fun v ↦ xb (insertBitFast v face.castSucc true)
  let up1a := Vec16.ofFn fun v ↦ xa (insertBitFast v face.succ true)
  let up1b := Vec16.ofFn fun v ↦ xb (insertBitFast v face.succ true)
  let mkLo (ls : List (Fin 120 × Fin 16 × Fin 16)) : LinRow :=
    ls.foldr (fun (k, u, v) acc ↦
      let pLo := fastPmul rk (padd
        (padd (fastPmul (lo0a.get u) (lo0b.get v)) (fastPmul (lo0b.get u) (lo0a.get v)))
        (pscale (-1, []) (padd (fastPmul (lo1a.get u) (lo1b.get v)) (fastPmul (lo1b.get u) (lo1a.get v)))))
      if fpolyEmpty pLo then acc else (k.val, pLo) :: acc) []
  let mkUp (ls : List (Fin 120 × Fin 16 × Fin 16)) : LinRow :=
    ls.foldr (fun (k, u, v) acc ↦
      let pUp := padd
        (padd (fastPmul (up0a.get u) (up0b.get v)) (fastPmul (up0b.get u) (up0a.get v)))
        (pscale (-1, []) (padd (fastPmul (up1a.get u) (up1b.get v)) (fastPmul (up1b.get u) (up1a.get v))))
      if fpolyEmpty pUp then acc else (120 + k.val, pUp) :: acc) []
  let indexed := (List.finRange 120).map fun k ↦ (k, pairOf k)
  mkLo indexed ++ mkUp indexed

theorem eval_linSolSymOfCache {K : Type*} [CommRing K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hrSub : ∀ i, FPoly.eval (rSub i) c = r i) (a : Fin 26) (w : Fin 32) :
    FPoly.eval (linSolSymOfCache (gradCache rSub) a w) c =
      linSolTorus r (fun idx ↦ if idx = a then 1 else 0) w := by
  have hgc : ∀ u : Fin 16, FPoly.eval ((gradCache rSub).get u) c = segreGrad r u := fun u ↦ by
    simp only [gradCache, Vec16.get_ofFn, eval_segreGradSym]
    rw [show (fun i ↦ FPoly.eval (rSub i) c) = r from funext hrSub]
  have hbi : ∀ idx : Fin 26, (basisInt a idx : K) = if idx = a then 1 else 0 := fun idx ↦ by
    unfold basisInt; split_ifs <;> simp
  have hfin15 : fin15List = (List.finRange 15).map (fun v : Fin 15 ↦ (⟨v.val, by omega⟩ : Fin 16)) := by
    decide +kernel
  have hsum15 : ∀ (f : Fin 16 → K),
      ((List.finRange 15).map fun v : Fin 15 ↦ f ⟨v.val, by omega⟩).sum =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := fun f ↦ by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_bij (fun (v : Fin 15) _ ↦ (⟨v.val, by omega⟩ : Fin 16)) ?_ ?_ ?_ ?_
    · intro v _; refine Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro x _ y _ h; exact Fin.ext (Fin.mk.inj h)
    · intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      exact ⟨⟨x.val, by have := x.isLt; have : x.val ≠ 15 := fun h ↦ hx (Fin.ext h); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hL1 : ∀ j : Fin 5,
      FPoly.eval (L1Fast (gradCache rSub) (basisInt a) j) c = L1 r (fun idx ↦ if idx = a then 1 else 0) j := by
    intro j; unfold L1Fast L1
    rw [eval_pscale, eval_psum, List.map_map, hfin15, List.map_map]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    congr 1
    have hmap : ((List.finRange 15).map fun v : Fin 15 ↦
        FPoly.eval (match initIdxOptFast (insertBitFast ⟨v.val, by omega⟩ j false) with
          | some idx => if izero (basisInt a idx) = true then [] else pscale (basisInt a idx, []) ((gradCache rSub).get ⟨v.val, by omega⟩)
          | none => []) c) =
        (List.finRange 15).map fun v : Fin 15 ↦
          segreGrad r ⟨v.val, by omega⟩ *
            match initIdxOpt (insertBit ⟨v.val, by omega⟩ j false) with
            | some idx => if idx = a then 1 else 0 | none => 0 := by
      refine List.map_congr_left fun v _ ↦ ?_
      rw [initIdxOptFast_eq, insertBitFast_eq]
      cases initIdxOpt (insertBit ⟨v.val, by omega⟩ j false) with
      | none => simp [FPoly.eval]
      | some idx =>
        dsimp only
        by_cases hz : basisInt a idx = 0
        · rw [hz, show izero 0 = true from rfl, ite_eq_left rfl, ← hbi idx, hz]
          simp [FPoly.eval]
        · have hiz : izero (basisInt a idx) = false := by simp [izero, hz]
          simp only [hiz, Bool.false_eq_true, ite_false, eval_pscale, hgc, ← hbi idx, FMono.eval_nil]
          ring
    exact (congrArg List.sum hmap).trans (hsum15 fun v ↦
      segreGrad r v * match initIdxOpt (insertBit v j false) with
        | some idx => if idx = a then 1 else 0 | none => 0)
  have hT1 : FPoly.eval (T1Fast0 (gradCache rSub) (basisInt a) (Vec5.ofFn (L1Fast (gradCache rSub) (basisInt a)))) c =
      T1 r (fun idx ↦ if idx = a then 1 else 0) 0 := by
    unfold T1Fast0 T1
    rw [eval_pscale, eval_psum, List.map_map, hfin15, List.map_map]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    congr 1
    have hne31 : ∀ v : Fin 15, insertBit ⟨v.val, by omega⟩ 0 true ≠ 31 := by decide +kernel
    have hmap : ((List.finRange 15).map fun v : Fin 15 ↦
        FPoly.eval (fastPmul ((gradCache rSub).get ⟨v.val, by omega⟩)
          (z1Fast (basisInt a) (Vec5.ofFn (L1Fast (gradCache rSub) (basisInt a))) []
            (insertBitFast ⟨v.val, by omega⟩ 0 true))) c) =
        (List.finRange 15).map fun v : Fin 15 ↦
          segreGrad r ⟨v.val, by omega⟩ * z1Val r (fun idx ↦ if idx = a then 1 else 0) 0 (insertBit ⟨v.val, by omega⟩ 0 true) := by
      refine List.map_congr_left fun v _ ↦ ?_
      unfold z1Fast z1Val
      dsimp only
      rw [eval_fastPmul, hgc, initIdxOptFast_eq, insertBitFast_eq]
      cases hopt : initIdxOpt (insertBit ⟨v.val, by omega⟩ 0 true) with
      | none =>
        rw [ite_eq_right (hne31 v), ite_eq_right (hne31 v), missBitFast_eq _ (hne31 v) hopt, Vec5.get_ofFn, hL1]
      | some idx =>
        dsimp only
        by_cases hz : basisInt a idx = 0
        · rw [hz, show izero 0 = true from rfl, ite_eq_left rfl, ← hbi idx, hz]
          simp [FPoly.eval]
        · have hiz : izero (basisInt a idx) = false := by simp [izero, hz]
          simp [hiz, ← hbi idx, FPoly.eval, FMono.eval]
    exact (congrArg List.sum hmap).trans (hsum15 fun v ↦
      segreGrad r v * z1Val r (fun idx ↦ if idx = a then 1 else 0) 0 (insertBit v 0 true))
  unfold linSolSymOfCache linSolTorus z1Val
  dsimp only
  rw [initIdxOptFast_eq]
  cases hopt : initIdxOpt w with
  | some idx =>
    by_cases hia : idx = a
    · subst hia; simp [FPoly.eval, FMono.eval]
    · simp [beq_false_of_ne hia, hia, FPoly.eval]
  | none =>
    by_cases h31 : w = 31
    · subst h31; simp [hT1]
    · simp [beq_false_of_ne h31, h31, missBitFast_eq w h31 hopt, Vec5.get_ofFn, hL1]

private theorem linSolTorus_add {K : Type*} [CommRing K] (r : Fin 4 → K)
    (e1 e2 : Fin 26 → K) (w : Fin 32) :
    linSolTorus r (e1 + e2) w = linSolTorus r e1 w + linSolTorus r e2 w := by
  have hu := linSolTorus_unique (r := r) (x := fun w ↦ linSolTorus r e1 w + linSolTorus r e2 w)
    (fun j ↦ by
      simp only [mul_add, Finset.sum_add_distrib, linSolTorus_lower_face, add_zero])
    (by
      simp only [mul_add, Finset.sum_add_distrib, linSolTorus_upper0_face, add_zero])
  have hinit : (fun a : Fin 26 ↦ linSolTorus r e1 (initBit a) + linSolTorus r e2 (initBit a)) = e1 + e2 := by
    funext a; simp [linSolTorus_init]
  rw [hinit] at hu
  exact (congrFun hu w).symm

/-- **Soundness of `pairDeg2PolarRow`:** via 1-line polarization `D(e_a + e_b) - D(e_a) - D(e_b) = 0`! -/
theorem linEval_pairDeg2PolarRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (face : Fin 4) (a b : Fin 26) :
    linEval c (pairCoeffs2 Flo Fup) (pairDeg2PolarRow rSub face a b) = 0 := by
  let ea : Fin 26 → K := fun idx ↦ if idx = a then 1 else 0
  let eb : Fin 26 → K := fun idx ↦ if idx = b then 1 else 0
  let xa : Fin 32 → K := linSolTorus r ea
  let xb : Fin 32 → K := linSolTorus r eb
  have hpol_eval : ∀ (P : MvPolynomial (Vertex 4) K), homogSqPart 2 P = P →
      ∀ (i : Fin 5) (side : Bool),
        eval (faceEval (linSolTorus r (ea + eb)) i side) P -
        eval (faceEval xa i side) P - eval (faceEval xb i side) P =
        ∑ k : Fin 120, P.coeff (sqExp ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset (Vertex 4))) *
          (xa (insertBit (pairOf k).1 i side) * xb (insertBit (pairOf k).2 i side) +
           xb (insertBit (pairOf k).1 i side) * xa (insertBit (pairOf k).2 i side)) := by
    intro P hP i side
    conv_lhs => rw [← hP, homogSqPart_two_eq_sum_pairs]
    simp only [map_sum, map_mul, eval_C, eval_X, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [faceEval, vtxBit_vtx, linSolTorus_add]; ring
  have h0_ab := hdef (ea + eb) face
  have h0_a := hdef ea face
  have h0_b := hdef eb face
  have hcomb : (pairConsecDefect r Flo Fup (ea + eb) face -
      pairConsecDefect r Flo Fup ea face - pairConsecDefect r Flo Fup eb face) = 0 := by
    rw [h0_ab, h0_a, h0_b]; ring
  unfold pairConsecDefect at hcomb; dsimp only at hcomb
  have hre : (eval (faceEval (linSolTorus r (ea + eb)) face.castSucc true) Fup -
      eval (faceEval (linSolTorus r (ea + eb)) face.succ true) Fup +
      r face * (eval (faceEval (linSolTorus r (ea + eb)) face.castSucc false) Flo -
        eval (faceEval (linSolTorus r (ea + eb)) face.succ false) Flo)) -
    (eval (faceEval xa face.castSucc true) Fup - eval (faceEval xa face.succ true) Fup +
      r face * (eval (faceEval xa face.castSucc false) Flo - eval (faceEval xa face.succ false) Flo)) -
    (eval (faceEval xb face.castSucc true) Fup - eval (faceEval xb face.succ true) Fup +
      r face * (eval (faceEval xb face.castSucc false) Flo - eval (faceEval xb face.succ false) Flo)) =
    ((eval (faceEval (linSolTorus r (ea + eb)) face.castSucc true) Fup -
        eval (faceEval xa face.castSucc true) Fup - eval (faceEval xb face.castSucc true) Fup) -
     (eval (faceEval (linSolTorus r (ea + eb)) face.succ true) Fup -
        eval (faceEval xa face.succ true) Fup - eval (faceEval xb face.succ true) Fup)) +
    r face * ((eval (faceEval (linSolTorus r (ea + eb)) face.castSucc false) Flo -
        eval (faceEval xa face.castSucc false) Flo - eval (faceEval xb face.castSucc false) Flo) -
     (eval (faceEval (linSolTorus r (ea + eb)) face.succ false) Flo -
        eval (faceEval xa face.succ false) Flo - eval (faceEval xb face.succ false) Flo)) := by ring
  rw [hre, hpol_eval Fup hUp face.castSucc true, hpol_eval Fup hUp face.succ true,
      hpol_eval Flo hLo face.castSucc false, hpol_eval Flo hLo face.succ false] at hcomb
  -- Now show `linEval c (pairCoeffs2 Flo Fup) (pairDeg2PolarRow rSub face a b)` equals LHS of `hcomb`!
  unfold pairDeg2PolarRow
  have hlinApp : ∀ (r1 r2 : LinRow),
      linEval c (pairCoeffs2 Flo Fup) (r1 ++ r2) =
      linEval c (pairCoeffs2 Flo Fup) r1 + linEval c (pairCoeffs2 Flo Fup) r2 := fun r1 r2 ↦ by
    induction r1 with
    | nil => simp [linEval]
    | cons t ts ih => rw [List.cons_append, linEval_cons, linEval_cons, ih, add_assoc]
  rw [hlinApp]
  have hite : ∀ (col : ℕ) (p : FPoly) (acc : LinRow),
      linEval c (pairCoeffs2 Flo Fup) (if fpolyEmpty p then acc else (col, p) :: acc) =
        FPoly.eval p c * pairCoeffs2 Flo Fup col + linEval c (pairCoeffs2 Flo Fup) acc := by
    intro col p acc
    split_ifs with he
    · rw [eval_eq_zero_of_fpolyEmpty he c, zero_mul, zero_add]
    · exact linEval_cons ..
  have hfoldLo : ∀ (ls : List (Fin 120 × Fin 16 × Fin 16)),
      linEval c (pairCoeffs2 Flo Fup) (ls.foldr (fun (k, u, v) acc ↦
        let gc := gradCache rSub
        let xas := linSolSymOfCache gc a
        let xbs := linSolSymOfCache gc b
        let lo0a := Vec16.ofFn fun v ↦ xas (insertBitFast v face.castSucc false)
        let lo0b := Vec16.ofFn fun v ↦ xbs (insertBitFast v face.castSucc false)
        let lo1a := Vec16.ofFn fun v ↦ xas (insertBitFast v face.succ false)
        let lo1b := Vec16.ofFn fun v ↦ xbs (insertBitFast v face.succ false)
        let pLo := fastPmul (rSub face) (padd
          (padd (fastPmul (lo0a.get u) (lo0b.get v)) (fastPmul (lo0b.get u) (lo0a.get v)))
          (pscale (-1, []) (padd (fastPmul (lo1a.get u) (lo1b.get v)) (fastPmul (lo1b.get u) (lo1a.get v)))))
        if fpolyEmpty pLo then acc else (k.val, pLo) :: acc) []) =
      (ls.map fun (k, u, v) ↦
        r face * (xa (insertBit u face.castSucc false) * xb (insertBit v face.castSucc false) +
                  xb (insertBit u face.castSucc false) * xa (insertBit v face.castSucc false) -
                 (xa (insertBit u face.succ false) * xb (insertBit v face.succ false) +
                  xb (insertBit u face.succ false) * xa (insertBit v face.succ false))) *
          pairCoeffs2 Flo Fup k.val).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons item rest ih =>
      rcases item with ⟨k, u, v⟩
      rw [List.foldr_cons, List.map_cons, List.sum_cons, hite, ih]
      simp only [eval_fastPmul, eval_padd, eval_pscale, Vec16.get_ofFn, insertBitFast_eq,
        eval_linSolSymOfCache hrSub, hrSub, FMono.eval_nil, Int.cast_neg, Int.cast_one]
      ring
  have hfoldUp : ∀ (ls : List (Fin 120 × Fin 16 × Fin 16)),
      linEval c (pairCoeffs2 Flo Fup) (ls.foldr (fun (k, u, v) acc ↦
        let gc := gradCache rSub
        let xas := linSolSymOfCache gc a
        let xbs := linSolSymOfCache gc b
        let up0a := Vec16.ofFn fun v ↦ xas (insertBitFast v face.castSucc true)
        let up0b := Vec16.ofFn fun v ↦ xbs (insertBitFast v face.castSucc true)
        let up1a := Vec16.ofFn fun v ↦ xas (insertBitFast v face.succ true)
        let up1b := Vec16.ofFn fun v ↦ xbs (insertBitFast v face.succ true)
        let pUp := padd
          (padd (fastPmul (up0a.get u) (up0b.get v)) (fastPmul (up0b.get u) (up0a.get v)))
          (pscale (-1, []) (padd (fastPmul (up1a.get u) (up1b.get v)) (fastPmul (up1b.get u) (up1a.get v))))
        if fpolyEmpty pUp then acc else (120 + k.val, pUp) :: acc) []) =
      (ls.map fun (k, u, v) ↦
        (xa (insertBit u face.castSucc true) * xb (insertBit v face.castSucc true) +
         xb (insertBit u face.castSucc true) * xa (insertBit v face.castSucc true) -
        (xa (insertBit u face.succ true) * xb (insertBit v face.succ true) +
         xb (insertBit u face.succ true) * xa (insertBit v face.succ true))) *
          pairCoeffs2 Flo Fup (120 + k.val)).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons item rest ih =>
      rcases item with ⟨k, u, v⟩
      rw [List.foldr_cons, List.map_cons, List.sum_cons, hite, ih]
      simp only [eval_fastPmul, eval_padd, eval_pscale, Vec16.get_ofFn, insertBitFast_eq,
        eval_linSolSymOfCache hrSub, FMono.eval_nil, Int.cast_neg, Int.cast_one]
      ring
  rw [hfoldLo, hfoldUp, List.map_map, List.map_map, ← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Finset.sum_add_distrib]
  have hpc_lo : ∀ k : Fin 120, pairCoeffs2 Flo Fup k.val =
      Flo.coeff (sqExp ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset (Vertex 4))) := fun k ↦ by
    unfold pairCoeffs2; rw [dite_eq_left k.isLt]
  have hpc_up : ∀ k : Fin 120, pairCoeffs2 Flo Fup (120 + k.val) =
      Fup.coeff (sqExp ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset (Vertex 4))) := fun k ↦ by
    unfold pairCoeffs2
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hk : (⟨120 + k.val - 120, by omega⟩ : Fin 120) = k := Fin.ext (show 120 + k.val - 120 = k.val by omega)
    rw [hk]
  rw [← hcomb, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hpc_lo k, hpc_up k]; ring

/-- **Master Degree-2 Chart Rigidity Theorem:** -/
theorem pair_deg2_eq_zero_of_cert {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    {nInit totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {initChunks : List (List (ℕ × (Fin 4 × Fin 26 × Fin 26) × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards
      (fun s ↦ pairDeg2PolarRow rSub s.1 s.2.1 s.2.2) ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree 240 bank guards d2FreeCols revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    Flo = 0 ∧ Fup = 0 := by
  have hall := eq_zero_of_bankCert
    (initRow := fun s : Fin 4 × Fin 26 × Fin 26 ↦ pairDeg2PolarRow rSub s.1 s.2.1 s.2.2)
    hguards (pairCoeffs2_free_zero hgf)
    (fun s ↦ linEval_pairDeg2PolarRow_eq_zero hrSub hLo hUp hdef s.1 s.2.1 s.2.2)
    hcov hinit hsteps htri hbound
  constructor
  · rw [← hLo, homogSqPart_two_eq_sum_pairs]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hall k.val (by omega)
    unfold pairCoeffs2 at hk; rw [dite_eq_left k.isLt] at hk
    rw [hk, map_zero, zero_mul]
  · rw [← hUp, homogSqPart_two_eq_sum_pairs]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hall (120 + k.val) (by omega)
    unfold pairCoeffs2 at hk; rw [dite_eq_right (by omega), dite_eq_left (by omega)] at hk
    have hkeq : (⟨120 + k.val - 120, by omega⟩ : Fin 120) = k := Fin.ext (Nat.add_sub_cancel_left 120 k.val)
    rw [hkeq] at hk
    rw [hk, map_zero, zero_mul]

end IntegrableSystems.BHCC.GlobalO1Branch1
