module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusLinearFaces
public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-!
# Pure-kernel `ZMod 3` block & degree-2 verification bridge for `defectEven`

Reuses `AllMinusAllDeg.ZMod3Engine`, `AllMinusAllDeg.BlockVerify`, and `AllMinusAllDeg.FaceBridge`
directly, changing only the upper-face sign (`combineDefectBS N fli fl0 fu0 fui` computes
`fli - fl0 + fui - fu0`!) to verify:
1. `block_injective_even_of_chunks`: harmonic `C₂ × C₂` blocks for `defectEven` (`d = 3..8`).
2. `block_injective_even_withF0Deg3_of_chunks`: degree-3 `(+, +)` block extended with `F0_deg3`
   whose mod-3 evaluation is `e_3(f_even) + e_3(f_odd)`.
3. `deg2Even_injective_of_chunks`: `119 × 119` mod-3 invertibility on the 119 pairs other than
   `(0, 1)`, proving `ker(defectEven)` on `V 2 K` is spanned by `elemSymSigned 2`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-! ## Exact integer `defectEven` evaluators and chunk checkers -/

/-- Exact integer `defectEven` of a symmetrized pair-product: `li - l0 + ui - u0`. -/
def defectEvenSymPairsZ (eR eA : Int) (pairs : List (Nat × Nat)) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  let li := linLowerFaceZ pt faceIdx
  let l0 := linLowerFaceZ pt 0
  let ui := linUpperFaceZ pt lowTops faceIdx
  let u0 := linUpperFaceZ pt lowTops 0
  evalSymPairsZ eR eA pairs li - evalSymPairsZ eR eA pairs l0 +
  evalSymPairsZ eR eA pairs ui - evalSymPairsZ eR eA pairs u0

/-- Check a chunk of points for `defectEven` (`combineDefectBS N fli fl0 fu0 fui`). -/
def checkPointChunkEven (N : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat)) (flipMask : Nat)
    (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let allOnes4 := (1 <<< (4 * N)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  let evalF := fun face ↦
    combineSymBS N negR negA (evalFaceMasks allOnes4 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsZ pt
    let fl0 := evalF (linLowerFaceZ pt 0)
    let fu0 := evalF (linUpperFaceZ pt lowTops 0)
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let fli := evalF (linLowerFaceZ pt faceIdx)
      let fui := evalF (linUpperFaceZ pt lowTops faceIdx)
      let row := combineDefectBS N fli fl0 fu0 fui
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem checkPointChunkEven_sound {N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hchk : checkPointChunkEven N negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) (j : Fin N) :
    ∑ k : Fin N,
      ((defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkEven, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  have hrow := hchk (pt, sfs) hmem (rowIdx, faceIdx, q) hsf
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hrow
  have hface : ∀ face : List Int,
      let v := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 face) pms 0 flipMask)
      BSValid N v ∧ ∀ k < N,
        bsGet v k = (evalSymPairsZ (signInt negR) (signInt negA) (basis.getD k []) face : ZMod 3) := by
    intro face
    have h0 := evalFaceMasks_eq_evalPairsZ hpms face 0 (by decide)
    have h1 := evalFaceMasks_eq_evalPairsZ hpms face 1 (by decide)
    have h2 := evalFaceMasks_eq_evalPairsZ hpms face 2 (by decide)
    have h3 := evalFaceMasks_eq_evalPairsZ hpms face 3 (by decide)
    have hv4 : BSValid (4 * N) (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) :=
      (h0 0 hNpos).1
    refine ⟨bsValid_combineSymBS negR negA hv4, fun k hk ↦ ?_⟩
    rw [bsGet_combineSymBS negR negA hv4 hk]
    have e0 := (h0 k hk).2
    have e1 := (h1 k hk).2
    have e2 := (h2 k hk).2
    have e3 := (h3 k hk).2
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e0 e1
    rw [e0, e1, e2, e3]
    simp only [evalSymPairsZ, symPairs, symMask4, signInt, Int.cast_add, Int.cast_mul]
    cases negR <;> cases negA <;> simp
  set lowTops := linLowerTopsZ pt
  set fli := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linLowerFaceZ pt faceIdx)) pms 0 flipMask)
  set fl0 := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linLowerFaceZ pt 0)) pms 0 flipMask)
  set fui := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linUpperFaceZ pt lowTops faceIdx)) pms 0 flipMask)
  set fu0 := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linUpperFaceZ pt lowTops 0)) pms 0 flipMask)
  have hli := hface (linLowerFaceZ pt faceIdx)
  have hl0 := hface (linLowerFaceZ pt 0)
  have hui := hface (linUpperFaceZ pt lowTops faceIdx)
  have hu0 := hface (linUpperFaceZ pt lowTops 0)
  set row := combineDefectBS N fli fl0 fu0 fui
  have hrow_valid : BSValid N row := bsValid_combineDefectBS hli.1 hl0.1 hu0.1 hui.1
  have hdot := row_dot_eq_delta hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hbit := bsGet_combineDefectBS hli.1 hl0.1 hu0.1 hui.1 k.isLt
  rw [hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hu0.2 k.val k.isLt, hui.2 k.val k.isLt] at hbit
  change _ = bsGet row k.val
  rw [hbit]
  simp only [defectEvenSymPairsZ, lowTops, Int.cast_add, Int.cast_sub]
  ring

/-- Master harmonic block injectivity theorem for `defectEven` over ANY `[Field K] [CharZero K]`. -/
theorem block_injective_even_of_chunks {N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkEven N negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N, (defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N := by
    have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
  let B : Matrix (Fin N) (Fin N) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := by
      have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
      rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt, List.getElem?_range i.isLt] at h1
      simpa [hr_def] using h1
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hdot := checkPointChunkEven_sound hNpos hN hsmall hpms hb (hchunks ch hch) hpt hsf j
    simpa only [M, B, hpt_eq, hface_eq, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1.1 hok.1.2 hok.2

/-! ## Degree-3 `F0_deg3` column for `defectEven` -/

/-- Exact `ZMod 3` evaluator for `F0_deg3` on a packed face: `e_3(f_even) + e_3(f_odd)`. -/
def evalF0Deg3FaceMod3 (fBits : Nat) : ZMod 3 :=
  let rec go (v : Nat) (e1p e2p e3p e1m e2m e3m : ZMod 3) : ZMod 3 :=
    match v with
    | 0 => e3p + e3m
    | v' + 1 =>
      let fv : ZMod 3 := (((fBits >>> (2 * v')) &&& 3 : Nat) : ZMod 3)
      if g4MaskZ v' == 1 then
        go v' (e1p + fv) (e2p + e1p * fv) (e3p + e2p * fv) e1m e2m e3m
      else
        go v' e1p e2p e3p (e1m + fv) (e2m + e1m * fv) (e3m + e2m * fv)
  go 16 0 0 0 0 0 0

/-- Exact integer `F0_deg3` evaluation on `face : List Int`. -/
def evalF0Deg3FaceZ (face : List Int) : Int :=
  ∑ S ∈ (Finset.range 16).powersetCard 3,
    (7 * (∑ T ∈ S.powersetCard 2, ∏ u ∈ T, g4MaskZ u) + 1) * (∏ v ∈ S, face.getD v 0)

/-- Exact integer `defectEven` of `F0_deg3` at `(pt, faceIdx)`. -/
def defectEvenF0Deg3Z (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  evalF0Deg3FaceZ (linLowerFaceZ pt faceIdx) - evalF0Deg3FaceZ (linLowerFaceZ pt 0) +
  evalF0Deg3FaceZ (linUpperFaceZ pt lowTops faceIdx) - evalF0Deg3FaceZ (linUpperFaceZ pt lowTops 0)

/-- Mod-3 `defectEven` of `F0_deg3` at `(pt, faceIdx)`. -/
def defectEvenF0Deg3Mod3 (pt : List Int) (faceIdx : Nat) : ZMod 3 :=
  let lowTops := linLowerTopsZ pt
  evalF0Deg3FaceMod3 (packFaceMod3 (linLowerFaceZ pt faceIdx)) -
  evalF0Deg3FaceMod3 (packFaceMod3 (linLowerFaceZ pt 0)) +
  evalF0Deg3FaceMod3 (packFaceMod3 (linUpperFaceZ pt lowTops faceIdx)) -
  evalF0Deg3FaceMod3 (packFaceMod3 (linUpperFaceZ pt lowTops 0))

private theorem elemSym_insert_step {R : Type*} [CommRing R] (f : Nat → R) (A : Finset Nat)
    {n : Nat} (hn : n ∉ A) (k : Nat) :
    ∑ S ∈ (insert n A).powersetCard (k + 1), ∏ v ∈ S, f v =
      (∑ S ∈ A.powersetCard (k + 1), ∏ v ∈ S, f v) +
        f n * ∑ S ∈ A.powersetCard k, ∏ v ∈ S, f v := by
  have hpart : (insert n A).powersetCard (k + 1) =
      A.powersetCard (k + 1) ∪ (A.powersetCard k).image (insert n) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard⟩
      by_cases hmem : n ∈ S
      · right
        refine ⟨S.erase n, ⟨?_, by rw [Finset.card_erase_of_mem hmem, hcard]; simp⟩,
          Finset.insert_erase hmem⟩
        intro x hx
        have h1 := hsub (Finset.mem_of_mem_erase hx)
        rcases Finset.mem_insert.mp h1 with rfl | hxA
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · exact hxA
      · left
        refine ⟨fun x hx ↦ ?_, hcard⟩
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxA
        · exact absurd hx hmem
        · exact hxA
    · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
      · exact ⟨hsub.trans (Finset.subset_insert n A), hcard⟩
      · have hnot : n ∉ T := fun h ↦ hn (hsub h)
        exact ⟨Finset.insert_subset_insert n hsub, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
  rw [hpart, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hnot : n ∉ T := fun h ↦ hn ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert hnot]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : n ∉ T₁ := fun h ↦ hn ((Finset.mem_powersetCard.mp hT₁).1 h)
      have h2 : n ∉ T₂ := fun h ↦ hn ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (Finset.erase · n) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hn ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))

theorem evalF0Deg3FaceZ_mod3 (face : List Int) :
    (evalF0Deg3FaceZ face : ZMod 3) = evalF0Deg3FaceMod3 (packFaceMod3 face) := by
  let f : Nat → ZMod 3 := fun v ↦ (face.getD v 0 : ZMod 3)
  let ev (n : Nat) : Finset Nat := (Finset.range n).filter (fun v ↦ g4MaskZ v == 1)
  let od (n : Nat) : Finset Nat := (Finset.range n).filter (fun v ↦ !(g4MaskZ v == 1))
  have hgo : ∀ (n : Nat), n ≤ 16 →
      ∀ (e1p e2p e3p e1m e2m e3m : ZMod 3),
        evalF0Deg3FaceMod3.go (packFaceMod3 face) n e1p e2p e3p e1m e2m e3m =
          (e3p + e2p * (∑ S ∈ (ev n).powersetCard 1, ∏ v ∈ S, f v) +
            e1p * (∑ S ∈ (ev n).powersetCard 2, ∏ v ∈ S, f v) +
            ∑ S ∈ (ev n).powersetCard 3, ∏ v ∈ S, f v) +
          (e3m + e2m * (∑ S ∈ (od n).powersetCard 1, ∏ v ∈ S, f v) +
            e1m * (∑ S ∈ (od n).powersetCard 2, ∏ v ∈ S, f v) +
            ∑ S ∈ (od n).powersetCard 3, ∏ v ∈ S, f v) := by
    intro n
    induction n with
    | zero =>
      intro _ e1p e2p e3p e1m e2m e3m
      have hev : ev 0 = ∅ := rfl
      have hod : od 0 = ∅ := rfl
      have hp1 : (∅ : Finset Nat).powersetCard 1 = ∅ := rfl
      have hp2 : (∅ : Finset Nat).powersetCard 2 = ∅ := rfl
      have hp3 : (∅ : Finset Nat).powersetCard 3 = ∅ := rfl
      simp [evalF0Deg3FaceMod3.go, hev, hod, hp1, hp2, hp3]
    | succ n ih =>
      intro hn e1p e2p e3p e1m e2m e3m
      simp only [evalF0Deg3FaceMod3.go]
      have hfv : (((packFaceMod3 face >>> (2 * n)) &&& 3 : Nat) : ZMod 3) = f n :=
        faceGet_packFaceMod3_zmod3 face n (by omega)
      rw [hfv]
      have hnot_ev : n ∉ ev n := by simp [ev]
      have hnot_od : n ∉ od n := by simp [od]
      cases hg : (g4MaskZ n == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega)]
        have hev_eq : ev (n + 1) = ev n := by
          ext x; simp only [ev, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hx, hgx⟩
            refine ⟨?_, hgx⟩
            by_cases hxn : x = n
            · subst hxn; rw [hg] at hgx; exact Bool.noConfusion hgx
            · omega
          · rintro ⟨hx, hgx⟩; exact ⟨by omega, hgx⟩
        have hod_eq : od (n + 1) = insert n (od n) := by
          ext x; simp only [od, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hgx⟩
            by_cases hxn : x = n
            · left; exact hxn
            · right; exact ⟨by omega, hgx⟩
          · rintro (rfl | ⟨hx, hgx⟩)
            · exact ⟨by omega, by simp [hg]⟩
            · exact ⟨by omega, hgx⟩
        rw [hev_eq, hod_eq, elemSym_insert_step f (od n) hnot_od 0,
          elemSym_insert_step f (od n) hnot_od 1, elemSym_insert_step f (od n) hnot_od 2]
        have hp0 : ∑ S ∈ (od n).powersetCard 0, ∏ v ∈ S, f v = 1 := by simp
        rw [hp0]; ring
      · simp only [↓reduceIte]
        rw [ih (by omega)]
        have hod_eq : od (n + 1) = od n := by
          ext x; simp only [od, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hx, hgx⟩
            refine ⟨?_, hgx⟩
            by_cases hxn : x = n
            · subst hxn; simp [hg] at hgx
            · omega
          · rintro ⟨hx, hgx⟩; exact ⟨by omega, hgx⟩
        have hev_eq : ev (n + 1) = insert n (ev n) := by
          ext x; simp only [ev, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hgx⟩
            by_cases hxn : x = n
            · left; exact hxn
            · right; exact ⟨by omega, hgx⟩
          · rintro (rfl | ⟨hx, hgx⟩)
            · exact ⟨by omega, hg⟩
            · exact ⟨by omega, hgx⟩
        rw [hod_eq, hev_eq, elemSym_insert_step f (ev n) hnot_ev 0,
          elemSym_insert_step f (ev n) hnot_ev 1, elemSym_insert_step f (ev n) hnot_ev 2]
        have hp0 : ∑ S ∈ (ev n).powersetCard 0, ∏ v ∈ S, f v = 1 := by simp
        rw [hp0]; ring
  have h16 := hgo 16 le_rfl 0 0 0 0 0 0
  simp only [zero_add, zero_mul] at h16
  change (evalF0Deg3FaceZ face : ZMod 3) = evalF0Deg3FaceMod3.go (packFaceMod3 face) 16 0 0 0 0 0 0
  rw [h16]
  have hdisj : Disjoint ((ev 16).powersetCard 3) ((od 16).powersetCard 3) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.mp h2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1a := (Finset.mem_filter.mp (hsub1 ha)).2
    have h2a := (Finset.mem_filter.mp (hsub2 ha)).2
    simp [h1a] at h2a
  rw [← Finset.sum_union hdisj]
  have hsub_u : (ev 16).powersetCard 3 ∪ (od 16).powersetCard 3 ⊆ (Finset.range 16).powersetCard 3 := by
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · rcases Finset.mem_powersetCard.mp h1 with ⟨hs, hc⟩
      exact Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hc⟩
    · rcases Finset.mem_powersetCard.mp h2 with ⟨hs, hc⟩
      exact Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hc⟩
  unfold evalF0Deg3FaceZ
  push_cast
  have hcoeff : ∀ S ∈ (Finset.range 16).powersetCard 3,
      ((7 : ZMod 3) * (∑ T ∈ S.powersetCard 2, ∏ u ∈ T, (g4MaskZ u : ZMod 3)) + 1) =
        if S ∈ (ev 16).powersetCard 3 ∪ (od 16).powersetCard 3 then 1 else 0 := by
    intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha16 : a < 16 := Finset.mem_range.mp (hsub (by simp))
    have hb16 : b < 16 := Finset.mem_range.mp (hsub (by simp))
    have hc16 : c < 16 := Finset.mem_range.mp (hsub (by simp))
    have hpow : ({a, b, c} : Finset Nat).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
      ext U
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hc⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
        have hx := hs (Finset.mem_insert_self x {y})
        have hy := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; left; rfl
        · left; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · right; right; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hab⟩
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hac⟩
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hbc⟩
    have hne1 : ({a, b} : Finset Nat) ≠ {a, c} := fun h ↦ by
      have hm : b ∈ ({a, c} : Finset Nat) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hab rfl; exact hbc rfl
    have hne2 : ({a, b} : Finset Nat) ≠ {b, c} := fun h ↦ by
      have hm : a ∈ ({b, c} : Finset Nat) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hab rfl; exact hac rfl
    have hne3 : ({a, c} : Finset Nat) ≠ {b, c} := fun h ↦ by
      have hm : a ∈ ({b, c} : Finset Nat) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hab rfl; exact hac rfl
    rw [hpow, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton, Finset.prod_pair hab, Finset.prod_pair hac, Finset.prod_pair hbc]
    have hg_cases : ∀ m, g4MaskZ m = 1 ∨ g4MaskZ m = -1 := fun m ↦ by
      unfold g4MaskZ; split_ifs <;> simp
    have hmem_u : ({a, b, c} : Finset Nat) ∈ (ev 16).powersetCard 3 ∪ (od 16).powersetCard 3 ↔
        (g4MaskZ a = 1 ∧ g4MaskZ b = 1 ∧ g4MaskZ c = 1) ∨
        (g4MaskZ a = -1 ∧ g4MaskZ b = -1 ∧ g4MaskZ c = -1) := by
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, ev, od, Finset.mem_filter, Finset.mem_range,
        ha16, hb16, hc16, true_and, hcard, and_true, beq_iff_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      rcases hg_cases a with ha | ha <;> rcases hg_cases b with hb | hb <;> rcases hg_cases c with hc | hc <;>
        simp [ha, hb, hc]
    rcases hg_cases a with ha | ha <;> rcases hg_cases b with hb | hb <;> rcases hg_cases c with hc | hc
    · rw [ite_eq_left (hmem_u.mpr (Or.inl ⟨ha, hb, hc⟩)), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_right (by rw [hmem_u]; simp [ha, hb, hc]), ha, hb, hc]; decide
    · rw [ite_eq_left (hmem_u.mpr (Or.inr ⟨ha, hb, hc⟩)), ha, hb, hc]; decide
  calc ∑ S ∈ (Finset.range 16).powersetCard 3,
        (7 * (∑ T ∈ S.powersetCard 2, ∏ u ∈ T, (g4MaskZ u : ZMod 3)) + 1) * ∏ v ∈ S, f v
      = ∑ S ∈ (Finset.range 16).powersetCard 3,
          (if S ∈ (ev 16).powersetCard 3 ∪ (od 16).powersetCard 3 then (1 : ZMod 3) else 0) * ∏ v ∈ S, f v :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hcoeff S hS]
    _ = ∑ S ∈ (ev 16).powersetCard 3 ∪ (od 16).powersetCard 3, ∏ v ∈ S, f v := by
        rw [← Finset.sum_subset hsub_u]
        · refine Finset.sum_congr rfl fun S hS ↦ by simp [hS]
        · intro S _ hnot; simp [hnot]

theorem defectEvenF0Deg3Z_mod3 (pt : List Int) (faceIdx : Nat) :
    (defectEvenF0Deg3Z pt faceIdx : ZMod 3) = defectEvenF0Deg3Mod3 pt faceIdx := by
  simp only [defectEvenF0Deg3Z, defectEvenF0Deg3Mod3, Int.cast_add, Int.cast_sub, evalF0Deg3FaceZ_mod3]

def checkPointChunkEvenWithF0Deg3 (N0 : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat))
    (flipMask : Nat) (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := N0 + 1
  let allOnes4 := (1 <<< (4 * N0)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  let evalF := fun face ↦
    combineSymBS N0 negR negA (evalFaceMasks allOnes4 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsZ pt
    let l0 := linLowerFaceZ pt 0
    let u0 := linUpperFaceZ pt lowTops 0
    let fl0 := evalF l0
    let fu0 := evalF u0
    let f0_l0 := evalF0Deg3FaceMod3 (packFaceMod3 l0)
    let f0_u0 := evalF0Deg3FaceMod3 (packFaceMod3 u0)
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := linLowerFaceZ pt faceIdx
      let ui := linUpperFaceZ pt lowTops faceIdx
      let fli := evalF li
      let fui := evalF ui
      let row0 := combineDefectBS N0 fli fl0 fu0 fui
      let f0v := evalF0Deg3FaceMod3 (packFaceMod3 li) - f0_l0 +
        evalF0Deg3FaceMod3 (packFaceMod3 ui) - f0_u0
      let row := appendBitMod3 N0 row0 f0v
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem checkPointChunkEvenWithF0Deg3_sound {N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hchk : checkPointChunkEvenWithF0Deg3 N0 negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) (j : Fin (N0 + 1)) :
    ∑ k : Fin (N0 + 1),
      (if k.val < N0 then
        ((defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3)
       else defectEvenF0Deg3Mod3 pt faceIdx) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkEvenWithF0Deg3, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  have hrow := hchk (pt, sfs) hmem (rowIdx, faceIdx, q) hsf
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hrow
  have hface : ∀ face : List Int,
      let v := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 face) pms 0 flipMask)
      BSValid N0 v ∧ ∀ k < N0,
        bsGet v k = (evalSymPairsZ (signInt negR) (signInt negA) (basis.getD k []) face : ZMod 3) := by
    intro face
    have h0 := evalFaceMasks_eq_evalPairsZ hpms face 0 (by decide)
    have h1 := evalFaceMasks_eq_evalPairsZ hpms face 1 (by decide)
    have h2 := evalFaceMasks_eq_evalPairsZ hpms face 2 (by decide)
    have h3 := evalFaceMasks_eq_evalPairsZ hpms face 3 (by decide)
    have hv4 : BSValid (4 * N0) (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 face) pms 0 flipMask) :=
      (h0 0 hN0pos).1
    refine ⟨bsValid_combineSymBS negR negA hv4, fun k hk ↦ ?_⟩
    rw [bsGet_combineSymBS negR negA hv4 hk]
    have e0 := (h0 k hk).2; have e1 := (h1 k hk).2; have e2 := (h2 k hk).2; have e3 := (h3 k hk).2
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e0 e1
    rw [e0, e1, e2, e3]
    simp only [evalSymPairsZ, symPairs, symMask4, signInt, Int.cast_add, Int.cast_mul]
    cases negR <;> cases negA <;> simp
  set lowTops := linLowerTopsZ pt
  set fli := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linLowerFaceZ pt faceIdx)) pms 0 flipMask)
  set fl0 := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linLowerFaceZ pt 0)) pms 0 flipMask)
  set fui := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linUpperFaceZ pt lowTops faceIdx)) pms 0 flipMask)
  set fu0 := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linUpperFaceZ pt lowTops 0)) pms 0 flipMask)
  have hli := hface (linLowerFaceZ pt faceIdx)
  have hl0 := hface (linLowerFaceZ pt 0)
  have hui := hface (linUpperFaceZ pt lowTops faceIdx)
  have hu0 := hface (linUpperFaceZ pt lowTops 0)
  set row0 := combineDefectBS N0 fli fl0 fu0 fui
  have hrow0_valid : BSValid N0 row0 := bsValid_combineDefectBS hli.1 hl0.1 hu0.1 hui.1
  set f0v := defectEvenF0Deg3Mod3 pt faceIdx
  obtain ⟨hrow_valid, hbit_lt, hbit_eq⟩ := bsValid_appendBitMod3 hrow0_valid f0v
  have hdot := row_dot_eq_delta hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change _ = bsGet (appendBitMod3 N0 row0 f0v) k.val
  by_cases hk : k.val < N0
  · rw [ite_eq_left hk, hbit_lt k.val hk]
    have hbit := bsGet_combineDefectBS hli.1 hl0.1 hu0.1 hui.1 hk
    rw [hli.2 k.val hk, hl0.2 k.val hk, hu0.2 k.val hk, hui.2 k.val hk] at hbit
    rw [hbit]; simp only [defectEvenSymPairsZ, lowTops, Int.cast_add, Int.cast_sub]; ring
  · have hk_eq : k.val = N0 := by omega
    rw [ite_eq_right hk, hk_eq, hbit_eq]

/-- Master block injectivity for Degree 3 `(+, +)` with `F0_deg3` appended. -/
theorem block_injective_even_withF0Deg3_of_chunks {N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hcov : checkChunkCoverage (N0 + 1) chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkEvenWithF0Deg3 N0 negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K)
         else (defectEvenF0Deg3Z pt faceIdx : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N0 + 1 := by
    have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if k.val < N0 then
      defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
    else
      defectEvenF0Deg3Z r.2.1 r.2.2.1
  let B : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := by
      have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
      rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt, List.getElem?_range i.isLt] at h1
      simpa [hr_def] using h1
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hdot := checkPointChunkEvenWithF0Deg3_sound hN0pos hN hsmall hpms hb (hchunks ch hch) hpt hsf j
    have hrew : ∀ k : Fin (N0 + 1), (M i k : ZMod 3) =
        if k.val < N0 then
          ((defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3)
        else defectEvenF0Deg3Mod3 pt faceIdx := by
      intro k; dsimp only [M]; rw [hpt_eq, hface_eq]
      split_ifs
      · rfl
      · exact defectEvenF0Deg3Z_mod3 pt faceIdx
    simp_rw [hrew]
    simpa only [B, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    have h0 := hc _ _ hok.1.1 hok.1.2 hok.2
    convert h0 using 2 with k
    simp only [M]; split_ifs <;> rfl

/-! ## Degree-2 `119 × 119` checker for `defectEven` -/

/-- The 119 pairs other than `(0, 1)`. -/
def depPairsEven16 : List (Nat × Nat) := allPairs16.tail

set_option maxRecDepth 200000 in
theorem depPairsEven16_length : depPairsEven16.length = 119 := rfl

theorem depPairsEven16_getD (k : Fin 119) :
    depPairsEven16.getD k.val (0, 0) = allPairs16.getD (k.val + 1) (0, 0) := by
  unfold depPairsEven16
  have hne : allPairs16 ≠ [] := by
    intro h; have := allPairs16_length; rw [h] at this; simp at this
  obtain ⟨hd, tl, heq⟩ := List.exists_cons_of_ne_nil hne
  simp [heq]

/-- Exact integer `defectEven` of a degree-2 monomial `X_a X_b`. -/
def defectEvenPairZ (a b : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  let li := linLowerFaceZ pt faceIdx
  let l0 := linLowerFaceZ pt 0
  let ui := linUpperFaceZ pt lowTops faceIdx
  let u0 := linUpperFaceZ pt lowTops 0
  li.getD a 0 * li.getD b 0 - l0.getD a 0 * l0.getD b 0 +
  ui.getD a 0 * ui.getD b 0 - u0.getD a 0 * u0.getD b 0

/-- Helper loop building `(hi, lo)` bitmasks for a list of pairs on `(li, l0, ui, u0)`. -/
def buildDeg2EvenRowBSGo (li l0 ui u0 : List Int) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat × Nat
  | [], _, hi, lo => (hi, lo)
  | (a, b) :: rest, k, hi, lo =>
    let v : Int := (li.getD a 0 * li.getD b 0 - l0.getD a 0 * l0.getD b 0 +
                    ui.getD a 0 * ui.getD b 0 - u0.getD a 0 * u0.getD b 0).emod 3
    if v == 2 then buildDeg2EvenRowBSGo li l0 ui u0 rest (k + 1) (hi ||| (1 <<< k)) lo
    else if v == 1 then buildDeg2EvenRowBSGo li l0 ui u0 rest (k + 1) hi (lo ||| (1 <<< k))
    else buildDeg2EvenRowBSGo li l0 ui u0 rest (k + 1) hi lo

/-- Build `(hi, lo)` bitmasks for the 119 dependent pairs on `(li, l0, ui, u0)` for `defectEven`. -/
def buildDeg2EvenRowBS (li l0 ui u0 : List Int) : Nat × Nat :=
  buildDeg2EvenRowBSGo li l0 ui u0 depPairsEven16 0 0 0

private theorem buildDeg2EvenRowBSGo_sound (li l0 ui u0 : List Int) :
    ∀ (ls : List (Nat × Nat)) (k hi lo : Nat),
      hi < 1 <<< k → lo < 1 <<< k → (∀ j, ¬ (hi.testBit j = true ∧ lo.testBit j = true)) →
      let res := buildDeg2EvenRowBSGo li l0 ui u0 ls k hi lo
      res.1 < 1 <<< (k + ls.length) ∧ res.2 < 1 <<< (k + ls.length) ∧
      (∀ j, ¬ (res.1.testBit j = true ∧ res.2.testBit j = true)) ∧
      (∀ t < ls.length, bsGet res (k + t) =
        let p := ls.getD t (0, 0)
        ((li.getD p.1 0 * li.getD p.2 0 - l0.getD p.1 0 * l0.getD p.2 0 +
          ui.getD p.1 0 * ui.getD p.2 0 - u0.getD p.1 0 * u0.getD p.2 0 : Int) : ZMod 3)) ∧
      (∀ j < k, bsGet res j = bsGet (hi, lo) j) := by
  intro ls
  induction ls with
  | nil =>
    intro k hi lo h1 h2 h3
    simp only [buildDeg2EvenRowBSGo, List.length_nil, Nat.add_zero]
    exact ⟨h1, h2, h3, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), fun _ _ ↦ trivial⟩
  | cons p rest ih =>
    intro k hi lo h1 h2 h3
    rcases p with ⟨a, b⟩
    simp only [buildDeg2EvenRowBSGo, List.length_cons]
    set valInt : Int := li.getD a 0 * li.getD b 0 - l0.getD a 0 * l0.getD b 0 +
      ui.getD a 0 * ui.getD b 0 - u0.getD a 0 * u0.getD b 0
    set v : Int := valInt.emod 3
    have hv0 : 0 ≤ v := Int.emod_nonneg _ (by decide)
    have hv3 : v < 3 := Int.emod_lt_of_pos _ (by decide)
    have hv_mod : (v : ZMod 3) = (valInt : ZMod 3) := ZMod.intCast_mod valInt 3
    have hstep : ∀ (hi' lo' : Nat),
        (hi', lo') = appendBitMod3 k (hi, lo) (valInt : ZMod 3) →
        let res := buildDeg2EvenRowBSGo li l0 ui u0 rest (k + 1) hi' lo'
        res.1 < 1 <<< (k + (rest.length + 1)) ∧ res.2 < 1 <<< (k + (rest.length + 1)) ∧
        (∀ j, ¬ (res.1.testBit j = true ∧ res.2.testBit j = true)) ∧
        (∀ t < rest.length + 1, bsGet res (k + t) =
          let q := ((a, b) :: rest).getD t (0, 0)
          ((li.getD q.1 0 * li.getD q.2 0 - l0.getD q.1 0 * l0.getD q.2 0 +
            ui.getD q.1 0 * ui.getD q.2 0 - u0.getD q.1 0 * u0.getD q.2 0 : Int) : ZMod 3)) ∧
        (∀ j < k, bsGet res j = bsGet (hi, lo) j) := by
      intro hi' lo' heq
      obtain ⟨hv', hlt', hkeq⟩ :=
        bsValid_appendBitMod3 (⟨h1, h2, h3⟩ : BSValid k (hi, lo)) (valInt : ZMod 3)
      rw [← heq] at hv' hlt' hkeq
      obtain ⟨r1, r2, r3, rt, rj⟩ := ih (k + 1) hi' lo' hv'.1 hv'.2.1 hv'.2.2
      have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
      rw [hlen] at r1 r2
      refine ⟨r1, r2, r3, fun t ht ↦ ?_, fun j hj ↦ ?_⟩
      · cases t with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [rj k (by omega), hkeq]
        | succ t' =>
          have hkt : k + (t' + 1) = (k + 1) + t' := by omega
          rw [hkt, rt t' (by omega)]
          simp
      · rw [rj j (by omega), hlt' j hj]
    have hval_cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hval_cases with hv_eq | hv_eq | hv_eq
    · have hzm : (valInt : ZMod 3) = 0 := by rw [← hv_mod, hv_eq]; rfl
      simp only [hv_eq, show ((0 : Int) == 2) = false by decide,
        show ((0 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact hstep hi lo (by simp [appendBitMod3, hzm])
    · have hzm : (valInt : ZMod 3) = 1 := by rw [← hv_mod, hv_eq]; rfl
      simp only [hv_eq, show ((1 : Int) == 2) = false by decide,
        show ((1 : Int) == 1) = true by decide, Bool.false_eq_true, ↓reduceIte]
      exact hstep hi (lo ||| (1 <<< k)) (by
        rw [appendBitMod3, hzm]; simp [show (1 : ZMod 3).val = 1 from rfl])
    · have hzm : (valInt : ZMod 3) = 2 := by rw [← hv_mod, hv_eq]; rfl
      simp only [hv_eq, show ((2 : Int) == 2) = true by decide, ↓reduceIte]
      exact hstep (hi ||| (1 <<< k)) lo (by
        rw [appendBitMod3, hzm]; simp [show (2 : ZMod 3).val = 2 from rfl])

def checkDeg2EvenChunk (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 119
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsZ pt
    let l0 := linLowerFaceZ pt 0
    let u0 := linUpperFaceZ pt lowTops 0
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := linLowerFaceZ pt faceIdx
      let ui := linUpperFaceZ pt lowTops faceIdx
      let row := buildDeg2EvenRowBS li l0 ui u0
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem deg2Even_injective_of_chunks
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : 119 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 119 bGroups = true)
    (hcov : checkChunkCoverage 119 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg2EvenChunk (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin 119 → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ k : Fin 119,
        let pq := allPairs16.getD (k.val + 1) (0, 0)
        (defectEvenPairZ pq.1 pq.2 pt faceIdx : K) * c k) = 0) :
    ∀ k : Fin 119, c k = 0 := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = 119 := by
    have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin 119) (Fin 119) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    let pq := allPairs16.getD (k.val + 1) (0, 0)
    defectEvenPairZ pq.1 pq.2 r.2.1 r.2.2.1
  let B : Matrix (Fin 119) (Fin 119) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := by
      have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
      rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt, List.getElem?_range i.isLt] at h1
      simpa [hr_def] using h1
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hchk := hchunks ch hch
    simp only [checkDeg2EvenChunk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    obtain ⟨⟨hqlt, hqmask⟩, heq_dot⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    set lowTops := linLowerTopsZ pt
    set li := linLowerFaceZ pt faceIdx
    set l0 := linLowerFaceZ pt 0
    set ui := linUpperFaceZ pt lowTops faceIdx
    set u0 := linUpperFaceZ pt lowTops 0
    obtain ⟨h1, h2, _, hget, _⟩ := buildDeg2EvenRowBSGo_sound li l0 ui u0 depPairsEven16 0 0 0
      (by decide) (by decide) (fun _ h ↦ by simp at h)
    rw [Nat.zero_add, depPairsEven16_length] at h1 h2
    have hdot := row_dot_eq_delta hN hsmall hb h1 h2 hqlt (beq_iff_eq.mpr hqmask) heq_dot j
    have htarget : (if i = j then (1 : ZMod 3) else 0) = if rowIdx = j.val then 1 else 0 := by
      simp only [hrow_eq, Fin.ext_iff]
    rw [htarget, ← hdot]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine congrArg (· * B k j) ?_
    have hgk := hget k.val (by rw [depPairsEven16_length]; exact k.isLt)
    rw [Nat.zero_add, depPairsEven16_getD k] at hgk
    dsimp only [M]
    rw [hpt_eq, hface_eq]
    simpa only [bsGet, defectEvenPairZ, lowTops, li, l0, ui, u0] using hgk.symm
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1.1 hok.1.2 hok.2

/-! ## Bridge from computable integer `defectEven*Z` to algebraic `defectEven` -/

private theorem nodup_of_eraseDups_length (l : List Nat) (h : l.eraseDups.length = l.length) : l.Nodup := by
  have hloop : ∀ (xs acc : List Nat),
      (List.eraseDupsBy.loop (· == ·) xs acc).length ≤ xs.length + acc.length ∧
      ((List.eraseDupsBy.loop (· == ·) xs acc).length = xs.length + acc.length →
        xs.Nodup ∧ ∀ x ∈ xs, x ∉ acc) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp [List.eraseDupsBy.loop.eq_1]
    | cons a rest ih =>
      intro acc
      rw [List.eraseDupsBy.loop.eq_2]
      by_cases hmem : acc.any (fun b ↦ a == b) = true
      · simp only [hmem]
        have h1 := (ih acc).1
        refine ⟨by simp; omega, fun heq ↦ ?_⟩
        simp only [List.length_cons] at heq
        omega
      · have hf : acc.any (fun b ↦ a == b) = false := Bool.eq_false_iff.mpr hmem
        simp only [hf]
        have ⟨hle, himp⟩ := ih (a :: acc)
        refine ⟨by simp at hle ⊢; omega, fun heq ↦ ?_⟩
        have heq' : (List.eraseDupsBy.loop (· == ·) rest (a :: acc)).length = rest.length + (a :: acc).length := by
          simp only [List.length_cons] at heq ⊢; omega
        obtain ⟨hnod, hnot⟩ := himp heq'
        have ha_not_acc : a ∉ acc := by
          intro ha
          have : acc.any (fun b ↦ a == b) = true := List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true _⟩
          exact hmem this
        refine ⟨List.nodup_cons.mpr ⟨fun ha_rest ↦ hnot a ha_rest (List.mem_cons_self ..), hnod⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact ha_not_acc
        · exact fun hx_acc ↦ hnot x hx_rest (List.mem_cons_of_mem a hx_acc)
  exact ((hloop l []).2 (by simpa [List.eraseDups, List.eraseDupsBy] using h)).1

theorem defectEven_symBasisVec_eq {K : Type*} [CommRing K] {d : ℕ} (negR negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16)
    (pt : List Int) (i : Fin 5) :
    defectEven (toMvPoly (d + 1) (symBasisVec (K := K) (d + 1) negR negA ps)) (initOfPtK K pt) i =
      (defectEvenSymPairsZ (signInt negR) (signInt negA) ps pt i.val : K) := by
  have hflat_len : (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * (d + 1) := by
    have : ∀ ls : List (Nat × Nat), (ls.flatMap fun p ↦ [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [this, hlen]
  have hnodup_nat : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup :=
    nodup_of_eraseDups_length _ (by rw [hnodup, hflat_len])
  have hnodup_v4 : ((ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]).Nodup := by
    have heq : ∀ ls : List (Nat × Nat),
        ((ls.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]) =
        (ls.flatMap fun p ↦ [p.1, p.2]).map maskToV4 := fun ls ↦ by
      induction ls with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]
    rw [heq]
    refine List.Nodup.map_on ?_ hnodup_nat
    intro x hx y hy hxy
    have hx16 : x < 16 := by
      rw [List.mem_flatMap] at hx; obtain ⟨p, hp, hxp⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl; exact (hlt p hp).1; exact (hlt p hp).2
    have hy16 : y < 16 := by
      rw [List.mem_flatMap] at hy; obtain ⟨p, hp, hyp⟩ := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hyp
      rcases hyp with rfl | rfl; exact (hlt p hp).1; exact (hlt p hp).2
    have := congrArg v4ToMask hxy
    rwa [v4ToMask_maskToV4 x hx16, v4ToMask_maskToV4 y hy16] at this
  have hv0_eq : toMvPoly (d + 1) (ofMvPoly (d + 1)
      (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)))) =
      pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)) :=
    (pairProdPoly_eq_toMvPoly _ (by simp [hlen]) hnodup_v4).symm
  have heval_pair : ∀ (qs : List (Nat × Nat)), (∀ p ∈ qs, p.1 < 16 ∧ p.2 < 16) →
      ∀ (face : List Int) (f : Vertex 4 → K), (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (pairProdPoly (R := K) (qs.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ qs face : K) := by
    intro qs hq face f hf
    unfold pairProdPoly evalPairsZ
    simp only [map_list_prod, List.map_map, Int.cast_list_prod]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    simp only [Function.comp_def, map_sub, eval_X, hf,
      v4ToMask_maskToV4 p.1 (hq p hp).1, v4ToMask_maskToV4 p.2 (hq p hp).2]
    push_cast; rfl
  have heval_face : ∀ (face : List Int) (f : Vertex 4 → K),
      (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (toMvPoly (d + 1) (symBasisVec (K := K) (d + 1) negR negA ps)) =
        (evalSymPairsZ (signInt negR) (signInt negA) ps face : K) := by
    intro face f hf
    unfold symBasisVec evalSymPairsZ
    simp only [map_add, map_smul, toMvPoly_actRev4, toMvPoly_actAnti4, hv0_eq]
    have heval_smul : ∀ (c : K) (p : MvPolynomial (Vertex 4) K), eval f (c • p) = c * eval f p := by
      intro c p; rw [smul_eq_C_mul, map_mul, eval_C]
    rw [heval_smul, heval_smul, heval_smul, eval_rename, eval_rename, eval_rename, eval_rename]
    have h0 := heval_pair ps hlt face f hf
    have hR : eval (f ∘ rev4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b)) face : K) := by
      rw [← heval_pair (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨revMask4_lt _ (hlt q hq).1, revMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X, maskToV4_revMask4 _ (hlt p hp).1,
          maskToV4_revMask4 _ (hlt p hp).2]
    have hA : eval (f ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b)) face : K) := by
      rw [← heval_pair (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨antiMask4_lt _ (hlt q hq).1, antiMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X, maskToV4_antiMask4 _ (hlt p hp).1,
          maskToV4_antiMask4 _ (hlt p hp).2]
    have hRA : eval (f ∘ rev4 ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b))) face : K) := by
      rw [← heval_pair (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b)))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨revMask4_lt _ (antiMask4_lt _ (hlt q hq).1), revMask4_lt _ (antiMask4_lt _ (hlt q hq).2)⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X,
          maskToV4_revMask4 _ (antiMask4_lt _ (hlt p hp).1),
          maskToV4_revMask4 _ (antiMask4_lt _ (hlt p hp).2),
          maskToV4_antiMask4 _ (hlt p hp).1, maskToV4_antiMask4 _ (hlt p hp).2]
    have hcomp : ((f ∘ ⇑rev4) ∘ ⇑anti4) = f ∘ ⇑rev4 ∘ ⇑anti4 := rfl
    rw [h0, hR, hA, hcomp, hRA]
    push_cast; ring
  unfold defectEven defectEvenSymPairsZ
  rw [heval_face _ _ (linLower_initOfPtK K pt i),
    heval_face _ _ (linLower_initOfPtK K pt 0),
    heval_face _ _ (linUpper_initOfPtK K pt i),
    heval_face _ _ (linUpper_initOfPtK K pt 0)]
  push_cast; rfl

theorem defectEven_F0_deg3_eq {K : Type*} [CommRing K] (pt : List Int) (i : Fin 5) :
    defectEven (toMvPoly 3 (F0_deg3 (R := K))) (initOfPtK K pt) i =
      (defectEvenF0Deg3Z pt i.val : K) := by
  have hinj : Function.Injective v4ToMask := fun a b h ↦ by
    rw [← maskToV4_v4ToMask a, ← maskToV4_v4ToMask b, h]
  have heval_face : ∀ (face : List Int) (f : Vertex 4 → K),
      (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (toMvPoly 3 (F0_deg3 (R := K))) = (evalF0Deg3FaceZ face : K) := by
    intro face f hf
    unfold toMvPoly F0_deg3 evalF0Deg3FaceZ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, eval_C, map_prod, eval_X]
    push_cast
    refine Finset.sum_bij (fun S _ ↦ S.1.image v4ToMask) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powersetCard]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (v4ToMask_lt v)
      · rw [Finset.card_image_of_injective _ hinj, S.2]
    · intro S1 _ S2 _ heq
      apply Subtype.ext; ext v
      have := congrArg (v4ToMask v ∈ ·) heq
      simp only [Finset.mem_image] at this
      constructor
      · intro hv; obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩; rwa [← hinj huv]
      · intro hv; obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩; rwa [← hinj huv]
    · intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hcard' : (T.image maskToV4).card = 3 := by
        rw [Finset.card_image_of_injOn, hcard]
        intro a ha b hb hab
        have := congrArg v4ToMask hab
        rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha)),
          v4ToMask_maskToV4 b (Finset.mem_range.mp (hsub hb))] at this
      refine ⟨⟨T.image maskToV4, hcard'⟩, Finset.mem_univ _, ?_⟩
      ext m; simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩
        rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha))]
      · intro hm
        exact ⟨maskToV4 m, ⟨m, hm, rfl⟩, v4ToMask_maskToV4 m (Finset.mem_range.mp (hsub hm))⟩
    · intro S _
      have hg : ∀ v : Vertex 4, (g4MaskZ (v4ToMask v) : K) = g4 v := fun v ↦ by
        rw [g4MaskZ_eq_g4Z _ (v4ToMask_lt v), maskToV4_v4ToMask v]
        simp [g4Z, g4, altSign]
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
      simp_rw [hf]
      congr 1
      congr 1
      congr 1
      refine Finset.sum_bij (fun U _ ↦ U.image v4ToMask) ?_ ?_ ?_ ?_
      · intro U hU
        obtain ⟨hsubU, hcardU⟩ := Finset.mem_powersetCard.mp hU
        exact Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image hsubU,
          by rw [Finset.card_image_of_injective _ hinj, hcardU]⟩
      · intro U1 _ U2 _ heq
        ext v
        have := congrArg (v4ToMask v ∈ ·) heq
        simp only [Finset.mem_image] at this
        constructor
        · intro hv; obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩; rwa [← hinj huv]
        · intro hv; obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩; rwa [← hinj huv]
      · intro W hW
        obtain ⟨hsubW, hcardW⟩ := Finset.mem_powersetCard.mp hW
        have hW_lt : ∀ m ∈ W, m < 16 := fun m hm ↦ by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hsubW hm)
          exact v4ToMask_lt v
        have hsub' : W.image maskToV4 ⊆ S.1 := by
          intro v hv
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hsubW hm)
          rwa [maskToV4_v4ToMask]
        have hcard' : (W.image maskToV4).card = 2 := by
          rw [Finset.card_image_of_injOn, hcardW]
          intro a ha b hb hab
          have := congrArg v4ToMask hab
          rwa [v4ToMask_maskToV4 a (hW_lt a ha), v4ToMask_maskToV4 b (hW_lt b hb)] at this
        refine ⟨W.image maskToV4, Finset.mem_powersetCard.mpr ⟨hsub', hcard'⟩, ?_⟩
        ext m; simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩; rwa [v4ToMask_maskToV4 a (hW_lt a ha)]
        · intro hm; exact ⟨maskToV4 m, ⟨m, hm, rfl⟩, v4ToMask_maskToV4 m (hW_lt m hm)⟩
      · intro U _
        rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.prod_congr rfl fun u _ ↦ (hg u).symm
  unfold defectEven defectEvenF0Deg3Z
  rw [heval_face _ _ (linLower_initOfPtK K pt i),
    heval_face _ _ (linLower_initOfPtK K pt 0),
    heval_face _ _ (linUpper_initOfPtK K pt i),
    heval_face _ _ (linUpper_initOfPtK K pt 0)]
  push_cast; rfl

theorem defectEvenPairZ_eq_defectEven {K : Type*} [CommRing K] {a b : Nat}
    (ha : a < 16) (hb : b < 16) (pt : List Int) (i : Fin 5) :
    (defectEvenPairZ a b pt i.val : K) =
      defectEven (X (maskToV4 a) * X (maskToV4 b) : MvPolynomial (Vertex 4) K) (initOfPtK K pt) i := by
  unfold defectEvenPairZ defectEven
  simp only [map_mul, eval_X, Int.cast_add, Int.cast_sub, Int.cast_mul,
    linLower_initOfPtK, linUpper_initOfPtK, Fin.val_zero,
    v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb]

end IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify
