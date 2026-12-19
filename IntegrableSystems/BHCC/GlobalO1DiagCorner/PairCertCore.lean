module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data
public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-!
# Lightweight pure-kernel `ZMod 3` Pair Certificate Core (`PairCertCore`)

Decouples the pure-computational mod-3 chunk checkers from `PairJetBridge` / `PairHighDegBase` /
`Classification/` so all `GlobalO1DiagCorner/Certs/Deg*.lean` certificate modules compile early
and with minimal memory footprint.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine

set_option maxRecDepth 200000

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

/-! ## Section 1: Exact integer all-plus 5-cube faces -/

/-- Exact ℤ-valued all-plus lower face `j ∈ {0..4}` from a 26-entry initial point `pt`. -/
def linLowerPlusFaceZ (pt : List Int) (j : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ pt.getD (initIdx5 (insertBit5 v j false)) 0
  let top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  vs ++ [top]

def linLowerPlusTopsZ (pt : List Int) : List Int :=
  (List.range 5).map fun j ↦ (linLowerPlusFaceZ pt j).getD 15 0

/-- Exact ℤ-valued all-plus upper face `i ∈ {0..4}` from `pt` and precomputed `lowTops`. -/
def linUpperPlusFaceZ (pt : List Int) (lowTops : List Int) (i : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ linExt1Z pt lowTops (insertBit5 v i true)
  let top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  vs ++ [top]

/-- Antipodal reversal of a 16-entry face (`v ↦ 15 - v`). -/
def antiFaceZ (face : List Int) : List Int :=
  (List.range 16).map fun v ↦ face.getD (15 - v) 0

/-- Full 32-entry all-plus integer 5-cube solution from a 26-entry initial point `pt`. -/
def linSolPlusAllZ (pt : List Int) : List Int :=
  let lowTops := linLowerPlusTopsZ pt
  let top31 := (linUpperPlusFaceZ pt lowTops 0).getD 15 0
  (List.range 32).map fun w ↦
    if w == 31 then top31 else linExt1Z pt lowTops w

/-- Antipodal 26-entry initial point `w ↦ linSolPlusAllZ pt (31 - w)`. -/
def antiInitPtZ (pt : List Int) : List Int :=
  let sol := linSolPlusAllZ pt
  initMasks5.map fun w ↦ sol.getD (31 - w) 0

/-! ## Section 2: 16-step bit-sliced monomial evaluation (`evalMonomsBS`) & `rev4` orbits -/

/-- Exact integer evaluation of a 16-bit vertex-set mask `m` as `∏_{v ∈ m} face[v]`. -/
def evalMaskZ (m : Nat) (face : List Int) : Int :=
  (List.range 16).foldl (fun acc v ↦ if m.testBit v then acc * face.getD v 0 else acc) 1

/-- Bit-sliced 16-step evaluation of `M` monomials simultaneously modulo 3! -/
def evalMonomsBSGo (allOnes fBits : Nat) : Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], z, neg =>
    let nz := allOnes ^^^ z
    (nz &&& neg, nz &&& (allOnes ^^^ neg))
  | v, mask :: rest, z, neg =>
    let fv := (fBits >>> (2 * v)) &&& 3
    if fv == 0 then evalMonomsBSGo allOnes fBits (v + 1) rest (z ||| mask) neg
    else if fv == 2 then evalMonomsBSGo allOnes fBits (v + 1) rest z (neg ^^^ mask)
    else evalMonomsBSGo allOnes fBits (v + 1) rest z neg

def evalMonomsBS (M fBits : Nat) (colMasks : List Nat) : Nat × Nat :=
  evalMonomsBSGo ((1 <<< M) - 1) fBits 0 colMasks 0 0

/-- Build the 16 `M`-bit column masks from a list of `M` 16-bit vertex masks. -/
def buildColMasks (mons : List Nat) : List Nat :=
  (List.range 16).map fun v ↦
    (mons.zipIdx).foldl (fun acc (m, k) ↦ if m.testBit v then acc ||| (1 <<< k) else acc) 0

/-- Bit-sliced pair defect: `li - l0 + ui - u0` (`isAnti = false`) or `li - l0 - ui + u0` (`isAnti = true`). -/
def bsPairDefect4 (N : Nat) (isAnti : Bool) (li l0 ui u0 : Nat × Nat) : Nat × Nat :=
  let allOnes := (1 <<< N) - 1
  if isAnti then
    bsAdd allOnes (bsAdd allOnes li (bsNeg l0)) (bsAdd allOnes (bsNeg ui) u0)
  else
    bsAdd allOnes (bsAdd allOnes li (bsNeg l0)) (bsAdd allOnes ui (bsNeg u0))

/-- Reversal `rev4` on a 16-bit vertex-set mask. -/
def revMask4Set (m : Nat) : Nat :=
  (List.range 16).foldl (fun acc v ↦ if m.testBit v then acc ||| (1 <<< revMask4 v) else acc) 0

/-- Bitmask with bit `k = 1` iff `mons[k] ≠ revMask4Set mons[k]`. -/
def buildNonFixedMask (mons : List Nat) : Nat :=
  (mons.zipIdx).foldl (fun acc (m, k) ↦ if m != revMask4Set m then acc ||| (1 <<< k) else acc) 0

/-- Exact integer evaluation of a `rev4`-even or `rev4`-odd orbit monomial on `face`. -/
def evalRevMaskZ (isOdd : Bool) (m : Nat) (face : List Int) : Int :=
  let mr := revMask4Set m
  if isOdd then evalMaskZ m face - evalMaskZ mr face
  else if m == mr then evalMaskZ m face
  else evalMaskZ m face + evalMaskZ mr face

/-- Bit-sliced evaluation of all `N` `rev4`-orbit monomials on one packed face `fBits`. -/
def evalRevFaceBS (N : Nat) (isOdd : Bool) (nonFixedMask : Nat)
    (colMasks1 colMasks2 : List Nat) (fBits : Nat) : Nat × Nat :=
  let allOnes := (1 <<< N) - 1
  let v1 := evalMonomsBS N fBits colMasks1
  let v2 := evalMonomsBS N fBits colMasks2
  if isOdd then
    bsAdd allOnes v1 (bsNeg v2)
  else
    bsAdd allOnes v1 (v2.1 &&& nonFixedMask, v2.2 &&& nonFixedMask)

/-! ## Section 3: Depth-16 `IdxTrie` & sparse `δ_±` row evaluator for `Deg5` -/

inductive IdxTrie where
  | empty : IdxTrie
  | leaf (idx : Nat) : IdxTrie
  | node (l r : IdxTrie) : IdxTrie

def IdxTrie.get : Nat → IdxTrie → Nat → Option Nat
  | _, .empty, _ => none
  | _, .leaf idx, _ => some idx
  | 0, _, _ => none
  | d + 1, .node l r, m =>
    if m &&& 1 == 0 then IdxTrie.get d l (m >>> 1) else IdxTrie.get d r (m >>> 1)

def IdxTrie.set : Nat → IdxTrie → Nat → Nat → IdxTrie
  | 0, _, _, idx => .leaf idx
  | d + 1, .empty, m, idx =>
    if m &&& 1 == 0 then .node (IdxTrie.set d .empty (m >>> 1) idx) .empty
    else .node .empty (IdxTrie.set d .empty (m >>> 1) idx)
  | _d + 1, .leaf v, _, _ => .leaf v
  | d + 1, .node l r, m, idx =>
    if m &&& 1 == 0 then .node (IdxTrie.set d l (m >>> 1) idx) r
    else .node l (IdxTrie.set d r (m >>> 1) idx)

def IdxTrie.build (mons : List Nat) : IdxTrie :=
  (mons.zipIdx).foldl (fun t (m, k) ↦ IdxTrie.set 16 t m k) .empty

/-- Add `±1 (mod 3)` into a single column `k` of a bit-sliced `(hi, lo)` pair. -/
def bsAddEntry (N : Nat) (v : Nat × Nat) (k : Nat) (isNeg : Bool) : Nat × Nat :=
  let bit := 1 <<< k
  let e : Nat × Nat := if isNeg then (bit, 0) else (0, bit)
  bsAdd ((1 <<< N) - 1) v e

/-- Build the sparse `δ_±` row vector (bit-sliced mod 3) for 4-subset mask `T` on orbit `trie`. -/
def deltaRowBS (N : Nat) (isOdd : Bool) (trie : IdxTrie) (T : Nat) : Nat × Nat :=
  (List.range 16).foldl (fun acc v ↦
    if T.testBit v then acc
    else
      let S := T ||| (1 <<< v)
      let Sr := revMask4Set S
      let rep := min S Sr
      match IdxTrie.get 16 trie rep with
      | none => acc
      | some k =>
        if isOdd && S == Sr then acc
        else
          let baseNeg := g4MaskZ v == -1
          let flipNeg := isOdd && (Sr < S)
          let isNeg := xor baseNeg flipNeg
          bsAddEntry N acc k isNeg) bsZero

/-! ## Section 4: Chunk checkers & coverage predicates -/

def checkPtChunkCoverage (N : Nat) (chunks : List (List (List Int × List (Nat × Nat × Nat)))) : Bool :=
  let flat := chunks.flatMap fun ch ↦
    ch.flatMap fun (pt, sfs) ↦
      sfs.map fun (rowIdx, faceIdx, q) ↦ (rowIdx, pt, faceIdx, q)
  (flat.map Prod.fst == List.range N) &&
  flat.all fun (_, pt, faceIdx, _) ↦ decide (pt.length == 26 && 1 ≤ faceIdx && faceIdx ≤ 4)

def checkMixedChunkCoverage (N : Nat)
    (dChunks : List (List (Nat × Nat × Nat)))
    (pChunks : List (List (List Int × List (Nat × Nat × Nat)))) : Bool :=
  let dFlat := dChunks.flatten
  let pFlat := pChunks.flatMap fun ch ↦
    ch.flatMap fun (pt, sfs) ↦
      sfs.map fun (rowIdx, faceIdx, q) ↦ (rowIdx, pt, faceIdx, q)
  ((dFlat.map Prod.fst ++ pFlat.map Prod.fst) == List.range N) &&
  dFlat.all (fun (_, T, _) ↦ decide (T < 65536)) &&
  pFlat.all (fun (_, pt, faceIdx, _) ↦ decide (pt.length == 26 && 1 ≤ faceIdx && faceIdx ≤ 4))

def checkPlainMonomChunk (N : Nat) (isAnti : Bool) (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let l0 := evalMonomsBS N (packFaceMod3 (linLowerPlusFaceZ pt 0)) colMasks
    let u0 := evalMonomsBS N (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))) colMasks
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := evalMonomsBS N (packFaceMod3 (linLowerPlusFaceZ pt faceIdx)) colMasks
      let ui := evalMonomsBS N (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))) colMasks
      let row := bsPairDefect4 N isAnti li l0 ui u0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

def checkRevMonomChunk (N : Nat) (isAnti isOdd : Bool) (nonFixedMask : Nat)
    (colMasks1 colMasks2 : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let l0 := evalRevFaceBS N isOdd nonFixedMask colMasks1 colMasks2 (packFaceMod3 (linLowerPlusFaceZ pt 0))
    let u0 := evalRevFaceBS N isOdd nonFixedMask colMasks1 colMasks2
      (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops 0)))
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := evalRevFaceBS N isOdd nonFixedMask colMasks1 colMasks2 (packFaceMod3 (linLowerPlusFaceZ pt faceIdx))
      let ui := evalRevFaceBS N isOdd nonFixedMask colMasks1 colMasks2
        (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx)))
      let row := bsPairDefect4 N isAnti li l0 ui u0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

def checkDeltaChunk (N : Nat) (isOdd : Bool) (trie : IdxTrie) (tables : List TriTree)
    (chunk : List (Nat × Nat × Nat)) : Bool :=
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (rowIdx, T, q) ↦
    let row := deltaRowBS N isOdd trie T
    rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
      (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

/-! ## Section 5: `Deg2Anti`, `Deg3Anti`, `Deg3Sym` checkers -/

def w10BasisSparse : List (List (Nat × Nat × Int)) :=
  w10BasisZ.map toSparsePairs

def checkDeg2AntiChunk (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 107
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let fl0 := linLowerPlusFaceZ pt 0
    let fu0 := antiFaceZ (linUpperPlusFaceZ pt lowTops 0)
    let l0 := evalMonomsBS N (packFaceMod3 fl0) colMasks
    let u0 := evalMonomsBS N (packFaceMod3 fu0) colMasks
    let h0_l0 := w10BasisSparse.map fun sp ↦ evalQuadSparse sp fl0
    let h0_u0 := w10BasisSparse.map fun sp ↦ evalQuadSparse sp fu0
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let fli := linLowerPlusFaceZ pt faceIdx
      let fui := antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx)
      let li := evalMonomsBS N (packFaceMod3 fli) colMasks
      let ui := evalMonomsBS N (packFaceMod3 fui) colMasks
      let row := bsPairDefect4 N true li l0 ui u0
      let h_ok := (List.range 10).all fun r ↦
        let sp := w10BasisSparse.getD r []
        (evalQuadSparse sp fli - h0_l0.getD r 0) - (evalQuadSparse sp fui - h0_u0.getD r 0) == 0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0) && h_ok

/-- Fast 40-op exact integer evaluator for `maj2Lo(face) = 5 e_3 - 2 ∑_j (e_3(A_j) + e_2(A_j) e_1(B_j))`. -/
def evalE123Axis (face : List Int) (j : Nat) : Int × Int × Int × Int :=
  (List.range 16).foldl (fun (e1A, e2A, e3A, e1B) v ↦
    let fv := face.getD v 0
    if v.testBit j then (e1A + fv, e2A + e1A * fv, e3A + e2A * fv, e1B)
    else (e1A, e2A, e3A, e1B + fv)) (0, 0, 0, 0)

def evalE3All (face : List Int) : Int :=
  ((List.range 16).foldl (fun (e1, e2, e3) v ↦
    let fv := face.getD v 0
    (e1 + fv, e2 + e1 * fv, e3 + e2 * fv)) (0, 0, 0)).2.2

def evalMaj2LoZ (face : List Int) : Int :=
  let e3 := evalE3All face
  let msum := (List.range 4).foldl (fun acc j ↦
    let (_, e2A, e3A, e1B) := evalE123Axis face j
    acc + e3A + e2A * e1B) 0
  5 * e3 - 2 * msum

def checkDeg3AntiChunk (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 559
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let fl0 := linLowerPlusFaceZ pt 0
    let fu0 := antiFaceZ (linUpperPlusFaceZ pt lowTops 0)
    let l0 := evalMonomsBS N (packFaceMod3 fl0) colMasks
    let u0 := evalMonomsBS N (packFaceMod3 fu0) colMasks
    let m_l0 := evalMaj2LoZ fl0
    let m_u0 := evalMaj2LoZ fu0
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let fli := linLowerPlusFaceZ pt faceIdx
      let fui := antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx)
      let li := evalMonomsBS N (packFaceMod3 fli) colMasks
      let ui := evalMonomsBS N (packFaceMod3 fui) colMasks
      let row := bsPairDefect4 N true li l0 ui u0
      let maj_ok := (evalMaj2LoZ fli - m_l0) - (evalMaj2LoZ fui - m_u0) == 0
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0) && maj_ok

/-- Bilinear sparse evaluation `∑_{(p,q,c)} c * (f1[p]*f2[q] + f2[p]*f1[q])`. -/
def evalBilinSparse (sp : List (Nat × Nat × Int)) (f1 f2 : List Int) : Int :=
  sp.foldl (fun acc (p, q, c) ↦ acc + c * (f1.getD p 0 * f2.getD q 0 + f2.getD p 0 * f1.getD q 0)) 0

/-- Precomputed vertex-15 gradient entries of `w10BasisSparse`. -/
def w10Grad15Sparse : List (List (Nat × Int)) :=
  w10BasisSparse.map fun sp ↦
    sp.filterMap fun (p, q, c) ↦ if q == 15 then some (p, c) else none

def w10SymPairs55 : List (Nat × Nat) :=
  (List.range 10).flatMap fun a ↦
    ((List.range 10).filter (a ≤ ·)).map fun b ↦ (a, b)

/-- Compute exact integer `10 × 10` raw forcing table `F[a][b]` for `(pt, faceIdx)` matching `pairDeg3ForcingBilin`! -/
def computeForcing3Raw (pt : List Int) : List (List (List Int)) :=
  let lowTops := linLowerPlusTopsZ pt
  let lows := (List.range 5).map (linLowerPlusFaceZ pt)
  let antiUs := (List.range 5).map fun i ↦ antiFaceZ (linUpperPlusFaceZ pt lowTops i)
  let low2 : List (List Int) := lows.map fun f ↦
    w10BasisSparse.map fun sp ↦ -evalQuadSparse sp f
  let low3 : List (List (List Int)) := (lows.zip low2).map fun (f, l2) ↦
    w10Grad15Sparse.map fun g15 ↦
      let gv := dotSparseInt g15 f
      l2.map fun l2b ↦ gv * l2b
  let up3 : List (List (List Int)) := (List.range 5).map fun i ↦
    let refs := upperWeight4Refs i
    let au := antiUs.getD i []
    let antiUp2 : List (List Int) := (List.range 10).map fun b ↦
      let s4 := refs.foldl (fun acc (_, j) ↦ acc + (low2.getD j []).getD b 0) 0
      let topVal := -s4 + evalQuadSparse (w10BasisSparse.getD b []) au
      (List.range 16).map fun v ↦
        let w := 15 - v
        if w == 15 then topVal
        else match refs.find? (fun p ↦ p.1 == w) with
          | some (_, j) => (low2.getD j []).getD b 0
          | none => 0
    w10BasisSparse.map fun spa ↦
      antiUp2.map fun au2b ↦ -evalBilinSparse spa au au2b
  let l0 := low3.getD 0 []
  let u0 := up3.getD 0 []
  (List.range 5).map fun i ↦
    let li := low3.getD i []
    let ui := up3.getD i []
    (List.range 10).map fun a ↦
      (List.range 10).map fun b ↦
        (((li.getD a []).getD b 0 - (l0.getD a []).getD b 0) +
         ((ui.getD a []).getD b 0 - (u0.getD a []).getD b 0))

/-- Symmetrized exact integer forcing entry `symForcing3Z pt i a b` (for `a ≤ b`). -/
def symForcing3EntryZ (f1 f2 : List (List (List Int))) (i a b : Nat) : Int :=
  let t1 := f1.getD i []
  let t2 := f2.getD i []
  if a == b then
    (t1.getD a []).getD a 0 + (t2.getD a []).getD a 0
  else
    ((t1.getD a []).getD b 0 + (t1.getD b []).getD a 0) +
    ((t2.getD a []).getD b 0 + (t2.getD b []).getD a 0)

def checkDeg3SymChunk (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 614
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let l0 := evalMonomsBS 559 (packFaceMod3 (linLowerPlusFaceZ pt 0)) colMasks
    let u0 := evalMonomsBS 559 (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))) colMasks
    let f1 := computeForcing3Raw pt
    let f2 := computeForcing3Raw (antiInitPtZ pt)
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := evalMonomsBS 559 (packFaceMod3 (linLowerPlusFaceZ pt faceIdx)) colMasks
      let ui := evalMonomsBS 559 (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))) colMasks
      let row559 := bsPairDefect4 559 false li l0 ui u0
      let f55 := listToBS (w10SymPairs55.map fun (a, b) ↦
        ((symForcing3EntryZ f1 f2 faceIdx a b).emod 3).toNat)
      let row := bsConcat 559 row559 f55
      rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

end IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
