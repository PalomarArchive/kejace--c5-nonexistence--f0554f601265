module

/-!
# Zero-Mathlib core definitions for `FPoly`, `LinRow`, `RowTrie`, `NodeBank`, and `PairDeg2` certs

Separated so pure-data certificate bank modules (`D2_*_Bank.lean`) and pure-kernel degree-2
certificate checker modules (`D2_*.lean`) compile with zero Mathlib imports.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.TropicalCross

/-- A formal monomial: (variable index, exponent) pairs, sorted by index. -/
abbrev FMono := List (Nat × Nat)

/-- A formal polynomial: a list of (integer coefficient, monomial) terms, not normalised. -/
abbrev FPoly := List (Int × FMono)

/-- Merge a head factor `(k, e)` (with tail product `rec`) into a sorted monomial. -/
def FMono.mulAux (k e : Nat) (m : FMono) (rec : FMono → FMono) : FMono → FMono
  | [] => (k, e) :: m
  | (k', e') :: m' =>
    if k < k' then (k, e) :: rec ((k', e') :: m')
    else if k' < k then (k', e') :: FMono.mulAux k e m rec m'
    else (k, e + e') :: rec m'

/-- Product of sorted monomials: a merge adding exponents of equal indices. -/
def FMono.mul : FMono → FMono → FMono
  | [], m' => m'
  | (k, e) :: m, m' => FMono.mulAux k e m (FMono.mul m) m'

end IntegrableSystems.CubeType.TropicalCross

namespace IntegrableSystems.CubeType.JetCert

open IntegrableSystems.CubeType.TropicalCross

/-- Lexicographic order on sorted sparse monomials (a smaller index is more significant). -/
def mlt : FMono → FMono → Bool
  | [], _ => false
  | _ :: _, [] => true
  | (k, e) :: m, (k', e') :: m' =>
    if Nat.blt k k' then true else if Nat.blt k' k then false
    else if Nat.blt e' e then true else if Nat.blt e e' then false else mlt m m'

/-- Boolean equality of monomials (structural, for fast kernel evaluation). -/
def mbeq : FMono → FMono → Bool
  | [], [] => true
  | (k, e) :: m, (k', e') :: m' => Nat.beq k k' && Nat.beq e e' && mbeq m m'
  | _, _ => false

/-- Is an integer zero (structural). -/
def izero : Int → Bool
  | .ofNat 0 => true
  | _ => false

/-- Merge a head term `t` (with tail `p` and tail merge `rec`) into a sorted polynomial. -/
def paddAux (t : Int × FMono) (p : FPoly) (rec : FPoly → FPoly) : FPoly → FPoly
  | [] => t :: p
  | s :: q =>
    if mbeq t.2 s.2 then (if izero (t.1 + s.1) then rec q else (t.1 + s.1, t.2) :: rec q)
    else if mlt t.2 s.2 then t :: rec (s :: q)
    else s :: paddAux t p rec q

/-- Sum of sorted formal polynomials: a merge adding the coefficients of equal monomials and
dropping zero sums. -/
def padd : FPoly → FPoly → FPoly
  | [], q => q
  | t :: p, q => paddAux t p (padd p) q

/-- A term times a polynomial. -/
def pscale (t : Int × FMono) (q : FPoly) : FPoly :=
  q.map fun s => (t.1 * s.1, FMono.mul t.2 s.2)

/-- One round of pairwise merges. -/
def mergePairs : List FPoly → List FPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => padd p q :: mergePairs rest

/-- Sum of a list of sorted polynomials by rounds of pairwise merges. -/
def psum : Nat → List FPoly → FPoly
  | _, [] => []
  | _, [p] => p
  | 0, p :: q :: l => (p :: q :: l).foldr padd []
  | fuel + 1, p :: q :: l => psum fuel (mergePairs (p :: q :: l))

/-- Product of sorted formal polynomials: scaled copies of `q`, merged in a balanced way. -/
def pmul (p q : FPoly) : FPoly :=
  psum 64 (p.map fun t => pscale t q)

/-- Powers. -/
def ppow (p : FPoly) : Nat → FPoly
  | 0 => [(1, [])]
  | n + 1 => pmul p (ppow p n)

/-- Boolean equality of polynomials (structural). -/
def pbeq : FPoly → FPoly → Bool
  | [], [] => true
  | (a, m) :: p, (b, n) :: q => izero (a - b) && mbeq m n && pbeq p q
  | _, _ => false

end IntegrableSystems.CubeType.JetCert

namespace IntegrableSystems.BHCC.QuadricCert

open IntegrableSystems.CubeType.TropicalCross IntegrableSystems.CubeType.JetCert

/-- A sparse linear form `∑ (j, p_j) ↦ p_j(c) * h_j`, sorted by strictly increasing `j : Nat`. -/
abbrev LinRow := List (Nat × FPoly)

/-- Check whether an `FPoly` is structurally empty (after normalization). -/
def fpolyEmpty : FPoly → Bool
  | [] => true
  | _ => false

/-- Merge-add a head entry `(j, p)` into a sorted `LinRow`, dropping entries whose `padd` is `[]`. -/
def linAddAux (j : Nat) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow) : LinRow → LinRow
  | [] => if fpolyEmpty p then r1 else (j, p) :: r1
  | (k, q) :: r2 =>
    if Nat.beq j k then
      let s := padd p q
      if fpolyEmpty s then rec r2 else (j, s) :: rec r2
    else if Nat.blt j k then
      (if fpolyEmpty p then rec ((k, q) :: r2) else (j, p) :: rec ((k, q) :: r2))
    else
      (k, q) :: linAddAux j p r1 rec r2

/-- Sum of two sorted `LinRow`s. -/
def linAdd : LinRow → LinRow → LinRow
  | [], r2 => r2
  | (j, p) :: r1, r2 => linAddAux j p r1 (linAdd r1) r2

/-- Scale a `LinRow` by an `FPoly`, dropping empty products. -/
def linScale (s : FPoly) : LinRow → LinRow
  | [] => []
  | (j, p) :: rest =>
    let q := pmul s p
    if fpolyEmpty q then linScale s rest else (j, q) :: linScale s rest

/-- Balanced sum of a list of `LinRow`s. -/
def linMergePairs : List LinRow → List LinRow
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => linAdd r1 r2 :: linMergePairs rest

def linSum : Nat → List LinRow → LinRow
  | _, [] => []
  | _, [r] => r
  | 0, r :: rs => (r :: rs).foldr linAdd []
  | fuel + 1, r :: rs => linSum fuel (linMergePairs (r :: rs))

/-- Structural equality of two `LinRow`s (after normalization). -/
def linBeq : LinRow → LinRow → Bool
  | [], [] => true
  | (j, p) :: r1, (k, q) :: r2 => Nat.beq j k && pbeq p q && linBeq r1 r2
  | _, _ => false

/-- Symbolic Segre gradient `g_v` as an `FPoly`, given symbolic parameters `rSym : Fin 4 → FPoly`. -/
def segreGradSym (rSym : Fin 4 → FPoly) (v : Fin 16) : FPoly :=
  (List.finRange 4).foldl (fun acc i => if v.val.testBit i.val then acc else pmul acc (rSym i)) [(1, [])]

/-- Integer basis vector `e_a : Fin 26 → Int`. -/
def basisInt (a : Fin 26) : Fin 26 → Int := fun x => if x = a then 1 else 0

end IntegrableSystems.BHCC.QuadricCert

namespace IntegrableSystems.BHCC.QuadricCert.Torus

open IntegrableSystems.CubeType.TropicalCross IntegrableSystems.CubeType.JetCert
open IntegrableSystems.BHCC.QuadricCert

/-- Binary trie storing `LinRow`s by bit-decomposition of `Nat` (`O(log N)` lookup and update). -/
inductive RowTrie where
  | empty
  | node (val : LinRow) (l r : RowTrie)

/-- Lookup in a `RowTrie` of fixed bit-depth `d`. -/
def RowTrie.get : Nat → RowTrie → Nat → LinRow
  | _, .empty, _ => []
  | 0, .node v _ _, _ => v
  | d + 1, .node _ l r, n =>
    if n % 2 == 0 then RowTrie.get d l (n / 2) else RowTrie.get d r (n / 2)

/-- Update in a `RowTrie` of fixed bit-depth `d`. -/
def RowTrie.set : Nat → RowTrie → Nat → LinRow → RowTrie
  | 0, _, _, v => .node v .empty .empty
  | d + 1, .empty, n, v =>
    if n % 2 == 0 then .node [] (RowTrie.set d .empty (n / 2) v) .empty
    else .node [] .empty (RowTrie.set d .empty (n / 2) v)
  | d + 1, .node x l r, n, v =>
    if n % 2 == 0 then .node x (RowTrie.set d l (n / 2) v) r
    else .node x l (RowTrie.set d r (n / 2) v)

/-- Load a list of initial rows into a `RowTrie` starting at index `idx`. -/
def RowTrie.ofListAux (d : Nat) : RowTrie → Nat → List LinRow → RowTrie × Nat
  | t, idx, [] => (t, idx)
  | t, idx, r :: rs => RowTrie.ofListAux d (RowTrie.set d t idx r) (idx + 1) rs

/-- Fast sparse product that short-circuits on empty polynomials. -/
def fastPmul (a b : FPoly) : FPoly :=
  if fpolyEmpty a || fpolyEmpty b then [] else pmul a b

/-- Fixed 5-element cache. -/
structure Vec5 (α : Type u) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

def Vec5.get {α : Type u} (v : Vec5 α) (i : Fin 5) : α :=
  match i.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | _ => v.v4

def Vec5.ofFn {α : Type u} (f : Fin 5 → α) : Vec5 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

/-- Fixed 16-element cache. -/
structure Vec16 (α : Type u) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α
  v13 : α
  v14 : α
  v15 : α

def Vec16.get {α : Type u} (v : Vec16 α) (i : Fin 16) : α :=
  match i.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | 12 => v.v12 | 13 => v.v13 | 14 => v.v14 | _ => v.v15

def Vec16.ofFn {α : Type u} (f : Fin 16 → α) : Vec16 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

/-- O(1) bit insertion matching `insertBit`. -/
def insertBitFast (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  let low := v.val &&& ((1 <<< i.val) - 1)
  let high := (v.val >>> i.val) <<< (i.val + 1)
  let bit := if b then 1 <<< i.val else 0
  ⟨(low ||| bit ||| high) % 32, Nat.mod_lt _ (by decide)⟩

/-- O(1) initial-vertex lookup matching `initIdxOpt`. -/
def initIdxOptFast (w : Fin 32) : Option (Fin 26) :=
  match w.val with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3
  | 4 => some 4 | 5 => some 5 | 6 => some 6 | 7 => some 7
  | 8 => some 8 | 9 => some 9 | 10 => some 10 | 11 => some 11
  | 12 => some 12 | 13 => some 13 | 14 => some 14
  | 16 => some 15 | 17 => some 16 | 18 => some 17 | 19 => some 18
  | 20 => some 19 | 21 => some 20 | 22 => some 21
  | 24 => some 22 | 25 => some 23 | 26 => some 24
  | 28 => some 25
  | _ => none

/-- O(1) missing-coordinate lookup matching `missBit` on weight-4 vertices. -/
def missBitFast (w : Fin 32) : Fin 5 :=
  match w.val with
  | 30 => 0
  | 29 => 1
  | 27 => 2
  | 23 => 3
  | 15 => 4
  | _ => 0

/-- Literal list `[0, ..., 14]` of non-top 4-cube vertices. -/
def fin15List : List (Fin 16) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- Precompute the 16 Segre gradient polynomials once. -/
def gradCache (rSym : Fin 4 → FPoly) : Vec16 FPoly :=
  Vec16.ofFn fun v => segreGradSym rSym v

/-- Fast `L1` using cached gradients `g`. -/
def L1Fast (g : Vec16 FPoly) (e : Fin 26 → Int) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 16 <| fin15List.map fun v =>
    match initIdxOptFast (insertBitFast v j false) with
    | some a => if izero (e a) then [] else pscale (e a, []) (g.get v)
    | none => []

/-- Fast `z1` lookup using cached `L1` values `l1` and `t1`. -/
def z1Fast (e : Fin 26 → Int) (l1 : Vec5 FPoly) (t1 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOptFast w with
  | some a => if izero (e a) then [] else [(e a, [])]
  | none => if w = 31 then t1 else l1.get (missBitFast w)

/-- Fast `T1` at face 0 using cached `g` and `l1`. -/
def T1Fast0 (g : Vec16 FPoly) (e : Fin 26 → Int) (l1 : Vec5 FPoly) : FPoly :=
  pscale (-1, []) <| psum 16 <| fin15List.map fun v =>
    fastPmul (g.get v) (z1Fast e l1 [] (insertBitFast v 0 true))

end IntegrableSystems.BHCC.QuadricCert.Torus

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

open IntegrableSystems.CubeType.TropicalCross IntegrableSystems.CubeType.JetCert
open IntegrableSystems.BHCC.QuadricCert IntegrableSystems.BHCC.QuadricCert.Torus

/-- Sharded bank of `LinRow`s (`bank.get idx` accesses shard `idx >>> 9`, slot `idx &&& 511`). -/
abbrev NodeBank := List RowTrie

/-- Depth-9 `RowTrie` (holds up to 512 rows per shard). -/
def shardDepth : Nat := 9

/-- Build a depth-9 `RowTrie` from a list of rows (at most 512). -/
def buildShard (rows : List LinRow) : RowTrie :=
  (RowTrie.ofListAux shardDepth .empty 0 rows).1

def NodeBank.get (bank : NodeBank) (idx : Nat) : LinRow :=
  RowTrie.get shardDepth (bank.getD (idx >>> 9) .empty) (idx &&& 511)

/-- A stateless SLP justification step for node `idx` inside a pre-populated `NodeBank`. -/
inductive BankStep where
  | comb (idx : Nat) (terms : List (Nat × FPoly))
  | divGuard (idx : Nat) (prev : Nat) (gIdx : Nat)
  | divInt (idx : Nat) (prev : Nat) (d : Int)

/-- Target node index justified by a `BankStep`. -/
def BankStep.targetIdx : BankStep → Nat
  | .comb idx _ => idx
  | .divGuard idx _ _ => idx
  | .divInt idx _ _ => idx

/-- Pure-kernel check that one `BankStep` is valid in `bank` and only references indices `< idx`. -/
def checkBankStep (bank : NodeBank) (guards : List FPoly) : BankStep → Bool
  | .comb idx terms =>
    terms.all (fun p => p.1 < idx) &&
      linBeq (linSum 32 (terms.map fun p => linScale p.2 (bank.get p.1))) (bank.get idx)
  | .divGuard idx prev gIdx =>
    let g := guards.getD gIdx []
    (prev < idx) && !fpolyEmpty g &&
      linBeq (linScale g (bank.get idx)) (bank.get prev)
  | .divInt idx prev d =>
    (prev < idx) && !izero d &&
      linBeq (linScale [(d, [])] (bank.get idx)) (bank.get prev)

/-- Pure-kernel check that a step chunk is valid in `bank`. -/
def checkStepChunk (bank : NodeBank) (guards : List FPoly) (steps : List BankStep) : Bool :=
  steps.all (checkBankStep bank guards)

/-- Build unit polynomial `intC * ∏_i guards[i]^{exps[i]}`. -/
def buildUnitPoly (guards : List FPoly) (intC : Int) (exps : List Nat) : FPoly :=
  let rec powMul (acc g : FPoly) : Nat → FPoly
    | 0 => acc
    | n + 1 => powMul (fastPmul acc g) g n
  let rec go (acc : FPoly) : List FPoly → List Nat → FPoly
    | [], _ => acc
    | _, [] => acc
    | g :: gs, e :: es => go (powMul acc g e) gs es
  go [(intC, [])] guards exps

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open IntegrableSystems.CubeType.TropicalCross IntegrableSystems.CubeType.JetCert
open IntegrableSystems.BHCC.QuadricCert IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

/-- Walk `revOrder` (in reverse elimination order) starting from `zeroMask`. -/
def checkTriangularFreeGo (nCols : Nat) (bank : NodeBank) (guards : List FPoly) :
    List (Nat × Nat × Int × List Nat) → Nat → Bool
  | [], _ => true
  | (col, nodeIdx, intC, gExps) :: rest, zeroMask =>
    let row := bank.get nodeIdx
    let uPoly := buildUnitPoly guards intC gExps
    let rowOk :=
      (col < nCols) && !izero intC &&
      row.any (fun p => (p.1 == col) && pbeq p.2 uPoly) &&
      row.all (fun p => if p.1 == col then pbeq p.2 uPoly else zeroMask.testBit p.1)
    rowOk && checkTriangularFreeGo nCols bank guards rest (zeroMask ||| (1 <<< col))

/-- Pure-kernel check that `freeCols` + `revOrder` cover all `nCols` columns and form a
unit-triangular elimination system in `bank`. -/
def checkTriangularFree (nCols : Nat) (bank : NodeBank) (guards : List FPoly)
    (freeCols : List Nat) (revOrder : List (Nat × Nat × Int × List Nat)) : Bool :=
  let initMask := freeCols.foldl (fun m c => m ||| (1 <<< c)) 0
  let finalMask := revOrder.foldl (fun m e => m ||| (1 <<< e.1)) initMask
  (finalMask == (1 <<< nCols) - 1) && checkTriangularFreeGo nCols bank guards revOrder initMask

/-- Pure-kernel check that an init chunk `(idx, spec, intC, gExps)` satisfies
`buildUnitPoly guards intC gExps * bank.get idx = initRow spec`. -/
def checkInitScaledChunk {α : Type} (bank : NodeBank) (guards : List FPoly)
    (initRow : α → LinRow) (specs : List (Nat × α × Int × List Nat)) : Bool :=
  specs.all fun s =>
    !izero s.2.2.1 &&
      linBeq (linScale (buildUnitPoly guards s.2.2.1 s.2.2.2) (bank.get s.1)) (initRow s.2.1)

/-- Pure-kernel check that `initChunks` covers `0..nInit-1` and `stepChunks` covers
`nInit..totalNodes-1`. -/
def checkBankCoverage {α : Type} (nInit totalNodes : Nat)
    (initChunks : List (List (Nat × α × Int × List Nat)))
    (stepChunks : List (List BankStep)) : Bool :=
  let initIdxs := initChunks.flatMap (·.map Prod.fst)
  let stepIdxs := stepChunks.flatMap (·.map BankStep.targetIdx)
  (initIdxs == List.range nInit) &&
    (stepIdxs == (List.range (totalNodes - nInit)).map (· + nInit))

/-- The 6 gauge-fixed quadratic columns `{lo(0,1), lo(0,3), lo(1,3), lo(3,7), lo(7,15), up(7,15)}`. -/
def d2FreeCols : List Nat := [0, 2, 16, 45, 91, 211]

/-- All 120 strictly increasing pairs `(u, v)` in `Fin 16` in lexicographic order. -/
def allPairsList : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun u =>
    (List.finRange 16).filterMap fun v => if u < v then some (u, v) else none

theorem allPairsList_length : allPairsList.length = 120 := by decide +kernel

/-- The `k`-th strictly increasing pair `(u, v)` in `Fin 16`. -/
def pairOf (k : Fin 120) : Fin 16 × Fin 16 :=
  allPairsList[k.val]'(by rw [allPairsList_length]; exact k.isLt)

/-- Symbolic 5-cube linear solution `linSolTorus r (e_a) w` for arbitrary `rSub : Fin 4 → FPoly`. -/
def linSolSymOfCache (gc : Vec16 FPoly) (a : Fin 26) : Fin 32 → FPoly :=
  let l1v := Vec5.ofFn (L1Fast gc (basisInt a))
  let t1 := T1Fast0 gc (basisInt a) l1v
  fun w =>
    match initIdxOptFast w with
    | some idx => if idx == a then [(1, [])] else []
    | none => if w == 31 then t1 else l1v.get (missBitFast w)

/-- Exact symbolic polarized degree-2 pair defect row (cols `0..119 = Flo`, `120..239 = Fup`). -/
def pairDeg2PolarRow (rSub : Fin 4 → FPoly) (face : Fin 4) (a b : Fin 26) : LinRow :=
  let gc := gradCache rSub
  let xa := linSolSymOfCache gc a
  let xb := linSolSymOfCache gc b
  let rk := rSub face
  let lo0a := Vec16.ofFn fun v => xa (insertBitFast v face.castSucc false)
  let lo0b := Vec16.ofFn fun v => xb (insertBitFast v face.castSucc false)
  let lo1a := Vec16.ofFn fun v => xa (insertBitFast v face.succ false)
  let lo1b := Vec16.ofFn fun v => xb (insertBitFast v face.succ false)
  let up0a := Vec16.ofFn fun v => xa (insertBitFast v face.castSucc true)
  let up0b := Vec16.ofFn fun v => xb (insertBitFast v face.castSucc true)
  let up1a := Vec16.ofFn fun v => xa (insertBitFast v face.succ true)
  let up1b := Vec16.ofFn fun v => xb (insertBitFast v face.succ true)
  let mkLo (ls : List (Fin 120 × Fin 16 × Fin 16)) : LinRow :=
    ls.foldr (fun (k, u, v) acc =>
      let pLo := fastPmul rk (padd
        (padd (fastPmul (lo0a.get u) (lo0b.get v)) (fastPmul (lo0b.get u) (lo0a.get v)))
        (pscale (-1, []) (padd (fastPmul (lo1a.get u) (lo1b.get v)) (fastPmul (lo1b.get u) (lo1a.get v)))))
      if fpolyEmpty pLo then acc else (k.val, pLo) :: acc) []
  let mkUp (ls : List (Fin 120 × Fin 16 × Fin 16)) : LinRow :=
    ls.foldr (fun (k, u, v) acc =>
      let pUp := padd
        (padd (fastPmul (up0a.get u) (up0b.get v)) (fastPmul (up0b.get u) (up0a.get v)))
        (pscale (-1, []) (padd (fastPmul (up1a.get u) (up1b.get v)) (fastPmul (up1b.get u) (up1a.get v))))
      if fpolyEmpty pUp then acc else (120 + k.val, pUp) :: acc) []
  let indexed := (List.finRange 120).map fun k => (k, pairOf k)
  mkLo indexed ++ mkUp indexed

/-- Zero-Mathlib 4-element tuple helper replacing `![a, b, c, d]`. -/
def vec4 {α : Type} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Pure-`Init` list-membership combinator avoiding Mathlib tactics in zero-Mathlib cert files. -/
theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := by
  intro _ hy; cases hy

/-- Pure-`Init` list-membership combinator avoiding Mathlib tactics in zero-Mathlib cert files. -/
theorem forall_mem_cons_of_ok {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy' => exact hxs y hy'

/-- Pure-`Init` validity witness for a degree-2 chart `NodeBank` certificate. -/
def PairDeg2CertValid (rSub : Fin 4 → FPoly) (guards : List FPoly) : Prop :=
  ∃ (nInit totalNodes : Nat) (bank : NodeBank)
    (initChunks : List (List (Nat × (Fin 4 × Fin 26 × Fin 26) × Int × List Nat)))
    (stepChunks : List (List BankStep))
    (revOrder : List (Nat × Nat × Int × List Nat)),
    checkBankCoverage nInit totalNodes initChunks stepChunks = true ∧
    (∀ ch ∈ initChunks, checkInitScaledChunk bank guards
      (fun s => pairDeg2PolarRow rSub s.1 s.2.1 s.2.2) ch = true) ∧
    (∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true) ∧
    checkTriangularFree 240 bank guards d2FreeCols revOrder = true ∧
    (∀ e ∈ revOrder, e.2.1 < totalNodes)

end IntegrableSystems.BHCC.GlobalO1Branch1
