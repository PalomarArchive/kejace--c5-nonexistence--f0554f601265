module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.QuadricCert.JetEngine
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.Common

/-!
# Fast kernel-computable combinatorial tables, jet evaluators, and O(log N) SLP engine

Replaces O(N) `List.finRange` / `OppositeVertex4` lookups inside `decide +kernel` with O(1)
pattern-matched tables and primitive `Nat.div`/`Nat.mod` bit arithmetic, and replaces `O(N^2)`
list-append SLP execution with an `O(log N)` binary trie `RowTree`. Every fast definition is
proved extensionally equal to its specification in `Defs`/`JetEngine`/`Common`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function PolynomialJetTower ConstantGradient
  CubeType.TropicalCross CubeType.JetCert IntegrableSystems.BHCC.QuadricCert

/-! ## 1. O(1) combinatorial lookup tables -/

def pairOfFast (k : Fin 120) : Fin 16 × Fin 16 :=
  match k.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (0, 5)
  | 5 => (0, 6)
  | 6 => (0, 7)
  | 7 => (0, 8)
  | 8 => (0, 9)
  | 9 => (0, 10)
  | 10 => (0, 11)
  | 11 => (0, 12)
  | 12 => (0, 13)
  | 13 => (0, 14)
  | 14 => (0, 15)
  | 15 => (1, 2)
  | 16 => (1, 3)
  | 17 => (1, 4)
  | 18 => (1, 5)
  | 19 => (1, 6)
  | 20 => (1, 7)
  | 21 => (1, 8)
  | 22 => (1, 9)
  | 23 => (1, 10)
  | 24 => (1, 11)
  | 25 => (1, 12)
  | 26 => (1, 13)
  | 27 => (1, 14)
  | 28 => (1, 15)
  | 29 => (2, 3)
  | 30 => (2, 4)
  | 31 => (2, 5)
  | 32 => (2, 6)
  | 33 => (2, 7)
  | 34 => (2, 8)
  | 35 => (2, 9)
  | 36 => (2, 10)
  | 37 => (2, 11)
  | 38 => (2, 12)
  | 39 => (2, 13)
  | 40 => (2, 14)
  | 41 => (2, 15)
  | 42 => (3, 4)
  | 43 => (3, 5)
  | 44 => (3, 6)
  | 45 => (3, 7)
  | 46 => (3, 8)
  | 47 => (3, 9)
  | 48 => (3, 10)
  | 49 => (3, 11)
  | 50 => (3, 12)
  | 51 => (3, 13)
  | 52 => (3, 14)
  | 53 => (3, 15)
  | 54 => (4, 5)
  | 55 => (4, 6)
  | 56 => (4, 7)
  | 57 => (4, 8)
  | 58 => (4, 9)
  | 59 => (4, 10)
  | 60 => (4, 11)
  | 61 => (4, 12)
  | 62 => (4, 13)
  | 63 => (4, 14)
  | 64 => (4, 15)
  | 65 => (5, 6)
  | 66 => (5, 7)
  | 67 => (5, 8)
  | 68 => (5, 9)
  | 69 => (5, 10)
  | 70 => (5, 11)
  | 71 => (5, 12)
  | 72 => (5, 13)
  | 73 => (5, 14)
  | 74 => (5, 15)
  | 75 => (6, 7)
  | 76 => (6, 8)
  | 77 => (6, 9)
  | 78 => (6, 10)
  | 79 => (6, 11)
  | 80 => (6, 12)
  | 81 => (6, 13)
  | 82 => (6, 14)
  | 83 => (6, 15)
  | 84 => (7, 8)
  | 85 => (7, 9)
  | 86 => (7, 10)
  | 87 => (7, 11)
  | 88 => (7, 12)
  | 89 => (7, 13)
  | 90 => (7, 14)
  | 91 => (7, 15)
  | 92 => (8, 9)
  | 93 => (8, 10)
  | 94 => (8, 11)
  | 95 => (8, 12)
  | 96 => (8, 13)
  | 97 => (8, 14)
  | 98 => (8, 15)
  | 99 => (9, 10)
  | 100 => (9, 11)
  | 101 => (9, 12)
  | 102 => (9, 13)
  | 103 => (9, 14)
  | 104 => (9, 15)
  | 105 => (10, 11)
  | 106 => (10, 12)
  | 107 => (10, 13)
  | 108 => (10, 14)
  | 109 => (10, 15)
  | 110 => (11, 12)
  | 111 => (11, 13)
  | 112 => (11, 14)
  | 113 => (11, 15)
  | 114 => (12, 13)
  | 115 => (12, 14)
  | 116 => (12, 15)
  | 117 => (13, 14)
  | 118 => (13, 15)
  | 119 => (14, 15)
  | _ => (0, 1)

theorem pairOfFast_eq (k : Fin 120) : pairOfFast k = pairOf k := by
  revert k; decide +kernel

def allPairsFast : List (Fin 120 × Fin 16 × Fin 16) :=
  [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (5, 0, 6), (6, 0, 7), (7, 0, 8), (8, 0, 9), (9, 0, 10), (10, 0, 11), (11, 0, 12), (12, 0, 13), (13, 0, 14), (14, 0, 15), (15, 1, 2), (16, 1, 3), (17, 1, 4), (18, 1, 5), (19, 1, 6), (20, 1, 7), (21, 1, 8), (22, 1, 9), (23, 1, 10), (24, 1, 11), (25, 1, 12), (26, 1, 13), (27, 1, 14), (28, 1, 15), (29, 2, 3), (30, 2, 4), (31, 2, 5), (32, 2, 6), (33, 2, 7), (34, 2, 8), (35, 2, 9), (36, 2, 10), (37, 2, 11), (38, 2, 12), (39, 2, 13), (40, 2, 14), (41, 2, 15), (42, 3, 4), (43, 3, 5), (44, 3, 6), (45, 3, 7), (46, 3, 8), (47, 3, 9), (48, 3, 10), (49, 3, 11), (50, 3, 12), (51, 3, 13), (52, 3, 14), (53, 3, 15), (54, 4, 5), (55, 4, 6), (56, 4, 7), (57, 4, 8), (58, 4, 9), (59, 4, 10), (60, 4, 11), (61, 4, 12), (62, 4, 13), (63, 4, 14), (64, 4, 15), (65, 5, 6), (66, 5, 7), (67, 5, 8), (68, 5, 9), (69, 5, 10), (70, 5, 11), (71, 5, 12), (72, 5, 13), (73, 5, 14), (74, 5, 15), (75, 6, 7), (76, 6, 8), (77, 6, 9), (78, 6, 10), (79, 6, 11), (80, 6, 12), (81, 6, 13), (82, 6, 14), (83, 6, 15), (84, 7, 8), (85, 7, 9), (86, 7, 10), (87, 7, 11), (88, 7, 12), (89, 7, 13), (90, 7, 14), (91, 7, 15), (92, 8, 9), (93, 8, 10), (94, 8, 11), (95, 8, 12), (96, 8, 13), (97, 8, 14), (98, 8, 15), (99, 9, 10), (100, 9, 11), (101, 9, 12), (102, 9, 13), (103, 9, 14), (104, 9, 15), (105, 10, 11), (106, 10, 12), (107, 10, 13), (108, 10, 14), (109, 10, 15), (110, 11, 12), (111, 11, 13), (112, 11, 14), (113, 11, 15), (114, 12, 13), (115, 12, 14), (116, 12, 15), (117, 13, 14), (118, 13, 15), (119, 14, 15)]

theorem allPairsFast_eq :
    allPairsFast = (List.finRange 120).map fun k ↦ (k, pairOf k) := by
  decide +kernel

def insertBitFast (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  let n := v.val
  let bit := if b then 1 else 0
  let res :=
    match i.val with
    | 0 => n * 2 + bit
    | 1 => (n / 2) * 4 + bit * 2 + n % 2
    | 2 => (n / 4) * 8 + bit * 4 + n % 4
    | 3 => (n / 8) * 16 + bit * 8 + n % 8
    | _ => n + bit * 16
  ⟨res % 32, Nat.mod_lt _ (by decide)⟩

theorem insertBitFast_eq (v : Fin 16) (i : Fin 5) (b : Bool) :
    insertBitFast v i b = insertBit v i b := by
  revert v i b; decide +kernel

def initIdxFast (w : Fin 32) : Option (Fin 26) :=
  match w.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 4 => some 4
  | 5 => some 5
  | 6 => some 6
  | 7 => some 7
  | 8 => some 8
  | 9 => some 9
  | 10 => some 10
  | 11 => some 11
  | 12 => some 12
  | 13 => some 13
  | 14 => some 14
  | 15 => none
  | 16 => some 15
  | 17 => some 16
  | 18 => some 17
  | 19 => some 18
  | 20 => some 19
  | 21 => some 20
  | 22 => some 21
  | 23 => none
  | 24 => some 22
  | 25 => some 23
  | 26 => some 24
  | 27 => none
  | 28 => some 25
  | 29 => none
  | 30 => none
  | 31 => none
  | _ => none

theorem initIdxFast_eq (w : Fin 32) : initIdxFast w = initIdxOpt w := by
  revert w; decide +kernel

def initBitFast (a : Fin 26) : Fin 32 :=
  match a.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 24
  | 23 => 25
  | 24 => 26
  | 25 => 28
  | _ => 0

theorem initBitFast_eq (a : Fin 26) : initBitFast a = initBit a := by
  revert a; decide +kernel

def missBitFast (w : Fin 32) : Fin 5 :=
  match w.val with
  | 30 => 0
  | 29 => 1
  | 27 => 2
  | 23 => 3
  | 15 => 4
  | _ => 0

theorem missBitFast_eq (w : Fin 32) (hw : w ≠ 31) (hn : initIdxOpt w = none) :
    missBitFast w = missBit w := by
  revert w hw hn; decide +kernel

def vtxBitFast (v : Fin 16) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => Nat.beq (v.val % 2) 1
  | 1 => Nat.beq ((v.val / 2) % 2) 1
  | 2 => Nat.beq ((v.val / 4) % 2) 1
  | _ => Nat.beq (v.val / 8) 1

theorem vtxBitFast_eq (v : Fin 16) (i : Fin 4) : vtxBitFast v i = vtx v i := by
  revert v i; decide +kernel

def inSFast (Z : Fin 4 → Bool) (v : Fin 16) : Bool :=
  (!Z 0 || Nat.beq (v.val % 2) 1) &&
  (!Z 1 || Nat.beq ((v.val / 2) % 2) 1) &&
  (!Z 2 || Nat.beq ((v.val / 4) % 2) 1) &&
  (!Z 3 || Nat.beq (v.val / 8) 1)

theorem inSFast_eq (Z : Fin 4 → Bool) (v : Fin 16) : inSFast Z v = inS Z v := by
  have h : ∀ (b0 b1 b2 b3 : Bool) (v : Fin 16),
      inSFast (fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) v =
      inS (fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) v := by
    decide +kernel
  have hZ : Z = (fun | 0 => Z 0 | 1 => Z 1 | 2 => Z 2 | 3 => Z 3) := by
    funext i; fin_cases i <;> rfl
  rw [hZ]
  exact h (Z 0) (Z 1) (Z 2) (Z 3) v

/-! ## 2. O(1) Segre gradient and basis-tangent first-order solves -/

/-- Single-monomial symbolic Segre gradient for zero stratum `Z`. -/
def segreGradZFast (Z : Fin 4 → Bool) (v : Fin 16) : FPoly :=
  if inSFast Z v then
    let m3 : FMono := if Nat.beq (v.val / 8) 1 then [] else [(3, 1)]
    let m2 : FMono := if Nat.beq ((v.val / 4) % 2) 1 then m3 else (2, 1) :: m3
    let m1 : FMono := if Nat.beq ((v.val / 2) % 2) 1 then m2 else (1, 1) :: m2
    let m0 : FMono := if Nat.beq (v.val % 2) 1 then m1 else (0, 1) :: m1
    [(1, m0)]
  else []

theorem eval_segreGradZFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3) (v : Fin 16) :
    FPoly.eval (segreGradZFast Z v) c = segreGrad r v := by
  unfold segreGradZFast
  cases hin : inSFast Z v with
  | false =>
    simp only [Bool.false_eq_true, ite_false, FPoly.eval_nil]
    rw [inSFast_eq] at hin
    exact (segreGrad_eq_zero_of_not_inS Z hZ0 hin).symm
  | true =>
    simp only [ite_true]
    unfold segreGrad
    rw [Fin.prod_univ_four, ← vtxBitFast_eq v 0, ← vtxBitFast_eq v 1,
      ← vtxBitFast_eq v 2, ← vtxBitFast_eq v 3]
    simp only [vtxBitFast, Fin.val_zero, Fin.val_one, Fin.val_two]
    change FPoly.eval [(1, _)] c =
      (if Nat.beq (v.val % 2) 1 = true then 1 else r 0) *
      (if Nat.beq ((v.val / 2) % 2) 1 = true then 1 else r 1) *
      (if Nat.beq ((v.val / 4) % 2) 1 = true then 1 else r 2) *
      (if Nat.beq (v.val / 8) 1 = true then 1 else r 3)
    cases h0 : Nat.beq (v.val % 2) 1 <;>
    cases h1 : Nat.beq ((v.val / 2) % 2) 1 <;>
    cases h2 : Nat.beq ((v.val / 4) % 2) 1 <;>
    cases h3 : Nat.beq (v.val / 8) 1 <;>
    simp [FPoly.eval, FMono.eval, hc0, hc1, hc2, hc3] <;> ring

/-- Drop bit `j` from a 5-cube bit-index `w` if bit `j` is `false` and the result is `< 15`. -/
def dropBitFalseOpt (w : Fin 32) (j : Fin 5) : Option (Fin 16) :=
  let n := w.val
  match j.val with
  | 0 => if Nat.beq (n % 2) 0 then
           let v := n / 2; if h : v < 15 then some ⟨v, by omega⟩ else none else none
  | 1 => if Nat.beq ((n / 2) % 2) 0 then
           let v := (n / 4) * 2 + n % 2; if h : v < 15 then some ⟨v, by omega⟩ else none else none
  | 2 => if Nat.beq ((n / 4) % 2) 0 then
           let v := (n / 8) * 4 + n % 4; if h : v < 15 then some ⟨v, by omega⟩ else none else none
  | 3 => if Nat.beq ((n / 8) % 2) 0 then
           let v := (n / 16) * 8 + n % 8; if h : v < 15 then some ⟨v, by omega⟩ else none else none
  | _ => if Nat.beq (n / 16) 0 then
           let v := n % 16; if h : v < 15 then some ⟨v, by omega⟩ else none else none

theorem dropBitFalseOpt_iff (a : Fin 26) (j : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    initIdxOpt (insertBit v j false) = some a ↔ dropBitFalseOpt (initBitFast a) j = some v := by
  revert a j v hv; decide +kernel

/-- O(1) symbolic `L1` for basis tangent `basisInt a`. -/
def l1BasisFast (Z : Fin 4 → Bool) (a : Fin 26) (j : Fin 5) : FPoly :=
  match dropBitFalseOpt (initBitFast a) j with
  | none => []
  | some v => pscale (-1, []) (segreGradZFast Z v)

theorem eval_l1BasisFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3)
    (a : Fin 26) (j : Fin 5) :
    FPoly.eval (l1BasisFast Z a j) c = L1 r (fun x ↦ (basisInt a x : K)) j := by
  unfold l1BasisFast L1
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * (match initIdxOpt (insertBit v j false) with
        | some a' => (fun x ↦ (basisInt a x : K)) a'
        | none => 0) =
      if dropBitFalseOpt (initBitFast a) j = some v then segreGrad r v else 0 := by
    intro v hv
    have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
    cases ho : initIdxOpt (insertBit v j false) with
    | none =>
      have hne : dropBitFalseOpt (initBitFast a) j ≠ some v := by
        intro h; have := (dropBitFalseOpt_iff a j v hv15).mpr h; rw [ho] at this; cases this
      simp [hne]
    | some a' =>
      by_cases haa : a' = a
      · subst haa
        have hsome := (dropBitFalseOpt_iff a' j v hv15).mp ho
        simp [hsome, basisInt]
      · have hne : dropBitFalseOpt (initBitFast a) j ≠ some v := by
          intro h; have := (dropBitFalseOpt_iff a j v hv15).mpr h
          rw [ho] at this; exact haa (Option.some.inj this)
        simp [hne, basisInt, haa]
  have hsum : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * (match initIdxOpt (insertBit v j false) with
        | some a' => (fun x ↦ (basisInt a x : K)) a'
        | none => 0)) =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        if dropBitFalseOpt (initBitFast a) j = some v then segreGrad r v else 0 :=
    Finset.sum_congr rfl hterm
  trans -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      if dropBitFalseOpt (initBitFast a) j = some v then segreGrad r v else 0)
  · cases hd : dropBitFalseOpt (initBitFast a) j with
    | none => simp
    | some v =>
      have hv15 : v ≠ 15 := by
        have hall : ∀ (a : Fin 26) (j : Fin 5) (v : Fin 16),
            dropBitFalseOpt (initBitFast a) j = some v → v ≠ 15 := by decide +kernel
        exact hall a j v hd
      rw [Finset.sum_eq_single v]
      · rw [eval_pscale, eval_segreGradZFast Z hZ0 c hc0 hc1 hc2 hc3 v]
        simp [FMono.eval_nil]
      · intro u _ huv; simp [Ne.symm huv]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hv15, Finset.mem_univ v⟩) hnot
  · exact congrArg Neg.neg hsum.symm

/-- O(1) symbolic `T1` on face `0` for basis tangent `basisInt a`. -/
def t1BasisFast (Z : Fin 4 → Bool) (a : Fin 26) : FPoly :=
  let w := (initBitFast a).val
  let directTerm :=
    if Nat.beq (w % 2) 1 then
      let v := w / 2
      if h : v < 15 then pscale (-1, []) (segreGradZFast Z ⟨v, by omega⟩) else []
    else []
  let w3Term (v : Fin 16) (j : Fin 5) : FPoly :=
    let gv := segreGradZFast Z v
    if fpolyEmpty gv then [] else pscale (-1, []) (pmul gv (l1BasisFast Z a j))
  psum 8 [directTerm, w3Term 14 1, w3Term 13 2, w3Term 11 3, w3Term 7 4]

theorem t1_face0_w3_classify (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v 0 true) = none ↔ v = 14 ∨ v = 13 ∨ v = 11 ∨ v = 7) ∧
    (v = 14 → missBit (insertBit v 0 true) = 1) ∧
    (v = 13 → missBit (insertBit v 0 true) = 2) ∧
    (v = 11 → missBit (insertBit v 0 true) = 3) ∧
    (v = 7 → missBit (insertBit v 0 true) = 4) := by
  revert v hv; decide +kernel

theorem t1_face0_direct_iff (a : Fin 26) (v : Fin 16) (hv : v ≠ 15) :
    initIdxOpt (insertBit v 0 true) = some a ↔
      Nat.beq ((initBitFast a).val % 2) 1 = true ∧ (initBitFast a).val / 2 = v.val := by
  revert a v hv; decide +kernel

private theorem t1_direct_lt15 (a : Fin 26) (hodd : Nat.beq ((initBitFast a).val % 2) 1 = true) :
    (initBitFast a).val / 2 < 15 := by
  revert a hodd; decide +kernel

private theorem t1_direct_mem (a : Fin 26) (hodd : Nat.beq ((initBitFast a).val % 2) 1 = true) :
    (⟨(initBitFast a).val / 2, by have := t1_direct_lt15 a hodd; omega⟩ : Fin 16) ∈
      (((Finset.univ : Finset (Fin 16)).erase 15).filter
        fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7) := by
  revert a hodd; decide +kernel

theorem eval_t1BasisFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3)
    (a : Fin 26) :
    FPoly.eval (t1BasisFast Z a) c = T1 r (fun x ↦ (basisInt a x : K)) 0 := by
  unfold t1BasisFast T1
  dsimp only
  rw [eval_psum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hw3eval : ∀ (v : Fin 16) (j : Fin 5),
      FPoly.eval (if fpolyEmpty (segreGradZFast Z v) then []
        else pscale (-1, []) (pmul (segreGradZFast Z v) (l1BasisFast Z a j))) c =
      -(segreGrad r v * L1 r (fun x ↦ (basisInt a x : K)) j) := by
    intro v j
    split_ifs with he
    · have hg0 : segreGrad r v = 0 := by
        rw [← eval_segreGradZFast Z hZ0 c hc0 hc1 hc2 hc3 v]
        exact eval_eq_zero_of_fpolyEmpty he c
      simp [hg0]
    · rw [eval_pscale, eval_pmul, eval_segreGradZFast Z hZ0 c hc0 hc1 hc2 hc3 v,
        eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3 a j]
      simp [FMono.eval_nil]
  rw [hw3eval, hw3eval, hw3eval, hw3eval]
  -- Split RHS sum over `erase 15` into `(14, 13, 11, 7)` and the rest
  have hsplit : (Finset.univ : Finset (Fin 16)).erase 15 =
      {14, 13, 11, 7} ∪ (((Finset.univ : Finset (Fin 16)).erase 15).filter
        fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7) := by
    decide +kernel
  have hdisj : Disjoint ({14, 13, 11, 7} : Finset (Fin 16))
      (((Finset.univ : Finset (Fin 16)).erase 15).filter
        fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7) := by
    decide +kernel
  rw [hsplit, Finset.sum_union hdisj, neg_add]
  have h4 : -(∑ v ∈ ({14, 13, 11, 7} : Finset (Fin 16)),
        segreGrad r v * z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit v 0 true)) =
      -(segreGrad r 14 * L1 r (fun x ↦ (basisInt a x : K)) 1) +
      (-(segreGrad r 13 * L1 r (fun x ↦ (basisInt a x : K)) 2) +
      (-(segreGrad r 11 * L1 r (fun x ↦ (basisInt a x : K)) 3) +
      -(segreGrad r 7 * L1 r (fun x ↦ (basisInt a x : K)) 4))) := by
    have hz_w3 : ∀ (v : Fin 16) (j : Fin 5),
        initIdxOpt (insertBit v 0 true) = none →
        insertBit v 0 true ≠ 31 →
        missBit (insertBit v 0 true) = j →
        z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit v 0 true) =
          L1 r (fun x ↦ (basisInt a x : K)) j := by
      intro v j hn h31 hm; simp [z1Val, hn, h31, hm]
    have h14 := hz_w3 14 1 (by decide) (by decide) (by decide)
    have h13 := hz_w3 13 2 (by decide) (by decide) (by decide)
    have h11 := hz_w3 11 3 (by decide) (by decide) (by decide)
    have h7 := hz_w3 7 4 (by decide) (by decide) (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h14, h13, h11, h7]
    ring
  rw [h4]
  have hdir : FPoly.eval (if Nat.beq ((initBitFast a).val % 2) 1 = true then
        if h : (initBitFast a).val / 2 < 15 then
          pscale (-1, []) (segreGradZFast Z ⟨(initBitFast a).val / 2, by omega⟩)
        else [] else []) c =
      -(∑ v ∈ (((Finset.univ : Finset (Fin 16)).erase 15).filter
          fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7),
        segreGrad r v * z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit v 0 true)) := by
    have hterm : ∀ v ∈ (((Finset.univ : Finset (Fin 16)).erase 15).filter
          fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7),
        segreGrad r v * z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit v 0 true) =
        if Nat.beq ((initBitFast a).val % 2) 1 = true ∧ (initBitFast a).val / 2 = v.val then
          segreGrad r v else 0 := by
      intro v hv
      have hmem := Finset.mem_filter.mp hv
      have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hmem.1
      have hnotw3 : ¬ (v = 14 ∨ v = 13 ∨ v = 11 ∨ v = 7) := by
        rcases hmem.2 with ⟨h1, h2, h3, h4⟩; tauto
      unfold z1Val
      cases ho : initIdxOpt (insertBit v 0 true) with
      | none => exact absurd ((t1_face0_w3_classify v hv15).1.mp ho) hnotw3
      | some a' =>
        by_cases haa : a' = a
        · subst haa
          have hcond := (t1_face0_direct_iff a' v hv15).mp ho
          simp only [hcond.1, hcond.2, and_self, ite_true, basisInt, Int.cast_one, mul_one]
        · have hnc : ¬ (Nat.beq ((initBitFast a).val % 2) 1 = true ∧
              (initBitFast a).val / 2 = v.val) := by
            intro hcond
            have := (t1_face0_direct_iff a v hv15).mpr hcond
            rw [ho] at this; exact haa (Option.some.inj this)
          simp only [hnc, ite_false, basisInt, haa, Int.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hodd : Nat.beq ((initBitFast a).val % 2) 1 = true
    · have hlt : (initBitFast a).val / 2 < 15 := t1_direct_lt15 a hodd
      let v0 : Fin 16 := ⟨(initBitFast a).val / 2, by omega⟩
      have hv0_mem : v0 ∈ (((Finset.univ : Finset (Fin 16)).erase 15).filter
          fun v ↦ v ≠ 14 ∧ v ≠ 13 ∧ v ≠ 11 ∧ v ≠ 7) := t1_direct_mem a hodd
      simp only [hodd, ite_true, hlt, dite_true, true_and]
      rw [Finset.sum_eq_single v0]
      · rw [eval_pscale, eval_segreGradZFast Z hZ0 c hc0 hc1 hc2 hc3 v0]
        simp [v0, FMono.eval_nil]
      · intro u _ huv
        have hne : (initBitFast a).val / 2 ≠ u.val := fun h ↦ huv (Fin.ext h.symm)
        simp [hne]
      · intro hn; exact absurd hv0_mem hn
    · simp [hodd]
  rw [hdir]
  ring

/-- O(1) symbolic `z1` at `w : Fin 32` for basis tangent `basisInt a` (given `t1`). -/
def z1BasisFast (Z : Fin 4 → Bool) (a : Fin 26) (t1 : FPoly) (w : Fin 32) : FPoly :=
  if Nat.beq w.val (initBitFast a).val then [(1, [])]
  else match w.val with
  | 31 => t1
  | 30 => l1BasisFast Z a 0
  | 29 => l1BasisFast Z a 1
  | 27 => l1BasisFast Z a 2
  | 23 => l1BasisFast Z a 3
  | 15 => l1BasisFast Z a 4
  | _ => []

theorem eval_z1BasisFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3)
    (a : Fin 26) (t1 : FPoly) (w : Fin 32) :
    FPoly.eval (z1BasisFast Z a t1 w) c =
      z1Val r (fun x ↦ (basisInt a x : K)) (FPoly.eval t1 c) w := by
  unfold z1BasisFast z1Val
  by_cases heq : Nat.beq w.val (initBitFast a).val = true
  · simp only [heq, ite_true]
    have hw : w = initBit a := by
      rw [← initBitFast_eq]; exact Fin.ext (Nat.eq_of_beq_eq_true heq)
    subst hw
    simp [initIdxOpt_initBit, basisInt, FPoly.eval, FMono.eval]
  · simp only [heq, Bool.false_eq_true, ite_false]
    have hwne : w ≠ initBit a := by
      intro h; apply heq; rw [h, initBitFast_eq]; simp
    cases ho : initIdxOpt w with
    | some a' =>
      have haa : a' ≠ a := by
        intro h; subst h; exact hwne ((initIdxOpt_some_iff w a').mp ho).symm
      have hnotw4 : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
        have hall : ∀ (w : Fin 32), initIdxOpt w ≠ none →
            w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
          decide +kernel
        exact hall w (by rw [ho]; simp)
      rcases hnotw4 with ⟨h31, h30, h29, h27, h23, h15⟩
      have hmatch : (match w.val with
          | 31 => t1 | 30 => l1BasisFast Z a 0 | 29 => l1BasisFast Z a 1
          | 27 => l1BasisFast Z a 2 | 23 => l1BasisFast Z a 3 | 15 => l1BasisFast Z a 4
          | _ => []) = [] := by
        rcases w with ⟨n, hn⟩
        dsimp only at h31 h30 h29 h27 h23 h15 ⊢
        interval_cases n <;> first | contradiction | rfl
      rw [hmatch]
      simp [basisInt, haa]
    | none =>
      have hcases : w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
        have hall : ∀ w : Fin 32, initIdxOpt w = none →
            w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
          decide +kernel
        exact hall w ho
      rcases hcases with h | h | h | h | h | h
      · have hw31 : w = 31 := Fin.ext h
        rw [h, hw31]; simp
      · have hw30 : w = 30 := Fin.ext h
        have hm : missBit 30 = 0 := by decide
        rw [h, hw30]; simp [hm, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]
      · have hw29 : w = 29 := Fin.ext h
        have hm : missBit 29 = 1 := by decide
        rw [h, hw29]; simp [hm, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]
      · have hw27 : w = 27 := Fin.ext h
        have hm : missBit 27 = 2 := by decide
        rw [h, hw27]; simp [hm, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]
      · have hw23 : w = 23 := Fin.ext h
        have hm : missBit 23 = 3 := by decide
        rw [h, hw23]; simp [hm, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]
      · have hw15 : w = 15 := Fin.ext h
        have hm : missBit 15 = 4 := by decide
        rw [h, hw15]; simp [hm, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]

/-! ## 3. Ultra-fast O(1)-lookup `secondJetRowFast` and soundness -/

/-- The 4 weight-3 vertices `(v, missBit (insertBit v i true))` for upper face `i`. -/
def w3LowRefs (i : Fin 5) : List (Fin 16 × Fin 5) :=
  match i.val with
  | 0 => [(14, 1), (13, 2), (11, 3), (7, 4)]
  | 1 => [(14, 0), (13, 2), (11, 3), (7, 4)]
  | 2 => [(14, 0), (13, 1), (11, 3), (7, 4)]
  | 3 => [(14, 0), (13, 1), (11, 2), (7, 4)]
  | _ => [(14, 0), (13, 1), (11, 2), (7, 3)]

theorem w3LowRefs_spec (i : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v i true) = none ↔ v ∈ (w3LowRefs i).map Prod.fst) ∧
    ∀ j : Fin 5, (v, j) ∈ w3LowRefs i →
      initIdxOpt (insertBit v i true) = none ∧
      insertBit v i true ≠ 31 ∧
      missBit (insertBit v i true) = j := by
  revert i v hv; decide +kernel

private theorem w3LowRefs_subset_erase15 (i : Fin 5) :
    ((w3LowRefs i).map Prod.fst).toFinset ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
  revert i; decide +kernel

private theorem w3LowRefs_nodup_fst (i : Fin 5) :
    ((w3LowRefs i).map Prod.fst).Nodup := by
  revert i; decide +kernel

def _p_ZeroCharts_FastJet_pmulFast (p q : FPoly) : FPoly :=
  if fpolyEmpty p || fpolyEmpty q then [] else pmul p q

private theorem eval_pmulFast {K : Type*} [CommRing K] (p q : FPoly) (c : ℕ → K) :
    FPoly.eval (_p_ZeroCharts_FastJet_pmulFast p q) c = FPoly.eval p c * FPoly.eval q c := by
  unfold _p_ZeroCharts_FastJet_pmulFast
  split_ifs with hor
  · simp only [Bool.or_eq_true] at hor
    rcases hor with h1 | h2
    · simp [eval_eq_zero_of_fpolyEmpty h1 c]
    · simp [eval_eq_zero_of_fpolyEmpty h2 c]
  · exact eval_pmul p q c

/-- Fast bilinear `Q2` coefficient of `h_k` on upper face `i` for `(a, b)` (when `a = b`, this is
the diagonal `e_a^2` coefficient; when `a ≠ b`, this is the polarized `e_a * e_b` coefficient). -/
def q2CoeffFast (Z : Fin 4 → Bool) (a b : Fin 26) (t1a t1b : FPoly)
    (i : Fin 5) (u v : Fin 16) : FPoly :=
  let ui := insertBitFast u i true
  let vi := insertBitFast v i true
  let upProd :=
    if a == b then
      _p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z a t1a ui) (z1BasisFast Z a t1a vi)
    else
      padd (_p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z a t1a ui) (z1BasisFast Z b t1b vi))
           (_p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z b t1b ui) (z1BasisFast Z a t1a vi))
  let upTerm := if fpolyEmpty upProd then [] else pscale (-1, []) upProd
  let lowTerms := (w3LowRefs i).map fun ref ↦
    let g := segreGradZFast Z ref.1
    if fpolyEmpty g then []
    else
      let uj := insertBitFast u ref.2 false
      let vj := insertBitFast v ref.2 false
      let prod :=
        if a == b then
          _p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z a [] uj) (z1BasisFast Z a [] vj)
        else
          padd (_p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z a [] uj) (z1BasisFast Z b [] vj))
               (_p_ZeroCharts_FastJet_pmulFast (z1BasisFast Z b [] uj) (z1BasisFast Z a [] vj))
      _p_ZeroCharts_FastJet_pmulFast g prod
  padd upTerm (psum 8 lowTerms)

/-- Ultra-fast second-jet `LinRow` on zero stratum `Z` for `(face, a, b)`. -/
def secondJetRowFast (Z : Fin 4 → Bool) (face : Fin 5) (a b : Fin 26) : LinRow :=
  let t1a := t1BasisFast Z a
  let t1b := if a == b then t1a else t1BasisFast Z b
  allPairsFast.filterMap fun item ↦
    let k := item.1
    let u := item.2.1
    let v := item.2.2
    let c := padd (q2CoeffFast Z a b t1a t1b face u v)
                  (pscale (-1, []) (q2CoeffFast Z a b t1a t1b 0 u v))
    if fpolyEmpty c then none else some (k.val, c)

private theorem L1_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (j : Fin 5) :
    L1 r (fun x ↦ e1 x + e2 x) j = L1 r e1 j + L1 r e2 j := by
  unfold L1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases initIdxOpt (insertBit v j false) <;> simp [mul_add]

private theorem z1Val_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (t1 t2 : K) (w : Fin 32) :
    z1Val r (fun x ↦ e1 x + e2 x) (t1 + t2) w = z1Val r e1 t1 w + z1Val r e2 t2 w := by
  unfold z1Val
  cases initIdxOpt w with
  | some a => rfl
  | none => split_ifs <;> simp [L1_add]

private theorem T1_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (i : Fin 5) :
    T1 r (fun x ↦ e1 x + e2 x) i = T1 r e1 i + T1 r e2 i := by
  unfold T1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hz := z1Val_add r e1 e2 0 0 (insertBit v i true)
  rw [add_zero] at hz
  rw [hz, mul_add]

private theorem eval_q2CoeffFast_sum {K : Type*} [CommRing K] (Z : Fin 4 → Bool)
    {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (h : Fin 120 → K)
    (a b : Fin 26) (i : Fin 5) :
    let t1a := t1BasisFast Z a
    let t1b := if a == b then t1a else t1BasisFast Z b
    ∑ k : Fin 120, FPoly.eval (q2CoeffFast Z a b t1a t1b i (pairOf k).1 (pairOf k).2) (extR r) * h k =
      if a = b then
        Q2 r h (fun x ↦ (basisInt a x : K)) i
      else
        Q2 r h (fun x ↦ (basisInt a x : K) + (basisInt b x : K)) i -
        Q2 r h (fun x ↦ (basisInt a x : K)) i -
        Q2 r h (fun x ↦ (basisInt b x : K)) i := by
  dsimp only
  set ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
  set eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
  have ht1a : FPoly.eval (t1BasisFast Z a) (extR r) = T1 r ea 0 :=
    eval_t1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a
  have ht1b : FPoly.eval (if a == b then t1BasisFast Z a else t1BasisFast Z b) (extR r) = T1 r eb 0 := by
    by_cases hab : a = b
    · subst hab; simp [ht1a, ea, eb]
    · simp [hab, eval_t1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b, eb]
  have hz1a : ∀ w, FPoly.eval (z1BasisFast Z a (t1BasisFast Z a) w) (extR r) = z1Val r ea (T1 r ea 0) w := by
    intro w; rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a, ht1a]
  have hz1b : ∀ w, FPoly.eval (z1BasisFast Z b (t1BasisFast Z b) w) (extR r) = z1Val r eb (T1 r eb 0) w := by
    intro w; rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b,
      eval_t1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b]
  have hz1a0 : ∀ w, FPoly.eval (z1BasisFast Z a [] w) (extR r) = z1Val r ea 0 w := by
    intro w; rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a]; rfl
  have hz1b0 : ∀ w, FPoly.eval (z1BasisFast Z b [] w) (extR r) = z1Val r eb 0 w := by
    intro w; rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b]; rfl
  -- Helper: linear part of Q2 equals sum over w3LowRefs i
  have hQ2_expand : ∀ (e : Fin 26 → K),
      Q2 r h e i =
        ∑ k : Fin 120, (-(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
                          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) +
          ((w3LowRefs i).map fun ref ↦
            segreGrad r ref.1 *
              (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
               z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum) * h k := by
    intro e
    unfold Q2
    have hlin : -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * z2Val r h e 0 (insertBit v i true)) =
        ∑ k : Fin 120, ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
             z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum * h k := by
      have hlist_eq : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r v * z2Val r h e 0 (insertBit v i true)) =
          ((w3LowRefs i).map fun ref ↦ segreGrad r ref.1 * B2 r h e ref.2).sum := by
        have hw3_mem : ∀ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            v ∉ (w3LowRefs i).map Prod.fst → z2Val r h e 0 (insertBit v i true) = 0 := by
          intro v hv hnot
          have hv15 := Finset.ne_of_mem_erase hv
          unfold z2Val
          cases ho : initIdxOpt (insertBit v i true) with
          | some _ => rfl
          | none => exact absurd ((w3LowRefs_spec i v hv15).1.mp ho) hnot
        rw [← Finset.sum_subset (w3LowRefs_subset_erase15 i) (fun v hv hnot ↦ by
          rw [hw3_mem v hv (by simpa using hnot), mul_zero])]
        rw [List.sum_toFinset _ (w3LowRefs_nodup_fst i), List.map_map]
        congr 1
        apply List.map_congr_left
        intro ref href
        dsimp only [Function.comp_apply]
        have hv15 : ref.1 ≠ 15 := by
          have hall : ∀ (i : Fin 5) (ref : Fin 16 × Fin 5), ref ∈ w3LowRefs i → ref.1 ≠ 15 := by
            decide +kernel
          exact hall i ref href
        obtain ⟨hn, h31, hm⟩ := (w3LowRefs_spec i ref.1 hv15).2 ref.2 href
        simp [z2Val, hn, h31, hm]
      rw [hlist_eq]
      -- Push negation and swap sum over Fin 120 and w3LowRefs i
      have hswap : ∀ l : List (Fin 16 × Fin 5),
          -(l.map fun ref ↦ segreGrad r ref.1 * B2 r h e ref.2).sum =
          ∑ k : Fin 120, (l.map fun ref ↦
            segreGrad r ref.1 *
              (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
               z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum * h k := by
        intro l
        induction l with
        | nil => simp
        | cons ref rest ih =>
          simp only [List.map_cons, List.sum_cons, neg_add, ih, add_mul, Finset.sum_add_distrib]
          congr 1
          unfold B2
          simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      exact hswap (w3LowRefs i)
    rw [hlin]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Evaluate LHS term by term
  have hlhs_term (k : Fin 120) :
      FPoly.eval (q2CoeffFast Z a b (t1BasisFast Z a) (if a == b then t1BasisFast Z a else t1BasisFast Z b)
        i (pairOf k).1 (pairOf k).2) (extR r) =
      if a = b then
        -(z1Val r ea (T1 r ea 0) (insertBit (pairOf k).1 i true) *
          z1Val r ea (T1 r ea 0) (insertBit (pairOf k).2 i true)) +
        ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
             z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum
      else
        -(z1Val r ea (T1 r ea 0) (insertBit (pairOf k).1 i true) *
          z1Val r eb (T1 r eb 0) (insertBit (pairOf k).2 i true) +
          z1Val r eb (T1 r eb 0) (insertBit (pairOf k).1 i true) *
          z1Val r ea (T1 r ea 0) (insertBit (pairOf k).2 i true)) +
        ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
             z1Val r eb 0 (insertBit (pairOf k).2 ref.2 false) +
             z1Val r eb 0 (insertBit (pairOf k).1 ref.2 false) *
             z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum := by
    unfold q2CoeffFast
    dsimp only
    rw [eval_padd, eval_psum, List.map_map]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ite_true]
      congr 1
      · split_ifs with he
        · have h0 := eval_eq_zero_of_fpolyEmpty he (extR r)
          rw [eval_pmulFast, insertBitFast_eq, insertBitFast_eq, hz1a, hz1a] at h0
          rw [FPoly.eval_nil, h0, neg_zero]
        · rw [eval_pscale, eval_pmulFast, insertBitFast_eq, insertBitFast_eq, hz1a, hz1a]
          simp [FMono.eval_nil]
      · congr 1
        apply List.map_congr_left
        intro ref _
        dsimp only [Function.comp_apply]
        split_ifs with he
        · have hg0 : segreGrad r ref.1 = 0 := by
            rw [← eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1]
            exact eval_eq_zero_of_fpolyEmpty he (extR r)
          simp [hg0]
        · rw [eval_pmulFast, eval_pmulFast, eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1,
            insertBitFast_eq, insertBitFast_eq, hz1a0, hz1a0]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hab, hbeq, Bool.false_eq_true, ite_false]
      congr 1
      · split_ifs with he
        · have h0 := eval_eq_zero_of_fpolyEmpty he (extR r)
          rw [eval_padd, eval_pmulFast, eval_pmulFast, insertBitFast_eq, insertBitFast_eq,
            hz1a, hz1b, hz1b, hz1a] at h0
          rw [FPoly.eval_nil, h0, neg_zero]
        · rw [eval_pscale, eval_padd, eval_pmulFast, eval_pmulFast, insertBitFast_eq,
            insertBitFast_eq, hz1a, hz1b, hz1b, hz1a]
          simp [FMono.eval_nil]
      · congr 1
        apply List.map_congr_left
        intro ref _
        dsimp only [Function.comp_apply]
        split_ifs with he
        · have hg0 : segreGrad r ref.1 = 0 := by
            rw [← eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1]
            exact eval_eq_zero_of_fpolyEmpty he (extR r)
          simp [hg0]
        · rw [eval_pmulFast, eval_padd, eval_pmulFast, eval_pmulFast,
            eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1,
            insertBitFast_eq, insertBitFast_eq, hz1a0, hz1b0, hz1b0, hz1a0]
  simp_rw [hlhs_term]
  by_cases hab : a = b
  · simp only [hab, ite_true, hQ2_expand]
  · simp only [hab, ite_false]
    rw [hQ2_expand (fun x ↦ ea x + eb x), hQ2_expand ea, hQ2_expand eb,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT := T1_add r ea eb 0
    have hz_up1 := z1Val_add r ea eb (T1 r ea 0) (T1 r eb 0) (insertBit (pairOf k).1 i true)
    have hz_up2 := z1Val_add r ea eb (T1 r ea 0) (T1 r eb 0) (insertBit (pairOf k).2 i true)
    rw [hT, hz_up1, hz_up2]
    have hlow_diff : ∀ l : List (Fin 16 × Fin 5),
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).2 ref.2 false))).sum -
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum -
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r eb 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r eb 0 (insertBit (pairOf k).2 ref.2 false))).sum =
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r eb 0 (insertBit (pairOf k).2 ref.2 false) +
           z1Val r eb 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons ref rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := z1Val_add r ea eb 0 0 (insertBit (pairOf k).1 ref.2 false)
        have h2 := z1Val_add r ea eb 0 0 (insertBit (pairOf k).2 ref.2 false)
        rw [add_zero] at h1 h2
        rw [h1, h2]
        linear_combination ih
    linear_combination (hlow_diff (w3LowRefs i)).symm * h k

/-- **Master Soundness Theorem for `secondJetRowFast`**:
every fast second-jet row vanishes on `(extR r, extH h)` whenever `quadPoly r h` is `Consistent5`. -/
theorem linEval_secondJetRowFast_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (secondJetRowFast Z face a b) = 0 := by
  unfold secondJetRowFast
  dsimp only
  set t1a := t1BasisFast Z a
  set t1b := if a == b then t1a else t1BasisFast Z b
  rw [allPairsFast_eq]
  have hfm : ∀ l : List (Fin 120),
      linEval (extR r) (extH h)
        ((l.map fun k ↦ (k, pairOf k)).filterMap fun item ↦
          let c := padd (q2CoeffFast Z a b t1a t1b face item.2.1 item.2.2)
            (pscale (-1, []) (q2CoeffFast Z a b t1a t1b 0 item.2.1 item.2.2))
          if fpolyEmpty c then none else some (item.1.val, c)) =
      (l.map fun k ↦
        (FPoly.eval (q2CoeffFast Z a b t1a t1b face (pairOf k).1 (pairOf k).2) (extR r) -
         FPoly.eval (q2CoeffFast Z a b t1a t1b 0 (pairOf k).1 (pairOf k).2) (extR r)) * h k).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.map_cons, List.filterMap_cons, List.sum_cons]
      split_ifs with he
      · have h0 := eval_eq_zero_of_fpolyEmpty he (extR r)
        rw [eval_padd, eval_pscale] at h0
        simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul] at h0
        rw [ih]; linear_combination -(h k) * h0
      · simp only [linEval_cons, ih, eval_padd, eval_pscale, FMono.eval_nil, Int.cast_neg,
          Int.cast_one, mul_one, neg_one_mul, extH, Fin.is_lt, dite_true]
        ring
  rw [hfm]
  have hsum_fin : ((List.finRange 120).map fun k ↦
      (FPoly.eval (q2CoeffFast Z a b t1a t1b face (pairOf k).1 (pairOf k).2) (extR r) -
       FPoly.eval (q2CoeffFast Z a b t1a t1b 0 (pairOf k).1 (pairOf k).2) (extR r)) * h k).sum =
      (∑ k : Fin 120, FPoly.eval (q2CoeffFast Z a b t1a t1b face (pairOf k).1 (pairOf k).2) (extR r) * h k) -
      (∑ k : Fin 120, FPoly.eval (q2CoeffFast Z a b t1a t1b 0 (pairOf k).1 (pairOf k).2) (extR r) * h k) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange 120), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr (by ext k; simp) fun k _ ↦ by ring
  rw [hsum_fin, eval_q2CoeffFast_sum Z hZ0 h a b face, eval_q2CoeffFast_sum Z hZ0 h a b 0]
  split_ifs
  · exact secondJet_eq_zero hc face _
  · have h1 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K) + (basisInt b x : K))
    have h2 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K))
    have h3 := secondJet_eq_zero hc face (fun x ↦ (basisInt b x : K))
    linear_combination h1 - h2 - h3

/-! ## 4. O(log N) binary-trie SLP execution engine (`chartSLPOkFast`) -/

inductive RowTree where
  | leaf
  | node (val : LinRow) (l r : RowTree)

def RowTree.get : RowTree → ℕ → LinRow
  | .leaf, _ => []
  | .node v _ _, 0 => v
  | .node _ l r, m + 1 =>
    if Nat.beq (m % 2) 0 then l.get (m / 2) else r.get (m / 2)

def RowTree.set (t : RowTree) (n : ℕ) (x : LinRow) : RowTree :=
  match t, n with
  | .leaf, 0 => .node x .leaf .leaf
  | .leaf, m + 1 =>
    if Nat.beq (m % 2) 0 then .node [] (RowTree.set .leaf (m / 2) x) .leaf
    else .node [] .leaf (RowTree.set .leaf (m / 2) x)
  | .node _ l r, 0 => .node x l r
  | .node v l r, m + 1 =>
    if Nat.beq (m % 2) 0 then .node v (l.set (m / 2) x) r
    else .node v l (r.set (m / 2) x)
termination_by n

theorem RowTree.eval_get_leaf {K : Type*} [CommRing K] (c h : ℕ → K) (n : ℕ) :
    linEval c h (RowTree.leaf.get n) = 0 := rfl

theorem RowTree.eval_get_set {K : Type*} [CommRing K] (c h : ℕ → K)
    (t : RowTree) (idx : ℕ) (x : LinRow)
    (ht : ∀ m, linEval c h (t.get m) = 0) (hx : linEval c h x = 0) :
    ∀ m, linEval c h ((t.set idx x).get m) = 0 := by
  induction idx using Nat.strong_induction_on generalizing t with
  | ind idx ih =>
    intro m
    cases t with
    | leaf =>
      cases idx with
      | zero =>
        rw [RowTree.set]
        cases m with
        | zero => exact hx
        | succ k => unfold RowTree.get; split_ifs <;> rfl
      | succ d =>
        rw [RowTree.set]
        by_cases hev : Nat.beq (d % 2) 0 = true
        · simp only [hev, ite_true]
          cases m with
          | zero => rfl
          | succ k =>
            unfold RowTree.get
            split_ifs
            · exact ih (d / 2) (by omega) .leaf (fun _ ↦ rfl) (k / 2)
            · rfl
        · simp only [hev, Bool.false_eq_true, ite_false]
          cases m with
          | zero => rfl
          | succ k =>
            unfold RowTree.get
            split_ifs
            · rfl
            · exact ih (d / 2) (by omega) .leaf (fun _ ↦ rfl) (k / 2)
    | node v l r =>
      have hv0 : linEval c h v = 0 := ht 0
      have hl0 : ∀ k, linEval c h (l.get k) = 0 := fun k ↦ by
        have := ht (2 * k + 1)
        have hmod : Nat.beq ((2 * k) % 2) 0 = true := by
          have : (2 * k) % 2 = 0 := by omega
          simp [this]
        have hdiv : (2 * k) / 2 = k := by omega
        simpa [RowTree.get, hmod, hdiv] using this
      have hr0 : ∀ k, linEval c h (r.get k) = 0 := fun k ↦ by
        have := ht (2 * k + 2)
        have hmod : Nat.beq ((2 * k + 1) % 2) 0 = false := by
          have h1 : (2 * k + 1) % 2 = 1 := by omega
          rw [h1]; rfl
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simpa [RowTree.get, hmod, hdiv] using this
      cases idx with
      | zero =>
        rw [RowTree.set]
        cases m with
        | zero => exact hx
        | succ k => unfold RowTree.get; split_ifs; exact hl0 _; exact hr0 _
      | succ d =>
        rw [RowTree.set]
        by_cases hev : Nat.beq (d % 2) 0 = true
        · simp only [hev, ite_true]
          cases m with
          | zero => exact hv0
          | succ k =>
            unfold RowTree.get
            split_ifs
            · exact ih (d / 2) (by omega) l hl0 (k / 2)
            · exact hr0 _
        · simp only [hev, Bool.false_eq_true, ite_false]
          cases m with
          | zero => exact hv0
          | succ k =>
            unfold RowTree.get
            split_ifs
            · exact hl0 _
            · exact ih (d / 2) (by omega) r hr0 (k / 2)

def RowTree.ofListAux (t : RowTree) (idx : ℕ) : List LinRow → RowTree × ℕ
  | [] => (t, idx)
  | r :: rest => RowTree.ofListAux (t.set idx r) (idx + 1) rest

theorem RowTree.eval_ofListAux {K : Type*} [CommRing K] (c h : ℕ → K) :
    ∀ (l : List LinRow) (t : RowTree) (idx : ℕ),
      (∀ m, linEval c h (t.get m) = 0) →
      (∀ r ∈ l, linEval c h r = 0) →
      ∀ m, linEval c h ((RowTree.ofListAux t idx l).1.get m) = 0
  | [], t, _, ht, _ => ht
  | r :: rest, t, idx, ht, hl =>
    RowTree.eval_ofListAux c h rest (t.set idx r) (idx + 1)
      (RowTree.eval_get_set c h t idx r ht (hl r (by simp)))
      (fun x hx ↦ hl x (by simp [hx]))

def execElimStepFast (t : RowTree) (guards : List FPoly) : ElimStep → Option LinRow
  | .comb terms =>
    some (linSum 32 (terms.map fun p ↦ linScale p.2 (t.get p.1)))
  | .divGuard prev gIdx quot =>
    let g := guards.getD gIdx []
    let rPrev := t.get prev
    if !fpolyEmpty g && linBeq (linScale g quot) rPrev then some quot else none
  | .divInt prev d quot =>
    let rPrev := t.get prev
    if !izero d && linBeq (linScale [(d, [])] quot) rPrev then some quot else none

def runElimStepsFast (guards : List FPoly) : RowTree → ℕ → List ElimStep → Option RowTree
  | t, _, [] => some t
  | t, nextIdx, s :: rest =>
    match execElimStepFast t guards s with
    | some newRow => runElimStepsFast guards (t.set nextIdx newRow) (nextIdx + 1) rest
    | none => none

private theorem execElimStepFast_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {t : RowTree} {guards : List FPoly} {s : ElimStep} {newRow : LinRow}
    (ht : ∀ m, linEval c h (t.get m) = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execElimStepFast t guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms =>
    simp only [execElimStepFast, Option.some.injEq] at hs
    rw [← hs, linEval_linSum, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, linEval_linScale, ht, mul_zero]
  | divGuard prev gIdx quot =>
    simp only [execElimStepFast, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d quot =>
    simp only [execElimStepFast, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hd_ne : d ≠ 0 := by intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runElimStepsFast_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0) :
    ∀ (steps : List ElimStep) (t finalT : RowTree) (nextIdx : ℕ),
      (∀ m, linEval c h (t.get m) = 0) →
      runElimStepsFast guards t nextIdx steps = some finalT →
      ∀ m, linEval c h (finalT.get m) = 0
  | [], t, finalT, _, ht, hrun => by
    simp only [runElimStepsFast, Option.some.injEq] at hrun; exact hrun ▸ ht
  | s :: rest, t, finalT, nextIdx, ht, hrun => by
    simp only [runElimStepsFast] at hrun
    cases hx : execElimStepFast t guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      have hnew := execElimStepFast_sound ht hguards hx
      exact runElimStepsFast_sound hguards rest (t.set nextIdx newRow) finalT (nextIdx + 1)
        (RowTree.eval_get_set c h t nextIdx newRow ht hnew) hrun

/-- Fast symbolic kernel check using O(1) `pairOfFast`, `inSFast`, `segreGradZFast`. -/
def dirOutSymFast (Z : Fin 4 → Bool) (w : Fin 16) (k : Fin 120) : FPoly :=
  let p := pairOfFast k
  if p.1 == w then segreGradZFast Z p.2
  else if p.2 == w then segreGradZFast Z p.1
  else []

def dirMobSymFast (Z : Fin 4 → Bool) (k : Fin 120) : FPoly :=
  let p := pairOfFast k
  if inSFast Z p.1 && inSFast Z p.2 then
    padd (segreGradZFast Z p.1) (segreGradZFast Z p.2)
  else []

def rowAnnihilatesKnownFast (Z : Fin 4 → Bool) (row : LinRow) : Bool :=
  fpolyEmpty (linDot row (dirMobSymFast Z)) &&
  ((List.finRange 16).filter fun w ↦ !inSFast Z w).all fun w ↦
    fpolyEmpty (linDot row (dirOutSymFast Z w))

private theorem eval_dirOutSymFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (w : Fin 16) (k : Fin 120) :
    FPoly.eval (dirOutSymFast Z w k) (extR r) = dirOut r w k := by
  unfold dirOutSymFast dirOut
  dsimp only
  rw [pairOfFast_eq]
  by_cases h1 : (pairOf k).1 = w
  · simp [h1, eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
  · by_cases h2 : (pairOf k).2 = w
    · simp [h1, h2, eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
    · simp [h1, h2]

private theorem eval_dirMobSymFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (k : Fin 120) :
    FPoly.eval (dirMobSymFast Z k) (extR r) = dirMob Z r k := by
  unfold dirMobSymFast dirMob
  dsimp only
  rw [pairOfFast_eq, inSFast_eq, inSFast_eq]
  split_ifs
  · rw [eval_padd, eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl,
      eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
  · rfl

theorem linEval_hKnown_eq_zero_of_rowAnnihilatesKnownFast {K : Type*} [CommRing K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (a : Fin 16 → K) (κ : K) {row : LinRow}
    (hok : rowAnnihilatesKnownFast Z row = true) :
    linEval (extR r) (extH (hKnown Z r a κ)) row = 0 := by
  simp only [rowAnnihilatesKnownFast, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hmob, hout⟩ := hok
  have hext : extH (hKnown Z r a κ) =
      fun n ↦ (∑ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
        a w * extH (dirOut r w) n) + κ * extH (dirMob Z r) n := by
    funext n
    by_cases hn : n < 120
    · simp only [extH, hn, dite_true]; exact hKnown_eq_sum_dirs Z r a κ ⟨n, hn⟩
    · simp only [extH, hn, dite_false, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hext, linEval_add, linEval_sum, linEval_smul]
  have hmob0 : linEval (extR r) (extH (dirMob Z r)) row = 0 := by
    rw [← eval_linDot row (dirMobSymFast Z) (dirMob Z r) (extR r) (eval_dirMobSymFast Z hZ0)]
    exact eval_eq_zero_of_fpolyEmpty hmob (extR r)
  have hout0 : ∀ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
      linEval (extR r) (fun n ↦ a w * extH (dirOut r w) n) row = 0 := by
    intro w hw
    rw [linEval_smul]
    have hwlist : w ∈ (List.finRange 16).filter (fun w ↦ !inSFast Z w) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, inSFast_eq]
      exact (Finset.mem_filter.mp hw).2
    have hd0 : linEval (extR r) (extH (dirOut r w)) row = 0 := by
      rw [← eval_linDot row (dirOutSymFast Z w) (dirOut r w) (extR r) (eval_dirOutSymFast Z hZ0 w)]
      exact eval_eq_zero_of_fpolyEmpty (hout w hwlist) (extR r)
    rw [hd0, mul_zero]
  rw [Finset.sum_eq_zero hout0, hmob0, mul_zero, add_zero]

/-- Ultra-fast pure-kernel chart SLP checker (`O(log N)` trie + `O(1)` second-jet rows). -/
def chartSLPOkFast (Z : Fin 4 → Bool) (axis : Fin 4)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep) (targetRowIdxs : List ℕ) : Bool :=
  let jetRows := rowSpecs.map fun s ↦ secondJetRowFast Z s.1 s.2.1 s.2.2
  let initRows := gaugeRows Z axis ++ jetRows
  let (t0, nextIdx) := RowTree.ofListAux .leaf 0 initRows
  let targets := (List.finRange 120).zipWith
    (fun (k : Fin 120) (idx : ℕ) ↦ (idx, ([(k.val, ([(1, [])] : FPoly))] : LinRow)))
    targetRowIdxs
  Nat.beq targetRowIdxs.length 120 &&
  jetRows.all (rowAnnihilatesKnownFast Z) &&
  match runElimStepsFast (chartGuards Z axis) t0 nextIdx steps with
  | none => false
  | some finalT => targets.all fun p ↦ linBeq (finalT.get p.1) p.2

/-- **Master Fast Chart SLP Soundness Theorem**. -/
theorem h_eq_hKnown_of_chartSLPOkFast {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (axis : Fin 4)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisNotZ : Z axis = false)
    (haxisP1 : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep) (targetRowIdxs : List ℕ)
    (hok : chartSLPOkFast Z axis rowSpecs steps targetRowIdxs = true) :
    ∃ (a : Fin 16 → K) (κ : K),
      (∀ v : Fin 16, inS Z v = true → a v = 0) ∧
      ∀ k : Fin 120, h k = hKnown Z r a κ k := by
  let a : Fin 16 → K := fun v ↦ if inS Z v then 0 else h (pairIdx v 15)
  let κ : K := h (pairIdx (lagIdx axis) 15) / (r axis + 1)
  have ha_supp : ∀ v : Fin 16, inS Z v = true → a v = 0 := fun v hv ↦ by simp [a, hv]
  refine ⟨a, κ, ha_supp, ?_⟩
  let h' : Fin 120 → K := fun k ↦ h k - hKnown Z r a κ k
  have hsub : extH h' = fun n ↦ extH h n - extH (hKnown Z r a κ) n := by
    funext n; by_cases hn : n < 120 <;> simp [extH, hn, h']
  unfold chartSLPOkFast at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hlen, hann⟩, hslp⟩ := hok
  have hlen' : targetRowIdxs.length = 120 := Nat.eq_of_beq_eq_true hlen
  have hgauge_zero : ∀ k ∈ gaugeIdxs Z axis, h' k = 0 := by
    intro k hk
    unfold gaugeIdxs at hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk1
      have hv_out : inS Z v = false := by have := (List.mem_filter.mp hv).2; simpa using this
      have hv_lt : v < 15 := by
        have hv15 : v ≠ 15 := by intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
        omega
      change h (pairIdx v 15) - hKnown Z r a κ (pairIdx v 15) = 0
      unfold hKnown; rw [pairOf_pairIdx v 15 hv_lt]; simp [hv_out, inS_top Z, a]
    · simp only [List.mem_singleton] at hk2; subst hk2
      have hlag_lt : lagIdx axis < 15 := by fin_cases axis <;> decide
      have hlag_in : inS Z (lagIdx axis) = true := inS_lagIdx Z axis haxisNotZ
      change h (pairIdx (lagIdx axis) 15) - hKnown Z r a κ (pairIdx (lagIdx axis) 15) = 0
      unfold hKnown; rw [pairOf_pairIdx (lagIdx axis) 15 hlag_lt]
      simp only [hlag_in, inS_top Z, Bool.and_self, ite_true, zero_add, segreGrad_lagIdx,
        segreGrad_top, κ]
      rw [div_mul_cancel₀ _ haxisP1, sub_self]
  have hinit : ∀ row ∈ gaugeRows Z axis ++
      rowSpecs.map (fun s ↦ secondJetRowFast Z s.1 s.2.1 s.2.2),
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hg | hj
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [linEval_cons, linEval_nil, FPoly.eval, extH, hgauge_zero k hk]
    · have hann_row : rowAnnihilatesKnownFast Z row = true := (List.all_eq_true.mp hann) row hj
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hj
      rw [hsub, linEval_sub, linEval_secondJetRowFast_eq_zero Z hZ0 hc,
        linEval_hKnown_eq_zero_of_rowAnnihilatesKnownFast Z hZ0 a κ hann_row, sub_self]
  have hguards : ∀ g ∈ chartGuards Z axis, FPoly.eval g (extR r) ≠ 0 := by
    intro g hg
    unfold chartGuards at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg1
      have hif : Z i = false := by have := (List.mem_filter.mp hi).2; simpa using this
      have hev : FPoly.eval (FPoly.var i.val) (extR r) = r i := eval_stdRSym r i
      rw [hev]; exact hZne i hif
    · simp only [List.mem_singleton] at hg2; subst hg2
      rw [eval_padd]
      have hev : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
      rw [hev]; simpa [FPoly.eval] using haxisP1
  set initRows := gaugeRows Z axis ++ rowSpecs.map (fun s ↦ secondJetRowFast Z s.1 s.2.1 s.2.2)
  have ht0 : ∀ m, linEval (extR r) (extH h') ((RowTree.ofListAux .leaf 0 initRows).1.get m) = 0 :=
    RowTree.eval_ofListAux (extR r) (extH h') initRows .leaf 0 (fun _ ↦ rfl) hinit
  cases hrun : runElimStepsFast (chartGuards Z axis)
      (RowTree.ofListAux .leaf 0 initRows).1 (RowTree.ofListAux .leaf 0 initRows).2 steps with
  | none => rw [hrun] at hslp; cases hslp
  | some finalT =>
    rw [hrun] at hslp
    have hfinal := runElimStepsFast_sound hguards steps _ finalT _ ht0 hrun
    intro k
    have hmem : (targetRowIdxs[k.val]'(by omega), ([(k.val, ([(1, [])] : FPoly))] : LinRow)) ∈
        (List.finRange 120).zipWith
          (fun (k : Fin 120) (idx : ℕ) ↦ (idx, ([(k.val, ([(1, [])] : FPoly))] : LinRow)))
          targetRowIdxs := by
      rw [List.mem_iff_getElem]
      refine ⟨k.val, by simp [hlen'], ?_⟩
      simp
    have hbeq := (List.all_eq_true.mp hslp) _ hmem
    have hz := linEval_of_linBeq hbeq (extR r) (extH h')
    rw [hfinal] at hz
    symm at hz
    simp only [linEval_cons, linEval_nil, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
      Int.cast_one, mul_one, add_zero, one_mul, extH, Fin.is_lt, dite_true] at hz
    exact sub_eq_zero.mp hz

/-! ## 5. Ultra-fast third-jet evaluator for `hKnown Z` (`thirdJetKnownFast`) -/

/-- Fast symbolic `hKnownSym` using O(1) `pairOfFast`, `inSFast`, `segreGradZFast`. -/
def hKnownSymFast (Z : Fin 4 → Bool) (u v : Fin 16) : FPoly :=
  let inu := inSFast Z u
  let inv := inSFast Z v
  let gu := segreGradZFast Z u
  let gv := segreGradZFast Z v
  let t1 := if inu then [] else if fpolyEmpty gv then [] else pmul (FPoly.var (5 + u.val)) gv
  let t2 := if inv then [] else if fpolyEmpty gu then [] else pmul (FPoly.var (5 + v.val)) gu
  let t3 := if inu && inv then pmul (FPoly.var 4) (padd gu gv) else []
  padd (padd t1 t2) t3

private theorem eval_hKnownSymFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K) (k : Fin 120) :
    FPoly.eval (hKnownSymFast Z (pairOf k).1 (pairOf k).2) (extZParam r κ a) = hKnown Z r a κ k := by
  have ha_eval : ∀ v : Fin 16, FPoly.eval (FPoly.var (5 + v.val)) (extZParam r κ a) = a v := by
    intro v
    simp only [FPoly.var, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
      Int.cast_one, one_mul, mul_one, pow_one, add_zero]
    rw [Nat.add_comm 5 v.val]; simp [extZParam, v.is_lt]
  have hκ_eval : FPoly.eval (FPoly.var 4) (extZParam r κ a) = κ := by
    simp [FPoly.var, FPoly.eval, FMono.eval, extZParam]
  unfold hKnownSymFast hKnown
  dsimp only
  rw [inSFast_eq, inSFast_eq, eval_padd, eval_padd]
  congr 1
  · congr 1
    · split_ifs with h1 h2
      · rfl
      · have hg0 : segreGrad r (pairOf k).2 = 0 := by
          rw [← eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl (pairOf k).2]
          exact eval_eq_zero_of_fpolyEmpty h2 _
        simp [hg0]
      · rw [eval_pmul, ha_eval, eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl]
    · split_ifs with h1 h2
      · rfl
      · have hg0 : segreGrad r (pairOf k).1 = 0 := by
          rw [← eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl (pairOf k).1]
          exact eval_eq_zero_of_fpolyEmpty h2 _
        simp [hg0]
      · rw [eval_pmul, ha_eval, eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl]
  · split_ifs
    · rw [eval_pmul, hκ_eval, eval_padd,
        eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl,
        eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl]
    · rfl

/-- Precomputed `z1` values for a sparse tangent `es : List (Fin 26 × ℤ)`. -/
structure Z1Cache where
  es : List (Fin 26 × ℤ)
  l0 : FPoly
  l1 : FPoly
  l2 : FPoly
  l3 : FPoly
  l4 : FPoly
  t1 : FPoly

def mkZ1Cache (Z : Fin 4 → Bool) (es : List (Fin 26 × ℤ)) : Z1Cache :=
  let sumL (j : Fin 5) : FPoly :=
    psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 j))
  let sumT : FPoly :=
    psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (t1BasisFast Z p.1))
  ⟨es, sumL 0, sumL 1, sumL 2, sumL 3, sumL 4, sumT⟩

def Z1Cache.get (zc : Z1Cache) (useT1 : Bool) (w : Fin 32) : FPoly :=
  match w.val with
  | 31 => if useT1 then zc.t1 else []
  | 30 => zc.l0
  | 29 => zc.l1
  | 27 => zc.l2
  | 23 => zc.l3
  | 15 => zc.l4
  | n =>
    let coef := zc.es.foldl (fun acc p ↦ if Nat.beq (initBitFast p.1).val n then acc + p.2 else acc) 0
    if izero coef then [] else [(coef, [])]

/-- Sparse integer tangent vector `evalEs es : Fin 26 → K`. -/
def evalEs {K : Type*} [CommRing K] (es : List (Fin 26 × ℤ)) (a : Fin 26) : K :=
  (es.foldl (fun acc p ↦ if p.1 == a then acc + p.2 else acc) 0 : ℤ)

private theorem foldl_add_shift (es : List (Fin 26 × ℤ)) (f : Fin 26 → Bool) (acc : ℤ) :
    es.foldl (fun s p ↦ if f p.1 then s + p.2 else s) acc =
      acc + es.foldl (fun s p ↦ if f p.1 then s + p.2 else s) 0 := by
  induction es generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons]
    split_ifs
    · rw [ih (acc + p.2), ih (0 + p.2)]; omega
    · exact ih acc

private theorem evalEs_eq_sum {K : Type*} [CommRing K] (es : List (Fin 26 × ℤ)) (a : Fin 26) :
    evalEs (K := K) es a = (es.map fun p ↦ (p.2 : K) * (basisInt p.1 a : K)).sum := by
  unfold evalEs
  induction es with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · have hpa : p.1 = a := eq_of_beq h
      rw [foldl_add_shift rest (fun x ↦ x == a) (0 + p.2)]
      simp only [zero_add, Int.cast_add, ih, basisInt, hpa, ite_true, Int.cast_one, mul_one]
    · have hpa : p.1 ≠ a := fun heq ↦ h (beq_iff_eq.mpr heq)
      simp only [ih, basisInt, Ne.symm hpa, ite_false, Int.cast_zero, mul_zero, zero_add]

private theorem L1_evalEs {K : Type*} [CommRing K] (r : Fin 4 → K) (es : List (Fin 26 × ℤ)) (j : Fin 5) :
    L1 r (evalEs es) j = (es.map fun p ↦ (p.2 : K) * L1 r (fun x ↦ (basisInt p.1 x : K)) j).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold L1
    rw [Finset.sum_eq_zero]
    · simp
    · intro v _
      cases initIdxOpt (insertBit v j false) <;> simp [evalEs]
  | cons p rest ih =>
    have hfn : (evalEs (K := K) (p :: rest)) =
        fun x ↦ (p.2 : K) * (basisInt p.1 x : K) + evalEs rest x := by
      funext x; rw [evalEs_eq_sum, evalEs_eq_sum]; simp
    rw [hfn, L1_add, List.map_cons, List.sum_cons, ih]
    congr 1
    unfold L1
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases initIdxOpt (insertBit v j false) with
    | none => simp
    | some _ => simp; ring

private theorem T1_evalEs {K : Type*} [CommRing K] (r : Fin 4 → K) (es : List (Fin 26 × ℤ)) (i : Fin 5) :
    T1 r (evalEs es) i = (es.map fun p ↦ (p.2 : K) * T1 r (fun x ↦ (basisInt p.1 x : K)) i).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold T1
    rw [Finset.sum_eq_zero]
    · simp
    · intro v _
      have hz0 : z1Val r (evalEs (K := K) []) 0 (insertBit v i true) = 0 := by
        unfold z1Val
        cases initIdxOpt (insertBit v i true) with
        | some a => simp [evalEs]
        | none =>
          split_ifs
          · rfl
          · have := L1_evalEs r [] (missBit (insertBit v i true)); simpa using this
      rw [hz0, mul_zero]
  | cons p rest ih =>
    have hfn : (evalEs (K := K) (p :: rest)) =
        fun x ↦ (p.2 : K) * (basisInt p.1 x : K) + evalEs rest x := by
      funext x; rw [evalEs_eq_sum, evalEs_eq_sum]; simp
    rw [hfn, T1_add, List.map_cons, List.sum_cons, ih]
    congr 1
    unfold T1
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hzsmul : ∀ (w : Fin 32),
        z1Val r (fun x ↦ (p.2 : K) * (basisInt p.1 x : K)) 0 w =
        (p.2 : K) * z1Val r (fun x ↦ (basisInt p.1 x : K)) 0 w := by
      intro w
      unfold z1Val
      cases initIdxOpt w with
      | some a => rfl
      | none =>
        split_ifs
        · simp
        · unfold L1
          rw [mul_neg, Finset.mul_sum]
          apply congrArg Neg.neg
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          cases initIdxOpt (insertBit u (missBit w) false) with
          | none => simp
          | some _ => simp; ring
    rw [hzsmul]; ring

private theorem eval_mkZ1Cache_get {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3)
    (es : List (Fin 26 × ℤ)) (useT1 : Bool) (w : Fin 32) :
    FPoly.eval ((mkZ1Cache Z es).get useT1 w) c =
      z1Val r (evalEs es) (if useT1 then T1 r (evalEs es) 0 else 0) w := by
  have hevalL : ∀ j : Fin 5,
      FPoly.eval (psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 j))) c =
      L1 r (evalEs es) j := by
    intro j
    rw [eval_psum, List.map_map, L1_evalEs]
    congr 1
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply]
    split_ifs with hz
    · simp [eq_zero_of_izero hz]
    · rw [eval_pscale, eval_l1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]; simp [FMono.eval_nil]
  have hevalT :
      FPoly.eval (psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (t1BasisFast Z p.1))) c =
      T1 r (evalEs es) 0 := by
    rw [eval_psum, List.map_map, T1_evalEs]
    congr 1
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply]
    split_ifs with hz
    · simp [eq_zero_of_izero hz]
    · rw [eval_pscale, eval_t1BasisFast Z hZ0 c hc0 hc1 hc2 hc3]; simp [FMono.eval_nil]
  unfold Z1Cache.get mkZ1Cache z1Val
  dsimp only
  cases ho : initIdxOpt w with
  | none =>
    have hcases : w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w = none →
          w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
        decide +kernel
      exact hall w ho
    rcases hcases with h | h | h | h | h | h
    · have hw31 : w = 31 := Fin.ext h
      rw [h, hw31]; cases useT1 <;> simp [hevalT]
    · have hw30 : w = 30 := Fin.ext h; have hm : missBit 30 = 0 := by decide
      rw [h, hw30]; simp [hm, hevalL]
    · have hw29 : w = 29 := Fin.ext h; have hm : missBit 29 = 1 := by decide
      rw [h, hw29]; simp [hm, hevalL]
    · have hw27 : w = 27 := Fin.ext h; have hm : missBit 27 = 2 := by decide
      rw [h, hw27]; simp [hm, hevalL]
    · have hw23 : w = 23 := Fin.ext h; have hm : missBit 23 = 3 := by decide
      rw [h, hw23]; simp [hm, hevalL]
    · have hw15 : w = 15 := Fin.ext h; have hm : missBit 15 = 4 := by decide
      rw [h, hw15]; simp [hm, hevalL]
  | some a =>
    have hwa : initBitFast a = w := by rw [initBitFast_eq]; exact (initIdxOpt_some_iff w a).mp ho
    have hnotw4 : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w ≠ none →
          w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
        decide +kernel
      exact hall w (by rw [ho]; simp)
    rcases hnotw4 with ⟨h31, h30, h29, h27, h23, h15⟩
    have hmatch : ∀ (f : ℕ → FPoly),
        (match w.val with
        | 31 => if useT1 then psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (t1BasisFast Z p.1)) else []
        | 30 => psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 0))
        | 29 => psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 1))
        | 27 => psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 2))
        | 23 => psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 3))
        | 15 => psum 8 (es.map fun p ↦ if izero p.2 then [] else pscale (p.2, []) (l1BasisFast Z p.1 4))
        | n => f n) = f w.val := by
      intro f
      rcases w with ⟨n, hn⟩
      dsimp only at h31 h30 h29 h27 h23 h15 ⊢
      interval_cases n <;> first | contradiction | rfl
    rw [hmatch]
    have hfold_eq : es.foldl (fun acc p ↦ if Nat.beq (initBitFast p.1).val w.val then acc + p.2 else acc) 0 =
        es.foldl (fun acc p ↦ if p.1 == a then acc + p.2 else acc) 0 := by
      have hcond : ∀ p : Fin 26 × ℤ, Nat.beq (initBitFast p.1).val w.val = (p.1 == a) := by
        intro p
        by_cases hp : p.1 = a
        · subst hp; rw [hwa]; simp
        · have hne : (initBitFast p.1).val ≠ w.val := by
            intro heq; apply hp; apply initBit_injective
            rw [← initBitFast_eq, ← initBitFast_eq, hwa]; exact Fin.ext heq
          have hbf : Nat.beq (initBitFast p.1).val w.val = false :=
            Bool.eq_false_iff.mpr fun h ↦ hne (Nat.eq_of_beq_eq_true h)
          simp [hp, hbf]
      have hgen : ∀ (l : List (Fin 26 × ℤ)) (acc : ℤ),
          l.foldl (fun s p ↦ if Nat.beq (initBitFast p.1).val w.val then s + p.2 else s) acc =
          l.foldl (fun s p ↦ if p.1 == a then s + p.2 else s) acc := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons p rest ih => intro acc; rw [List.foldl_cons, List.foldl_cons, hcond]; exact ih _
      exact hgen es 0
    dsimp only
    rw [hfold_eq]
    unfold evalEs
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [FPoly.eval, FMono.eval]

/-- Precomputed `z2` values for `hKnown Z` and sparse tangent `es`. -/
structure Z2Cache where
  b0 : FPoly
  b1 : FPoly
  b2 : FPoly
  b3 : FPoly
  b4 : FPoly
  q0 : FPoly

def Z2Cache.get (z2c : Z2Cache) (useT2 : Bool) (w : Fin 32) : FPoly :=
  match w.val with
  | 31 => if useT2 then z2c.q0 else []
  | 30 => z2c.b0
  | 29 => z2c.b1
  | 27 => z2c.b2
  | 23 => z2c.b3
  | 15 => z2c.b4
  | _ => []

def b2KnownFast (Z : Fin 4 → Bool) (zc : Z1Cache) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| allPairsFast.map fun item ↦
    let u := item.2.1; let v := item.2.2
    let z1u := zc.get false (insertBitFast u j false)
    if fpolyEmpty z1u then []
    else
      let z1v := zc.get false (insertBitFast v j false)
      if fpolyEmpty z1v then []
      else
        let hk := hKnownSymFast Z u v
        if fpolyEmpty hk then [] else pmul hk (pmul z1u z1v)

def q2KnownFast (Z : Fin 4 → Bool) (zc : Z1Cache) (b0 b1 b2 b3 b4 : FPoly) (i : Fin 5) : FPoly :=
  let getB (j : Fin 5) : FPoly :=
    match j.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
  let linPart := pscale (-1, []) <| psum 8 <| (w3LowRefs i).map fun ref ↦
    let g := segreGradZFast Z ref.1
    if fpolyEmpty g then [] else _p_ZeroCharts_FastJet_pmulFast g (getB ref.2)
  let quadPart := pscale (-1, []) <| psum 64 <| allPairsFast.map fun item ↦
    let u := item.2.1; let v := item.2.2
    let z1u := zc.get true (insertBitFast u i true)
    if fpolyEmpty z1u then []
    else
      let z1v := zc.get true (insertBitFast v i true)
      if fpolyEmpty z1v then []
      else
        let hk := hKnownSymFast Z u v
        if fpolyEmpty hk then [] else pmul hk (pmul z1u z1v)
  padd linPart quadPart

def b3KnownFast (Z : Fin 4 → Bool) (zc : Z1Cache) (z2c : Z2Cache) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| allPairsFast.map fun item ↦
    let u := item.2.1; let v := item.2.2
    let uj := insertBitFast u j false
    let vj := insertBitFast v j false
    let t1 := _p_ZeroCharts_FastJet_pmulFast (zc.get false uj) (z2c.get false vj)
    let t2 := _p_ZeroCharts_FastJet_pmulFast (z2c.get false uj) (zc.get false vj)
    let s := padd t1 t2
    if fpolyEmpty s then []
    else
      let hk := hKnownSymFast Z u v
      if fpolyEmpty hk then [] else pmul hk s

def q3KnownFast (Z : Fin 4 → Bool) (zc : Z1Cache) (z2c : Z2Cache) (i : Fin 5) : FPoly :=
  let linPart := pscale (-1, []) <| psum 8 <| (w3LowRefs i).map fun ref ↦
    let g := segreGradZFast Z ref.1
    if fpolyEmpty g then [] else _p_ZeroCharts_FastJet_pmulFast g (b3KnownFast Z zc z2c ref.2)
  let quadPart := pscale (-1, []) <| psum 64 <| allPairsFast.map fun item ↦
    let u := item.2.1; let v := item.2.2
    let ui := insertBitFast u i true
    let vi := insertBitFast v i true
    let t1 := _p_ZeroCharts_FastJet_pmulFast (zc.get true ui) (z2c.get true vi)
    let t2 := _p_ZeroCharts_FastJet_pmulFast (z2c.get true ui) (zc.get true vi)
    let s := padd t1 t2
    if fpolyEmpty s then []
    else
      let hk := hKnownSymFast Z u v
      if fpolyEmpty hk then [] else pmul hk s
  padd linPart quadPart

/-- Fast third-jet discrepancy `Q3(face) - Q3(0)` for `hKnown Z` along sparse tangent `es`. -/
def evalΔ3KnownFast (Z : Fin 4 → Bool) (face : Fin 5) (es : List (Fin 26 × ℤ)) : FPoly :=
  let zc := mkZ1Cache Z es
  let b0 := b2KnownFast Z zc 0
  let b1 := b2KnownFast Z zc 1
  let b2 := b2KnownFast Z zc 2
  let b3 := b2KnownFast Z zc 3
  let b4 := b2KnownFast Z zc 4
  let q0 := q2KnownFast Z zc b0 b1 b2 b3 b4 0
  let z2c : Z2Cache := ⟨b0, b1, b2, b3, b4, q0⟩
  padd (q3KnownFast Z zc z2c face) (pscale (-1, []) (q3KnownFast Z zc z2c 0))

/-- Ultra-fast polarized cubic third-jet monomial for `hKnown Z`. -/
def thirdJetKnownFast (Z : Fin 4 → Bool) (face : Fin 5) (a b c : Fin 26) : FPoly :=
  let ev := evalΔ3KnownFast Z face
  if a = b ∧ b = c then
    ev [(a, 1)]
  else if a = b then
    padd (padd (ev [(c, 1), (a, 1)]) (ev [(c, 1), (a, -1)]))
         (pscale (-2, []) (ev [(c, 1)]))
  else if a = c then
    padd (padd (ev [(b, 1), (a, 1)]) (ev [(b, 1), (a, -1)]))
         (pscale (-2, []) (ev [(b, 1)]))
  else if b = c then
    padd (padd (ev [(a, 1), (b, 1)]) (ev [(a, 1), (b, -1)]))
         (pscale (-2, []) (ev [(a, 1)]))
  else
    psum 16
      [ ev [(a, 1), (b, 1), (c, 1)],
        pscale (-1, []) (ev [(a, 1), (b, 1)]),
        pscale (-1, []) (ev [(a, 1), (c, 1)]),
        pscale (-1, []) (ev [(b, 1), (c, 1)]),
        ev [(a, 1)],
        ev [(b, 1)],
        ev [(c, 1)] ]

private theorem sum_allPairsFast {K : Type*} [CommRing K] (f : Fin 120 × Fin 16 × Fin 16 → K) :
    (allPairsFast.map f).sum = ∑ k : Fin 120, f (k, pairOf k) := by
  rw [allPairsFast_eq, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange 120)]
  refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

private theorem eval_b2KnownFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K)
    (es : List (Fin 26 × ℤ)) (j : Fin 5) :
    FPoly.eval (b2KnownFast Z (mkZ1Cache Z es) j) (extZParam r κ a) =
      B2 r (hKnown Z r a κ) (evalEs es) j := by
  unfold b2KnownFast B2
  rw [eval_pscale, eval_psum, List.map_map, sum_allPairsFast]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  have hu := eval_mkZ1Cache_get Z hZ0 (extZParam r κ a) rfl rfl rfl rfl es false (insertBit (pairOf k).1 j false)
  have hv := eval_mkZ1Cache_get Z hZ0 (extZParam r κ a) rfl rfl rfl rfl es false (insertBit (pairOf k).2 j false)
  simp only [Bool.false_eq_true, ite_false] at hu hv
  rw [insertBitFast_eq, insertBitFast_eq]
  split_ifs with h1 h2 h3
  · have := eval_eq_zero_of_fpolyEmpty h1 (extZParam r κ a); rw [hu] at this; simp [this]
  · have := eval_eq_zero_of_fpolyEmpty h2 (extZParam r κ a); rw [hv] at this; simp [this]
  · have := eval_eq_zero_of_fpolyEmpty h3 (extZParam r κ a)
    rw [eval_hKnownSymFast Z hZ0 a κ k] at this; simp [this]
  · rw [eval_pmul, eval_pmul, eval_hKnownSymFast Z hZ0 a κ k, hu, hv]; ring

private theorem eval_q2KnownFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K)
    (es : List (Fin 26 × ℤ)) (i : Fin 5) :
    let zc := mkZ1Cache Z es
    FPoly.eval (q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1)
        (b2KnownFast Z zc 2) (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) i) (extZParam r κ a) =
      Q2 r (hKnown Z r a κ) (evalEs es) i := by
  dsimp only
  unfold q2KnownFast Q2
  dsimp only
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_allPairsFast, sub_eq_add_neg]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  · congr 1
    rw [← Finset.sum_subset (w3LowRefs_subset_erase15 i) (fun v hv hnot ↦ by
      have hv15 := Finset.ne_of_mem_erase hv
      unfold z2Val
      cases ho : initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none => exact absurd ((w3LowRefs_spec i v hv15).1.mp ho) (by simpa using hnot))]
    rw [List.sum_toFinset _ (w3LowRefs_nodup_fst i), List.map_map]
    congr 1
    apply List.map_congr_left
    intro ref href
    rcases ref with ⟨rv, rj⟩
    dsimp only [Function.comp_apply]
    have hv15 : rv ≠ 15 := by
      have hall : ∀ (i : Fin 5) (ref : Fin 16 × Fin 5), ref ∈ w3LowRefs i → ref.1 ≠ 15 := by decide +kernel
      exact hall i (rv, rj) href
    obtain ⟨hn, h31, hm⟩ := (w3LowRefs_spec i rv hv15).2 rj href
    have hz2 : z2Val r (hKnown Z r a κ) (evalEs es) 0 (insertBit rv i true) =
        B2 r (hKnown Z r a κ) (evalEs es) rj := by simp [z2Val, hn, h31, hm]
    rw [hz2]
    split_ifs with he
    · have hg0 : segreGrad r rv = 0 := by
        rw [← eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl rv]
        exact eval_eq_zero_of_fpolyEmpty he _
      simp [hg0]
    · rw [eval_pmulFast, eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl rv]
      congr 1
      fin_cases rj <;> exact eval_b2KnownFast Z hZ0 a κ es _
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    have hu := eval_mkZ1Cache_get Z hZ0 (extZParam r κ a) rfl rfl rfl rfl es true (insertBit (pairOf k).1 i true)
    have hv := eval_mkZ1Cache_get Z hZ0 (extZParam r κ a) rfl rfl rfl rfl es true (insertBit (pairOf k).2 i true)
    simp only [ite_true] at hu hv
    rw [insertBitFast_eq, insertBitFast_eq]
    split_ifs with h1 h2 h3
    · have := eval_eq_zero_of_fpolyEmpty h1 (extZParam r κ a); rw [hu] at this; simp [this]
    · have := eval_eq_zero_of_fpolyEmpty h2 (extZParam r κ a); rw [hv] at this; simp [this]
    · have := eval_eq_zero_of_fpolyEmpty h3 (extZParam r κ a)
      rw [eval_hKnownSymFast Z hZ0 a κ k] at this; simp [this]
    · rw [eval_pmul, eval_pmul, eval_hKnownSymFast Z hZ0 a κ k, hu, hv]; ring

private theorem eval_z2Cache_get {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K)
    (es : List (Fin 26 × ℤ)) (useT2 : Bool) (w : Fin 32) :
    let zc := mkZ1Cache Z es
    let z2c : Z2Cache := ⟨b2KnownFast Z zc 0, b2KnownFast Z zc 1, b2KnownFast Z zc 2,
      b2KnownFast Z zc 3, b2KnownFast Z zc 4,
      q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1) (b2KnownFast Z zc 2)
        (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) 0⟩
    FPoly.eval (z2c.get useT2 w) (extZParam r κ a) =
      z2Val r (hKnown Z r a κ) (evalEs es) (if useT2 then Q2 r (hKnown Z r a κ) (evalEs es) 0 else 0) w := by
  dsimp only
  unfold Z2Cache.get z2Val
  dsimp only
  cases ho : initIdxOpt w with
  | some a' =>
    have hnotw4 : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w ≠ none →
          w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by decide +kernel
      exact hall w (by rw [ho]; simp)
    rcases hnotw4 with ⟨h31, h30, h29, h27, h23, h15⟩
    rcases w with ⟨n, hn⟩
    dsimp only at h31 h30 h29 h27 h23 h15 ⊢
    interval_cases n <;> first | contradiction | rfl
  | none =>
    have hcases : w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w = none →
          w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by decide +kernel
      exact hall w ho
    rcases hcases with h | h | h | h | h | h
    · have hw31 : w = 31 := Fin.ext h
      rw [h, hw31]; cases useT2 <;> simp [eval_q2KnownFast Z hZ0 a κ es 0]
    · have hw30 : w = 30 := Fin.ext h; have hm : missBit 30 = 0 := by decide
      rw [h, hw30]; simp [hm, eval_b2KnownFast Z hZ0 a κ es 0]
    · have hw29 : w = 29 := Fin.ext h; have hm : missBit 29 = 1 := by decide
      rw [h, hw29]; simp [hm, eval_b2KnownFast Z hZ0 a κ es 1]
    · have hw27 : w = 27 := Fin.ext h; have hm : missBit 27 = 2 := by decide
      rw [h, hw27]; simp [hm, eval_b2KnownFast Z hZ0 a κ es 2]
    · have hw23 : w = 23 := Fin.ext h; have hm : missBit 23 = 3 := by decide
      rw [h, hw23]; simp [hm, eval_b2KnownFast Z hZ0 a κ es 3]
    · have hw15 : w = 15 := Fin.ext h; have hm : missBit 15 = 4 := by decide
      rw [h, hw15]; simp [hm, eval_b2KnownFast Z hZ0 a κ es 4]

private theorem eval_b3KnownFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K)
    (es : List (Fin 26 × ℤ)) (j : Fin 5) :
    let zc := mkZ1Cache Z es
    let z2c : Z2Cache := ⟨b2KnownFast Z zc 0, b2KnownFast Z zc 1, b2KnownFast Z zc 2,
      b2KnownFast Z zc 3, b2KnownFast Z zc 4,
      q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1) (b2KnownFast Z zc 2)
        (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) 0⟩
    FPoly.eval (b3KnownFast Z zc z2c j) (extZParam r κ a) =
      B3 r (hKnown Z r a κ) (evalEs es) j := by
  dsimp only
  set zc := mkZ1Cache Z es
  set z2c : Z2Cache := ⟨b2KnownFast Z zc 0, b2KnownFast Z zc 1, b2KnownFast Z zc 2,
    b2KnownFast Z zc 3, b2KnownFast Z zc 4,
    q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1) (b2KnownFast Z zc 2)
      (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) 0⟩
  unfold b3KnownFast B3
  rw [eval_pscale, eval_psum, List.map_map, sum_allPairsFast]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [insertBitFast_eq, insertBitFast_eq]
  have hs : FPoly.eval (padd (_p_ZeroCharts_FastJet_pmulFast (zc.get false (insertBit (pairOf k).1 j false))
      (z2c.get false (insertBit (pairOf k).2 j false)))
      (_p_ZeroCharts_FastJet_pmulFast (z2c.get false (insertBit (pairOf k).1 j false))
        (zc.get false (insertBit (pairOf k).2 j false)))) (extZParam r κ a) =
      z1Val r (evalEs es) 0 (insertBit (pairOf k).1 j false) *
      z2Val r (hKnown Z r a κ) (evalEs es) 0 (insertBit (pairOf k).2 j false) +
      z2Val r (hKnown Z r a κ) (evalEs es) 0 (insertBit (pairOf k).1 j false) *
      z1Val r (evalEs es) 0 (insertBit (pairOf k).2 j false) := by
    rw [eval_padd, eval_pmulFast, eval_pmulFast,
      eval_mkZ1Cache_get Z hZ0 _ rfl rfl rfl rfl,
      eval_mkZ1Cache_get Z hZ0 _ rfl rfl rfl rfl,
      eval_z2Cache_get Z hZ0 a κ es false,
      eval_z2Cache_get Z hZ0 a κ es false]
    simp
  split_ifs with h1 h2
  · have := eval_eq_zero_of_fpolyEmpty h1 (extZParam r κ a); rw [hs] at this; simp [this]
  · have := eval_eq_zero_of_fpolyEmpty h2 (extZParam r κ a)
    rw [eval_hKnownSymFast Z hZ0 a κ k] at this; simp [this]
  · rw [eval_pmul, eval_hKnownSymFast Z hZ0 a κ k, hs]

private theorem eval_q3KnownFast {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K)
    (es : List (Fin 26 × ℤ)) (i : Fin 5) :
    let zc := mkZ1Cache Z es
    let z2c : Z2Cache := ⟨b2KnownFast Z zc 0, b2KnownFast Z zc 1, b2KnownFast Z zc 2,
      b2KnownFast Z zc 3, b2KnownFast Z zc 4,
      q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1) (b2KnownFast Z zc 2)
        (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) 0⟩
    FPoly.eval (q3KnownFast Z zc z2c i) (extZParam r κ a) =
      Q3 r (hKnown Z r a κ) (evalEs es) i := by
  dsimp only
  set zc := mkZ1Cache Z es
  set z2c : Z2Cache := ⟨b2KnownFast Z zc 0, b2KnownFast Z zc 1, b2KnownFast Z zc 2,
    b2KnownFast Z zc 3, b2KnownFast Z zc 4,
    q2KnownFast Z zc (b2KnownFast Z zc 0) (b2KnownFast Z zc 1) (b2KnownFast Z zc 2)
      (b2KnownFast Z zc 3) (b2KnownFast Z zc 4) 0⟩
  unfold q3KnownFast Q3
  dsimp only
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_allPairsFast, sub_eq_add_neg]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  · congr 1
    rw [← Finset.sum_subset (w3LowRefs_subset_erase15 i) (fun v hv hnot ↦ by
      have hv15 := Finset.ne_of_mem_erase hv
      unfold z3Val
      cases ho : initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none => exact absurd ((w3LowRefs_spec i v hv15).1.mp ho) (by simpa using hnot))]
    rw [List.sum_toFinset _ (w3LowRefs_nodup_fst i), List.map_map]
    congr 1
    apply List.map_congr_left
    intro ref href
    dsimp only [Function.comp_apply]
    have hv15 : ref.1 ≠ 15 := by
      have hall : ∀ (i : Fin 5) (ref : Fin 16 × Fin 5), ref ∈ w3LowRefs i → ref.1 ≠ 15 := by decide +kernel
      exact hall i ref href
    obtain ⟨hn, h31, hm⟩ := (w3LowRefs_spec i ref.1 hv15).2 ref.2 href
    have hz3 : z3Val r (hKnown Z r a κ) (evalEs es) 0 (insertBit ref.1 i true) =
        B3 r (hKnown Z r a κ) (evalEs es) ref.2 := by simp [z3Val, hn, h31, hm]
    rw [hz3]
    split_ifs with he
    · have hg0 : segreGrad r ref.1 = 0 := by
        rw [← eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl ref.1]
        exact eval_eq_zero_of_fpolyEmpty he _
      simp [hg0]
    · rw [eval_pmulFast, eval_segreGradZFast Z hZ0 (extZParam r κ a) rfl rfl rfl rfl ref.1,
        eval_b3KnownFast Z hZ0 a κ es ref.2]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [insertBitFast_eq, insertBitFast_eq]
    have hs : FPoly.eval (padd (_p_ZeroCharts_FastJet_pmulFast (zc.get true (insertBit (pairOf k).1 i true))
        (z2c.get true (insertBit (pairOf k).2 i true)))
        (_p_ZeroCharts_FastJet_pmulFast (z2c.get true (insertBit (pairOf k).1 i true))
          (zc.get true (insertBit (pairOf k).2 i true)))) (extZParam r κ a) =
        z1Val r (evalEs es) (T1 r (evalEs es) 0) (insertBit (pairOf k).1 i true) *
        z2Val r (hKnown Z r a κ) (evalEs es) (Q2 r (hKnown Z r a κ) (evalEs es) 0)
          (insertBit (pairOf k).2 i true) +
        z2Val r (hKnown Z r a κ) (evalEs es) (Q2 r (hKnown Z r a κ) (evalEs es) 0)
          (insertBit (pairOf k).1 i true) *
        z1Val r (evalEs es) (T1 r (evalEs es) 0) (insertBit (pairOf k).2 i true) := by
      rw [eval_padd, eval_pmulFast, eval_pmulFast,
        eval_mkZ1Cache_get Z hZ0 _ rfl rfl rfl rfl,
        eval_mkZ1Cache_get Z hZ0 _ rfl rfl rfl rfl,
        eval_z2Cache_get Z hZ0 a κ es true,
        eval_z2Cache_get Z hZ0 a κ es true]
      simp
    split_ifs with h1 h2
    · have := eval_eq_zero_of_fpolyEmpty h1 (extZParam r κ a); rw [hs] at this; simp [this]
    · have := eval_eq_zero_of_fpolyEmpty h2 (extZParam r κ a)
      rw [eval_hKnownSymFast Z hZ0 a κ k] at this; simp [this]
    · rw [eval_pmul, eval_hKnownSymFast Z hZ0 a κ k, hs]

theorem thirdJetKnownFast_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (a : Fin 16 → K) (κ : K) (hh : ∀ k : Fin 120, h k = hKnown Z r a κ k)
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (p q s : Fin 26) :
    FPoly.eval (thirdJetKnownFast Z face p q s) (extZParam r κ a) = 0 := by
  have hev : ∀ es : List (Fin 26 × ℤ),
      FPoly.eval (evalΔ3KnownFast Z face es) (extZParam r κ a) = 0 := by
    intro es
    unfold evalΔ3KnownFast
    dsimp only
    rw [eval_padd, eval_pscale, eval_q3KnownFast Z hZ0 a κ es face,
      eval_q3KnownFast Z hZ0 a κ es 0]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    have hfun : h = hKnown Z r a κ := funext hh
    rw [← hfun]
    have := thirdJet_eq_zero hc face (evalEs es)
    linear_combination this
  unfold thirdJetKnownFast
  split_ifs
  · exact hev _
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_psum, eval_pscale, hev]

/-- **Master Fast Single-Monomial Bottom Obstruction Theorem**. -/
theorem false_of_hKnown_bottom_monom_fast {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool)
    (hZnonempty : ∃ i : Fin 4, Z i = true)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z r a κ k)
    (face : Fin 5) (p q s : Fin 26)
    (coeff : ℤ) (e0 e1 e2 e3 : ℕ) (plusAxis : Option (Fin 4))
    (hcoeff : coeff ≠ 0)
    (he0 : e0 ≠ 0 → r 0 ≠ 0) (he1 : e1 ≠ 0 → r 1 ≠ 0)
    (he2 : e2 ≠ 0 → r 2 ≠ 0) (he3 : e3 ≠ 0 → r 3 ≠ 0)
    (hplus : ∀ j, plusAxis = some j → r j + 1 ≠ 0)
    (hcheck : pbeq (thirdJetKnownFast Z face p q s)
                   (bottomObstructionPoly coeff e0 e1 e2 e3 plusAxis) = true) :
    False := by
  have hz := thirdJetKnownFast_eq_zero Z hZ0 a κ hh hc face p q s
  rw [eq_of_pbeq hcheck, eval_bottomObstructionPoly] at hz
  have hpow : ∀ {x : K} {e : ℕ}, (e ≠ 0 → x ≠ 0) → x ^ e ≠ 0 := by
    intro x e hne
    cases e with
    | zero => simp
    | succ n => exact pow_ne_zero _ (hne (Nat.succ_ne_zero n))
  have hcoeffK : (coeff : K) ≠ 0 := Int.cast_ne_zero.mpr hcoeff
  have hka : κ * a 0 = 0 := by
    cases plusAxis with
    | none =>
      have hp : (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcoeffK (hpow he0)) (hpow he1))
          (hpow he2)) (hpow he3)
      have hz' : ((coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3) * (κ * a 0) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left hp
    | some j =>
      have hp : (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * (r j + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcoeffK (hpow he0))
          (hpow he1)) (hpow he2)) (hpow he3)) (hplus j rfl)
      have hz' : ((coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * (r j + 1)) * (κ * a 0) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left hp
  rcases mul_eq_zero.mp hka with hκ0 | ha0
  · obtain ⟨i0, hi0⟩ := hZnonempty
    have hzero : ∃ i : Fin 4, r i = 0 := ⟨i0, hZ0 i0 hi0⟩
    have ha_grad : ∀ v : Fin 16, segreGrad r v ≠ 0 → a v = 0 := by
      intro v hgv
      cases hvs : inS Z v with
      | true => exact ha v hvs
      | false => exact absurd (segreGrad_eq_zero_of_not_inS Z hZ0 hvs) hgv
    have hh_fac : ∀ k : Fin 120,
        h k = a (pairOf k).1 * segreGrad r (pairOf k).2 +
              a (pairOf k).2 * segreGrad r (pairOf k).1 := by
      intro k
      rw [hh k]; unfold hKnown; dsimp only; rw [hκ0]
      simp only [zero_mul, ite_self, add_zero]
      cases hu : inS Z (pairOf k).1 with
      | false => cases hv : inS Z (pairOf k).2 with | false => simp | true => simp [ha _ hv]
      | true => cases hv : inS Z (pairOf k).2 with | false => simp [ha _ hu] | true => simp [ha _ hu, ha _ hv]
    exact not_irreducible_and_fullSupport_of_factor hzero a ha_grad hh_fac ⟨hirr, hsupp⟩
  · have h0out : inS Z 0 = false := inS_zero_eq_false Z hZnonempty
    have hg0 : segreGrad r 0 = 0 := segreGrad_eq_zero_of_not_inS Z hZ0 h0out
    have hh0 : ∀ k : Fin 120, (pairOf k).1 = 0 → h k = 0 := by
      intro k hk; rw [hh k]; unfold hKnown; dsimp only; rw [hk, h0out, ha0, hg0]; simp
    exact not_fullSupport_of_zero_bottom hg0 hh0 hsupp

/-! ## 6. Witness-checked linear-time SLP engine (`ElimStepChecked`, `chartSLPOkChecked`) -/

/-- O(1) lookup for `pairIdx v 15` (`v < 15`). -/
def pairIdxTopFast (v : Fin 16) : Fin 120 :=
  match v.val with
  | 0 => 14 | 1 => 28 | 2 => 41 | 3 => 53 | 4 => 64
  | 5 => 74 | 6 => 83 | 7 => 91 | 8 => 98 | 9 => 104
  | 10 => 109 | 11 => 113 | 12 => 116 | 13 => 118 | 14 => 119
  | _ => 0

theorem pairIdxTopFast_eq (v : Fin 16) (hv : v < 15) : pairIdxTopFast v = pairIdx v 15 := by
  revert v hv; decide +kernel

/-- O(1) gauge rows matching `gaugeRows Z axis`. -/
def gaugeRowsFast (Z : Fin 4 → Bool) (axis : Fin 4) : List LinRow :=
  (((List.finRange 16).filter fun v ↦ !inSFast Z v).map (fun v ↦ pairIdxTopFast v) ++
    [pairIdxTopFast (lagIdx axis)]).map fun k ↦ [(k.val, [(1, [])])]

theorem gaugeRowsFast_eq (Z : Fin 4 → Bool) (axis : Fin 4) :
    gaugeRowsFast Z axis = gaugeRows Z axis := by
  unfold gaugeRowsFast gaugeRows gaugeIdxs
  congr 1
  congr 1
  · have hfilt : (List.finRange 16).filter (fun v ↦ !inSFast Z v) =
        (List.finRange 16).filter (fun v ↦ !inS Z v) := by
      congr 1; funext v; rw [inSFast_eq]
    rw [hfilt]
    apply List.map_congr_left
    intro v hv
    have hv_out : inS Z v = false := by have := (List.mem_filter.mp hv).2; simpa using this
    have hv_lt : v < 15 := by
      have hv15 : v ≠ 15 := by intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
      omega
    exact pairIdxTopFast_eq v hv_lt
  · congr 1
    exact pairIdxTopFast_eq (lagIdx axis) (by fin_cases axis <;> decide)

/-- Witness-checked SLP step: stores its literal output `out : LinRow` in `RowTree`, preventing
any thunk re-evaluation across DAG fan-out in Lean's kernel. -/
inductive ElimStepChecked where
  | comb (terms : List (ℕ × FPoly)) (out : LinRow)
  | divGuard (prev : ℕ) (guardIdx : ℕ) (out : LinRow)
  | divInt (prev : ℕ) (d : ℤ) (out : LinRow)

def execElimStepChecked (t : RowTree) (guards : List FPoly) : ElimStepChecked → Option LinRow
  | .comb terms out =>
    if linBeq (linSum 32 (terms.map fun p ↦ linScale p.2 (t.get p.1))) out then some out else none
  | .divGuard prev gIdx out =>
    let g := guards.getD gIdx []
    let rPrev := t.get prev
    if !fpolyEmpty g && linBeq (linScale g out) rPrev then some out else none
  | .divInt prev d out =>
    let rPrev := t.get prev
    if !izero d && linBeq (linScale [(d, [])] out) rPrev then some out else none

def runElimStepsChecked (guards : List FPoly) :
    RowTree → ℕ → List ElimStepChecked → Option RowTree
  | t, _, [] => some t
  | t, nextIdx, s :: rest =>
    match execElimStepChecked t guards s with
    | some newRow => runElimStepsChecked guards (t.set nextIdx newRow) (nextIdx + 1) rest
    | none => none

private theorem execElimStepChecked_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {t : RowTree} {guards : List FPoly} {s : ElimStepChecked} {newRow : LinRow}
    (ht : ∀ m, linEval c h (t.get m) = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execElimStepChecked t guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms out =>
    simp only [execElimStepChecked] at hs
    split_ifs at hs with hbeq
    · simp only [Option.some.injEq] at hs; subst hs
      rw [← linEval_of_linBeq hbeq c h, linEval_linSum, List.map_map]
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp_apply, linEval_linScale, ht, mul_zero]
  | divGuard prev gIdx out =>
    simp only [execElimStepChecked, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d out =>
    simp only [execElimStepChecked, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hd_ne : d ≠ 0 := by intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runElimStepsChecked_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0) :
    ∀ (steps : List ElimStepChecked) (t finalT : RowTree) (nextIdx : ℕ),
      (∀ m, linEval c h (t.get m) = 0) →
      runElimStepsChecked guards t nextIdx steps = some finalT →
      ∀ m, linEval c h (finalT.get m) = 0
  | [], t, finalT, _, ht, hrun => by
    simp only [runElimStepsChecked, Option.some.injEq] at hrun; exact hrun ▸ ht
  | s :: rest, t, finalT, nextIdx, ht, hrun => by
    simp only [runElimStepsChecked] at hrun
    cases hx : execElimStepChecked t guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      have hnew := execElimStepChecked_sound ht hguards hx
      exact runElimStepsChecked_sound hguards rest (t.set nextIdx newRow) finalT (nextIdx + 1)
        (RowTree.eval_get_set c h t nextIdx newRow ht hnew) hrun

/-- Check that every literal jet row matches `secondJetRowFast Z` and annihilates `hKnown Z`. -/
def checkJetRowsLit (Z : Fin 4 → Bool) :
    List (Fin 5 × Fin 26 × Fin 26) → List LinRow → Bool
  | [], [] => true
  | s :: rs, row :: rows =>
    linBeq (secondJetRowFast Z s.1 s.2.1 s.2.2) row &&
    rowAnnihilatesKnownFast Z row &&
    checkJetRowsLit Z rs rows
  | _, _ => false

private theorem linEval_jetRowsLit_eq_zero {K : Type*} [Field K] [Infinite K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (hc : Consistent5 (polyFn (quadPoly r h)))
    (a : Fin 16 → K) (κ : K) :
    ∀ (specs : List (Fin 5 × Fin 26 × Fin 26)) (rows : List LinRow),
      checkJetRowsLit Z specs rows = true →
      ∀ row ∈ rows, linEval (extR r) (extH (fun k ↦ h k - hKnown Z r a κ k)) row = 0
  | [], [], _, _, hmem => by cases hmem
  | [], _ :: _, hok, _, _ => by simp [checkJetRowsLit] at hok
  | _ :: _, [], hok, _, _ => by simp [checkJetRowsLit] at hok
  | s :: rs, row :: rows, hok, r', hmem => by
    simp only [checkJetRowsLit, Bool.and_eq_true] at hok
    obtain ⟨⟨hbeq, hann⟩, hrest⟩ := hok
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hsub : extH (fun k ↦ h k - hKnown Z r a κ k) =
          fun n ↦ extH h n - extH (hKnown Z r a κ) n := by
        funext n; by_cases hn : n < 120 <;> simp [extH, hn]
      rw [hsub, linEval_sub, ← linEval_of_linBeq hbeq (extR r) (extH h),
        linEval_secondJetRowFast_eq_zero Z hZ0 hc,
        linEval_hKnown_eq_zero_of_rowAnnihilatesKnownFast Z hZ0 a κ hann, sub_self]
    · exact linEval_jetRowsLit_eq_zero Z hZ0 hc a κ rs rows hrest r' hmem'

/-- Pure-kernel check of a witness-checked linear-time chart SLP. -/
def chartSLPOkChecked (Z : Fin 4 → Bool) (axis : Fin 4)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ) : Bool :=
  let initRows := gaugeRowsFast Z axis ++ jetRowsLit
  let (t0, nextIdx) := RowTree.ofListAux .leaf 0 initRows
  let targets := (List.finRange 120).zipWith
    (fun (k : Fin 120) (idx : ℕ) ↦ (idx, ([(k.val, ([(1, [])] : FPoly))] : LinRow)))
    targetRowIdxs
  Nat.beq targetRowIdxs.length 120 &&
  checkJetRowsLit Z rowSpecs jetRowsLit &&
  match runElimStepsChecked (chartGuards Z axis) t0 nextIdx steps with
  | none => false
  | some finalT => targets.all fun p ↦ linBeq (finalT.get p.1) p.2

/-- **Master Witness-Checked Chart SLP Soundness Theorem**. -/
theorem h_eq_hKnown_of_chartSLPOkChecked {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (axis : Fin 4)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisNotZ : Z axis = false)
    (haxisP1 : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ)
    (hok : chartSLPOkChecked Z axis rowSpecs jetRowsLit steps targetRowIdxs = true) :
    ∃ (a : Fin 16 → K) (κ : K),
      (∀ v : Fin 16, inS Z v = true → a v = 0) ∧
      ∀ k : Fin 120, h k = hKnown Z r a κ k := by
  let a : Fin 16 → K := fun v ↦ if inS Z v then 0 else h (pairIdx v 15)
  let κ : K := h (pairIdx (lagIdx axis) 15) / (r axis + 1)
  have ha_supp : ∀ v : Fin 16, inS Z v = true → a v = 0 := fun v hv ↦ by simp [a, hv]
  refine ⟨a, κ, ha_supp, ?_⟩
  let h' : Fin 120 → K := fun k ↦ h k - hKnown Z r a κ k
  unfold chartSLPOkChecked at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hlen, hjets⟩, hslp⟩ := hok
  have hlen' : targetRowIdxs.length = 120 := Nat.eq_of_beq_eq_true hlen
  have hgauge_zero : ∀ k ∈ gaugeIdxs Z axis, h' k = 0 := by
    intro k hk
    unfold gaugeIdxs at hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk1
      have hv_out : inS Z v = false := by have := (List.mem_filter.mp hv).2; simpa using this
      have hv_lt : v < 15 := by
        have hv15 : v ≠ 15 := by intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
        omega
      change h (pairIdx v 15) - hKnown Z r a κ (pairIdx v 15) = 0
      unfold hKnown; rw [pairOf_pairIdx v 15 hv_lt]; simp [hv_out, inS_top Z, a]
    · simp only [List.mem_singleton] at hk2; subst hk2
      have hlag_lt : lagIdx axis < 15 := by fin_cases axis <;> decide
      have hlag_in : inS Z (lagIdx axis) = true := inS_lagIdx Z axis haxisNotZ
      change h (pairIdx (lagIdx axis) 15) - hKnown Z r a κ (pairIdx (lagIdx axis) 15) = 0
      unfold hKnown; rw [pairOf_pairIdx (lagIdx axis) 15 hlag_lt]
      simp only [hlag_in, inS_top Z, Bool.and_self, ite_true, zero_add, segreGrad_lagIdx,
        segreGrad_top, κ]
      rw [div_mul_cancel₀ _ haxisP1, sub_self]
  have hinit : ∀ row ∈ gaugeRowsFast Z axis ++ jetRowsLit,
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hg | hj
    · rw [gaugeRowsFast_eq] at hg
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [linEval_cons, linEval_nil, FPoly.eval, extH, hgauge_zero k hk]
    · exact linEval_jetRowsLit_eq_zero Z hZ0 hc a κ rowSpecs jetRowsLit hjets row hj
  have hguards : ∀ g ∈ chartGuards Z axis, FPoly.eval g (extR r) ≠ 0 := by
    intro g hg
    unfold chartGuards at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg1
      have hif : Z i = false := by have := (List.mem_filter.mp hi).2; simpa using this
      have hev : FPoly.eval (FPoly.var i.val) (extR r) = r i := eval_stdRSym r i
      rw [hev]; exact hZne i hif
    · simp only [List.mem_singleton] at hg2; subst hg2
      rw [eval_padd]
      have hev : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
      rw [hev]; simpa [FPoly.eval] using haxisP1
  set initRows := gaugeRowsFast Z axis ++ jetRowsLit
  have ht0 : ∀ m, linEval (extR r) (extH h') ((RowTree.ofListAux .leaf 0 initRows).1.get m) = 0 :=
    RowTree.eval_ofListAux (extR r) (extH h') initRows .leaf 0 (fun _ ↦ rfl) hinit
  cases hrun : runElimStepsChecked (chartGuards Z axis)
      (RowTree.ofListAux .leaf 0 initRows).1 (RowTree.ofListAux .leaf 0 initRows).2 steps with
  | none => rw [hrun] at hslp; cases hslp
  | some finalT =>
    rw [hrun] at hslp
    have hfinal := runElimStepsChecked_sound hguards steps _ finalT _ ht0 hrun
    intro k
    have hmem : (targetRowIdxs[k.val]'(by omega), ([(k.val, ([(1, [])] : FPoly))] : LinRow)) ∈
        (List.finRange 120).zipWith
          (fun (k : Fin 120) (idx : ℕ) ↦ (idx, ([(k.val, ([(1, [])] : FPoly))] : LinRow)))
          targetRowIdxs := by
      rw [List.mem_iff_getElem]
      refine ⟨k.val, by simp [hlen'], ?_⟩
      simp
    have hbeq := (List.all_eq_true.mp hslp) _ hmem
    have hz := linEval_of_linBeq hbeq (extR r) (extH h')
    rw [hfinal] at hz
    symm at hz
    simp only [linEval_cons, linEval_nil, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
      Int.cast_one, mul_one, add_zero, one_mul, extH, Fin.is_lt, dite_true] at hz
    exact sub_eq_zero.mp hz

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
