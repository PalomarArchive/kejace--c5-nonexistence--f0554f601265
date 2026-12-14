module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.QuadricCert.JetEngine

/-!
# Fast pure-kernel reflection engines for O1 zero-gradient exceptions

Provides two zero-`native_decide`, zero-`sorry` master exclusion theorems:
* `fixed_point_false`: handles all 14 `{0, -1}` corners and both `t = 1` line points
  `(0, -1, 1, -1)` and `(-1, 1, -1, 0)` using O(1) combinatorial lookup tables,
  hoisted pure-integer second-jet rows, direct sparse integer linear certificates,
  bottom-row full-support exclusion, hoisted third-jet monomial checks, and linear
  factorization certificates.
* `line_point_false`: handles both uniform exceptional lines `(0, -1, t, -1)` and
  `(-1, t, -1, 0)` (`t ≠ 0, 1, -1`) using dense univariate integer polynomials `UPoly`,
  guarded sparse certificates with denominators `D * t^a * (t - 1)^b * (t + 1)^c`,
  bottom-row full-support exclusion, two hoisted third-jet monomial checks, and
  factorization exclusion.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroExceptions

open IntegrableSystems.BHCC.QuadricCert
open CubeType.TropicalCross CubeType.JetCert

/-! ## 0. O(1) kernel-computable combinatorial lookup tables -/

def pairOfFast (k : Fin 120) : Fin 16 × Fin 16 :=
  match k.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (0, 6) | 6 => (0, 7) | 7 => (0, 8) | 8 => (0, 9) | 9 => (0, 10)
  | 10 => (0, 11) | 11 => (0, 12) | 12 => (0, 13) | 13 => (0, 14) | 14 => (0, 15)
  | 15 => (1, 2) | 16 => (1, 3) | 17 => (1, 4) | 18 => (1, 5) | 19 => (1, 6)
  | 20 => (1, 7) | 21 => (1, 8) | 22 => (1, 9) | 23 => (1, 10) | 24 => (1, 11)
  | 25 => (1, 12) | 26 => (1, 13) | 27 => (1, 14) | 28 => (1, 15)
  | 29 => (2, 3) | 30 => (2, 4) | 31 => (2, 5) | 32 => (2, 6) | 33 => (2, 7)
  | 34 => (2, 8) | 35 => (2, 9) | 36 => (2, 10) | 37 => (2, 11) | 38 => (2, 12)
  | 39 => (2, 13) | 40 => (2, 14) | 41 => (2, 15)
  | 42 => (3, 4) | 43 => (3, 5) | 44 => (3, 6) | 45 => (3, 7) | 46 => (3, 8)
  | 47 => (3, 9) | 48 => (3, 10) | 49 => (3, 11) | 50 => (3, 12) | 51 => (3, 13)
  | 52 => (3, 14) | 53 => (3, 15)
  | 54 => (4, 5) | 55 => (4, 6) | 56 => (4, 7) | 57 => (4, 8) | 58 => (4, 9)
  | 59 => (4, 10) | 60 => (4, 11) | 61 => (4, 12) | 62 => (4, 13) | 63 => (4, 14)
  | 64 => (4, 15)
  | 65 => (5, 6) | 66 => (5, 7) | 67 => (5, 8) | 68 => (5, 9) | 69 => (5, 10)
  | 70 => (5, 11) | 71 => (5, 12) | 72 => (5, 13) | 73 => (5, 14) | 74 => (5, 15)
  | 75 => (6, 7) | 76 => (6, 8) | 77 => (6, 9) | 78 => (6, 10) | 79 => (6, 11)
  | 80 => (6, 12) | 81 => (6, 13) | 82 => (6, 14) | 83 => (6, 15)
  | 84 => (7, 8) | 85 => (7, 9) | 86 => (7, 10) | 87 => (7, 11) | 88 => (7, 12)
  | 89 => (7, 13) | 90 => (7, 14) | 91 => (7, 15)
  | 92 => (8, 9) | 93 => (8, 10) | 94 => (8, 11) | 95 => (8, 12) | 96 => (8, 13)
  | 97 => (8, 14) | 98 => (8, 15)
  | 99 => (9, 10) | 100 => (9, 11) | 101 => (9, 12) | 102 => (9, 13) | 103 => (9, 14)
  | 104 => (9, 15)
  | 105 => (10, 11) | 106 => (10, 12) | 107 => (10, 13) | 108 => (10, 14) | 109 => (10, 15)
  | 110 => (11, 12) | 111 => (11, 13) | 112 => (11, 14) | 113 => (11, 15)
  | 114 => (12, 13) | 115 => (12, 14) | 116 => (12, 15)
  | 117 => (13, 14) | 118 => (13, 15) | 119 => (14, 15)
  | _ => (0, 1)

theorem pairOfFast_eq (k : Fin 120) : pairOfFast k = pairOf k := by
  revert k; decide +kernel

def pairIdx15Fast (v : Fin 16) : Fin 120 :=
  match v.val with
  | 0 => 14 | 1 => 28 | 2 => 41 | 3 => 53 | 4 => 64
  | 5 => 74 | 6 => 83 | 7 => 91 | 8 => 98 | 9 => 104
  | 10 => 109 | 11 => 113 | 12 => 116 | 13 => 118 | 14 => 119
  | _ => 0

theorem pairIdx15Fast_eq (v : Fin 16) (hv : v ≠ 15) : pairIdx15Fast v = pairIdx v 15 := by
  revert v hv; decide +kernel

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
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => some 4
  | 5 => some 5 | 6 => some 6 | 7 => some 7 | 8 => some 8 | 9 => some 9
  | 10 => some 10 | 11 => some 11 | 12 => some 12 | 13 => some 13 | 14 => some 14
  | 15 => none | 16 => some 15 | 17 => some 16 | 18 => some 17 | 19 => some 18
  | 20 => some 19 | 21 => some 20 | 22 => some 21 | 23 => none | 24 => some 22
  | 25 => some 23 | 26 => some 24 | 27 => none | 28 => some 25 | 29 => none
  | 30 => none | 31 => none | _ => none

theorem initIdxFast_eq (w : Fin 32) : initIdxFast w = initIdxOpt w := by
  revert w; decide +kernel

def missBitFast (w : Fin 32) : Fin 5 :=
  match w.val with
  | 30 => 0 | 29 => 1 | 27 => 2 | 23 => 3 | 15 => 4 | _ => 0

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

def fin15List : List (Fin 16) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

theorem fin15List_eq : fin15List = (List.finRange 16).filter (· ≠ 15) := by
  decide +kernel

def fin120List : List (Fin 120) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
   20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
   40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
   60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
   80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]

theorem fin120List_eq : fin120List = List.finRange 120 := by
  decide +kernel

/-! ## 1. Common list-sum helpers -/

private theorem sum_fin15List {K : Type*} [CommRing K] (f : Fin 16 → K) :
    (fin15List.map f).sum =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := by
  rw [fin15List_eq]
  have hnodup : ((List.finRange 16).filter (· ≠ 15)).Nodup :=
    (List.nodup_finRange 16).filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp [Finset.mem_erase]

private theorem sum_fin120List {K : Type*} [CommRing K] (f : Fin 120 → K) :
    (fin120List.map f).sum = ∑ k : Fin 120, f k := by
  rw [fin120List_eq, ← List.sum_toFinset _ (List.nodup_finRange 120)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

private theorem int_cast_list_sum {K : Type*} [CommRing K] (l : List ℤ) :
    ((l.sum : ℤ) : K) = (l.map (Int.cast : ℤ → K)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Fast O(1) basis tangent `δ_a` on `Fin 26`. -/
def basisFast (a : Fin 26) : Fin 26 → ℤ := fun x ↦ if Nat.beq x.val a.val then 1 else 0

/-- Pair tangent `δ_a` (when `a = b`) or `δ_a + δ_b` (when `a ≠ b`). -/
def probeTangent (a b : Fin 26) : Fin 26 → ℤ :=
  if Nat.beq a.val b.val then basisFast a else fun x ↦ basisFast a x + basisFast b x

/-! ## 2. Sparse integer linear-form algebra (`IntRow`) -/

/-- Sorted sparse integer linear form `∑ (j, c) ↦ c * v j`. -/
abbrev IntRow := List (ℕ × ℤ)

def evalIntRow {K : Type*} [CommRing K] (v : ℕ → K) : IntRow → K
  | [] => 0
  | (j, c) :: rest => (c : K) * v j + evalIntRow v rest

@[simp] theorem evalIntRow_nil {K : Type*} [CommRing K] (v : ℕ → K) :
    evalIntRow v [] = 0 := rfl

@[simp] theorem evalIntRow_cons {K : Type*} [CommRing K] (v : ℕ → K) (j : ℕ) (c : ℤ)
    (rest : IntRow) :
    evalIntRow v ((j, c) :: rest) = (c : K) * v j + evalIntRow v rest := rfl

def intRowAddAux (j : ℕ) (c : ℤ) (r1 : IntRow) (rec : IntRow → IntRow) : IntRow → IntRow
  | [] => if izero c then r1 else (j, c) :: r1
  | (k, d) :: r2 =>
    if Nat.beq j k then
      let s := c + d
      if izero s then rec r2 else (j, s) :: rec r2
    else if Nat.blt j k then
      if izero c then rec ((k, d) :: r2) else (j, c) :: rec ((k, d) :: r2)
    else
      (k, d) :: intRowAddAux j c r1 rec r2

def intRowAdd : IntRow → IntRow → IntRow
  | [], r2 => r2
  | (j, c) :: r1, r2 => intRowAddAux j c r1 (intRowAdd r1) r2

def intRowScale (s : ℤ) : IntRow → IntRow
  | [] => []
  | (j, c) :: rest =>
    let p := s * c
    if izero p then intRowScale s rest else (j, p) :: intRowScale s rest

def intRowSub (r1 r2 : IntRow) : IntRow :=
  intRowAdd r1 (intRowScale (-1) r2)

def intRowComb (rows : List IntRow) (ws : List (ℕ × ℤ)) : IntRow :=
  ws.foldl (fun acc w ↦ intRowAdd acc (intRowScale w.2 (rows.getD w.1 []))) []

def intRowBeq : IntRow → IntRow → Bool
  | [], [] => true
  | (j, c) :: r1, (k, d) :: r2 => Nat.beq j k && (c == d) && intRowBeq r1 r2
  | _, _ => false

/-- Expand a sparse linear form in free variables `u_j = h (free[j])` into a sorted `IntRow` in `h`. -/
def expandFreeInt (free : List (Fin 120)) (row : IntRow) : IntRow :=
  row.foldl (fun acc p ↦ intRowAdd acc (if izero p.2 then [] else [((free.getD p.1 0).val, p.2)])) []

/-- Convert a sorted `IntRow` in `u_0, u_1, ...` to a linear `FPoly`. -/
def intRowToFPoly : IntRow → FPoly
  | [] => []
  | (j, c) :: rest =>
    if izero c then intRowToFPoly rest else (c, [(j, 1)]) :: intRowToFPoly rest

section IntRowSoundness

variable {K : Type*} [CommRing K]

private theorem evalIntRow_addAux (j : ℕ) (c : ℤ) (r1 : IntRow) (rec : IntRow → IntRow)
    (v : ℕ → K) (hrec : ∀ x, evalIntRow v (rec x) = evalIntRow v r1 + evalIntRow v x) (r2 : IntRow) :
    evalIntRow v (intRowAddAux j c r1 rec r2) = evalIntRow v ((j, c) :: r1) + evalIntRow v r2 := by
  induction r2 with
  | nil =>
    unfold intRowAddAux
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp
  | cons t r2 ih =>
    rcases t with ⟨k, d⟩
    unfold intRowAddAux
    by_cases hjk : Nat.beq j k = true
    · simp only [hjk, ite_true]
      have hk : j = k := Nat.eq_of_beq_eq_true hjk
      subst hk
      by_cases hs : izero (c + d) = true
      · simp only [hs, ite_true, hrec, evalIntRow_cons]
        have hcd : (c : K) + (d : K) = 0 := by
          have := congrArg (Int.cast : ℤ → K) (eq_zero_of_izero hs)
          simpa using this
        linear_combination -(v j) * hcd
      · simp only [hs, Bool.false_eq_true, ite_false, hrec, evalIntRow_cons, Int.cast_add]
        ring
    · simp only [hjk, Bool.false_eq_true, ite_false]
      by_cases hlt : Nat.blt j k = true
      · simp only [hlt, ite_true]
        by_cases hc : izero c = true
        · simp only [hc, ite_true, hrec, evalIntRow_cons]
          rw [eq_zero_of_izero hc]; simp
        · simp only [hc, Bool.false_eq_true, ite_false, evalIntRow_cons, hrec]; ring
      · simp only [hlt, Bool.false_eq_true, ite_false, evalIntRow_cons, ih]; ring

theorem evalIntRow_add (r1 r2 : IntRow) (v : ℕ → K) :
    evalIntRow v (intRowAdd r1 r2) = evalIntRow v r1 + evalIntRow v r2 := by
  induction r1 generalizing r2 with
  | nil => simp [intRowAdd]
  | cons t r1 ih => rcases t with ⟨j, c⟩; exact evalIntRow_addAux j c r1 (intRowAdd r1) v ih r2

theorem evalIntRow_scale (s : ℤ) (r : IntRow) (v : ℕ → K) :
    evalIntRow v (intRowScale s r) = (s : K) * evalIntRow v r := by
  induction r with
  | nil => simp [intRowScale]
  | cons t rest ih =>
    rcases t with ⟨j, c⟩
    unfold intRowScale
    dsimp only
    split_ifs with hz
    · have h0 : (s : K) * (c : K) = 0 := by
        have := congrArg (Int.cast : ℤ → K) (eq_zero_of_izero hz)
        simpa using this
      rw [ih, evalIntRow_cons]
      linear_combination -(v j) * h0
    · simp only [evalIntRow_cons, ih, Int.cast_mul]; ring

theorem evalIntRow_sub (r1 r2 : IntRow) (v : ℕ → K) :
    evalIntRow v (intRowSub r1 r2) = evalIntRow v r1 - evalIntRow v r2 := by
  unfold intRowSub
  rw [evalIntRow_add, evalIntRow_scale]
  simp only [Int.cast_neg, Int.cast_one]
  ring

theorem evalIntRow_of_beq {r1 r2 : IntRow} (hb : intRowBeq r1 r2 = true) (v : ℕ → K) :
    evalIntRow v r1 = evalIntRow v r2 := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp [intRowBeq] at hb
  | cons t1 r1 ih =>
    cases r2 with
    | nil => simp [intRowBeq] at hb
    | cons t2 r2 =>
      rcases t1 with ⟨j, c⟩
      rcases t2 with ⟨k, d⟩
      simp only [intRowBeq, Bool.and_eq_true, beq_iff_eq] at hb
      rw [evalIntRow_cons, evalIntRow_cons, Nat.eq_of_beq_eq_true hb.1.1, hb.1.2, ih hb.2]

theorem evalIntRow_comb_eq_zero {rows : List IntRow} {v : ℕ → K}
    (hrows : ∀ r ∈ rows, evalIntRow v r = 0) (ws : List (ℕ × ℤ)) :
    evalIntRow v (intRowComb rows ws) = 0 := by
  unfold intRowComb
  have hgen : ∀ (acc : IntRow) (l : List (ℕ × ℤ)),
      evalIntRow v acc = 0 →
      evalIntRow v (l.foldl (fun a w ↦ intRowAdd a (intRowScale w.2 (rows.getD w.1 []))) acc) = 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h; exact h
    | cons w l ih =>
      intro hacc
      apply ih
      rw [evalIntRow_add, hacc, zero_add, evalIntRow_scale]
      by_cases hi : w.1 < rows.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          hrows _ (List.getElem_mem hi), mul_zero]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none, evalIntRow_nil, mul_zero]
  exact hgen [] ws rfl

theorem evalIntRow_expandFreeInt (free : List (Fin 120)) (h : Fin 120 → K) (row : IntRow) :
    evalIntRow (extH h) (expandFreeInt free row) =
      evalIntRow (fun j ↦ h (free.getD j 0)) row := by
  unfold expandFreeInt
  have hgen : ∀ (acc : IntRow) (l : IntRow),
      evalIntRow (extH h)
        (l.foldl (fun a p ↦ intRowAdd a (if izero p.2 then [] else [((free.getD p.1 0).val, p.2)])) acc) =
      evalIntRow (extH h) acc + evalIntRow (fun j ↦ h (free.getD j 0)) l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons p l ih =>
      rw [List.foldl_cons, ih, evalIntRow_add, evalIntRow_cons]
      split_ifs with hz
      · rw [eq_zero_of_izero hz]; simp
      · simp [extH]; ring
  simpa using hgen [] row

theorem eval_intRowToFPoly (row : IntRow) (c : ℕ → K) :
    FPoly.eval (intRowToFPoly row) c = evalIntRow c row := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, a⟩
    unfold intRowToFPoly
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp [ih]
    · simp only [FPoly.eval_cons, FMono.eval_cons, FMono.eval_nil, pow_one, mul_one,
        evalIntRow_cons, ih]

end IntRowSoundness

/-! ## 3. O(1)-table hoisted pure-integer second-jet and third-jet evaluators -/

/-- Fast O(1) exact integer Segre gradient `g_v` for integer parameters `rInt : Fin 4 → ℤ`. -/
def segreGradInt (rInt : Fin 4 → ℤ) (v : Fin 16) : ℤ :=
  (if vtxBitFast v 0 then 1 else rInt 0) *
  (if vtxBitFast v 1 then 1 else rInt 1) *
  (if vtxBitFast v 2 then 1 else rInt 2) *
  (if vtxBitFast v 3 then 1 else rInt 3)

theorem cast_segreGradInt {K : Type*} [CommRing K] (rInt : Fin 4 → ℤ) (v : Fin 16) :
    (segreGradInt rInt v : K) = segreGrad (fun i ↦ (rInt i : K)) v := by
  unfold segreGradInt segreGrad
  rw [Fin.prod_univ_four, vtxBitFast_eq v 0, vtxBitFast_eq v 1, vtxBitFast_eq v 2, vtxBitFast_eq v 3]
  cases vtx v 0 <;> cases vtx v 1 <;> cases vtx v 2 <;> cases vtx v 3 <;> simp

/-- Integer `L1` for `rInt : Fin 4 → ℤ` and tangent `e : Fin 26 → ℤ`. -/
def L1Int (rInt : Fin 4 → ℤ) (e : Fin 26 → ℤ) (j : Fin 5) : ℤ :=
  -(fin15List.map fun v ↦
    match initIdxFast (insertBitFast v j false) with
    | some a =>
      let ea := e a
      if izero ea then 0 else segreGradInt rInt v * ea
    | none => 0).sum

theorem cast_L1Int {K : Type*} [CommRing K] (rInt : Fin 4 → ℤ) (e : Fin 26 → ℤ) (j : Fin 5) :
    (L1Int rInt e j : K) = L1 (fun i ↦ (rInt i : K)) (fun a ↦ (e a : K)) j := by
  unfold L1Int L1
  rw [Int.cast_neg, int_cast_list_sum, List.map_map, sum_fin15List]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [insertBitFast_eq, initIdxFast_eq]
  cases initIdxOpt (insertBit v j false) with
  | none => simp
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [cast_segreGradInt]

/-- Hoisted integer `z1` given precomputed `l1Fn : Fin 5 → ℤ` and `t1 : ℤ`. -/
def z1IntFast (e : Fin 26 → ℤ) (l1Fn : Fin 5 → ℤ) (t1 : ℤ) (w : Fin 32) : ℤ :=
  match initIdxFast w with
  | some a => e a
  | none => if Nat.beq w.val 31 then t1 else l1Fn (missBitFast w)

/-- Hoisted integer `Q2` linear row `Q2(face) - Q2(0)` for tangent `probeTangent a b`. -/
def fastIntQ2Row (rInt : Fin 4 → ℤ) (face : Fin 5) (a b : Fin 26) : IntRow :=
  let e := probeTangent a b
  let l0 := L1Int rInt e 0
  let l1 := L1Int rInt e 1
  let l2 := L1Int rInt e 2
  let l3 := L1Int rInt e 3
  let l4 := L1Int rInt e 4
  let l1Fn : Fin 5 → ℤ := fun j ↦
    match j with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4
  let z0 := z1IntFast e l1Fn 0
  let t1 := -(fin15List.map fun v ↦
    let gv := segreGradInt rInt v
    if izero gv then 0 else gv * z0 (insertBitFast v 0 true)).sum
  let zt := z1IntFast e l1Fn t1
  let lowPairs (i : Fin 5) : List (Fin 5 × ℤ) :=
    fin15List.filterMap fun v ↦
      let w := insertBitFast v i true
      match initIdxFast w with
      | some _ => none
      | none => if Nat.beq w.val 31 then none else
          let gv := segreGradInt rInt v
          if izero gv then none else some (missBitFast w, gv)
  let lpFace := lowPairs face
  let lp0 := lowPairs 0
  let q2Entry (i : Fin 5) (lp : List (Fin 5 × ℤ)) (k : Fin 120) : ℤ :=
    let p := pairOfFast k
    let u1 := zt (insertBitFast p.1 i true)
    let up := if izero u1 then 0 else -(u1 * zt (insertBitFast p.2 i true))
    let low := (lp.map fun (j, gv) ↦
      let a1 := z0 (insertBitFast p.1 j false)
      if izero a1 then 0 else gv * (a1 * z0 (insertBitFast p.2 j false))).sum
    up + low
  fin120List.filterMap fun k ↦
    let c := q2Entry face lpFace k - q2Entry 0 lp0 k
    if izero c then none else some (k.val, c)

private theorem nat_beq_31_iff (w : Fin 32) : (Nat.beq w.val 31 = true) ↔ w = 31 := by
  constructor
  · intro h; exact Fin.ext (Nat.eq_of_beq_eq_true h)
  · intro h; subst h; rfl

theorem evalIntRow_fastIntQ2Row_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (rInt : Fin 4 → ℤ) (hr : ∀ i, (rInt i : K) = r i)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (face : Fin 5) (a b : Fin 26) :
    evalIntRow (extH h) (fastIntQ2Row rInt face a b) = 0 := by
  have hrf : (fun i ↦ (rInt i : K)) = r := funext hr
  set e : Fin 26 → ℤ := probeTangent a b
  set eK : Fin 26 → K := fun x ↦ (e x : K)
  set l1Fn : Fin 5 → ℤ := fun j ↦
    match j with
    | 0 => L1Int rInt e 0 | 1 => L1Int rInt e 1 | 2 => L1Int rInt e 2
    | 3 => L1Int rInt e 3 | 4 => L1Int rInt e 4
  have hl1 : ∀ j : Fin 5, (l1Fn j : K) = L1 r eK j := by
    intro j; rw [← hrf]; fin_cases j <;> exact cast_L1Int rInt e _
  have hz1 : ∀ (t1 : ℤ) (w : Fin 32),
      (z1IntFast e l1Fn t1 w : K) = z1Val r eK (t1 : K) w := by
    intro t1 w; unfold z1IntFast z1Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some x => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hl1]
  set t1 : ℤ := -(fin15List.map fun v ↦
    let gv := segreGradInt rInt v
    if izero gv then 0 else gv * z1IntFast e l1Fn 0 (insertBitFast v 0 true)).sum
  have ht1 : (t1 : K) = T1 r eK 0 := by
    unfold t1 T1
    rw [Int.cast_neg, int_cast_list_sum, List.map_map, sum_fin15List]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hgv
    · rw [← hrf, ← cast_segreGradInt, eq_zero_of_izero hgv]; simp
    · rw [Int.cast_mul, cast_segreGradInt, hrf, insertBitFast_eq, hz1]; simp
  have hlow (i : Fin 5) (k : Fin 120) :
      ((((fin15List.filterMap fun v ↦
        let w := insertBitFast v i true
        match initIdxFast w with
        | some _ => none
        | none => if Nat.beq w.val 31 then none else
            let gv := segreGradInt rInt v
            if izero gv then none else some (missBitFast w, gv)).map fun (j, gv) ↦
          let a1 := z1IntFast e l1Fn 0 (insertBitFast (pairOfFast k).1 j false)
          if izero a1 then 0 else gv * (a1 * z1IntFast e l1Fn 0 (insertBitFast (pairOfFast k).2 j false))).sum : ℤ) : K) =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v *
          (match initIdxOpt (insertBit v i true) with
           | some _ => 0
           | none => if insertBit v i true = 31 then 0 else
               z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
               z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
    rw [← sum_fin15List, int_cast_list_sum]
    have hgen : ∀ l : List (Fin 16),
        (((l.filterMap fun v ↦
          let w := insertBitFast v i true
          match initIdxFast w with
          | some _ => none
          | none => if Nat.beq w.val 31 then none else
              let gv := segreGradInt rInt v
              if izero gv then none else some (missBitFast w, gv)).map fun (j, gv) ↦
            let a1 := z1IntFast e l1Fn 0 (insertBitFast (pairOfFast k).1 j false)
            if izero a1 then 0 else gv * (a1 * z1IntFast e l1Fn 0 (insertBitFast (pairOfFast k).2 j false))).map (Int.cast : ℤ → K)).sum =
        (l.map fun v ↦
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none => if insertBit v i true = 31 then 0 else
                 z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                 z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false))).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [List.filterMap_cons, List.map_cons, List.sum_cons]
        dsimp only
        rw [insertBitFast_eq v i true, initIdxFast_eq (insertBit v i true)]
        cases ho : initIdxOpt (insertBit v i true) with
        | some _ => simp only [mul_zero, zero_add, ih]
        | none =>
          by_cases h31 : insertBit v i true = 31
          · have hbq : Nat.beq (insertBit v i true).val 31 = true := (nat_beq_31_iff _).mpr h31
            rw [hbq, h31]; simp only [ite_true, mul_zero, zero_add, ih]
          · have hbq : Nat.beq (insertBit v i true).val 31 = false := by
              cases hb : Nat.beq (insertBit v i true).val 31 with
              | false => rfl
              | true => exact absurd ((nat_beq_31_iff _).mp hb) h31
            by_cases hgv : izero (segreGradInt rInt v) = true
            · have hg0 : segreGrad r v = 0 := by
                rw [← hrf, ← cast_segreGradInt, eq_zero_of_izero hgv]; simp
              simp only [h31, hbq, Bool.false_eq_true, ite_false, hgv, ite_true, hg0, zero_mul,
                zero_add, ih]
            · simp only [h31, hbq, Bool.false_eq_true, ite_false, hgv, List.map_cons, List.sum_cons,
                missBitFast_eq _ h31 ho]
              rw [ih]; congr 1
              split_ifs with ha1
              · have ha0 : z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) = 0 := by
                  have := hz1 0 (insertBitFast (pairOfFast k).1 (missBit (insertBit v i true)) false)
                  rw [eq_zero_of_izero ha1, Int.cast_zero, insertBitFast_eq, pairOfFast_eq] at this
                  exact this.symm
                rw [ha0, zero_mul, mul_zero]; exact Int.cast_zero
              · simp only [Int.cast_mul, cast_segreGradInt, hrf, insertBitFast_eq, pairOfFast_eq,
                  hz1, Int.cast_zero]
    exact hgen _
  have hsum_q2 (i : Fin 5) :
      (∑ k : Fin 120,
        (((let p := pairOfFast k
           let u1 := z1IntFast e l1Fn t1 (insertBitFast p.1 i true)
           (if izero u1 then 0 else -(u1 * z1IntFast e l1Fn t1 (insertBitFast p.2 i true))) +
           (((fin15List.filterMap fun v ↦
             let w := insertBitFast v i true
             match initIdxFast w with
             | some _ => none
             | none => if Nat.beq w.val 31 then none else
                 let gv := segreGradInt rInt v
                 if izero gv then none else some (missBitFast w, gv)).map fun (j, gv) ↦
               let a1 := z1IntFast e l1Fn 0 (insertBitFast p.1 j false)
               if izero a1 then 0 else gv * (a1 * z1IntFast e l1Fn 0 (insertBitFast p.2 j false))).sum)) : ℤ) : K) * h k) =
      Q2 r h eK i := by
    have hterm (k : Fin 120) :
        (((let p := pairOfFast k
           let u1 := z1IntFast e l1Fn t1 (insertBitFast p.1 i true)
           (if izero u1 then 0 else -(u1 * z1IntFast e l1Fn t1 (insertBitFast p.2 i true))) +
           (((fin15List.filterMap fun v ↦
             let w := insertBitFast v i true
             match initIdxFast w with
             | some _ => none
             | none => if Nat.beq w.val 31 then none else
                 let gv := segreGradInt rInt v
                 if izero gv then none else some (missBitFast w, gv)).map fun (j, gv) ↦
               let a1 := z1IntFast e l1Fn 0 (insertBitFast p.1 j false)
               if izero a1 then 0 else gv * (a1 * z1IntFast e l1Fn 0 (insertBitFast p.2 j false))).sum)) : ℤ) : K) =
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) +
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none => if insertBit v i true = 31 then 0 else
                 z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                 z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
      dsimp only
      rw [Int.cast_add, hlow i k]
      congr 1
      split_ifs with hu1
      · have hu0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) = 0 := by
          have := hz1 t1 (insertBitFast (pairOfFast k).1 i true)
          rw [eq_zero_of_izero hu1, Int.cast_zero, ht1, insertBitFast_eq, pairOfFast_eq] at this
          exact this.symm
        rw [hu0, zero_mul, neg_zero]; exact Int.cast_zero
      · rw [Int.cast_neg, Int.cast_mul, insertBitFast_eq, insertBitFast_eq, pairOfFast_eq,
          hz1, hz1, ht1]
    simp_rw [hterm, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold Q2
    have h1 : (∑ k : Fin 120,
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) * h k) =
        -∑ k : Fin 120, h k *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, ∑ k : Fin 120,
        segreGrad r v *
          (match initIdxOpt (insertBit v i true) with
           | some _ => 0
           | none => if insertBit v i true = 31 then 0 else
               z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
               z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) * h k) =
        -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * z2Val r h eK 0 (insertBit v i true)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold z2Val
      cases initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none =>
        split_ifs
        · simp
        · unfold B2; simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  have hfilter : ∀ (f : Fin 120 → ℤ),
      evalIntRow (extH h) (fin120List.filterMap fun k ↦
        if izero (f k) then none else some (k.val, f k)) =
      ∑ k : Fin 120, (f k : K) * h k := by
    intro f
    have hgen : ∀ l : List (Fin 120),
        evalIntRow (extH h) (l.filterMap fun k ↦
          if izero (f k) then none else some (k.val, f k)) =
        (l.map fun k ↦ (f k : K) * h k).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        split_ifs with hz
        · rw [eq_zero_of_izero hz]; simp [ih]
        · simp [evalIntRow_cons, extH, k.isLt, ih]
    rw [hgen, sum_fin120List]
  unfold fastIntQ2Row
  dsimp only
  rw [hfilter]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsum_q2 face, hsum_q2 0]
  exact secondJet_eq_zero hc face eK

/-- Hoisted symbolic `Q3(face) - Q3(0)` for integer `rInt : Fin 4 → ℤ` and polynomial `hSym`. -/
def fastIntEvalΔ3 (rInt : Fin 4 → ℤ) (hSym : Fin 120 → FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly :=
  let l0 := L1Int rInt e 0
  let l1 := L1Int rInt e 1
  let l2 := L1Int rInt e 2
  let l3 := L1Int rInt e 3
  let l4 := L1Int rInt e 4
  let l1Fn : Fin 5 → ℤ := fun j ↦
    match j with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4
  let z0 := z1IntFast e l1Fn 0
  let t1 := -(fin15List.map fun v ↦
    let gv := segreGradInt rInt v
    if izero gv then 0 else gv * z0 (insertBitFast v 0 true)).sum
  let zt := z1IntFast e l1Fn t1
  let mkB2 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z0 (insertBitFast p.1 j false)
        if izero a1 then none
        else
          let a2 := z0 (insertBitFast p.2 j false)
          if izero a2 then none else some (pscale (a1 * a2, []) hk)
  let b2_0 := mkB2 0
  let b2_1 := mkB2 1
  let b2_2 := mkB2 2
  let b2_3 := mkB2 3
  let b2_4 := mkB2 4
  let b2Fn : Fin 5 → FPoly := fun j ↦
    match j with | 0 => b2_0 | 1 => b2_1 | 2 => b2_2 | 3 => b2_3 | 4 => b2_4
  let z2Fast (t2 : FPoly) (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then t2 else b2Fn (missBitFast w)
  let t2 : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradInt rInt v
      if izero gv then none
      else
        let zv := z2Fast [] (insertBitFast v 0 true)
        if fpolyEmpty zv then none else some (pscale (gv, []) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := zt (insertBitFast p.1 0 true)
        if izero a1 then none
        else
          let a2 := zt (insertBitFast p.2 0 true)
          if izero a2 then none else some (pscale (a1 * a2, []) hk)
    padd linPart quadPart
  let mkB3 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 j false
        let v := insertBitFast p.2 j false
        let c1 := z0 u
        let c2 := z0 v
        let term1 := if izero c1 then [] else pscale (c1, []) (z2Fast [] v)
        let term2 := if izero c2 then [] else pscale (c2, []) (z2Fast [] u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
  let b3_0 := mkB3 0
  let b3_1 := mkB3 1
  let b3_2 := mkB3 2
  let b3_3 := mkB3 3
  let b3_4 := mkB3 4
  let b3Fn : Fin 5 → FPoly := fun j ↦
    match j with | 0 => b3_0 | 1 => b3_1 | 2 => b3_2 | 3 => b3_3 | 4 => b3_4
  let z3Fast (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then [] else b3Fn (missBitFast w)
  let mkQ3 (i : Fin 5) : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradInt rInt v
      if izero gv then none
      else
        let zv := z3Fast (insertBitFast v i true)
        if fpolyEmpty zv then none else some (pscale (gv, []) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 i true
        let v := insertBitFast p.2 i true
        let c1 := zt u
        let c2 := zt v
        let term1 := if izero c1 then [] else pscale (c1, []) (z2Fast t2 v)
        let term2 := if izero c2 then [] else pscale (c2, []) (z2Fast t2 u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
    padd linPart quadPart
  padd (mkQ3 face) (pscale (-1, []) (mkQ3 0))

/-- Hoisted polarized cubic third-jet monomial for integer `rInt : Fin 4 → ℤ`. -/
def fastIntThirdJetMonom (rInt : Fin 4 → ℤ) (hSym : Fin 120 → FPoly) (face : Fin 5)
    (a b c : Fin 26) : FPoly :=
  let eval := fastIntEvalΔ3 rInt hSym face
  if a = b ∧ b = c then
    eval (basisFast a)
  else if a = b then
    padd (padd (eval (fun x ↦ basisFast c x + basisFast a x))
               (eval (fun x ↦ basisFast c x - basisFast a x)))
         (pscale (-2, []) (eval (basisFast c)))
  else if a = c then
    padd (padd (eval (fun x ↦ basisFast b x + basisFast a x))
               (eval (fun x ↦ basisFast b x - basisFast a x)))
         (pscale (-2, []) (eval (basisFast b)))
  else if b = c then
    padd (padd (eval (fun x ↦ basisFast a x + basisFast b x))
               (eval (fun x ↦ basisFast a x - basisFast b x)))
         (pscale (-2, []) (eval (basisFast a)))
  else
    psum 16
      [ eval (fun x ↦ basisFast a x + basisFast b x + basisFast c x),
        pscale (-1, []) (eval (fun x ↦ basisFast a x + basisFast b x)),
        pscale (-1, []) (eval (fun x ↦ basisFast a x + basisFast c x)),
        pscale (-1, []) (eval (fun x ↦ basisFast b x + basisFast c x)),
        eval (basisFast a),
        eval (basisFast b),
        eval (basisFast c) ]

private theorem eval_psum_filterMap {K : Type*} [CommRing K] {α : Type*}
    (c : ℕ → K) (fuel : ℕ) (l : List α) (f : α → Option FPoly) (g : α → K)
    (hfg : ∀ x ∈ l, (match f x with | none => (0 : K) | some p => FPoly.eval p c) = g x) :
    FPoly.eval (psum fuel (l.filterMap f)) c = (l.map g).sum := by
  rw [eval_psum]
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := hfg x (by simp)
    have hl := ih fun y hy ↦ hfg y (by simp [hy])
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases hfx : f x with
    | none => rw [hfx] at hx; simp [← hx, hl]
    | some p => rw [hfx] at hx; simp [hx, hl]

theorem eval_fastIntEvalΔ3 {K : Type*} [CommRing K]
    (rInt : Fin 4 → ℤ) (hSym : Fin 120 → FPoly) (c : ℕ → K) (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (fastIntEvalΔ3 rInt hSym face e) c =
      Q3 (fun i ↦ (rInt i : K)) (fun k ↦ FPoly.eval (hSym k) c) (fun x ↦ (e x : K)) face -
      Q3 (fun i ↦ (rInt i : K)) (fun k ↦ FPoly.eval (hSym k) c) (fun x ↦ (e x : K)) 0 := by
  set r : Fin 4 → K := fun i ↦ (rInt i : K)
  set h : Fin 120 → K := fun k ↦ FPoly.eval (hSym k) c
  set eK : Fin 26 → K := fun x ↦ (e x : K)
  set l1Fn : Fin 5 → ℤ := fun j ↦
    match j with
    | 0 => L1Int rInt e 0 | 1 => L1Int rInt e 1 | 2 => L1Int rInt e 2
    | 3 => L1Int rInt e 3 | 4 => L1Int rInt e 4
  have hl1 : ∀ j : Fin 5, (l1Fn j : K) = L1 r eK j := fun j ↦ by
    fin_cases j <;> exact cast_L1Int rInt e _
  have hz1 : ∀ (t1 : ℤ) (w : Fin 32), (z1IntFast e l1Fn t1 w : K) = z1Val r eK (t1 : K) w := by
    intro t1 w; unfold z1IntFast z1Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some _ => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hl1]
  set t1 : ℤ := -(fin15List.map fun v ↦
    let gv := segreGradInt rInt v
    if izero gv then 0 else gv * z1IntFast e l1Fn 0 (insertBitFast v 0 true)).sum
  have ht1 : (t1 : K) = T1 r eK 0 := by
    unfold t1 T1
    rw [Int.cast_neg, int_cast_list_sum, List.map_map, sum_fin15List]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hgv
    · rw [← cast_segreGradInt, eq_zero_of_izero hgv]; simp [r]
    · rw [Int.cast_mul, cast_segreGradInt, insertBitFast_eq, hz1]; simp [r]
  let mkB2 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z1IntFast e l1Fn 0 (insertBitFast p.1 j false)
        if izero a1 then none
        else
          let a2 := z1IntFast e l1Fn 0 (insertBitFast p.2 j false)
          if izero a2 then none else some (pscale (a1 * a2, []) hk)
  have hmkB2 (j : Fin 5) : FPoly.eval (mkB2 j) c = B2 r h eK j := by
    unfold mkB2 B2
    rw [eval_pscale, eval_psum_filterMap c 64 _ _ (fun k ↦
      h k * z1Val r eK 0 (insertBit (pairOf k).1 j false) *
            z1Val r eK 0 (insertBit (pairOf k).2 j false))]
    · rw [sum_fin120List]; simp
    · intro k _
      dsimp only
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false, pairOfFast_eq, insertBitFast_eq]
        by_cases ha1 : izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).1 j false)) = true
        · simp only [ha1, ite_true]
          have h0 : z1Val r eK 0 (insertBit (pairOf k).1 j false) = 0 := by
            have := hz1 0 (insertBit (pairOf k).1 j false)
            rw [eq_zero_of_izero ha1, Int.cast_zero] at this; exact this.symm
          rw [h0, mul_zero, zero_mul]
        · simp only [ha1, Bool.false_eq_true, ite_false]
          by_cases ha2 : izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).2 j false)) = true
          · simp only [ha2, ite_true]
            have h0 : z1Val r eK 0 (insertBit (pairOf k).2 j false) = 0 := by
              have := hz1 0 (insertBit (pairOf k).2 j false)
              rw [eq_zero_of_izero ha2, Int.cast_zero] at this; exact this.symm
            rw [h0, mul_zero]
          · simp only [ha2, Bool.false_eq_true, ite_false, eval_pscale, FMono.eval_nil, mul_one,
              Int.cast_mul, hz1, Int.cast_zero, h]; ring
  set b2Fn : Fin 5 → FPoly := fun j ↦
    match j with
    | 0 => mkB2 0 | 1 => mkB2 1 | 2 => mkB2 2 | 3 => mkB2 3 | 4 => mkB2 4
  have hb2 : ∀ j : Fin 5, FPoly.eval (b2Fn j) c = B2 r h eK j := fun j ↦ by
    fin_cases j <;> exact hmkB2 _
  let z2Fast (t2p : FPoly) (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then t2p else b2Fn (missBitFast w)
  have hz2 : ∀ (t2p : FPoly) (w : Fin 32),
      FPoly.eval (z2Fast t2p w) c = z2Val r h eK (FPoly.eval t2p c) w := by
    intro t2p w; unfold z2Fast z2Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some _ => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hb2]
  let t2 : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradInt rInt v
      if izero gv then none
      else
        let zv := z2Fast [] (insertBitFast v 0 true)
        if fpolyEmpty zv then none else some (pscale (gv, []) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z1IntFast e l1Fn t1 (insertBitFast p.1 0 true)
        if izero a1 then none
        else
          let a2 := z1IntFast e l1Fn t1 (insertBitFast p.2 0 true)
          if izero a2 then none else some (pscale (a1 * a2, []) hk)
    padd linPart quadPart
  have ht2 : FPoly.eval t2 c = Q2 r h eK 0 := by
    unfold t2 Q2
    rw [eval_padd, eval_pscale, eval_pscale,
      eval_psum_filterMap c 32 _ _ (fun v ↦ segreGrad r v * z2Val r h eK 0 (insertBit v 0 true)),
      eval_psum_filterMap c 64 _ _ (fun k ↦
        h k * z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 0 true) *
              z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 0 true))]
    · rw [sum_fin15List, sum_fin120List]; simp [sub_eq_add_neg]
    · intro k _
      dsimp only
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false, pairOfFast_eq, insertBitFast_eq]
        by_cases ha1 : izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).1 0 true)) = true
        · simp only [ha1, ite_true]
          have h0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 0 true) = 0 := by
            have := hz1 t1 (insertBit (pairOf k).1 0 true)
            rw [eq_zero_of_izero ha1, Int.cast_zero, ht1] at this; exact this.symm
          rw [h0, mul_zero, zero_mul]
        · simp only [ha1, Bool.false_eq_true, ite_false]
          by_cases ha2 : izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).2 0 true)) = true
          · simp only [ha2, ite_true]
            have h0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 0 true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).2 0 true)
              rw [eq_zero_of_izero ha2, Int.cast_zero, ht1] at this; exact this.symm
            rw [h0, mul_zero]
          · simp only [ha2, Bool.false_eq_true, ite_false, eval_pscale, FMono.eval_nil, mul_one,
              Int.cast_mul, hz1, ht1, h]; ring
    · intro v _
      dsimp only
      rw [insertBitFast_eq]
      by_cases hgv : izero (segreGradInt rInt v) = true
      · simp only [hgv, ite_true]
        rw [← cast_segreGradInt, eq_zero_of_izero hgv]; simp [r]
      · by_cases hzv : fpolyEmpty (z2Fast [] (insertBit v 0 true)) = true
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, ite_true]
          have hz0 : z2Val r h eK 0 (insertBit v 0 true) = 0 := by
            have := hz2 [] (insertBit v 0 true)
            rw [eval_eq_zero_of_fpolyEmpty hzv c, FPoly.eval_nil] at this
            exact this.symm
          rw [hz0, mul_zero]
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, eval_pscale, FMono.eval_nil,
            mul_one, cast_segreGradInt, hz2, FPoly.eval_nil]; rfl
  let mkB3 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 j false
        let v := insertBitFast p.2 j false
        let c1 := z1IntFast e l1Fn 0 u
        let c2 := z1IntFast e l1Fn 0 v
        let term1 := if izero c1 then [] else pscale (c1, []) (z2Fast [] v)
        let term2 := if izero c2 then [] else pscale (c2, []) (z2Fast [] u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
  have hmkB3 (j : Fin 5) : FPoly.eval (mkB3 j) c = B3 r h eK j := by
    unfold mkB3 B3
    rw [eval_pscale, eval_psum_filterMap c 64 _ _ (fun k ↦
      h k * (z1Val r eK 0 (insertBit (pairOf k).1 j false) * z2Val r h eK 0 (insertBit (pairOf k).2 j false) +
             z2Val r h eK 0 (insertBit (pairOf k).1 j false) * z1Val r eK 0 (insertBit (pairOf k).2 j false)))]
    · rw [sum_fin120List]; simp
    · intro k _
      dsimp only
      rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq]
      have hs_eval : FPoly.eval (padd
          (if izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).1 j false)) then []
           else pscale (z1IntFast e l1Fn 0 (insertBit (pairOf k).1 j false), [])
             (z2Fast [] (insertBit (pairOf k).2 j false)))
          (if izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).2 j false)) then []
           else pscale (z1IntFast e l1Fn 0 (insertBit (pairOf k).2 j false), [])
             (z2Fast [] (insertBit (pairOf k).1 j false)))) c =
        z1Val r eK 0 (insertBit (pairOf k).1 j false) * z2Val r h eK 0 (insertBit (pairOf k).2 j false) +
        z2Val r h eK 0 (insertBit (pairOf k).1 j false) * z1Val r eK 0 (insertBit (pairOf k).2 j false) := by
        rw [eval_padd]
        congr 1
        · split_ifs with h1
          · have hz0 : z1Val r eK 0 (insertBit (pairOf k).1 j false) = 0 := by
              have := hz1 0 (insertBit (pairOf k).1 j false)
              rw [eq_zero_of_izero h1, Int.cast_zero] at this
              exact this.symm
            rw [hz0, zero_mul]; rfl
          · simp only [eval_pscale, FMono.eval_nil, mul_one, hz1, hz2, Int.cast_zero, FPoly.eval_nil]
        · split_ifs with h2
          · have hz0 : z1Val r eK 0 (insertBit (pairOf k).2 j false) = 0 := by
              have := hz1 0 (insertBit (pairOf k).2 j false)
              rw [eq_zero_of_izero h2, Int.cast_zero] at this
              exact this.symm
            rw [hz0, mul_zero]; rfl
          · simp only [eval_pscale, FMono.eval_nil, mul_one, hz1, hz2, Int.cast_zero, FPoly.eval_nil]
            ring
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false]
        by_cases hs : fpolyEmpty (padd
            (if izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).1 j false)) then []
             else pscale (z1IntFast e l1Fn 0 (insertBit (pairOf k).1 j false), [])
               (z2Fast [] (insertBit (pairOf k).2 j false)))
            (if izero (z1IntFast e l1Fn 0 (insertBit (pairOf k).2 j false)) then []
             else pscale (z1IntFast e l1Fn 0 (insertBit (pairOf k).2 j false), [])
               (z2Fast [] (insertBit (pairOf k).1 j false)))) = true
        · simp only [hs, ite_true]
          rw [← hs_eval, eval_eq_zero_of_fpolyEmpty hs c, mul_zero]
        · simp only [hs, Bool.false_eq_true, ite_false, eval_pmul, hs_eval, h]
  set b3Fn : Fin 5 → FPoly := fun j ↦
    match j with
    | 0 => mkB3 0 | 1 => mkB3 1 | 2 => mkB3 2 | 3 => mkB3 3 | 4 => mkB3 4
  have hb3 : ∀ j : Fin 5, FPoly.eval (b3Fn j) c = B3 r h eK j := fun j ↦ by
    fin_cases j <;> exact hmkB3 _
  let z3Fast (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then [] else b3Fn (missBitFast w)
  have hz3 : ∀ w : Fin 32, FPoly.eval (z3Fast w) c = z3Val r h eK 0 w := by
    intro w; unfold z3Fast z3Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some _ => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hb3]
  have hmkQ3 (i : Fin 5) :
      FPoly.eval (padd
        (pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
          let gv := segreGradInt rInt v
          if izero gv then none
          else
            let zv := z3Fast (insertBitFast v i true)
            if fpolyEmpty zv then none else some (pscale (gv, []) zv))
        (pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
          let hk := hSym k
          if fpolyEmpty hk then none
          else
            let p := pairOfFast k
            let u := insertBitFast p.1 i true
            let v := insertBitFast p.2 i true
            let c1 := z1IntFast e l1Fn t1 u
            let c2 := z1IntFast e l1Fn t1 v
            let term1 := if izero c1 then [] else pscale (c1, []) (z2Fast t2 v)
            let term2 := if izero c2 then [] else pscale (c2, []) (z2Fast t2 u)
            let s := padd term1 term2
            if fpolyEmpty s then none else some (pmul hk s))) c =
      Q3 r h eK i := by
    unfold Q3
    rw [eval_padd, eval_pscale, eval_pscale,
      eval_psum_filterMap c 32 _ _ (fun v ↦ segreGrad r v * z3Val r h eK 0 (insertBit v i true)),
      eval_psum_filterMap c 64 _ _ (fun k ↦
        h k * (z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
               z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).2 i true) +
               z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).1 i true) *
               z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)))]
    · rw [sum_fin15List, sum_fin120List]; simp [sub_eq_add_neg]
    · intro k _
      dsimp only
      rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq]
      have hs_eval : FPoly.eval (padd
          (if izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).1 i true)) then []
           else pscale (z1IntFast e l1Fn t1 (insertBit (pairOf k).1 i true), [])
             (z2Fast t2 (insertBit (pairOf k).2 i true)))
          (if izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).2 i true)) then []
           else pscale (z1IntFast e l1Fn t1 (insertBit (pairOf k).2 i true), [])
             (z2Fast t2 (insertBit (pairOf k).1 i true)))) c =
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).2 i true) +
        z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
        rw [eval_padd]
        congr 1
        · split_ifs with h1
          · have hz0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).1 i true)
              rw [eq_zero_of_izero h1, Int.cast_zero, ht1] at this
              exact this.symm
            rw [hz0, zero_mul]; rfl
          · simp only [eval_pscale, FMono.eval_nil, mul_one, hz1, hz2, ht1, ht2]
        · split_ifs with h2
          · have hz0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).2 i true)
              rw [eq_zero_of_izero h2, Int.cast_zero, ht1] at this
              exact this.symm
            rw [hz0, mul_zero]; rfl
          · simp only [eval_pscale, FMono.eval_nil, mul_one, hz1, hz2, ht1, ht2]; ring
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false]
        by_cases hs : fpolyEmpty (padd
            (if izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).1 i true)) then []
             else pscale (z1IntFast e l1Fn t1 (insertBit (pairOf k).1 i true), [])
               (z2Fast t2 (insertBit (pairOf k).2 i true)))
            (if izero (z1IntFast e l1Fn t1 (insertBit (pairOf k).2 i true)) then []
             else pscale (z1IntFast e l1Fn t1 (insertBit (pairOf k).2 i true), [])
               (z2Fast t2 (insertBit (pairOf k).1 i true)))) = true
        · simp only [hs, ite_true]
          rw [← hs_eval, eval_eq_zero_of_fpolyEmpty hs c, mul_zero]
        · simp only [hs, Bool.false_eq_true, ite_false, eval_pmul, hs_eval, h]
    · intro v _
      dsimp only
      rw [insertBitFast_eq]
      by_cases hgv : izero (segreGradInt rInt v) = true
      · simp only [hgv, ite_true]
        rw [← cast_segreGradInt, eq_zero_of_izero hgv]; simp [r]
      · by_cases hzv : fpolyEmpty (z3Fast (insertBit v i true)) = true
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, ite_true]
          have hz0 : z3Val r h eK 0 (insertBit v i true) = 0 := by
            have := hz3 (insertBit v i true)
            rw [eval_eq_zero_of_fpolyEmpty hzv c] at this
            exact this.symm
          rw [hz0, mul_zero]
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, eval_pscale, FMono.eval_nil,
            mul_one, cast_segreGradInt, hz3]; rfl
  change FPoly.eval (padd _ (pscale (-1, []) _)) c = _
  rw [eval_padd, eval_pscale, hmkQ3 face, hmkQ3 0]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  ring

theorem fastIntThirdJetMonom_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (rInt : Fin 4 → ℤ) (hr : ∀ i, (rInt i : K) = r i)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hSym : Fin 120 → FPoly) (c : ℕ → K) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (a b c' : Fin 26) :
    FPoly.eval (fastIntThirdJetMonom rInt hSym face a b c') c = 0 := by
  have hrf : (fun i ↦ (rInt i : K)) = r := funext hr
  have hhf : (fun k ↦ FPoly.eval (hSym k) c) = h := funext hh
  have hz (e : Fin 26 → ℤ) : FPoly.eval (fastIntEvalΔ3 rInt hSym face e) c = 0 := by
    rw [eval_fastIntEvalΔ3, hrf, hhf]
    exact thirdJet_eq_zero hc face _
  unfold fastIntThirdJetMonom
  split_ifs
  · exact hz _
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_psum, eval_pscale, hz]

/-! ## 4. Master Pure-Integer Checker & Theorem (`fixed_point_false`) -/

/-- Pure-kernel checker for second-jet kernel, bottom-row control, and factorization from `thirdLins`. -/
def checkFixedPointLinear (rInt : Fin 4 → ℤ)
    (probes : List (Fin 5 × Fin 26 × Fin 26))
    (free : List (Fin 120))
    (hIntCoeffs : List IntRow)
    (certRows : List (ℤ × List (ℕ × ℤ)))
    (thirdLins : List IntRow)
    (facCombs : List (List (ℕ × ℤ))) : Bool :=
  let M := probes.map fun p ↦ fastIntQ2Row rInt p.1 p.2.1 p.2.2
  let okKernel := fin120List.all fun k ↦
    let entry := certRows.getD k.val (0, [])
    let dk := entry.1
    let ws := entry.2
    let hk := hIntCoeffs.getD k.val []
    (!izero dk) &&
      intRowBeq (intRowComb M ws) (intRowScale dk (intRowSub [(k.val, 1)] (expandFreeInt free hk)))
  let okBottom := fin120List.all fun k ↦
    if Nat.beq (pairOfFast k).1.val 0 then
      let gv := segreGradInt rInt (pairOfFast k).2
      intRowBeq (hIntCoeffs.getD k.val []) (if izero gv then [] else [(0, gv)])
    else true
  let aInt (v : Fin 16) : IntRow :=
    if izero (segreGradInt rInt v) then
      if Nat.beq v.val 15 then [] else hIntCoeffs.getD (pairIdx15Fast v).val []
    else []
  let okFactor := fin120List.all fun k ↦
    let u := (pairOfFast k).1
    let v := (pairOfFast k).2
    let target := intRowSub (hIntCoeffs.getD k.val [])
      (intRowAdd (intRowScale (segreGradInt rInt v) (aInt u))
                 (intRowScale (segreGradInt rInt u) (aInt v)))
    intRowBeq target (intRowComb thirdLins (facCombs.getD k.val []))
  okKernel && okBottom && okFactor

/-- Pure-kernel checker for the 1–7 third-jet monomial identities `thirdJetMonom = s * u_0 * lin`. -/
def checkFixedPointThird (rInt : Fin 4 → ℤ)
    (hIntCoeffs : List IntRow)
    (thirdSteps : List (Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ × IntRow)) : Bool :=
  let hSym : Fin 120 → FPoly := fun k ↦ intRowToFPoly (hIntCoeffs.getD k.val [])
  thirdSteps.all fun st ↦
    let face := st.1
    let a := st.2.1
    let b := st.2.2.1
    let c' := st.2.2.2.1
    let s := st.2.2.2.2.1
    let lin := st.2.2.2.2.2
    (!izero s) &&
      pbeq (fastIntThirdJetMonom rInt hSym face a b c')
           (pscale (s, [(0, 1)]) (intRowToFPoly lin))

/-- **Master Fixed-Point Exclusion Theorem** (all 14 `{0, -1}` corners + both `t = 1` line points). -/
theorem fixed_point_false {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (rInt : Fin 4 → ℤ)
    (hzero : ∃ i : Fin 4, rInt i = 0)
    (hr : ∀ i : Fin 4, (rInt i : K) = r i)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (probes : List (Fin 5 × Fin 26 × Fin 26))
    (free : List (Fin 120))
    (hIntCoeffs : List IntRow)
    (certRows : List (ℤ × List (ℕ × ℤ)))
    (thirdSteps : List (Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ × IntRow))
    (facCombs : List (List (ℕ × ℤ)))
    (hlin : checkFixedPointLinear rInt probes free hIntCoeffs certRows
      (thirdSteps.map fun st ↦ st.2.2.2.2.2) facCombs = true)
    (hthird : checkFixedPointThird rInt hIntCoeffs thirdSteps = true) :
    False := by
  have hrf : (fun i ↦ (rInt i : K)) = r := funext hr
  have hgInt : ∀ v : Fin 16, (segreGradInt rInt v : K) = segreGrad r v := by
    intro v; rw [cast_segreGradInt, hrf]
  have hrZero : ∃ i : Fin 4, r i = 0 := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨i, by rw [← hr i, hi]; simp⟩
  have hmem120 : ∀ k : Fin 120, k ∈ fin120List := fun k ↦ by
    rw [fin120List_eq]; exact List.mem_finRange k
  unfold checkFixedPointLinear at hlin
  dsimp only at hlin
  simp only [Bool.and_eq_true, List.all_eq_true] at hlin
  obtain ⟨⟨hokKernel, hokBottom⟩, hokFactor⟩ := hlin
  set M : List IntRow := probes.map fun p ↦ fastIntQ2Row rInt p.1 p.2.1 p.2.2
  have hM : ∀ row ∈ M, evalIntRow (extH h) row = 0 := by
    intro row hrow
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hrow
    exact evalIntRow_fastIntQ2Row_eq_zero rInt hr hc p.1 p.2.1 p.2.2
  set u : ℕ → K := fun j ↦ h (free.getD j 0)
  have hh_eq : ∀ k : Fin 120, h k = evalIntRow u (hIntCoeffs.getD k.val []) := by
    intro k
    have hk := hokKernel k (hmem120 k)
    simp only [Bool.not_eq_true'] at hk
    obtain ⟨hdn, hbeq⟩ := hk
    set entry := certRows.getD k.val (0, [])
    have hcomb0 : evalIntRow (extH h) (intRowComb M entry.2) = 0 :=
      evalIntRow_comb_eq_zero hM entry.2
    have htar0 : evalIntRow (extH h)
        (intRowScale entry.1 (intRowSub [(k.val, 1)] (expandFreeInt free (hIntCoeffs.getD k.val [])))) = 0 := by
      rw [← evalIntRow_of_beq hbeq (extH h), hcomb0]
    rw [evalIntRow_scale, evalIntRow_sub, evalIntRow_expandFreeInt] at htar0
    have hdk_ne : entry.1 ≠ 0 := by
      intro h0; simp [h0, izero] at hdn
    have hdkK : (entry.1 : K) ≠ 0 := Int.cast_ne_zero.mpr hdk_ne
    have hsub0 : evalIntRow (extH h) [(k.val, 1)] - evalIntRow u (hIntCoeffs.getD k.val []) = 0 :=
      (mul_eq_zero.mp htar0).resolve_left hdkK
    simp only [evalIntRow_cons, evalIntRow_nil, Int.cast_one, one_mul, add_zero, extH, k.isLt,
      dite_true] at hsub0
    exact sub_eq_zero.mp hsub0
  -- Bottom-row full-support exclusion gives `u 0 ≠ 0`
  have hu0 : u 0 ≠ 0 := by
    intro hu0_eq
    have hg0 : segreGrad r 0 = 0 := by
      obtain ⟨i, hi⟩ := hrZero
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [vtx_bot, hi])
    have hh0 : ∀ k : Fin 120, (pairOf k).1 = 0 → h k = 0 := by
      intro k hk0
      have hb := hokBottom k (hmem120 k)
      rw [pairOfFast_eq] at hb
      have hbeq0 : Nat.beq (pairOf k).1.val 0 = true := by simp [hk0]
      simp only [hbeq0, ite_true] at hb
      rw [hh_eq k, evalIntRow_of_beq hb u]
      split_ifs
      · rfl
      · simp [hu0_eq]
    exact not_fullSupport_of_zero_bottom hg0 hh0 hsupp
  -- Third-jet linear forms vanish at `u`
  have hthird_zero : ∀ row ∈ thirdSteps.map (fun st ↦ st.2.2.2.2.2), evalIntRow u row = 0 := by
    unfold checkFixedPointThird at hthird
    simp only [List.all_eq_true] at hthird
    intro row hrow
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hrow
    have hok := hthird st hst
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨hsn, hbeq⟩ := hok
    set hSym : Fin 120 → FPoly := fun k ↦ intRowToFPoly (hIntCoeffs.getD k.val [])
    have hhSym : ∀ k : Fin 120, FPoly.eval (hSym k) u = h k := by
      intro k; rw [eval_intRowToFPoly, hh_eq k]
    have hmon0 := fastIntThirdJetMonom_eq_zero rInt hr hc hSym u hhSym
      st.1 st.2.1 st.2.2.1 st.2.2.2.1
    rw [eq_of_pbeq hbeq, eval_pscale, eval_intRowToFPoly] at hmon0
    simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one] at hmon0
    have hs_ne : st.2.2.2.2.1 ≠ 0 := by
      intro h0; simp [h0, izero] at hsn
    have hsK : (st.2.2.2.2.1 : K) ≠ 0 := Int.cast_ne_zero.mpr hs_ne
    exact (mul_eq_zero.mp hmon0).resolve_left (mul_ne_zero hsK hu0)
  -- Factorization into `L * (1 + A)`
  let aInt (v : Fin 16) : IntRow :=
    if izero (segreGradInt rInt v) then
      if Nat.beq v.val 15 then [] else hIntCoeffs.getD (pairIdx15Fast v).val []
    else []
  let aK : Fin 16 → K := fun v ↦ evalIntRow u (aInt v)
  have ha_supp : ∀ v : Fin 16, segreGrad r v ≠ 0 → aK v = 0 := by
    intro v hgv
    have hnz : izero (segreGradInt rInt v) = false := by
      cases hz : izero (segreGradInt rInt v) with
      | false => rfl
      | true =>
        exfalso; apply hgv
        rw [← hgInt v, eq_zero_of_izero hz]; simp
    simp only [aK, aInt, hnz, Bool.false_eq_true, ite_false, evalIntRow_nil]
  have hh_fac : ∀ k : Fin 120,
      h k = aK (pairOf k).1 * segreGrad r (pairOf k).2 +
            aK (pairOf k).2 * segreGrad r (pairOf k).1 := by
    intro k
    have hfk := hokFactor k (hmem120 k)
    rw [pairOfFast_eq] at hfk
    have hcomb0 := evalIntRow_comb_eq_zero hthird_zero (facCombs.getD k.val [])
    have htar0 : evalIntRow u (intRowSub (hIntCoeffs.getD k.val [])
        (intRowAdd (intRowScale (segreGradInt rInt (pairOf k).2) (aInt (pairOf k).1))
                   (intRowScale (segreGradInt rInt (pairOf k).1) (aInt (pairOf k).2)))) = 0 := by
      rw [evalIntRow_of_beq hfk u, hcomb0]
    rw [evalIntRow_sub, evalIntRow_add, evalIntRow_scale, evalIntRow_scale,
      ← hh_eq k, hgInt, hgInt] at htar0
    have := sub_eq_zero.mp htar0
    change h k = segreGrad r (pairOf k).2 * aK (pairOf k).1 +
                 segreGrad r (pairOf k).1 * aK (pairOf k).2 at this
    rw [this]; ring
  exact not_irreducible_and_fullSupport_of_factor hrZero aK ha_supp hh_fac ⟨hirr, hsupp⟩

/-! ## 5. Dense univariate integer polynomials (`UPoly`) for the two exceptional lines -/

/-- Dense univariate polynomial `c_0 + c_1 t + c_2 t^2 + ...` in `ℤ[t]` (no trailing zeros). -/
abbrev UPoly := List ℤ

def uEval {K : Type*} [CommRing K] (t : K) : UPoly → K
  | [] => 0
  | a :: p => (a : K) + t * uEval t p

@[simp] theorem uEval_nil {K : Type*} [CommRing K] (t : K) : uEval t [] = 0 := rfl

@[simp] theorem uEval_cons {K : Type*} [CommRing K] (t : K) (a : ℤ) (p : UPoly) :
    uEval t (a :: p) = (a : K) + t * uEval t p := rfl

def uCons (a : ℤ) (p : UPoly) : UPoly :=
  if izero a && p.isEmpty then [] else a :: p

def uAdd : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uCons (a + b) (uAdd p q)

def uScale (c : ℤ) : UPoly → UPoly
  | [] => []
  | a :: p => uCons (c * a) (uScale c p)

def uNeg (p : UPoly) : UPoly := uScale (-1) p

def uSub (p q : UPoly) : UPoly := uAdd p (uNeg q)

def uMul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: p, q => uAdd (uScale a q) (uCons 0 (uMul p q))

def uPow (p : UPoly) : ℕ → UPoly
  | 0 => [1]
  | n + 1 => uMul p (uPow p n)

def uBeq : UPoly → UPoly → Bool
  | [], [] => true
  | a :: p, b :: q => (a == b) && uBeq p q
  | _, _ => false

/-- Guard polynomial `D * t^a * (t - 1)^b * (t + 1)^c` in `ℤ[t]`. -/
def uGuard (D : ℤ) (a b c : ℕ) : UPoly :=
  uScale D (uMul (uPow [0, 1] a) (uMul (uPow [-1, 1] b) (uPow [1, 1] c)))

/-- Convert a `UPoly` to an `FPoly` in variable index `tIdx`. -/
def uPolyToFPolyAux (tIdx : ℕ) (deg : ℕ) : UPoly → FPoly
  | [] => []
  | a :: p =>
    let tail := uPolyToFPolyAux tIdx (deg + 1) p
    if izero a then tail
    else padd (if deg == 0 then [(a, [])] else [(a, [(tIdx, deg)])]) tail

def uPolyToFPoly (tIdx : ℕ) (p : UPoly) : FPoly :=
  uPolyToFPolyAux tIdx 0 p

section UPolySoundness

variable {K : Type*} [CommRing K]

theorem uEval_uCons (t : K) (a : ℤ) (p : UPoly) :
    uEval t (uCons a p) = (a : K) + t * uEval t p := by
  unfold uCons
  split_ifs with h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [eq_zero_of_izero h.1, h.2]; simp
  · rfl

theorem uEval_uAdd (t : K) (p q : UPoly) :
    uEval t (uAdd p q) = uEval t p + uEval t q := by
  induction p generalizing q with
  | nil => simp [uAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [uAdd]
    | cons b q =>
      simp only [uAdd, uEval_uCons, ih, uEval_cons, Int.cast_add]; ring

theorem uEval_uScale (t : K) (c : ℤ) (p : UPoly) :
    uEval t (uScale c p) = (c : K) * uEval t p := by
  induction p with
  | nil => simp [uScale]
  | cons a p ih =>
    simp only [uScale, uEval_uCons, ih, uEval_cons, Int.cast_mul]; ring

theorem uEval_uNeg (t : K) (p : UPoly) : uEval t (uNeg p) = -uEval t p := by
  unfold uNeg; rw [uEval_uScale]; simp

theorem uEval_uSub (t : K) (p q : UPoly) : uEval t (uSub p q) = uEval t p - uEval t q := by
  unfold uSub; rw [uEval_uAdd, uEval_uNeg]; ring

theorem uEval_uMul (t : K) (p q : UPoly) :
    uEval t (uMul p q) = uEval t p * uEval t q := by
  induction p with
  | nil => simp [uMul]
  | cons a p ih =>
    simp only [uMul, uEval_uAdd, uEval_uScale, uEval_uCons, ih, uEval_cons, Int.cast_zero,
      zero_add]; ring

theorem uEval_uPow (t : K) (p : UPoly) (n : ℕ) :
    uEval t (uPow p n) = (uEval t p) ^ n := by
  induction n with
  | zero => simp [uPow, uEval]
  | succ n ih => simp only [uPow, uEval_uMul, ih, pow_succ']

theorem uEval_of_uBeq {p q : UPoly} (hb : uBeq p q = true) (t : K) :
    uEval t p = uEval t q := by
  induction p generalizing q with
  | nil => cases q <;> simp [uBeq] at hb ⊢
  | cons a p ih =>
    cases q with
    | nil => simp [uBeq] at hb
    | cons b q =>
      simp only [uBeq, Bool.and_eq_true, beq_iff_eq] at hb
      rw [uEval_cons, uEval_cons, hb.1, ih hb.2]

theorem uEval_uGuard (t : K) (D : ℤ) (a b c : ℕ) :
    uEval t (uGuard D a b c) = (D : K) * t ^ a * (t - 1) ^ b * (t + 1) ^ c := by
  unfold uGuard
  rw [uEval_uScale, uEval_uMul, uEval_uMul, uEval_uPow, uEval_uPow, uEval_uPow]
  have h1 : uEval t [0, 1] = t := by simp [uEval]
  have h2 : uEval t [-1, 1] = t - 1 := by simp [uEval]; ring
  have h3 : uEval t [1, 1] = t + 1 := by simp [uEval]; ring
  rw [h1, h2, h3]; ring

private theorem eval_uPolyToFPolyAux (tIdx : ℕ) (c : ℕ → K) (deg : ℕ) (p : UPoly) :
    FPoly.eval (uPolyToFPolyAux tIdx deg p) c = (c tIdx) ^ deg * uEval (c tIdx) p := by
  induction p generalizing deg with
  | nil => simp [uPolyToFPolyAux]
  | cons a p ih =>
    unfold uPolyToFPolyAux
    dsimp only
    by_cases hz : izero a = true
    · simp only [hz, ite_true]
      rw [eq_zero_of_izero hz, ih (deg + 1), uEval_cons, Int.cast_zero, zero_add, pow_succ]
      ring
    · simp only [hz, Bool.false_eq_true, ite_false]
      rw [eval_padd, ih (deg + 1), uEval_cons]
      by_cases hd : deg = 0
      · subst hd
        simp only [beq_self_eq_true, ite_true, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
          mul_one, add_zero, pow_zero, one_mul, Nat.zero_add, pow_one]
      · have hne : (deg == 0) = false := beq_false_of_ne hd
        simp only [hne, Bool.false_eq_true, ite_false, FPoly.eval_cons, FPoly.eval_nil,
          FMono.eval_cons, FMono.eval_nil, mul_one, add_zero, pow_succ]
        ring

theorem eval_uPolyToFPoly (tIdx : ℕ) (c : ℕ → K) (p : UPoly) :
    FPoly.eval (uPolyToFPoly tIdx p) c = uEval (c tIdx) p := by
  unfold uPolyToFPoly
  rw [eval_uPolyToFPolyAux, pow_zero, one_mul]

end UPolySoundness

/-! ## 6. Sparse `UPoly` linear-form algebra (`URow`) -/

/-- Sorted sparse `UPoly` linear form `∑ (j, p_j) ↦ p_j(t) * v j`. -/
abbrev URow := List (ℕ × UPoly)

def evalURow {K : Type*} [CommRing K] (t : K) (v : ℕ → K) : URow → K
  | [] => 0
  | (j, p) :: rest => uEval t p * v j + evalURow t v rest

@[simp] theorem evalURow_nil {K : Type*} [CommRing K] (t : K) (v : ℕ → K) :
    evalURow t v [] = 0 := rfl

@[simp] theorem evalURow_cons {K : Type*} [CommRing K] (t : K) (v : ℕ → K) (j : ℕ) (p : UPoly)
    (rest : URow) :
    evalURow t v ((j, p) :: rest) = uEval t p * v j + evalURow t v rest := rfl

def uRowAddAux (j : ℕ) (p : UPoly) (r1 : URow) (rec : URow → URow) : URow → URow
  | [] => if p.isEmpty then r1 else (j, p) :: r1
  | (k, q) :: r2 =>
    if Nat.beq j k then
      let s := uAdd p q
      if s.isEmpty then rec r2 else (j, s) :: rec r2
    else if Nat.blt j k then
      if p.isEmpty then rec ((k, q) :: r2) else (j, p) :: rec ((k, q) :: r2)
    else
      (k, q) :: uRowAddAux j p r1 rec r2

def uRowAdd : URow → URow → URow
  | [], r2 => r2
  | (j, p) :: r1, r2 => uRowAddAux j p r1 (uRowAdd r1) r2

def uRowScale (s : UPoly) : URow → URow
  | [] => []
  | (j, p) :: rest =>
    let q := uMul s p
    if q.isEmpty then uRowScale s rest else (j, q) :: uRowScale s rest

def uRowSub (r1 r2 : URow) : URow :=
  uRowAdd r1 (uRowScale [-1] r2)

def uRowComb (rows : List URow) (ws : List (ℕ × UPoly)) : URow :=
  ws.foldl (fun acc w ↦ uRowAdd acc (uRowScale w.2 (rows.getD w.1 []))) []

def uRowBeq : URow → URow → Bool
  | [], [] => true
  | (j, p) :: r1, (k, q) :: r2 => Nat.beq j k && uBeq p q && uRowBeq r1 r2
  | _, _ => false

def expandFreeU (free : List (Fin 120)) (row : URow) : URow :=
  row.foldl (fun acc p ↦ uRowAdd acc (if p.2.isEmpty then [] else [((free.getD p.1 0).val, p.2)])) []

def uRowDropVars (kill : List ℕ) (row : URow) : URow :=
  row.filter fun p ↦ !kill.elem p.1

/-- Convert a `URow` in `u_0..u_9` with parameter `t` at `tIdx` to `FPoly`. -/
def uRowToFPoly (tIdx : ℕ) (row : URow) : FPoly :=
  psum 32 (row.map fun (j, p) ↦ pscale (1, [(j, 1)]) (uPolyToFPoly tIdx p))

section URowSoundness

variable {K : Type*} [CommRing K]

private theorem uEval_eq_zero_of_isEmpty (t : K) {p : UPoly} (hp : p.isEmpty = true) :
    uEval t p = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private theorem evalURow_addAux (j : ℕ) (p : UPoly) (r1 : URow) (rec : URow → URow)
    (t : K) (v : ℕ → K) (hrec : ∀ x, evalURow t v (rec x) = evalURow t v r1 + evalURow t v x)
    (r2 : URow) :
    evalURow t v (uRowAddAux j p r1 rec r2) = evalURow t v ((j, p) :: r1) + evalURow t v r2 := by
  induction r2 with
  | nil =>
    unfold uRowAddAux
    split_ifs with he
    · simp [uEval_eq_zero_of_isEmpty t he]
    · simp
  | cons x r2 ih =>
    rcases x with ⟨k, q⟩
    unfold uRowAddAux
    by_cases hjk : Nat.beq j k = true
    · simp only [hjk, ite_true]
      have hk : j = k := Nat.eq_of_beq_eq_true hjk
      subst hk
      by_cases hs : (uAdd p q).isEmpty = true
      · simp only [hs, ite_true, hrec, evalURow_cons]
        have hs0 : uEval t p + uEval t q = 0 := by
          rw [← uEval_uAdd]; exact uEval_eq_zero_of_isEmpty t hs
        linear_combination -(v j) * hs0
      · simp only [hs, Bool.false_eq_true, ite_false, hrec, evalURow_cons, uEval_uAdd]; ring
    · simp only [hjk, Bool.false_eq_true, ite_false]
      by_cases hlt : Nat.blt j k = true
      · simp only [hlt, ite_true]
        by_cases hp : p.isEmpty = true
        · simp [hp, uEval_eq_zero_of_isEmpty t hp, hrec]
        · simp only [hp, Bool.false_eq_true, ite_false, evalURow_cons, hrec]; ring
      · simp only [hlt, Bool.false_eq_true, ite_false, evalURow_cons, ih]; ring

theorem evalURow_add (r1 r2 : URow) (t : K) (v : ℕ → K) :
    evalURow t v (uRowAdd r1 r2) = evalURow t v r1 + evalURow t v r2 := by
  induction r1 generalizing r2 with
  | nil => simp [uRowAdd]
  | cons x r1 ih => rcases x with ⟨j, p⟩; exact evalURow_addAux j p r1 (uRowAdd r1) t v ih r2

theorem evalURow_scale (s : UPoly) (r : URow) (t : K) (v : ℕ → K) :
    evalURow t v (uRowScale s r) = uEval t s * evalURow t v r := by
  induction r with
  | nil => simp [uRowScale]
  | cons x rest ih =>
    rcases x with ⟨j, p⟩
    unfold uRowScale
    dsimp only
    split_ifs with he
    · have h0 : uEval t s * uEval t p = 0 := by
        rw [← uEval_uMul]; exact uEval_eq_zero_of_isEmpty t he
      rw [ih, evalURow_cons]
      linear_combination -(v j) * h0
    · simp only [evalURow_cons, ih, uEval_uMul]; ring

theorem evalURow_sub (r1 r2 : URow) (t : K) (v : ℕ → K) :
    evalURow t v (uRowSub r1 r2) = evalURow t v r1 - evalURow t v r2 := by
  unfold uRowSub
  rw [evalURow_add, evalURow_scale]
  have hm : uEval t [-1] = -1 := by simp [uEval]
  rw [hm]; ring

theorem evalURow_of_beq {r1 r2 : URow} (hb : uRowBeq r1 r2 = true) (t : K) (v : ℕ → K) :
    evalURow t v r1 = evalURow t v r2 := by
  induction r1 generalizing r2 with
  | nil => cases r2 <;> simp [uRowBeq] at hb ⊢
  | cons x1 r1 ih =>
    cases r2 with
    | nil => simp [uRowBeq] at hb
    | cons x2 r2 =>
      rcases x1 with ⟨j, p⟩; rcases x2 with ⟨k, q⟩
      simp only [uRowBeq, Bool.and_eq_true] at hb
      rw [evalURow_cons, evalURow_cons, Nat.eq_of_beq_eq_true hb.1.1,
        uEval_of_uBeq hb.1.2 t, ih hb.2]

theorem evalURow_comb_eq_zero {rows : List URow} {t : K} {v : ℕ → K}
    (hrows : ∀ r ∈ rows, evalURow t v r = 0) (ws : List (ℕ × UPoly)) :
    evalURow t v (uRowComb rows ws) = 0 := by
  unfold uRowComb
  have hgen : ∀ (acc : URow) (l : List (ℕ × UPoly)),
      evalURow t v acc = 0 →
      evalURow t v (l.foldl (fun a w ↦ uRowAdd a (uRowScale w.2 (rows.getD w.1 []))) acc) = 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h; exact h
    | cons w l ih =>
      intro hacc
      apply ih
      rw [evalURow_add, hacc, zero_add, evalURow_scale]
      by_cases hi : w.1 < rows.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          hrows _ (List.getElem_mem hi), mul_zero]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none, evalURow_nil, mul_zero]
  exact hgen [] ws rfl

theorem evalURow_expandFreeU (free : List (Fin 120)) (t : K) (h : Fin 120 → K) (row : URow) :
    evalURow t (extH h) (expandFreeU free row) =
      evalURow t (fun j ↦ h (free.getD j 0)) row := by
  unfold expandFreeU
  have hgen : ∀ (acc : URow) (l : URow),
      evalURow t (extH h)
        (l.foldl (fun a p ↦ uRowAdd a (if p.2.isEmpty then [] else [((free.getD p.1 0).val, p.2)])) acc) =
      evalURow t (extH h) acc + evalURow t (fun j ↦ h (free.getD j 0)) l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons p l ih =>
      rw [List.foldl_cons, ih, evalURow_add, evalURow_cons]
      split_ifs with he
      · simp [uEval_eq_zero_of_isEmpty t he]
      · simp [extH]; ring
  simpa using hgen [] row

theorem evalURow_dropVars {kill : List ℕ} {t : K} {v : ℕ → K}
    (hkill : ∀ j ∈ kill, v j = 0) (row : URow) :
    evalURow t v (uRowDropVars kill row) = evalURow t v row := by
  unfold uRowDropVars
  induction row with
  | nil => rfl
  | cons p row ih =>
    rcases p with ⟨j, q⟩
    simp only [List.filter_cons]
    by_cases hmem : j ∈ kill
    · have hel : (!kill.elem j) = false := by simp [hmem]
      simp only [hel, Bool.false_eq_true, ite_false, evalURow_cons, hkill j hmem, mul_zero,
        zero_add, ih]
    · have hel : (!kill.elem j) = true := by simp [hmem]
      simp only [hel, ite_true, evalURow_cons, ih]

theorem eval_uRowToFPoly (tIdx : ℕ) (c : ℕ → K) (row : URow) :
    FPoly.eval (uRowToFPoly tIdx row) c = evalURow (c tIdx) c row := by
  unfold uRowToFPoly
  rw [eval_psum, List.map_map]
  induction row with
  | nil => rfl
  | cons p row ih =>
    rcases p with ⟨j, q⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, eval_pscale, eval_uPolyToFPoly,
      FMono.eval_cons, FMono.eval_nil, Int.cast_one, pow_one, mul_one, one_mul, evalURow_cons, ih]
    ring

end URowSoundness

/-! ## 7. O(1)-table hoisted `UPoly` second-jet and third-jet evaluators -/

def segreGradU (rU : Fin 4 → UPoly) (v : Fin 16) : UPoly :=
  uMul (uMul (if vtxBitFast v 0 then [1] else rU 0) (if vtxBitFast v 1 then [1] else rU 1))
       (uMul (if vtxBitFast v 2 then [1] else rU 2) (if vtxBitFast v 3 then [1] else rU 3))

theorem uEval_segreGradU {K : Type*} [CommRing K] (rU : Fin 4 → UPoly) (t : K) (v : Fin 16) :
    uEval t (segreGradU rU v) = segreGrad (fun i ↦ uEval t (rU i)) v := by
  unfold segreGradU segreGrad
  rw [Fin.prod_univ_four, uEval_uMul, uEval_uMul, uEval_uMul,
    vtxBitFast_eq v 0, vtxBitFast_eq v 1, vtxBitFast_eq v 2, vtxBitFast_eq v 3]
  cases vtx v 0 <;> cases vtx v 1 <;> cases vtx v 2 <;> cases vtx v 3 <;>
    simp [uEval] <;> ring

def uListSum : List UPoly → UPoly
  | [] => []
  | p :: ps => uAdd p (uListSum ps)

theorem uEval_uListSum {K : Type*} [CommRing K] (t : K) (l : List UPoly) :
    uEval t (uListSum l) = (l.map (uEval t)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [uListSum, uEval_uAdd, ih]

def L1U (rU : Fin 4 → UPoly) (e : Fin 26 → ℤ) (j : Fin 5) : UPoly :=
  uNeg <| uListSum <| fin15List.map fun v ↦
    match initIdxFast (insertBitFast v j false) with
    | some a => if izero (e a) then [] else uScale (e a) (segreGradU rU v)
    | none => []

theorem uEval_L1U {K : Type*} [CommRing K] (rU : Fin 4 → UPoly) (t : K) (e : Fin 26 → ℤ) (j : Fin 5) :
    uEval t (L1U rU e j) = L1 (fun i ↦ uEval t (rU i)) (fun a ↦ (e a : K)) j := by
  unfold L1U L1
  rw [uEval_uNeg, uEval_uListSum, List.map_map, sum_fin15List]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [insertBitFast_eq, initIdxFast_eq]
  cases initIdxOpt (insertBit v j false) with
  | none => simp
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [uEval_uScale, uEval_segreGradU, mul_comm]

def z1UFast (e : Fin 26 → ℤ) (l1Fn : Fin 5 → UPoly) (t1 : UPoly) (w : Fin 32) : UPoly :=
  match initIdxFast w with
  | some a => if izero (e a) then [] else [e a]
  | none => if Nat.beq w.val 31 then t1 else l1Fn (missBitFast w)

/-- Hoisted `UPoly` second-jet linear row `Q2(face) - Q2(0)` for tangent `probeTangent a b`. -/
def fastUPolyQ2Row (rU : Fin 4 → UPoly) (face : Fin 5) (a b : Fin 26) : URow :=
  let e := probeTangent a b
  let l0 := L1U rU e 0
  let l1 := L1U rU e 1
  let l2 := L1U rU e 2
  let l3 := L1U rU e 3
  let l4 := L1U rU e 4
  let l1Fn : Fin 5 → UPoly := fun j ↦
    match j with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4
  let z0 := z1UFast e l1Fn []
  let t1 := uNeg <| uListSum <| fin15List.map fun v ↦
    let gv := segreGradU rU v
    if gv.isEmpty then [] else uMul gv (z0 (insertBitFast v 0 true))
  let zt := z1UFast e l1Fn t1
  let lowPairs (i : Fin 5) : List (Fin 5 × UPoly) :=
    fin15List.filterMap fun v ↦
      let w := insertBitFast v i true
      match initIdxFast w with
      | some _ => none
      | none => if Nat.beq w.val 31 then none else
          let gv := segreGradU rU v
          if gv.isEmpty then none else some (missBitFast w, gv)
  let lpFace := lowPairs face
  let lp0 := lowPairs 0
  let q2Entry (i : Fin 5) (lp : List (Fin 5 × UPoly)) (k : Fin 120) : UPoly :=
    let p := pairOfFast k
    let u1 := zt (insertBitFast p.1 i true)
    let up := if u1.isEmpty then [] else uNeg (uMul u1 (zt (insertBitFast p.2 i true)))
    let low := uListSum (lp.map fun (j, gv) ↦
      let a1 := z0 (insertBitFast p.1 j false)
      if a1.isEmpty then [] else uMul gv (uMul a1 (z0 (insertBitFast p.2 j false))))
    uAdd up low
  fin120List.filterMap fun k ↦
    let c := uSub (q2Entry face lpFace k) (q2Entry 0 lp0 k)
    if c.isEmpty then none else some (k.val, c)

theorem evalURow_fastUPolyQ2Row_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (rU : Fin 4 → UPoly) (t : K)
    (hr : ∀ i, uEval t (rU i) = r i)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (face : Fin 5) (a b : Fin 26) :
    evalURow t (extH h) (fastUPolyQ2Row rU face a b) = 0 := by
  have hrf : (fun i ↦ uEval t (rU i)) = r := funext hr
  set e : Fin 26 → ℤ := probeTangent a b
  set eK : Fin 26 → K := fun x ↦ (e x : K)
  set l1Fn : Fin 5 → UPoly := fun j ↦
    match j with
    | 0 => L1U rU e 0 | 1 => L1U rU e 1 | 2 => L1U rU e 2
    | 3 => L1U rU e 3 | 4 => L1U rU e 4
  have hl1 : ∀ j : Fin 5, uEval t (l1Fn j) = L1 r eK j := fun j ↦ by
    rw [← hrf]; fin_cases j <;> exact uEval_L1U rU t e _
  have hz1 : ∀ (t1 : UPoly) (w : Fin 32),
      uEval t (z1UFast e l1Fn t1 w) = z1Val r eK (uEval t t1) w := by
    intro t1 w; unfold z1UFast z1Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some x =>
      dsimp only
      split_ifs with hz
      · simp [eK, eq_zero_of_izero hz]
      · simp [uEval, eK]
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hl1]
  set t1 : UPoly := uNeg <| uListSum <| fin15List.map fun v ↦
    let gv := segreGradU rU v
    if gv.isEmpty then [] else uMul gv (z1UFast e l1Fn [] (insertBitFast v 0 true))
  have ht1 : uEval t t1 = T1 r eK 0 := by
    unfold t1 T1
    rw [uEval_uNeg, uEval_uListSum, List.map_map, sum_fin15List]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hgv
    · rw [← hrf, ← uEval_segreGradU rU t v, uEval_eq_zero_of_isEmpty t hgv, zero_mul]; rfl
    · rw [uEval_uMul, uEval_segreGradU, hrf, insertBitFast_eq, hz1]; rfl
  have hlow (i : Fin 5) (k : Fin 120) :
      uEval t (uListSum (((fin15List.filterMap fun v ↦
        let w := insertBitFast v i true
        match initIdxFast w with
        | some _ => none
        | none => if Nat.beq w.val 31 then none else
            let gv := segreGradU rU v
            if gv.isEmpty then none else some (missBitFast w, gv)).map fun (j, gv) ↦
          let a1 := z1UFast e l1Fn [] (insertBitFast (pairOfFast k).1 j false)
          if a1.isEmpty then [] else uMul gv (uMul a1 (z1UFast e l1Fn [] (insertBitFast (pairOfFast k).2 j false)))))) =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v *
          (match initIdxOpt (insertBit v i true) with
           | some _ => 0
           | none => if insertBit v i true = 31 then 0 else
               z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
               z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
    rw [uEval_uListSum, ← sum_fin15List]
    have hgen : ∀ l : List (Fin 16),
        (((l.filterMap fun v ↦
          let w := insertBitFast v i true
          match initIdxFast w with
          | some _ => none
          | none => if Nat.beq w.val 31 then none else
              let gv := segreGradU rU v
              if gv.isEmpty then none else some (missBitFast w, gv)).map fun (j, gv) ↦
            let a1 := z1UFast e l1Fn [] (insertBitFast (pairOfFast k).1 j false)
            if a1.isEmpty then [] else uMul gv (uMul a1 (z1UFast e l1Fn [] (insertBitFast (pairOfFast k).2 j false)))).map (uEval t)).sum =
        (l.map fun v ↦
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none => if insertBit v i true = 31 then 0 else
                 z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                 z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false))).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [List.filterMap_cons, List.map_cons, List.sum_cons]
        dsimp only
        rw [insertBitFast_eq v i true, initIdxFast_eq (insertBit v i true)]
        cases ho : initIdxOpt (insertBit v i true) with
        | some _ => simp only [mul_zero, zero_add, ih]
        | none =>
          by_cases h31 : insertBit v i true = 31
          · have hbq : Nat.beq (insertBit v i true).val 31 = true := (nat_beq_31_iff _).mpr h31
            rw [hbq, h31]; simp only [ite_true, mul_zero, zero_add, ih]
          · have hbq : Nat.beq (insertBit v i true).val 31 = false := by
              cases hb : Nat.beq (insertBit v i true).val 31 with
              | false => rfl
              | true => exact absurd ((nat_beq_31_iff _).mp hb) h31
            by_cases hgv : (segreGradU rU v).isEmpty = true
            · have hg0 : segreGrad r v = 0 := by
                rw [← hrf, ← uEval_segreGradU rU t v]; exact uEval_eq_zero_of_isEmpty t hgv
              simp only [h31, hbq, Bool.false_eq_true, ite_false, hgv, ite_true, hg0, zero_mul,
                zero_add, ih]
            · simp only [h31, hbq, Bool.false_eq_true, ite_false, hgv, List.map_cons, List.sum_cons,
                missBitFast_eq _ h31 ho]
              rw [ih]; congr 1
              split_ifs with ha1
              · have ha0 : z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) = 0 := by
                  have := hz1 [] (insertBitFast (pairOfFast k).1 (missBit (insertBit v i true)) false)
                  rw [uEval_eq_zero_of_isEmpty t ha1, uEval_nil, insertBitFast_eq, pairOfFast_eq] at this
                  exact this.symm
                rw [ha0, zero_mul, mul_zero]; rfl
              · simp only [uEval_uMul, uEval_segreGradU, hrf, insertBitFast_eq, pairOfFast_eq,
                  hz1, uEval_nil]
    exact hgen _
  have hsum_q2 (i : Fin 5) :
      (∑ k : Fin 120,
        uEval t (let p := pairOfFast k
          let u1 := z1UFast e l1Fn t1 (insertBitFast p.1 i true)
          uAdd (if u1.isEmpty then [] else uNeg (uMul u1 (z1UFast e l1Fn t1 (insertBitFast p.2 i true))))
          (uListSum (((fin15List.filterMap fun v ↦
            let w := insertBitFast v i true
            match initIdxFast w with
            | some _ => none
            | none => if Nat.beq w.val 31 then none else
                let gv := segreGradU rU v
                if gv.isEmpty then none else some (missBitFast w, gv)).map fun (j, gv) ↦
              let a1 := z1UFast e l1Fn [] (insertBitFast p.1 j false)
              if a1.isEmpty then [] else uMul gv (uMul a1 (z1UFast e l1Fn [] (insertBitFast p.2 j false))))))) * h k) =
      Q2 r h eK i := by
    have hterm (k : Fin 120) :
        uEval t (let p := pairOfFast k
          let u1 := z1UFast e l1Fn t1 (insertBitFast p.1 i true)
          uAdd (if u1.isEmpty then [] else uNeg (uMul u1 (z1UFast e l1Fn t1 (insertBitFast p.2 i true))))
          (uListSum (((fin15List.filterMap fun v ↦
            let w := insertBitFast v i true
            match initIdxFast w with
            | some _ => none
            | none => if Nat.beq w.val 31 then none else
                let gv := segreGradU rU v
                if gv.isEmpty then none else some (missBitFast w, gv)).map fun (j, gv) ↦
              let a1 := z1UFast e l1Fn [] (insertBitFast p.1 j false)
              if a1.isEmpty then [] else uMul gv (uMul a1 (z1UFast e l1Fn [] (insertBitFast p.2 j false))))))) =
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) +
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none => if insertBit v i true = 31 then 0 else
                 z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                 z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
      dsimp only
      rw [uEval_uAdd, hlow i k]
      congr 1
      split_ifs with hu1
      · have hu0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) = 0 := by
          have := hz1 t1 (insertBitFast (pairOfFast k).1 i true)
          rw [uEval_eq_zero_of_isEmpty t hu1, ht1, insertBitFast_eq, pairOfFast_eq] at this
          exact this.symm
        rw [hu0, zero_mul, neg_zero]; rfl
      · rw [uEval_uNeg, uEval_uMul, insertBitFast_eq, insertBitFast_eq, pairOfFast_eq,
          hz1, hz1, ht1]
    simp_rw [hterm, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold Q2
    have h1 : (∑ k : Fin 120,
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) * h k) =
        -∑ k : Fin 120, h k *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, ∑ k : Fin 120,
        segreGrad r v *
          (match initIdxOpt (insertBit v i true) with
           | some _ => 0
           | none => if insertBit v i true = 31 then 0 else
               z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
               z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) * h k) =
        -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * z2Val r h eK 0 (insertBit v i true)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold z2Val
      cases initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none =>
        split_ifs
        · simp
        · unfold B2; simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  have hfilter : ∀ (f : Fin 120 → UPoly),
      evalURow t (extH h) (fin120List.filterMap fun k ↦
        if (f k).isEmpty then none else some (k.val, f k)) =
      ∑ k : Fin 120, uEval t (f k) * h k := by
    intro f
    have hgen : ∀ l : List (Fin 120),
        evalURow t (extH h) (l.filterMap fun k ↦
          if (f k).isEmpty then none else some (k.val, f k)) =
        (l.map fun k ↦ uEval t (f k) * h k).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        split_ifs with he
        · simp only [uEval_eq_zero_of_isEmpty t he, zero_mul, zero_add, ih]
        · simp only [evalURow_cons, extH, k.isLt, dite_true, ih]
    rw [hgen, sum_fin120List]
  unfold fastUPolyQ2Row
  dsimp only
  rw [hfilter]
  simp only [uEval_uSub, sub_mul, Finset.sum_sub_distrib]
  rw [hsum_q2 face, hsum_q2 0]
  exact secondJet_eq_zero hc face eK

/-- Hoisted symbolic `Q3(face) - Q3(0)` for univariate `rU : Fin 4 → UPoly` (`t` at `tIdx`)
and polynomial `hSym : Fin 120 → FPoly`. -/
def fastUEvalΔ3 (tIdx : ℕ) (rU : Fin 4 → UPoly) (hSym : Fin 120 → FPoly)
    (face : Fin 5) (e : Fin 26 → ℤ) : FPoly :=
  let l0 := L1U rU e 0
  let l1 := L1U rU e 1
  let l2 := L1U rU e 2
  let l3 := L1U rU e 3
  let l4 := L1U rU e 4
  let l1Fn : Fin 5 → UPoly := fun j ↦
    match j with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4
  let z0 := z1UFast e l1Fn []
  let t1 := uNeg <| uListSum <| fin15List.map fun v ↦
    let gv := segreGradU rU v
    if gv.isEmpty then [] else uMul gv (z0 (insertBitFast v 0 true))
  let zt := z1UFast e l1Fn t1
  let toF (p : UPoly) : FPoly := uPolyToFPoly tIdx p
  let mkB2 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z0 (insertBitFast p.1 j false)
        if a1.isEmpty then none
        else
          let a2 := z0 (insertBitFast p.2 j false)
          if a2.isEmpty then none else some (pmul (toF (uMul a1 a2)) hk)
  let b2_0 := mkB2 0
  let b2_1 := mkB2 1
  let b2_2 := mkB2 2
  let b2_3 := mkB2 3
  let b2_4 := mkB2 4
  let b2Fn : Fin 5 → FPoly := fun j ↦
    match j with | 0 => b2_0 | 1 => b2_1 | 2 => b2_2 | 3 => b2_3 | 4 => b2_4
  let z2Fast (t2 : FPoly) (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then t2 else b2Fn (missBitFast w)
  let t2 : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradU rU v
      if gv.isEmpty then none
      else
        let zv := z2Fast [] (insertBitFast v 0 true)
        if fpolyEmpty zv then none else some (pmul (toF gv) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := zt (insertBitFast p.1 0 true)
        if a1.isEmpty then none
        else
          let a2 := zt (insertBitFast p.2 0 true)
          if a2.isEmpty then none else some (pmul (toF (uMul a1 a2)) hk)
    padd linPart quadPart
  let mkB3 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 j false
        let v := insertBitFast p.2 j false
        let c1 := z0 u
        let c2 := z0 v
        let term1 := if c1.isEmpty then [] else pmul (toF c1) (z2Fast [] v)
        let term2 := if c2.isEmpty then [] else pmul (toF c2) (z2Fast [] u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
  let b3_0 := mkB3 0
  let b3_1 := mkB3 1
  let b3_2 := mkB3 2
  let b3_3 := mkB3 3
  let b3_4 := mkB3 4
  let b3Fn : Fin 5 → FPoly := fun j ↦
    match j with | 0 => b3_0 | 1 => b3_1 | 2 => b3_2 | 3 => b3_3 | 4 => b3_4
  let z3Fast (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then [] else b3Fn (missBitFast w)
  let mkQ3 (i : Fin 5) : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradU rU v
      if gv.isEmpty then none
      else
        let zv := z3Fast (insertBitFast v i true)
        if fpolyEmpty zv then none else some (pmul (toF gv) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 i true
        let v := insertBitFast p.2 i true
        let c1 := zt u
        let c2 := zt v
        let term1 := if c1.isEmpty then [] else pmul (toF c1) (z2Fast t2 v)
        let term2 := if c2.isEmpty then [] else pmul (toF c2) (z2Fast t2 u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
    padd linPart quadPart
  padd (mkQ3 face) (pscale (-1, []) (mkQ3 0))

/-- Hoisted polarized cubic third-jet monomial for univariate `rU : Fin 4 → UPoly`. -/
def fastUThirdJetMonom (tIdx : ℕ) (rU : Fin 4 → UPoly) (hSym : Fin 120 → FPoly) (face : Fin 5)
    (a b c : Fin 26) : FPoly :=
  let eval := fastUEvalΔ3 tIdx rU hSym face
  if a = b ∧ b = c then
    eval (basisFast a)
  else if a = b then
    padd (padd (eval (fun x ↦ basisFast c x + basisFast a x))
               (eval (fun x ↦ basisFast c x - basisFast a x)))
         (pscale (-2, []) (eval (basisFast c)))
  else if a = c then
    padd (padd (eval (fun x ↦ basisFast b x + basisFast a x))
               (eval (fun x ↦ basisFast b x - basisFast a x)))
         (pscale (-2, []) (eval (basisFast b)))
  else if b = c then
    padd (padd (eval (fun x ↦ basisFast a x + basisFast b x))
               (eval (fun x ↦ basisFast a x - basisFast b x)))
         (pscale (-2, []) (eval (basisFast a)))
  else
    psum 16
      [ eval (fun x ↦ basisFast a x + basisFast b x + basisFast c x),
        pscale (-1, []) (eval (fun x ↦ basisFast a x + basisFast b x)),
        pscale (-1, []) (eval (fun x ↦ basisFast a x + basisFast c x)),
        pscale (-1, []) (eval (fun x ↦ basisFast b x + basisFast c x)),
        eval (basisFast a),
        eval (basisFast b),
        eval (basisFast c) ]

theorem eval_fastUEvalΔ3 {K : Type*} [CommRing K]
    (tIdx : ℕ) (rU : Fin 4 → UPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (fastUEvalΔ3 tIdx rU hSym face e) c =
      Q3 (fun i ↦ uEval (c tIdx) (rU i)) (fun k ↦ FPoly.eval (hSym k) c) (fun x ↦ (e x : K)) face -
      Q3 (fun i ↦ uEval (c tIdx) (rU i)) (fun k ↦ FPoly.eval (hSym k) c) (fun x ↦ (e x : K)) 0 := by
  set t : K := c tIdx
  set r : Fin 4 → K := fun i ↦ uEval t (rU i)
  set h : Fin 120 → K := fun k ↦ FPoly.eval (hSym k) c
  set eK : Fin 26 → K := fun x ↦ (e x : K)
  set l1Fn : Fin 5 → UPoly := fun j ↦
    match j with
    | 0 => L1U rU e 0 | 1 => L1U rU e 1 | 2 => L1U rU e 2
    | 3 => L1U rU e 3 | 4 => L1U rU e 4
  have hl1 : ∀ j : Fin 5, uEval t (l1Fn j) = L1 r eK j := fun j ↦ by
    fin_cases j <;> exact uEval_L1U rU t e _
  have hz1 : ∀ (t1 : UPoly) (w : Fin 32), uEval t (z1UFast e l1Fn t1 w) = z1Val r eK (uEval t t1) w := by
    intro t1 w; unfold z1UFast z1Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some x =>
      dsimp only
      split_ifs with hz
      · simp [eK, eq_zero_of_izero hz]
      · simp [uEval, eK]
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hl1]
  set t1 : UPoly := uNeg <| uListSum <| fin15List.map fun v ↦
    let gv := segreGradU rU v
    if gv.isEmpty then [] else uMul gv (z1UFast e l1Fn [] (insertBitFast v 0 true))
  have ht1 : uEval t t1 = T1 r eK 0 := by
    unfold t1 T1
    rw [uEval_uNeg, uEval_uListSum, List.map_map, sum_fin15List]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hgv
    · rw [← uEval_segreGradU rU t v, uEval_eq_zero_of_isEmpty t hgv, zero_mul]; rfl
    · rw [uEval_uMul, uEval_segreGradU, insertBitFast_eq, hz1]; rfl
  let mkB2 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z1UFast e l1Fn [] (insertBitFast p.1 j false)
        if a1.isEmpty then none
        else
          let a2 := z1UFast e l1Fn [] (insertBitFast p.2 j false)
          if a2.isEmpty then none else some (pmul (uPolyToFPoly tIdx (uMul a1 a2)) hk)
  have hmkB2 (j : Fin 5) : FPoly.eval (mkB2 j) c = B2 r h eK j := by
    unfold mkB2 B2
    rw [eval_pscale, eval_psum_filterMap c 64 _ _ (fun k ↦
      h k * z1Val r eK 0 (insertBit (pairOf k).1 j false) *
            z1Val r eK 0 (insertBit (pairOf k).2 j false))]
    · rw [sum_fin120List]; simp
    · intro k _
      dsimp only
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false, pairOfFast_eq, insertBitFast_eq]
        by_cases ha1 : (z1UFast e l1Fn [] (insertBit (pairOf k).1 j false)).isEmpty = true
        · simp only [ha1, ite_true]
          have h0 : z1Val r eK 0 (insertBit (pairOf k).1 j false) = 0 := by
            have := hz1 [] (insertBit (pairOf k).1 j false)
            rw [uEval_eq_zero_of_isEmpty t ha1, uEval_nil] at this; exact this.symm
          rw [h0, mul_zero, zero_mul]
        · simp only [ha1, Bool.false_eq_true, ite_false]
          by_cases ha2 : (z1UFast e l1Fn [] (insertBit (pairOf k).2 j false)).isEmpty = true
          · simp only [ha2, ite_true]
            have h0 : z1Val r eK 0 (insertBit (pairOf k).2 j false) = 0 := by
              have := hz1 [] (insertBit (pairOf k).2 j false)
              rw [uEval_eq_zero_of_isEmpty t ha2, uEval_nil] at this; exact this.symm
            rw [h0, mul_zero]
          · simp only [ha2, Bool.false_eq_true, ite_false, eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * h k = _
            rw [uEval_uMul, hz1, hz1, uEval_nil]; ring
  set b2Fn : Fin 5 → FPoly := fun j ↦
    match j with
    | 0 => mkB2 0 | 1 => mkB2 1 | 2 => mkB2 2 | 3 => mkB2 3 | 4 => mkB2 4
  have hb2 : ∀ j : Fin 5, FPoly.eval (b2Fn j) c = B2 r h eK j := fun j ↦ by
    fin_cases j <;> exact hmkB2 _
  let z2Fast (t2p : FPoly) (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then t2p else b2Fn (missBitFast w)
  have hz2 : ∀ (t2p : FPoly) (w : Fin 32),
      FPoly.eval (z2Fast t2p w) c = z2Val r h eK (FPoly.eval t2p c) w := by
    intro t2p w; unfold z2Fast z2Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some _ => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hb2]
  let t2 : FPoly :=
    let linPart := pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
      let gv := segreGradU rU v
      if gv.isEmpty then none
      else
        let zv := z2Fast [] (insertBitFast v 0 true)
        if fpolyEmpty zv then none else some (pmul (uPolyToFPoly tIdx gv) zv)
    let quadPart := pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let a1 := z1UFast e l1Fn t1 (insertBitFast p.1 0 true)
        if a1.isEmpty then none
        else
          let a2 := z1UFast e l1Fn t1 (insertBitFast p.2 0 true)
          if a2.isEmpty then none else some (pmul (uPolyToFPoly tIdx (uMul a1 a2)) hk)
    padd linPart quadPart
  have ht2 : FPoly.eval t2 c = Q2 r h eK 0 := by
    unfold t2 Q2
    rw [eval_padd, eval_pscale, eval_pscale,
      eval_psum_filterMap c 32 _ _ (fun v ↦ segreGrad r v * z2Val r h eK 0 (insertBit v 0 true)),
      eval_psum_filterMap c 64 _ _ (fun k ↦
        h k * z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 0 true) *
              z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 0 true))]
    · rw [sum_fin15List, sum_fin120List]; simp [sub_eq_add_neg]
    · intro k _
      dsimp only
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false, pairOfFast_eq, insertBitFast_eq]
        by_cases ha1 : (z1UFast e l1Fn t1 (insertBit (pairOf k).1 0 true)).isEmpty = true
        · simp only [ha1, ite_true]
          have h0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 0 true) = 0 := by
            have := hz1 t1 (insertBit (pairOf k).1 0 true)
            rw [uEval_eq_zero_of_isEmpty t ha1, ht1] at this; exact this.symm
          rw [h0, mul_zero, zero_mul]
        · simp only [ha1, Bool.false_eq_true, ite_false]
          by_cases ha2 : (z1UFast e l1Fn t1 (insertBit (pairOf k).2 0 true)).isEmpty = true
          · simp only [ha2, ite_true]
            have h0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 0 true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).2 0 true)
              rw [uEval_eq_zero_of_isEmpty t ha2, ht1] at this; exact this.symm
            rw [h0, mul_zero]
          · simp only [ha2, Bool.false_eq_true, ite_false, eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * h k = _
            rw [uEval_uMul, hz1, hz1, ht1]; ring
    · intro v _
      dsimp only
      rw [insertBitFast_eq]
      by_cases hgv : (segreGradU rU v).isEmpty = true
      · simp only [hgv, ite_true]
        rw [← uEval_segreGradU rU t v, uEval_eq_zero_of_isEmpty t hgv, zero_mul]
      · by_cases hzv : fpolyEmpty (z2Fast [] (insertBit v 0 true)) = true
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, ite_true]
          have hz0 : z2Val r h eK 0 (insertBit v 0 true) = 0 := by
            have := hz2 [] (insertBit v 0 true)
            rw [eval_eq_zero_of_fpolyEmpty hzv c, FPoly.eval_nil] at this
            exact this.symm
          rw [hz0, mul_zero]
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, eval_pmul, eval_uPolyToFPoly,
            uEval_segreGradU, hz2, FPoly.eval_nil]; rfl
  let mkB3 (j : Fin 5) : FPoly :=
    pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
      let hk := hSym k
      if fpolyEmpty hk then none
      else
        let p := pairOfFast k
        let u := insertBitFast p.1 j false
        let v := insertBitFast p.2 j false
        let c1 := z1UFast e l1Fn [] u
        let c2 := z1UFast e l1Fn [] v
        let term1 := if c1.isEmpty then [] else pmul (uPolyToFPoly tIdx c1) (z2Fast [] v)
        let term2 := if c2.isEmpty then [] else pmul (uPolyToFPoly tIdx c2) (z2Fast [] u)
        let s := padd term1 term2
        if fpolyEmpty s then none else some (pmul hk s)
  have hmkB3 (j : Fin 5) : FPoly.eval (mkB3 j) c = B3 r h eK j := by
    unfold mkB3 B3
    rw [eval_pscale, eval_psum_filterMap c 64 _ _ (fun k ↦
      h k * (z1Val r eK 0 (insertBit (pairOf k).1 j false) * z2Val r h eK 0 (insertBit (pairOf k).2 j false) +
             z2Val r h eK 0 (insertBit (pairOf k).1 j false) * z1Val r eK 0 (insertBit (pairOf k).2 j false)))]
    · rw [sum_fin120List]; simp
    · intro k _
      dsimp only
      rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq]
      have hs_eval : FPoly.eval (padd
          (if (z1UFast e l1Fn [] (insertBit (pairOf k).1 j false)).isEmpty then []
           else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn [] (insertBit (pairOf k).1 j false)))
             (z2Fast [] (insertBit (pairOf k).2 j false)))
          (if (z1UFast e l1Fn [] (insertBit (pairOf k).2 j false)).isEmpty then []
           else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn [] (insertBit (pairOf k).2 j false)))
             (z2Fast [] (insertBit (pairOf k).1 j false)))) c =
        z1Val r eK 0 (insertBit (pairOf k).1 j false) * z2Val r h eK 0 (insertBit (pairOf k).2 j false) +
        z2Val r h eK 0 (insertBit (pairOf k).1 j false) * z1Val r eK 0 (insertBit (pairOf k).2 j false) := by
        rw [eval_padd]
        congr 1
        · split_ifs with h1
          · have hz0 : z1Val r eK 0 (insertBit (pairOf k).1 j false) = 0 := by
              have := hz1 [] (insertBit (pairOf k).1 j false)
              rw [uEval_eq_zero_of_isEmpty t h1, uEval_nil] at this
              exact this.symm
            rw [hz0, zero_mul]; rfl
          · rw [eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * _ = _
            rw [hz1, hz2]; rfl
        · split_ifs with h2
          · have hz0 : z1Val r eK 0 (insertBit (pairOf k).2 j false) = 0 := by
              have := hz1 [] (insertBit (pairOf k).2 j false)
              rw [uEval_eq_zero_of_isEmpty t h2, uEval_nil] at this
              exact this.symm
            rw [hz0, mul_zero]; rfl
          · rw [eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * _ = _
            rw [hz1, hz2, uEval_nil, FPoly.eval_nil]; ring
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false]
        by_cases hs : fpolyEmpty (padd
            (if (z1UFast e l1Fn [] (insertBit (pairOf k).1 j false)).isEmpty then []
             else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn [] (insertBit (pairOf k).1 j false)))
               (z2Fast [] (insertBit (pairOf k).2 j false)))
            (if (z1UFast e l1Fn [] (insertBit (pairOf k).2 j false)).isEmpty then []
             else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn [] (insertBit (pairOf k).2 j false)))
               (z2Fast [] (insertBit (pairOf k).1 j false)))) = true
        · simp only [hs, ite_true]
          rw [← hs_eval, eval_eq_zero_of_fpolyEmpty hs c, mul_zero]
        · simp only [hs, Bool.false_eq_true, ite_false, eval_pmul, hs_eval, h]
  set b3Fn : Fin 5 → FPoly := fun j ↦
    match j with
    | 0 => mkB3 0 | 1 => mkB3 1 | 2 => mkB3 2 | 3 => mkB3 3 | 4 => mkB3 4
  have hb3 : ∀ j : Fin 5, FPoly.eval (b3Fn j) c = B3 r h eK j := fun j ↦ by
    fin_cases j <;> exact hmkB3 _
  let z3Fast (w : Fin 32) : FPoly :=
    match initIdxFast w with
    | some _ => []
    | none => if Nat.beq w.val 31 then [] else b3Fn (missBitFast w)
  have hz3 : ∀ w : Fin 32, FPoly.eval (z3Fast w) c = z3Val r h eK 0 w := by
    intro w; unfold z3Fast z3Val
    rw [initIdxFast_eq]
    cases ho : initIdxOpt w with
    | some _ => rfl
    | none =>
      by_cases hw : w = 31
      · subst hw; simp
      · have hne : Nat.beq w.val 31 = false := by
          cases hb : Nat.beq w.val 31 with
          | false => rfl
          | true => exact absurd ((nat_beq_31_iff w).mp hb) hw
        simp only [hw, ite_false, hne, Bool.false_eq_true, missBitFast_eq w hw ho, hb3]
  have hmkQ3 (i : Fin 5) :
      FPoly.eval (padd
        (pscale (-1, []) <| psum 32 <| fin15List.filterMap fun v ↦
          let gv := segreGradU rU v
          if gv.isEmpty then none
          else
            let zv := z3Fast (insertBitFast v i true)
            if fpolyEmpty zv then none else some (pmul (uPolyToFPoly tIdx gv) zv))
        (pscale (-1, []) <| psum 64 <| fin120List.filterMap fun k ↦
          let hk := hSym k
          if fpolyEmpty hk then none
          else
            let p := pairOfFast k
            let u := insertBitFast p.1 i true
            let v := insertBitFast p.2 i true
            let c1 := z1UFast e l1Fn t1 u
            let c2 := z1UFast e l1Fn t1 v
            let term1 := if c1.isEmpty then [] else pmul (uPolyToFPoly tIdx c1) (z2Fast t2 v)
            let term2 := if c2.isEmpty then [] else pmul (uPolyToFPoly tIdx c2) (z2Fast t2 u)
            let s := padd term1 term2
            if fpolyEmpty s then none else some (pmul hk s))) c =
      Q3 r h eK i := by
    unfold Q3
    rw [eval_padd, eval_pscale, eval_pscale,
      eval_psum_filterMap c 32 _ _ (fun v ↦ segreGrad r v * z3Val r h eK 0 (insertBit v i true)),
      eval_psum_filterMap c 64 _ _ (fun k ↦
        h k * (z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
               z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).2 i true) +
               z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).1 i true) *
               z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)))]
    · rw [sum_fin15List, sum_fin120List]; simp [sub_eq_add_neg]
    · intro k _
      dsimp only
      rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq]
      have hs_eval : FPoly.eval (padd
          (if (z1UFast e l1Fn t1 (insertBit (pairOf k).1 i true)).isEmpty then []
           else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn t1 (insertBit (pairOf k).1 i true)))
             (z2Fast t2 (insertBit (pairOf k).2 i true)))
          (if (z1UFast e l1Fn t1 (insertBit (pairOf k).2 i true)).isEmpty then []
           else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn t1 (insertBit (pairOf k).2 i true)))
             (z2Fast t2 (insertBit (pairOf k).1 i true)))) c =
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).2 i true) +
        z2Val r h eK (Q2 r h eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
        rw [eval_padd]
        congr 1
        · split_ifs with h1
          · have hz0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).1 i true)
              rw [uEval_eq_zero_of_isEmpty t h1, ht1] at this
              exact this.symm
            rw [hz0, zero_mul]; rfl
          · rw [eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * _ = _
            rw [hz1, hz2, ht1, ht2]
        · split_ifs with h2
          · have hz0 : z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) = 0 := by
              have := hz1 t1 (insertBit (pairOf k).2 i true)
              rw [uEval_eq_zero_of_isEmpty t h2, ht1] at this
              exact this.symm
            rw [hz0, mul_zero]; rfl
          · rw [eval_pmul, eval_uPolyToFPoly]
            change uEval t _ * _ = _
            rw [hz1, hz2, ht1, ht2]; ring
      by_cases he : fpolyEmpty (hSym k) = true
      · simp only [he, ite_true, h, eval_eq_zero_of_fpolyEmpty he c, zero_mul]
      · simp only [he, Bool.false_eq_true, ite_false]
        by_cases hs : fpolyEmpty (padd
            (if (z1UFast e l1Fn t1 (insertBit (pairOf k).1 i true)).isEmpty then []
             else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn t1 (insertBit (pairOf k).1 i true)))
               (z2Fast t2 (insertBit (pairOf k).2 i true)))
            (if (z1UFast e l1Fn t1 (insertBit (pairOf k).2 i true)).isEmpty then []
             else pmul (uPolyToFPoly tIdx (z1UFast e l1Fn t1 (insertBit (pairOf k).2 i true)))
               (z2Fast t2 (insertBit (pairOf k).1 i true)))) = true
        · simp only [hs, ite_true]
          rw [← hs_eval, eval_eq_zero_of_fpolyEmpty hs c, mul_zero]
        · simp only [hs, Bool.false_eq_true, ite_false, eval_pmul, hs_eval, h]
    · intro v _
      dsimp only
      rw [insertBitFast_eq]
      by_cases hgv : (segreGradU rU v).isEmpty = true
      · simp only [hgv, ite_true]
        rw [← uEval_segreGradU rU t v, uEval_eq_zero_of_isEmpty t hgv, zero_mul]
      · by_cases hzv : fpolyEmpty (z3Fast (insertBit v i true)) = true
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, ite_true]
          have hz0 : z3Val r h eK 0 (insertBit v i true) = 0 := by
            have := hz3 (insertBit v i true)
            rw [eval_eq_zero_of_fpolyEmpty hzv c] at this
            exact this.symm
          rw [hz0, mul_zero]
        · simp only [hgv, Bool.false_eq_true, ite_false, hzv, eval_pmul, eval_uPolyToFPoly,
            uEval_segreGradU, hz3]; rfl
  change FPoly.eval (padd _ (pscale (-1, []) _)) c = _
  rw [eval_padd, eval_pscale, hmkQ3 face, hmkQ3 0]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  ring

theorem fastUThirdJetMonom_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (tIdx : ℕ) (rU : Fin 4 → UPoly) (c : ℕ → K)
    (hr : ∀ i, uEval (c tIdx) (rU i) = r i)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hSym : Fin 120 → FPoly) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (a b c' : Fin 26) :
    FPoly.eval (fastUThirdJetMonom tIdx rU hSym face a b c') c = 0 := by
  have hrf : (fun i ↦ uEval (c tIdx) (rU i)) = r := funext hr
  have hhf : (fun k ↦ FPoly.eval (hSym k) c) = h := funext hh
  have hz (e : Fin 26 → ℤ) : FPoly.eval (fastUEvalΔ3 tIdx rU hSym face e) c = 0 := by
    rw [eval_fastUEvalΔ3, hrf, hhf]
    exact thirdJet_eq_zero hc face _
  unfold fastUThirdJetMonom
  split_ifs
  · exact hz _
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_psum, eval_pscale, hz]

/-! ## 8. Master Univariate Line Checker & Theorem (`line_point_false`) -/

/-- Pure-kernel checker for second-jet guarded kernel, bottom-row control, and factorization. -/
def checkLineLinear (rU : Fin 4 → UPoly)
    (probes : List (Fin 5 × Fin 26 × Fin 26))
    (free : List (Fin 120))
    (hUCoeffs : List URow)
    (certRows : List (ℤ × ℕ × ℕ × ℕ × List (ℕ × UPoly)))
    (killVars : List ℕ) : Bool :=
  let M := probes.map fun p ↦ fastUPolyQ2Row rU p.1 p.2.1 p.2.2
  let okKernel := fin120List.all fun k ↦
    let entry := certRows.getD k.val (0, 0, 0, 0, [])
    let dk := entry.1
    let ea := entry.2.1
    let eb := entry.2.2.1
    let ec := entry.2.2.2.1
    let ws := entry.2.2.2.2
    let hk := hUCoeffs.getD k.val []
    (!izero dk) &&
      uRowBeq (uRowComb M ws)
        (uRowScale (uGuard dk ea eb ec) (uRowSub [(k.val, [1, 1])] (expandFreeU free hk)))
  let okBottom := fin120List.all fun k ↦
    if Nat.beq (pairOfFast k).1.val 0 then
      let gv := uMul [1, 1] (segreGradU rU (pairOfFast k).2)
      uRowBeq (hUCoeffs.getD k.val []) (if gv.isEmpty then [] else [(0, gv)])
    else true
  let aU (v : Fin 16) : URow :=
    if (segreGradU rU v).isEmpty then
      if Nat.beq v.val 15 then [] else hUCoeffs.getD (pairIdx15Fast v).val []
    else []
  let okFactor := fin120List.all fun k ↦
    let u := (pairOfFast k).1
    let v := (pairOfFast k).2
    let lhs := uRowDropVars killVars (hUCoeffs.getD k.val [])
    let rhs := uRowDropVars killVars
      (uRowAdd (uRowScale (segreGradU rU v) (aU u))
               (uRowScale (segreGradU rU u) (aU v)))
    uRowBeq lhs rhs
  okKernel && okBottom && okFactor

/-- Pure-kernel checker for the third-jet monomial identities `thirdJetMonom = uGuard * u_0 * u_j`. -/
def checkLineThird (tIdx : ℕ) (rU : Fin 4 → UPoly)
    (hUCoeffs : List URow)
    (thirdSteps : List (Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let hSym : Fin 120 → FPoly := fun k ↦ uRowToFPoly tIdx (hUCoeffs.getD k.val [])
  thirdSteps.all fun st ↦
    let face := st.1
    let a := st.2.1
    let b := st.2.2.1
    let c' := st.2.2.2.1
    let D := st.2.2.2.2.1
    let ea := st.2.2.2.2.2.1
    let eb := st.2.2.2.2.2.2.1
    let ec := st.2.2.2.2.2.2.2.1
    let varIdx := st.2.2.2.2.2.2.2.2
    (!izero D) && (0 < varIdx) && (varIdx < tIdx) &&
      pbeq (fastUThirdJetMonom tIdx rU hSym face a b c')
           (pmul (uPolyToFPoly tIdx (uGuard D ea eb ec)) [(1, [(0, 1), (varIdx, 1)])])

/-- **Master Exceptional-Line Exclusion Theorem** (`t ≠ 0`, `t ≠ 1`, `t ≠ -1`). -/
theorem line_point_false {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (tIdx : ℕ) (rU : Fin 4 → UPoly) (t : K)
    (hzero : ∃ i : Fin 4, rU i = [])
    (hr : ∀ i : Fin 4, uEval t (rU i) = r i)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (probes : List (Fin 5 × Fin 26 × Fin 26))
    (free : List (Fin 120))
    (hUCoeffs : List URow)
    (certRows : List (ℤ × ℕ × ℕ × ℕ × List (ℕ × UPoly)))
    (thirdSteps : List (Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ × ℕ × ℕ × ℕ × ℕ))
    (hlin : checkLineLinear rU probes free hUCoeffs certRows
      (thirdSteps.map fun st ↦ st.2.2.2.2.2.2.2.2) = true)
    (hthird : checkLineThird tIdx rU hUCoeffs thirdSteps = true)
    (hidx_lt : ∀ k : Fin 120, ∀ p ∈ hUCoeffs.getD k.val [], p.1 < tIdx) :
    False := by
  have hrf : (fun i ↦ uEval t (rU i)) = r := funext hr
  have hgU : ∀ v : Fin 16, uEval t (segreGradU rU v) = segreGrad r v := by
    intro v; rw [uEval_segreGradU, hrf]
  have hrZero : ∃ i : Fin 4, r i = 0 := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨i, by rw [← hr i, hi]; rfl⟩
  have hmem120 : ∀ k : Fin 120, k ∈ fin120List := fun k ↦ by
    rw [fin120List_eq]; exact List.mem_finRange k
  have htm1' : t + 1 ≠ 0 := by
    intro h0; apply htm1; linear_combination h0
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hguard_ne : ∀ (D : ℤ) (ea eb ec : ℕ), D ≠ 0 → uEval t (uGuard D ea eb ec) ≠ 0 := by
    intro D ea eb ec hD
    rw [uEval_uGuard]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hD) (pow_ne_zero ea ht0))
      (pow_ne_zero eb ht1')) (pow_ne_zero ec htm1')
  unfold checkLineLinear at hlin
  dsimp only at hlin
  simp only [Bool.and_eq_true, List.all_eq_true] at hlin
  obtain ⟨⟨hokKernel, hokBottom⟩, hokFactor⟩ := hlin
  set M : List URow := probes.map fun p ↦ fastUPolyQ2Row rU p.1 p.2.1 p.2.2
  have hM : ∀ row ∈ M, evalURow t (extH h) row = 0 := by
    intro row hrow
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hrow
    exact evalURow_fastUPolyQ2Row_eq_zero rU t hr hc p.1 p.2.1 p.2.2
  set u : ℕ → K := fun j ↦ (t + 1)⁻¹ * h (free.getD j 0)
  have hfree_eq : ∀ j : ℕ, h (free.getD j 0) = (t + 1) * u j := by
    intro j; simp [u, mul_inv_cancel_left₀ htm1']
  have hh_eq : ∀ k : Fin 120, h k = evalURow t u (hUCoeffs.getD k.val []) := by
    intro k
    have hk := hokKernel k (hmem120 k)
    simp only [Bool.not_eq_true'] at hk
    obtain ⟨hdn, hbeq⟩ := hk
    set entry := certRows.getD k.val (0, 0, 0, 0, [])
    have hcomb0 : evalURow t (extH h) (uRowComb M entry.2.2.2.2) = 0 :=
      evalURow_comb_eq_zero hM entry.2.2.2.2
    have htar0 : evalURow t (extH h)
        (uRowScale (uGuard entry.1 entry.2.1 entry.2.2.1 entry.2.2.2.1)
          (uRowSub [(k.val, [1, 1])] (expandFreeU free (hUCoeffs.getD k.val [])))) = 0 := by
      rw [← evalURow_of_beq hbeq t (extH h), hcomb0]
    rw [evalURow_scale, evalURow_sub, evalURow_expandFreeU] at htar0
    have hdk_ne : entry.1 ≠ 0 := by
      intro h0; simp [h0, izero] at hdn
    have hsub0 : evalURow t (extH h) [(k.val, [1, 1])] -
        evalURow t (fun j ↦ h (free.getD j 0)) (hUCoeffs.getD k.val []) = 0 :=
      (mul_eq_zero.mp htar0).resolve_left (hguard_ne _ _ _ _ hdk_ne)
    have hscale_u : ∀ row : URow,
        evalURow t (fun j ↦ h (free.getD j 0)) row = (t + 1) * evalURow t u row := by
      intro row
      induction row with
      | nil => simp
      | cons p rest ih =>
        rcases p with ⟨j, q⟩
        simp only [evalURow_cons, hfree_eq j, ih]; ring
    rw [hscale_u] at hsub0
    have h11 : uEval t [1, 1] = t + 1 := by simp [uEval]; ring
    simp only [evalURow_cons, evalURow_nil, h11, add_zero, extH, k.isLt, dite_true] at hsub0
    have hfac : (t + 1) * (h k - evalURow t u (hUCoeffs.getD k.val [])) = 0 := by
      linear_combination hsub0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left htm1')
  -- Bottom-row full-support exclusion gives `u 0 ≠ 0`
  have hu0 : u 0 ≠ 0 := by
    intro hu0_eq
    have hg0 : segreGrad r 0 = 0 := by
      obtain ⟨i, hi⟩ := hrZero
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [vtx_bot, hi])
    have hh0 : ∀ k : Fin 120, (pairOf k).1 = 0 → h k = 0 := by
      intro k hk0
      have hb := hokBottom k (hmem120 k)
      rw [pairOfFast_eq] at hb
      have hbeq0 : Nat.beq (pairOf k).1.val 0 = true := by simp [hk0]
      simp only [hbeq0, ite_true] at hb
      rw [hh_eq k, evalURow_of_beq hb t u]
      split_ifs
      · rfl
      · simp [hu0_eq]
    exact not_fullSupport_of_zero_bottom hg0 hh0 hsupp
  -- Parameter vector `c` combining `u` (at `< tIdx`) and `t` (at `tIdx`)
  let c : ℕ → K := fun j ↦ if j = tIdx then t else u j
  have hc_t : c tIdx = t := by simp [c]
  have hc_u : ∀ j, j < tIdx → c j = u j := fun j hj ↦ by simp [c, ne_of_lt hj]
  have hkill : ∀ j ∈ thirdSteps.map (fun st ↦ st.2.2.2.2.2.2.2.2), u j = 0 := by
    unfold checkLineThird at hthird
    simp only [List.all_eq_true] at hthird
    intro j hj
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hj
    have hok := hthird st hst
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hDn, hpos⟩, hlt⟩, hbeq⟩ := hok
    set hSym : Fin 120 → FPoly := fun k ↦ uRowToFPoly tIdx (hUCoeffs.getD k.val [])
    have hhSym : ∀ k : Fin 120, FPoly.eval (hSym k) c = h k := by
      intro k
      rw [eval_uRowToFPoly, hc_t, hh_eq k]
      have hcongr : ∀ row : URow, (∀ p ∈ row, p.1 < tIdx) → evalURow t c row = evalURow t u row := by
        intro row hrow
        induction row with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨j, q⟩
          simp only [evalURow_cons, hc_u j (hrow (j, q) (by simp)),
            ih (fun p' hp' ↦ hrow p' (by simp [hp']))]
      exact hcongr _ (hidx_lt k)
    have hr_c : ∀ i : Fin 4, uEval (c tIdx) (rU i) = r i := fun i ↦ by rw [hc_t]; exact hr i
    have hmon0 := fastUThirdJetMonom_eq_zero tIdx rU c hr_c hc hSym hhSym
      st.1 st.2.1 st.2.2.1 st.2.2.2.1
    rw [eq_of_pbeq hbeq, eval_pmul, eval_uPolyToFPoly, hc_t] at hmon0
    have hmon_val : FPoly.eval [(1, [(0, 1), (st.2.2.2.2.2.2.2.2, 1)])] c =
        c 0 * c st.2.2.2.2.2.2.2.2 := by
      simp only [FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
        Int.cast_one, pow_one, mul_one, one_mul, add_zero]
    rw [hmon_val] at hmon0
    have hD_ne : st.2.2.2.2.1 ≠ 0 := by
      intro h0; simp [h0, izero] at hDn
    have h0_lt : 0 < tIdx := lt_trans hpos hlt
    rw [hc_u 0 h0_lt, hc_u _ hlt] at hmon0
    have hu_prod : u 0 * u st.2.2.2.2.2.2.2.2 = 0 :=
      (mul_eq_zero.mp hmon0).resolve_left (hguard_ne _ _ _ _ hD_ne)
    exact (mul_eq_zero.mp hu_prod).resolve_left hu0
  -- Factorization into `L * (1 + A)`
  let aU (v : Fin 16) : URow :=
    if (segreGradU rU v).isEmpty then
      if Nat.beq v.val 15 then [] else hUCoeffs.getD (pairIdx15Fast v).val []
    else []
  let aK : Fin 16 → K := fun v ↦ evalURow t u (aU v)
  have ha_supp : ∀ v : Fin 16, segreGrad r v ≠ 0 → aK v = 0 := by
    intro v hgv
    have hnz : (segreGradU rU v).isEmpty = false := by
      cases he : (segreGradU rU v).isEmpty with
      | false => rfl
      | true =>
        exfalso; apply hgv
        rw [← hgU v]; exact uEval_eq_zero_of_isEmpty t he
    simp only [aK, aU, hnz, Bool.false_eq_true, ite_false, evalURow_nil]
  have hh_fac : ∀ k : Fin 120,
      h k = aK (pairOf k).1 * segreGrad r (pairOf k).2 +
            aK (pairOf k).2 * segreGrad r (pairOf k).1 := by
    intro k
    have hfk := hokFactor k (hmem120 k)
    rw [pairOfFast_eq] at hfk
    have heq := evalURow_of_beq hfk t u
    rw [evalURow_dropVars hkill, evalURow_dropVars hkill, ← hh_eq k,
      evalURow_add, evalURow_scale, evalURow_scale, hgU, hgU] at heq
    change h k = segreGrad r (pairOf k).2 * aK (pairOf k).1 +
                 segreGrad r (pairOf k).1 * aK (pairOf k).2 at heq
    rw [heq]; ring
  exact not_irreducible_and_fullSupport_of_factor hrZero aK ha_supp hh_fac ⟨hirr, hsupp⟩

end IntegrableSystems.BHCC.QuadricCert.ZeroExceptions
