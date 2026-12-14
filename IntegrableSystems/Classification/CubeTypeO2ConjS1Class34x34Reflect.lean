module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Abel

/-!
# Sparse delta-encoded integer reflection for `Class34x34`

Provides a kernel-checked linear-combination reflection engine (zero `native_decide`,
standard axioms only) over any ring `K`: given a matrix stored as delta-encoded integer
columns `cols`, if every extracted row evaluates to `0` at monomial vector `M : Nat → K`
and `checkCols ws cols ts = true` (proved by `rfl`), then `evalTargets M ts 0 = 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.Class34x34

def dropN : Nat → List Int → List Int
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropN n xs

def dotDelta : List Int → List (Nat × Int) → Int → Int
  | _, [], acc => acc
  | w, (d, v) :: rest, acc =>
    match dropN d w with
    | [] => acc
    | wi :: w' => dotDelta w' rest (acc + wi * v)

def headVal : List (Nat × Int) → Int
  | (0, v) :: _ => v
  | _ => 0

def tailCol : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (0, _) :: rest => rest
  | (d + 1, v) :: rest => (d, v) :: rest

def headRow : List (List (Nat × Int)) → Nat → List (Nat × Int)
  | [], _ => []
  | c :: cs, j =>
    match headVal c with
    | Int.ofNat 0 => headRow cs (j + 1)
    | v => (j, v) :: headRow cs (j + 1)

def tailCols : List (List (Nat × Int)) → List (List (Nat × Int))
  | [] => []
  | c :: cs => tailCol c :: tailCols cs

def extractRows : Nat → List (List (Nat × Int)) → List (List (Nat × Int))
  | 0, _ => []
  | n + 1, cols => headRow cols 0 :: extractRows n (tailCols cols)

def evalRow {K : Type*} [Ring K] (M : Nat → K) : List (Nat × Int) → K
  | [] => 0
  | (j, c) :: rest => (c : K) * M j + evalRow M rest

def sumCols {K : Type*} [Ring K] (w : List Int) (M : Nat → K) : List (List (Nat × Int)) → Nat → K
  | [], _ => 0
  | c :: cs, j => (dotDelta w c 0 : K) * M j + sumCols w M cs (j + 1)

def checkCols (w : List Int) : List (List (Nat × Int)) → List Int → Bool
  | [], [] => true
  | c :: cs, t :: ts => (dotDelta w c 0 == t) && checkCols w cs ts
  | _, _ => false

def evalTargets {K : Type*} [Ring K] (M : Nat → K) : List Int → Nat → K
  | [], _ => 0
  | Int.ofNat 0 :: ts, j => evalTargets M ts (j + 1)
  | t :: ts, j => (t : K) * M j + evalTargets M ts (j + 1)

private theorem dropN_nil (d : Nat) : dropN d [] = [] := by
  cases d <;> rfl

private theorem dotDelta_nil (col : List (Nat × Int)) (acc : Int) :
    dotDelta [] col acc = acc := by
  cases col with
  | nil => rfl
  | cons p rest => cases p; simp [dotDelta, dropN_nil]

private theorem dotDelta_acc (col : List (Nat × Int)) (w : List Int) (acc : Int) :
    dotDelta w col acc = acc + dotDelta w col 0 := by
  induction col generalizing w acc with
  | nil => simp [dotDelta]
  | cons p rest ih =>
    rcases p with ⟨d, v⟩
    simp only [dotDelta]
    cases h : dropN d w with
    | nil => simp
    | cons wi w' =>
      dsimp only
      rw [ih w' (acc + wi * v), ih w' (0 + wi * v)]
      omega

private theorem dotDelta_cons (w0 : Int) (ws : List Int) (col : List (Nat × Int)) :
    dotDelta (w0 :: ws) col 0 = w0 * headVal col + dotDelta ws (tailCol col) 0 := by
  cases col with
  | nil => simp [dotDelta, headVal, tailCol]
  | cons p rest =>
    rcases p with ⟨d, v⟩
    cases d with
    | zero =>
      simp only [dotDelta, dropN, headVal, tailCol, Int.zero_add]
      exact dotDelta_acc rest ws (w0 * v)
    | succ d' =>
      simp only [dotDelta, dropN, headVal, tailCol, Int.mul_zero, Int.zero_add]

private theorem sumCols_nil {K : Type*} [Ring K] (M : Nat → K)
    (cols : List (List (Nat × Int))) (j : Nat) :
    sumCols [] M cols j = 0 := by
  induction cols generalizing j with
  | nil => rfl
  | cons c cs ih =>
    simp [sumCols, dotDelta_nil, ih]

private theorem sumCols_cons {K : Type*} [Ring K] (w0 : Int) (ws : List Int)
    (M : Nat → K) (cols : List (List (Nat × Int))) (j : Nat) :
    sumCols (w0 :: ws) M cols j =
      (w0 : K) * evalRow M (headRow cols j) + sumCols ws M (tailCols cols) j := by
  induction cols generalizing j with
  | nil => simp [sumCols, headRow, tailCols, evalRow]
  | cons c cs ih =>
    simp only [sumCols, tailCols, dotDelta_cons, Int.cast_add, Int.cast_mul, add_mul,
      ih (j + 1), headRow]
    cases hv : headVal c with
    | ofNat n =>
      cases n with
      | zero =>
        rw [show ((Int.ofNat 0 : Int) : K) = 0 from Int.cast_zero]
        simp only [mul_zero, zero_mul, zero_add]
        change _ = (w0 : K) * evalRow M (headRow cs (j + 1)) + _
        abel
      | succ k =>
        simp only [evalRow, mul_add, mul_assoc]
        abel
    | negSucc k =>
      simp only [evalRow, mul_add, mul_assoc]
      abel

theorem sumCols_eq_zero {K : Type*} [Ring K] (ws : List Int) (M : Nat → K)
    (cols : List (List (Nat × Int)))
    (h : ∀ r ∈ extractRows ws.length cols, evalRow M r = 0) :
    sumCols ws M cols 0 = 0 := by
  induction ws generalizing cols with
  | nil => exact sumCols_nil M cols 0
  | cons w0 ws ih =>
    rw [sumCols_cons]
    have h0 : evalRow M (headRow cols 0) = 0 := h _ (by simp [extractRows])
    have ht : ∀ r ∈ extractRows ws.length (tailCols cols), evalRow M r = 0 :=
      fun r hr ↦ h r (by simp [extractRows, hr])
    rw [h0, mul_zero, zero_add]
    exact ih (tailCols cols) ht

private theorem evalTargets_eq_sumCols {K : Type*} [Ring K] (w : List Int) (M : Nat → K)
    (cols : List (List (Nat × Int))) (ts : List Int) (j : Nat)
    (hc : checkCols w cols ts = true) :
    evalTargets M ts j = sumCols w M cols j := by
  induction cols generalizing ts j with
  | nil =>
    cases ts with
    | nil => rfl
    | cons _ _ => simp [checkCols] at hc
  | cons c cs ih =>
    cases ts with
    | nil => simp [checkCols] at hc
    | cons t ts' =>
      simp only [checkCols, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [sumCols, h1, ← ih ts' (j + 1) h2]
      cases t with
      | ofNat n =>
        cases n with
        | zero => simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add]; rfl
        | succ k => rfl
      | negSucc k => rfl

/-- **Master sparse-column reflection theorem**: if every extracted row vanishes at `M` and
`checkCols ws cols ts = true` (proved by `rfl`), then `evalTargets M ts 0 = 0`. -/
theorem target_eq_zero {K : Type*} [Ring K]
    (M : Nat → K) (cols : List (List (Nat × Int))) (ws ts : List Int)
    (hrows : ∀ r ∈ extractRows ws.length cols, evalRow M r = 0)
    (hcheck : checkCols ws cols ts = true) :
    evalTargets M ts 0 = 0 := by
  rw [evalTargets_eq_sumCols ws M cols ts 0 hcheck]
  exact sumCols_eq_zero ws M cols hrows

end IntegrableSystems.CubeType.O2ConjS1.Class34x34
