module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pure-kernel `ZMod 3` matrix rank reflection engine

Provides a 100% kernel-checked (zero `native_decide`, standard axioms only) engine for proving
that an `N × N` integer matrix `M` has full column rank over every characteristic-zero field `K`:

1. `injective_of_zmod3_inv`: if `M (mod 3)` has a right inverse `B` over `ZMod 3`, then `det M ≠ 0`
   in `ℤ`, hence `M` is injective over every `[Field K] [CharZero K]`.
2. Packed 14-bit-lane Four Russians (`TriTree` + `mulRowFour`) verifying `A * B ≡ I (mod 3)`
   for `N ≤ 2000` using GMP `Nat.add` with zero carry overflow.
3. Bit-sliced `ZMod 3` vector arithmetic (`bsAdd`, `bsNeg`) and bit-sliced evaluation of products
   of pair differences `∏ (a, b), (f b - f a) (mod 3)` across all `N` columns simultaneously.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine

open Matrix

private theorem testBit_false_of_lt {x k : Nat} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

/-! ## Part 1: Abstract `ZMod 3` injectivity transfer to `CharZero K` -/

/-- If an `N × N` integer matrix `M` has a right inverse `B` modulo `3`, then `M` is injective
on column vectors over every characteristic-zero field `K`. -/
theorem injective_of_zmod3_inv {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin N) (ZMod 3))
    (hinv : ∀ i j : Fin N, ∑ k : Fin N, (M i k : ZMod 3) * B k j = if i = j then 1 else 0)
    (c : Fin N → K) (hc : ∀ i : Fin N, ∑ k : Fin N, (M i k : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  have hmul : M.map (Int.cast : ℤ → ZMod 3) * B = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hinv i j
  have hdet_mul : (M.map (Int.cast : ℤ → ZMod 3)).det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet3 : (M.map (Int.cast : ℤ → ZMod 3)).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdetZ : M.det ≠ 0 := by
    intro h0
    apply hdet3
    have hmap : (M.map (Int.cast : ℤ → ZMod 3)).det = (M.det : ZMod 3) :=
      (RingHom.map_det (Int.castRingHom (ZMod 3)) M).symm
    rw [hmap, h0, Int.cast_zero]
  have hdetK : (M.map (Int.cast : ℤ → K)).det ≠ 0 := by
    have hmap : (M.map (Int.cast : ℤ → K)).det = (M.det : K) :=
      (RingHom.map_det (Int.castRingHom K) M).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdetZ
  have hMV : M.map (Int.cast : ℤ → K) *ᵥ c = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using hc i
  have hunit : IsUnit (M.map (Int.cast : ℤ → K)).det := isUnit_iff_ne_zero.mpr hdetK
  have hres := congrArg ((M.map (Int.cast : ℤ → K))⁻¹ *ᵥ ·) hMV
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hres
  intro k
  exact congrFun hres k

/-! ## Part 2: Balanced list helper (avoids deep recursion during elaboration) -/

inductive BList (α : Type*) where
  | nil
  | one (x : α)
  | app (l r : BList α)

def BList.toListAux {α : Type*} : BList α → List α → List α
  | .nil, acc => acc
  | .one x, acc => x :: acc
  | .app l r, acc => l.toListAux (r.toListAux acc)

def BList.toList {α : Type*} (b : BList α) : List α :=
  b.toListAux []

/-! ## Part 3: Packed 14-bit-lane `Nat` arithmetic -/

/-- Lane width `W = 14`, supporting up to `N ≤ 2000` with `lane ≤ 3` on `B` (`6 * 2000 < 16384`). -/
abbrev laneW : Nat := 14
abbrev laneBase : Nat := 16384 -- 2^14
abbrev laneMask : Nat := 16383 -- 2^14 - 1

/-- Extract the `j`-th 14-bit lane of `x`. -/
def lane (j x : Nat) : Nat :=
  (x / laneBase ^ j) % laneBase

theorem lane_zero (x : Nat) : lane 0 x = x % laneBase := by
  simp [lane]

theorem lane_succ (j x : Nat) : lane (j + 1) x = lane j (x / laneBase) := by
  simp only [lane, pow_succ, mul_comm (laneBase ^ j) laneBase, Nat.div_div_eq_div_mul]

theorem lane_zero_val (j : Nat) : lane j 0 = 0 := by
  simp [lane]

theorem lane_lt_base (j x : Nat) : lane j x < laneBase :=
  Nat.mod_lt _ (by decide)

/-- Every 14-bit lane of `x` is at most `B`. -/
def LaneBound (B x : Nat) : Prop :=
  ∀ j, lane j x ≤ B

theorem laneBound_zero (B : Nat) : LaneBound B 0 := fun j ↦ by
  simp [lane_zero_val]

theorem laneBound_div {B x : Nat} (h : LaneBound B x) : LaneBound B (x / laneBase) :=
  fun j ↦ by rw [← lane_succ]; exact h (j + 1)

theorem laneBound_mono {B₁ B₂ x : Nat} (h : LaneBound B₁ x) (hle : B₁ ≤ B₂) :
    LaneBound B₂ x := fun j ↦ (h j).trans hle

/-- Carry-free lane addition: if `lane j x ≤ bx`, `lane j y ≤ by`, and `bx + by < 2^14`, then
`lane j (x + y) = lane j x + lane j y` for every `j`. -/
theorem lane_add {bx by_ x y : Nat} (hx : LaneBound bx x) (hy : LaneBound by_ y)
    (hsum : bx + by_ < laneBase) (j : Nat) :
    lane j (x + y) = lane j x + lane j y := by
  induction j generalizing x y with
  | zero =>
    have hx0 : x % laneBase ≤ bx := by simpa [lane_zero] using hx 0
    have hy0 : y % laneBase ≤ by_ := by simpa [lane_zero] using hy 0
    simp only [lane_zero]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  | succ j ih =>
    have hx0 : x % laneBase ≤ bx := by simpa [lane_zero] using hx 0
    have hy0 : y % laneBase ≤ by_ := by simpa [lane_zero] using hy 0
    have hdiv : (x + y) / laneBase = x / laneBase + y / laneBase := by
      have hdecomp_x : x = laneBase * (x / laneBase) + x % laneBase := (Nat.div_add_mod x laneBase).symm
      have hdecomp_y : y = laneBase * (y / laneBase) + y % laneBase := (Nat.div_add_mod y laneBase).symm
      have hxy : x + y = laneBase * (x / laneBase + y / laneBase) + (x % laneBase + y % laneBase) := by
        rw [Nat.mul_add]; omega
      have hlt_rem : x % laneBase + y % laneBase < laneBase := by omega
      rw [hxy, Nat.mul_add_div (by decide : 0 < laneBase), Nat.div_eq_of_lt hlt_rem, add_zero]
    rw [lane_succ, lane_succ, lane_succ, hdiv]
    exact ih (laneBound_div hx) (laneBound_div hy)

theorem laneBound_add {bx by_ x y : Nat} (hx : LaneBound bx x) (hy : LaneBound by_ y)
    (hsum : bx + by_ < laneBase) : LaneBound (bx + by_) (x + y) := fun j ↦ by
  rw [lane_add hx hy hsum j]
  exact Nat.add_le_add (hx j) (hy j)

/-- Unit vector `1 <<< (14 * i)` has lane `i` equal to `1` and all other lanes `0`. -/
theorem lane_unit (i j : Nat) : lane j (1 <<< (laneW * i)) = if j = i then 1 else 0 := by
  have hsh : 1 <<< (laneW * i) = laneBase ^ i := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
    rfl
  rw [hsh, lane]
  by_cases hji : j = i
  · subst hji
    rw [Nat.div_self (Nat.pos_of_ne_zero (by positivity)), ite_eq_left rfl]
    decide
  · rw [ite_eq_right hji]
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have hexp : i = j + (i - j) := by omega
      have hmul : laneBase ^ i = laneBase ^ j * (laneBase * laneBase ^ (i - j - 1)) := by
        conv_lhs => rw [hexp, pow_add]
        congr 1
        conv_lhs => rw [show i - j = 1 + (i - j - 1) by omega, pow_add, pow_one]
      rw [hmul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (by positivity)),
        Nat.mul_mod_right]
    · have hltpow : laneBase ^ i < laneBase ^ j :=
        Nat.pow_lt_pow_right (by decide : 1 < laneBase) hgt
      rw [Nat.div_eq_of_lt hltpow, Nat.zero_mod]

theorem laneBound_unit (i : Nat) : LaneBound 1 (1 <<< (laneW * i)) := fun j ↦ by
  rw [lane_unit]
  split_ifs <;> decide

/-- Bitmask with bit-pattern `pat` repeated across lanes `0 .. N - 1`. -/
def repMask (pat : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pat ||| (repMask pat n <<< laneW)

theorem repMask_testBit (pat N k : Nat) (hpat : pat < laneBase) :
    (repMask pat N).testBit k = (k / laneW < N && pat.testBit (k % laneW)) := by
  induction N generalizing k with
  | zero => simp [repMask]
  | succ n ih =>
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < laneW
    · have hdiv : k / laneW = 0 := Nat.div_eq_of_lt hk
      have hmod : k % laneW = k := Nat.mod_eq_of_lt hk
      have hge : ¬ (laneW ≤ k) := by omega
      simp [hdiv, hmod, hge]
    · have hge : laneW ≤ k := by omega
      have hpatk : pat.testBit k = false :=
        testBit_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      have hsub : (k - laneW) / laneW < n ↔ k / laneW < n + 1 := by
        have hpos : 0 < laneW := by decide
        have h1 : (k - laneW) / laneW + 1 = k / laneW := by
          rw [← Nat.add_div_right (k - laneW) hpos, Nat.sub_add_cancel hge]
        omega
      have hmod : (k - laneW) % laneW = k % laneW := by
        have := Nat.add_mod_right (k - laneW) laneW
        rw [Nat.sub_add_cancel hge] at this
        exact this.symm
      simp [hge, hpatk, ih (k - laneW), hsub, hmod]

/-- If `x < 2^(14 * N)` and `x &&& repMask (laneMask - (2^b - 1)) N == 0`, then every lane of `x`
is `< 2^b`. -/
theorem laneBound_of_mask {N b x : Nat} (hb : b ≤ laneW)
    (hlt : x < 1 <<< (laneW * N))
    (hmask : (x &&& repMask (laneMask - ((1 <<< b) - 1)) N) == 0) :
    LaneBound ((1 <<< b) - 1) x := by
  have hmask0 : x &&& repMask (laneMask - ((1 <<< b) - 1)) N = 0 := beq_iff_eq.mp hmask
  intro j
  have hlt_pow : lane j x < 2 ^ b := by
    by_contra hge
    have hge' : 2 ^ b ≤ lane j x := Nat.not_lt.mp hge
    -- Some bit `r` with `b ≤ r < laneW` is set in `lane j x`.
    have hex : ∃ r, b ≤ r ∧ r < laneW ∧ (lane j x).testBit r = true := by
      by_contra hno
      push Not at hno
      have hlt2 : lane j x < 2 ^ b := by
        have hlt_base := lane_lt_base j x
        have hzero : lane j x / 2 ^ b = 0 := by
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
          by_cases hbt : b + t < laneW
          · exact Bool.eq_false_iff.mpr (hno (t + b) (by omega) (by omega))
          · exact testBit_false_of_lt
              (lt_of_lt_of_le hlt_base (Nat.pow_le_pow_right (by decide : 0 < 2) (show laneW ≤ t + b by omega)))
        exact (Nat.div_eq_zero_iff_lt (show 0 < 2 ^ b from Nat.pos_of_ne_zero (by positivity))).mp hzero
      omega
    obtain ⟨r, hbr, hrw, hbit⟩ := hex
    have hbit_x : x.testBit (laneW * j + r) = true := by
      have hl : lane j x = (x >>> (laneW * j)) % 2 ^ laneW := by
        simp only [lane, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
      rw [hl, Nat.testBit_mod_two_pow, decide_eq_true hrw, Bool.true_and,
        Nat.testBit_shiftRight] at hbit
      exact hbit
    have hjN : j < N := by
      by_contra hjge
      have hle : laneW * N ≤ laneW * j + r := by
        have : N ≤ j := Nat.not_lt.mp hjge
        exact le_trans (Nat.mul_le_mul_left laneW this) (Nat.le_add_right _ _)
      have hxf : x.testBit (laneW * j + r) = false :=
        testBit_false_of_lt
          (lt_of_lt_of_le hlt (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hle))
      rw [hxf] at hbit_x
      exact Bool.noConfusion hbit_x
    have hpat_lt : laneMask - ((1 <<< b) - 1) < laneBase := by
      have : laneMask < laneBase := by decide
      omega
    have hpat_bit : (laneMask - ((1 <<< b) - 1)).testBit r = true := by
      have hsub : laneMask - ((1 <<< b) - 1) = (2 ^ laneW - 1) - (2 ^ b - 1) := by
        rw [Nat.shiftLeft_eq, one_mul]; rfl
      have hdiv : ((2 ^ laneW - 1) - (2 ^ b - 1)) = 2 ^ b * (2 ^ (laneW - b) - 1) := by
        have h1 : 2 ^ b ≤ 2 ^ laneW := Nat.pow_le_pow_right (by decide) hb
        have h2 : 2 ^ b * 2 ^ (laneW - b) = 2 ^ laneW := by
          rw [← pow_add, Nat.add_sub_cancel' hb]
        have h3 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have h4 : 1 ≤ 2 ^ (laneW - b) := Nat.one_le_two_pow
        rw [Nat.mul_sub, mul_one, h2]
        omega
      rw [hsub, hdiv, show r = b + (r - b) by omega, Nat.testBit,
        Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos b), ← Nat.shiftRight_eq_div_pow, ← Nat.testBit,
        Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    have hrm_bit : (repMask (laneMask - ((1 <<< b) - 1)) N).testBit (laneW * j + r) = true := by
      rw [repMask_testBit _ _ _ hpat_lt]
      have hq : (laneW * j + r) / laneW = j := by
        rw [Nat.mul_add_div (by decide : 0 < laneW), Nat.div_eq_of_lt hrw, add_zero]
      have hm : (laneW * j + r) % laneW = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
      rw [hq, hm, decide_eq_true hjN, Bool.true_and, hpat_bit]
    have hand := congrArg (fun n ↦ n.testBit (laneW * j + r)) hmask0
    rw [Nat.testBit_and, hbit_x, hrm_bit, Nat.zero_testBit] at hand
    exact Bool.noConfusion hand
  have h1 : (1 <<< b) - 1 = 2 ^ b - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  omega

/-- If `q` has every lane `< 2048` (`b = 11`) and `3 * q + (1 <<< (14 * i)) = s`, then for every
`j`, `(lane j s : ZMod 3) = if i = j then 1 else 0`. -/
theorem lane_zmod3_of_quot {N i q s : Nat}
    (hqlt : q < 1 <<< (laneW * N))
    (hqmask : (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) == 0)
    (heq : 3 * q + (1 <<< (laneW * i)) = s) (j : Nat) :
    ((lane j s : ℕ) : ZMod 3) = if i = j then 1 else 0 := by
  have hqb : LaneBound 2047 q := by
    simpa using laneBound_of_mask (N := N) (b := 11) (by decide) hqlt hqmask
  have h2q : LaneBound 4094 (q + q) := laneBound_add hqb hqb (by decide)
  have h3q : LaneBound 6141 (q + (q + q)) := laneBound_add hqb h2q (by decide)
  have h3eq : 3 * q = q + (q + q) := by omega
  rw [← heq, h3eq, lane_add h3q (laneBound_unit i) (by decide),
    lane_add hqb h2q (by decide), lane_add hqb hqb (by decide), lane_unit]
  have h3lane : lane j q + (lane j q + lane j q) = 3 * lane j q := by omega
  rw [h3lane, Nat.cast_add, Nat.cast_mul]
  have h3zero : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3zero, zero_mul, zero_add]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij]

/-! ## Part 4: Four Russians `TriTree` over 14-bit-lane packed `Nat` -/

/-- Ternary tree of depth 4 storing all `3⁴ = 81` combinations `c₀ r₀ + c₁ r₁ + c₂ r₂ + c₃ r₃`
with `cᵢ ∈ {0, 1, 2}`. -/
inductive TriTree where
  | leaf (v : Nat)
  | node (t0 t1 t2 : TriTree)

def buildTri1 (base r : Nat) : TriTree :=
  .node (.leaf base) (.leaf (base + r)) (.leaf (base + (r + r)))

def buildTri2 (base r0 r1 : Nat) : TriTree :=
  .node (buildTri1 base r0) (buildTri1 (base + r1) r0) (buildTri1 (base + (r1 + r1)) r0)

def buildTri3 (base r0 r1 r2 : Nat) : TriTree :=
  .node (buildTri2 base r0 r1) (buildTri2 (base + r2) r0 r1) (buildTri2 (base + (r2 + r2)) r0 r1)

def buildTri4 (r0 r1 r2 r3 : Nat) : TriTree :=
  .node (buildTri3 0 r0 r1 r2) (buildTri3 r3 r0 r1 r2) (buildTri3 (r3 + r3) r0 r1 r2)

def stepTri (t : TriTree) (h l : Nat) : TriTree :=
  match t with
  | .leaf v => .leaf v
  | .node t0 t1 t2 => if h != 0 then t2 else if l != 0 then t1 else t0

def lookupTri4 (t : TriTree) (hi lo : Nat) : Nat :=
  let t1 := stepTri t (hi &&& 8) (lo &&& 8)
  let t2 := stepTri t1 (hi &&& 4) (lo &&& 4)
  let t3 := stepTri t2 (hi &&& 2) (lo &&& 2)
  match stepTri t3 (hi &&& 1) (lo &&& 1) with
  | .leaf v => v
  | _ => 0

/-- Decode a bit-sliced `(hi, lo)` pair at bit `k` into `{0, 1, 2}`. -/
def bsDigit (hi lo k : Nat) : Nat :=
  if hi.testBit k then 2 else if lo.testBit k then 1 else 0

theorem bsDigit_le_two (hi lo k : Nat) : bsDigit hi lo k ≤ 2 := by
  unfold bsDigit; split_ifs <;> decide

private theorem band_pow2_ne_zero (x k : Nat) :
    ((x &&& (1 <<< k)) != 0) = x.testBit k := by
  have h1 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1]
  by_cases hb : x.testBit k = true
  · rw [hb, bne_iff_ne]
    intro h0
    have := congrArg (fun n ↦ n.testBit k) h0
    rw [Nat.testBit_and, hb, Nat.testBit_two_pow_self, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  · have hbf : x.testBit k = false := Bool.eq_false_iff.mpr hb
    rw [hbf]
    suffices h0 : x &&& 2 ^ k = 0 by simp [h0]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases htk : k = t
    · subst htk; simp [hbf]
    · simp [htk]

private theorem stepTri_node (t0 t1 t2 : TriTree) (x y k : Nat) :
    stepTri (.node t0 t1 t2) (x &&& (1 <<< k)) (y &&& (1 <<< k)) =
      if x.testBit k then t2 else if y.testBit k then t1 else t0 := by
  simp only [stepTri, band_pow2_ne_zero]

private theorem eval_buildTri1 (base r hi lo : Nat) :
    (match stepTri (buildTri1 base r) (hi &&& 1) (lo &&& 1) with
      | .leaf v => v | _ => 0) = base + bsDigit hi lo 0 * r := by
  have h := stepTri_node (.leaf base) (.leaf (base + r)) (.leaf (base + (r + r))) hi lo 0
  simp only [Nat.shiftLeft_zero] at h
  rw [buildTri1, h]
  unfold bsDigit
  cases h1 : hi.testBit 0 <;> cases h2 : lo.testBit 0 <;> simp <;> omega

private theorem eval_buildTri2 (base r0 r1 hi lo : Nat) :
    (match stepTri (stepTri (buildTri2 base r0 r1) (hi &&& 2) (lo &&& 2)) (hi &&& 1) (lo &&& 1) with
      | .leaf v => v | _ => 0) = base + bsDigit hi lo 1 * r1 + bsDigit hi lo 0 * r0 := by
  have h := stepTri_node (buildTri1 base r0) (buildTri1 (base + r1) r0)
    (buildTri1 (base + (r1 + r1)) r0) hi lo 1
  change stepTri (buildTri2 base r0 r1) (hi &&& 2) (lo &&& 2) = _ at h
  rw [h]
  unfold bsDigit
  split_ifs <;> rw [eval_buildTri1] <;> unfold bsDigit <;> split_ifs <;> omega

private theorem eval_buildTri3 (base r0 r1 r2 hi lo : Nat) :
    (match stepTri (stepTri (stepTri (buildTri3 base r0 r1 r2) (hi &&& 4) (lo &&& 4))
      (hi &&& 2) (lo &&& 2)) (hi &&& 1) (lo &&& 1) with
      | .leaf v => v | _ => 0) =
      base + bsDigit hi lo 2 * r2 + bsDigit hi lo 1 * r1 + bsDigit hi lo 0 * r0 := by
  have h := stepTri_node (buildTri2 base r0 r1) (buildTri2 (base + r2) r0 r1)
    (buildTri2 (base + (r2 + r2)) r0 r1) hi lo 2
  change stepTri (buildTri3 base r0 r1 r2) (hi &&& 4) (lo &&& 4) = _ at h
  rw [h]
  split_ifs with h2 l2
  · rw [eval_buildTri2]; simp only [bsDigit, h2, ↓reduceIte]; omega
  · rw [eval_buildTri2]; simp only [bsDigit, h2, l2, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [eval_buildTri2]; simp only [bsDigit, h2, l2, Bool.false_eq_true, ↓reduceIte]; omega

theorem lookupTri4_buildTri4 (r0 r1 r2 r3 hi lo : Nat) :
    lookupTri4 (buildTri4 r0 r1 r2 r3) hi lo =
      bsDigit hi lo 0 * r0 + bsDigit hi lo 1 * r1 + bsDigit hi lo 2 * r2 + bsDigit hi lo 3 * r3 := by
  unfold lookupTri4
  dsimp only
  have h := stepTri_node (buildTri3 0 r0 r1 r2) (buildTri3 r3 r0 r1 r2)
    (buildTri3 (r3 + r3) r0 r1 r2) hi lo 3
  change stepTri (buildTri4 r0 r1 r2 r3) (hi &&& 8) (lo &&& 8) = _ at h
  rw [h]
  split_ifs with h3 l3
  · exact (eval_buildTri3 _ r0 r1 r2 hi lo).trans (by simp only [bsDigit, h3, ↓reduceIte]; omega)
  · exact (eval_buildTri3 _ r0 r1 r2 hi lo).trans
      (by simp only [bsDigit, h3, l3, Bool.false_eq_true, ↓reduceIte]; omega)
  · exact (eval_buildTri3 _ r0 r1 r2 hi lo).trans
      (by simp only [bsDigit, h3, l3, Bool.false_eq_true, ↓reduceIte]; omega)

def buildTablesAux : List (Nat × Nat × Nat × Nat) → List TriTree → List TriTree
  | [], acc => acc.reverse
  | (r0, r1, r2, r3) :: rest, acc => buildTablesAux rest (buildTri4 r0 r1 r2 r3 :: acc)

def buildTables (groups : List (Nat × Nat × Nat × Nat)) : List TriTree :=
  buildTablesAux groups []

theorem buildTables_eq_map (groups : List (Nat × Nat × Nat × Nat)) :
    buildTables groups = groups.map fun (r0, r1, r2, r3) ↦ buildTri4 r0 r1 r2 r3 := by
  have haux : ∀ (gs : List (Nat × Nat × Nat × Nat)) (acc : List TriTree),
      buildTablesAux gs acc = acc.reverse ++ gs.map fun (r0, r1, r2, r3) ↦ buildTri4 r0 r1 r2 r3 := by
    intro gs
    induction gs with
    | nil => intro acc; simp [buildTablesAux]
    | cons g rest ih =>
      intro acc
      rcases g with ⟨r0, r1, r2, r3⟩
      simp [buildTablesAux, ih]
  simpa [buildTables] using haux groups []

def mulRowFour : List TriTree → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | t :: ts, hi, lo, acc =>
    mulRowFour ts (hi >>> 4) (lo >>> 4) (acc + lookupTri4 t (hi &&& 15) (lo &&& 15))

/-- Flatten groups of 4 rows into a flat list of `Nat`s. -/
def flattenGroups : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => []
  | (r0, r1, r2, r3) :: rest => r0 :: r1 :: r2 :: r3 :: flattenGroups rest

theorem flattenGroups_length (gs : List (Nat × Nat × Nat × Nat)) :
    (flattenGroups gs).length = 4 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨r0, r1, r2, r3⟩
    simp [flattenGroups, ih]; omega

private theorem mulRowFour_acc (ts : List TriTree) (hi lo acc : Nat) :
    mulRowFour ts hi lo acc = acc + mulRowFour ts hi lo 0 := by
  induction ts generalizing hi lo acc with
  | nil => simp [mulRowFour]
  | cons t ts ih =>
    simp only [mulRowFour]
    rw [ih _ _ (acc + _), ih _ _ (0 + _)]
    omega

private theorem bsDigit_and15 (hi lo k : Nat) (hk : k < 4) :
    bsDigit (hi &&& 15) (lo &&& 15) k = bsDigit hi lo k := by
  have h15 : (15 : Nat) = 2 ^ 4 - 1 := by decide
  simp only [bsDigit, h15, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk,
    Bool.and_true]

private theorem bsDigit_shift4 (hi lo k : Nat) :
    bsDigit (hi >>> 4) (lo >>> 4) k = bsDigit hi lo (k + 4) := by
  simp only [bsDigit, Nat.testBit_shiftRight, add_comm]

theorem mulRowFour_eq_sum (gs : List (Nat × Nat × Nat × Nat)) (hi lo : Nat) :
    mulRowFour (gs.map fun (r0, r1, r2, r3) ↦ buildTri4 r0 r1 r2 r3) hi lo 0 =
      ∑ k ∈ Finset.range (4 * gs.length),
        bsDigit hi lo k * (flattenGroups gs).getD k 0 := by
  induction gs generalizing hi lo with
  | nil => simp [mulRowFour]
  | cons g rest ih =>
    rcases g with ⟨r0, r1, r2, r3⟩
    simp only [List.map_cons, mulRowFour, zero_add]
    rw [mulRowFour_acc, lookupTri4_buildTri4,
      bsDigit_and15 hi lo 0 (by decide), bsDigit_and15 hi lo 1 (by decide),
      bsDigit_and15 hi lo 2 (by decide), bsDigit_and15 hi lo 3 (by decide), ih]
    have hlen : 4 * (rest.length + 1) = 4 + 4 * rest.length := by omega
    rw [List.length_cons, hlen, Finset.sum_range_add]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, flattenGroups,
        List.getD_cons_zero, List.getD_cons_succ]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bsDigit_shift4, add_comm k 4]
      simp [flattenGroups, show 4 + k = k + 1 + 1 + 1 + 1 by omega]

theorem lane_mul_le_two {c x b : Nat} (hc : c ≤ 2) (hx : LaneBound b x) (hb : 2 * b < laneBase) :
    LaneBound (2 * b) (c * x) ∧ ∀ j, lane j (c * x) = c * lane j x := by
  match c with
  | 0 => exact ⟨by simpa using laneBound_zero (2 * b), fun j ↦ by simp [lane_zero_val]⟩
  | 1 => exact ⟨laneBound_mono (by simpa using hx) (by omega), fun j ↦ by simp⟩
  | 2 =>
    have h2 : 2 * x = x + x := by omega
    rw [h2]
    refine ⟨by simpa [two_mul] using laneBound_add hx hx (by omega), fun j ↦ ?_⟩
    rw [lane_add hx hx (by omega)]; omega
  | _ + 3 => omega

theorem lane_sum_mul_eq {m : ℕ} (f : ℕ → ℕ) (xs : ℕ → ℕ) (b : ℕ)
    (hf : ∀ k < m, f k ≤ 2) (hxs : ∀ k < m, LaneBound b (xs k))
    (hbound : 2 * b * m < laneBase) (j : ℕ) :
    lane j (∑ k ∈ Finset.range m, f k * xs k) = ∑ k ∈ Finset.range m, f k * lane j (xs k) := by
  have hmain : ∀ t ≤ m,
      LaneBound (2 * b * t) (∑ k ∈ Finset.range t, f k * xs k) ∧
      ∀ j, lane j (∑ k ∈ Finset.range t, f k * xs k) = ∑ k ∈ Finset.range t, f k * lane j (xs k) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨by simpa using laneBound_zero 0, fun j ↦ by simp [lane_zero_val]⟩
    | succ t ih =>
      obtain ⟨hb_prev, hl_prev⟩ := ih (by omega)
      have hterm := lane_mul_le_two (hf t (by omega)) (hxs t (by omega)) (by nlinarith)
      have hsum_lt : 2 * b * t + 2 * b < laneBase := by nlinarith
      rw [Finset.sum_range_succ]
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa [Nat.mul_succ] using laneBound_add hb_prev hterm.1 hsum_lt
      · rw [lane_add hb_prev hterm.1 hsum_lt j, hl_prev j, hterm.2 j, Finset.sum_range_succ]
  exact (hmain m le_rfl).2 j

/-- Check that every row in `bGroups` has every lane `≤ 3` (`b = 2`) and fits in `N` lanes. -/
def checkBRowsBound (N : Nat) (groups : List (Nat × Nat × Nat × Nat)) : Bool :=
  let limit := 1 <<< (laneW * N)
  let mask := repMask (laneMask - 3) N
  groups.all fun (r0, r1, r2, r3) ↦
    r0 < limit && (r0 &&& mask) == 0 &&
    r1 < limit && (r1 &&& mask) == 0 &&
    r2 < limit && (r2 &&& mask) == 0 &&
    r3 < limit && (r3 &&& mask) == 0

theorem laneBound_flattenGroups_of_check {N : Nat} {groups : List (Nat × Nat × Nat × Nat)}
    (h : checkBRowsBound N groups = true) :
    ∀ k, LaneBound 3 ((flattenGroups groups).getD k 0) := by
  have h1 : ∀ r, r < 1 <<< (laneW * N) → (r &&& repMask (laneMask - 3) N) == 0 → LaneBound 3 r :=
    fun r hr hm ↦ by simpa using laneBound_of_mask (N := N) (b := 2) (by decide) hr hm
  simp only [checkBRowsBound, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : ∀ r ∈ flattenGroups groups, LaneBound 3 r := by
    induction groups with
    | nil => intro r hr; cases hr
    | cons g rest ih =>
      rcases g with ⟨r0, r1, r2, r3⟩
      have hg := h (r0, r1, r2, r3) (by simp)
      have hrest : ∀ x ∈ rest,
          (((((((x.1 < 1 <<< (laneW * N) ∧ ((x.1 &&& repMask (laneMask - 3) N) == 0) = true) ∧
            x.2.1 < 1 <<< (laneW * N)) ∧ ((x.2.1 &&& repMask (laneMask - 3) N) == 0) = true) ∧
            x.2.2.1 < 1 <<< (laneW * N)) ∧ ((x.2.2.1 &&& repMask (laneMask - 3) N) == 0) = true) ∧
            x.2.2.2 < 1 <<< (laneW * N)) ∧ ((x.2.2.2 &&& repMask (laneMask - 3) N) == 0) = true) :=
        fun x hx ↦ h x (by simp [hx])
      intro r hr
      simp only [flattenGroups, List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | rfl | htail
      · exact h1 _ hg.1.1.1.1.1.1.1 hg.1.1.1.1.1.1.2
      · exact h1 _ hg.1.1.1.1.1.2 hg.1.1.1.1.2
      · exact h1 _ hg.1.1.1.2 hg.1.1.2
      · exact h1 _ hg.1.2 hg.2
      · exact ih hrest r htail
  intro k
  by_cases hk : k < (flattenGroups groups).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hmem _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
    exact laneBound_zero 3

/-- Master row verification lemma: if `checkBRowsBound N groups = true`, `hi < 2^N`, `lo < 2^N`,
`6 * (4 * groups.length) < 16384`, `N ≤ 4 * groups.length`, and the quotient check passes for
`(i, q)` against `s = mulRowFour (buildTables groups) hi lo 0`, then for all `j : Fin N`,
`∑ k : Fin N, (bsDigit hi lo k : ZMod 3) * (lane j (bRows.getD k 0) : ZMod 3) = δ_{i, j}`. -/
theorem row_dot_eq_delta {N i hi lo q : Nat} {groups : List (Nat × Nat × Nat × Nat)}
    (hN : N ≤ 4 * groups.length)
    (hsmall : 6 * (4 * groups.length) < laneBase)
    (hb : checkBRowsBound N groups = true)
    (hhi : hi < 1 <<< N) (hlo : lo < 1 <<< N)
    (hqlt : q < 1 <<< (laneW * N))
    (hqmask : (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) == 0)
    (heq : 3 * q + (1 <<< (laneW * i)) = mulRowFour (buildTables groups) hi lo 0)
    (j : Fin N) :
    ∑ k : Fin N, ((bsDigit hi lo k.val : ℕ) : ZMod 3) *
        ((lane j.val ((flattenGroups groups).getD k.val 0) : ℕ) : ZMod 3) =
      if i = j.val then 1 else 0 := by
  have hlane_eq := lane_zmod3_of_quot hqlt hqmask heq j.val
  rw [buildTables_eq_map, mulRowFour_eq_sum] at hlane_eq
  have hbound_b := laneBound_flattenGroups_of_check hb
  have hsum := lane_sum_mul_eq (m := 4 * groups.length)
    (fun k ↦ bsDigit hi lo k) (fun k ↦ (flattenGroups groups).getD k 0) 3
    (fun k _ ↦ bsDigit_le_two hi lo k) (fun k _ ↦ hbound_b k) hsmall j.val
  rw [hsum, Nat.cast_sum] at hlane_eq
  have htail : ∑ k ∈ Finset.range (4 * groups.length),
      ((bsDigit hi lo k * lane j.val ((flattenGroups groups).getD k 0) : ℕ) : ZMod 3) =
      ∑ k ∈ Finset.range N,
      ((bsDigit hi lo k * lane j.val ((flattenGroups groups).getD k 0) : ℕ) : ZMod 3) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro k _ hnot
    have hkge : N ≤ k := by simpa using hnot
    have hhi_f : hi.testBit k = false :=
      testBit_false_of_lt (lt_of_lt_of_le hhi
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hkge))
    have hlo_f : lo.testBit k = false :=
      testBit_false_of_lt (lt_of_lt_of_le hlo
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hkge))
    simp [bsDigit, hhi_f, hlo_f]
  rw [htail] at hlane_eq
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((bsDigit hi lo k : ℕ) : ZMod 3) *
    ((lane j.val ((flattenGroups groups).getD k 0) : ℕ) : ZMod 3))]
  simpa [Nat.cast_mul] using hlane_eq

/-! ## Part 5: Bit-sliced `ZMod 3` vector arithmetic & pair-product face evaluation -/

/-- Decode bit `k` of a bit-sliced `(hi, lo)` pair as an element of `ZMod 3`. -/
def bsGet (v : Nat × Nat) (k : Nat) : ZMod 3 :=
  ((bsDigit v.1 v.2 k : ℕ) : ZMod 3)

/-- Valid bit-sliced vector of length `M`: both `hi, lo < 2^M` and `hi &&& lo = 0`. -/
def BSValid (M : Nat) (v : Nat × Nat) : Prop :=
  v.1 < 1 <<< M ∧ v.2 < 1 <<< M ∧ ∀ k, ¬ (v.1.testBit k = true ∧ v.2.testBit k = true)

def bsZero : Nat × Nat := (0, 0)

def bsNeg (v : Nat × Nat) : Nat × Nat := (v.2, v.1)

def bsAdd (allOnes : Nat) (a b : Nat × Nat) : Nat × Nat :=
  let a0 := allOnes ^^^ (a.1 ||| a.2)
  let b0 := allOnes ^^^ (b.1 ||| b.2)
  ((a0 &&& b.1) ||| (a.1 &&& b0) ||| (a.2 &&& b.2),
   (a0 &&& b.2) ||| (a.2 &&& b0) ||| (a.1 &&& b.1))

theorem bsValid_zero (M : Nat) : BSValid M bsZero :=
  ⟨Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity),
   Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity),
   fun k h ↦ by simp [bsZero] at h⟩

theorem bsGet_zero (k : Nat) : bsGet bsZero k = 0 := by
  simp [bsGet, bsDigit, bsZero]

theorem bsValid_neg {M : Nat} {v : Nat × Nat} (hv : BSValid M v) : BSValid M (bsNeg v) :=
  ⟨hv.2.1, hv.1, fun k h ↦ hv.2.2 k ⟨h.2, h.1⟩⟩

theorem bsGet_neg {M : Nat} {v : Nat × Nat} (hv : BSValid M v) (k : Nat) :
    bsGet (bsNeg v) k = -bsGet v k := by
  have hdisj := hv.2.2 k
  unfold bsGet bsDigit bsNeg
  cases h1 : v.1.testBit k <;> cases h2 : v.2.testBit k
  · decide
  · decide
  · decide
  · exfalso; exact hdisj ⟨h1, h2⟩

private theorem testBit_allOnes (M k : Nat) :
    ((1 <<< M) - 1).testBit k = decide (k < M) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem lt_shiftLeft_of_testBit {M x : Nat}
    (h : ∀ k, M ≤ k → x.testBit k = false) : x < 1 <<< M := by
  rw [Nat.shiftLeft_eq, one_mul]
  have hdiv : x / 2 ^ M = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
    exact h (t + M) (by omega)
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos M)).mp hdiv

theorem bsValid_add {M : Nat} {a b : Nat × Nat} (ha : BSValid M a) (hb : BSValid M b) :
    BSValid M (bsAdd ((1 <<< M) - 1) a b) := by
  have hlt_bit : ∀ {x k}, x < 1 <<< M → M ≤ k → x.testBit k = false := fun hx hk ↦
    testBit_false_of_lt (lt_of_lt_of_le hx
      (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hk))
  refine ⟨lt_shiftLeft_of_testBit fun k hk ↦ ?_, lt_shiftLeft_of_testBit fun k hk ↦ ?_, fun k ↦ ?_⟩
  · simp [bsAdd, testBit_allOnes, show ¬ k < M by omega,
      hlt_bit ha.1 hk, hlt_bit ha.2.1 hk, hlt_bit hb.1 hk, hlt_bit hb.2.1 hk]
  · simp [bsAdd, testBit_allOnes, show ¬ k < M by omega,
      hlt_bit ha.1 hk, hlt_bit ha.2.1 hk, hlt_bit hb.1 hk, hlt_bit hb.2.1 hk]
  · by_cases hkm : k < M
    · simp only [bsAdd, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes,
        decide_eq_true hkm]
      have ha' := ha.2.2 k
      have hb' := hb.2.2 k
      cases ha1 : a.1.testBit k <;> cases ha2 : a.2.testBit k <;>
      cases hb1 : b.1.testBit k <;> cases hb2 : b.2.testBit k <;> simp_all
    · have hkge : M ≤ k := Nat.not_lt.mp hkm
      simp [bsAdd, testBit_allOnes, hkm, hlt_bit ha.1 hkge, hlt_bit ha.2.1 hkge,
        hlt_bit hb.1 hkge, hlt_bit hb.2.1 hkge]

theorem bsGet_add {M : Nat} {a b : Nat × Nat} (ha : BSValid M a) (hb : BSValid M b)
    {k : Nat} (hk : k < M) :
    bsGet (bsAdd ((1 <<< M) - 1) a b) k = bsGet a k + bsGet b k := by
  have ha' := ha.2.2 k
  have hb' := hb.2.2 k
  unfold bsGet bsDigit bsAdd
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes,
    decide_eq_true hk]
  cases ha1 : a.1.testBit k <;> cases ha2 : a.2.testBit k <;>
  cases hb1 : b.1.testBit k <;> cases hb2 : b.2.testBit k
  all_goals first | decide | (exfalso; simp_all)

/-- Extract vertex `v ∈ {0..15}` from a 2-bit packed 16-vertex face `fBits`. -/
def faceGet (fBits v : Nat) : Nat := (fBits >>> (2 * v)) &&& 3

/-- Evaluate all `M` pair-product basis elements simultaneously on one face `fBits` (mod 3)
using precomputed pair masks `(2*a, 2*b, mask)`. -/
def evalFaceMasks (allOnes fBits : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat × Nat
  | [], z, neg =>
    let nz := allOnes ^^^ z
    (nz &&& neg, nz &&& (allOnes ^^^ neg))
  | (sa, sb, m) :: rest, z, neg =>
    let va := (fBits >>> sa) &&& 3
    let vb := (fBits >>> sb) &&& 3
    if va == vb then evalFaceMasks allOnes fBits rest (z ||| m) neg
    else if (vb + 1 == va) || (va + 2 == vb) then evalFaceMasks allOnes fBits rest z (neg ^^^ m)
    else evalFaceMasks allOnes fBits rest z neg

theorem evalFaceMasks_valid_and_bit (M fBits : Nat) (pms : List (Nat × Nat × Nat))
    (hpms : ∀ p ∈ pms, p.2.2 < 1 <<< M)
    (hf : ∀ p ∈ pms, ((fBits >>> p.1) &&& 3) < 3 ∧ ((fBits >>> p.2.1) &&& 3) < 3)
    (z neg : Nat) (hz : z < 1 <<< M) (hneg : neg < 1 <<< M) :
    BSValid M (evalFaceMasks ((1 <<< M) - 1) fBits pms z neg) ∧
    ∀ k < M,
      bsGet (evalFaceMasks ((1 <<< M) - 1) fBits pms z neg) k =
        (if z.testBit k then 0 else if neg.testBit k then 2 else 1) *
        (pms.map fun (sa, sb, m) ↦
          if m.testBit k then
            ((((fBits >>> sb) &&& 3 : Nat) : ZMod 3) - (((fBits >>> sa) &&& 3 : Nat) : ZMod 3))
          else 1).prod := by
  have hlt_bit : ∀ {x k}, x < 1 <<< M → M ≤ k → x.testBit k = false := fun hx hk ↦
    testBit_false_of_lt (lt_of_lt_of_le hx
      (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hk))
  have hbor_lt : ∀ {x y}, x < 1 <<< M → y < 1 <<< M → (x ||| y) < 1 <<< M := fun hx hy ↦
    lt_shiftLeft_of_testBit fun k hk ↦ by simp [hlt_bit hx hk, hlt_bit hy hk]
  have hbxor_lt : ∀ {x y}, x < 1 <<< M → y < 1 <<< M → (x ^^^ y) < 1 <<< M := fun hx hy ↦
    lt_shiftLeft_of_testBit fun k hk ↦ by simp [hlt_bit hx hk, hlt_bit hy hk]
  induction pms generalizing z neg with
  | nil =>
    refine ⟨⟨lt_shiftLeft_of_testBit fun k hk ↦ ?_, lt_shiftLeft_of_testBit fun k hk ↦ ?_, fun k ↦ ?_⟩,
      fun k hk ↦ ?_⟩
    · simp [evalFaceMasks, testBit_allOnes, show ¬ k < M by omega, hlt_bit hz hk, hlt_bit hneg hk]
    · simp [evalFaceMasks, testBit_allOnes, show ¬ k < M by omega, hlt_bit hz hk, hlt_bit hneg hk]
    · by_cases hkm : k < M
      · simp only [evalFaceMasks, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes,
          decide_eq_true hkm]
        cases z.testBit k <;> cases neg.testBit k <;> simp
      · have hkge : M ≤ k := Nat.not_lt.mp hkm
        simp [evalFaceMasks, testBit_allOnes, hkm, hlt_bit hz hkge, hlt_bit hneg hkge]
    · simp only [evalFaceMasks, List.map_nil, List.prod_nil, mul_one, bsGet, bsDigit,
        Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, decide_eq_true hk]
      cases z.testBit k <;> cases neg.testBit k <;> decide
  | cons p rest ih =>
    rcases p with ⟨sa, sb, m⟩
    have hm : m < 1 <<< M := hpms (sa, sb, m) (by simp)
    have hrest : ∀ q ∈ rest, q.2.2 < 1 <<< M := fun q hq ↦ hpms q (by simp [hq])
    have hf_cur := hf (sa, sb, m) (by simp)
    have hf_rest : ∀ q ∈ rest, ((fBits >>> q.1) &&& 3) < 3 ∧ ((fBits >>> q.2.1) &&& 3) < 3 :=
      fun q hq ↦ hf q (by simp [hq])
    have hcases : ∀ a b : Nat, a < 3 → b < 3 →
        (a = b ∧ ((b : ZMod 3) - (a : ZMod 3) = 0)) ∨
        (a ≠ b ∧ ((b + 1 = a ∨ a + 2 = b) ∧ ((b : ZMod 3) - (a : ZMod 3) = 2))) ∨
        (a ≠ b ∧ ¬ (b + 1 = a ∨ a + 2 = b) ∧ ((b : ZMod 3) - (a : ZMod 3) = 1)) := by
      intro a b ha hb
      match a, b with
      | 0, 0 | 1, 1 | 2, 2 => left; decide
      | 1, 0 | 2, 1 | 0, 2 => right; left; decide
      | 0, 1 | 1, 2 | 2, 0 => right; right; decide
      | _ + 3, _ | _, _ + 3 => omega
    have hcur := hcases ((fBits >>> sa) &&& 3) ((fBits >>> sb) &&& 3) hf_cur.1 hf_cur.2
    simp only [evalFaceMasks, List.map_cons, List.prod_cons]
    rcases hcur with ⟨heq, hdiff⟩ | ⟨hne, hcond, hdiff⟩ | ⟨hne, hcond, hdiff⟩
    · have h1 : (((fBits >>> sa) &&& 3) == ((fBits >>> sb) &&& 3)) = true := beq_iff_eq.mpr heq
      rw [ite_eq_left h1]
      obtain ⟨hv, hbit⟩ := ih hrest hf_rest (z ||| m) neg (hbor_lt hz hm) hneg
      refine ⟨hv, fun k hk ↦ ?_⟩
      rw [hbit k hk, ← mul_assoc]
      congr 1
      rw [hdiff, Nat.testBit_or]
      cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide
    · have h1 : (((fBits >>> sa) &&& 3) == ((fBits >>> sb) &&& 3)) = false := beq_false_of_ne hne
      have h2 : (((((fBits >>> sb) &&& 3) + 1 == ((fBits >>> sa) &&& 3)) ||
          (((fBits >>> sa) &&& 3) + 2 == ((fBits >>> sb) &&& 3)))) = true := by
        rcases hcond with h | h <;> simp [h]
      rw [ite_eq_right (by simp [h1]), ite_eq_left h2]
      obtain ⟨hv, hbit⟩ := ih hrest hf_rest z (neg ^^^ m) hz (hbxor_lt hneg hm)
      refine ⟨hv, fun k hk ↦ ?_⟩
      rw [hbit k hk, ← mul_assoc]
      congr 1
      rw [hdiff, Nat.testBit_xor]
      cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide
    · have h1 : (((fBits >>> sa) &&& 3) == ((fBits >>> sb) &&& 3)) = false := beq_false_of_ne hne
      have h2 : (((((fBits >>> sb) &&& 3) + 1 == ((fBits >>> sa) &&& 3)) ||
          (((fBits >>> sa) &&& 3) + 2 == ((fBits >>> sb) &&& 3)))) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h ↦ hcond (Or.inl h), fun h ↦ hcond (Or.inr h)⟩
      rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
      obtain ⟨hv, hbit⟩ := ih hrest hf_rest z neg hz hneg
      refine ⟨hv, fun k hk ↦ ?_⟩
      rw [hbit k hk, ← mul_assoc]
      congr 1
      rw [hdiff]
      cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide

/-- Convenience corollary starting from `z = 0, neg = 0`. -/
theorem evalFaceMasks_start (M fBits : Nat) (pms : List (Nat × Nat × Nat))
    (hpms : ∀ p ∈ pms, p.2.2 < 1 <<< M)
    (hf : ∀ p ∈ pms, ((fBits >>> p.1) &&& 3) < 3 ∧ ((fBits >>> p.2.1) &&& 3) < 3) :
    BSValid M (evalFaceMasks ((1 <<< M) - 1) fBits pms 0 0) ∧
    ∀ k < M,
      bsGet (evalFaceMasks ((1 <<< M) - 1) fBits pms 0 0) k =
        (pms.map fun (sa, sb, m) ↦
          if m.testBit k then
            ((((fBits >>> sb) &&& 3 : Nat) : ZMod 3) - (((fBits >>> sa) &&& 3 : Nat) : ZMod 3))
          else 1).prod := by
  have hpos : 0 < 1 <<< M := Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  obtain ⟨hv, hbit⟩ := evalFaceMasks_valid_and_bit M fBits pms hpms hf 0 0 hpos hpos
  exact ⟨hv, fun k hk ↦ by simpa using hbit k hk⟩

end IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
