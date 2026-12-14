module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine

/-!
# Block verification bridge between `ZMod3Engine` and integer 5-cube linear face evaluations

Provides computable ℤ-valued and mod-3-valued 5-cube linear face solvers, `C₂ × C₂` symmetry
permutations (`revMask4`, `antiMask4`), pair-product evaluation, and the verified reflection lemma
connecting `ZMod3Engine.evalFaceMasks` + `ZMod3Engine.row_dot_eq_delta` to the exact integer
defect matrix `defectSymZ` (and `F0` column for degree 4).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify

open Cube MvPolynomial ZMod3Engine

/-! ## Bit-mask encoding of `Vertex 4` and `Vertex 5` -/

/-- Convert a 4-bit mask `0..15` to `Vertex 4`. -/
def maskToV4 (m : Nat) : Vertex 4 := fun i ↦ m.testBit i.val

/-- Convert `Vertex 4` to its 4-bit mask `0..15`. -/
def v4ToMask (v : Vertex 4) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
  (if v 2 then 4 else 0) + (if v 3 then 8 else 0)

theorem v4ToMask_lt (v : Vertex 4) : v4ToMask v < 16 := by
  unfold v4ToMask
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

theorem maskToV4_v4ToMask (v : Vertex 4) : maskToV4 (v4ToMask v) = v := by
  revert v; decide

theorem v4ToMask_maskToV4 (m : Nat) (hm : m < 16) : v4ToMask (maskToV4 m) = m := by
  have : ∀ k : Fin 16, v4ToMask (maskToV4 k.val) = k.val := by decide
  exact this ⟨m, hm⟩

/-- Bit-mask of `Fin.insertNth i b (maskToV4 v)` on the 5-cube. -/
def insertBit5 (v i : Nat) (b : Bool) : Nat :=
  let low := v &&& ((1 <<< i) - 1)
  let high := v >>> i
  low ||| ((if b then 1 else 0) <<< i) ||| (high <<< (i + 1))

/-- Alternating sign `(-1)^popcount(m)` on `0..15` as an integer. -/
def g4MaskZ (m : Nat) : Int :=
  if ((m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)) % 2 == 0 then 1 else -1

theorem g4MaskZ_eq_g4Z (m : Nat) (hm : m < 16) : g4MaskZ m = g4Z (maskToV4 m) := by
  have : ∀ k : Fin 16, g4MaskZ k.val = g4Z (maskToV4 k.val) := by decide
  exact this ⟨m, hm⟩

/-- The 26 initial 5-cube masks (weight ≤ 3) in ascending order. -/
def initMasks5 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28]

/-- Index of a weight ≤ 3 5-cube mask inside `initMasks5` (returns 26 if not initial). -/
def initIdx5 (m : Nat) : Nat :=
  match m with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14
  | 16 => 15 | 17 => 16 | 18 => 17 | 19 => 18 | 20 => 19 | 21 => 20 | 22 => 21
  | 24 => 22 | 25 => 23 | 26 => 24 | 28 => 25
  | _ => 26

/-- Reversal of the 4 bits of a 4-cube mask (`j ↦ 3 - j`). -/
def revMask4 (m : Nat) : Nat :=
  ((m &&& 1) <<< 3) ||| ((m &&& 2) <<< 1) ||| ((m &&& 4) >>> 1) ||| ((m &&& 8) >>> 3)

/-- Antipodal complement of a 4-cube mask (`v ↦ v ⊕ 15`). -/
def antiMask4 (m : Nat) : Nat := m ^^^ 15

theorem revMask4_lt (m : Nat) (hm : m < 16) : revMask4 m < 16 := by
  have : ∀ k : Fin 16, revMask4 k.val < 16 := by decide
  exact this ⟨m, hm⟩

theorem antiMask4_lt (m : Nat) (hm : m < 16) : antiMask4 m < 16 := by
  have : ∀ k : Fin 16, antiMask4 k.val < 16 := by decide
  exact this ⟨m, hm⟩

/-- Apply symmetry `sym ∈ {0=id, 1=rev4, 2=anti4, 3=rev4∘anti4}` to a 4-cube mask. -/
def symMask4 (sym m : Nat) : Nat :=
  match sym with
  | 0 => m
  | 1 => revMask4 m
  | 2 => antiMask4 m
  | _ => revMask4 (antiMask4 m)

/-! ## Computable ℤ-valued and mod-3-valued linear 5-cube faces -/

/-- Exact ℤ-valued alternating linear 5-cube solver from a 26-entry initial point `pt : List Int`.
Returns 10 faces `[l₀..l₄, u₀..u₄]`, each a 16-entry `List Int`. -/
def linLowerFaceZ (pt : List Int) (j : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ pt.getD (initIdx5 (insertBit5 v j false)) 0
  let top := -((List.range 15).foldl (fun acc v ↦ acc + g4MaskZ v * vs.getD v 0) 0)
  vs ++ [top]

def linLowerTopsZ (pt : List Int) : List Int :=
  (List.range 5).map fun j ↦ (linLowerFaceZ pt j).getD 15 0

def linExt1Z (pt : List Int) (lowTops : List Int) (x : Nat) : Int :=
  match x with
  | 30 => lowTops.getD 0 0
  | 29 => lowTops.getD 1 0
  | 27 => lowTops.getD 2 0
  | 23 => lowTops.getD 3 0
  | 15 => lowTops.getD 4 0
  | _ => pt.getD (initIdx5 x) 0

def linUpperFaceZ (pt : List Int) (lowTops : List Int) (i : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ linExt1Z pt lowTops (insertBit5 v i true)
  let top := -((List.range 15).foldl (fun acc v ↦ acc + g4MaskZ v * vs.getD v 0) 0)
  vs ++ [top]

/-- Pack a 16-entry `List Int` modulo 3 into a 32-bit `Nat` (2 bits per vertex, values in `{0,1,2}`). -/
def packFaceMod3 (face : List Int) : Nat :=
  (List.range 16).foldl (fun acc v ↦ acc ||| (((face.getD v 0).emod 3).toNat <<< (2 * v))) 0

theorem faceGet_packFaceMod3 (face : List Int) (v : Nat) (hv : v < 16) :
    ((packFaceMod3 face >>> (2 * v)) &&& 3) = ((face.getD v 0).emod 3).toNat := by
  have hval : ∀ k < 16, ((face.getD k 0).emod 3).toNat < 4 := fun k _ ↦ by
    have h1 : 0 ≤ (face.getD k 0).emod 3 := Int.emod_nonneg _ (by decide)
    have h2 : (face.getD k 0).emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    omega
  have hfold : ∀ (n : Nat), n ≤ 16 →
      ∀ u < 16,
        ((((List.range n).foldl (fun a k ↦ a ||| (((face.getD k 0).emod 3).toNat <<< (2 * k))) 0)
          >>> (2 * u)) &&& 3) =
        if u < n then ((face.getD u 0).emod 3).toNat else 0 := by
    intro n
    induction n with
    | zero => intro _ u _; simp
    | succ n ih =>
      intro hn u hu
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range n).foldl (fun a k ↦ a ||| (((face.getD k 0).emod 3).toNat <<< (2 * k))) 0
      have hprev : ∀ w < 16, ((prev >>> (2 * w)) &&& 3) =
          if w < n then ((face.getD w 0).emod 3).toNat else 0 :=
        ih (by omega)
      set val := ((face.getD n 0).emod 3).toNat
      have hval_lt : val < 4 := hval n (by omega)
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h3 : (3 : Nat).testBit b = decide (b < 2) := by
        rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.testBit_two_pow_sub_one]
      rw [h3]
      by_cases hb2 : b < 2
      · simp only [decide_eq_true hb2, Bool.and_true]
        by_cases hun : u = n
        · subst hun
          have hpn : ((prev >>> (2 * u)) &&& 3) = 0 := by
            rw [hprev u hu, ite_eq_right (lt_irrefl u)]
          have hpb : prev.testBit (2 * u + b) = false := by
            have h0 := congrArg (fun x ↦ x.testBit b) hpn
            rw [Nat.testBit_and, Nat.testBit_shiftRight, h3, decide_eq_true hb2,
              Bool.and_true, Nat.zero_testBit] at h0
            exact h0
          have hge : 2 * u ≤ 2 * u + b := by omega
          have hsub : 2 * u + b - 2 * u = b := by omega
          simp [hpb, hge, hsub, val]
        · have hvb : (decide (2 * n ≤ 2 * u + b) && val.testBit (2 * u + b - 2 * n)) = false := by
            by_cases hge : 2 * n ≤ 2 * u + b
            · have hge2 : 2 ≤ 2 * u + b - 2 * n := by omega
              have hltpow : val < 2 ^ (2 * u + b - 2 * n) :=
                lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hge2)
              have htf : val.testBit (2 * u + b - 2 * n) = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltpow]; rfl
              simp [hge, htf]
            · simp [hge]
          rw [hvb, Bool.or_false]
          have hpb := congrArg (fun x ↦ x.testBit b) (hprev u hu)
          simp only [Nat.testBit_and, Nat.testBit_shiftRight, h3, decide_eq_true hb2,
            Bool.and_true] at hpb
          rw [hpb]
          by_cases hlt : u < n
          · simp [hlt, show u < n + 1 by omega]
          · simp [hlt, show ¬ u < n + 1 by omega]
      · simp only [decide_eq_false hb2, Bool.and_false]
        have hlt_rhs : (if u < n + 1 then ((face.getD u 0).emod 3).toNat else 0) < 4 := by
          split_ifs
          · exact hval u hu
          · decide
        have hltpow : (if u < n + 1 then ((face.getD u 0).emod 3).toNat else 0) < 2 ^ b :=
          lt_of_lt_of_le hlt_rhs (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b by omega))
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltpow]; rfl
  have h0 := hfold 16 le_rfl v hv
  simpa [packFaceMod3, hv] using h0

theorem faceGet_packFaceMod3_lt3 (face : List Int) (v : Nat) (hv : v < 16) :
    ((packFaceMod3 face >>> (2 * v)) &&& 3) < 3 := by
  rw [faceGet_packFaceMod3 face v hv]
  have h1 : 0 ≤ (face.getD v 0).emod 3 := Int.emod_nonneg _ (by decide)
  have h2 : (face.getD v 0).emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem faceGet_packFaceMod3_zmod3 (face : List Int) (v : Nat) (hv : v < 16) :
    (((packFaceMod3 face >>> (2 * v)) &&& 3 : Nat) : ZMod 3) = (face.getD v 0 : ZMod 3) := by
  rw [faceGet_packFaceMod3 face v hv]
  have h1 : 0 ≤ (face.getD v 0).emod 3 := Int.emod_nonneg _ (by decide)
  have hcoe : ((((face.getD v 0).emod 3).toNat : ℤ) : ZMod 3) = ((face.getD v 0).emod 3 : ZMod 3) := by
    rw [Int.toNat_of_nonneg h1]
  rw [← Int.cast_natCast, hcoe]
  exact ZMod.intCast_mod (face.getD v 0) 3

/-! ## Pair-product evaluation and `C₂ × C₂` block evaluation -/

/-- Exact integer evaluation of a pair-product `∏ (a, b), (face[b] - face[a])`. -/
def evalPairsZ (pairs : List (Nat × Nat)) (face : List Int) : Int :=
  (pairs.map fun p ↦ face.getD p.2 0 - face.getD p.1 0).prod

/-- Exact integer evaluation of `P_{eR, eA}(F_pairs)` on `face`. -/
def evalSymPairsZ (eR eA : Int) (pairs : List (Nat × Nat)) (face : List Int) : Int :=
  evalPairsZ pairs face +
  eR * evalPairsZ (pairs.map fun p ↦ (revMask4 p.1, revMask4 p.2)) face +
  eA * evalPairsZ (pairs.map fun p ↦ (antiMask4 p.1, antiMask4 p.2)) face +
  (eR * eA) * evalPairsZ (pairs.map fun p ↦ (revMask4 (antiMask4 p.1), revMask4 (antiMask4 p.2))) face

/-- Exact integer defect `D_d(P_{eR, eA}(F_pairs))(pt, faceIdx)` (`faceIdx ∈ {1, 2, 3, 4}`). -/
def defectSymPairsZ (eR eA : Int) (pairs : List (Nat × Nat)) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  let li := linLowerFaceZ pt faceIdx
  let l0 := linLowerFaceZ pt 0
  let ui := linUpperFaceZ pt lowTops faceIdx
  let u0 := linUpperFaceZ pt lowTops 0
  evalSymPairsZ eR eA pairs li - evalSymPairsZ eR eA pairs l0 -
  evalSymPairsZ eR eA pairs ui + evalSymPairsZ eR eA pairs u0

/-- Exact integer `F0_deg4` evaluation on `face : List Int`, using the identity
`F0(f) = ∑_{|S|=4} (6 g_S + 1)(∑_{v ∈ S} g_v) ∏_{v ∈ S} f_v`. -/
def evalF0FaceMod3 (fBits : Nat) : ZMod 3 :=
  -- mod 3: 6 g_S + 1 = 1, and ∑_{|S|=4} (∑_{v ∈ S} g_v) f_S = e₃ s₁ - e₂ s₂ + e₁ s₃ - s₄
  -- Compute e₁, e₂, e₃ and s₁..s₄ directly in ZMod 3 (16 steps!).
  let rec go (v : Nat) (e1 e2 e3 s1 s2 s3 s4 : ZMod 3) : ZMod 3 :=
    match v with
    | 0 => e3 * s1 - e2 * s2 + e1 * s3 - s4
    | v' + 1 =>
      let fv : ZMod 3 := (((fBits >>> (2 * v')) &&& 3 : Nat) : ZMod 3)
      let gv : ZMod 3 := (g4MaskZ v' : ZMod 3)
      let e3' := e3 + e2 * fv
      let e2' := e2 + e1 * fv
      let e1' := e1 + fv
      let fv2 := fv * fv
      go v' e1' e2' e3' (s1 + gv * fv) (s2 + gv * fv2) (s3 + gv * fv2 * fv) (s4 + gv * fv2 * fv2)
  go 16 0 0 0 0 0 0 0

/-- Slice a `4N`-bit `(hi, lo)` pair into its `sym`-th `N`-bit block (`sym ∈ {0,1,2,3}`). -/
def sliceBS (N sym : Nat) (v : Nat × Nat) : Nat × Nat :=
  let mask := (1 <<< N) - 1
  ((v.1 >>> (sym * N)) &&& mask, (v.2 >>> (sym * N)) &&& mask)

theorem bsValid_sliceBS {N sym : Nat} {v : Nat × Nat} (hv : BSValid (4 * N) v) :
    BSValid N (sliceBS N sym v) := by
  have hmask_lt : ∀ x, (x &&& ((1 <<< N) - 1)) < 1 <<< N := fun x ↦ by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos N)
  refine ⟨hmask_lt _, hmask_lt _, fun k h ↦ ?_⟩
  simp only [sliceBS, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at h
  exact hv.2.2 (sym * N + k) ⟨h.1.1, h.2.1⟩

theorem bsGet_sliceBS {N sym : Nat} {v : Nat × Nat} {k : Nat} (hk : k < N) :
    bsGet (sliceBS N sym v) k = bsGet v (sym * N + k) := by
  simp only [bsGet, bsDigit, sliceBS, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]

/-- Combine the 4 symmetry slices `(0, 1, 2, 3)` of a `4N`-bit face evaluation into an `N`-bit
bit-sliced vector for `(eR, eA)` (`negR = true` means `eR = -1`, `negA = true` means `eA = -1`). -/
def combineSymBS (N : Nat) (negR negA : Bool) (v : Nat × Nat) : Nat × Nat :=
  let mask := (1 <<< N) - 1
  let s0 := sliceBS N 0 v
  let s1 := let x := sliceBS N 1 v; if negR then bsNeg x else x
  let s2 := let x := sliceBS N 2 v; if negA then bsNeg x else x
  let s3 := let x := sliceBS N 3 v; if xor negR negA then bsNeg x else x
  bsAdd mask (bsAdd mask s0 s1) (bsAdd mask s2 s3)

theorem bsValid_combineSymBS {N : Nat} (negR negA : Bool) {v : Nat × Nat}
    (hv : BSValid (4 * N) v) : BSValid N (combineSymBS N negR negA v) := by
  unfold combineSymBS
  have h0 := bsValid_sliceBS (sym := 0) hv
  have h1 : BSValid N (if negR then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) := by
    cases negR <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  have h2 : BSValid N (if negA then bsNeg (sliceBS N 2 v) else sliceBS N 2 v) := by
    cases negA <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  have h3 : BSValid N (if xor negR negA then bsNeg (sliceBS N 3 v) else sliceBS N 3 v) := by
    cases xor negR negA <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  exact bsValid_add (bsValid_add h0 h1) (bsValid_add h2 h3)

theorem bsGet_combineSymBS {N : Nat} (negR negA : Bool) {v : Nat × Nat}
    (hv : BSValid (4 * N) v) {k : Nat} (hk : k < N) :
    bsGet (combineSymBS N negR negA v) k =
      bsGet v k +
      (if negR then (-1 : ZMod 3) else 1) * bsGet v (N + k) +
      (if negA then (-1 : ZMod 3) else 1) * bsGet v (2 * N + k) +
      ((if negR then (-1 : ZMod 3) else 1) * (if negA then (-1 : ZMod 3) else 1)) *
        bsGet v (3 * N + k) := by
  unfold combineSymBS
  have h0 := bsValid_sliceBS (sym := 0) hv
  have h1 : BSValid N (if negR then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) := by
    cases negR <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  have h2 : BSValid N (if negA then bsNeg (sliceBS N 2 v) else sliceBS N 2 v) := by
    cases negA <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  have h3 : BSValid N (if xor negR negA then bsNeg (sliceBS N 3 v) else sliceBS N 3 v) := by
    cases xor negR negA <;> simp [bsValid_sliceBS hv, bsValid_neg (bsValid_sliceBS hv)]
  rw [bsGet_add (bsValid_add h0 h1) (bsValid_add h2 h3) hk,
    bsGet_add h0 h1 hk, bsGet_add h2 h3 hk]
  have hs0 : bsGet (sliceBS N 0 v) k = bsGet v k := by
    simpa using bsGet_sliceBS (N := N) (sym := 0) (v := v) hk
  have hs1 : bsGet (if negR then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) k =
      (if negR then (-1 : ZMod 3) else 1) * bsGet v (N + k) := by
    cases negR <;> simp [bsGet_neg (bsValid_sliceBS hv), bsGet_sliceBS hk]
  have hs2 : bsGet (if negA then bsNeg (sliceBS N 2 v) else sliceBS N 2 v) k =
      (if negA then (-1 : ZMod 3) else 1) * bsGet v (2 * N + k) := by
    cases negA <;> simp [bsGet_neg (bsValid_sliceBS hv), bsGet_sliceBS hk]
  have hs3 : bsGet (if xor negR negA then bsNeg (sliceBS N 3 v) else sliceBS N 3 v) k =
      ((if negR then (-1 : ZMod 3) else 1) * (if negA then (-1 : ZMod 3) else 1)) *
        bsGet v (3 * N + k) := by
    cases negR <;> cases negA <;> simp [bsGet_neg (bsValid_sliceBS hv), bsGet_sliceBS hk]
  rw [hs0, hs1, hs2, hs3]
  ring

/-- Combine the 4 defect faces `(li, l0, ui, u0)` for a row: `li - l0 - ui + u0 (mod 3)`. -/
def combineDefectBS (N : Nat) (li l0 ui u0 : Nat × Nat) : Nat × Nat :=
  let mask := (1 <<< N) - 1
  bsAdd mask (bsAdd mask li (bsNeg l0)) (bsAdd mask (bsNeg ui) u0)

theorem bsValid_combineDefectBS {N : Nat} {li l0 ui u0 : Nat × Nat}
    (hli : BSValid N li) (hl0 : BSValid N l0) (hui : BSValid N ui) (hu0 : BSValid N u0) :
    BSValid N (combineDefectBS N li l0 ui u0) :=
  bsValid_add (bsValid_add hli (bsValid_neg hl0)) (bsValid_add (bsValid_neg hui) hu0)

theorem bsGet_combineDefectBS {N : Nat} {li l0 ui u0 : Nat × Nat}
    (hli : BSValid N li) (hl0 : BSValid N l0) (hui : BSValid N ui) (hu0 : BSValid N u0)
    {k : Nat} (hk : k < N) :
    bsGet (combineDefectBS N li l0 ui u0) k =
      bsGet li k - bsGet l0 k - bsGet ui k + bsGet u0 k := by
  unfold combineDefectBS
  rw [bsGet_add (bsValid_add hli (bsValid_neg hl0)) (bsValid_add (bsValid_neg hui) hu0) hk,
    bsGet_add hli (bsValid_neg hl0) hk, bsGet_add (bsValid_neg hui) hu0 hk,
    bsGet_neg hl0, bsGet_neg hui]
  ring

/-! ## Checking consistency of `pairMasks` against `basis` -/

/-- Check that for every basis index `k < N` and every symmetry `sym ∈ {0..3}`, the `k`-th
`pairList` under `sym` has the exact same canonical unordered pairs as `pms` (with parity in
`flipMask`), and every pair entry is `< 16` with `a ≠ b`.
Done once per block via a fast `rfl` check! -/
def canonicalPairs (pairs : List (Nat × Nat)) : List (Nat × Nat) × Bool :=
  pairs.foldl (fun (acc, flip) (a, b) ↦
    if a < b then ((a, b) :: acc, flip) else ((b, a) :: acc, !flip)) ([], false)

def symPairs (sym : Nat) (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  pairs.map fun (a, b) ↦ (symMask4 sym a, symMask4 sym b)

/-- Verify that `(pms, flipMask)` faithfully encodes all `4 * N` symmetry-images of `basis`
(every mask `< 2^(4N)`, every shift `2*a, 2*b` with `a < b < 16`, and for each `sym, k`, the
product of `(f[b] - f[a])` over `pms` with `flipMask` equals `evalPairsZ (symPairs sym basis[k])`). -/
def checkPairMasks (N : Nat) (basis : List (List (Nat × Nat)))
    (pms : List (Nat × Nat × Nat)) (flipMask : Nat) : Bool :=
  let lim := 1 <<< (4 * N)
  (flipMask < lim) &&
  (pms.all fun (sa, sb, m) ↦ sa % 2 == 0 && sb % 2 == 0 && sa < 32 && sb < 32 && m < lim) &&
  (basis.length == N) &&
  ((List.range 4).all fun sym ↦
    (basis.zipIdx.all fun (pairs, k) ↦
      let bitIdx := sym * N + k
      let sp := symPairs sym pairs
      let cp := canonicalPairs sp
      let canon := cp.1
      let fl := cp.2
      (flipMask.testBit bitIdx == fl) &&
      (sp.all fun (a, b) ↦ a < 16 && b < 16 && a != b) &&
      let fromPms := (pms.filter fun (_, _, m) ↦ m.testBit bitIdx).map fun (sa, sb, _) ↦ (sa / 2, sb / 2)
      (fromPms.length == canon.length) &&
      (canon.all fun p ↦ fromPms.contains p) &&
      (fromPms.all fun p ↦ canon.contains p) &&
      (decide canon.Nodup)))

/-- Soundness of `evalFaceMasks` against `evalPairsZ` via `checkPairMasks`:
if `checkPairMasks N basis pms flipMask = true`, then for EVERY face `face : List Int`,
`sym < 4`, and `k < N`, the `(sym * N + k)`-th entry of
`evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 face) pms 0 flipMask`
equals `(evalPairsZ (symPairs sym (basis.getD k [])) face : ZMod 3)`! -/
theorem evalFaceMasks_eq_evalPairsZ {N : Nat} {basis : List (List (Nat × Nat))}
    {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    (hchk : checkPairMasks N basis pms flipMask = true)
    (face : List Int) (sym : Nat) (hsym : sym < 4) (k : Nat) (hk : k < N) :
    BSValid (4 * N) (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) ∧
    bsGet (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) (sym * N + k) =
      (evalPairsZ (symPairs sym (basis.getD k [])) face : ZMod 3) := by
  simp only [checkPairMasks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hchk
  obtain ⟨⟨⟨hflip_lt, hpms_ok⟩, hblen⟩, hsyms_ok⟩ := hchk
  have hpms_lt : ∀ p ∈ pms, p.2.2 < 1 <<< (4 * N) := fun p hp ↦ (hpms_ok p hp).2
  have hf_lt3 : ∀ p ∈ pms,
      ((packFaceMod3 face >>> p.1) &&& 3) < 3 ∧ ((packFaceMod3 face >>> p.2.1) &&& 3) < 3 := by
    intro ⟨sa, sb, m⟩ hp
    have hok := hpms_ok (sa, sb, m) hp
    have hsa_even : sa % 2 = 0 := hok.1.1.1.1
    have hsb_even : sb % 2 = 0 := hok.1.1.1.2
    have hsa_lt : sa < 32 := hok.1.1.2
    have hsb_lt : sb < 32 := hok.1.2
    rw [show sa = 2 * (sa / 2) by omega, show sb = 2 * (sb / 2) by omega]
    exact ⟨faceGet_packFaceMod3_lt3 face (sa / 2) (by omega),
           faceGet_packFaceMod3_lt3 face (sb / 2) (by omega)⟩
  have hzero_lt : 0 < 1 <<< (4 * N) :=
    Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  obtain ⟨hvalid, hbit⟩ := evalFaceMasks_valid_and_bit (4 * N) (packFaceMod3 face) pms
    hpms_lt hf_lt3 0 flipMask hzero_lt hflip_lt
  refine ⟨hvalid, ?_⟩
  have hbitIdx_lt : sym * N + k < 4 * N := by nlinarith
  rw [hbit (sym * N + k) hbitIdx_lt]
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
  -- Extract the check for `(sym, k)`:
  have hk_len : k < basis.length := hblen.symm ▸ hk
  have hsym_mem : sym ∈ List.range 4 := List.mem_range.mpr hsym
  have hpair_mem : (basis[k], k) ∈ basis.zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨k, by simp [hk_len], ?_⟩
    simp
  have hspec := hsyms_ok sym hsym_mem (basis[k], k) hpair_mem
  have hgetD : basis.getD k [] = basis[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, Option.getD_some]
  rw [hgetD]
  set sp := symPairs sym basis[k]
  set cp := canonicalPairs sp
  have hfl_eq : flipMask.testBit (sym * N + k) = cp.2 := hspec.1.1
  have hlen_eq : ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)).length = cp.1.length := hspec.2.1.1.1
  have hsub1 : ∀ p ∈ cp.1, ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)).contains p = true := hspec.2.1.1.2
  have hsub2 : ∀ p ∈ ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)), cp.1.contains p = true := hspec.2.1.2
  have hnodup_cp : cp.1.Nodup := hspec.2.2
  -- Step 1: Relate `evalPairsZ sp face (mod 3)` to `(if cp.2 then 2 else 1) * prod over cp.1`
  have hcanon_prod : ∀ (ps : List (Nat × Nat)) (acc : List (Nat × Nat)) (fl : Bool),
      ((if (ps.foldl (fun (a, f) (x, y) ↦ if x < y then ((x, y) :: a, f) else ((y, x) :: a, !f)) (acc, fl)).2
          then (2 : ZMod 3) else 1) *
        ((ps.foldl (fun (a, f) (x, y) ↦ if x < y then ((x, y) :: a, f) else ((y, x) :: a, !f)) (acc, fl)).1.map
          fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) =
      ((if fl then (2 : ZMod 3) else 1) *
        (acc.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) *
        (ps.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod := by
    intro ps
    induction ps with
    | nil => intro acc fl; simp
    | cons p rest ih =>
      intro acc fl
      rcases p with ⟨x, y⟩
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        rw [ih ((x, y) :: acc) fl]
        simp only [List.map_cons, List.prod_cons]; ring
      · simp only [hxy, ↓reduceIte]
        rw [ih ((y, x) :: acc) (!fl)]
        simp only [List.map_cons, List.prod_cons]
        have hneg : (face.getD x 0 : ZMod 3) - (face.getD y 0 : ZMod 3) =
            (2 : ZMod 3) * ((face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)) := by
          have h2 : (2 : ZMod 3) = -1 := by decide
          rw [h2]; ring
        have hfl2 : (if !fl then (2 : ZMod 3) else 1) * (2 : ZMod 3) =
            if fl then (2 : ZMod 3) else 1 := by
          cases fl <;> decide
        rw [hneg]
        calc (if !fl then (2 : ZMod 3) else 1) *
              (2 * ((face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)) *
                (acc.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) *
              (rest.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod
            = ((if !fl then (2 : ZMod 3) else 1) * 2) *
                (acc.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod *
                (((face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)) *
                  (rest.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) := by ring
          _ = _ := by rw [hfl2]
  have heval_sp : (evalPairsZ sp face : ZMod 3) =
      (if cp.2 then (2 : ZMod 3) else 1) *
        (cp.1.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod := by
    have h0 := hcanon_prod sp [] false
    simp only [List.map_nil, List.prod_nil, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at h0
    rw [show (evalPairsZ sp face : ZMod 3) =
        (sp.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod by
      simp [evalPairsZ, List.map_map, Function.comp_def]]
    exact h0.symm
  rw [heval_sp]
  have hfl_eq' : flipMask.testBit (sym * N + k) = cp.2 := hfl_eq
  rw [hfl_eq']
  congr 1
  -- Step 2: Relate product over `pms` filtered by `m.testBit bitIdx` to product over `cp.1`
  have hprod_filt : ∀ (ls : List (Nat × Nat × Nat)),
      (∀ p ∈ ls, p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.1 < 32 ∧ p.2.1 < 32) →
      (ls.map fun (sa, sb, m) ↦
        if m.testBit (sym * N + k) then
          ((((packFaceMod3 face >>> sb) &&& 3 : Nat) : ZMod 3) -
            (((packFaceMod3 face >>> sa) &&& 3 : Nat) : ZMod 3))
        else 1).prod =
      (((ls.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map fun (sa, sb, _) ↦
        (sa / 2, sb / 2)).map fun (x, y) ↦
          (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons p rest ih =>
      rcases p with ⟨sa, sb, m⟩
      obtain ⟨hsa2, hsb2, hsa32, hsb32⟩ := hls (sa, sb, m) (by simp)
      dsimp only at hsa2 hsb2 hsa32 hsb32
      have hrest : ∀ q ∈ rest, q.1 % 2 = 0 ∧ q.2.1 % 2 = 0 ∧ q.1 < 32 ∧ q.2.1 < 32 :=
        fun q hq ↦ hls q (by simp [hq])
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      cases hm : m.testBit (sym * N + k)
      · simp [ih hrest]
      · simp only [↓reduceIte, List.map_cons, List.prod_cons]
        rw [ih hrest]
        congr 1
        conv_lhs => rw [show sa = 2 * (sa / 2) by omega, show sb = 2 * (sb / 2) by omega]
        rw [faceGet_packFaceMod3_zmod3 face (sa / 2) (by omega),
          faceGet_packFaceMod3_zmod3 face (sb / 2) (by omega)]
  rw [hprod_filt pms (fun p hp ↦ ⟨(hpms_ok p hp).1.1.1.1, (hpms_ok p hp).1.1.1.2,
    (hpms_ok p hp).1.1.2, (hpms_ok p hp).1.2⟩)]
  -- Now `fromPms` and `cp.1` have the same length, same elements, and `cp.1` is Nodup, so they are Perm!
  set fromPms := (pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map fun (sa, sb, _) ↦ (sa / 2, sb / 2)
  have hperm : fromPms.Perm cp.1 := by
    have hsub_cp : cp.1 ⊆ fromPms := fun p hp ↦ List.contains_iff_mem.mp (hsub1 p hp)
    have hsub_fp : fromPms ⊆ cp.1 := fun p hp ↦ List.contains_iff_mem.mp (hsub2 p hp)
    have hnodup_fp : fromPms.Nodup := by
      have hcard : cp.1.toFinset.card = cp.1.length := List.toFinset_card_of_nodup hnodup_cp
      have heq_fs : fromPms.toFinset = cp.1.toFinset := by
        ext p; simp only [List.mem_toFinset]; exact ⟨fun h ↦ hsub_fp h, fun h ↦ hsub_cp h⟩
      have hdedup_len : fromPms.dedup.length = fromPms.length := by
        rw [← List.card_toFinset, heq_fs, hcard, hlen_eq]
      exact (List.Sublist.eq_of_length (List.dedup_sublist fromPms) hdedup_len) ▸ List.nodup_dedup fromPms
    exact (List.perm_ext_iff_of_nodup hnodup_fp hnodup_cp).mpr fun p ↦ ⟨fun h ↦ hsub_fp h, fun h ↦ hsub_cp h⟩
  exact (hperm.map _).prod_eq

/-! ## Point-chunked block verification -/

/-- Exact sign integer for a boolean negation flag (`false ↦ 1`, `true ↦ -1`). -/
def signInt (neg : Bool) : Int := if neg then -1 else 1

/-- Check a chunk of points `(pt, selectedFaces)` where each entry `(rowIdx, faceIdx, q)` verifies
that row `rowIdx` of `M (mod 3)` times `B` equals `e_{rowIdx}`. -/
def checkPointChunk (N : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat)) (flipMask : Nat)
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
      let row := combineDefectBS N fli fl0 fui fu0
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

/-- Soundness of `checkPointChunk`: every `(rowIdx, faceIdx, q)` in a checked chunk satisfies
`∑ k : Fin N, (defectSymPairsZ eR eA basis[k] pt faceIdx : ZMod 3) * B_{k, j} = δ_{rowIdx, j}`. -/
theorem checkPointChunk_sound {N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hchk : checkPointChunk N negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) (j : Fin N) :
    ∑ k : Fin N,
      ((defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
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
  set row := combineDefectBS N fli fl0 fui fu0
  have hrow_valid : BSValid N row := bsValid_combineDefectBS hli.1 hl0.1 hui.1 hu0.1
  have hdot := row_dot_eq_delta hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hbit := bsGet_combineDefectBS hli.1 hl0.1 hui.1 hu0.1 k.isLt
  rw [hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hui.2 k.val k.isLt, hu0.2 k.val k.isLt] at hbit
  change _ = bsGet row k.val
  rw [hbit]
  simp [defectSymPairsZ, lowTops]

/-- Variant of `checkPointChunk` appending one extra column `N0` evaluated by `evalF0FaceMod3`
(for the degree-4 `(+,+)` block with `N0 = 334`, total `N = 335`). -/
def appendBitMod3 (N0 : Nat) (v : Nat × Nat) (c : ZMod 3) : Nat × Nat :=
  if c.val == 2 then (v.1 ||| (1 <<< N0), v.2)
  else if c.val == 1 then (v.1, v.2 ||| (1 <<< N0))
  else v

theorem bsValid_appendBitMod3 {N0 : Nat} {v : Nat × Nat} (hv : BSValid N0 v) (c : ZMod 3) :
    BSValid (N0 + 1) (appendBitMod3 N0 v c) ∧
    (∀ k < N0, bsGet (appendBitMod3 N0 v c) k = bsGet v k) ∧
    bsGet (appendBitMod3 N0 v c) N0 = c := by
  have hlt1 : ∀ x, x < 1 <<< N0 → x < 1 <<< (N0 + 1) := fun x hx ↦ by
    rw [Nat.shiftLeft_eq, one_mul] at hx ⊢
    calc x < 2 ^ N0 := hx
      _ ≤ 2 ^ (N0 + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hbit_ge : ∀ x k, x < 1 <<< N0 → N0 ≤ k → x.testBit k = false := fun x k hx hk ↦ by
    rw [Nat.shiftLeft_eq, one_mul] at hx
    have hltpow : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltpow]; rfl
  have hbit_pow : ∀ k, (1 <<< N0).testBit k = decide (N0 = k) := fun k ↦ by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have hbor_lt : ∀ x, x < 1 <<< N0 → (x ||| (1 <<< N0)) < 1 <<< (N0 + 1) := fun x hx ↦ by
    have hdiv : (x ||| (1 <<< N0)) / 2 ^ (N0 + 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.testBit_or, hbit_pow,
        hbit_ge x _ hx (by omega)]
      simp [show N0 ≠ t + (N0 + 1) by omega]
    conv_rhs => rw [Nat.shiftLeft_eq, one_mul]
    exact (Nat.div_eq_zero_iff_lt (show 0 < 2 ^ (N0 + 1) from Nat.pos_of_ne_zero (by positivity))).mp hdiv
  have hbit_high : ∀ x, x < 1 <<< N0 → x.testBit N0 = false := fun x hx ↦ hbit_ge x N0 hx le_rfl
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    match c with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; left; rfl
    | ⟨2, _⟩ => right; right; rfl
  rcases hc with rfl | rfl | rfl
  · -- c = 0
    have ha : appendBitMod3 N0 v 0 = v := by simp [appendBitMod3]
    rw [ha]
    refine ⟨⟨hlt1 _ hv.1, hlt1 _ hv.2.1, hv.2.2⟩, fun k _ ↦ rfl, ?_⟩
    simp [bsGet, bsDigit, hbit_high _ hv.1, hbit_high _ hv.2.1]
  · -- c = 1
    have ha : appendBitMod3 N0 v 1 = (v.1, v.2 ||| (1 <<< N0)) := by
      have h1 : (1 : ZMod 3).val = 1 := by decide
      simp [appendBitMod3, h1]
    rw [ha]
    refine ⟨⟨hlt1 _ hv.1, hbor_lt _ hv.2.1, fun k h ↦ ?_⟩, fun k hk ↦ ?_, ?_⟩
    · simp only [Nat.testBit_or, hbit_pow] at h
      by_cases hkn : N0 = k
      · subst hkn; rw [hbit_high _ hv.1] at h; exact Bool.noConfusion h.1
      · simp only [decide_eq_false hkn, Bool.or_false] at h
        exact hv.2.2 k h
    · simp [bsGet, bsDigit, Nat.testBit_or, hbit_pow, show N0 ≠ k by omega]
    · simp [bsGet, bsDigit, Nat.testBit_or, hbit_pow, hbit_high _ hv.1]
  · -- c = 2
    have ha : appendBitMod3 N0 v 2 = (v.1 ||| (1 <<< N0), v.2) := by
      have h2 : (2 : ZMod 3).val = 2 := by decide
      simp [appendBitMod3, h2]
    rw [ha]
    refine ⟨⟨hbor_lt _ hv.1, hlt1 _ hv.2.1, fun k h ↦ ?_⟩, fun k hk ↦ ?_, ?_⟩
    · simp only [Nat.testBit_or, hbit_pow] at h
      by_cases hkn : N0 = k
      · subst hkn; rw [hbit_high _ hv.2.1] at h; exact Bool.noConfusion h.2
      · simp only [decide_eq_false hkn, Bool.or_false] at h
        exact hv.2.2 k h
    · simp [bsGet, bsDigit, Nat.testBit_or, hbit_pow, show N0 ≠ k by omega]
    · simp [bsGet, bsDigit, Nat.testBit_or, hbit_pow]

def checkPointChunkWithF0 (N0 : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat)) (flipMask : Nat)
    (tables : List TriTree) (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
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
    let f0_l0 := evalF0FaceMod3 (packFaceMod3 l0)
    let f0_u0 := evalF0FaceMod3 (packFaceMod3 u0)
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := linLowerFaceZ pt faceIdx
      let ui := linUpperFaceZ pt lowTops faceIdx
      let fli := evalF li
      let fui := evalF ui
      let row0 := combineDefectBS N0 fli fl0 fui fu0
      let f0v := evalF0FaceMod3 (packFaceMod3 li) - f0_l0 -
        evalF0FaceMod3 (packFaceMod3 ui) + f0_u0
      let row := appendBitMod3 N0 row0 f0v
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

/-- Exact integer `F0_deg4` defect at `(pt, faceIdx)` modulo 3. -/
def defectF0Mod3 (pt : List Int) (faceIdx : Nat) : ZMod 3 :=
  let lowTops := linLowerTopsZ pt
  evalF0FaceMod3 (packFaceMod3 (linLowerFaceZ pt faceIdx)) -
  evalF0FaceMod3 (packFaceMod3 (linLowerFaceZ pt 0)) -
  evalF0FaceMod3 (packFaceMod3 (linUpperFaceZ pt lowTops faceIdx)) +
  evalF0FaceMod3 (packFaceMod3 (linUpperFaceZ pt lowTops 0))

theorem checkPointChunkWithF0_sound {N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hchk : checkPointChunkWithF0 N0 negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx faceIdx q : Nat} (hsf : (rowIdx, faceIdx, q) ∈ sfs) (j : Fin (N0 + 1)) :
    ∑ k : Fin (N0 + 1),
      (if k.val < N0 then
        ((defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3)
       else defectF0Mod3 pt faceIdx) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkWithF0, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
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
    have e0 := (h0 k hk).2
    have e1 := (h1 k hk).2
    have e2 := (h2 k hk).2
    have e3 := (h3 k hk).2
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
  set row0 := combineDefectBS N0 fli fl0 fui fu0
  have hrow0_valid : BSValid N0 row0 := bsValid_combineDefectBS hli.1 hl0.1 hui.1 hu0.1
  set f0v := defectF0Mod3 pt faceIdx
  obtain ⟨hrow_valid, hbit_lt, hbit_eq⟩ := bsValid_appendBitMod3 hrow0_valid f0v
  have hdot := row_dot_eq_delta hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change _ = bsGet (appendBitMod3 N0 row0 f0v) k.val
  by_cases hk : k.val < N0
  · rw [ite_eq_left hk, hbit_lt k.val hk]
    have hbit := bsGet_combineDefectBS hli.1 hl0.1 hui.1 hu0.1 hk
    rw [hli.2 k.val hk, hl0.2 k.val hk, hui.2 k.val hk, hu0.2 k.val hk] at hbit
    rw [hbit]; simp [defectSymPairsZ, lowTops]
  · have hk_eq : k.val = N0 := by omega
    rw [ite_eq_right hk, hk_eq, hbit_eq]

/-! ## Multi-chunk block assembler (zero `fin_cases`!) -/

/-- Flatten chunks of `(pt, [(rowIdx, faceIdx, q), ...])` into `(rowIdx, pt, faceIdx, q)`. -/
def flattenChunks (chunks : List (List (List Int × List (Nat × Nat × Nat)))) :
    List (Nat × List Int × Nat × Nat) :=
  chunks.flatMap fun ch ↦ ch.flatMap fun (pt, sfs) ↦ sfs.map fun (r, f, q) ↦ (r, pt, f, q)

/-- Check that `chunks` covers row indices `0, 1, ..., N - 1` in order and every face index is in `1..4`. -/
def checkChunkCoverage (N : Nat) (chunks : List (List (List Int × List (Nat × Nat × Nat)))) : Bool :=
  let flat := flattenChunks chunks
  (flat.map (·.1) == List.range N) &&
  (flat.all fun (_, pt, f, _) ↦ pt.length == 26 && 1 ≤ f && f ≤ 4)

/-- Master block injectivity theorem over ANY `[Field K] [CharZero K]` from chunked `rfl` checks! -/
theorem block_injective_of_chunks {N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunk N negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N, (defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N := by
    have := congrArg List.length hrange
    simpa using this
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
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
    have hdot := checkPointChunk_sound hNpos hN hsmall hpms hb (hchunks ch hch) hpt hsf j
    simpa only [M, B, hpt_eq, hface_eq, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1.1 hok.1.2 hok.2

/-- Exact integer `F0_deg4` evaluation on `face : List Int` (`∑_{|S|=4} (6 g_S + 1)(∑_{v ∈ S} g_v) f_S`). -/
def evalF0FaceZ (face : List Int) : Int :=
  ∑ S ∈ (Finset.range 16).powersetCard 4,
    (6 * (∏ v ∈ S, g4MaskZ v) + 1) * (∑ v ∈ S, g4MaskZ v) * (∏ v ∈ S, face.getD v 0)

/-- Exact integer defect of `F0_deg4` at `(pt, faceIdx)`. -/
def defectF0Z (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerTopsZ pt
  evalF0FaceZ (linLowerFaceZ pt faceIdx) - evalF0FaceZ (linLowerFaceZ pt 0) -
  evalF0FaceZ (linUpperFaceZ pt lowTops faceIdx) + evalF0FaceZ (linUpperFaceZ pt lowTops 0)

theorem evalF0FaceZ_mod3 (face : List Int) :
    (evalF0FaceZ face : ZMod 3) = evalF0FaceMod3 (packFaceMod3 face) := by
  let f : Nat → ZMod 3 := fun v ↦ (face.getD v 0 : ZMod 3)
  let g : Nat → ZMod 3 := fun v ↦ (g4MaskZ v : ZMod 3)
  have hgo : ∀ (n : Nat), n ≤ 16 →
      ∀ (e1 e2 e3 s1 s2 s3 s4 : ZMod 3),
        evalF0FaceMod3.go (packFaceMod3 face) n e1 e2 e3 s1 s2 s3 s4 =
        let E1 := e1 + ∑ v ∈ Finset.range n, f v
        let E2 := e2 + e1 * (∑ v ∈ Finset.range n, f v) +
          ∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, f v
        let E3 := e3 + e2 * (∑ v ∈ Finset.range n, f v) +
          e1 * (∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, f v) +
          ∑ S ∈ (Finset.range n).powersetCard 3, ∏ v ∈ S, f v
        let S1 := s1 + ∑ v ∈ Finset.range n, g v * f v
        let S2 := s2 + ∑ v ∈ Finset.range n, g v * (f v) ^ 2
        let S3 := s3 + ∑ v ∈ Finset.range n, g v * (f v) ^ 3
        let S4 := s4 + ∑ v ∈ Finset.range n, g v * (f v) ^ 4
        E3 * S1 - E2 * S2 + E1 * S3 - S4 := by
    intro n
    induction n with
    | zero =>
      intro _ e1 e2 e3 s1 s2 s3 s4
      have h2 : Finset.powersetCard 2 (∅ : Finset Nat) = ∅ := rfl
      have h3 : Finset.powersetCard 3 (∅ : Finset Nat) = ∅ := rfl
      simp [evalF0FaceMod3.go, h2, h3]
    | succ n ih =>
      intro hn e1 e2 e3 s1 s2 s3 s4
      simp only [evalF0FaceMod3.go]
      rw [ih (by omega)]
      have hfv : (((packFaceMod3 face >>> (2 * n)) &&& 3 : Nat) : ZMod 3) = f n :=
        faceGet_packFaceMod3_zmod3 face n (by omega)
      rw [hfv]
      have hpow2 : (Finset.range (n + 1)).powersetCard 2 =
          (Finset.range n).powersetCard 2 ∪
            ((Finset.range n).powersetCard 1).image (insert n) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image, Finset.subset_iff,
          Finset.mem_range]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases hmem : n ∈ S
          · right
            refine ⟨S.erase n, ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hmem, hcard]⟩,
              Finset.insert_erase hmem⟩
            have hx1 := hsub (Finset.mem_of_mem_erase hx)
            have hxne := Finset.ne_of_mem_erase hx
            omega
          · left
            exact ⟨fun x hx ↦ by have := hsub hx; have : x ≠ n := fun h ↦ hmem (h ▸ hx); omega, hcard⟩
        · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨fun x hx ↦ by have := hsub hx; omega, hcard⟩
          · have hnot : n ∉ T := fun h ↦ by have := hsub h; omega
            refine ⟨fun x hx ↦ ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · omega
            · have := hsub hxT; omega
      have hpow3 : (Finset.range (n + 1)).powersetCard 3 =
          (Finset.range n).powersetCard 3 ∪
            ((Finset.range n).powersetCard 2).image (insert n) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image, Finset.subset_iff,
          Finset.mem_range]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases hmem : n ∈ S
          · right
            refine ⟨S.erase n, ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hmem, hcard]⟩,
              Finset.insert_erase hmem⟩
            have hx1 := hsub (Finset.mem_of_mem_erase hx)
            have hxne := Finset.ne_of_mem_erase hx
            omega
          · left
            exact ⟨fun x hx ↦ by have := hsub hx; have : x ≠ n := fun h ↦ hmem (h ▸ hx); omega, hcard⟩
        · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨fun x hx ↦ by have := hsub hx; omega, hcard⟩
          · have hnot : n ∉ T := fun h ↦ by have := hsub h; omega
            refine ⟨fun x hx ↦ ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · omega
            · have := hsub hxT; omega
      have hsum2 : ∑ S ∈ (Finset.range (n + 1)).powersetCard 2, ∏ v ∈ S, f v =
          (∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, f v) +
            f n * ∑ v ∈ Finset.range n, f v := by
        rw [hpow2, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvne : n ∉ ({v} : Finset Nat) := by simp [show n ≠ v by have := Finset.mem_range.mp hv; omega]
            simp [Finset.prod_insert hvne]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : n ∉ T₁ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₁).1 h); omega
            have h2 : n ∉ T₂ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₂).1 h); omega
            have := congrArg (Finset.erase · n) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          simp only [Finset.mem_image] at hS2
          obtain ⟨T, _, rfl⟩ := hS2
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))
          omega
      have hsum3 : ∑ S ∈ (Finset.range (n + 1)).powersetCard 3, ∏ v ∈ S, f v =
          (∑ S ∈ (Finset.range n).powersetCard 3, ∏ v ∈ S, f v) +
            f n * ∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, f v := by
        rw [hpow3, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hnot : n ∉ T := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 h); omega
            rw [Finset.prod_insert hnot]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : n ∉ T₁ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₁).1 h); omega
            have h2 : n ∉ T₂ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₂).1 h); omega
            have := congrArg (Finset.erase · n) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          simp only [Finset.mem_image] at hS2
          obtain ⟨T, _, rfl⟩ := hS2
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))
          omega
      simp only [Finset.sum_range_succ, hsum2, hsum3]
      ring
  have h16 := hgo 16 le_rfl 0 0 0 0 0 0 0
  simp only [zero_add, zero_mul] at h16
  change (evalF0FaceZ face : ZMod 3) = evalF0FaceMod3.go (packFaceMod3 face) 16 0 0 0 0 0 0 0
  rw [h16]
  have hcomb : ∑ S ∈ (Finset.range 16).powersetCard 4, (∑ v ∈ S, g v) * (∏ v ∈ S, f v) =
      (∑ S ∈ (Finset.range 16).powersetCard 3, ∏ v ∈ S, f v) * (∑ v ∈ Finset.range 16, g v * f v) -
      (∑ S ∈ (Finset.range 16).powersetCard 2, ∏ v ∈ S, f v) * (∑ v ∈ Finset.range 16, g v * f v ^ 2) +
      (∑ v ∈ Finset.range 16, f v) * (∑ v ∈ Finset.range 16, g v * f v ^ 3) -
      (∑ v ∈ Finset.range 16, g v * f v ^ 4) := by
    have herase : ∀ v ∈ Finset.range 16,
        (∑ T ∈ ((Finset.range 16).erase v).powersetCard 3, ∏ u ∈ T, f u) =
        (∑ S ∈ (Finset.range 16).powersetCard 3, ∏ u ∈ S, f u) -
        f v * (∑ S ∈ (Finset.range 16).powersetCard 2, ∏ u ∈ S, f u) +
        f v ^ 2 * (∑ u ∈ Finset.range 16, f u) - f v ^ 3 := by
      intro v hv
      have hsplit : ∀ k, ∑ S ∈ (Finset.range 16).powersetCard (k + 1), ∏ u ∈ S, f u =
          (∑ T ∈ ((Finset.range 16).erase v).powersetCard (k + 1), ∏ u ∈ T, f u) +
          f v * (∑ T ∈ ((Finset.range 16).erase v).powersetCard k, ∏ u ∈ T, f u) := by
        intro k
        have hpart : (Finset.range 16).powersetCard (k + 1) =
            ((Finset.range 16).erase v).powersetCard (k + 1) ∪
              (((Finset.range 16).erase v).powersetCard k).image (insert v) := by
          ext S
          simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hsub, hcard⟩
            by_cases hmem : v ∈ S
            · right
              exact ⟨S.erase v, ⟨Finset.erase_subset_erase v hsub,
                by rw [Finset.card_erase_of_mem hmem, hcard]; simp⟩, Finset.insert_erase hmem⟩
            · left
              exact ⟨Finset.subset_erase.mpr ⟨hsub, hmem⟩, hcard⟩
          · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
            · exact ⟨hsub.trans (Finset.erase_subset v _), hcard⟩
            · have hnot : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
              exact ⟨Finset.insert_subset hv (hsub.trans (Finset.erase_subset v _)),
                by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
        rw [hpart, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hnot : v ∉ T := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
            rw [Finset.prod_insert hnot]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : v ∉ T₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
            have h2 : v ∉ T₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
            have := congrArg (Finset.erase · v) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          simp only [Finset.mem_image] at hS2
          obtain ⟨T, _, rfl⟩ := hS2
          exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self v T))).1 rfl
      have h1 := hsplit 0
      have h2 := hsplit 1
      have h3 := hsplit 2
      have h1' : ∑ u ∈ Finset.range 16, f u = (∑ u ∈ (Finset.range 16).erase v, f u) + f v := by
        rw [← Finset.add_sum_erase _ _ hv, add_comm]
      have h2' : ∑ S ∈ (Finset.range 16).powersetCard 2, ∏ u ∈ S, f u =
          (∑ T ∈ ((Finset.range 16).erase v).powersetCard 2, ∏ u ∈ T, f u) +
          f v * ∑ u ∈ (Finset.range 16).erase v, f u := by
        rw [h2, Finset.powersetCard_one, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
      rw [h3, h2', h1']
      ring
    have hlhs : ∑ S ∈ (Finset.range 16).powersetCard 4, (∑ v ∈ S, g v) * (∏ u ∈ S, f u) =
        ∑ v ∈ Finset.range 16, g v * f v *
          (∑ T ∈ ((Finset.range 16).erase v).powersetCard 3, ∏ u ∈ T, f u) := by
      simp_rw [Finset.sum_mul]
      have hswap : ∑ S ∈ (Finset.range 16).powersetCard 4, ∑ v ∈ S, g v * ∏ u ∈ S, f u =
          ∑ S ∈ (Finset.range 16).powersetCard 4, ∑ v ∈ Finset.range 16,
            if v ∈ S then g v * ∏ u ∈ S, f u else 0 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : ((Finset.range 16).powersetCard 4).filter (fun S ↦ v ∈ S) =
          (((Finset.range 16).erase v).powersetCard 3).image (insert v) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hmem⟩
          exact ⟨S.erase v, ⟨Finset.erase_subset_erase v hsub,
            by rw [Finset.card_erase_of_mem hmem, hcard]⟩, Finset.insert_erase hmem⟩
        · rintro ⟨T, ⟨hsub, hcard⟩, rfl⟩
          have hnot : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
          exact ⟨⟨Finset.insert_subset hv (hsub.trans (Finset.erase_subset v _)),
            by rw [Finset.card_insert_of_notMem hnot, hcard]⟩, Finset.mem_insert_self v T⟩
      rw [hfilt, Finset.sum_image]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hnot : v ∉ T := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
        rw [Finset.prod_insert hnot]; ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : v ∉ T₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
        have h2 : v ∉ T₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
        have := congrArg (Finset.erase · v) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hlhs]
    trans ∑ v ∈ Finset.range 16,
      ((∑ S ∈ (Finset.range 16).powersetCard 3, ∏ u ∈ S, f u) * (g v * f v) -
       (∑ S ∈ (Finset.range 16).powersetCard 2, ∏ u ∈ S, f u) * (g v * f v ^ 2) +
       (∑ u ∈ Finset.range 16, f u) * (g v * f v ^ 3) -
       (g v * f v ^ 4))
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [herase v hv]; ring
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hcomb]
  unfold evalF0FaceZ
  push_cast
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h6 : (6 : ZMod 3) = 0 := by decide
  simp [h6, f, g]

theorem defectF0Z_mod3 (pt : List Int) (faceIdx : Nat) :
    (defectF0Z pt faceIdx : ZMod 3) = defectF0Mod3 pt faceIdx := by
  simp only [defectF0Z, defectF0Mod3, Int.cast_add, Int.cast_sub, evalF0FaceZ_mod3]

/-- Master block injectivity theorem for Degree 4 `(+, +)` (columns `0..N0-1` are symmetrized
pair-products, column `N0` is `F0_deg4`) over ANY `[Field K] [CharZero K]`. -/
theorem block_injective_withF0_of_chunks {N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hcov : checkChunkCoverage (N0 + 1) chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkWithF0 N0 negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K)
         else (defectF0Z pt faceIdx : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 := by
  simp only [checkChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N0 + 1 := by
    have := congrArg List.length hrange
    simpa using this
  let M : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if k.val < N0 then
      defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
    else
      defectF0Z r.2.1 r.2.2.1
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
    have hdot := checkPointChunkWithF0_sound hN0pos hN hsmall hpms hb (hchunks ch hch) hpt hsf j
    have hrew : ∀ k : Fin (N0 + 1), (M i k : ZMod 3) =
        if k.val < N0 then
          ((defectSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : ℤ) : ZMod 3)
        else defectF0Mod3 pt faceIdx := by
      intro k
      dsimp only [M]
      rw [hpt_eq, hface_eq]
      split_ifs
      · rfl
      · exact defectF0Z_mod3 pt faceIdx
    simp_rw [hrew]
    simpa only [B, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    have h0 := hc _ _ hok.1.1 hok.1.2 hok.2
    convert h0 using 2 with k
    simp only [M]
    split_ifs <;> rfl

end IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
