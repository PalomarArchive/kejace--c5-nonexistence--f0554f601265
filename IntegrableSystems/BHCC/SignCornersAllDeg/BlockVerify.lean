module

public import IntegrableSystems.BHCC.SignCornersAllDeg.JetBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-!
# Pure-kernel `ZMod 3` block & degree-2 verification bridge for all mixed sign corners

Reuses `AllMinusAllDeg.ZMod3Engine` (14-bit-lane Four Russians, `evalFaceMasks`, `bsAdd`, `bsNeg`)
and extends it with:
1. 12-bit quotient lane bound (`lane_zmod3_of_quot12`, `row_dot_eq_delta12`), supporting all
   blocks up to `N ≤ 2000` (including the 2-symmetry degree-6 blocks `N = 1848`!).
2. Sign-corner mask encoding `sMask : Nat` (`maskToSign sMask : Fin 4 → Bool`) and exact computable
   `ℤ`-valued linear 5-cube faces `linLowerFaceSignZ`, `linUpperFaceSignZ` proved equal to
   `linLowerS`, `linUpperS`.
3. Pure-kernel `rfl` checkers and soundness theorems for:
   - Degree 2 (`119 × 119` omitting one pair `omitIdx`): `checkDeg2SignChunk`, `deg2Sign_injective_of_chunks`;
   - 2-symmetry (`C₂ = ⟨anti4⟩`) harmonic blocks (`A, Ap, B, Bp, C, D`): `checkPairMasks2`,
     `checkPointChunkSign2`, `block_injective_sign2_of_chunks`, plus `F0_deg4Sign` variant
     `checkPointChunkSign2WithF0`, `block_injective_sign2_withF0_of_chunks`;
   - 4-symmetry (`C₂ × C₂ = ⟨rev4, anti4⟩`) harmonic blocks (`E, Ep`): `checkPointChunkSign4`,
     `block_injective_sign4_of_chunks`, plus `F0_deg4Sign` variant
     `checkPointChunkSign4WithF0`, `block_injective_sign4_withF0_of_chunks`.
4. Algebraic bridge lemmas connecting `antiBasisVec`, `symBasisVec`, `F0_deg4Sign`, and monomial
   pairs `X a * X b` directly to `defectSign (maskToSign sMask)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg

/-! ## Part 1: 12-bit quotient lane bound (`N ≤ 2000`, carry-free in 14-bit lanes) -/

/-- If `q` has every lane `< 4096` (`b = 12`) and `3 * q + (1 <<< (14 * i)) = s`, then for every
`j`, `(lane j s : ZMod 3) = if i = j then 1 else 0`. Since `3 * 4095 + 1 = 12286 < 16384`,
addition is 100% carry-free in 14-bit lanes! -/
theorem lane_zmod3_of_quot12 {N i q s : Nat}
    (hqlt : q < 1 <<< (laneW * N))
    (hqmask : (q &&& repMask (laneMask - ((1 <<< 12) - 1)) N) == 0)
    (heq : 3 * q + (1 <<< (laneW * i)) = s) (j : Nat) :
    ((lane j s : ℕ) : ZMod 3) = if i = j then 1 else 0 := by
  have hqb : LaneBound 4095 q := by
    simpa using laneBound_of_mask (N := N) (b := 12) (by decide) hqlt hqmask
  have h2q : LaneBound 8190 (q + q) := laneBound_add hqb hqb (by decide)
  have h3q : LaneBound 12285 (q + (q + q)) := laneBound_add hqb h2q (by decide)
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

/-- Master row verification lemma with 12-bit quotient lanes (supports all `N ≤ 2000`). -/
theorem row_dot_eq_delta12 {N i hi lo q : Nat} {groups : List (Nat × Nat × Nat × Nat)}
    (hN : N ≤ 4 * groups.length)
    (hsmall : 6 * (4 * groups.length) < laneBase)
    (hb : checkBRowsBound N groups = true)
    (hhi : hi < 1 <<< N) (hlo : lo < 1 <<< N)
    (hqlt : q < 1 <<< (laneW * N))
    (hqmask : (q &&& repMask (laneMask - ((1 <<< 12) - 1)) N) == 0)
    (heq : 3 * q + (1 <<< (laneW * i)) = mulRowFour (buildTables groups) hi lo 0)
    (j : Fin N) :
    ∑ k : Fin N, ((bsDigit hi lo k.val : ℕ) : ZMod 3) *
        ((lane j.val ((flattenGroups groups).getD k.val 0) : ℕ) : ZMod 3) =
      if i = j.val then 1 else 0 := by
  have hlane_eq := lane_zmod3_of_quot12 hqlt hqmask heq j.val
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
    have hlt_bit : ∀ x, x < 1 <<< N → x.testBit k = false := fun x hx ↦ by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hx
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hkge))]; rfl
    simp [bsDigit, hlt_bit hi hhi, hlt_bit lo hlo]
  rw [htail] at hlane_eq
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((bsDigit hi lo k : ℕ) : ZMod 3) *
    ((lane j.val ((flattenGroups groups).getD k 0) : ℕ) : ZMod 3))]
  simpa [Nat.cast_mul] using hlane_eq

/-! ## Part 2: Sign-corner bitmask encoding and computable `ℤ` 5-cube faces -/

/-- Decode a 4-bit `sMask : Nat` into a sign corner `Fin 4 → Bool`. -/
def maskToSign (sMask : Nat) : Fin 4 → Bool := fun k ↦ sMask.testBit k.val

/-- Computable integer `signVal` for coordinate `m` of `sMask`. -/
def signValMaskZ (sMask m : Nat) : Int :=
  if sMask.testBit m then -1 else 1

/-- Computable integer `signGrad` for vertex mask `v ∈ 0..15` at sign corner `sMask`. -/
def signGradMaskZ (sMask v : Nat) : Int :=
  let r0 : Int := if (v &&& 1) == 0 && sMask.testBit 0 then -1 else 1
  let r1 : Int := if (v &&& 2) == 0 && sMask.testBit 1 then -1 else 1
  let r2 : Int := if (v &&& 4) == 0 && sMask.testBit 2 then -1 else 1
  let r3 : Int := if (v &&& 8) == 0 && sMask.testBit 3 then -1 else 1
  r0 * r1 * r2 * r3

theorem signValMaskZ_eq (sMask : Nat) (m : Fin 4) :
    signValMaskZ sMask m.val = signVal (R := ℤ) (maskToSign sMask m) := rfl

theorem signGradMaskZ_eq (sMask : Nat) (v : Nat) (hv : v < 16) :
    signGradMaskZ sMask v = signGrad (R := ℤ) (maskToSign sMask) (maskToV4 v) := by
  have hall : ∀ (sm : Fin 16) (vk : Fin 16),
      signGradMaskZ sm.val vk.val = signGrad (R := ℤ) (maskToSign sm.val) (maskToV4 vk.val) := by
    decide
  have hmod : ∀ k < 4, (sMask % 16).testBit k = sMask.testBit k := fun k hk ↦ by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have h1 : signGradMaskZ sMask v = signGradMaskZ (sMask % 16) v := by
    simp only [signGradMaskZ, hmod 0 (by decide), hmod 1 (by decide), hmod 2 (by decide),
      hmod 3 (by decide)]
  have h2 : maskToSign sMask = maskToSign (sMask % 16) := by
    funext k; exact (hmod k.val k.isLt).symm
  rw [h1, h2]
  exact hall ⟨sMask % 16, Nat.mod_lt _ (by decide)⟩ ⟨v, hv⟩

/-- Computable lower face `j` of the linear 5-cube solution at sign corner `sMask`. -/
def linLowerFaceSignZ (sMask : Nat) (pt : List Int) (j : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ pt.getD (initIdx5 (insertBit5 v j false)) 0
  let top := -((List.range 15).foldl (fun acc v ↦ acc + signGradMaskZ sMask v * vs.getD v 0) 0)
  vs ++ [top]

def linLowerTopsSignZ (sMask : Nat) (pt : List Int) : List Int :=
  (List.range 5).map fun j ↦ (linLowerFaceSignZ sMask pt j).getD 15 0

def linUpperFaceSignZ (sMask : Nat) (pt : List Int) (lowTops : List Int) (i : Nat) : List Int :=
  let vs := (List.range 15).map fun v ↦ linExt1Z pt lowTops (insertBit5 v i true)
  let top := -((List.range 15).foldl (fun acc v ↦ acc + signGradMaskZ sMask v * vs.getD v 0) 0)
  vs ++ [top]

private theorem foldl_add_range_s (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc v ↦ acc + f v) 0 = ∑ v ∈ Finset.range n, f v := by
  have h1 : ∀ (ls : List Nat) (init : Int),
      ls.foldl (fun acc v ↦ acc + f v) init = init + (ls.map f).sum := by
    intro ls; induction ls with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f x)]; ring
  rw [h1, zero_add]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem linLowerFaceSignZ_getD_eq (sMask : Nat) (pt : List Int) (j : Fin 5) (v : Vertex 4) :
    (linLowerFaceSignZ sMask pt j.val).getD (v4ToMask v) 0 =
      linLowerS (maskToSign sMask) (initOfPt pt) j v := by
  have hvs_len : ((List.range 15).map fun u ↦ pt.getD (initIdx5 (insertBit5 u j.val false)) 0).length = 15 := by simp
  have hvs_get : ∀ u < 15,
      ((List.range 15).map fun w ↦ pt.getD (initIdx5 (insertBit5 w j.val false)) 0).getD u 0 =
        pt.getD (initIdx5 (insertBit5 u j.val false)) 0 := fun u hu ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show u < (List.range 15).length by simpa using hu),
      List.getElem_range, Option.map_some, Option.getD_some]
  by_cases hv : v = top4V
  · subst hv
    rw [v4ToMask_top4V]
    unfold linLowerFaceSignZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hvs_len]),
      hvs_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [linLowerS, linSolS_lowerTop, linLowerTopS, foldl_add_range_s]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ maskToV4 u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq; have := congrArg v4ToMask heq
      rw [v4ToMask_maskToV4 u (by omega), v4ToMask_top4V] at this; omega
    · intro u1 hu1 u2 hu2 heq
      have h1 := Finset.mem_range.mp hu1; have h2 := Finset.mem_range.mp hu2
      have := congrArg v4ToMask heq
      rwa [v4ToMask_maskToV4 u1 (by omega), v4ToMask_maskToV4 u2 (by omega)] at this
    · intro w hw
      have hne := (Finset.mem_erase.mp hw).1
      have hlt : v4ToMask w < 15 := by
        have h16 := v4ToMask_lt w
        have hne15 : v4ToMask w ≠ 15 := fun h ↦ hne (by rw [← maskToV4_v4ToMask w, h, maskToV4_15])
        omega
      exact ⟨v4ToMask w, Finset.mem_range.mpr hlt, maskToV4_v4ToMask w⟩
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      have hlt4 : weight (Fin.insertNth j false (maskToV4 u)) < 4 := by
        have : ∀ (k : Fin 15) (j' : Fin 5), weight (Fin.insertNth j' false (maskToV4 k.val)) < 4 := by decide
        exact this ⟨u, hu15⟩ j
      rw [signGradMaskZ_eq sMask u (by omega), hvs_get u hu15, dite_eq_left hlt4]
      dsimp only [initOfPt]
      rw [v5ToMask_insertNth, v4ToMask_maskToV4 u (by omega)]
  · have hlt15 : v4ToMask v < 15 := by
      have h16 := v4ToMask_lt v
      have hne15 : v4ToMask v ≠ 15 := fun h ↦ hv (by rw [← maskToV4_v4ToMask v, h, maskToV4_15])
      omega
    unfold linLowerFaceSignZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hvs_len]; exact hlt15),
      ← List.getD_eq_getElem?_getD, hvs_get (v4ToMask v) hlt15, linLowerS]
    have hlt4 := lower4_of_ne_top j hv
    rw [linSolS_initial _ _ ⟨Fin.insertNth j false v, hlt4⟩]
    dsimp only [initOfPt]; rw [v5ToMask_insertNth]

theorem linLowerTopsSignZ_getD_eq (sMask : Nat) (pt : List Int) (j : Fin 5) :
    (linLowerTopsSignZ sMask pt).getD j.val 0 = linLowerTopS (maskToSign sMask) (initOfPt pt) j := by
  have hget : (linLowerTopsSignZ sMask pt).getD j.val 0 = (linLowerFaceSignZ sMask pt j.val).getD 15 0 := by
    simp only [linLowerTopsSignZ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show j.val < (List.range 5).length by simp),
      List.getElem_range, Option.map_some, Option.getD_some]
  rw [hget, ← v4ToMask_top4V, linLowerFaceSignZ_getD_eq sMask pt j top4V, linLowerS, linSolS_lowerTop]

theorem linExt1SignZ_eq (sMask : Nat) (pt : List Int) (x : Vertex 5) (hx : x ≠ top5V) :
    linExt1Z pt (linLowerTopsSignZ sMask pt) (v5ToMask x) =
      linExt1S (maskToSign sMask) (initOfPt pt) x := by
  rcases weight_cases x with hlt | heq4 | htop
  · have hnotw4 : v5ToMask x ≠ 30 ∧ v5ToMask x ≠ 29 ∧ v5ToMask x ≠ 27 ∧ v5ToMask x ≠ 23 ∧ v5ToMask x ≠ 15 := by
      revert x hlt; decide
    have hmatch : linExt1Z pt (linLowerTopsSignZ sMask pt) (v5ToMask x) = pt.getD (initIdx5 (v5ToMask x)) 0 := by
      unfold linExt1Z; split
      · exfalso; exact hnotw4.1 (by assumption)
      · exfalso; exact hnotw4.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.2.2 (by assumption)
      · rfl
    rw [hmatch, linExt1S_initial _ (initOfPt pt) ⟨x, hlt⟩]; rfl
  · have hmiss : ∀ y : Vertex 5, weight y = 4 →
        (v5ToMask y = 30 ∧ missCoord y = 0) ∨ (v5ToMask y = 29 ∧ missCoord y = 1) ∨
        (v5ToMask y = 27 ∧ missCoord y = 2) ∨ (v5ToMask y = 23 ∧ missCoord y = 3) ∨
        (v5ToMask y = 15 ∧ missCoord y = 4) := by decide
    rw [linExt1S, dite_eq_right (by omega), ite_eq_left heq4]
    rcases hmiss x heq4 with ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ <;>
      (rw [hm, hc, linExt1Z, ← linLowerTopsSignZ_getD_eq]; rfl)
  · exact absurd htop hx

theorem linUpperFaceSignZ_getD_eq (sMask : Nat) (pt : List Int) (i : Fin 5) (v : Vertex 4) :
    (linUpperFaceSignZ sMask pt (linLowerTopsSignZ sMask pt) i.val).getD (v4ToMask v) 0 =
      linUpperS (maskToSign sMask) (initOfPt pt) i v := by
  have hvs_len : ((List.range 15).map fun u ↦
      linExt1Z pt (linLowerTopsSignZ sMask pt) (insertBit5 u i.val true)).length = 15 := by simp
  have hvs_get : ∀ u < 15,
      ((List.range 15).map fun w ↦
        linExt1Z pt (linLowerTopsSignZ sMask pt) (insertBit5 w i.val true)).getD u 0 =
        linExt1Z pt (linLowerTopsSignZ sMask pt) (insertBit5 u i.val true) := fun u hu ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show u < (List.range 15).length by simpa using hu),
      List.getElem_range, Option.map_some, Option.getD_some]
  by_cases hv : v = top4V
  · subst hv
    rw [v4ToMask_top4V]
    unfold linUpperFaceSignZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hvs_len]),
      hvs_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have htop_ins : ∀ i' : Fin 5, Fin.insertNth i' true top4V = top5V := by decide
    rw [linUpperS, htop_ins i, linSolS_top5, ← linUpperTopS_agree _ _ i, linUpperTopS, foldl_add_range_s]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ maskToV4 u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq; have := congrArg v4ToMask heq
      rw [v4ToMask_maskToV4 u (by omega), v4ToMask_top4V] at this; omega
    · intro u1 hu1 u2 hu2 heq
      have h1 := Finset.mem_range.mp hu1; have h2 := Finset.mem_range.mp hu2
      have := congrArg v4ToMask heq
      rwa [v4ToMask_maskToV4 u1 (by omega), v4ToMask_maskToV4 u2 (by omega)] at this
    · intro w hw
      have hne := (Finset.mem_erase.mp hw).1
      have hlt : v4ToMask w < 15 := by
        have h16 := v4ToMask_lt w
        have hne15 : v4ToMask w ≠ 15 := fun h ↦ hne (by rw [← maskToV4_v4ToMask w, h, maskToV4_15])
        omega
      exact ⟨v4ToMask w, Finset.mem_range.mpr hlt, maskToV4_v4ToMask w⟩
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      have hne_top : Fin.insertNth i true (maskToV4 u) ≠ top5V := by
        have : ∀ (k : Fin 15) (i' : Fin 5), Fin.insertNth i' true (maskToV4 k.val) ≠ top5V := by decide
        exact this ⟨u, hu15⟩ i
      rw [signGradMaskZ_eq sMask u (by omega), hvs_get u hu15,
        show insertBit5 u i.val true = v5ToMask (Fin.insertNth i true (maskToV4 u)) by
          rw [v5ToMask_insertNth, v4ToMask_maskToV4 u (by omega)],
        linExt1SignZ_eq sMask pt _ hne_top]
  · have hlt15 : v4ToMask v < 15 := by
      have h16 := v4ToMask_lt v
      have hne15 : v4ToMask v ≠ 15 := fun h ↦ hv (by rw [← maskToV4_v4ToMask v, h, maskToV4_15])
      omega
    unfold linUpperFaceSignZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hvs_len]; exact hlt15),
      ← List.getD_eq_getElem?_getD, hvs_get (v4ToMask v) hlt15, linUpperS]
    have hne_top : Fin.insertNth i true v ≠ top5V := fun h ↦
      hv ((insertNth_eq_top5_iff i true v).1 h).2
    rw [← v5ToMask_insertNth, linExt1SignZ_eq sMask pt _ hne_top]
    rcases weight_cases (Fin.insertNth i true v) with hlt | heq4 | htop
    · rw [linExt1S_initial _ (initOfPt pt) ⟨_, hlt⟩, linSolS_initial _ (initOfPt pt) ⟨_, hlt⟩]
    · rw [eq_insertNth_missCoord _ heq4, linExt1S_lowerTop, linSolS_lowerTop]
    · exact absurd htop hne_top

theorem linLowerS_initOfPtK (K : Type*) [CommRing K] (sMask : Nat) (pt : List Int)
    (j : Fin 5) (v : Vertex 4) :
    linLowerS (maskToSign sMask) (initOfPtK K pt) j v =
      ((linLowerFaceSignZ sMask pt j.val).getD (v4ToMask v) 0 : K) := by
  rw [linLowerFaceSignZ_getD_eq sMask pt j v]
  exact (linLowerS_map (Int.castRingHom K) (maskToSign sMask) (initOfPt pt) j v).symm

theorem linUpperS_initOfPtK (K : Type*) [CommRing K] (sMask : Nat) (pt : List Int)
    (i : Fin 5) (v : Vertex 4) :
    linUpperS (maskToSign sMask) (initOfPtK K pt) i v =
      ((linUpperFaceSignZ sMask pt (linLowerTopsSignZ sMask pt) i.val).getD (v4ToMask v) 0 : K) := by
  rw [linUpperFaceSignZ_getD_eq sMask pt i v]
  exact (linUpperS_map (Int.castRingHom K) (maskToSign sMask) (initOfPt pt) i v).symm

/-! ## Part 3: Chunk coverage for consecutive differences `m ∈ {0, 1, 2, 3}` -/

/-- Check that `chunks` covers row indices `0..N-1` in order with `pt.length = 26` and `m < 4`. -/
def checkChunkCoverage4 (N : Nat) (chunks : List (List (List Int × List (Nat × Nat × Nat)))) : Bool :=
  let flat := flattenChunks chunks
  (flat.map (·.1) == List.range N) &&
  (flat.all fun (_, pt, m, _) ↦ pt.length == 26 && m < 4)

/-- Bit-sliced consecutive defect combiner: `(um - um1) + (if negRm then -(lm - lm1) else (lm - lm1))`. -/
def combineDefectSignBS (N : Nat) (negRm : Bool) (lm lm1 um um1 : Nat × Nat) : Nat × Nat :=
  if negRm then combineDefectBS N um um1 lm lm1
  else combineDefectBS N um um1 lm1 lm

theorem bsValid_combineDefectSignBS {N : Nat} (negRm : Bool) {lm lm1 um um1 : Nat × Nat}
    (hlm : BSValid N lm) (hlm1 : BSValid N lm1) (hum : BSValid N um) (hum1 : BSValid N um1) :
    BSValid N (combineDefectSignBS N negRm lm lm1 um um1) := by
  unfold combineDefectSignBS; cases negRm
  · exact bsValid_combineDefectBS hum hum1 hlm1 hlm
  · exact bsValid_combineDefectBS hum hum1 hlm hlm1

theorem bsGet_combineDefectSignBS {N : Nat} (negRm : Bool) {lm lm1 um um1 : Nat × Nat}
    (hlm : BSValid N lm) (hlm1 : BSValid N lm1) (hum : BSValid N um) (hum1 : BSValid N um1)
    {k : Nat} (hk : k < N) :
    bsGet (combineDefectSignBS N negRm lm lm1 um um1) k =
      (bsGet um k - bsGet um1 k) +
        (if negRm then (-1 : ZMod 3) else 1) * (bsGet lm k - bsGet lm1 k) := by
  unfold combineDefectSignBS; cases negRm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bsGet_combineDefectBS hum hum1 hlm1 hlm hk]; ring
  · simp only [↓reduceIte]
    rw [bsGet_combineDefectBS hum hum1 hlm hlm1 hk]; ring

/-! ## Part 4: `F0_deg4Sign` mod-3 evaluator for arbitrary `sMask` -/

/-- 16-step `ZMod 3` evaluator for `F0_deg4Sign (maskToSign sMask)` on a packed face. -/
def evalF0SignFaceMod3 (sMask fBits : Nat) : ZMod 3 :=
  let rec go (v : Nat) (e1 e2 e3 s1 s2 s3 s4 : ZMod 3) : ZMod 3 :=
    match v with
    | 0 => e3 * s1 - e2 * s2 + e1 * s3 - s4
    | v' + 1 =>
      let fv : ZMod 3 := (((fBits >>> (2 * v')) &&& 3 : Nat) : ZMod 3)
      let gv : ZMod 3 := (signGradMaskZ sMask v' : ZMod 3)
      let e3' := e3 + e2 * fv
      let e2' := e2 + e1 * fv
      let e1' := e1 + fv
      let fv2 := fv * fv
      go v' e1' e2' e3' (s1 + gv * fv) (s2 + gv * fv2) (s3 + gv * fv2 * fv) (s4 + gv * fv2 * fv2)
  go 16 0 0 0 0 0 0 0

/-- Exact integer `F0_deg4Sign` evaluation on `face : List Int`. -/
def evalF0SignFaceZ (sMask : Nat) (face : List Int) : Int :=
  ∑ S ∈ (Finset.range 16).powersetCard 4,
    (6 * (∏ v ∈ S, signGradMaskZ sMask v) + 1) *
      (∑ v ∈ S, signGradMaskZ sMask v) * (∏ v ∈ S, face.getD v 0)

/-- Exact integer consecutive defect of `F0_deg4Sign` at `(pt, m)`. -/
def defectSignF0Z (sMask : Nat) (pt : List Int) (m : Nat) : Int :=
  let lowTops := linLowerTopsSignZ sMask pt
  let lm := linLowerFaceSignZ sMask pt m
  let lm1 := linLowerFaceSignZ sMask pt (m + 1)
  let um := linUpperFaceSignZ sMask pt lowTops m
  let um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
  (evalF0SignFaceZ sMask um - evalF0SignFaceZ sMask um1) +
    signValMaskZ sMask m * (evalF0SignFaceZ sMask lm - evalF0SignFaceZ sMask lm1)

/-- Mod-3 consecutive defect of `F0_deg4Sign` at `(pt, m)`. -/
def defectSignF0Mod3 (sMask : Nat) (pt : List Int) (m : Nat) : ZMod 3 :=
  let lowTops := linLowerTopsSignZ sMask pt
  let lm := linLowerFaceSignZ sMask pt m
  let lm1 := linLowerFaceSignZ sMask pt (m + 1)
  let um := linUpperFaceSignZ sMask pt lowTops m
  let um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
  (evalF0SignFaceMod3 sMask (packFaceMod3 um) - evalF0SignFaceMod3 sMask (packFaceMod3 um1)) +
    (signValMaskZ sMask m : ZMod 3) *
      (evalF0SignFaceMod3 sMask (packFaceMod3 lm) - evalF0SignFaceMod3 sMask (packFaceMod3 lm1))

theorem evalF0SignFaceZ_mod3 (sMask : Nat) (face : List Int) :
    (evalF0SignFaceZ sMask face : ZMod 3) = evalF0SignFaceMod3 sMask (packFaceMod3 face) := by
  let f : Nat → ZMod 3 := fun v ↦ (face.getD v 0 : ZMod 3)
  let g : Nat → ZMod 3 := fun v ↦ (signGradMaskZ sMask v : ZMod 3)
  have hgo : ∀ (n : Nat), n ≤ 16 →
      ∀ (e1 e2 e3 s1 s2 s3 s4 : ZMod 3),
        evalF0SignFaceMod3.go sMask (packFaceMod3 face) n e1 e2 e3 s1 s2 s3 s4 =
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
      simp [evalF0SignFaceMod3.go, h2, h3]
    | succ n ih =>
      intro hn e1 e2 e3 s1 s2 s3 s4
      simp only [evalF0SignFaceMod3.go]
      rw [ih (by omega)]
      have hfv : (((packFaceMod3 face >>> (2 * n)) &&& 3 : Nat) : ZMod 3) = f n :=
        faceGet_packFaceMod3_zmod3 face n (by omega)
      rw [hfv]
      have hsum_step : ∀ k, ∑ S ∈ (Finset.range (n + 1)).powersetCard (k + 1), ∏ v ∈ S, f v =
          (∑ S ∈ (Finset.range n).powersetCard (k + 1), ∏ v ∈ S, f v) +
            f n * ∑ S ∈ (Finset.range n).powersetCard k, ∏ v ∈ S, f v := by
        intro k
        have hpart : (Finset.range (n + 1)).powersetCard (k + 1) =
            (Finset.range n).powersetCard (k + 1) ∪
              ((Finset.range n).powersetCard k).image (insert n) := by
          ext S
          simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
            Finset.subset_iff, Finset.mem_range]
          constructor
          · rintro ⟨hsub, hcard⟩
            by_cases hmem : n ∈ S
            · right
              refine ⟨S.erase n, ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hmem, hcard]; simp⟩,
                Finset.insert_erase hmem⟩
              have := hsub (Finset.mem_of_mem_erase hx); have := Finset.ne_of_mem_erase hx; omega
            · left
              exact ⟨fun x hx ↦ by have := hsub hx; have : x ≠ n := fun h ↦ hmem (h ▸ hx); omega, hcard⟩
          · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
            · exact ⟨fun x hx ↦ by have := hsub hx; omega, hcard⟩
            · have hnot : n ∉ T := fun h ↦ by have := hsub h; omega
              refine ⟨fun x hx ↦ ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
              rcases Finset.mem_insert.mp hx with rfl | hxT
              · omega
              · have := hsub hxT; omega
        rw [hpart, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hnot : n ∉ T := fun h ↦ by
              have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 h); omega
            rw [Finset.prod_insert hnot]
          · intro T1 hT1 T2 hT2 heq
            have h1 : n ∉ T1 := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT1).1 h); omega
            have h2 : n ∉ T2 := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT2).1 h); omega
            have := congrArg (Finset.erase · n) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))
          omega
      have hsum2 : ∑ S ∈ (Finset.range (n + 1)).powersetCard 2, ∏ v ∈ S, f v =
          (∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, f v) +
            f n * ∑ v ∈ Finset.range n, f v := by
        rw [hsum_step 1, Finset.powersetCard_one, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
      have hsum3 := hsum_step 2
      simp only [Finset.sum_range_succ, hsum2, hsum3]
      ring
  have h16 := hgo 16 le_rfl 0 0 0 0 0 0 0
  simp only [zero_add, zero_mul] at h16
  change (evalF0SignFaceZ sMask face : ZMod 3) =
    evalF0SignFaceMod3.go sMask (packFaceMod3 face) 16 0 0 0 0 0 0 0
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
            · right; exact ⟨S.erase v, ⟨Finset.erase_subset_erase v hsub,
                by rw [Finset.card_erase_of_mem hmem, hcard]; simp⟩, Finset.insert_erase hmem⟩
            · left; exact ⟨Finset.subset_erase.mpr ⟨hsub, hmem⟩, hcard⟩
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
          · intro T1 hT1 T2 hT2 heq
            have h1 : v ∉ T1 := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT1).1 h)).1 rfl
            have h2 : v ∉ T2 := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT2).1 h)).1 rfl
            have := congrArg (Finset.erase · v) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self v T))).1 rfl
      have h2 := hsplit 1
      have h3 := hsplit 2
      have h1' : ∑ u ∈ Finset.range 16, f u = (∑ u ∈ (Finset.range 16).erase v, f u) + f v := by
        rw [← Finset.add_sum_erase _ _ hv, add_comm]
      have h2' : ∑ S ∈ (Finset.range 16).powersetCard 2, ∏ u ∈ S, f u =
          (∑ T ∈ ((Finset.range 16).erase v).powersetCard 2, ∏ u ∈ T, f u) +
          f v * ∑ u ∈ (Finset.range 16).erase v, f u := by
        rw [h2, Finset.powersetCard_one, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
      rw [h3, h2', h1']; ring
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
      · intro T1 hT1 T2 hT2 heq
        have h1 : v ∉ T1 := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT1).1 h)).1 rfl
        have h2 : v ∉ T2 := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT2).1 h)).1 rfl
        have := congrArg (Finset.erase · v) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hlhs]
    trans ∑ v ∈ Finset.range 16,
      ((∑ S ∈ (Finset.range 16).powersetCard 3, ∏ u ∈ S, f u) * (g v * f v) -
       (∑ S ∈ (Finset.range 16).powersetCard 2, ∏ u ∈ S, f u) * (g v * f v ^ 2) +
       (∑ u ∈ Finset.range 16, f u) * (g v * f v ^ 3) - (g v * f v ^ 4))
    · refine Finset.sum_congr rfl fun v hv ↦ by rw [herase v hv]; ring
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hcomb]
  unfold evalF0SignFaceZ
  push_cast
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h6 : (6 : ZMod 3) = 0 := by decide
  simp [h6, f, g]

theorem defectSignF0Z_mod3 (sMask : Nat) (pt : List Int) (m : Nat) :
    (defectSignF0Z sMask pt m : ZMod 3) = defectSignF0Mod3 sMask pt m := by
  simp only [defectSignF0Z, defectSignF0Mod3, Int.cast_add, Int.cast_sub, Int.cast_mul,
    evalF0SignFaceZ_mod3]

/-! ## Part 5: 2-symmetry (`C₂ = ⟨anti4⟩`) bit-sliced verifier (`A, Ap, B, Bp, C, D`) -/

/-- Apply 2-symmetry `sym ∈ {0 = id, 1 = anti4}` to a 4-cube mask. -/
def symMask2 (sym m : Nat) : Nat :=
  match sym with
  | 0 => m
  | _ => antiMask4 m

def symPairs2 (sym : Nat) (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  pairs.map fun (a, b) ↦ (symMask2 sym a, symMask2 sym b)

/-- Exact integer evaluation of `(1 + eA · anti4)(F_pairs)` on `face`. -/
def evalAntiPairsZ (eA : Int) (pairs : List (Nat × Nat)) (face : List Int) : Int :=
  evalPairsZ pairs face + eA * evalPairsZ (pairs.map fun p ↦ (antiMask4 p.1, antiMask4 p.2)) face

/-- Exact integer consecutive defect of `(1 + eA · anti4)(F_pairs)` at `(sMask, pt, m)`. -/
def defectSignAntiPairsZ (sMask : Nat) (eA : Int) (pairs : List (Nat × Nat))
    (pt : List Int) (m : Nat) : Int :=
  let lowTops := linLowerTopsSignZ sMask pt
  let lm := linLowerFaceSignZ sMask pt m
  let lm1 := linLowerFaceSignZ sMask pt (m + 1)
  let um := linUpperFaceSignZ sMask pt lowTops m
  let um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
  (evalAntiPairsZ eA pairs um - evalAntiPairsZ eA pairs um1) +
    signValMaskZ sMask m * (evalAntiPairsZ eA pairs lm - evalAntiPairsZ eA pairs lm1)

/-- Combine the 2 slices `(0 = id, 1 = anti4)` of a `2N`-bit face evaluation into an `N`-bit vector. -/
def combineAntiBS (N : Nat) (negA : Bool) (v : Nat × Nat) : Nat × Nat :=
  let mask := (1 <<< N) - 1
  let s0 := sliceBS N 0 v
  let s1 := let x := sliceBS N 1 v; if negA then bsNeg x else x
  bsAdd mask s0 s1

theorem bsValid_sliceBS2 {N sym : Nat} {v : Nat × Nat} (hv : BSValid (2 * N) v) :
    BSValid N (sliceBS N sym v) := by
  have hmask_lt : ∀ x, (x &&& ((1 <<< N) - 1)) < 1 <<< N := fun x ↦ by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos N)
  refine ⟨hmask_lt _, hmask_lt _, fun k h ↦ ?_⟩
  simp only [sliceBS, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at h
  exact hv.2.2 (sym * N + k) ⟨h.1.1, h.2.1⟩

theorem bsValid_combineAntiBS {N : Nat} (negA : Bool) {v : Nat × Nat}
    (hv : BSValid (2 * N) v) : BSValid N (combineAntiBS N negA v) := by
  unfold combineAntiBS
  have h0 := bsValid_sliceBS2 (sym := 0) hv
  have h1 : BSValid N (if negA then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) := by
    cases negA <;> simp [bsValid_sliceBS2 hv, bsValid_neg (bsValid_sliceBS2 hv)]
  exact bsValid_add h0 h1

theorem bsGet_combineAntiBS {N : Nat} (negA : Bool) {v : Nat × Nat}
    (hv : BSValid (2 * N) v) {k : Nat} (hk : k < N) :
    bsGet (combineAntiBS N negA v) k =
      bsGet v k + (if negA then (-1 : ZMod 3) else 1) * bsGet v (N + k) := by
  unfold combineAntiBS
  have h0 := bsValid_sliceBS2 (sym := 0) hv
  have h1 : BSValid N (if negA then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) := by
    cases negA <;> simp [bsValid_sliceBS2 hv, bsValid_neg (bsValid_sliceBS2 hv)]
  rw [bsGet_add h0 h1 hk]
  have hs0 : bsGet (sliceBS N 0 v) k = bsGet v k := by
    simpa using bsGet_sliceBS (N := N) (sym := 0) (v := v) hk
  have hs1 : bsGet (if negA then bsNeg (sliceBS N 1 v) else sliceBS N 1 v) k =
      (if negA then (-1 : ZMod 3) else 1) * bsGet v (N + k) := by
    cases negA <;> simp [bsGet_neg (bsValid_sliceBS2 hv), bsGet_sliceBS hk]
  rw [hs0, hs1]

/-- Verify that `(pms, flipMask)` faithfully encodes both `sym ∈ {0, 1}` images of `basis`. -/
def checkPairMasks2 (N : Nat) (basis : List (List (Nat × Nat)))
    (pms : List (Nat × Nat × Nat)) (flipMask : Nat) : Bool :=
  let lim := 1 <<< (2 * N)
  (flipMask < lim) &&
  (pms.all fun (sa, sb, m) ↦ sa % 2 == 0 && sb % 2 == 0 && sa < 32 && sb < 32 && m < lim) &&
  (basis.length == N) &&
  ((List.range 2).all fun sym ↦
    (basis.zipIdx.all fun (pairs, k) ↦
      let bitIdx := sym * N + k
      let sp := symPairs2 sym pairs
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

theorem evalFaceMasks_eq_evalPairsZ2 {N : Nat} {basis : List (List (Nat × Nat))}
    {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    (hchk : checkPairMasks2 N basis pms flipMask = true)
    (face : List Int) (sym : Nat) (hsym : sym < 2) (k : Nat) (hk : k < N) :
    BSValid (2 * N) (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) ∧
    bsGet (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) (sym * N + k) =
      (evalPairsZ (symPairs2 sym (basis.getD k [])) face : ZMod 3) := by
  simp only [checkPairMasks2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hchk
  obtain ⟨⟨⟨hflip_lt, hpms_ok⟩, hblen⟩, hsyms_ok⟩ := hchk
  have hpms_lt : ∀ p ∈ pms, p.2.2 < 1 <<< (2 * N) := fun p hp ↦ (hpms_ok p hp).2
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
  have hzero_lt : 0 < 1 <<< (2 * N) :=
    Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  obtain ⟨hvalid, hbit⟩ := evalFaceMasks_valid_and_bit (2 * N) (packFaceMod3 face) pms
    hpms_lt hf_lt3 0 flipMask hzero_lt hflip_lt
  refine ⟨hvalid, ?_⟩
  have hbitIdx_lt : sym * N + k < 2 * N := by nlinarith
  rw [hbit (sym * N + k) hbitIdx_lt]
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
  have hk_len : k < basis.length := hblen.symm ▸ hk
  have hsym_mem : sym ∈ List.range 2 := List.mem_range.mpr hsym
  have hpair_mem : (basis[k], k) ∈ basis.zipIdx := by
    rw [List.mem_iff_getElem]; refine ⟨k, by simp [hk_len], by simp⟩
  have hspec := hsyms_ok sym hsym_mem (basis[k], k) hpair_mem
  have hgetD : basis.getD k [] = basis[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, Option.getD_some]
  rw [hgetD]
  set sp := symPairs2 sym basis[k]
  set cp := canonicalPairs sp
  have hfl_eq : flipMask.testBit (sym * N + k) = cp.2 := hspec.1.1
  have hlen_eq : ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)).length = cp.1.length := hspec.2.1.1.1
  have hsub1 : ∀ p ∈ cp.1, ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)).contains p = true := hspec.2.1.1.2
  have hsub2 : ∀ p ∈ ((pms.filter fun (_, _, m) ↦ m.testBit (sym * N + k)).map
      fun (sa, sb, _) ↦ (sa / 2, sb / 2)), cp.1.contains p = true := hspec.2.1.2
  have hnodup_cp : cp.1.Nodup := hspec.2.2
  have hcanon_prod : ∀ (ps : List (Nat × Nat)) (acc : List (Nat × Nat)) (fl : Bool),
      ((if (ps.foldl (fun (a, f) (x, y) ↦ if x < y then ((x, y) :: a, f) else ((y, x) :: a, !f)) (acc, fl)).2
          then (2 : ZMod 3) else 1) *
        ((ps.foldl (fun (a, f) (x, y) ↦ if x < y then ((x, y) :: a, f) else ((y, x) :: a, !f)) (acc, fl)).1.map
          fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) =
      ((if fl then (2 : ZMod 3) else 1) *
        (acc.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod) *
        (ps.map fun (x, y) ↦ (face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)).prod := by
    intro ps; induction ps with
    | nil => intro acc fl; simp
    | cons p rest ih =>
      intro acc fl; rcases p with ⟨x, y⟩
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]; rw [ih ((x, y) :: acc) fl]; simp only [List.map_cons, List.prod_cons]; ring
      · simp only [hxy, ↓reduceIte]; rw [ih ((y, x) :: acc) (!fl)]; simp only [List.map_cons, List.prod_cons]
        have hneg : (face.getD x 0 : ZMod 3) - (face.getD y 0 : ZMod 3) =
            (2 : ZMod 3) * ((face.getD y 0 : ZMod 3) - (face.getD x 0 : ZMod 3)) := by
          have h2 : (2 : ZMod 3) = -1 := by decide
          rw [h2]; ring
        have hfl2 : (if !fl then (2 : ZMod 3) else 1) * (2 : ZMod 3) =
            if fl then (2 : ZMod 3) else 1 := by cases fl <;> decide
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
  rw [heval_sp, hfl_eq]; congr 1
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
    intro ls hls; induction ls with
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
        rw [ih hrest]; congr 1
        conv_lhs => rw [show sa = 2 * (sa / 2) by omega, show sb = 2 * (sb / 2) by omega]
        rw [faceGet_packFaceMod3_zmod3 face (sa / 2) (by omega),
          faceGet_packFaceMod3_zmod3 face (sb / 2) (by omega)]
  rw [hprod_filt pms (fun p hp ↦ ⟨(hpms_ok p hp).1.1.1.1, (hpms_ok p hp).1.1.1.2,
    (hpms_ok p hp).1.1.2, (hpms_ok p hp).1.2⟩)]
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

/-- Check a chunk of points for a 2-symmetry (`anti4`) harmonic block at sign corner `sMask`. -/
def checkPointChunkSign2 (sMask N : Nat) (negA : Bool) (pms : List (Nat × Nat × Nat))
    (flipMask : Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let allOnes2 := (1 <<< (2 * N)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 12) - 1)) N
  let evalF := fun face ↦
    combineAntiBS N negA (evalFaceMasks allOnes2 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsSignZ sMask pt
    let ls := (List.range 5).map fun j ↦ evalF (linLowerFaceSignZ sMask pt j)
    let us := (List.range 5).map fun i ↦ evalF (linUpperFaceSignZ sMask pt lowTops i)
    sfs.all fun (rowIdx, m, q) ↦
      let row := combineDefectSignBS N (sMask.testBit m)
        (ls.getD m (0, 0)) (ls.getD (m + 1) (0, 0))
        (us.getD m (0, 0)) (us.getD (m + 1) (0, 0))
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

private theorem list_getD_range_map {α : Type*} (n : Nat) (f : Nat → α) (d : α) (k : Nat) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show k < (List.range n).length by simpa using hk),
    List.getElem_range, Option.map_some, Option.getD_some]

theorem checkPointChunkSign2_sound {sMask N : Nat} {negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks2 N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hchk : checkPointChunkSign2 sMask N negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx m q : Nat} (hsf : (rowIdx, m, q) ∈ sfs) (hm : m < 4) (j : Fin N) :
    ∑ k : Fin N,
      ((defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkSign2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hchk (pt, sfs) hmem (rowIdx, m, q) hsf
  have hface : ∀ face : List Int,
      let v := combineAntiBS N negA (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 face) pms 0 flipMask)
      BSValid N v ∧ ∀ k < N,
        bsGet v k = (evalAntiPairsZ (signInt negA) (basis.getD k []) face : ZMod 3) := by
    intro face
    have h0 := evalFaceMasks_eq_evalPairsZ2 hpms face 0 (by decide)
    have h1 := evalFaceMasks_eq_evalPairsZ2 hpms face 1 (by decide)
    have hv2 : BSValid (2 * N) (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 face) pms 0 flipMask) :=
      (h0 0 hNpos).1
    refine ⟨bsValid_combineAntiBS negA hv2, fun k hk ↦ ?_⟩
    rw [bsGet_combineAntiBS negA hv2 hk]
    have e0 := (h0 k hk).2; have e1 := (h1 k hk).2
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e0 e1
    rw [e0, e1]
    simp only [evalAntiPairsZ, symPairs2, symMask2, signInt, Int.cast_add, Int.cast_mul]
    cases negA <;> simp
  set lowTops := linLowerTopsSignZ sMask pt
  rw [list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega)] at heq
  set flm := combineAntiBS N negA (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt m)) pms 0 flipMask)
  set flm1 := combineAntiBS N negA (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt (m + 1))) pms 0 flipMask)
  set fum := combineAntiBS N negA (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops m)) pms 0 flipMask)
  set fum1 := combineAntiBS N negA (evalFaceMasks ((1 <<< (2 * N)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops (m + 1))) pms 0 flipMask)
  have hlm := hface (linLowerFaceSignZ sMask pt m)
  have hlm1 := hface (linLowerFaceSignZ sMask pt (m + 1))
  have hum := hface (linUpperFaceSignZ sMask pt lowTops m)
  have hum1 := hface (linUpperFaceSignZ sMask pt lowTops (m + 1))
  set row := combineDefectSignBS N (sMask.testBit m) flm flm1 fum fum1
  have hrow_valid : BSValid N row := bsValid_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1
  have hdot := row_dot_eq_delta12 hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hbit := bsGet_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1 k.isLt
  rw [hlm.2 k.val k.isLt, hlm1.2 k.val k.isLt, hum.2 k.val k.isLt, hum1.2 k.val k.isLt] at hbit
  change _ = bsGet row k.val
  rw [hbit]
  simp only [defectSignAntiPairsZ, signValMaskZ, lowTops, Int.cast_add, Int.cast_sub, Int.cast_mul]
  cases sMask.testBit m <;> simp

/-- Master 2-symmetry harmonic block injectivity theorem over ANY `[Field K] [CharZero K]`. -/
theorem block_injective_sign2_of_chunks {sMask N : Nat} {negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks2 N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkChunkCoverage4 N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkSign2 sMask N negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin N, (defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  simp only [checkChunkCoverage4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N := by have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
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
    have hok := hvalid_rows r hr_mem
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, m, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hm_eq : flat[i.val].2.2.1 = m := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hm_lt : m < 4 := by rw [← hm_eq]; exact hok.2
    have hdot := checkPointChunkSign2_sound hNpos hN hsmall hpms hb (hchunks ch hch) hpt hsf hm_lt j
    simpa only [M, B, hpt_eq, hm_eq, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1 hok.2

/-- 2-symmetry chunk checker with `F0_deg4Sign` appended as column `N0`. -/
def checkPointChunkSign2WithF0 (sMask N0 : Nat) (negA : Bool) (pms : List (Nat × Nat × Nat))
    (flipMask : Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := N0 + 1
  let allOnes2 := (1 <<< (2 * N0)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 12) - 1)) N
  let evalF := fun face ↦
    combineAntiBS N0 negA (evalFaceMasks allOnes2 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsSignZ sMask pt
    let lFaces := (List.range 5).map fun j ↦ linLowerFaceSignZ sMask pt j
    let uFaces := (List.range 5).map fun i ↦ linUpperFaceSignZ sMask pt lowTops i
    let ls := lFaces.map evalF
    let us := uFaces.map evalF
    let f0l := lFaces.map fun f ↦ evalF0SignFaceMod3 sMask (packFaceMod3 f)
    let f0u := uFaces.map fun f ↦ evalF0SignFaceMod3 sMask (packFaceMod3 f)
    sfs.all fun (rowIdx, m, q) ↦
      let row0 := combineDefectSignBS N0 (sMask.testBit m)
        (ls.getD m (0, 0)) (ls.getD (m + 1) (0, 0))
        (us.getD m (0, 0)) (us.getD (m + 1) (0, 0))
      let f0v := (f0u.getD m 0 - f0u.getD (m + 1) 0) +
        (signValMaskZ sMask m : ZMod 3) * (f0l.getD m 0 - f0l.getD (m + 1) 0)
      let row := appendBitMod3 N0 row0 f0v
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem checkPointChunkSign2WithF0_sound {sMask N0 : Nat} {negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks2 N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hchk : checkPointChunkSign2WithF0 sMask N0 negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx m q : Nat} (hsf : (rowIdx, m, q) ∈ sfs) (hm : m < 4) (j : Fin (N0 + 1)) :
    ∑ k : Fin (N0 + 1),
      (if k.val < N0 then
        ((defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3)
       else defectSignF0Mod3 sMask pt m) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkSign2WithF0, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.map_map] at hchk
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hchk (pt, sfs) hmem (rowIdx, m, q) hsf
  have hface : ∀ face : List Int,
      let v := combineAntiBS N0 negA (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 face) pms 0 flipMask)
      BSValid N0 v ∧ ∀ k < N0,
        bsGet v k = (evalAntiPairsZ (signInt negA) (basis.getD k []) face : ZMod 3) := by
    intro face
    have h0 := evalFaceMasks_eq_evalPairsZ2 hpms face 0 (by decide)
    have h1 := evalFaceMasks_eq_evalPairsZ2 hpms face 1 (by decide)
    have hv2 : BSValid (2 * N0) (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 face) pms 0 flipMask) :=
      (h0 0 hN0pos).1
    refine ⟨bsValid_combineAntiBS negA hv2, fun k hk ↦ ?_⟩
    rw [bsGet_combineAntiBS negA hv2 hk]
    have e0 := (h0 k hk).2; have e1 := (h1 k hk).2
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e0 e1
    rw [e0, e1]
    simp only [evalAntiPairsZ, symPairs2, symMask2, signInt, Int.cast_add, Int.cast_mul]
    cases negA <;> simp
  set lowTops := linLowerTopsSignZ sMask pt
  rw [list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega)] at heq
  dsimp only [Function.comp_def] at heq
  set flm := combineAntiBS N0 negA (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt m)) pms 0 flipMask)
  set flm1 := combineAntiBS N0 negA (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt (m + 1))) pms 0 flipMask)
  set fum := combineAntiBS N0 negA (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops m)) pms 0 flipMask)
  set fum1 := combineAntiBS N0 negA (evalFaceMasks ((1 <<< (2 * N0)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops (m + 1))) pms 0 flipMask)
  have hlm := hface (linLowerFaceSignZ sMask pt m)
  have hlm1 := hface (linLowerFaceSignZ sMask pt (m + 1))
  have hum := hface (linUpperFaceSignZ sMask pt lowTops m)
  have hum1 := hface (linUpperFaceSignZ sMask pt lowTops (m + 1))
  set row0 := combineDefectSignBS N0 (sMask.testBit m) flm flm1 fum fum1
  have hrow0_valid : BSValid N0 row0 := bsValid_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1
  set f0v := defectSignF0Mod3 sMask pt m
  obtain ⟨hrow_valid, hbit_lt, hbit_eq⟩ := bsValid_appendBitMod3 hrow0_valid f0v
  have hdot := row_dot_eq_delta12 hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change _ = bsGet (appendBitMod3 N0 row0 f0v) k.val
  by_cases hk : k.val < N0
  · rw [ite_eq_left hk, hbit_lt k.val hk]
    have hbit := bsGet_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1 hk
    rw [hlm.2 k.val hk, hlm1.2 k.val hk, hum.2 k.val hk, hum1.2 k.val hk] at hbit
    rw [hbit]
    simp only [defectSignAntiPairsZ, signValMaskZ, lowTops, Int.cast_add, Int.cast_sub, Int.cast_mul]
    cases sMask.testBit m <;> simp
  · have hk_eq : k.val = N0 := by omega
    rw [ite_eq_right hk, hk_eq, hbit_eq]

theorem block_injective_sign2_withF0_of_chunks {sMask N0 : Nat} {negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks2 N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hcov : checkChunkCoverage4 (N0 + 1) chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkSign2WithF0 sMask N0 negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : K)
         else (defectSignF0Z sMask pt m : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 := by
  simp only [checkChunkCoverage4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N0 + 1 := by have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if k.val < N0 then
      defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
    else
      defectSignF0Z sMask r.2.1 r.2.2.1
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
    have hok := hvalid_rows r hr_mem
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, m, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hm_eq : flat[i.val].2.2.1 = m := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hm_lt : m < 4 := by rw [← hm_eq]; exact hok.2
    have hdot := checkPointChunkSign2WithF0_sound hN0pos hN hsmall hpms hb (hchunks ch hch) hpt hsf hm_lt j
    have hrew : ∀ k : Fin (N0 + 1), (M i k : ZMod 3) =
        if k.val < N0 then
          ((defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3)
        else defectSignF0Mod3 sMask pt m := by
      intro k; dsimp only [M]; rw [hpt_eq, hm_eq]
      split_ifs
      · rfl
      · exact defectSignF0Z_mod3 sMask pt m
    simp_rw [hrew]
    simpa only [B, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    have h0 := hc _ _ hok.1 hok.2
    convert h0 using 2 with k
    simp only [M]; split_ifs <;> rfl

/-! ## Part 6: 4-symmetry (`C₂ × C₂ = ⟨rev4, anti4⟩`) bit-sliced verifier (`E`, `Ep`) -/

/-- Exact integer consecutive defect of `P_{eR, eA}(F_pairs)` at `(sMask, pt, m)`. -/
def defectSignSymPairsZ (sMask : Nat) (eR eA : Int) (pairs : List (Nat × Nat))
    (pt : List Int) (m : Nat) : Int :=
  let lowTops := linLowerTopsSignZ sMask pt
  let lm := linLowerFaceSignZ sMask pt m
  let lm1 := linLowerFaceSignZ sMask pt (m + 1)
  let um := linUpperFaceSignZ sMask pt lowTops m
  let um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
  (evalSymPairsZ eR eA pairs um - evalSymPairsZ eR eA pairs um1) +
    signValMaskZ sMask m * (evalSymPairsZ eR eA pairs lm - evalSymPairsZ eR eA pairs lm1)

def checkPointChunkSign4 (sMask N : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat))
    (flipMask : Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let allOnes4 := (1 <<< (4 * N)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 12) - 1)) N
  let evalF := fun face ↦
    combineSymBS N negR negA (evalFaceMasks allOnes4 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsSignZ sMask pt
    let ls := (List.range 5).map fun j ↦ evalF (linLowerFaceSignZ sMask pt j)
    let us := (List.range 5).map fun i ↦ evalF (linUpperFaceSignZ sMask pt lowTops i)
    sfs.all fun (rowIdx, m, q) ↦
      let row := combineDefectSignBS N (sMask.testBit m)
        (ls.getD m (0, 0)) (ls.getD (m + 1) (0, 0))
        (us.getD m (0, 0)) (us.getD (m + 1) (0, 0))
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem checkPointChunkSign4_sound {sMask N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hchk : checkPointChunkSign4 sMask N negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx m q : Nat} (hsf : (rowIdx, m, q) ∈ sfs) (hm : m < 4) (j : Fin N) :
    ∑ k : Fin N,
      ((defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkSign4, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hchk (pt, sfs) hmem (rowIdx, m, q) hsf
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
    have e0 := (h0 k hk).2; have e1 := (h1 k hk).2; have e2 := (h2 k hk).2; have e3 := (h3 k hk).2
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e0 e1
    rw [e0, e1, e2, e3]
    simp only [evalSymPairsZ, symPairs, symMask4, signInt, Int.cast_add, Int.cast_mul]
    cases negR <;> cases negA <;> simp
  set lowTops := linLowerTopsSignZ sMask pt
  rw [list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega)] at heq
  set flm := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt m)) pms 0 flipMask)
  set flm1 := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt (m + 1))) pms 0 flipMask)
  set fum := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops m)) pms 0 flipMask)
  set fum1 := combineSymBS N negR negA (evalFaceMasks ((1 <<< (4 * N)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops (m + 1))) pms 0 flipMask)
  have hlm := hface (linLowerFaceSignZ sMask pt m)
  have hlm1 := hface (linLowerFaceSignZ sMask pt (m + 1))
  have hum := hface (linUpperFaceSignZ sMask pt lowTops m)
  have hum1 := hface (linUpperFaceSignZ sMask pt lowTops (m + 1))
  set row := combineDefectSignBS N (sMask.testBit m) flm flm1 fum fum1
  have hrow_valid : BSValid N row := bsValid_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1
  have hdot := row_dot_eq_delta12 hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hbit := bsGet_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1 k.isLt
  rw [hlm.2 k.val k.isLt, hlm1.2 k.val k.isLt, hum.2 k.val k.isLt, hum1.2 k.val k.isLt] at hbit
  change _ = bsGet row k.val
  rw [hbit]
  simp only [defectSignSymPairsZ, signValMaskZ, lowTops, Int.cast_add, Int.cast_sub, Int.cast_mul]
  cases sMask.testBit m <;> simp

theorem block_injective_sign4_of_chunks {sMask N : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hNpos : 0 < N)
    (hN : N ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N basis pms flipMask = true)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkChunkCoverage4 N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkSign4 sMask N negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin N, (defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  simp only [checkChunkCoverage4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N := by have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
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
    have hok := hvalid_rows r hr_mem
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, m, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hm_eq : flat[i.val].2.2.1 = m := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hm_lt : m < 4 := by rw [← hm_eq]; exact hok.2
    have hdot := checkPointChunkSign4_sound hNpos hN hsmall hpms hb (hchunks ch hch) hpt hsf hm_lt j
    simpa only [M, B, hpt_eq, hm_eq, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1 hok.2

def checkPointChunkSign4WithF0 (sMask N0 : Nat) (negR negA : Bool) (pms : List (Nat × Nat × Nat))
    (flipMask : Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := N0 + 1
  let allOnes4 := (1 <<< (4 * N0)) - 1
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 12) - 1)) N
  let evalF := fun face ↦
    combineSymBS N0 negR negA (evalFaceMasks allOnes4 (packFaceMod3 face) pms 0 flipMask)
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsSignZ sMask pt
    let lFaces := (List.range 5).map fun j ↦ linLowerFaceSignZ sMask pt j
    let uFaces := (List.range 5).map fun i ↦ linUpperFaceSignZ sMask pt lowTops i
    let ls := lFaces.map evalF
    let us := uFaces.map evalF
    let f0l := lFaces.map fun f ↦ evalF0SignFaceMod3 sMask (packFaceMod3 f)
    let f0u := uFaces.map fun f ↦ evalF0SignFaceMod3 sMask (packFaceMod3 f)
    sfs.all fun (rowIdx, m, q) ↦
      let row0 := combineDefectSignBS N0 (sMask.testBit m)
        (ls.getD m (0, 0)) (ls.getD (m + 1) (0, 0))
        (us.getD m (0, 0)) (us.getD (m + 1) (0, 0))
      let f0v := (f0u.getD m 0 - f0u.getD (m + 1) 0) +
        (signValMaskZ sMask m : ZMod 3) * (f0l.getD m 0 - f0l.getD (m + 1) 0)
      let row := appendBitMod3 N0 row0 f0v
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem checkPointChunkSign4WithF0_sound {sMask N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunk : List (List Int × List (Nat × Nat × Nat))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hchk : checkPointChunkSign4WithF0 sMask N0 negR negA pms flipMask (buildTables bGroups) chunk = true)
    {pt : List Int} {sfs : List (Nat × Nat × Nat)} (hmem : (pt, sfs) ∈ chunk)
    {rowIdx m q : Nat} (hsf : (rowIdx, m, q) ∈ sfs) (hm : m < 4) (j : Fin (N0 + 1)) :
    ∑ k : Fin (N0 + 1),
      (if k.val < N0 then
        ((defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3)
       else defectSignF0Mod3 sMask pt m) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : ℕ) : ZMod 3) =
      if rowIdx = j.val then 1 else 0 := by
  simp only [checkPointChunkSign4WithF0, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.map_map] at hchk
  obtain ⟨⟨hqlt, hqmask⟩, heq⟩ := hchk (pt, sfs) hmem (rowIdx, m, q) hsf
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
  set lowTops := linLowerTopsSignZ sMask pt
  rw [list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
    list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega)] at heq
  dsimp only [Function.comp_def] at heq
  set flm := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt m)) pms 0 flipMask)
  set flm1 := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linLowerFaceSignZ sMask pt (m + 1))) pms 0 flipMask)
  set fum := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops m)) pms 0 flipMask)
  set fum1 := combineSymBS N0 negR negA (evalFaceMasks ((1 <<< (4 * N0)) - 1) (packFaceMod3 (linUpperFaceSignZ sMask pt lowTops (m + 1))) pms 0 flipMask)
  have hlm := hface (linLowerFaceSignZ sMask pt m)
  have hlm1 := hface (linLowerFaceSignZ sMask pt (m + 1))
  have hum := hface (linUpperFaceSignZ sMask pt lowTops m)
  have hum1 := hface (linUpperFaceSignZ sMask pt lowTops (m + 1))
  set row0 := combineDefectSignBS N0 (sMask.testBit m) flm flm1 fum fum1
  have hrow0_valid : BSValid N0 row0 := bsValid_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1
  set f0v := defectSignF0Mod3 sMask pt m
  obtain ⟨hrow_valid, hbit_lt, hbit_eq⟩ := bsValid_appendBitMod3 hrow0_valid f0v
  have hdot := row_dot_eq_delta12 hN hsmall hb hrow_valid.1 hrow_valid.2.1 hqlt
    (beq_iff_eq.mpr hqmask) heq j
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change _ = bsGet (appendBitMod3 N0 row0 f0v) k.val
  by_cases hk : k.val < N0
  · rw [ite_eq_left hk, hbit_lt k.val hk]
    have hbit := bsGet_combineDefectSignBS (sMask.testBit m) hlm.1 hlm1.1 hum.1 hum1.1 hk
    rw [hlm.2 k.val hk, hlm1.2 k.val hk, hum.2 k.val hk, hum1.2 k.val hk] at hbit
    rw [hbit]
    simp only [defectSignSymPairsZ, signValMaskZ, lowTops, Int.cast_add, Int.cast_sub, Int.cast_mul]
    cases sMask.testBit m <;> simp
  · have hk_eq : k.val = N0 := by omega
    rw [ite_eq_right hk, hk_eq, hbit_eq]

theorem block_injective_sign4_withF0_of_chunks {sMask N0 : Nat} {negR negA : Bool}
    {basis : List (List (Nat × Nat))} {pms : List (Nat × Nat × Nat)} {flipMask : Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN0pos : 0 < N0)
    (hN : N0 + 1 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hpms : checkPairMasks N0 basis pms flipMask = true)
    (hb : checkBRowsBound (N0 + 1) bGroups = true)
    (hcov : checkChunkCoverage4 (N0 + 1) chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPointChunkSign4WithF0 sMask N0 negR negA pms flipMask (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : K)
         else (defectSignF0Z sMask pt m : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 := by
  simp only [checkChunkCoverage4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = N0 + 1 := by have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if k.val < N0 then
      defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) r.2.1 r.2.2.1
    else
      defectSignF0Z sMask r.2.1 r.2.2.1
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
    have hok := hvalid_rows r hr_mem
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, m, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hm_eq : flat[i.val].2.2.1 = m := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hm_lt : m < 4 := by rw [← hm_eq]; exact hok.2
    have hdot := checkPointChunkSign4WithF0_sound hN0pos hN hsmall hpms hb (hchunks ch hch) hpt hsf hm_lt j
    have hrew : ∀ k : Fin (N0 + 1), (M i k : ZMod 3) =
        if k.val < N0 then
          ((defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : ℤ) : ZMod 3)
        else defectSignF0Mod3 sMask pt m := by
      intro k; dsimp only [M]; rw [hpt_eq, hm_eq]
      split_ifs
      · rfl
      · exact defectSignF0Z_mod3 sMask pt m
    simp_rw [hrew]
    simpa only [B, hrow_eq, Fin.ext_iff] using hdot
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    have h0 := hc _ _ hok.1 hok.2
    convert h0 using 2 with k
    simp only [M]; split_ifs <;> rfl

/-! ## Part 7: Degree-2 `119 × 119` checker for any sign corner `sMask` and omitted pair `omitIdx` -/

/-- The 119 unordered pairs obtained by deleting index `omitIdx` from `allPairs16`. -/
def depPairsSign16 (omitIdx : Nat) : List (Nat × Nat) :=
  allPairs16.eraseIdx omitIdx

theorem depPairsSign16_length {omitIdx : Nat} (ho : omitIdx < 120) :
    (depPairsSign16 omitIdx).length = 119 := by
  unfold depPairsSign16
  rw [List.length_eraseIdx_of_lt (by rw [allPairs16_length]; exact ho), allPairs16_length]

/-- Exact integer consecutive defect of a degree-2 monomial `X_a X_b` at `(sMask, pt, m)`. -/
def defectSignPairZ (sMask a b : Nat) (pt : List Int) (m : Nat) : Int :=
  let lowTops := linLowerTopsSignZ sMask pt
  let lm := linLowerFaceSignZ sMask pt m
  let lm1 := linLowerFaceSignZ sMask pt (m + 1)
  let um := linUpperFaceSignZ sMask pt lowTops m
  let um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
  (um.getD a 0 * um.getD b 0 - um1.getD a 0 * um1.getD b 0) +
    signValMaskZ sMask m * (lm.getD a 0 * lm.getD b 0 - lm1.getD a 0 * lm1.getD b 0)

def buildDeg2SignRowBSGo (rm : Int) (lm lm1 um um1 : List Int) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat × Nat
  | [], _, hi, lo => (hi, lo)
  | (a, b) :: rest, k, hi, lo =>
    let v : Int := ((um.getD a 0 * um.getD b 0 - um1.getD a 0 * um1.getD b 0) +
      rm * (lm.getD a 0 * lm.getD b 0 - lm1.getD a 0 * lm1.getD b 0)).emod 3
    if v == 2 then buildDeg2SignRowBSGo rm lm lm1 um um1 rest (k + 1) (hi ||| (1 <<< k)) lo
    else if v == 1 then buildDeg2SignRowBSGo rm lm lm1 um um1 rest (k + 1) hi (lo ||| (1 <<< k))
    else buildDeg2SignRowBSGo rm lm lm1 um um1 rest (k + 1) hi lo

def buildDeg2SignRowBS (omitIdx : Nat) (rm : Int) (lm lm1 um um1 : List Int) : Nat × Nat :=
  buildDeg2SignRowBSGo rm lm lm1 um um1 (depPairsSign16 omitIdx) 0 0 0

private theorem buildDeg2SignRowBSGo_sound (rm : Int) (lm lm1 um um1 : List Int) :
    ∀ (ls : List (Nat × Nat)) (k hi lo : Nat),
      hi < 1 <<< k → lo < 1 <<< k → (∀ j, ¬ (hi.testBit j = true ∧ lo.testBit j = true)) →
      let res := buildDeg2SignRowBSGo rm lm lm1 um um1 ls k hi lo
      res.1 < 1 <<< (k + ls.length) ∧ res.2 < 1 <<< (k + ls.length) ∧
      (∀ j, ¬ (res.1.testBit j = true ∧ res.2.testBit j = true)) ∧
      (∀ t < ls.length, bsGet res (k + t) =
        let p := ls.getD t (0, 0)
        (((um.getD p.1 0 * um.getD p.2 0 - um1.getD p.1 0 * um1.getD p.2 0) +
          rm * (lm.getD p.1 0 * lm.getD p.2 0 - lm1.getD p.1 0 * lm1.getD p.2 0) : Int) : ZMod 3)) ∧
      (∀ j < k, bsGet res j = bsGet (hi, lo) j) := by
  intro ls; induction ls with
  | nil =>
    intro k hi lo h1 h2 h3
    simp only [buildDeg2SignRowBSGo, List.length_nil, Nat.add_zero]
    exact ⟨h1, h2, h3, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), fun _ _ ↦ trivial⟩
  | cons p rest ih =>
    intro k hi lo h1 h2 h3
    rcases p with ⟨a, b⟩
    simp only [buildDeg2SignRowBSGo, List.length_cons]
    set valInt : Int := (um.getD a 0 * um.getD b 0 - um1.getD a 0 * um1.getD b 0) +
      rm * (lm.getD a 0 * lm.getD b 0 - lm1.getD a 0 * lm1.getD b 0)
    set v : Int := valInt.emod 3
    have hv0 : 0 ≤ v := Int.emod_nonneg _ (by decide)
    have hv3 : v < 3 := Int.emod_lt_of_pos _ (by decide)
    have hv_mod : (v : ZMod 3) = (valInt : ZMod 3) := ZMod.intCast_mod valInt 3
    have hstep : ∀ (hi' lo' : Nat),
        (hi', lo') = appendBitMod3 k (hi, lo) (valInt : ZMod 3) →
        let res := buildDeg2SignRowBSGo rm lm lm1 um um1 rest (k + 1) hi' lo'
        res.1 < 1 <<< (k + (rest.length + 1)) ∧ res.2 < 1 <<< (k + (rest.length + 1)) ∧
        (∀ j, ¬ (res.1.testBit j = true ∧ res.2.testBit j = true)) ∧
        (∀ t < rest.length + 1, bsGet res (k + t) =
          let q := ((a, b) :: rest).getD t (0, 0)
          (((um.getD q.1 0 * um.getD q.2 0 - um1.getD q.1 0 * um1.getD q.2 0) +
            rm * (lm.getD q.1 0 * lm.getD q.2 0 - lm1.getD q.1 0 * lm1.getD q.2 0) : Int) : ZMod 3)) ∧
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
        | zero => simp only [Nat.add_zero, List.getD_cons_zero]; rw [rj k (by omega), hkeq]
        | succ t' =>
          have hkt : k + (t' + 1) = (k + 1) + t' := by omega
          rw [hkt, rt t' (by omega)]; simp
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
      exact hstep hi (lo ||| (1 <<< k)) (by rw [appendBitMod3, hzm]; simp [show (1 : ZMod 3).val = 1 from rfl])
    · have hzm : (valInt : ZMod 3) = 2 := by rw [← hv_mod, hv_eq]; rfl
      simp only [hv_eq, show ((2 : Int) == 2) = true by decide, ↓reduceIte]
      exact hstep (hi ||| (1 <<< k)) lo (by rw [appendBitMod3, hzm]; simp [show (2 : ZMod 3).val = 2 from rfl])

def checkDeg2SignChunk (sMask omitIdx : Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 119
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 12) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerTopsSignZ sMask pt
    let ls := (List.range 5).map fun j ↦ linLowerFaceSignZ sMask pt j
    let us := (List.range 5).map fun i ↦ linUpperFaceSignZ sMask pt lowTops i
    sfs.all fun (rowIdx, m, q) ↦
      let row := buildDeg2SignRowBS omitIdx (signValMaskZ sMask m)
        (ls.getD m []) (ls.getD (m + 1) [])
        (us.getD m []) (us.getD (m + 1) [])
      (q < qLim) && ((q &&& qMask) == 0) &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

theorem deg2Sign_injective_of_chunks {sMask omitIdx : Nat} (ho : omitIdx < 120)
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : 119 ≤ 4 * bGroups.length)
    (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 119 bGroups = true)
    (hcov : checkChunkCoverage4 119 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg2SignChunk sMask omitIdx (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin 119 → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      (∑ k : Fin 119,
        let pq := (depPairsSign16 omitIdx).getD k.val (0, 0)
        (defectSignPairZ sMask pq.1 pq.2 pt m : K) * c k) = 0) :
    ∀ k : Fin 119, c k = 0 := by
  simp only [checkChunkCoverage4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid_rows⟩ := hcov
  set flat := flattenChunks chunks
  have hlen : flat.length = 119 := by have := congrArg List.length hrange; simpa using this
  let M : Matrix (Fin 119) (Fin 119) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    let pq := (depPairsSign16 omitIdx).getD k.val (0, 0)
    defectSignPairZ sMask pq.1 pq.2 r.2.1 r.2.2.1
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
    have hok := hvalid_rows r hr_mem
    simp only [flat, flattenChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, m, q⟩, hsf, heq⟩ := hr_mem
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hm_eq : flat[i.val].2.2.1 = m := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    have hm_lt : m < 4 := by rw [← hm_eq]; exact hok.2
    have hchk := hchunks ch hch
    simp only [checkDeg2SignChunk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    obtain ⟨⟨hqlt, hqmask⟩, heq_dot⟩ := hchk (pt, sfs) hpt (rowIdx, m, q) hsf
    set lowTops := linLowerTopsSignZ sMask pt
    rw [list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega),
      list_getD_range_map 5 _ _ m (by omega), list_getD_range_map 5 _ _ (m + 1) (by omega)] at heq_dot
    set lm := linLowerFaceSignZ sMask pt m
    set lm1 := linLowerFaceSignZ sMask pt (m + 1)
    set um := linUpperFaceSignZ sMask pt lowTops m
    set um1 := linUpperFaceSignZ sMask pt lowTops (m + 1)
    obtain ⟨h1, h2, _, hget, _⟩ := buildDeg2SignRowBSGo_sound (signValMaskZ sMask m) lm lm1 um um1
      (depPairsSign16 omitIdx) 0 0 0 (by decide) (by decide) (fun _ h ↦ by simp at h)
    rw [Nat.zero_add, depPairsSign16_length ho] at h1 h2
    have hdot := row_dot_eq_delta12 hN hsmall hb h1 h2 hqlt (beq_iff_eq.mpr hqmask) heq_dot j
    have htarget : (if i = j then (1 : ZMod 3) else 0) = if rowIdx = j.val then 1 else 0 := by
      simp only [hrow_eq, Fin.ext_iff]
    rw [htarget, ← hdot]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine congrArg (· * B k j) ?_
    have hgk := hget k.val (by rw [depPairsSign16_length ho]; exact k.isLt)
    rw [Nat.zero_add] at hgk
    dsimp only [M]; rw [hpt_eq, hm_eq]
    simpa only [bsGet, defectSignPairZ, lowTops, lm, lm1, um, um1] using hgk.symm
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows (flat[i.val]'hi_lt) (List.getElem_mem hi_lt)
    exact hc _ _ hok.1 hok.2

/-! ## Part 8: Algebraic bridges (`antiBasisVec`, `symBasisVec`, `F0_deg4Sign`, degree-2 pairs) -/

/-- `C₂`-symmetrized (`id + eA · anti4`) harmonic basis vector in `V d K`. -/
noncomputable def antiBasisVec {K : Type*} [CommRing K] (d : ℕ) (negA : Bool)
    (ps : List (Nat × Nat)) : V d K :=
  let v0 : V d K := ofMvPoly d (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)))
  v0 + (signInt negA : K) • actAnti4 d v0

theorem actAnti4_antiBasisVec {K : Type*} [CommRing K] (d : ℕ) (negA : Bool)
    (ps : List (Nat × Nat)) :
    actAnti4 d (antiBasisVec (K := K) d negA ps) =
      (signInt negA : K) • antiBasisVec d negA ps := by
  unfold antiBasisVec
  simp only [map_add, map_smul, actAnti4_actAnti4]
  cases negA <;> simp [signInt, add_comm]

private theorem nodup_of_eraseDups_length_s (l : List Nat) (h : l.eraseDups.length = l.length) :
    l.Nodup := by
  have hloop : ∀ (xs acc : List Nat),
      (List.eraseDupsBy.loop (· == ·) xs acc).length ≤ xs.length + acc.length ∧
      ((List.eraseDupsBy.loop (· == ·) xs acc).length = xs.length + acc.length →
        xs.Nodup ∧ ∀ x ∈ xs, x ∉ acc) := by
    intro xs; induction xs with
    | nil => intro acc; simp [List.eraseDupsBy.loop.eq_1]
    | cons a rest ih =>
      intro acc; rw [List.eraseDupsBy.loop.eq_2]
      by_cases hmem : acc.any (fun b ↦ a == b) = true
      · simp only [hmem]; have h1 := (ih acc).1
        refine ⟨by simp; omega, fun heq ↦ by simp only [List.length_cons] at heq; omega⟩
      · have hf : acc.any (fun b ↦ a == b) = false := Bool.eq_false_iff.mpr hmem
        simp only [hf]; have ⟨hle, himp⟩ := ih (a :: acc)
        refine ⟨by simp at hle ⊢; omega, fun heq ↦ ?_⟩
        have heq' : (List.eraseDupsBy.loop (· == ·) rest (a :: acc)).length =
            rest.length + (a :: acc).length := by simp only [List.length_cons] at heq ⊢; omega
        obtain ⟨hnod, hnot⟩ := himp heq'
        have ha_not_acc : a ∉ acc := fun ha ↦
          hmem (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true _⟩)
        refine ⟨List.nodup_cons.mpr ⟨fun ha_rest ↦ hnot a ha_rest (List.mem_cons_self ..), hnod⟩,
          fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact ha_not_acc
        · exact fun hx_acc ↦ hnot x hx_rest (List.mem_cons_of_mem a hx_acc)
  exact ((hloop l []).2 (by simpa [List.eraseDups, List.eraseDupsBy] using h)).1

private theorem pairProd_nodup_v4 (d : ℕ) (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16) :
    ((ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]).Nodup := by
  have hflat_len : (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * (d + 1) := by
    have : ∀ ls : List (Nat × Nat), (ls.flatMap fun p ↦ [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [this, hlen]
  have hnodup_nat : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup :=
    nodup_of_eraseDups_length_s _ (by rw [hnodup, hflat_len])
  have heq : ∀ ls : List (Nat × Nat),
      ((ls.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]) =
      (ls.flatMap fun p ↦ [p.1, p.2]).map maskToV4 := fun ls ↦ by
    induction ls with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]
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

theorem antiBasisVec_mem_ker_delta {K : Type*} [CommRing K] {d : ℕ} (negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16) :
    antiBasisVec (K := K) (d + 1) negA ps ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hv0 : ofMvPoly (d + 1) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) ∈
      LinearMap.ker (deltaStep d (R := K)) :=
    ofMvPoly_pairProdPoly_mem_ker_deltaStep _ (by simp [hlen]) (pairProd_nodup_v4 d ps hlen hnodup hlt)
  unfold antiBasisVec
  refine Submodule.add_mem _ hv0 (Submodule.smul_mem _ _ ?_)
  rw [LinearMap.mem_ker, deltaStep_actAnti4, LinearMap.mem_ker.mp hv0, map_zero]

private theorem eval_pairProd_eq_evalPairsZ {K : Type*} [CommRing K]
    (qs : List (Nat × Nat)) (hq : ∀ p ∈ qs, p.1 < 16 ∧ p.2 < 16)
    (face : List Int) (f : Vertex 4 → K) (hf : ∀ v, f v = (face.getD (v4ToMask v) 0 : K)) :
    eval f (pairProdPoly (R := K) (qs.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
      (evalPairsZ qs face : K) := by
  unfold pairProdPoly evalPairsZ
  simp only [map_list_prod, List.map_map, Int.cast_list_prod]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  simp only [Function.comp_def, map_sub, eval_X, hf,
    v4ToMask_maskToV4 p.1 (hq p hp).1, v4ToMask_maskToV4 p.2 (hq p hp).2]
  push_cast; rfl

theorem defectSign_antiBasisVec_eq {K : Type*} [CommRing K] {d : ℕ} (sMask : Nat) (negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16)
    (pt : List Int) (m : Fin 4) :
    defectSign (maskToSign sMask) (toMvPoly (d + 1) (antiBasisVec (K := K) (d + 1) negA ps))
        (initOfPtK K pt) m =
      (defectSignAntiPairsZ sMask (signInt negA) ps pt m.val : K) := by
  have hv0_eq : toMvPoly (d + 1) (ofMvPoly (d + 1)
      (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)))) =
      pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)) :=
    (pairProdPoly_eq_toMvPoly _ (by simp [hlen]) (pairProd_nodup_v4 d ps hlen hnodup hlt)).symm
  have heval_face : ∀ (face : List Int) (f : Vertex 4 → K),
      (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (toMvPoly (d + 1) (antiBasisVec (K := K) (d + 1) negA ps)) =
        (evalAntiPairsZ (signInt negA) ps face : K) := by
    intro face f hf
    unfold antiBasisVec evalAntiPairsZ
    simp only [map_add, map_smul, toMvPoly_actAnti4, hv0_eq]
    rw [smul_eq_C_mul, map_mul, eval_C, eval_rename]
    have h0 := eval_pairProd_eq_evalPairsZ ps hlt face f hf
    have hA : eval (f ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b)) face : K) := by
      rw [← eval_pairProd_eq_evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨antiMask4_lt _ (hlt q hq).1, antiMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X, maskToV4_antiMask4 _ (hlt p hp).1,
          maskToV4_antiMask4 _ (hlt p hp).2]
    rw [h0, hA]; push_cast; ring
  unfold defectSign defectSignAntiPairsZ
  rw [heval_face _ _ (linLowerS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linLowerS_initOfPtK K sMask pt m.succ),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.succ)]
  have hrm : (signValMaskZ sMask m.val : K) = signVal (maskToSign sMask m) := by
    rw [signValMaskZ_eq]; exact signVal_map (Int.castRingHom K) _
  simp only [Fin.val_castSucc, Fin.val_succ, Int.cast_add, Int.cast_sub, Int.cast_mul, hrm]

theorem defectSign_symBasisVec_eq {K : Type*} [CommRing K] {d : ℕ} (sMask : Nat) (negR negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16)
    (pt : List Int) (m : Fin 4) :
    defectSign (maskToSign sMask) (toMvPoly (d + 1) (symBasisVec (K := K) (d + 1) negR negA ps))
        (initOfPtK K pt) m =
      (defectSignSymPairsZ sMask (signInt negR) (signInt negA) ps pt m.val : K) := by
  have hv0_eq : toMvPoly (d + 1) (ofMvPoly (d + 1)
      (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)))) =
      pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)) :=
    (pairProdPoly_eq_toMvPoly _ (by simp [hlen]) (pairProd_nodup_v4 d ps hlen hnodup hlt)).symm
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
    have h0 := eval_pairProd_eq_evalPairsZ ps hlt face f hf
    have hR : eval (f ∘ rev4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b)) face : K) := by
      rw [← eval_pairProd_eq_evalPairsZ (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨revMask4_lt _ (hlt q hq).1, revMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X, maskToV4_revMask4 _ (hlt p hp).1,
          maskToV4_revMask4 _ (hlt p hp).2]
    have hA : eval (f ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b)) face : K) := by
      rw [← eval_pairProd_eq_evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨antiMask4_lt _ (hlt q hq).1, antiMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly; simp only [List.map_map, map_list_prod]; congr 1
      refine List.map_congr_left fun p hp ↦ by
        simp only [Function.comp_def, map_sub, eval_X, maskToV4_antiMask4 _ (hlt p hp).1,
          maskToV4_antiMask4 _ (hlt p hp).2]
    have hRA : eval (f ∘ rev4 ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b))) face : K) := by
      rw [← eval_pairProd_eq_evalPairsZ (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b)))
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
    rw [h0, hR, hA, hcomp, hRA]; push_cast; ring
  unfold defectSign defectSignSymPairsZ
  rw [heval_face _ _ (linLowerS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linLowerS_initOfPtK K sMask pt m.succ),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.succ)]
  have hrm : (signValMaskZ sMask m.val : K) = signVal (maskToSign sMask m) := by
    rw [signValMaskZ_eq]; exact signVal_map (Int.castRingHom K) _
  simp only [Fin.val_castSucc, Fin.val_succ, Int.cast_add, Int.cast_sub, Int.cast_mul, hrm]

theorem defectSign_F0_deg4Sign_eq {K : Type*} [CommRing K] (sMask : Nat) (pt : List Int) (m : Fin 4) :
    defectSign (maskToSign sMask) (toMvPoly 4 (F0_deg4Sign (R := K) (maskToSign sMask)))
        (initOfPtK K pt) m =
      (defectSignF0Z sMask pt m.val : K) := by
  have hinj : Function.Injective v4ToMask := fun a b h ↦ by
    rw [← maskToV4_v4ToMask a, ← maskToV4_v4ToMask b, h]
  have heval_face : ∀ (face : List Int) (f : Vertex 4 → K),
      (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (toMvPoly 4 (F0_deg4Sign (R := K) (maskToSign sMask))) = (evalF0SignFaceZ sMask face : K) := by
    intro face f hf
    unfold toMvPoly F0_deg4Sign evalF0SignFaceZ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, eval_C, map_prod, eval_X]
    push_cast
    refine Finset.sum_bij (fun S _ ↦ S.1.image v4ToMask) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_image_of_injective _ hinj, S.2]⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (v4ToMask_lt v)
    · intro S1 _ S2 _ heq
      apply Subtype.ext; ext v
      have := congrArg (v4ToMask v ∈ ·) heq
      simp only [Finset.mem_image] at this
      exact ⟨fun hv ↦ by obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩; rwa [← hinj huv],
             fun hv ↦ by obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩; rwa [← hinj huv]⟩
    · intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hcard' : (T.image maskToV4).card = 4 := by
        rw [Finset.card_image_of_injOn, hcard]
        intro a ha b hb hab
        have := congrArg v4ToMask hab
        rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha)),
          v4ToMask_maskToV4 b (Finset.mem_range.mp (hsub hb))] at this
      refine ⟨⟨T.image maskToV4, hcard'⟩, Finset.mem_univ _, ?_⟩
      ext x; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩; rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha))],
             fun hx ↦ ⟨maskToV4 x, ⟨x, hx, rfl⟩, v4ToMask_maskToV4 x (Finset.mem_range.mp (hsub hx))⟩⟩
    · intro S _
      have hg : ∀ v : Vertex 4, (signGradMaskZ sMask (v4ToMask v) : K) =
          signGrad (maskToSign sMask) v := fun v ↦ by
        rw [signGradMaskZ_eq sMask _ (v4ToMask_lt v), maskToV4_v4ToMask v]
        exact signGrad_map (Int.castRingHom K) _ v
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h),
        Finset.prod_image (fun a _ b _ h ↦ hinj h),
        Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      simp_rw [hf, hg]
  unfold defectSign defectSignF0Z
  rw [heval_face _ _ (linLowerS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linLowerS_initOfPtK K sMask pt m.succ),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.castSucc),
    heval_face _ _ (linUpperS_initOfPtK K sMask pt m.succ)]
  have hrm : (signValMaskZ sMask m.val : K) = signVal (maskToSign sMask m) := by
    rw [signValMaskZ_eq]; exact signVal_map (Int.castRingHom K) _
  simp only [Fin.val_castSucc, Fin.val_succ, Int.cast_add, Int.cast_sub, Int.cast_mul, hrm]

theorem defectSignPairZ_eq_defectSign {K : Type*} [CommRing K] (sMask : Nat) {a b : Nat}
    (ha : a < 16) (hb : b < 16) (pt : List Int) (m : Fin 4) :
    (defectSignPairZ sMask a b pt m.val : K) =
      defectSign (maskToSign sMask) (X (maskToV4 a) * X (maskToV4 b) : MvPolynomial (Vertex 4) K)
        (initOfPtK K pt) m := by
  unfold defectSignPairZ defectSign
  have hrm : (signValMaskZ sMask m.val : K) = signVal (maskToSign sMask m) := by
    rw [signValMaskZ_eq]; exact signVal_map (Int.castRingHom K) _
  simp only [map_mul, eval_X, Int.cast_add, Int.cast_sub, Int.cast_mul, hrm,
    linLowerS_initOfPtK, linUpperS_initOfPtK, Fin.val_castSucc, Fin.val_succ,
    v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb]

/-! ## Part 9: Generic degree-2 kernel & linear-map injectivity glue -/

/-- Linear defect operator `D_d^{(s)} : V d K →ₗ[K] (InitialData 4 K → Fin 4 → K)`. -/
noncomputable def defectSignLinearMap (K : Type*) [CommRing K] (s : Fin 4 → Bool) (d : ℕ) :
    V d K →ₗ[K] (InitialData 4 K → Fin 4 → K) where
  toFun f z m := defectSign s (toMvPoly d f) z m
  map_add' f g := by ext z m; simp [map_add, defectSign_add]
  map_smul' c f := by ext z m; simp [map_smul, defectSign_smul]

theorem defectSignLinearMap_actAnti4 {K : Type*} [CommRing K] (s : Fin 4 → Bool) (d : ℕ)
    (f : V d K) (hf : defectSignLinearMap K s d f = 0) :
    defectSignLinearMap K s d (actAnti4 d f) = 0 := by
  ext z m
  change defectSign s (toMvPoly d (actAnti4 d f)) z m = 0
  rw [toMvPoly_actAnti4]
  have hanti : (anti4 : Vertex 4 → Vertex 4) = anti4V := by funext v; rfl
  rw [hanti]
  exact defectSign_rename_anti4 s (fun z' m' ↦ congrFun (congrFun hf z') m') z m

theorem defectSignLinearMap_actRev4 {K : Type*} [CommRing K] {s : Fin 4 → Bool} (hrev : sRev s = s)
    (d : ℕ) (f : V d K) (hf : defectSignLinearMap K s d f = 0) :
    defectSignLinearMap K s d (actRev4 d f) = 0 := by
  ext z m
  change defectSign s (toMvPoly d (actRev4 d f)) z m = 0
  rw [toMvPoly_actRev4]
  have hrevV : (rev4 : Vertex 4 → Vertex 4) = rev4V := by funext v; rfl
  rw [hrevV]
  exact defectSign_rename_rev4 hrev (fun z' m' ↦ congrFun (congrFun hf z') m') z m

theorem basis_elem_props_sign {deg : ℕ} {basis : List (List (Nat × Nat))}
    (hchk : basis.all (fun ps ↦ ps.length == deg &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * deg) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    {k : Nat} (hk : k < basis.length) :
    let ps := basis.getD k []
    ps.length = deg ∧
    (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * deg ∧
    ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16 := by
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hmem : basis.getD k [] ∈ basis := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk _ hmem
  exact ⟨h1, h2, h3⟩

theorem anti_ker_all {K : Type*} [CommRing K] {d N : ℕ} {negA : Bool}
    {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (k : Fin N) :
    antiBasisVec (K := K) (d + 1) negA (basis.getD k.val []) ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
  exact antiBasisVec_mem_ker_delta negA _ hp.1 hp.2.1 hp.2.2

theorem sym_ker_all_sign {K : Type*} [CommRing K] {d N : ℕ} {negR negA : Bool}
    {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (k : Fin N) :
    symBasisVec (K := K) (d + 1) negR negA (basis.getD k.val []) ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
  exact symBasisVec_mem_ker_delta negR negA _ hp.1 hp.2.1 hp.2.2

theorem block_sign2_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {sMask d N : ℕ} {negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin N → K),
      (∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
        ∑ k : Fin N,
          (defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : K) * c k = 0) →
      ∀ k : Fin N, c k = 0) :
    Function.Injective fun c : Fin N → K ↦
      defectSignLinearMap K (maskToSign sMask) (d + 1)
        (∑ k : Fin N, c k • antiBasisVec (d + 1) negA (basis.getD k.val [])) := by
  intro c₁ c₂ heq
  have hdiff : defectSignLinearMap K (maskToSign sMask) (d + 1)
      (∑ k : Fin N, (c₁ k - c₂ k) • antiBasisVec (d + 1) negA (basis.getD k.val [])) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub, heq, sub_self]
  have hzero : ∀ k : Fin N, c₁ k - c₂ k = 0 := by
    apply hinj
    intro pt m _ hm
    let mf : Fin 4 := ⟨m, hm⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) mf
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      defectSignLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
    rw [defectSign_antiBasisVec_eq sMask negA _ hp.1 hp.2.1 hp.2.2 pt mf, smul_eq_mul, mul_comm]
  funext k; exact sub_eq_zero.mp (hzero k)

theorem block_sign2_withF0_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {sMask N0 : ℕ} {negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N0)
    (hchk : basis.all (fun ps ↦ ps.length == 4 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 8) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin (N0 + 1) → K),
      (∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
        ∑ k : Fin (N0 + 1),
          (if k.val < N0 then
            (defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : K)
           else (defectSignF0Z sMask pt m : K)) * c k = 0) →
      ∀ k : Fin (N0 + 1), c k = 0) :
    Function.Injective fun p : K × (Fin N0 → K) ↦
      defectSignLinearMap K (maskToSign sMask) 4
        (p.1 • F0_deg4Sign (maskToSign sMask) +
          ∑ k : Fin N0, p.2 k • antiBasisVec 4 negA (basis.getD k.val [])) := by
  intro p₁ p₂ heq
  have hdiff : defectSignLinearMap K (maskToSign sMask) 4
      ((p₁.1 - p₂.1) • F0_deg4Sign (maskToSign sMask) +
        ∑ k : Fin N0, (p₁.2 k - p₂.2 k) • antiBasisVec 4 negA (basis.getD k.val [])) = 0 := by
    have : (p₁.1 - p₂.1) • F0_deg4Sign (R := K) (maskToSign sMask) +
        ∑ k : Fin N0, (p₁.2 k - p₂.2 k) • antiBasisVec 4 negA (basis.getD k.val []) =
        (p₁.1 • F0_deg4Sign (maskToSign sMask) + ∑ k, p₁.2 k • antiBasisVec 4 negA (basis.getD k.val [])) -
        (p₂.1 • F0_deg4Sign (maskToSign sMask) + ∑ k, p₂.2 k • antiBasisVec 4 negA (basis.getD k.val [])) := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    dsimp only at heq
    rw [this, map_sub, heq, sub_self]
  let c : Fin (N0 + 1) → K := fun k ↦
    if hk : k.val < N0 then p₁.2 ⟨k.val, hk⟩ - p₂.2 ⟨k.val, hk⟩ else p₁.1 - p₂.1
  have hzero : ∀ k : Fin (N0 + 1), c k = 0 := by
    apply hinj
    intro pt m _ hm
    let mf : Fin 4 := ⟨m, hm⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) mf
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      defectSignLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [Fin.sum_univ_castSucc, ← h0, add_comm ((p₁.1 - p₂.1) • _)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, Fin.val_castSucc, k.isLt, ↓reduceIte, ↓reduceDIte]
      have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
      rw [defectSign_antiBasisVec_eq sMask negA _ hp.1 hp.2.1 hp.2.2 pt mf, smul_eq_mul, mul_comm]
    · have hnot : ¬ (Fin.last N0).val < N0 := by simp
      simp only [c, hnot, ↓reduceIte, ↓reduceDIte]
      rw [defectSign_F0_deg4Sign_eq sMask pt mf, smul_eq_mul, mul_comm]
  apply Prod.ext
  · have := hzero (Fin.last N0)
    have hnot : ¬ (Fin.last N0).val < N0 := by simp
    simp only [c, hnot, ↓reduceDIte] at this; exact sub_eq_zero.mp this
  · funext k
    have := hzero (Fin.castSucc k)
    simp only [c, Fin.val_castSucc, k.isLt, ↓reduceDIte] at this; exact sub_eq_zero.mp this

theorem block_sign4_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {sMask d N : ℕ} {negR negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin N → K),
      (∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
        ∑ k : Fin N,
          (defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : K) * c k = 0) →
      ∀ k : Fin N, c k = 0) :
    Function.Injective fun c : Fin N → K ↦
      defectSignLinearMap K (maskToSign sMask) (d + 1)
        (∑ k : Fin N, c k • symBasisVec (d + 1) negR negA (basis.getD k.val [])) := by
  intro c₁ c₂ heq
  have hdiff : defectSignLinearMap K (maskToSign sMask) (d + 1)
      (∑ k : Fin N, (c₁ k - c₂ k) • symBasisVec (d + 1) negR negA (basis.getD k.val [])) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub, heq, sub_self]
  have hzero : ∀ k : Fin N, c₁ k - c₂ k = 0 := by
    apply hinj
    intro pt m _ hm
    let mf : Fin 4 := ⟨m, hm⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) mf
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      defectSignLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
    rw [defectSign_symBasisVec_eq sMask negR negA _ hp.1 hp.2.1 hp.2.2 pt mf, smul_eq_mul, mul_comm]
  funext k; exact sub_eq_zero.mp (hzero k)

theorem block_sign4_withF0_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {sMask N0 : ℕ} {negR negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N0)
    (hchk : basis.all (fun ps ↦ ps.length == 4 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 8) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin (N0 + 1) → K),
      (∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
        ∑ k : Fin (N0 + 1),
          (if k.val < N0 then
            (defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : K)
           else (defectSignF0Z sMask pt m : K)) * c k = 0) →
      ∀ k : Fin (N0 + 1), c k = 0) :
    Function.Injective fun p : K × (Fin N0 → K) ↦
      defectSignLinearMap K (maskToSign sMask) 4
        (p.1 • F0_deg4Sign (maskToSign sMask) +
          ∑ k : Fin N0, p.2 k • symBasisVec 4 negR negA (basis.getD k.val [])) := by
  intro p₁ p₂ heq
  have hdiff : defectSignLinearMap K (maskToSign sMask) 4
      ((p₁.1 - p₂.1) • F0_deg4Sign (maskToSign sMask) +
        ∑ k : Fin N0, (p₁.2 k - p₂.2 k) • symBasisVec 4 negR negA (basis.getD k.val [])) = 0 := by
    have : (p₁.1 - p₂.1) • F0_deg4Sign (R := K) (maskToSign sMask) +
        ∑ k : Fin N0, (p₁.2 k - p₂.2 k) • symBasisVec 4 negR negA (basis.getD k.val []) =
        (p₁.1 • F0_deg4Sign (maskToSign sMask) + ∑ k, p₁.2 k • symBasisVec 4 negR negA (basis.getD k.val [])) -
        (p₂.1 • F0_deg4Sign (maskToSign sMask) + ∑ k, p₂.2 k • symBasisVec 4 negR negA (basis.getD k.val [])) := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    dsimp only at heq
    rw [this, map_sub, heq, sub_self]
  let c : Fin (N0 + 1) → K := fun k ↦
    if hk : k.val < N0 then p₁.2 ⟨k.val, hk⟩ - p₂.2 ⟨k.val, hk⟩ else p₁.1 - p₂.1
  have hzero : ∀ k : Fin (N0 + 1), c k = 0 := by
    apply hinj
    intro pt m _ hm
    let mf : Fin 4 := ⟨m, hm⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) mf
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      defectSignLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [Fin.sum_univ_castSucc, ← h0, add_comm ((p₁.1 - p₂.1) • _)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, Fin.val_castSucc, k.isLt, ↓reduceIte, ↓reduceDIte]
      have hp := basis_elem_props_sign hchk (by omega : k.val < basis.length)
      rw [defectSign_symBasisVec_eq sMask negR negA _ hp.1 hp.2.1 hp.2.2 pt mf, smul_eq_mul, mul_comm]
    · have hnot : ¬ (Fin.last N0).val < N0 := by simp
      simp only [c, hnot, ↓reduceIte, ↓reduceDIte]
      rw [defectSign_F0_deg4Sign_eq sMask pt mf, smul_eq_mul, mul_comm]
  apply Prod.ext
  · have := hzero (Fin.last N0)
    have hnot : ¬ (Fin.last N0).val < N0 := by simp
    simp only [c, hnot, ↓reduceDIte] at this; exact sub_eq_zero.mp this
  · funext k
    have := hzero (Fin.castSucc k)
    simp only [c, Fin.val_castSucc, k.isLt, ↓reduceDIte] at this; exact sub_eq_zero.mp this

/-! ## Part 10: Generic degree-2 kernel theorem from a `119 × 119` certificate -/

private theorem homogSqPart_two_eq_sum_pairs_s {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) :
    homogSqPart 2 P =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        C (P.coeff (sqExp ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)))) *
          (X (maskToV4 pq.1) * X (maskToV4 pq.2)) := by
  classical
  unfold homogSqPart
  let f : Fin 120 → Finset (Vertex 4) := fun j ↦
    let pq := allPairs16.getD j.val (0, 0)
    {maskToV4 pq.1, maskToV4 pq.2}
  have hinj_m : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
    ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
     fun h ↦ h ▸ rfl⟩
  have hf_ne : ∀ j : Fin 120,
      maskToV4 (allPairs16.getD j.val (0, 0)).1 ≠ maskToV4 (allPairs16.getD j.val (0, 0)).2 := by
    intro j h; have hlt := allPairs16_lt j
    rw [hinj_m _ _ (by omega) hlt.2] at h; omega
  have hf_mem : ∀ j : Fin 120, f j ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2 := fun j ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (hf_ne j)⟩
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have h1 := allPairs16_lt j1; have h2 := allPairs16_lt j2
    set p1 := allPairs16.getD j1.val (0, 0); set p2 := allPairs16.getD j2.val (0, 0)
    have hmem : ∀ m < 16, (m = p1.1 ∨ m = p1.2) ↔ (m = p2.1 ∨ m = p2.2) := by
      intro m hm
      have := congrArg (maskToV4 m ∈ ·) heq
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at this
      rw [hinj_m m p1.1 hm (by omega), hinj_m m p1.2 hm h1.2,
        hinj_m m p2.1 hm (by omega), hinj_m m p2.2 hm h2.2] at this
      exact this.to_iff
    have ha1 := (hmem p1.1 (by omega)).mp (Or.inl rfl)
    have hb1 := (hmem p1.2 h1.2).mp (Or.inr rfl)
    have ha2 := (hmem p2.1 (by omega)).mpr (Or.inl rfl)
    have hb2 := (hmem p2.2 h2.2).mpr (Or.inr rfl)
    have hp : p1 = p2 := Prod.ext (by omega) (by omega)
    have hs1 := (pairIndex16_spec j1).1; have hs2 := (pairIndex16_spec j2).1
    change pairIndex16 p1.1 p1.2 = j1.val at hs1
    change pairIndex16 p2.1 p2.2 = j2.val at hs2
    rw [hp] at hs1; exact Fin.ext (hs1.symm.trans hs2)
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 2).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ, card_vertex4]; decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 2 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]; rw [Finset.prod_pair (hf_ne j)]

/-- Generic degree-2 kernel theorem: from a `119 × 119` certificate omitting index `omitIdx < 120`
whose pair `(a0, b0)` has nonzero `mobQuadSign` coefficient `signGrad s a0 + signGrad s b0 ≠ 0`,
deduces `ker (defectSign (maskToSign sMask))` on `V 2 K` is spanned by `mobQuadSign`. -/
theorem ker_defectSign_deg2_of_cert {K : Type*} [Field K] [CharZero K]
    (sMask omitIdx : Nat) (ho : omitIdx < 120)
    (hsum_ne :
      let pq0 := allPairs16.getD omitIdx (0, 0)
      signGrad (R := K) (maskToSign sMask) (maskToV4 pq0.1) +
        signGrad (R := K) (maskToSign sMask) (maskToV4 pq0.2) ≠ 0)
    (hinj : ∀ (c : Fin 119 → K),
      (∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
        (∑ k : Fin 119,
          let pq := (depPairsSign16 omitIdx).getD k.val (0, 0)
          (defectSignPairZ sMask pq.1 pq.2 pt m : K) * c k) = 0) →
      ∀ k : Fin 119, c k = 0)
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign (maskToSign sMask) H z m = 0) :
    ∃ t : K, H = C t * mobQuadSign (maskToSign sMask) := by
  classical
  let s := maskToSign sMask
  let oi : Fin 120 := ⟨omitIdx, ho⟩
  set pq0 := allPairs16.getD omitIdx (0, 0)
  have hlt0 : pq0.1 < pq0.2 ∧ pq0.2 < 16 := allPairs16_lt oi
  have hne0 : maskToV4 pq0.1 ≠ maskToV4 pq0.2 := by
    intro h; have := congrArg v4ToMask h
    rw [v4ToMask_maskToV4 pq0.1 (by omega), v4ToMask_maskToV4 pq0.2 hlt0.2] at this; omega
  let S0 : Finset (Vertex 4) := {maskToV4 pq0.1, maskToV4 pq0.2}
  have hm0 : (mobQuadSign (R := K) s).coeff (sqExp S0) =
      signGrad s (maskToV4 pq0.1) + signGrad s (maskToV4 pq0.2) := by
    rw [coeff_mobQuadSign_sqExp, ite_eq_left (Finset.card_pair hne0), Finset.sum_pair hne0]
  let t : K := H.coeff (sqExp S0) / (signGrad s (maskToV4 pq0.1) + signGrad s (maskToV4 pq0.2))
  let H' : MvPolynomial (Vertex 4) K := H - C t * mobQuadSign s
  have hH'_hom : homogSqPart 2 H' = H' := by
    simp only [H', homogSqPart_sub, hH, homogSqPart_C_mul, homogSqPart_mobQuadSign]
  have hH'_def : ∀ z m, defectSign s H' z m = 0 := fun z m ↦ by
    simp only [H', defectSign_sub, defectSign_C_mul, defectSign_mobQuadSign s z m, mul_zero,
      sub_zero]
    exact hdef z m
  have hH'_0 : H'.coeff (sqExp S0) = 0 := by
    simp only [H', coeff_sub, coeff_C_mul, hm0, t]
    rw [div_mul_cancel₀ _ hsum_ne, sub_self]
  have hget_dep : ∀ k : Fin 119,
      (depPairsSign16 omitIdx).getD k.val (0, 0) = allPairs16.getD (oi.succAbove k).val (0, 0) := by
    intro k
    unfold depPairsSign16
    have hk_lt : k.val < (allPairs16.eraseIdx omitIdx).length := by
      rw [List.length_eraseIdx_of_lt (by rw [allPairs16_length]; exact ho), allPairs16_length]
      exact k.isLt
    have hsucc_lt : (oi.succAbove k).val < allPairs16.length := by
      rw [allPairs16_length]; exact (oi.succAbove k).isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsucc_lt, Option.getD_some]
    by_cases hlt : k.val < omitIdx
    · rw [List.getElem_eraseIdx_of_lt _ hlt]
      have hval : (oi.succAbove k).val = k.val := by
        simp [Fin.succAbove, Fin.lt_def, oi, hlt]
      simp [hval]
    · have hge : omitIdx ≤ k.val := Nat.le_of_not_lt hlt
      rw [List.getElem_eraseIdx_of_ge _ hge]
      have hval : (oi.succAbove k).val = k.val + 1 := by
        simp [Fin.succAbove, Fin.lt_def, oi, show ¬ k.val < omitIdx by omega]
      simp [hval]
  let c : Fin 119 → K := fun k ↦
    let pq := allPairs16.getD (oi.succAbove k).val (0, 0)
    H'.coeff (sqExp ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)))
  have hc0 : ∀ k : Fin 119, c k = 0 := by
    apply hinj
    intro pt m _ hm
    let mf : Fin 4 := ⟨m, hm⟩
    have h0 := hH'_def (initOfPtK K pt) mf
    rw [← hH'_hom, homogSqPart_two_eq_sum_pairs_s, defectSign_sum, Fin.sum_univ_succAbove _ oi] at h0
    have hfirst : defectSign s (C (H'.coeff (sqExp ({maskToV4 (allPairs16.getD oi.val (0, 0)).1,
        maskToV4 (allPairs16.getD oi.val (0, 0)).2} : Finset (Vertex 4)))) *
        (X (maskToV4 (allPairs16.getD oi.val (0, 0)).1) * X (maskToV4 (allPairs16.getD oi.val (0, 0)).2)))
        (initOfPtK K pt) mf = 0 := by
      change defectSign s (C (H'.coeff (sqExp S0)) * _) _ _ = 0
      rw [hH'_0, map_zero, zero_mul, defectSign_zero]
    rw [hfirst, zero_add] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [hget_dep k]
    have hlt := allPairs16_lt (oi.succAbove k)
    rw [defectSign_C_mul, defectSignPairZ_eq_defectSign sMask (by omega) hlt.2 pt mf]
    dsimp only [c, mf]; ring
  have hH'_zero : H' = 0 := by
    rw [← hH'_hom, homogSqPart_two_eq_sum_pairs_s, Fin.sum_univ_succAbove _ oi]
    have hfirst : C (H'.coeff (sqExp ({maskToV4 (allPairs16.getD oi.val (0, 0)).1,
        maskToV4 (allPairs16.getD oi.val (0, 0)).2} : Finset (Vertex 4)))) *
        (X (maskToV4 (allPairs16.getD oi.val (0, 0)).1) * X (maskToV4 (allPairs16.getD oi.val (0, 0)).2)) = 0 := by
      change C (H'.coeff (sqExp S0)) * _ = 0; rw [hH'_0, map_zero, zero_mul]
    rw [hfirst, zero_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hc0 k
    dsimp only [c] at hk ⊢
    rw [hk, map_zero, zero_mul]
  exact ⟨t, sub_eq_zero.mp hH'_zero⟩

end IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify
