module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairJetBridge
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDegBase
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data
public import IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-!
# Pure-Kernel `ZMod 3` Pair Certificate Verification Engine (`r = (1, 1, 1, 1)`)

Provides a 100% kernel-checked (zero `native_decide`, zero `sorry`, standard axioms only)
verification engine for ALL 12 mod-3 certificate blocks at the diagonal corner `r = (1, 1, 1, 1)`:
- `Deg2Sym` (`117 × 117`): kills symmetric Hessian `H^+` modulo 6-level Möbius gauge `G_6`.
- `Deg2Anti` (`107 × 107` + exact ℤ `W_10` annihilation): pins antisymmetric Hessian `H^- ∈ W_10`.
- `Deg3Sym` (`614 × 614`): kills all 10 parameters of `W_10` via order-3 forcing AND pins `C^+ = a e_3`.
- `Deg3Anti` (`559 × 559` + exact ℤ `maj2Lo` annihilation): pins `C^- = b maj2Lo`.
- `Deg4PE/PO/AE/AO` (`936, 884, 936, 884`): `rev4`-split degree-4 pair injectivity.
- `Deg5PE/PO/AE/AO` (`998, 942, 998, 942`): `rev4`-split stacked `[δ_±; D_5^(±)]` degree-5 pair injectivity.

All monomial evaluations use a 16-step bit-sliced evaluator (`evalMonomsBS`), and all sparse
degree-5 `δ_±` rows use a depth-16 index trie (`IdxTrie`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine

set_option maxRecDepth 200000

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.GlobalO1DiagCorner
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

/-! ## Section 1: Exact integer all-plus 5-cube faces and bridge to `linLowerPlus`/`linUpperPlus` -/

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

/-- Convert a 26-entry `List Int` to `InitialData 4 K`. -/
def initOfPt {K : Type*} [Ring K] (pt : List Int) : InitialData 4 K :=
  fun v ↦ (pt.getD (initIdx5 (v5ToBit v.val).val) 0 : K)

private theorem insertBit5_eq_v5ToBit (v : Fin 16) (j : Fin 5) (b : Bool) :
    insertBit5 v.val j.val b = (v5ToBit (Fin.insertNth j b (maskToV4 v.val))).val := by
  revert v j b; decide

private theorem maskToV4_eq_bitToV4 (v : Fin 16) : maskToV4 v.val = bitToV4 v := by
  revert v; decide

private theorem maskToV4_anti (v : Fin 16) :
    anti4V (maskToV4 v.val) = maskToV4 (15 - v.val) := by
  revert v; decide

private theorem foldl_sum_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc v ↦ acc + f v) 0 = ∑ v ∈ Finset.range n, f v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

theorem linLowerPlusFaceZ_getD_lt15 (pt : List Int) (j v : Nat) (hv : v < 15) :
    (linLowerPlusFaceZ pt j).getD v 0 = pt.getD (initIdx5 (insertBit5 v j false)) 0 := by
  unfold linLowerPlusFaceZ
  set vs := (List.range 15).map fun u ↦ pt.getD (initIdx5 (insertBit5 u j false)) 0
  set top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  have hlen : vs.length = 15 := by simp [vs]
  have hlt : v < (vs ++ [top]).length := by simp [hlen]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by omega)]
  simp [vs]

theorem linLowerPlusFaceZ_getD_15 (pt : List Int) (j : Nat) :
    (linLowerPlusFaceZ pt j).getD 15 0 =
      -∑ v ∈ Finset.range 15, pt.getD (initIdx5 (insertBit5 v j false)) 0 := by
  unfold linLowerPlusFaceZ
  set vs := (List.range 15).map fun u ↦ pt.getD (initIdx5 (insertBit5 u j false)) 0
  set top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  have hlen : vs.length = 15 := by simp [vs]
  have hlt : 15 < (vs ++ [top]).length := by simp [hlen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem_cons_zero, top]
  rw [foldl_sum_range_int]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun v hv ↦ by simp [vs, Finset.mem_range.mp hv])

theorem linUpperPlusFaceZ_getD_lt15 (pt lowTops : List Int) (i v : Nat) (hv : v < 15) :
    (linUpperPlusFaceZ pt lowTops i).getD v 0 = linExt1Z pt lowTops (insertBit5 v i true) := by
  unfold linUpperPlusFaceZ
  set vs := (List.range 15).map fun u ↦ linExt1Z pt lowTops (insertBit5 u i true)
  set top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  have hlen : vs.length = 15 := by simp [vs]
  have hlt : v < (vs ++ [top]).length := by simp [hlen]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by omega)]
  simp [vs]

theorem linUpperPlusFaceZ_getD_15 (pt lowTops : List Int) (i : Nat) :
    (linUpperPlusFaceZ pt lowTops i).getD 15 0 =
      -∑ v ∈ Finset.range 15, linExt1Z pt lowTops (insertBit5 v i true) := by
  unfold linUpperPlusFaceZ
  set vs := (List.range 15).map fun u ↦ linExt1Z pt lowTops (insertBit5 u i true)
  set top := -((List.range 15).foldl (fun acc v ↦ acc + vs.getD v 0) 0)
  have hlen : vs.length = 15 := by simp [vs]
  have hlt : 15 < (vs ++ [top]).length := by simp [hlen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem_cons_zero, top]
  rw [foldl_sum_range_int]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun v hv ↦ by simp [vs, Finset.mem_range.mp hv])

theorem linLowerPlusTopsZ_getD (pt : List Int) (j : Fin 5) :
    (linLowerPlusTopsZ pt).getD j.val 0 = (linLowerPlusFaceZ pt j.val).getD 15 0 := by
  unfold linLowerPlusTopsZ
  have hj : j.val < 5 := j.isLt
  simp [List.getD_eq_getElem?_getD, hj]

theorem antiFaceZ_getD (face : List Int) (v : Fin 16) :
    (antiFaceZ face).getD v.val 0 = face.getD (15 - v.val) 0 := by
  unfold antiFaceZ
  have hv : v.val < 16 := v.isLt
  simp [List.getD_eq_getElem?_getD, hv]

/-- Exact algebraic bridge: `linSolPlusAllZ pt` casts to `linSolPlus (initOfPt pt)` at every vertex! -/
theorem linSolPlusAllZ_eq_linSolPlus {K : Type*} [Field K] (pt : List Int) (w : Vertex 5) :
    ((linSolPlusAllZ pt).getD (v5ToBit w).val 0 : K) = linSolPlus (initOfPt pt) w := by
  have huniq : (fun u : Vertex 5 ↦ ((linSolPlusAllZ pt).getD (v5ToBit u).val 0 : K)) =
      linSolPlus (initOfPt pt) := by
    have hget : ∀ u : Vertex 5,
        (linSolPlusAllZ pt).getD (v5ToBit u).val 0 =
          if (v5ToBit u).val == 31 then (linUpperPlusFaceZ pt (linLowerPlusTopsZ pt) 0).getD 15 0
          else linExt1Z pt (linLowerPlusTopsZ pt) (v5ToBit u).val := fun u ↦ by
      unfold linSolPlusAllZ
      have hu : (v5ToBit u).val < 32 := (v5ToBit u).isLt
      simp [List.getD_eq_getElem?_getD, hu]
    refine linSolPlus_unique ?_ ?_ ?_
    · intro v
      rw [hget v.val]
      have hne : (v5ToBit v.val).val ≠ 31 ∧ (v5ToBit v.val).val ≠ 30 ∧ (v5ToBit v.val).val ≠ 29 ∧
          (v5ToBit v.val).val ≠ 27 ∧ (v5ToBit v.val).val ≠ 23 ∧ (v5ToBit v.val).val ≠ 15 := by
        have hlt := v.property
        have hchk : ∀ u : Fin 32, weight (bitToV5 u) < 4 →
            u.val ≠ 31 ∧ u.val ≠ 30 ∧ u.val ≠ 29 ∧ u.val ≠ 27 ∧ u.val ≠ 23 ∧ u.val ≠ 15 := by
          decide
        have := hchk (v5ToBit v.val) (by rwa [bitToV5_v5ToBit])
        exact this
      simp only [beq_false_of_ne hne.1, Bool.false_eq_true, ↓reduceIte]
      have hext : linExt1Z pt (linLowerPlusTopsZ pt) (v5ToBit v.val).val =
          pt.getD (initIdx5 (v5ToBit v.val).val) 0 := by
        unfold linExt1Z
        rcases hne with ⟨_, h30, h29, h27, h23, h15⟩
        split <;> simp_all
      rw [hext]; rfl
    · intro j
      have hbij : ∑ v : Vertex 4, ((linSolPlusAllZ pt).getD (v5ToBit (Fin.insertNth j false v)).val 0 : K) =
          ∑ v : Fin 16, ((linSolPlusAllZ pt).getD (insertBit5 v.val j.val false) 0 : K) := by
        refine (Fintype.sum_bijective (fun v : Fin 16 ↦ maskToV4 v.val)
          (by rw [show (fun v : Fin 16 ↦ maskToV4 v.val) = bitToV4 from funext maskToV4_eq_bitToV4]
              exact ⟨fun a b h ↦ by rw [← v4ToBit_bitToV4 a, ← v4ToBit_bitToV4 b, h],
                     fun u ↦ ⟨v4ToBit u, bitToV4_v4ToBit u⟩⟩) _ _ fun v ↦ ?_).symm
        rw [insertBit5_eq_v5ToBit]
      rw [hbij, ← Int.cast_sum]
      suffices hZ : (∑ v : Fin 16, (linSolPlusAllZ pt).getD (insertBit5 v.val j.val false) 0) = 0 by
        rw [hZ, Int.cast_zero]
      rw [Fin.sum_univ_eq_sum_range (fun u ↦ (linSolPlusAllZ pt).getD (insertBit5 u j.val false) 0),
          Finset.sum_range_succ]
      have h15 : (linSolPlusAllZ pt).getD (insertBit5 15 j.val false) 0 =
          (linLowerPlusFaceZ pt j.val).getD 15 0 := by
        have hcase : ∀ k : Fin 5, (linSolPlusAllZ pt).getD (insertBit5 15 k.val false) 0 =
            (linLowerPlusTopsZ pt).getD k.val 0 := by
          intro k
          fin_cases k <;> simp [linSolPlusAllZ, insertBit5, linExt1Z]
        rw [hcase j, linLowerPlusTopsZ_getD]
      rw [h15, linLowerPlusFaceZ_getD_15]
      have hlt15 : ∀ v ∈ Finset.range 15,
          (linSolPlusAllZ pt).getD (insertBit5 v j.val false) 0 =
            pt.getD (initIdx5 (insertBit5 v j.val false)) 0 := by
        intro v hv
        have hv15 : v < 15 := Finset.mem_range.mp hv
        have hok : ∀ (u : Fin 15) (k : Fin 5),
            insertBit5 u.val k.val false < 32 ∧
            insertBit5 u.val k.val false ≠ 31 ∧ insertBit5 u.val k.val false ≠ 30 ∧
            insertBit5 u.val k.val false ≠ 29 ∧ insertBit5 u.val k.val false ≠ 27 ∧
            insertBit5 u.val k.val false ≠ 23 ∧ insertBit5 u.val k.val false ≠ 15 := by decide
        have h := hok ⟨v, hv15⟩ j
        unfold linSolPlusAllZ
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h.1,
          Option.map_some, Option.getD_some, beq_false_of_ne h.2.1, Bool.false_eq_true, ↓reduceIte]
        unfold linExt1Z
        split <;> simp_all
      rw [Finset.sum_congr rfl hlt15]; ring
    · have hbij : ∑ v : Vertex 4, ((linSolPlusAllZ pt).getD (v5ToBit (Fin.insertNth 0 true v)).val 0 : K) =
          ∑ v : Fin 16, ((linSolPlusAllZ pt).getD (insertBit5 v.val 0 true) 0 : K) := by
        refine (Fintype.sum_bijective (fun v : Fin 16 ↦ maskToV4 v.val)
          (by rw [show (fun v : Fin 16 ↦ maskToV4 v.val) = bitToV4 from funext maskToV4_eq_bitToV4]
              exact ⟨fun a b h ↦ by rw [← v4ToBit_bitToV4 a, ← v4ToBit_bitToV4 b, h],
                     fun u ↦ ⟨v4ToBit u, bitToV4_v4ToBit u⟩⟩) _ _ fun v ↦ ?_).symm
        have h0 := insertBit5_eq_v5ToBit v 0 true
        rw [Fin.val_zero] at h0; rw [h0]
      rw [hbij, ← Int.cast_sum]
      suffices hZ : (∑ v : Fin 16, (linSolPlusAllZ pt).getD (insertBit5 v.val 0 true) 0) = 0 by
        rw [hZ, Int.cast_zero]
      rw [Fin.sum_univ_eq_sum_range (fun u ↦ (linSolPlusAllZ pt).getD (insertBit5 u 0 true) 0),
          Finset.sum_range_succ]
      have h15 : (linSolPlusAllZ pt).getD (insertBit5 15 0 true) 0 =
          (linUpperPlusFaceZ pt (linLowerPlusTopsZ pt) 0).getD 15 0 := by
        have : insertBit5 15 0 true = 31 := rfl
        rw [this]; simp [linSolPlusAllZ]
      rw [h15, linUpperPlusFaceZ_getD_15]
      have hlt15 : ∀ v ∈ Finset.range 15,
          (linSolPlusAllZ pt).getD (insertBit5 v 0 true) 0 =
            linExt1Z pt (linLowerPlusTopsZ pt) (insertBit5 v 0 true) := by
        intro v hv
        have hv15 : v < 15 := Finset.mem_range.mp hv
        have hok : ∀ u : Fin 15, insertBit5 u.val 0 true < 32 ∧ insertBit5 u.val 0 true ≠ 31 := by decide
        have h := hok ⟨v, hv15⟩
        unfold linSolPlusAllZ
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h.1,
          Option.map_some, Option.getD_some, beq_false_of_ne h.2, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_congr rfl hlt15]; ring
  exact congrFun huniq w

theorem linLowerPlusFaceZ_eq_linLowerPlus {K : Type*} [Field K] (pt : List Int) (j : Fin 5) (v : Fin 16) :
    ((linLowerPlusFaceZ pt j.val).getD v.val 0 : K) = linLowerPlus (initOfPt pt) j (maskToV4 v.val) := by
  rw [linLowerPlus, ← linSolPlusAllZ_eq_linSolPlus pt, ← insertBit5_eq_v5ToBit v j false]
  congr 1
  by_cases hv : v.val < 15
  · rw [linLowerPlusFaceZ_getD_lt15 pt j.val v.val hv]
    have hok : ∀ (u : Fin 15) (k : Fin 5),
        insertBit5 u.val k.val false < 32 ∧
        insertBit5 u.val k.val false ≠ 31 ∧ insertBit5 u.val k.val false ≠ 30 ∧
        insertBit5 u.val k.val false ≠ 29 ∧ insertBit5 u.val k.val false ≠ 27 ∧
        insertBit5 u.val k.val false ≠ 23 ∧ insertBit5 u.val k.val false ≠ 15 := by decide
    have h := hok ⟨v.val, hv⟩ j
    unfold linSolPlusAllZ
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h.1,
      Option.map_some, Option.getD_some, beq_false_of_ne h.2.1, Bool.false_eq_true, ↓reduceIte]
    unfold linExt1Z; split <;> simp_all
  · have hv15 : v.val = 15 := by omega
    rw [hv15]
    have hcase : ∀ k : Fin 5, (linSolPlusAllZ pt).getD (insertBit5 15 k.val false) 0 =
        (linLowerPlusTopsZ pt).getD k.val 0 := by
      intro k; fin_cases k <;> simp [linSolPlusAllZ, insertBit5, linExt1Z]
    rw [hcase j, linLowerPlusTopsZ_getD]

theorem linUpperPlusFaceZ_eq_linUpperPlus {K : Type*} [Field K] (pt : List Int) (i : Fin 5) (v : Fin 16) :
    ((linUpperPlusFaceZ pt (linLowerPlusTopsZ pt) i.val).getD v.val 0 : K) =
      linUpperPlus (initOfPt pt) i (maskToV4 v.val) := by
  by_cases hv : v.val < 15
  · rw [linUpperPlus, ← linSolPlusAllZ_eq_linSolPlus pt, ← insertBit5_eq_v5ToBit v i true,
        linUpperPlusFaceZ_getD_lt15 pt _ i.val v.val hv]
    congr 1
    have hok : ∀ (u : Fin 15) (k : Fin 5), insertBit5 u.val k.val true < 32 ∧ insertBit5 u.val k.val true ≠ 31 := by decide
    have h := hok ⟨v.val, hv⟩ i
    unfold linSolPlusAllZ
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h.1,
      Option.map_some, Option.getD_some, beq_false_of_ne h.2, Bool.false_eq_true, ↓reduceIte]
  · have hv15 : v.val = 15 := by omega
    rw [hv15, linUpperPlusFaceZ_getD_15]
    have hsum_face := linSolPlus_face (initOfPt (K := K) pt) i true
    have hbij : ∑ u : Vertex 4, linSolPlus (initOfPt (K := K) pt) (Fin.insertNth i true u) =
        ∑ u : Fin 16, linSolPlus (initOfPt (K := K) pt) (Fin.insertNth i true (maskToV4 u.val)) := by
      refine (Fintype.sum_bijective (fun u : Fin 16 ↦ maskToV4 u.val)
        (by rw [show (fun u : Fin 16 ↦ maskToV4 u.val) = bitToV4 from funext maskToV4_eq_bitToV4]
            exact ⟨fun a b h ↦ by rw [← v4ToBit_bitToV4 a, ← v4ToBit_bitToV4 b, h],
                   fun u ↦ ⟨v4ToBit u, bitToV4_v4ToBit u⟩⟩) _ _ fun _ ↦ rfl).symm
    rw [hbij, Fin.sum_univ_eq_sum_range
      (fun u ↦ linSolPlus (initOfPt (K := K) pt) (Fin.insertNth i true (maskToV4 u))),
      Finset.sum_range_succ] at hsum_face
    have h15_eq : linUpperPlus (initOfPt (K := K) pt) i (maskToV4 15) =
        -∑ u ∈ Finset.range 15, linSolPlus (initOfPt (K := K) pt) (Fin.insertNth i true (maskToV4 u)) := by
      unfold linUpperPlus
      exact eq_neg_of_add_eq_zero_right hsum_face
    rw [h15_eq, Int.cast_neg, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu15 : u < 15 := Finset.mem_range.mp hu
    rw [← linSolPlusAllZ_eq_linSolPlus pt, ← insertBit5_eq_v5ToBit ⟨u, by omega⟩ i true]
    congr 1
    have hok : ∀ (a : Fin 15) (k : Fin 5), insertBit5 a.val k.val true < 32 ∧ insertBit5 a.val k.val true ≠ 31 := by decide
    have h := hok ⟨u, hu15⟩ i
    unfold linSolPlusAllZ
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h.1,
      Option.map_some, Option.getD_some, beq_false_of_ne h.2, Bool.false_eq_true, ↓reduceIte]

theorem antiFaceZ_linUpperPlusFaceZ_eq {K : Type*} [Field K] (pt : List Int) (i : Fin 5) (v : Fin 16) :
    ((antiFaceZ (linUpperPlusFaceZ pt (linLowerPlusTopsZ pt) i.val)).getD v.val 0 : K) =
      linUpperPlus (initOfPt pt) i (anti4V (maskToV4 v.val)) := by
  rw [antiFaceZ_getD, maskToV4_anti]
  exact linUpperPlusFaceZ_eq_linUpperPlus pt i ⟨15 - v.val, by omega⟩

theorem initOfPt_antiInitPtZ {K : Type*} [Field K] (pt : List Int) :
    initOfPt (K := K) (antiInitPtZ pt) =
      fun v : InitialVertex 4 ↦ linSolPlus (initOfPt pt) (anti5V v.val) := by
  funext v
  unfold initOfPt antiInitPtZ
  have hlt := v.property
  have hok : ∀ w : Fin 32, weight (bitToV5 w) < 4 →
      initIdx5 w.val < 26 ∧ initMasks5.getD (initIdx5 w.val) 0 = w.val ∧
      31 - w.val = (v5ToBit (anti5V (bitToV5 w))).val := by decide
  have h := hok (v5ToBit v.val) (by rwa [bitToV5_v5ToBit])
  have hlen : initMasks5.length = 26 := rfl
  have hget : (initMasks5.map fun w ↦ (linSolPlusAllZ pt).getD (31 - w) 0).getD (initIdx5 (v5ToBit v.val).val) 0 =
      (linSolPlusAllZ pt).getD (31 - (v5ToBit v.val).val) 0 := by
    have hidx : initIdx5 (v5ToBit v.val).val < initMasks5.length := hlen.symm ▸ h.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
        Option.map_some, Option.getD_some]
    congr 1; congr 1
    have := h.2.1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at this
  have heq_v : ((antiInitPtZ pt).getD (initIdx5 (v5ToBit v.val).val) 0 : K) =
      linSolPlus (initOfPt pt) (anti5V v.val) := by
    unfold antiInitPtZ
    rw [hget, h.2.2, bitToV5_v5ToBit, linSolPlusAllZ_eq_linSolPlus]
  exact heq_v

/-! ## Section 2: 16-step bit-sliced monomial evaluation (`evalMonomsBS`) & `rev4` orbits -/

/-- Exact integer evaluation of a 16-bit vertex-set mask `m` as `∏_{v ∈ m} face[v]`. -/
def evalMaskZ (m : Nat) (face : List Int) : Int :=
  (List.range 16).foldl (fun acc v ↦ if m.testBit v then acc * face.getD v 0 else acc) 1

theorem evalMaskZ_eq_prod (m : Nat) (face : List Int) :
    evalMaskZ m face = ∏ v ∈ Finset.range 16, if m.testBit v then face.getD v 0 else 1 := by
  have hgen : ∀ n, (List.range n).foldl (fun acc v ↦ if m.testBit v then acc * face.getD v 0 else acc) 1 =
      ∏ v ∈ Finset.range n, if m.testBit v then face.getD v 0 else 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.prod_range_succ]
      split_ifs <;> ring
  exact hgen 16

theorem evalMaskZ_eq_prod_finset {K : Type*} [CommRing K] {m : Nat} (face : List Int)
    {f : Vertex 4 → K} (hf : ∀ v : Fin 16, (face.getD v.val 0 : K) = f (maskToV4 v.val)) :
    (evalMaskZ m face : K) = ∏ v ∈ finsetOfMask m, f v := by
  rw [evalMaskZ_eq_prod, Int.cast_prod]
  have hbij : ∏ v ∈ finsetOfMask m, f v =
      ∏ u ∈ (Finset.univ : Finset (Fin 16)).filter (fun u ↦ m.testBit u.val), f (maskToV4 u.val) := by
    unfold finsetOfMask
    have hinj : Function.Injective QuadricCert.vtx := fun a b h ↦ QuadricCert.vtxEquiv.injective h
    rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
    have hv : ∀ u : Fin 16, QuadricCert.vtx u = maskToV4 u.val := by decide
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [hv u]
  rw [hbij, Finset.prod_filter, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  by_cases hb : m.testBit u.val = true
  · simp only [hb, ↓reduceIte, hf u]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_one]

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

private theorem testBit_pow2_self' (n k : Nat) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem lt_shiftLeft_of_testBit' {M x : Nat}
    (h : ∀ k, M ≤ k → x.testBit k = false) : x < 1 <<< M := by
  rw [Nat.shiftLeft_eq, one_mul]
  have hdiv : x / 2 ^ M = 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
    exact h (t + M) (by omega)
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos M)).mp hdiv

private theorem testBit_false_of_lt' {x k : Nat} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

theorem buildColMasks_length (mons : List Nat) : (buildColMasks mons).length = 16 := by
  simp [buildColMasks]

theorem buildColMasks_spec (mons : List Nat) (v : Nat) (hv : v < 16) :
    (buildColMasks mons).getD v 0 < 1 <<< mons.length ∧
    ∀ k < mons.length, ((buildColMasks mons).getD v 0).testBit k = (mons.getD k 0).testBit v := by
  have hget : (buildColMasks mons).getD v 0 =
      (mons.zipIdx).foldl (fun acc (m, k) ↦ if m.testBit v then acc ||| (1 <<< k) else acc) 0 := by
    unfold buildColMasks; simp [List.getD_eq_getElem?_getD, hv]
  rw [hget]
  have hgen : ∀ (l : List (Nat × Nat)) (acc : Nat),
      (∀ p ∈ l, p.2 < mons.length) →
      (∀ i, acc.testBit i = true → i < mons.length) →
      (∀ k, (l.foldl (fun a (m, idx) ↦ if m.testBit v then a ||| (1 <<< idx) else a) acc).testBit k =
        (acc.testBit k || l.any fun (m, idx) ↦ m.testBit v && decide (idx = k))) := by
    intro l
    induction l with
    | nil => intro acc _ _ k; simp
    | cons p rest ih =>
      intro acc hl hacc k
      rcases p with ⟨m, idx⟩
      simp only [List.foldl_cons, List.any_cons]
      have hrest : ∀ q ∈ rest, q.2 < mons.length := fun q hq ↦ hl q (by simp [hq])
      have hidx : idx < mons.length := hl (m, idx) (by simp)
      by_cases hm : m.testBit v = true
      · rw [ite_eq_left hm]
        have hacc' : ∀ i, (acc ||| (1 <<< idx)).testBit i = true → i < mons.length := by
          intro i hi; rw [Nat.testBit_or, testBit_pow2_self', Bool.or_eq_true] at hi
          rcases hi with h1 | h2
          · exact hacc i h1
          · rw [← of_decide_eq_true h2]; exact hidx
        rw [ih _ hrest hacc' k, Nat.testBit_or, testBit_pow2_self', hm, Bool.true_and, Bool.or_assoc]
      · have hmf : m.testBit v = false := Bool.eq_false_iff.mpr hm
        rw [ite_eq_right (by simp [hmf]), ih _ hrest hacc k, hmf, Bool.false_and, Bool.false_or]
  have hmem_lt : ∀ p ∈ mons.zipIdx, p.2 < mons.length := by
    intro p hp
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hp
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    rw [← heq]; exact hi
  have hbit := hgen mons.zipIdx 0 hmem_lt (by intro i h; simp at h)
  refine ⟨lt_shiftLeft_of_testBit' fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hbit k, Nat.zero_testBit, Bool.false_or]
    cases h : (mons.zipIdx).any fun (m, idx) ↦ m.testBit v && decide (idx = k)
    · rfl
    · rw [List.any_eq_true] at h
      obtain ⟨⟨m, idx⟩, hmem, hb⟩ := h
      have hlt := hmem_lt (m, idx) hmem
      have heq := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hb).2
      omega
  · rw [hbit k, Nat.zero_testBit, Bool.false_or]
    cases hb : (mons.getD k 0).testBit v
    · cases h : (mons.zipIdx).any fun (m, idx) ↦ m.testBit v && decide (idx = k)
      · rfl
      · rw [List.any_eq_true] at h
        obtain ⟨⟨m, idx⟩, hmem, ha⟩ := h
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        have hik : i = k := by
          have := of_decide_eq_true (Bool.and_eq_true _ _ ▸ ha).2; omega
        subst hik
        have hm_eq : mons.getD i 0 = m := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, heq.1]
        have ha1 := (Bool.and_eq_true _ _ ▸ ha).1
        rw [hm_eq, ha1] at hb; exact Bool.noConfusion hb
    · rw [List.any_eq_true]
      refine ⟨(mons.getD k 0, k), ?_, by simp only [hb, decide_true, Bool.and_self]⟩
      have hmem := List.getElem_mem (l := mons.zipIdx) (n := k) (by simp [hk])
      simp only [List.getElem_zipIdx, Nat.zero_add] at hmem
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem evalMonomsBS_valid_and_get (M fBits : Nat) (mons : List Nat) (hM : mons.length = M)
    (hf : ∀ v < 16, ((fBits >>> (2 * v)) &&& 3) < 3) :
    BSValid M (evalMonomsBS M fBits (buildColMasks mons)) ∧
    ∀ k < M, bsGet (evalMonomsBS M fBits (buildColMasks mons)) k =
      ∏ v ∈ Finset.range 16,
        if (mons.getD k 0).testBit v then (((fBits >>> (2 * v)) &&& 3 : Nat) : ZMod 3) else 1 := by
  have hlt_bit : ∀ {x k}, x < 1 <<< M → M ≤ k → x.testBit k = false := fun hx hk ↦
    testBit_false_of_lt' (lt_of_lt_of_le hx
      (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hk))
  have hbor_lt : ∀ {x y}, x < 1 <<< M → y < 1 <<< M → (x ||| y) < 1 <<< M := fun hx hy ↦
    lt_shiftLeft_of_testBit' fun k hk ↦ by simp [hlt_bit hx hk, hlt_bit hy hk]
  have hbxor_lt : ∀ {x y}, x < 1 <<< M → y < 1 <<< M → (x ^^^ y) < 1 <<< M := fun hx hy ↦
    lt_shiftLeft_of_testBit' fun k hk ↦ by simp [hlt_bit hx hk, hlt_bit hy hk]
  have hall_ones : ∀ k, ((1 <<< M) - 1).testBit k = decide (k < M) := fun k ↦ by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hgo : ∀ (v : Nat) (ms : List Nat) (z neg : Nat),
      v + ms.length = 16 →
      (∀ i < ms.length, ms.getD i 0 < 1 <<< M) →
      z < 1 <<< M → neg < 1 <<< M →
      BSValid M (evalMonomsBSGo ((1 <<< M) - 1) fBits v ms z neg) ∧
      ∀ k < M, bsGet (evalMonomsBSGo ((1 <<< M) - 1) fBits v ms z neg) k =
        (if z.testBit k then 0 else if neg.testBit k then 2 else 1) *
        ∏ i ∈ Finset.range ms.length,
          if (ms.getD i 0).testBit k then (((fBits >>> (2 * (v + i))) &&& 3 : Nat) : ZMod 3) else 1 := by
    intro v ms
    induction ms generalizing v with
    | nil =>
      intro z neg _ _ hz hneg
      refine ⟨⟨lt_shiftLeft_of_testBit' fun k hk ↦ ?_, lt_shiftLeft_of_testBit' fun k hk ↦ ?_, fun k ↦ ?_⟩,
        fun k hk ↦ ?_⟩
      · simp [evalMonomsBSGo, hall_ones, show ¬ k < M by omega, hlt_bit hz hk, hlt_bit hneg hk]
      · simp [evalMonomsBSGo, hall_ones, show ¬ k < M by omega, hlt_bit hz hk, hlt_bit hneg hk]
      · by_cases hkm : k < M
        · simp only [evalMonomsBSGo, Nat.testBit_and, Nat.testBit_xor, hall_ones, decide_eq_true hkm]
          cases z.testBit k <;> cases neg.testBit k <;> simp
        · have hkge : M ≤ k := Nat.not_lt.mp hkm
          simp [evalMonomsBSGo, hall_ones, hkm, hlt_bit hz hkge, hlt_bit hneg hkge]
      · simp only [evalMonomsBSGo, List.length_nil, Finset.range_zero, Finset.prod_empty, mul_one,
          bsGet, bsDigit, Nat.testBit_and, Nat.testBit_xor, hall_ones, decide_eq_true hk]
        cases z.testBit k <;> cases neg.testBit k <;> decide
    | cons m rest ih =>
      intro z neg hvlen hms hz hneg
      have hm : m < 1 <<< M := by simpa using hms 0 (by simp)
      have hrest : ∀ i < rest.length, rest.getD i 0 < 1 <<< M := fun i hi ↦ by
        simpa using hms (i + 1) (by simp; omega)
      have hv16 : v < 16 := by simp at hvlen; omega
      have hfv := hf v hv16
      have hfv_cases : ((fBits >>> (2 * v)) &&& 3) = 0 ∨ ((fBits >>> (2 * v)) &&& 3) = 1 ∨
          ((fBits >>> (2 * v)) &&& 3) = 2 := by omega
      simp only [evalMonomsBSGo, List.length_cons]
      have hprod_split : ∀ k, (∏ i ∈ Finset.range (rest.length + 1),
          if ((m :: rest).getD i 0).testBit k then (((fBits >>> (2 * (v + i))) &&& 3 : Nat) : ZMod 3) else 1) =
          (if m.testBit k then (((fBits >>> (2 * v)) &&& 3 : Nat) : ZMod 3) else 1) *
          ∏ i ∈ Finset.range rest.length,
            if (rest.getD i 0).testBit k then (((fBits >>> (2 * (v + 1 + i))) &&& 3 : Nat) : ZMod 3) else 1 := by
        intro k
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ by rw [show v + (i + 1) = v + 1 + i by omega]
      rcases hfv_cases with h0 | h1 | h2
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        obtain ⟨hvld, hbit⟩ := ih (v + 1) (z ||| m) neg (by simp at hvlen; omega) hrest (hbor_lt hz hm) hneg
        refine ⟨hvld, fun k hk ↦ ?_⟩
        rw [hbit k hk, hprod_split k, h0, ← mul_assoc]
        congr 1
        rw [Nat.testBit_or]
        cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide
      · simp only [h1, show (1 == 0) = false from rfl, show (1 == 2) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvld, hbit⟩ := ih (v + 1) z neg (by simp at hvlen; omega) hrest hz hneg
        refine ⟨hvld, fun k hk ↦ ?_⟩
        rw [hbit k hk, hprod_split k, h1, ← mul_assoc]
        congr 1
        cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide
      · simp only [h2, show (2 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvld, hbit⟩ := ih (v + 1) z (neg ^^^ m) (by simp at hvlen; omega) hrest hz (hbxor_lt hneg hm)
        refine ⟨hvld, fun k hk ↦ ?_⟩
        rw [hbit k hk, hprod_split k, h2, ← mul_assoc]
        congr 1
        rw [Nat.testBit_xor]
        cases z.testBit k <;> cases m.testBit k <;> cases neg.testBit k <;> decide
  have hpos : 0 < 1 <<< M := Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  have hms : ∀ i < (buildColMasks mons).length, (buildColMasks mons).getD i 0 < 1 <<< M := by
    intro i hi; rw [buildColMasks_length] at hi; rw [← hM]; exact (buildColMasks_spec mons i hi).1
  obtain ⟨hvld, hbit⟩ := hgo 0 (buildColMasks mons) 0 0 (by simp [buildColMasks_length]) hms hpos hpos
  refine ⟨hvld, fun k hk ↦ ?_⟩
  have hk' := hbit k hk
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, one_mul, buildColMasks_length, Nat.zero_add] at hk'
  rw [evalMonomsBS, hk']
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [(buildColMasks_spec mons v (Finset.mem_range.mp hv)).2 k (hM.symm ▸ hk)]

theorem evalMonomsBS_packFaceMod3 {M : Nat} {mons : List Nat} (hM : mons.length = M) (face : List Int) :
    BSValid M (evalMonomsBS M (packFaceMod3 face) (buildColMasks mons)) ∧
    ∀ k < M, bsGet (evalMonomsBS M (packFaceMod3 face) (buildColMasks mons)) k =
      ((evalMaskZ (mons.getD k 0) face : Int) : ZMod 3) := by
  obtain ⟨hv, hbit⟩ := evalMonomsBS_valid_and_get M (packFaceMod3 face) mons hM
    (fun v hv ↦ faceGet_packFaceMod3_lt3 face v hv)
  refine ⟨hv, fun k hk ↦ ?_⟩
  rw [hbit k hk, evalMaskZ_eq_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases hb : (mons.getD k 0).testBit v = true
  · simp only [hb, ↓reduceIte, faceGet_packFaceMod3_zmod3 face v (Finset.mem_range.mp hv)]
  · have hbf : (mons.getD k 0).testBit v = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.cast_one]

/-- Bit-sliced pair defect: `li - l0 + ui - u0` (`isAnti = false`) or `li - l0 - ui + u0` (`isAnti = true`). -/
def bsPairDefect4 (N : Nat) (isAnti : Bool) (li l0 ui u0 : Nat × Nat) : Nat × Nat :=
  let allOnes := (1 <<< N) - 1
  if isAnti then
    bsAdd allOnes (bsAdd allOnes li (bsNeg l0)) (bsAdd allOnes (bsNeg ui) u0)
  else
    bsAdd allOnes (bsAdd allOnes li (bsNeg l0)) (bsAdd allOnes ui (bsNeg u0))

theorem bsPairDefect4_valid_and_get {N : Nat} (isAnti : Bool) {li l0 ui u0 : Nat × Nat}
    (hli : BSValid N li) (hl0 : BSValid N l0) (hui : BSValid N ui) (hu0 : BSValid N u0) :
    BSValid N (bsPairDefect4 N isAnti li l0 ui u0) ∧
    ∀ k < N, bsGet (bsPairDefect4 N isAnti li l0 ui u0) k =
      if isAnti then (bsGet li k - bsGet l0 k) - (bsGet ui k - bsGet u0 k)
      else (bsGet li k - bsGet l0 k) + (bsGet ui k - bsGet u0 k) := by
  unfold bsPairDefect4
  cases isAnti
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := bsValid_add hli (bsValid_neg hl0)
    have h2 := bsValid_add hui (bsValid_neg hu0)
    refine ⟨bsValid_add h1 h2, fun k hk ↦ ?_⟩
    rw [bsGet_add h1 h2 hk, bsGet_add hli (bsValid_neg hl0) hk, bsGet_add hui (bsValid_neg hu0) hk,
        bsGet_neg hl0, bsGet_neg hu0]; ring
  · simp only [↓reduceIte]
    have h1 := bsValid_add hli (bsValid_neg hl0)
    have h2 := bsValid_add (bsValid_neg hui) hu0
    refine ⟨bsValid_add h1 h2, fun k hk ↦ ?_⟩
    rw [bsGet_add h1 h2 hk, bsGet_add hli (bsValid_neg hl0) hk, bsGet_add (bsValid_neg hui) hu0 hk,
        bsGet_neg hl0, bsGet_neg hui]; ring

/-- Reversal `rev4` on a 16-bit vertex-set mask. -/
def revMask4Set (m : Nat) : Nat :=
  (List.range 16).foldl (fun acc v ↦ if m.testBit v then acc ||| (1 <<< revMask4 v) else acc) 0

/-- Bitmask with bit `k = 1` iff `mons[k] ≠ revMask4Set mons[k]`. -/
def buildNonFixedMask (mons : List Nat) : Nat :=
  (mons.zipIdx).foldl (fun acc (m, k) ↦ if m != revMask4Set m then acc ||| (1 <<< k) else acc) 0

theorem buildNonFixedMask_testBit (mons : List Nat) (k : Nat) (hk : k < mons.length) :
    (buildNonFixedMask mons).testBit k = decide (mons.getD k 0 ≠ revMask4Set (mons.getD k 0)) := by
  unfold buildNonFixedMask
  have hgen : ∀ (l : List (Nat × Nat)) (acc : Nat),
      (l.foldl (fun a (m, idx) ↦ if m != revMask4Set m then a ||| (1 <<< idx) else a) acc).testBit k =
      (acc.testBit k || l.any fun (m, idx) ↦ (m != revMask4Set m) && decide (idx = k)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc; rcases p with ⟨m, idx⟩
      simp only [List.foldl_cons, List.any_cons]
      by_cases hne : (m != revMask4Set m) = true
      · rw [ite_eq_left hne, ih, Nat.testBit_or, testBit_pow2_self', hne, Bool.true_and, Bool.or_assoc]
      · have hf : (m != revMask4Set m) = false := Bool.eq_false_iff.mpr hne
        rw [ite_eq_right (by simp [hf]), ih, hf, Bool.false_and, Bool.false_or]
  rw [hgen, Nat.zero_testBit, Bool.false_or]
  cases hb : decide (mons.getD k 0 ≠ revMask4Set (mons.getD k 0))
  · cases h : (mons.zipIdx).any fun (m, idx) ↦ (m != revMask4Set m) && decide (idx = k)
    · rfl
    · rw [List.any_eq_true] at h
      obtain ⟨⟨m, idx⟩, hmem, ha⟩ := h
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
      have hik : i = k := by have := of_decide_eq_true (Bool.and_eq_true _ _ ▸ ha).2; omega
      subst hik
      have hm_eq : mons.getD i 0 = m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, heq.1]
      have ha1 := (Bool.and_eq_true _ _ ▸ ha).1
      have hne' : m ≠ revMask4Set m := by simpa [bne] using ha1
      rw [hm_eq, decide_eq_true hne'] at hb; exact Bool.noConfusion hb
  · rw [List.any_eq_true]
    refine ⟨(mons.getD k 0, k), ?_, ?_⟩
    · have hmem := List.getElem_mem (l := mons.zipIdx) (n := k) (by simp [hk])
      simp only [List.getElem_zipIdx, Nat.zero_add] at hmem
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    · have hne' : mons.getD k 0 ≠ revMask4Set (mons.getD k 0) := of_decide_eq_true hb
      have hbne : (mons.getD k 0 != revMask4Set (mons.getD k 0)) = true := bne_iff_ne.mpr hne'
      simp only [hbne, decide_true, Bool.and_self]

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

theorem evalRevFaceBS_packFaceMod3 {N : Nat} (isOdd : Bool) {mons : List Nat} (hN : mons.length = N)
    (face : List Int) :
    BSValid N (evalRevFaceBS N isOdd (buildNonFixedMask mons)
      (buildColMasks mons) (buildColMasks (mons.map revMask4Set)) (packFaceMod3 face)) ∧
    ∀ k < N, bsGet (evalRevFaceBS N isOdd (buildNonFixedMask mons)
      (buildColMasks mons) (buildColMasks (mons.map revMask4Set)) (packFaceMod3 face)) k =
      ((evalRevMaskZ isOdd (mons.getD k 0) face : Int) : ZMod 3) := by
  have h1 := evalMonomsBS_packFaceMod3 hN face
  have h2 := evalMonomsBS_packFaceMod3 (by simp [hN] : (mons.map revMask4Set).length = N) face
  have hget2 : ∀ k < N, (mons.map revMask4Set).getD k 0 = revMask4Set (mons.getD k 0) := fun k hk ↦ by
    have hkl : k < mons.length := hN.symm ▸ hk
    simp [List.getD_eq_getElem?_getD, hkl]
  unfold evalRevFaceBS
  cases isOdd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set nf := buildNonFixedMask mons
    set v2 := evalMonomsBS N (packFaceMod3 face) (buildColMasks (mons.map revMask4Set))
    have hlt_bit : ∀ {x k}, x < 1 <<< N → N ≤ k → x.testBit k = false := fun hx hk ↦
      testBit_false_of_lt' (lt_of_lt_of_le hx
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) hk))
    have hv2' : BSValid N (v2.1 &&& nf, v2.2 &&& nf) :=
      ⟨lt_shiftLeft_of_testBit' fun k hk ↦ by simp [hlt_bit h2.1.1 hk],
       lt_shiftLeft_of_testBit' fun k hk ↦ by simp [hlt_bit h2.1.2.1 hk],
       fun k h ↦ by simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h2.1.2.2 k ⟨h.1.1, h.2.1⟩⟩
    refine ⟨bsValid_add h1.1 hv2', fun k hk ↦ ?_⟩
    rw [bsGet_add h1.1 hv2' hk, h1.2 k hk]
    have hbit2 : bsGet (v2.1 &&& nf, v2.2 &&& nf) k =
        if mons.getD k 0 = revMask4Set (mons.getD k 0) then 0 else bsGet v2 k := by
      have hnf : nf.testBit k = decide (mons.getD k 0 ≠ revMask4Set (mons.getD k 0)) :=
        buildNonFixedMask_testBit mons k (hN.symm ▸ hk)
      unfold bsGet bsDigit
      simp only [Nat.testBit_and, hnf]
      by_cases heq : mons.getD k 0 = revMask4Set (mons.getD k 0)
      · rw [ite_eq_left heq, decide_eq_false (not_not.mpr heq)]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      · rw [ite_eq_right heq, decide_eq_true heq]
        simp only [Bool.and_true]
    rw [hbit2, h2.2 k hk, hget2 k hk]
    unfold evalRevMaskZ
    dsimp only
    rw [ite_eq_right Bool.false_ne_true]
    by_cases heq : mons.getD k 0 = revMask4Set (mons.getD k 0)
    · rw [ite_eq_left heq, ite_eq_left (beq_iff_eq.mpr heq), add_zero]
    · rw [ite_eq_right heq, ite_eq_right (by rw [beq_false_of_ne heq]; exact Bool.false_ne_true), Int.cast_add]
  · simp only [↓reduceIte]
    refine ⟨bsValid_add h1.1 (bsValid_neg h2.1), fun k hk ↦ ?_⟩
    rw [bsGet_add h1.1 (bsValid_neg h2.1) hk, bsGet_neg h2.1, h1.2 k hk, h2.2 k hk, hget2 k hk]
    unfold evalRevMaskZ; simp [sub_eq_add_neg]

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

private theorem IdxTrie.get_set_lt16 (t : IdxTrie) {k m idx : Nat}
    (_ht : ∀ d, t ≠ .leaf d) (hk : k < 65536) (hm : m < 65536)
    (hfresh : IdxTrie.get 16 t k = none) :
    IdxTrie.get 16 (IdxTrie.set 16 t k idx) m =
      if k = m then some idx else IdxTrie.get 16 t m := by
  have hgen : ∀ (d : Nat) (t : IdxTrie) (k m : Nat),
      IdxTrie.get d t k = none →
      IdxTrie.get d (IdxTrie.set d t k idx) m =
        if k % 2 ^ d = m % 2 ^ d then some idx else IdxTrie.get d t m := by
    intro d; induction d with
    | zero =>
      intro t k m _
      simp [IdxTrie.set, IdxTrie.get, Nat.mod_one]
    | succ d ih =>
      intro t k m hfr
      have hbit : ∀ x : Nat, (x &&& 1 == 0) = decide (x % 2 = 0) := fun x ↦ by
        rw [Nat.and_one_is_mod]; cases x % 2 <;> simp
      have hmod : ∀ x : Nat, x % 2 ^ (d + 1) = (x / 2) % 2 ^ d * 2 + x % 2 := fun x ↦ by
        have h1 : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
        have h2 : 2 ^ d * ((x / 2) / 2 ^ d) + (x / 2) % 2 ^ d = x / 2 := Nat.div_add_mod (x / 2) (2 ^ d)
        have hlt : (x / 2) % 2 ^ d * 2 + x % 2 < 2 ^ (d + 1) := by
          have ha := Nat.mod_lt (x / 2) (Nat.two_pow_pos d)
          have hb := Nat.mod_lt x (by omega : 0 < 2)
          rw [pow_succ]; omega
        have hx : x = 2 ^ (d + 1) * ((x / 2) / 2 ^ d) + ((x / 2) % 2 ^ d * 2 + x % 2) := by
          conv_lhs => rw [← h1, ← h2]
          rw [pow_succ]; ring
        conv_lhs => rw [hx]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hshr : ∀ x : Nat, x >>> 1 = x / 2 := fun x ↦ by simp [Nat.shiftRight_eq_div_pow]
      have hemp : ∀ (n x : Nat), IdxTrie.get n .empty x = none := fun n x ↦ by cases n <;> rfl
      cases t with
      | leaf v => simp [IdxTrie.get] at hfr
      | empty =>
        simp only [IdxTrie.set, hbit]
        by_cases hk2 : k % 2 = 0 <;> by_cases hm2 : m % 2 = 0
        · simp only [hk2, hm2, decide_true, ite_true, IdxTrie.get, hbit, hshr, ih .empty _ _ (hemp _ _), hemp]
          have : (k % 2 ^ (d + 1) = m % 2 ^ (d + 1)) ↔ (k / 2) % 2 ^ d = (m / 2) % 2 ^ d := by
            rw [hmod k, hmod m, hk2, hm2]; omega
          simp [this]
        · simp only [decide_eq_true hk2, decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hemp]
          have : k % 2 ^ (d + 1) ≠ m % 2 ^ (d + 1) := by rw [hmod k, hmod m, hk2]; omega
          simp [this]
        · simp only [decide_eq_false hk2, decide_eq_true hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hemp]
          have : k % 2 ^ (d + 1) ≠ m % 2 ^ (d + 1) := by rw [hmod k, hmod m, hm2]; omega
          simp [this]
        · simp only [decide_eq_false hk2, decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hshr, ih .empty _ _ (hemp _ _), hemp]
          have hk1 : k % 2 = 1 := by omega
          have hm1 : m % 2 = 1 := by omega
          have : (k % 2 ^ (d + 1) = m % 2 ^ (d + 1)) ↔ (k / 2) % 2 ^ d = (m / 2) % 2 ^ d := by
            rw [hmod k, hmod m, hk1, hm1]; omega
          simp [this]
      | node l r =>
        simp only [IdxTrie.set, hbit]
        simp only [IdxTrie.get, hbit, hshr] at hfr
        by_cases hk2 : k % 2 = 0 <;> by_cases hm2 : m % 2 = 0
        · simp only [hk2, decide_true, ite_true] at hfr
          simp only [hk2, hm2, decide_true, ite_true, IdxTrie.get, hbit, hshr, ih l _ _ hfr]
          have : (k % 2 ^ (d + 1) = m % 2 ^ (d + 1)) ↔ (k / 2) % 2 ^ d = (m / 2) % 2 ^ d := by
            rw [hmod k, hmod m, hk2, hm2]; omega
          simp [this]
        · simp only [decide_eq_true hk2, decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hshr]
          have : k % 2 ^ (d + 1) ≠ m % 2 ^ (d + 1) := by rw [hmod k, hmod m, hk2]; omega
          simp [this]
        · simp only [decide_eq_false hk2, decide_eq_true hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hshr]
          have : k % 2 ^ (d + 1) ≠ m % 2 ^ (d + 1) := by rw [hmod k, hmod m, hm2]; omega
          simp [this]
        · simp only [decide_eq_false hk2, Bool.false_eq_true, ↓reduceIte] at hfr
          simp only [decide_eq_false hk2, decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte, IdxTrie.get, hbit, hshr, ih r _ _ hfr]
          have hk1 : k % 2 = 1 := by omega
          have hm1 : m % 2 = 1 := by omega
          have : (k % 2 ^ (d + 1) = m % 2 ^ (d + 1)) ↔ (k / 2) % 2 ^ d = (m / 2) % 2 ^ d := by
            rw [hmod k, hmod m, hk1, hm1]; omega
          simp [this]
  rw [hgen 16 t k m hfresh, show (2 ^ 16 : Nat) = 65536 by norm_num, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm]

theorem IdxTrie.get_build_spec {mons : List Nat}
    (hlt : ∀ m ∈ mons, m < 65536) (hnd : mons.Nodup) (m : Nat) (hm : m < 65536) :
    IdxTrie.get 16 (IdxTrie.build mons) m =
      ((mons.zipIdx).find? (fun p : Nat × Nat ↦ p.1 == m)).map Prod.snd := by
  have hgen : ∀ (l : List (Nat × Nat)) (t : IdxTrie),
      (∀ p ∈ l, p.1 < 65536) →
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, IdxTrie.get 16 t p.1 = none) →
      IdxTrie.get 16 (l.foldl (fun a (x, k) ↦ IdxTrie.set 16 a x k) t) m =
        match l.find? (fun p ↦ p.1 == m) with
        | some p => some p.2
        | none => IdxTrie.get 16 t m := by
    intro l
    induction l with
    | nil => intro t _ _ _; simp
    | cons hd tl ih =>
      intro t hlt' hnd' hfr
      rcases hd with ⟨x, k⟩
      simp only [List.map_cons, List.nodup_cons] at hnd'
      simp only [List.foldl_cons, List.find?_cons]
      have hx_lt : x < 65536 := hlt' (x, k) (by simp)
      have htl_lt : ∀ p ∈ tl, p.1 < 65536 := fun p hp ↦ hlt' p (by simp [hp])
      have hfr_x : IdxTrie.get 16 t x = none := hfr (x, k) (by simp)
      have hfr_tl : ∀ p ∈ tl, IdxTrie.get 16 (IdxTrie.set 16 t x k) p.1 = none := by
        intro p hp
        have hne : x ≠ p.1 := fun h ↦ hnd'.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hp)
        rw [IdxTrie.get_set_lt16 t (fun _ _ ↦ by simp_all [IdxTrie.get]) hx_lt (htl_lt p hp) hfr_x,
            ite_eq_right hne]
        exact hfr p (by simp [hp])
      rw [ih _ htl_lt hnd'.2 hfr_tl]
      by_cases hxm : x = m
      · subst hxm
        have hnone : tl.find? (fun p ↦ p.1 == x) = none := by
          rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]
          exact fun h ↦ hnd'.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hp)
        rw [hnone, beq_self_eq_true, IdxTrie.get_set_lt16 t (fun _ _ ↦ by simp_all [IdxTrie.get]) hx_lt hm hfr_x,
            ite_eq_left rfl]
      · simp only [beq_false_of_ne hxm]
        cases hfind : tl.find? (fun p ↦ p.1 == m) with
        | some p => rfl
        | none =>
          rw [IdxTrie.get_set_lt16 t (fun _ _ ↦ by simp_all [IdxTrie.get]) hx_lt hm hfr_x,
              ite_eq_right hxm]
  have h1 : ∀ p ∈ mons.zipIdx, p.1 < 65536 := by
    intro p hp; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hp
    simp only [List.length_zipIdx] at hi; simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    rw [← heq]; exact hlt _ (List.getElem_mem hi)
  have h2 : (mons.zipIdx.map Prod.fst).Nodup := by
    have : mons.zipIdx.map Prod.fst = mons := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    rwa [this]
  unfold IdxTrie.build
  rw [hgen mons.zipIdx .empty h1 h2 (fun _ _ ↦ rfl)]
  cases (mons.zipIdx).find? (fun p ↦ p.1 == m) <;> rfl

/-- Add `±1 (mod 3)` into a single column `k` of a bit-sliced `(hi, lo)` pair. -/
def bsAddEntry (N : Nat) (v : Nat × Nat) (k : Nat) (isNeg : Bool) : Nat × Nat :=
  let bit := 1 <<< k
  let e : Nat × Nat := if isNeg then (bit, 0) else (0, bit)
  bsAdd ((1 <<< N) - 1) v e

theorem bsAddEntry_valid_and_get {N k : Nat} {v : Nat × Nat} (hv : BSValid N v) (hk : k < N)
    (isNeg : Bool) :
    BSValid N (bsAddEntry N v k isNeg) ∧
    ∀ j < N, bsGet (bsAddEntry N v k isNeg) j =
      bsGet v j + (if j = k then (if isNeg then (-1 : ZMod 3) else 1) else 0) := by
  have hlt : 1 <<< k < 1 <<< N := by
    simp only [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hk
  have hpos : 0 < 1 <<< N := Nat.pos_of_ne_zero (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  have he : BSValid N (if isNeg then (1 <<< k, 0) else (0, 1 <<< k)) := by
    cases isNeg
    · exact ⟨hpos, hlt, fun j h ↦ by simp at h⟩
    · exact ⟨hlt, hpos, fun j h ↦ by simp at h⟩
  refine ⟨bsValid_add hv he, fun j hj ↦ ?_⟩
  unfold bsAddEntry
  rw [bsGet_add hv he hj]
  congr 1
  cases isNeg <;> by_cases hjk : j = k
  · subst hjk; simp [bsGet, bsDigit]
  · have htb : (1 <<< k).testBit j = false := by rw [testBit_pow2_self', decide_eq_false (Ne.symm hjk)]
    simp [bsGet, bsDigit, htb, hjk]
  · subst hjk; simp [bsGet, bsDigit]; decide
  · have htb : (1 <<< k).testBit j = false := by rw [testBit_pow2_self', decide_eq_false (Ne.symm hjk)]
    simp [bsGet, bsDigit, htb, hjk]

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

/-- Exact integer `δ_±` coefficient of orbit `k` (`rep = mons[k]`) in row `T`! -/
def deltaCoeffZ (isOdd : Bool) (T rep : Nat) : Int :=
  ∑ v ∈ Finset.range 16,
    if T.testBit v then 0
    else
      let S := T ||| (1 <<< v)
      let Sr := revMask4Set S
      if min S Sr = rep then
        if isOdd then (if S = Sr then 0 else if S < Sr then g4MaskZ v else -g4MaskZ v)
        else g4MaskZ v
      else 0

theorem deltaRowBS_valid_and_get {N : Nat} (isOdd : Bool) {mons : List Nat}
    (hN : mons.length = N) (hlt : ∀ m ∈ mons, m < 65536) (hnd : mons.Nodup)
    (T : Nat) (hT : T < 65536) :
    BSValid N (deltaRowBS N isOdd (IdxTrie.build mons) T) ∧
    ∀ k < N, bsGet (deltaRowBS N isOdd (IdxTrie.build mons) T) k =
      ((deltaCoeffZ isOdd T (mons.getD k 0) : Int) : ZMod 3) := by
  have htrie := IdxTrie.get_build_spec hlt hnd
  have hstep_gen : ∀ n ≤ 16,
      BSValid N ((List.range n).foldl (fun acc v ↦
        if T.testBit v then acc
        else
          let S := T ||| (1 <<< v)
          let Sr := revMask4Set S
          let rep := min S Sr
          match IdxTrie.get 16 (IdxTrie.build mons) rep with
          | none => acc
          | some k =>
            if isOdd && S == Sr then acc
            else bsAddEntry N acc k (xor (g4MaskZ v == -1) (isOdd && (Sr < S)))) bsZero) ∧
      ∀ k < N, bsGet ((List.range n).foldl (fun acc v ↦
        if T.testBit v then acc
        else
          let S := T ||| (1 <<< v)
          let Sr := revMask4Set S
          let rep := min S Sr
          match IdxTrie.get 16 (IdxTrie.build mons) rep with
          | none => acc
          | some k =>
            if isOdd && S == Sr then acc
            else bsAddEntry N acc k (xor (g4MaskZ v == -1) (isOdd && (Sr < S)))) bsZero) k =
        ∑ v ∈ Finset.range n,
          ((if T.testBit v then (0 : Int)
            else
              let S := T ||| (1 <<< v)
              let Sr := revMask4Set S
              if min S Sr = mons.getD k 0 then
                if isOdd then (if S = Sr then 0 else if S < Sr then g4MaskZ v else -g4MaskZ v)
                else g4MaskZ v
              else 0 : Int) : ZMod 3) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨bsValid_zero N, fun k _ ↦ by simp [bsGet_zero]⟩
    | succ n ih =>
      obtain ⟨hv_prev, hb_prev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range n).foldl _ bsZero
      by_cases hTn : T.testBit n = true
      · simp only [hTn, ↓reduceIte]
        refine ⟨hv_prev, fun k hk ↦ ?_⟩
        rw [Finset.sum_range_succ, hb_prev k hk, ite_eq_left hTn, Int.cast_zero, add_zero]
      · have hTnf : T.testBit n = false := Bool.eq_false_iff.mpr hTn
        simp only [hTnf, Bool.false_eq_true, ↓reduceIte]
        set S := T ||| (1 <<< n)
        set Sr := revMask4Set S
        set rep := min S Sr
        have hS_lt : S < 65536 := Nat.or_lt_two_pow (n := 16) hT (by
          have : ∀ i : Fin 16, 1 <<< i.val < 2 ^ 16 := by decide
          exact this ⟨n, by omega⟩)
        have hrep_lt : rep < 65536 := lt_of_le_of_lt (min_le_left _ _) hS_lt
        have hget := htrie rep hrep_lt
        cases hopt : IdxTrie.get 16 (IdxTrie.build mons) rep with
        | none =>
          rw [hopt] at hget
          have hno_k : ∀ k < N, rep ≠ mons.getD k 0 := by
            intro k hk heq
            have hkl : k < mons.length := hN.symm ▸ hk
            have hmem : (mons.getD k 0, k) ∈ mons.zipIdx := by
              have := List.getElem_mem (l := mons.zipIdx) (n := k) (by simp [hkl])
              simp only [List.getElem_zipIdx, Nat.zero_add] at this
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
            have hsome : ((mons.zipIdx).find? (fun p ↦ p.1 == rep)).isSome := by
              rw [List.find?_isSome]; exact ⟨(mons.getD k 0, k), hmem, by simp [heq]⟩
            cases hf : (mons.zipIdx).find? (fun p ↦ p.1 == rep) with
            | none => simp [hf] at hsome
            | some p => rw [hf] at hget; simp at hget
          refine ⟨hv_prev, fun k hk ↦ ?_⟩
          rw [Finset.sum_range_succ, hb_prev k hk, ite_eq_right (by simp [hTnf]),
              ite_eq_right (hno_k k hk), Int.cast_zero, add_zero]
        | some idx =>
          rw [hopt] at hget
          have hidx_eq : idx < N ∧ mons.getD idx 0 = rep := by
            cases hf : (mons.zipIdx).find? (fun p ↦ p.1 == rep) with
            | none => rw [hf] at hget; simp at hget
            | some p =>
              rw [hf] at hget
              have hp2 : p.2 = idx := Option.some.inj hget.symm
              have hmem := List.mem_of_find?_eq_some hf
              have hpred : p.1 = rep := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == rep) hf)
              obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
              simp only [List.length_zipIdx] at hi
              simp only [List.getElem_zipIdx, Nat.zero_add] at heq
              have hi_idx : i = idx := by rw [← hp2, ← heq]
              subst hi_idx
              refine ⟨hN ▸ hi, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              have : mons[i] = p.1 := congrArg Prod.fst heq
              rw [this, hpred]
          have huniq_k : ∀ k < N, rep = mons.getD k 0 ↔ k = idx := by
            intro k hk; constructor
            · intro heq
              have hkl : k < mons.length := hN.symm ▸ hk
              have h1 : mons[k]'hkl = mons[idx]'(hN.symm ▸ hidx_eq.1) := by
                have := hidx_eq.2.trans heq
                simpa [List.getD_eq_getElem?_getD, hkl, hN.symm ▸ hidx_eq.1] using this.symm
              exact (List.Nodup.getElem_inj_iff hnd).mp h1
            · rintro rfl; exact hidx_eq.2.symm
          dsimp only
          by_cases hskip : (isOdd && (S == Sr)) = true
          · rw [ite_eq_left hskip]
            have his : isOdd = true := (Bool.and_eq_true _ _ ▸ hskip).1
            have hSSr : S = Sr := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hskip).2
            refine ⟨hv_prev, fun k hk ↦ ?_⟩
            rw [Finset.sum_range_succ, hb_prev k hk, ite_eq_right (by rw [hTnf]; exact Bool.false_ne_true)]
            by_cases hki : rep = mons.getD k 0
            · dsimp only [rep, S, Sr] at hki hSSr
              rw [ite_eq_left hki, ite_eq_left his, ite_eq_left hSSr, Int.cast_zero, add_zero]
            · dsimp only [rep, S, Sr] at hki
              rw [ite_eq_right hki, Int.cast_zero, add_zero]
          · rw [ite_eq_right hskip]
            have hadd := bsAddEntry_valid_and_get hv_prev hidx_eq.1 (xor (g4MaskZ n == -1) (isOdd && decide (Sr < S)))
            refine ⟨hadd.1, fun k hk ↦ ?_⟩
            rw [hadd.2 k hk, Finset.sum_range_succ, hb_prev k hk]
            congr 1
            have hTne : T.testBit n ≠ true := by rw [hTnf]; exact Bool.false_ne_true
            rw [ite_eq_right hTne]
            by_cases hki : k = idx
            · rw [ite_eq_left hki, ite_eq_left ((huniq_k k hk).mpr hki)]
              have hg_cases : g4MaskZ n = 1 ∨ g4MaskZ n = -1 := by
                unfold g4MaskZ; split_ifs <;> simp
              cases isOdd
              · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
                rcases hg_cases with h | h <;> simp [h]
              · simp only [Bool.true_and, ↓reduceIte]
                have hne : S ≠ Sr := by
                  intro heq; apply hskip; simp [heq]
                rw [ite_eq_right hne]
                by_cases hlt' : S < Sr
                · have hnot : ¬ (Sr < S) := by omega
                  have hlt'' : T ||| 1 <<< n < revMask4Set (T ||| 1 <<< n) := hlt'
                  rw [ite_eq_left hlt'']
                  simp only [hnot, decide_false, Bool.xor_false]
                  rcases hg_cases with h | h <;> simp [h]
                · have hgt' : Sr < S := by omega
                  have hlt'' : ¬ (T ||| 1 <<< n < revMask4Set (T ||| 1 <<< n)) := hlt'
                  rw [ite_eq_right hlt'']
                  simp only [hgt', decide_true, Bool.xor_true]
                  rcases hg_cases with h | h <;> simp [h]
            · rw [ite_eq_right hki, ite_eq_right (fun h ↦ hki ((huniq_k k hk).mp h)), Int.cast_zero]
  obtain ⟨hv, hb⟩ := hstep_gen 16 le_rfl
  refine ⟨hv, fun k hk ↦ ?_⟩
  rw [deltaRowBS, hb k hk, deltaCoeffZ, Int.cast_sum]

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

/-! ## Section 5: `Deg2Anti` (`W10` exact ℤ check), `Deg3Anti` (`maj2Lo` exact ℤ check), `Deg3Sym` (forcing) -/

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
      -- antiUp2[v] = up2[15 - v]!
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

/-! ## Section 6: Soundness proofs & master injectivity theorems -/

private theorem row_dot_from_check {N : Nat} {bGroups : List (Nat × Nat × Nat × Nat)}
    {row : Nat × Nat} {rowIdx q : Nat}
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true) (hrow : BSValid N row)
    (hqlt : q < 1 <<< (laneW * N)) (hqmask : (q &&& repMask (laneMask - ((1 <<< 11) - 1)) N) = 0)
    (hmul : 3 * q + (1 <<< (laneW * rowIdx)) = mulRowFour (buildTables bGroups) row.1 row.2 0)
    (j : Fin N) :
    (∑ k : Fin N, bsGet row k.val *
      ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)) =
      if rowIdx = j.val then 1 else 0 :=
  row_dot_eq_delta hN hsmall hb hrow.1 hrow.2.1 hqlt (beq_iff_eq.mpr hqmask) hmul j

private def flattenPtChunks (chunks : List (List (List Int × List (Nat × Nat × Nat)))) :
    List (Nat × List Int × Nat × Nat) :=
  chunks.flatMap fun ch ↦ ch.flatMap fun (pt, sfs) ↦ sfs.map fun (ri, fi, q) ↦ (ri, pt, fi, q)

private theorem checkPtChunkCoverage_spec {N : Nat}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hcov : checkPtChunkCoverage N chunks = true) :
    (flattenPtChunks chunks).length = N ∧
    (∀ i : Fin N, ((flattenPtChunks chunks)[i.val]'(by
      simp only [checkPtChunkCoverage, Bool.and_eq_true, beq_iff_eq] at hcov
      have := congrArg List.length hcov.1
      simp only [List.length_map, List.length_range] at this
      have hlen' : (flattenPtChunks chunks).length = N := by simpa [flattenPtChunks] using this
      exact hlen'.symm ▸ i.isLt)).1 = i.val) ∧
    (∀ r ∈ flattenPtChunks chunks, r.2.1.length = 26 ∧ 1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 4) := by
  simp only [checkPtChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨hrange, hvalid⟩ := hcov
  have hlen : (flattenPtChunks chunks).length = N := by
    have := congrArg List.length hrange
    simpa [flattenPtChunks] using this
  refine ⟨hlen, fun i ↦ ?_, fun r hr ↦ ?_⟩
  · have hi_lt : i.val < (flattenPtChunks chunks).length := hlen.symm ▸ i.isLt
    have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [flattenPtChunks] using hi_lt),
        List.getElem?_range i.isLt] at h1
    simpa [flattenPtChunks] using h1
  · have h := hvalid r hr
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- Exact integer defect of a single 16-bit monomial mask `m` under `sym` (`isAnti = false`) or
`anti` (`isAnti = true`) at `(pt, faceIdx)`. -/
def pairDefectMaskZ (isAnti : Bool) (m : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerPlusTopsZ pt
  let dL := evalMaskZ m (linLowerPlusFaceZ pt faceIdx) - evalMaskZ m (linLowerPlusFaceZ pt 0)
  let dU := evalMaskZ m (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx)) -
            evalMaskZ m (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
  if isAnti then dL - dU else dL + dU

/-- Exact integer defect of a `rev4`-orbit monomial `m` under `sym`/`anti` at `(pt, faceIdx)`. -/
def pairDefectRevMaskZ (isAnti isOdd : Bool) (m : Nat) (pt : List Int) (faceIdx : Nat) : Int :=
  let lowTops := linLowerPlusTopsZ pt
  let dL := evalRevMaskZ isOdd m (linLowerPlusFaceZ pt faceIdx) - evalRevMaskZ isOdd m (linLowerPlusFaceZ pt 0)
  let dU := evalRevMaskZ isOdd m (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx)) -
            evalRevMaskZ isOdd m (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
  if isAnti then dL - dU else dL + dU

/-- **Master Plain Monomial Block Injectivity** (used by `Deg2Sym`). -/
theorem plain_monom_injective_of_chunks {N : Nat} {isAnti : Bool}
    {mons : List Nat} {colMasks : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hM : mons.length = N) (hcol : colMasks = buildColMasks mons)
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkPtChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPlainMonomChunk N isAnti colMasks (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N, (pairDefectMaskZ isAnti (mons.getD k.val 0) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  subst hcol
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  set flat := flattenPtChunks chunks
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    pairDefectMaskZ isAnti (mons.getD k.val 0) r.2.1 r.2.2.1
  let B : Matrix (Fin N) (Fin N) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := hrow_idx i
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hchk := hchunks ch hch
    simp only [checkPlainMonomChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    set lowTops := linLowerPlusTopsZ pt
    have hl0 := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt 0)
    have hu0 := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
    have hli := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt faceIdx)
    have hui := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))
    have hrow := bsPairDefect4_valid_and_get isAnti hli.1 hl0.1 hui.1 hu0.1
    have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    refine Eq.trans ?_ (by simpa [B, hrow_eq, Fin.ext_iff] using hdot)
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
    dsimp only [M]; rw [hpt_eq, hface_eq]
    rw [hrow.2 k.val k.isLt, hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hui.2 k.val k.isLt, hu0.2 k.val k.isLt]
    unfold pairDefectMaskZ; cases isAnti <;> simp [lowTops]
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows _ (List.getElem_mem hi_lt)
    exact hc _ _ hok.1 hok.2.1 hok.2.2

/-- **Master `rev4`-Split Monomial Block Injectivity** (used by all 4 `Deg4` blocks!). -/
theorem rev_monom_injective_of_chunks {N : Nat} {isAnti isOdd : Bool}
    {mons : List Nat} {nonFixedMask : Nat} {colMasks1 colMasks2 : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hM : mons.length = N)
    (hcol1 : colMasks1 = buildColMasks mons)
    (hcol2 : colMasks2 = buildColMasks (mons.map revMask4Set))
    (hnf : nonFixedMask = buildNonFixedMask mons)
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkPtChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2
      (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N, (pairDefectRevMaskZ isAnti isOdd (mons.getD k.val 0) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  subst hcol1 hcol2 hnf
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  set flat := flattenPtChunks chunks
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    pairDefectRevMaskZ isAnti isOdd (mons.getD k.val 0) r.2.1 r.2.2.1
  let B : Matrix (Fin N) (Fin N) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := hrow_idx i
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hchk := hchunks ch hch
    simp only [checkRevMonomChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    set lowTops := linLowerPlusTopsZ pt
    have hl0 := evalRevFaceBS_packFaceMod3 isOdd hM (linLowerPlusFaceZ pt 0)
    have hu0 := evalRevFaceBS_packFaceMod3 isOdd hM (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
    have hli := evalRevFaceBS_packFaceMod3 isOdd hM (linLowerPlusFaceZ pt faceIdx)
    have hui := evalRevFaceBS_packFaceMod3 isOdd hM (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))
    have hrow := bsPairDefect4_valid_and_get isAnti hli.1 hl0.1 hui.1 hu0.1
    have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    refine Eq.trans ?_ (by simpa [B, hrow_eq, Fin.ext_iff] using hdot)
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
    dsimp only [M]; rw [hpt_eq, hface_eq]
    rw [hrow.2 k.val k.isLt, hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hui.2 k.val k.isLt, hu0.2 k.val k.isLt]
    unfold pairDefectRevMaskZ; cases isAnti <;> simp [lowTops]
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows _ (List.getElem_mem hi_lt)
    exact hc _ _ hok.1 hok.2.1 hok.2.2

/-- **Master Mixed `[δ_± ; D_5^(±)]` `rev4`-Split Block Injectivity** (used by all 4 `Deg5` blocks!). -/
theorem mixed_deg5_injective_of_chunks {N : Nat} {isAnti isOdd : Bool}
    {mons : List Nat} {nonFixedMask : Nat} {colMasks1 colMasks2 : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {dChunks : List (List (Nat × Nat × Nat))}
    {pChunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hM : mons.length = N)
    (hMlt : ∀ m ∈ mons, m < 65536) (hMnd : mons.Nodup)
    (hcol1 : colMasks1 = buildColMasks mons)
    (hcol2 : colMasks2 = buildColMasks (mons.map revMask4Set))
    (hnf : nonFixedMask = buildNonFixedMask mons)
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkMixedChunkCoverage N dChunks pChunks = true)
    (hdChunks : ∀ ch ∈ dChunks, checkDeltaChunk N isOdd (IdxTrie.build mons) (buildTables bGroups) ch = true)
    (hpChunks : ∀ ch ∈ pChunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2
      (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hcD : ∀ T : Nat, T < 65536 →
      ∑ k : Fin N, (deltaCoeffZ isOdd T (mons.getD k.val 0) : K) * c k = 0)
    (hcP : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N, (pairDefectRevMaskZ isAnti isOdd (mons.getD k.val 0) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  subst hcol1 hcol2 hnf
  simp only [checkMixedChunkCoverage, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨⟨hrange, hdValid⟩, hpValid⟩ := hcov
  set dFlat := dChunks.flatten
  set pFlat := flattenPtChunks pChunks
  have hlen : dFlat.length + pFlat.length = N := by
    have := congrArg List.length hrange
    simp only [List.length_append, List.length_map, List.length_range] at this
    simpa [dFlat, pFlat, flattenPtChunks] using this
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    if hi : i.val < dFlat.length then
      let r := dFlat[i.val]'hi
      deltaCoeffZ isOdd r.2.1 (mons.getD k.val 0)
    else
      let r := pFlat[i.val - dFlat.length]'(by omega)
      pairDefectRevMaskZ isAnti isOdd (mons.getD k.val 0) r.2.1 r.2.2.1
  let B : Matrix (Fin N) (Fin N) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    by_cases hi : i.val < dFlat.length
    · set r := dFlat[i.val]'hi with hr_def
      have hr_row : r.1 = i.val := by
        have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
        rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map,
            List.getElem?_eq_getElem hi, List.getElem?_range i.isLt] at h1
        simpa [hr_def] using h1
      have hr_mem : r ∈ dFlat := List.getElem_mem hi
      have hTlt : r.2.1 < 65536 := hdValid r hr_mem
      rw [List.mem_flatten] at hr_mem
      obtain ⟨ch, hch, hrch⟩ := hr_mem
      have hchk := hdChunks ch hch
      simp only [checkDeltaChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk r hrch
      have hrow := deltaRowBS_valid_and_get isOdd hM hMlt hMnd r.2.1 hTlt
      have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
      refine Eq.trans ?_ (by simpa [B, hr_row, Fin.ext_iff] using hdot)
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
      dsimp only [M]; rw [dite_eq_left hi, hrow.2 k.val k.isLt]
    · have hp_lt : i.val - dFlat.length < pFlat.length := by omega
      set r := pFlat[i.val - dFlat.length]'hp_lt with hr_def
      have hr_row : r.1 = i.val := by
        have h1 := congrArg (fun l : List Nat ↦ l[i.val]?) hrange
        rw [List.getElem?_append_right (by simp; omega), List.length_map, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa [pFlat, flattenPtChunks] using hp_lt),
            List.getElem?_range i.isLt] at h1
        simpa [hr_def, pFlat, flattenPtChunks] using h1
      have hr_mem : r ∈ pFlat := List.getElem_mem hp_lt
      simp only [pFlat, flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hchk := hpChunks ch hch
      simp only [checkRevMonomChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
      set lowTops := linLowerPlusTopsZ pt
      have hl0 := evalRevFaceBS_packFaceMod3 isOdd hM (linLowerPlusFaceZ pt 0)
      have hu0 := evalRevFaceBS_packFaceMod3 isOdd hM (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
      have hli := evalRevFaceBS_packFaceMod3 isOdd hM (linLowerPlusFaceZ pt faceIdx)
      have hui := evalRevFaceBS_packFaceMod3 isOdd hM (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))
      have hrow := bsPairDefect4_valid_and_get isAnti hli.1 hl0.1 hui.1 hu0.1
      have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
      have hpt_eq : r.2.1 = pt := by rw [← heq]
      have hface_eq : r.2.2.1 = faceIdx := by rw [← heq]
      have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
      refine Eq.trans ?_ (by simpa [B, hrow_eq, Fin.ext_iff] using hdot)
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
      dsimp only [M]; rw [dite_eq_right hi, ← hr_def, hpt_eq, hface_eq]
      rw [hrow.2 k.val k.isLt, hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hui.2 k.val k.isLt, hu0.2 k.val k.isLt]
      unfold pairDefectRevMaskZ; cases isAnti <;> simp [lowTops]
  · intro i
    by_cases hi : i.val < dFlat.length
    · have hok := hdValid _ (List.getElem_mem hi)
      simpa only [M, dite_eq_left hi] using hcD _ hok
    · have hp_lt : i.val - dFlat.length < pFlat.length := by omega
      have hok := hpValid _ (List.getElem_mem hp_lt)
      simpa only [M, dite_eq_right hi] using hcP _ _ hok.1.1 hok.1.2 hok.2

/-! ### Exact `Deg2Anti`, `Deg3Anti`, `Deg3Sym` Master Theorems -/

theorem w10BasisZ_lengths : ∀ r : Fin 10, (w10BasisZ.getD r.val []).length = 120 := by
  have hok : ((List.range 10).all fun r ↦ (w10BasisZ.getD r []).length == 120) = true := rfl
  intro r; exact beq_iff_eq.mp (List.all_eq_true.mp hok r.val (List.mem_range.mpr r.isLt))

theorem w10BasisZ_gauge : ∀ (r : Fin 10) (g : Fin 3),
    (w10BasisZ.getD r.val []).getD (gaugePairIdx.getD g.val 0) 0 = 0 := by
  have hok : ((List.range 10).all fun r ↦ (List.range 3).all fun g ↦
      (w10BasisZ.getD r []).getD (gaugePairIdx.getD g 0) 0 == 0) = true := rfl
  intro r g
  simp only [List.all_eq_true, beq_iff_eq] at hok
  exact hok r.val (List.mem_range.mpr r.isLt) g.val (List.mem_range.mpr g.isLt)

theorem w10BasisZ_pivot : ∀ a b : Fin 10,
    (w10BasisZ.getD a.val []).getD (w10PivotIdx.getD b.val 0) 0 = if a = b then 4 else 0 := by
  have hok : ((List.range 10).all fun a ↦ (List.range 10).all fun b ↦
      (w10BasisZ.getD a []).getD (w10PivotIdx.getD b 0) 0 == (if a == b then 4 else 0)) = true := rfl
  intro a b
  simp only [List.all_eq_true, beq_iff_eq] at hok
  have h := hok a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
  by_cases hab : a = b
  · subst hab; simpa using h
  · have hne : a.val ≠ b.val := fun h' ↦ hab (Fin.ext h')
    simpa [hab, hne] using h

private theorem plain_monom_injective_at_rows {N : Nat} {isAnti : Bool}
    {mons : List Nat} {colMasks : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hM : mons.length = N) (hcol : colMasks = buildColMasks mons)
    (hN : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true)
    (hcov : checkPtChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkPlainMonomChunk N isAnti colMasks (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ r ∈ flattenPtChunks chunks,
      ∑ k : Fin N, (pairDefectMaskZ isAnti (mons.getD k.val 0) r.2.1 r.2.2.1 : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 := by
  subst hcol
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  set flat := flattenPtChunks chunks
  let M : Matrix (Fin N) (Fin N) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    pairDefectMaskZ isAnti (mons.getD k.val 0) r.2.1 r.2.2.1
  let B : Matrix (Fin N) (Fin N) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  apply injective_of_zmod3_inv M B
  · intro i j
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    set r := flat[i.val]'hi_lt with hr_def
    have hr_row : r.1 = i.val := hrow_idx i
    have hr_mem : r ∈ flat := List.getElem_mem hi_lt
    simp only [flat, flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
    obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
    have hchk := hchunks ch hch
    simp only [checkPlainMonomChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
    set lowTops := linLowerPlusTopsZ pt
    have hl0 := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt 0)
    have hu0 := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
    have hli := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt faceIdx)
    have hui := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))
    have hrow := bsPairDefect4_valid_and_get isAnti hli.1 hl0.1 hui.1 hu0.1
    have hdot := row_dot_from_check hN hsmall hb hrow.1 hqlt hqmask hmul j
    have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
    have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
    have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
    refine Eq.trans ?_ (by simpa [B, hrow_eq, Fin.ext_iff] using hdot)
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
    dsimp only [M]; rw [hpt_eq, hface_eq]
    rw [hrow.2 k.val k.isLt, hli.2 k.val k.isLt, hl0.2 k.val k.isLt, hui.2 k.val k.isLt, hu0.2 k.val k.isLt]
    unfold pairDefectMaskZ; cases isAnti <;> simp [lowTops]
  · intro i
    have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
    have hok := hvalid_rows _ (List.getElem_mem hi_lt)
    exact hc _ (List.getElem_mem hi_lt)

private theorem checkDeg2AntiChunk_plain {colMasks : List Nat} {tables : List TriTree}
    {ch : List (List Int × List (Nat × Nat × Nat))}
    (h : checkDeg2AntiChunk colMasks tables ch = true) :
    checkPlainMonomChunk 107 true colMasks tables ch = true := by
  simp only [checkPlainMonomChunk, checkDeg2AntiChunk, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro p hp r hr
  exact (h p hp r hr).1

private theorem checkDeg2AntiChunk_kernel {colMasks : List Nat} {tables : List TriTree}
    {ch : List (List Int × List (Nat × Nat × Nat))}
    (h : checkDeg2AntiChunk colMasks tables ch = true) :
    ∀ p ∈ ch, ∀ r ∈ p.2, ∀ a ∈ List.range 10,
      (evalQuadSparse (w10BasisSparse.getD a []) (linLowerPlusFaceZ p.1 r.2.1) -
        (w10BasisSparse.map fun sp ↦ evalQuadSparse sp (linLowerPlusFaceZ p.1 0)).getD a 0) -
      (evalQuadSparse (w10BasisSparse.getD a [])
          (antiFaceZ (linUpperPlusFaceZ p.1 (linLowerPlusTopsZ p.1) r.2.1)) -
        (w10BasisSparse.map fun sp ↦ evalQuadSparse sp
          (antiFaceZ (linUpperPlusFaceZ p.1 (linLowerPlusTopsZ p.1) 0))).getD a 0) = 0 := by
  simp only [checkDeg2AntiChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  intro p hp r hr a ha
  exact (h p hp r hr).2 a ha

/-- **Master `Deg2Anti` Kernel Classification:**
If `h : Fin 120 → K` satisfies `antiDefectPlus = 0` on all integer 26-tuples AND vanishes on the
3 gauge pairs `(0,1), (1,2), (3,5)`, then `h` is a `K`-linear combination of `w10BasisZ[0..9]`! -/
theorem deg2_anti_kernel_of_chunks
    {colMasks : List Nat} {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hcol : colMasks = buildColMasks deg2AntiDepMasks)
    (hN : 107 ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 107 bGroups = true)
    (hcov : checkPtChunkCoverage 107 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg2AntiChunk colMasks (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (h : Fin 120 → K)
    (hgauge : ∀ g : Fin 3, h ⟨gaugePairIdx.getD g.val 0, by revert g; decide⟩ = 0)
    (hh : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (pairDefectMaskZ true ((1 <<< pq.1) ||| (1 <<< pq.2)) pt faceIdx : K) * h j) = 0) :
    ∃ t : Fin 10 → K, ∀ j : Fin 120, h j = ∑ a : Fin 10, t a * ((w10BasisZ.getD a.val []).getD j.val 0 : K) := by
  subst hcol
  have hglt : ∀ g : Fin 3, gaugePairIdx.getD g.val 0 < 120 := by decide
  have hpiv_lt : ∀ a : Fin 10, w10PivotIdx.getD a.val 0 < 120 := by decide
  let t : Fin 10 → K := fun a ↦ h ⟨w10PivotIdx.getD a.val 0, hpiv_lt a⟩ / 4
  refine ⟨t, ?_⟩
  let h' : Fin 120 → K := fun j ↦ h j - ∑ a : Fin 10, t a * ((w10BasisZ.getD a.val []).getD j.val 0 : K)
  have hh'_gauge : ∀ g : Fin 3, h' ⟨gaugePairIdx.getD g.val 0, hglt g⟩ = 0 := by
    intro g; dsimp only [h']; rw [hgauge g]
    have hs : ∑ a : Fin 10, t a * ((w10BasisZ.getD a.val []).getD (gaugePairIdx.getD g.val 0) 0 : K) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [w10BasisZ_gauge a g]; simp
    rw [hs, sub_zero]
  have hh'_piv : ∀ b : Fin 10, h' ⟨w10PivotIdx.getD b.val 0, hpiv_lt b⟩ = 0 := by
    intro b; dsimp only [h', t]
    have hsum : ∑ a : Fin 10,
        (h ⟨w10PivotIdx.getD a.val 0, hpiv_lt a⟩ / 4) *
          ((w10BasisZ.getD a.val []).getD (w10PivotIdx.getD b.val 0) 0 : K) =
        h ⟨w10PivotIdx.getD b.val 0, hpiv_lt b⟩ := by
      have : ∀ a : Fin 10, ((w10BasisZ.getD a.val []).getD (w10PivotIdx.getD b.val 0) 0 : K) =
          if a = b then (4 : K) else 0 := fun a ↦ by
        rw [w10BasisZ_pivot a b]; split_ifs <;> simp
      simp_rw [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h4 : (4 : K) ≠ 0 := by norm_num
      field_simp [h4]
    rw [hsum, sub_self]
  -- Map `Fin 107` dependent masks to `Fin 120` indices!
  let depIdx107 : List Nat := (List.range 120).filter fun j ↦
    !gaugePairIdx.contains j && !w10PivotIdx.contains j
  have hdep_len : depIdx107.length = 107 := by decide +kernel
  have hdep_masks : deg2AntiDepMasks = depIdx107.map fun j ↦
      let pq := allPairs16.getD j (0, 0); (1 <<< pq.1) ||| (1 <<< pq.2) := by decide +kernel
  have hdep_lt : ∀ k : Fin 107, depIdx107.getD k.val 0 < 120 := fun k ↦ by
    have hk : k.val < depIdx107.length := hdep_len.symm ▸ k.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hk)).1
  have hdep_inj : Function.Injective (fun k : Fin 107 ↦ (⟨depIdx107.getD k.val 0, hdep_lt k⟩ : Fin 120)) := by
    have hnd : depIdx107.Nodup := List.Nodup.filter _ List.nodup_range
    intro a b hab
    have hval : depIdx107.getD a.val 0 = depIdx107.getD b.val 0 := congrArg Fin.val hab
    have ha : a.val < depIdx107.length := hdep_len.symm ▸ a.isLt
    have hb' : b.val < depIdx107.length := hdep_len.symm ▸ b.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hbi : ∀ j : Fin 120,
      (∃ k : Fin 107, depIdx107.getD k.val 0 = j.val) ∨
      (∃ g : Fin 3, gaugePairIdx.getD g.val 0 = j.val) ∨
      (∃ a : Fin 10, w10PivotIdx.getD a.val 0 = j.val) := by
    intro j
    by_cases hg : gaugePairIdx.contains j.val
    · right; left
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hg)
      have hgl : gaugePairIdx.length = 3 := rfl
      refine ⟨⟨idx, hgl ▸ hidx⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
    · by_cases hp : w10PivotIdx.contains j.val
      · right; right
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hp)
        have hpl : w10PivotIdx.length = 10 := rfl
        refine ⟨⟨idx, hpl ▸ hidx⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
      · left
        have hgf : gaugePairIdx.contains j.val = false := Bool.eq_false_iff.mpr hg
        have hpf : w10PivotIdx.contains j.val = false := Bool.eq_false_iff.mpr hp
        have hmem : j.val ∈ depIdx107 := List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, by rw [hgf, hpf]; rfl⟩
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, hdep_len ▸ hidx⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
  have hpair_eval : ∀ (p q : Nat), p < q → q < 16 → ∀ (face : List Int),
      evalMaskZ ((1 <<< p) ||| (1 <<< q)) face = face.getD p 0 * face.getD q 0 := by
    intro p q hpq hq16 face
    rw [evalMaskZ_eq_prod]
    have hsub : ({p, q} : Finset Nat) ⊆ Finset.range 16 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
    rw [← Finset.prod_subset hsub]
    · have hp_b : ((1 <<< p) ||| (1 <<< q)).testBit p = true := by
        rw [Nat.testBit_or, testBit_pow2_self']; simp
      have hq_b : ((1 <<< p) ||| (1 <<< q)).testBit q = true := by
        rw [Nat.testBit_or, testBit_pow2_self', testBit_pow2_self']; simp
      rw [Finset.prod_pair (by omega), ite_eq_left hp_b, ite_eq_left hq_b]
    · intro x _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hf : ((1 <<< p) ||| (1 <<< q)).testBit x = false := by
        rw [Nat.testBit_or, testBit_pow2_self', testBit_pow2_self']
        simp [Ne.symm hnot.1, Ne.symm hnot.2]
      simp [hf]
  -- Apply `injective_of_zmod3_inv` on the 107 dependent indices!
  obtain ⟨_, _, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  let c : Fin 107 → K := fun k ↦ h' ⟨depIdx107.getD k.val 0, hdep_lt k⟩
  have hM107 : deg2AntiDepMasks.length = 107 := rfl
  have hc_zero : ∀ k : Fin 107, c k = 0 := by
    as_aux_lemma =>
      apply plain_monom_injective_at_rows hM107 rfl hN hsmall hb hcov
        (fun ch hch ↦ checkDeg2AntiChunk_plain (hchunks ch hch)) c
      intro r hr_mem
      have hok := hvalid_rows r hr_mem
      simp only [flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hker := checkDeg2AntiChunk_kernel (hchunks ch hch) (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
      have hpt_eq : r.2.1 = pt := by rw [← heq]
      have hface_eq : r.2.2.1 = faceIdx := by rw [← heq]
      -- Each `w10BasisZ[a]` is annihilated over `ℤ` on `(pt, faceIdx)`!
      have hkerZ : ∀ a : Fin 10,
          (∑ j : Fin 120,
            let pq := allPairs16.getD j.val (0, 0)
            (w10BasisZ.getD a.val []).getD j.val 0 *
              pairDefectMaskZ true ((1 <<< pq.1) ||| (1 <<< pq.2)) pt faceIdx) = 0 := by
        as_aux_lemma =>
          intro a
          have ha := hker a.val (List.mem_range.mpr a.isLt)
          have hsp_get : ∀ face : List Int,
              evalQuadSparse (w10BasisSparse.getD a.val []) face =
                evalQuadDense (w10BasisZ.getD a.val []) face := fun face ↦ by
            have h1 : w10BasisSparse.getD a.val [] = toSparsePairs (w10BasisZ.getD a.val []) := by
              have ha' : a.val < w10BasisZ.length := a.isLt
              simp [w10BasisSparse, List.getD_eq_getElem?_getD, ha']
            rw [h1]; exact evalQuadSparse_eq_dense (w10BasisZ_lengths a) face
          have hmap_get : ∀ face : List Int,
              (w10BasisSparse.map fun sp ↦ evalQuadSparse sp face).getD a.val 0 =
                evalQuadDense (w10BasisZ.getD a.val []) face := fun face ↦ by
            have ha' : a.val < w10BasisSparse.length := by rw [w10BasisSparse, List.length_map]; exact a.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha',
                Option.map_some, Option.getD_some, ← hsp_get face]
            congr 1; simp [List.getD_eq_getElem?_getD, ha']
          rw [hsp_get, hsp_get, hmap_get, hmap_get] at ha
          unfold evalQuadDense at ha
          refine Eq.trans ?_ ha
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt := allPairs16_lt j
          unfold pairDefectMaskZ
          simp only [↓reduceIte, hpair_eval _ _ hlt.1 hlt.2]
          ring
      have hh'_row : (∑ j : Fin 120,
          let pq := allPairs16.getD j.val (0, 0)
          (pairDefectMaskZ true ((1 <<< pq.1) ||| (1 <<< pq.2)) pt faceIdx : K) * h' j) = 0 := by
        as_aux_lemma =>
          have h0 := hh pt faceIdx (hpt_eq ▸ hok.1) (hface_eq ▸ hok.2.1) (hface_eq ▸ hok.2.2)
          simp only [h', mul_sub, Finset.sum_sub_distrib, h0, zero_sub, neg_eq_zero]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hka := congrArg (Int.cast (R := K)) (hkerZ a)
          push_cast at hka
          have : ∑ j : Fin 120,
              (pairDefectMaskZ true ((1 <<< (allPairs16.getD j.val (0, 0)).1) |||
                (1 <<< (allPairs16.getD j.val (0, 0)).2)) pt faceIdx : K) *
                (t a * ((w10BasisZ.getD a.val []).getD j.val 0 : K)) =
              t a * ∑ j : Fin 120,
                ((w10BasisZ.getD a.val []).getD j.val 0 : K) *
                (pairDefectMaskZ true ((1 <<< (allPairs16.getD j.val (0, 0)).1) |||
                  (1 <<< (allPairs16.getD j.val (0, 0)).2)) pt faceIdx : K) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hka, mul_zero]
      -- Restrict sum over Fin 120 to the 107 dependent indices!
      have hsum_eq : ∑ k : Fin 107, (pairDefectMaskZ true (deg2AntiDepMasks.getD k.val 0) pt faceIdx : K) * c k =
          ∑ j : Fin 120,
            let pq := allPairs16.getD j.val (0, 0)
            (pairDefectMaskZ true ((1 <<< pq.1) ||| (1 <<< pq.2)) pt faceIdx : K) * h' j := by
        as_aux_lemma =>
          let emb : Fin 107 ↪ Fin 120 := ⟨fun k ↦ ⟨depIdx107.getD k.val 0, hdep_lt k⟩, hdep_inj⟩
          have hsub : ∑ k : Fin 107, (pairDefectMaskZ true (deg2AntiDepMasks.getD k.val 0) pt faceIdx : K) * c k =
              ∑ j ∈ Finset.univ.map emb,
                let pq := allPairs16.getD j.val (0, 0)
                (pairDefectMaskZ true ((1 <<< pq.1) ||| (1 <<< pq.2)) pt faceIdx : K) * h' j := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [c, emb]
            have hmk : deg2AntiDepMasks.getD k.val 0 =
                let pq := allPairs16.getD (depIdx107.getD k.val 0) (0, 0)
                (1 <<< pq.1) ||| (1 <<< pq.2) := by
              have hk' : k.val < depIdx107.length := hdep_len.symm ▸ k.isLt
              rw [hdep_masks]; simp [List.getD_eq_getElem?_getD, hk']
            rw [hmk]; rfl
          rw [hsub]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hnot
          rcases hbi j with ⟨k, hk⟩ | ⟨g, hg⟩ | ⟨a, ha⟩
          · exfalso; apply hnot; exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, Fin.ext hk⟩
          · have hj : j = ⟨gaugePairIdx.getD g.val 0, hglt g⟩ := Fin.ext hg.symm
            rw [hj, hh'_gauge g, mul_zero]
          · have hj : j = ⟨w10PivotIdx.getD a.val 0, hpiv_lt a⟩ := Fin.ext ha.symm
            rw [hj, hh'_piv a, mul_zero]
      rw [hpt_eq, hface_eq, hsum_eq, hh'_row]
  intro j
  have hj0 : h' j = 0 := by
    rcases hbi j with ⟨k, hk⟩ | ⟨g, hg⟩ | ⟨a, ha⟩
    · have := hc_zero k; dsimp only [c] at this
      rwa [show (⟨depIdx107.getD k.val 0, hdep_lt k⟩ : Fin 120) = j from Fin.ext hk] at this
    · have := hh'_gauge g
      rwa [show (⟨gaugePairIdx.getD g.val 0, hglt g⟩ : Fin 120) = j from Fin.ext hg] at this
    · have := hh'_piv a
      rwa [show (⟨w10PivotIdx.getD a.val 0, hpiv_lt a⟩ : Fin 120) = j from Fin.ext ha] at this
  exact sub_eq_zero.mp hj0

/-- Exact algebraic equivalence: `evalMaj2LoZ face = ∑_{a<b<c} (5 - 2|maj(a,b,c)|) f_a f_b f_c`! -/
theorem evalMaj2LoZ_eq_sum (face : List Int) :
    evalMaj2LoZ face =
      ∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        (5 - 2 * (majWeight3Nat ⟨t.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                                ⟨t.2.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                                ⟨t.2.2, (allTriples16_lt j).2.2⟩ : Int)) *
          (face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0) := by
  have he3_all : evalE3All face = ∑ S ∈ (Finset.range 16).powersetCard 3, ∏ v ∈ S, face.getD v 0 := by
    have hgo : ∀ n, (List.range n).foldl (fun (e1, e2, e3) v ↦
          let fv := face.getD v 0; (e1 + fv, e2 + e1 * fv, e3 + e2 * fv)) (0, 0, 0) =
        (∑ v ∈ Finset.range n, face.getD v 0,
         ∑ S ∈ (Finset.range n).powersetCard 2, ∏ v ∈ S, face.getD v 0,
         ∑ S ∈ (Finset.range n).powersetCard 3, ∏ v ∈ S, face.getD v 0) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        have hstep : ∀ k, ∑ S ∈ (Finset.range (n + 1)).powersetCard (k + 1), ∏ v ∈ S, face.getD v 0 =
            (∑ S ∈ (Finset.range n).powersetCard (k + 1), ∏ v ∈ S, face.getD v 0) +
            (∑ T ∈ (Finset.range n).powersetCard k, ∏ v ∈ T, face.getD v 0) * face.getD n 0 := by
          intro k
          have hpow : (Finset.range (n + 1)).powersetCard (k + 1) =
              (Finset.range n).powersetCard (k + 1) ∪
              ((Finset.range n).powersetCard k).image (insert n) := by
            ext S; simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
              Finset.subset_iff, Finset.mem_range]
            constructor
            · rintro ⟨hsub, hcard⟩
              by_cases hn : n ∈ S
              · right; refine ⟨S.erase n, ⟨fun v hv ↦ ?_, by rw [Finset.card_erase_of_mem hn, hcard]; omega⟩,
                  Finset.insert_erase hn⟩
                have := hsub (Finset.mem_of_mem_erase hv); have := (Finset.mem_erase.mp hv).1; omega
              · left; refine ⟨fun v hv ↦ ?_, hcard⟩
                have := hsub hv; have : v ≠ n := fun h ↦ hn (h ▸ hv); omega
            · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hsub, hcard⟩, rfl⟩)
              · exact ⟨fun v hv ↦ by have := hsub hv; omega, hcard⟩
              · have hnot : n ∉ T := fun h ↦ by have := hsub h; omega
                refine ⟨fun v hv ↦ ?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
                rcases Finset.mem_insert.mp hv with rfl | hvT
                · omega
                · have := hsub hvT; omega
          rw [hpow, Finset.sum_union]
          · congr 1
            rw [Finset.sum_image, Finset.sum_mul]
            · refine Finset.sum_congr rfl fun T hT ↦ ?_
              have hnot : n ∉ T := fun h ↦ by
                have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 h); omega
              rw [Finset.prod_insert hnot, mul_comm]
            · intro T₁ hT₁ T₂ hT₂ heq
              have h1 : n ∉ T₁ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₁).1 h); omega
              have h2 : n ∉ T₂ := fun h ↦ by have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT₂).1 h); omega
              have := congrArg (Finset.erase · n) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          · rw [Finset.disjoint_left]; intro S hS1 hS2
            obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T)); omega
        have h1 : ∑ T ∈ (Finset.range n).powersetCard 1, ∏ v ∈ T, face.getD v 0 =
            ∑ v ∈ Finset.range n, face.getD v 0 := by
          rw [Finset.powersetCard_one, Finset.sum_map]; simp
        ext
        · exact (Finset.sum_range_succ _ _).symm
        · dsimp only; rw [hstep 1, h1]
        · dsimp only; rw [hstep 2]
    unfold evalE3All; rw [hgo 16]
  have haxis : ∀ j : Nat,
      let (_, e2A, e3A, e1B) := evalE123Axis face j
      e3A + e2A * e1B =
        ∑ S ∈ (Finset.range 16).powersetCard 3,
          if 2 ≤ (S.filter fun v ↦ v.testBit j).card then ∏ v ∈ S, face.getD v 0 else 0 := by
    intro j
    have hgo : ∀ n,
        (List.range n).foldl (fun (e1A, e2A, e3A, e1B) v ↦
          let fv := face.getD v 0
          if v.testBit j then (e1A + fv, e2A + e1A * fv, e3A + e2A * fv, e1B)
          else (e1A, e2A, e3A, e1B + fv)) (0, 0, 0, 0) =
        (∑ v ∈ (Finset.range n).filter (·.testBit j), face.getD v 0,
         ∑ S ∈ ((Finset.range n).filter (·.testBit j)).powersetCard 2, ∏ v ∈ S, face.getD v 0,
         ∑ S ∈ ((Finset.range n).filter (·.testBit j)).powersetCard 3, ∏ v ∈ S, face.getD v 0,
         ∑ v ∈ (Finset.range n).filter (fun v ↦ !(v.testBit j)), face.getD v 0) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
        by_cases hbit : n.testBit j = true
        · simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          set A := (Finset.range n).filter (·.testBit j)
          have hnot : n ∉ A := by simp [A]
          have hstep : ∀ k, ∑ S ∈ (insert n A).powersetCard (k + 1), ∏ v ∈ S, face.getD v 0 =
              (∑ S ∈ A.powersetCard (k + 1), ∏ v ∈ S, face.getD v 0) +
              (∑ T ∈ A.powersetCard k, ∏ v ∈ T, face.getD v 0) * face.getD n 0 := by
            intro k
            rw [Finset.powersetCard_succ_insert hnot, Finset.sum_union]
            · congr 1; rw [Finset.sum_image, Finset.sum_mul]
              · refine Finset.sum_congr rfl fun T hT ↦ ?_
                have hTn : n ∉ T := fun h ↦ hnot ((Finset.mem_powersetCard.mp hT).1 h)
                rw [Finset.prod_insert hTn, mul_comm]
              · intro T₁ hT₁ T₂ hT₂ heq
                have h1 : n ∉ T₁ := fun h ↦ hnot ((Finset.mem_powersetCard.mp hT₁).1 h)
                have h2 : n ∉ T₂ := fun h ↦ hnot ((Finset.mem_powersetCard.mp hT₂).1 h)
                have := congrArg (Finset.erase · n) heq; simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
            · rw [Finset.disjoint_left]; intro S hS1 hS2
              obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
              exact hnot ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n T))
          have h1 : ∑ T ∈ A.powersetCard 1, ∏ v ∈ T, face.getD v 0 = ∑ v ∈ A, face.getD v 0 := by
            rw [Finset.powersetCard_one, Finset.sum_map]; simp
          refine Prod.ext (by rw [Finset.sum_insert hnot, add_comm])
            (Prod.ext (by dsimp only; rw [hstep 1, h1])
              (Prod.ext (by dsimp only; rw [hstep 2]) rfl))
        · have hbf : n.testBit j = false := Bool.eq_false_iff.mpr hbit
          simp only [hbf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          have hnot : n ∉ (Finset.range n).filter (fun v ↦ !(v.testBit j)) := by simp
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by rw [Finset.sum_insert hnot, add_comm])))
    unfold evalE123Axis; rw [hgo 16]; dsimp only
    set A := (Finset.range 16).filter (·.testBit j)
    set B := (Finset.range 16).filter (fun v ↦ !(v.testBit j))
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v hvA hvB
      simp only [A, B, Finset.mem_filter] at hvA hvB; simp [hvA.2] at hvB
    rw [Finset.sum_mul]
    have hprod21 : ∑ x ∈ A.powersetCard 2, (∏ v ∈ x, face.getD v 0) * ∑ y ∈ B, face.getD y 0 =
        ∑ S ∈ ((Finset.range 16).powersetCard 3).filter (fun S ↦ (S.filter (·.testBit j)).card = 2),
          ∏ v ∈ S, face.getD v 0 := by
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ insert p.2 p.1) ?_ ?_ ?_ ?_
      · rintro ⟨T, y⟩ hp
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hp ⊢
        have hyT : y ∉ T := fun h ↦ Finset.disjoint_left.mp hdisjAB (hp.1.1 h) hp.2
        have hTsub : T ⊆ Finset.range 16 := hp.1.1.trans (Finset.filter_subset _ _)
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hp.2).1, hTsub⟩,
          by rw [Finset.card_insert_of_notMem hyT, hp.1.2]⟩, ?_⟩
        have hfilt : (insert y T).filter (·.testBit j) = T := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvT, hbit⟩
            · have := (Finset.mem_filter.mp hp.2).2; simp [hbit] at this
            · exact hvT
          · intro hvT; exact ⟨Or.inr hvT, (Finset.mem_filter.mp (hp.1.1 hvT)).2⟩
        rw [hfilt, hp.1.2]
      · rintro ⟨T₁, y₁⟩ hp₁ ⟨T₂, y₂⟩ hp₂ heq
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
        have hf1 : (insert y₁ T₁).filter (·.testBit j) = T₁ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, hb⟩ ↦ h1.elim (fun h ↦ by have := (Finset.mem_filter.mp hp₁.2).2; subst h; simp [hb] at this) id,
                 fun h ↦ ⟨Or.inr h, (Finset.mem_filter.mp (hp₁.1.1 h)).2⟩⟩
        have hf2 : (insert y₂ T₂).filter (·.testBit j) = T₂ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, hb⟩ ↦ h1.elim (fun h ↦ by have := (Finset.mem_filter.mp hp₂.2).2; subst h; simp [hb] at this) id,
                 fun h ↦ ⟨Or.inr h, (Finset.mem_filter.mp (hp₂.1.1 h)).2⟩⟩
        have hT : T₁ = T₂ := by rw [← hf1, ← hf2, heq]
        have hy1_mem : y₁ ∈ insert y₂ T₂ := by rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hy1_mem with rfl | hmem
        · exact Prod.ext hT rfl
        · exfalso; exact Finset.disjoint_left.mp hdisjAB (hp₂.1.1 hmem) hp₁.2
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
        set T := S.filter (·.testBit j)
        have hcard_rem : (S \ T).card = 1 := by
          have := Finset.card_sdiff_add_card_inter S T
          rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hS.1.2, hS.2] at this; omega
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_rem
        have hyS : y ∈ S := (Finset.mem_sdiff.mp (by rw [hy_eq]; simp)).1
        have hy_notT : y ∉ T := (Finset.mem_sdiff.mp (by rw [hy_eq]; simp)).2
        refine ⟨(T, y), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_powersetCard]
          refine ⟨⟨fun v hv ↦ Finset.mem_filter.mpr ⟨hS.1.1 (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩, hS.2⟩,
            Finset.mem_filter.mpr ⟨hS.1.1 hyS, ?_⟩⟩
          cases hb : y.testBit j
          · rfl
          · exfalso; exact hy_notT (Finset.mem_filter.mpr ⟨hyS, hb⟩)
        · ext v; simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hvT); exact hyS; exact (Finset.mem_filter.mp hvT).1
          · intro hvS; by_cases hvT : v ∈ T
            · exact Or.inr hvT
            · left; have : v ∈ S \ T := Finset.mem_sdiff.mpr ⟨hvS, hvT⟩
              rw [hy_eq, Finset.mem_singleton] at this; exact this
      · rintro ⟨T, y⟩ hp
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
        have hyT : y ∉ T := fun h ↦ Finset.disjoint_left.mp hdisjAB (hp.1.1 h) hp.2
        rw [Finset.prod_insert hyT, mul_comm]
    have hA3 : A.powersetCard 3 =
        ((Finset.range 16).powersetCard 3).filter (fun S ↦ (S.filter (·.testBit j)).card = 3) := by
      ext S; simp only [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, ?_⟩
        have : S.filter (·.testBit j) = S := Finset.filter_true_of_mem fun v hv ↦ (Finset.mem_filter.mp (hsub hv)).2
        rw [this, hcard]
      · rintro ⟨⟨hsub, hcard⟩, hf3⟩
        have hfeq : S.filter (·.testBit j) = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        refine ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨hsub hv, ?_⟩, hcard⟩
        rw [← hfeq] at hv; exact (Finset.mem_filter.mp hv).2
    rw [hA3, hprod21, ← Finset.sum_union]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro (⟨h1, h3⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨⟨hsub, hcard⟩, hge⟩
        have hle : (S.filter (·.testBit j)).card ≤ 3 := (Finset.card_filter_le _ _).trans hcard.le
        rcases (by omega : (S.filter (·.testBit j)).card = 3 ∨ (S.filter (·.testBit j)).card = 2) with h3 | h2
        · exact Or.inl ⟨⟨hsub, hcard⟩, h3⟩
        · exact Or.inr ⟨⟨hsub, hcard⟩, h2⟩
    · rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  unfold evalMaj2LoZ; dsimp only
  rw [he3_all]
  have hmsum : (List.range 4).foldl (fun acc j ↦
      let (_, e2A, e3A, e1B) := evalE123Axis face j; acc + e3A + e2A * e1B) 0 =
      ∑ j ∈ Finset.range 4, ∑ S ∈ (Finset.range 16).powersetCard 3,
        if 2 ≤ (S.filter fun v ↦ v.testBit j).card then ∏ v ∈ S, face.getD v 0 else 0 := by
    have hf : ∀ (n : Nat), (List.range n).foldl (fun acc j ↦
        let (_, e2A, e3A, e1B) := evalE123Axis face j; acc + e3A + e2A * e1B) 0 =
        ∑ j ∈ Finset.range n, let (_, e2A, e3A, e1B) := evalE123Axis face j; e3A + e2A * e1B := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
        ring
    rw [hf 4]; refine Finset.sum_congr rfl fun j _ ↦ haxis j
  rw [hmsum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Biject `(Finset.range 16).powersetCard 3` with `Fin 560` via `allTriples16`!
  let f : Fin 560 → Finset Nat := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0); {t.1, t.2.1, t.2.2}
  have hf_bij : (Finset.range 16).powersetCard 3 = Finset.univ.image f ∧ Function.Injective f := by
    have hlt := allTriples16_lt
    have hf_mem : ∀ j : Fin 560, f j ∈ (Finset.range 16).powersetCard 3 := fun j ↦ by
      have h := hlt j
      set t := allTriples16.getD j.val (0, 0, 0)
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv ↦ by
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_range]
        change v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 at hv
        rcases hv with rfl | rfl | rfl <;> omega, ?_⟩
      change ({t.1, t.2.1, t.2.2} : Finset Nat).card = 3
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by omega, by omega⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
    have hf_inj : Function.Injective f := by
      intro j1 j2 heq
      have h1 := hlt j1; have h2 := hlt j2
      set t1 := allTriples16.getD j1.val (0, 0, 0)
      set t2 := allTriples16.getD j2.val (0, 0, 0)
      have hmem : ∀ x, (x = t1.1 ∨ x = t1.2.1 ∨ x = t1.2.2) ↔ (x = t2.1 ∨ x = t2.2.1 ∨ x = t2.2.2) := fun x ↦ by
        have h := congrArg (x ∈ ·) heq
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at h
        exact iff_of_eq h
      have a1 := (hmem t1.1).mp (Or.inl rfl); have b1 := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
      have c1 := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
      have a2 := (hmem t2.1).mpr (Or.inl rfl); have b2 := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
      have c2 := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
      have ht_eq : t1 = t2 := by ext <;> omega
      exact allTriples16_inj ht_eq
    have hcard : (Finset.univ.image f).card = ((Finset.range 16).powersetCard 3).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard, Finset.card_range]; decide
    have hsub : Finset.univ.image f ⊆ (Finset.range 16).powersetCard 3 := by
      intro S hS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j
    exact ⟨(Finset.eq_of_subset_of_card_le hsub hcard.ge).symm, hf_inj⟩
  rw [hf_bij.1, Finset.sum_image (fun a _ b _ h ↦ hf_bij.2 h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt := allTriples16_lt j
  set t := allTriples16.getD j.val (0, 0, 0)
  have hprod : ∏ v ∈ f j, face.getD v 0 = face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0 := by
    change ∏ v ∈ ({t.1, t.2.1, t.2.2} : Finset Nat), face.getD v 0 = _
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]; ring
  have hmaj_sum : ∑ i ∈ Finset.range 4,
      (if 2 ≤ ((f j).filter fun v ↦ v.testBit i).card then ∏ v ∈ f j, face.getD v 0 else 0) =
      (majWeight3Nat ⟨t.1, by omega⟩ ⟨t.2.1, by omega⟩ ⟨t.2.2, hlt.2.2⟩ : Int) *
        (face.getD t.1 0 * face.getD t.2.1 0 * face.getD t.2.2 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hprod]
    congr 2
    unfold majWeight3Nat
    refine Finset.card_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin 4)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
      have hcnt : ((f j).filter fun v ↦ v.testBit i).card =
          (if t.1.testBit i then 1 else 0) + (if t.2.1.testBit i then 1 else 0) + (if t.2.2.testBit i then 1 else 0) := by
        change (({t.1, t.2.1, t.2.2} : Finset Nat).filter fun v ↦ v.testBit i).card = _
        rw [Finset.card_filter, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton]
        exact (Nat.add_assoc _ _ _).symm
      omega
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, Fin.ext rfl⟩
      have hcnt : ((f j).filter fun v ↦ v.testBit i.val).card =
          (if t.1.testBit i.val then 1 else 0) + (if t.2.1.testBit i.val then 1 else 0) +
          (if t.2.2.testBit i.val then 1 else 0) := by
        change (({t.1, t.2.1, t.2.2} : Finset Nat).filter fun v ↦ v.testBit i.val).card = _
        rw [Finset.card_filter, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton]
        exact (Nat.add_assoc _ _ _).symm
      omega
  rw [hmaj_sum, hprod]; ring

private theorem checkDeg3AntiChunk_plain {colMasks : List Nat} {tables : List TriTree}
    {ch : List (List Int × List (Nat × Nat × Nat))}
    (h : checkDeg3AntiChunk colMasks tables ch = true) :
    checkPlainMonomChunk 559 true colMasks tables ch = true := by
  simp only [checkPlainMonomChunk, checkDeg3AntiChunk, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro p hp r hr
  exact (h p hp r hr).1

private theorem checkDeg3AntiChunk_maj {colMasks : List Nat} {tables : List TriTree}
    {ch : List (List Int × List (Nat × Nat × Nat))}
    (h : checkDeg3AntiChunk colMasks tables ch = true) :
    ∀ p ∈ ch, ∀ r ∈ p.2,
      (evalMaj2LoZ (linLowerPlusFaceZ p.1 r.2.1) - evalMaj2LoZ (linLowerPlusFaceZ p.1 0)) -
      (evalMaj2LoZ (antiFaceZ (linUpperPlusFaceZ p.1 (linLowerPlusTopsZ p.1) r.2.1)) -
        evalMaj2LoZ (antiFaceZ (linUpperPlusFaceZ p.1 (linLowerPlusTopsZ p.1) 0))) = 0 := by
  simp only [checkDeg3AntiChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  intro p hp r hr
  exact (h p hp r hr).2

/-- **Master `Deg3Anti` Kernel Classification:**
If `c : Fin 560 → K` satisfies `antiDefectPlus = 0` on all integer 26-tuples, then `c` is a
scalar multiple of `maj2Lo`! -/
theorem deg3_anti_kernel_of_chunks
    {colMasks : List Nat} {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hcol : colMasks = buildColMasks deg3AntiMasks)
    (hN : 559 ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 559 bGroups = true)
    (hcov : checkPtChunkCoverage 559 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg3AntiChunk colMasks (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c : Fin 560 → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        (pairDefectMaskZ true ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) pt faceIdx : K) * c j) = 0) :
    ∃ b : K, ∀ j : Fin 560,
      let t := allTriples16.getD j.val (0, 0, 0)
      c j = b * (5 - 2 * (majWeight3Nat ⟨t.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                                        ⟨t.2.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                                        ⟨t.2.2, (allTriples16_lt j).2.2⟩ : K)) := by
  subst hcol
  -- Index of pivot triple `(3, 5, 12)` in `allTriples16`:
  let pivIdx : Nat := 291
  have hpiv_lt : pivIdx < 560 := by omega
  have hpiv_val : allTriples16.getD pivIdx (0, 0, 0) = (3, 5, 12) := by decide +kernel
  have hpiv_maj : (5 - 2 * (majWeight3Nat 3 5 12 : Int)) = 1 := rfl
  let b : K := c ⟨pivIdx, hpiv_lt⟩
  refine ⟨b, ?_⟩
  let majCoeffZ : Fin 560 → Int := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    5 - 2 * (majWeight3Nat ⟨t.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                           ⟨t.2.1, by have := allTriples16_lt j; dsimp only [t]; omega⟩
                           ⟨t.2.2, (allTriples16_lt j).2.2⟩ : Int)
  let c' : Fin 560 → K := fun j ↦ c j - b * (majCoeffZ j : K)
  have hc'_piv : c' ⟨pivIdx, hpiv_lt⟩ = 0 := by
    have hm1 : majCoeffZ ⟨pivIdx, hpiv_lt⟩ = 1 := by
      dsimp only [majCoeffZ]; simp only [hpiv_val]; exact hpiv_maj
    simp [c', b, hm1]
  let depIdx559 : List Nat := (List.range 560).filter fun j ↦ j != pivIdx
  have hdep_len : depIdx559.length = 559 := by decide +kernel
  have hdep_masks : deg3AntiMasks = depIdx559.map fun j ↦
      let t := allTriples16.getD j (0, 0, 0); (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2) := by
    have h1 : deg3AntiMasks = (allTriples16.zipIdx.filter (fun p ↦ p.2 != pivIdx)).map fun p ↦
        (1 <<< p.1.1) ||| (1 <<< p.1.2.1) ||| (1 <<< p.1.2.2) := by decide +kernel
    rw [h1]
    have hzip : allTriples16.zipIdx = (List.range 560).map fun j ↦ (allTriples16.getD j (0, 0, 0), j) := by
      apply List.ext_getElem
      · simp [allTriples16_length]
      · intro i hi1 hi2
        have hi : i < allTriples16.length := by simpa using hi1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hzip, List.filter_map, List.map_map]
    rfl
  have hdep_lt : ∀ k : Fin 559, depIdx559.getD k.val 0 < 560 := fun k ↦ by
    have hk : k.val < depIdx559.length := hdep_len.symm ▸ k.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hk)).1
  have hdep_inj : Function.Injective (fun k : Fin 559 ↦ (⟨depIdx559.getD k.val 0, hdep_lt k⟩ : Fin 560)) := by
    have hnd : depIdx559.Nodup := List.Nodup.filter _ List.nodup_range
    intro a b' hab
    have hval : depIdx559.getD a.val 0 = depIdx559.getD b'.val 0 := congrArg Fin.val hab
    have ha : a.val < depIdx559.length := hdep_len.symm ▸ a.isLt
    have hb' : b'.val < depIdx559.length := hdep_len.symm ▸ b'.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hbi : ∀ j : Fin 560, (∃ k : Fin 559, depIdx559.getD k.val 0 = j.val) ∨ j.val = pivIdx := by
    intro j
    by_cases hjp : j.val = pivIdx
    · exact Or.inr hjp
    · left
      have hmem : j.val ∈ depIdx559 := List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, by simp [bne, hjp]⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨idx, hdep_len ▸ hidx⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq]
  have htriple_eval : ∀ (a1 a2 a3 : Nat), a1 < a2 → a2 < a3 → a3 < 16 → ∀ (face : List Int),
      evalMaskZ ((1 <<< a1) ||| (1 <<< a2) ||| (1 <<< a3)) face =
        face.getD a1 0 * face.getD a2 0 * face.getD a3 0 := by
    intro a1 a2 a3 h12 h23 h3 face
    rw [evalMaskZ_eq_prod]
    have hsub : ({a1, a2, a3} : Finset Nat) ⊆ Finset.range 16 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> omega
    rw [← Finset.prod_subset hsub]
    · have hb1 : ((1 <<< a1) ||| (1 <<< a2) ||| (1 <<< a3)).testBit a1 = true := by
        simp [Nat.testBit_or]
      have hb2 : ((1 <<< a1) ||| (1 <<< a2) ||| (1 <<< a3)).testBit a2 = true := by
        simp [Nat.testBit_or]
      have hb3 : ((1 <<< a1) ||| (1 <<< a2) ||| (1 <<< a3)).testBit a3 = true := by
        simp [Nat.testBit_or]
      rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega),
          ite_eq_left hb1, ite_eq_left hb2, ite_eq_left hb3]; ring
    · intro x _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hf : ((1 <<< a1) ||| (1 <<< a2) ||| (1 <<< a3)).testBit x = false := by
        rw [Nat.testBit_or, Nat.testBit_or, testBit_pow2_self', testBit_pow2_self', testBit_pow2_self',
            decide_eq_false (Ne.symm hnot.1), decide_eq_false (Ne.symm hnot.2.1),
            decide_eq_false (Ne.symm hnot.2.2)]
        rfl
      simp [hf]
  obtain ⟨_, _, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  let cv : Fin 559 → K := fun k ↦ c' ⟨depIdx559.getD k.val 0, hdep_lt k⟩
  have hM559 : deg3AntiMasks.length = 559 := by decide +kernel
  have hcv_zero : ∀ k : Fin 559, cv k = 0 := by
    as_aux_lemma =>
      apply plain_monom_injective_at_rows hM559 rfl hN hsmall hb hcov
        (fun ch hch ↦ checkDeg3AntiChunk_plain (hchunks ch hch)) cv
      intro r hr_mem
      have hok := hvalid_rows r hr_mem
      simp only [flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
      obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
      have hmaj_ok := checkDeg3AntiChunk_maj (hchunks ch hch) (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
      have hpt_eq : r.2.1 = pt := by rw [← heq]
      have hface_eq : r.2.2.1 = faceIdx := by rw [← heq]
      have hmajZ : (∑ j : Fin 560,
          let t := allTriples16.getD j.val (0, 0, 0)
          majCoeffZ j * pairDefectMaskZ true ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) pt faceIdx) = 0 := by
        as_aux_lemma =>
          rw [evalMaj2LoZ_eq_sum, evalMaj2LoZ_eq_sum, evalMaj2LoZ_eq_sum, evalMaj2LoZ_eq_sum] at hmaj_ok
          refine Eq.trans ?_ hmaj_ok
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt := allTriples16_lt j
          unfold pairDefectMaskZ
          simp only [↓reduceIte, htriple_eval _ _ _ hlt.1 hlt.2.1 hlt.2.2, majCoeffZ]
          ring
      have hc'_row : (∑ j : Fin 560,
          let t := allTriples16.getD j.val (0, 0, 0)
          (pairDefectMaskZ true ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) pt faceIdx : K) * c' j) = 0 := by
        as_aux_lemma =>
          have h0 := hc pt faceIdx (hpt_eq ▸ hok.1) (hface_eq ▸ hok.2.1) (hface_eq ▸ hok.2.2)
          have hmK := congrArg (Int.cast (R := K)) hmajZ
          push_cast at hmK
          simp only [c', mul_sub, Finset.sum_sub_distrib, h0, zero_sub, neg_eq_zero]
          have : ∑ j : Fin 560,
              (pairDefectMaskZ true ((1 <<< (allTriples16.getD j.val (0, 0, 0)).1) |||
                (1 <<< (allTriples16.getD j.val (0, 0, 0)).2.1) |||
                (1 <<< (allTriples16.getD j.val (0, 0, 0)).2.2)) pt faceIdx : K) *
                (b * (majCoeffZ j : K)) =
              b * ∑ j : Fin 560, (majCoeffZ j : K) *
                (pairDefectMaskZ true ((1 <<< (allTriples16.getD j.val (0, 0, 0)).1) |||
                  (1 <<< (allTriples16.getD j.val (0, 0, 0)).2.1) |||
                  (1 <<< (allTriples16.getD j.val (0, 0, 0)).2.2)) pt faceIdx : K) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hmK, mul_zero]
      have hsum_eq : ∑ k : Fin 559, (pairDefectMaskZ true (deg3AntiMasks.getD k.val 0) pt faceIdx : K) * cv k =
          ∑ j : Fin 560,
            let t := allTriples16.getD j.val (0, 0, 0)
            (pairDefectMaskZ true ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) pt faceIdx : K) * c' j := by
        as_aux_lemma =>
          let emb : Fin 559 ↪ Fin 560 := ⟨fun k ↦ ⟨depIdx559.getD k.val 0, hdep_lt k⟩, hdep_inj⟩
          have hsub : ∑ k : Fin 559, (pairDefectMaskZ true (deg3AntiMasks.getD k.val 0) pt faceIdx : K) * cv k =
              ∑ j ∈ Finset.univ.map emb,
                let t := allTriples16.getD j.val (0, 0, 0)
                (pairDefectMaskZ true ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) pt faceIdx : K) * c' j := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [cv, emb, Function.Embedding.coeFn_mk]
            have hmk : deg3AntiMasks.getD k.val 0 =
                let t := allTriples16.getD (depIdx559.getD k.val 0) (0, 0, 0)
                (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2) := by
              have hk' : k.val < depIdx559.length := hdep_len.symm ▸ k.isLt
              rw [hdep_masks, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some]
              have hdk : depIdx559[k.val]'hk' = depIdx559.getD k.val 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
              rw [hdk]
            rw [hmk]
          rw [hsub]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hnot
          rcases hbi j with ⟨k, hk⟩ | hjp
          · exfalso; apply hnot; exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, Fin.ext hk⟩
          · have hj : j = ⟨pivIdx, hpiv_lt⟩ := Fin.ext hjp
            rw [hj, hc'_piv, mul_zero]
      rw [hpt_eq, hface_eq, hsum_eq, hc'_row]
  intro j
  have hj0 : c' j = 0 := by
    rcases hbi j with ⟨k, hk⟩ | hjp
    · have := hcv_zero k; dsimp only [cv] at this
      rwa [show (⟨depIdx559.getD k.val 0, hdep_lt k⟩ : Fin 560) = j from Fin.ext hk] at this
    · have := hc'_piv
      rwa [show (⟨pivIdx, hpiv_lt⟩ : Fin 560) = j from Fin.ext hjp.symm] at this
  have hsub := sub_eq_zero.mp hj0
  simpa [majCoeffZ] using hsub

/- Keep dimensions and row data abstract while checking the packed certificates. -/
private def combinedSymRow (n : Nat) (colMasks : List Nat) (pairs : List (Nat × Nat))
    (pt : List Int) (faceIdx : Nat) (f1 f2 : List (List (List Int))) : Nat × Nat :=
  let lowTops := linLowerPlusTopsZ pt
  let l0 := evalMonomsBS n (packFaceMod3 (linLowerPlusFaceZ pt 0)) colMasks
  let u0 := evalMonomsBS n (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))) colMasks
  let li := evalMonomsBS n (packFaceMod3 (linLowerPlusFaceZ pt faceIdx)) colMasks
  let ui := evalMonomsBS n (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))) colMasks
  let row := bsPairDefect4 n false li l0 ui u0
  bsConcat n row (listToBS (pairs.map fun (a, b) ↦
    ((symForcing3EntryZ f1 f2 faceIdx a b).emod 3).toNat))

private theorem combinedSymRow_dot {n m : Nat} {mons : List Nat} {pairs : List (Nat × Nat)}
    (hM : mons.length = n) (hPairs : pairs.length = m)
    {bGroups : List (Nat × Nat × Nat × Nat)} {pt : List Int} {faceIdx rowIdx q : Nat}
    {f1 f2 : List (List (List Int))}
    (hN : (n + m) ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound (n + m) bGroups = true)
    (hqlt : q < 1 <<< (laneW * (n + m)))
    (hqmask : (q &&& repMask (laneMask - ((1 <<< 11) - 1)) (n + m)) = 0)
    (hmul : 3 * q + (1 <<< (laneW * rowIdx)) = mulRowFour (buildTables bGroups)
      (combinedSymRow n (buildColMasks mons) pairs pt faceIdx f1 f2).1
      (combinedSymRow n (buildColMasks mons) pairs pt faceIdx f1 f2).2 0) (j : Fin (n + m)) :
    (∑ k : Fin (n + m),
      ((if _hk : k.val < n then pairDefectMaskZ false (mons.getD k.val 0) pt faceIdx
        else let ab := pairs.getD (k.val - n) (0, 0); symForcing3EntryZ f1 f2 faceIdx ab.1 ab.2 : Int) : ZMod 3) *
        ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)) =
      if rowIdx = j.val then 1 else 0 := by
  set lowTops := linLowerPlusTopsZ pt
  have hl0 := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt 0)
  have hu0 := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
  have hli := evalMonomsBS_packFaceMod3 hM (linLowerPlusFaceZ pt faceIdx)
  have hui := evalMonomsBS_packFaceMod3 hM (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))
  have hn := bsPairDefect4_valid_and_get false hli.1 hl0.1 hui.1 hu0.1
  set fm_ls := pairs.map fun (a, b) ↦ ((symForcing3EntryZ f1 f2 faceIdx a b).emod 3).toNat
  have hfm_lt : ∀ d ∈ fm_ls, d < 3 := by
    intro d hd; simp only [fm_ls, List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    have h1 : 0 ≤ (symForcing3EntryZ f1 f2 faceIdx a b).emod 3 := Int.emod_nonneg _ (by decide)
    have h2 : (symForcing3EntryZ f1 f2 faceIdx a b).emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    exact (Int.toNat_lt h1).mpr h2
  have hfm := listToBS_valid_and_get hfm_lt
  have hfm_len : fm_ls.length = m := by simp [fm_ls, hPairs]
  rw [hfm_len] at hfm
  have hcat := bsConcat_valid_and_get hn.1 hfm.1
  have hdot := row_dot_from_check hN hsmall hb hcat.1 hqlt hqmask hmul j
  refine Eq.trans ?_ hdot
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
  by_cases hk : k.val < n
  · rw [dite_eq_left hk, hcat.2.1 k.val hk, hn.2 k.val hk,
        hli.2 k.val hk, hl0.2 k.val hk, hui.2 k.val hk, hu0.2 k.val hk]
    unfold pairDefectMaskZ; simp [lowTops]
  · rw [dite_eq_right hk]
    have hk2 : k.val - n < m := by omega
    have hk_eq : k.val = n + (k.val - n) := by omega
    conv_rhs => rw [hk_eq]
    rw [hcat.2.2 (k.val - n) hk2, hfm.2 (k.val - n) hk2]
    have hget : fm_ls.getD (k.val - n) 0 =
        ((symForcing3EntryZ f1 f2 faceIdx (pairs.getD (k.val - n) (0, 0)).1
          (pairs.getD (k.val - n) (0, 0)).2).emod 3).toNat := by
      have hl : k.val - n < pairs.length := hPairs.symm ▸ hk2
      simp [fm_ls, List.getD_eq_getElem?_getD, hl]
    rw [hget]
    set z := symForcing3EntryZ f1 f2 faceIdx (pairs.getD (k.val - n) (0, 0)).1
      (pairs.getD (k.val - n) (0, 0)).2
    have hnn : 0 ≤ z.emod 3 := Int.emod_nonneg _ (by decide)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    exact (ZMod.intCast_mod z 3).symm

private def checkedSymRow (colMasks : List Nat) (pt : List Int) (fi : Nat) : Nat × Nat :=
  combinedSymRow 559 colMasks w10SymPairs55 pt fi
    (computeForcing3Raw pt) (computeForcing3Raw (antiInitPtZ pt))

private theorem checkDeg3SymChunk_spec {colMasks : List Nat} {tables : List TriTree}
    {ch : List (List Int × List (Nat × Nat × Nat))}
    (h : checkDeg3SymChunk colMasks tables ch = true) :
    ∀ p ∈ ch, ∀ r ∈ p.2,
      (((r.1 < 614 ∧ r.2.2 < 1 <<< (laneW * 614)) ∧
        (r.2.2 &&& repMask (laneMask - ((1 <<< 11) - 1)) 614) = 0) ∧
        3 * r.2.2 + (1 <<< (laneW * r.1)) = mulRowFour tables
          (checkedSymRow colMasks p.1 r.2.1).1 (checkedSymRow colMasks p.1 r.2.1).2 0) := by
  simp only [checkDeg3SymChunk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact h

/-- **Master `Deg3Sym` + `W_10` Kill Theorem (`614 × 614`):**
Given `c : Fin 559 → K` (cubic coefficients off `(0, 1, 2)`) and `q55 : Fin 55 → K` (quadratic
products `t_a t_b` for `0 ≤ a ≤ b < 10`) satisfying the joint order-3 symmetrized relation on all
integer 26-tuples, BOTH `c = 0` AND `q55 = 0`! -/
theorem deg3_sym_and_W10_kill_of_chunks
    {colMasks : List Nat} {bGroups : List (Nat × Nat × Nat × Nat)}
    {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hcol : colMasks = buildColMasks deg3SymMasks)
    (hN : 614 ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound 614 bGroups = true)
    (hcov : checkPtChunkCoverage 614 chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkDeg3SymChunk colMasks (buildTables bGroups) ch = true)
    {K : Type*} [Field K] [CharZero K]
    (c559 : Fin 559 → K) (q55 : Fin 55 → K)
    (hjoint : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ k : Fin 559, (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * c559 k) +
      (∑ p : Fin 55,
        let ab := w10SymPairs55.getD p.val (0, 0)
        (symForcing3EntryZ (computeForcing3Raw pt) (computeForcing3Raw (antiInitPtZ pt))
          faceIdx ab.1 ab.2 : K) * q55 p) = 0) :
    (∀ k : Fin 559, c559 k = 0) ∧ (∀ p : Fin 55, q55 p = 0) := by
  subst hcol
  obtain ⟨hlen, hrow_idx, hvalid_rows⟩ := checkPtChunkCoverage_spec hcov
  set flat := flattenPtChunks chunks
  let M : Matrix (Fin 614) (Fin 614) ℤ := fun i k ↦
    let r := flat[i.val]'(hlen.symm ▸ i.isLt)
    if hk : k.val < 559 then
      pairDefectMaskZ false (deg3SymMasks.getD k.val 0) r.2.1 r.2.2.1
    else
      let ab := w10SymPairs55.getD (k.val - 559) (0, 0)
      symForcing3EntryZ (computeForcing3Raw r.2.1) (computeForcing3Raw (antiInitPtZ r.2.1))
        r.2.2.1 ab.1 ab.2
  let B : Matrix (Fin 614) (Fin 614) (ZMod 3) := fun k j ↦
    ((lane j.val ((flattenGroups bGroups).getD k.val 0) : Nat) : ZMod 3)
  let v : Fin 614 → K := fun k ↦
    if hk : k.val < 559 then c559 ⟨k.val, hk⟩ else q55 ⟨k.val - 559, by omega⟩
  have hM559 : deg3SymMasks.length = 559 := by decide +kernel
  have h55_len : w10SymPairs55.length = 55 := by decide +kernel
  have hv_zero : ∀ k : Fin 614, v k = 0 := by
    as_aux_lemma =>
      apply injective_of_zmod3_inv M B
      · as_aux_lemma =>
          intro i j
          have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
          set r := flat[i.val]'hi_lt with hr_def
          have hr_row : r.1 = i.val := hrow_idx i
          have hr_mem : r ∈ flat := List.getElem_mem hi_lt
          simp only [flat, flattenPtChunks, List.mem_flatMap, List.mem_map] at hr_mem
          obtain ⟨ch, hch, ⟨pt, sfs⟩, hpt, ⟨rowIdx, faceIdx, q⟩, hsf, heq⟩ := hr_mem
          have hchk := checkDeg3SymChunk_spec (hchunks ch hch)
          obtain ⟨⟨⟨_, hqlt⟩, hqmask⟩, hmul⟩ := hchk (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
          have hdot := combinedSymRow_dot (mons := deg3SymMasks) (pairs := w10SymPairs55)
            (f1 := computeForcing3Raw pt) (f2 := computeForcing3Raw (antiInitPtZ pt))
            hM559 h55_len hN hsmall hb hqlt hqmask hmul j
          have hpt_eq : flat[i.val].2.1 = pt := by rw [← hr_def, ← heq]
          have hface_eq : flat[i.val].2.2.1 = faceIdx := by rw [← hr_def, ← heq]
          have hrow_eq : rowIdx = i.val := by rw [← hr_row, ← heq]
          simpa only [M, B, hpt_eq, hface_eq, hrow_eq, Fin.ext_iff] using hdot
      · as_aux_lemma =>
          intro i
          have hi_lt : i.val < flat.length := hlen.symm ▸ i.isLt
          have hok := hvalid_rows _ (List.getElem_mem hi_lt)
          have hsplit : ∑ k : Fin 614, (M i k : K) * v k =
              (∑ k : Fin 559, (M i ⟨k.val, by omega⟩ : K) * v ⟨k.val, by omega⟩) +
              (∑ p : Fin 55, (M i ⟨559 + p.val, by omega⟩ : K) * v ⟨559 + p.val, by omega⟩) := by
            let e : Fin 559 ⊕ Fin 55 ≃ Fin 614 := finSumFinEquiv
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            rfl
          rw [hsplit]
          have h1 : ∀ k : Fin 559, (M i ⟨k.val, by omega⟩ : K) * v ⟨k.val, by omega⟩ =
              (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) (flat[i.val]'hi_lt).2.1 (flat[i.val]'hi_lt).2.2.1 : K) * c559 k :=
            fun k ↦ by simp [M, v, k.isLt]
          have h2 : ∀ p : Fin 55, (M i ⟨559 + p.val, by omega⟩ : K) * v ⟨559 + p.val, by omega⟩ =
              let ab := w10SymPairs55.getD p.val (0, 0)
              (symForcing3EntryZ (computeForcing3Raw (flat[i.val]'hi_lt).2.1)
                (computeForcing3Raw (antiInitPtZ (flat[i.val]'hi_lt).2.1))
                (flat[i.val]'hi_lt).2.2.1 ab.1 ab.2 : K) * q55 p := fun p ↦ by
            have hnot : ¬ (559 + p.val < 559) := by omega
            simp [M, v, hnot]
          simp_rw [h1, h2]
          exact hjoint _ _ hok.1 hok.2.1 hok.2.2
  refine ⟨fun k ↦ ?_, fun p ↦ ?_⟩
  · have := hv_zero ⟨k.val, by omega⟩; simpa [v, k.isLt] using this
  · have := hv_zero ⟨559 + p.val, by omega⟩
    have hnot : ¬ (559 + p.val < 559) := by omega
    simpa [v, hnot] using this

/-! ### Exact bridge from `computeForcing3Raw` to `PairJetBridge.pairDeg3ForcingBilin` -/

/-- Exact quadratic polynomial for the `a`-th `W_10` basis vector (`a : Fin 10`). -/
noncomputable def w10Poly {K : Type*} [CommRing K] (a : Fin 10) : MvPolynomial (Vertex 4) K :=
  ∑ j : Fin 120,
    let pq := allPairs16.getD j.val (0, 0)
    C ((w10BasisZ.getD a.val []).getD j.val 0 : K) * X (maskToV4 pq.1) * X (maskToV4 pq.2)

theorem eval_w10Poly_eq_evalQuadSparse {K : Type*} [CommRing K] (a : Fin 10)
    (face : List Int) {f : Vertex 4 → K} (hf : ∀ v : Fin 16, (face.getD v.val 0 : K) = f (maskToV4 v.val)) :
    eval f (w10Poly a) = (evalQuadSparse (w10BasisSparse.getD a.val []) face : K) := by
  have hsp : w10BasisSparse.getD a.val [] = toSparsePairs (w10BasisZ.getD a.val []) := by
    have ha : a.val < w10BasisZ.length := a.isLt
    simp [w10BasisSparse, List.getD_eq_getElem?_getD, ha]
  rw [hsp, evalQuadSparse_eq_dense (w10BasisZ_lengths a) face]
  unfold w10Poly evalQuadDense
  simp only [map_sum, map_mul, eval_C, eval_X, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt := allPairs16_lt j
  rw [hf ⟨(allPairs16.getD j.val (0, 0)).1, by omega⟩, hf ⟨(allPairs16.getD j.val (0, 0)).2, hlt.2⟩]

theorem bilinH_w10Poly_eq_evalBilinSparse {K : Type*} [CommRing K] (a : Fin 10)
    (f1Z f2Z : List Int) {f1 f2 : Vertex 4 → K}
    (hf1 : ∀ v : Fin 16, (f1Z.getD v.val 0 : K) = f1 (maskToV4 v.val))
    (hf2 : ∀ v : Fin 16, (f2Z.getD v.val 0 : K) = f2 (maskToV4 v.val)) :
    bilinH (w10Poly a) f1 f2 = (evalBilinSparse (w10BasisSparse.getD a.val []) f1Z f2Z : K) := by
  unfold bilinH
  have hsp : w10BasisSparse.getD a.val [] = toSparsePairs (w10BasisZ.getD a.val []) := by
    have ha : a.val < w10BasisZ.length := a.isLt
    simp [w10BasisSparse, List.getD_eq_getElem?_getD, ha]
  have hbil_dense : evalBilinSparse (toSparsePairs (w10BasisZ.getD a.val [])) f1Z f2Z =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (w10BasisZ.getD a.val []).getD j.val 0 *
          (f1Z.getD pq.1 0 * f2Z.getD pq.2 0 + f2Z.getD pq.1 0 * f1Z.getD pq.2 0) := by
    unfold evalBilinSparse toSparsePairs
    have hfold : ∀ (ls : List (Nat × Nat × Int)) (init : Int),
        ls.foldl (fun acc (p, q, c) ↦ acc + c * (f1Z.getD p 0 * f2Z.getD q 0 + f2Z.getD p 0 * f1Z.getD q 0)) init =
        init + (ls.map fun (p, q, c) ↦ c * (f1Z.getD p 0 * f2Z.getD q 0 + f2Z.getD p 0 * f1Z.getD q 0)).sum := by
      intro ls; induction ls with
      | nil => intro init; simp
      | cons x rest ih =>
        intro init; rcases x with ⟨p, q, c⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; ring
    rw [hfold, zero_add]
    have hfilt : ∀ ls : List ((Nat × Nat) × Int),
        ((ls.filterMap fun ((p, q), c) ↦ if c == 0 then none else some (p, q, c)).map
          fun (p, q, c) ↦ c * (f1Z.getD p 0 * f2Z.getD q 0 + f2Z.getD p 0 * f1Z.getD q 0)).sum =
        (ls.map fun ((p, q), c) ↦ c * (f1Z.getD p 0 * f2Z.getD q 0 + f2Z.getD p 0 * f1Z.getD q 0)).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons x rest ih =>
        rcases x with ⟨⟨p, q⟩, c⟩; simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hc : c = 0
        · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, zero_add, ih]
        · have hne : (c == 0) = false := by simp [hc]
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    rw [hfilt]
    have hzip : ((allPairs16.zip (w10BasisZ.getD a.val [])).map
        fun ((p, q), c) ↦ c * (f1Z.getD p 0 * f2Z.getD q 0 + f2Z.getD p 0 * f1Z.getD q 0)).sum =
        ∑ j : Fin 120,
          let pq := allPairs16.getD j.val (0, 0)
          (w10BasisZ.getD a.val []).getD j.val 0 *
            (f1Z.getD pq.1 0 * f2Z.getD pq.2 0 + f2Z.getD pq.1 0 * f1Z.getD pq.2 0) := by
      set bs := w10BasisZ.getD a.val []
      have hlen1 : allPairs16.length = 120 := allPairs16_length
      have hlen2 : bs.length = 120 := w10BasisZ_lengths a
      have hzl : (allPairs16.zip bs).length = 120 := by
        rw [List.length_zip, hlen1, hlen2, min_self]
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by rw [List.length_map, hzl, List.length_ofFn])
      intro i hi1 hi2
      have hi120 : i < 120 := by rwa [List.length_map, hzl] at hi1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD]
      have h1' : allPairs16[i]? = some (allPairs16[i]'(hlen1.symm ▸ hi120)) := List.getElem?_eq_getElem _
      have h2' : bs[i]? = some (bs[i]'(hlen2.symm ▸ hi120)) := List.getElem?_eq_getElem _
      rw [h1', h2']; rfl
    exact hzip
  rw [hsp, hbil_dense, Int.cast_sum]
  unfold w10Poly
  simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt := allPairs16_lt j
  push_cast
  rw [hf1 ⟨(allPairs16.getD j.val (0, 0)).1, by omega⟩,
      hf1 ⟨(allPairs16.getD j.val (0, 0)).2, hlt.2⟩,
      hf2 ⟨(allPairs16.getD j.val (0, 0)).1, by omega⟩,
      hf2 ⟨(allPairs16.getD j.val (0, 0)).2, hlt.2⟩]
  ring

theorem computeForcing3Raw_eq_pairDeg3ForcingBilin {K : Type*} [Field K]
    (pt : List Int) (i : Fin 5) (a b : Fin 10) :
    (((computeForcing3Raw pt).getD i.val []).getD a.val [] |>.getD b.val 0 : K) =
      pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a))
        (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt pt) i := by
  set z := initOfPt (K := K) pt
  set lowTops := linLowerPlusTopsZ pt
  have hlow2 : ∀ (j : Fin 5) (r : Fin 10),
      ((-evalQuadSparse (w10BasisSparse.getD r.val []) (linLowerPlusFaceZ pt j.val) : Int) : K) =
        pairLow2 (w10Poly r) z j := fun j r ↦ by
    unfold pairLow2; rw [Int.cast_neg, ← eval_w10Poly_eq_evalQuadSparse r _ (linLowerPlusFaceZ_eq_linLowerPlus pt j)]
  have hlow3 : ∀ j : Fin 5,
      ((dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt j.val) *
        (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j.val)) : Int) : K) =
        pairLow3Bilin (w10Poly a) (w10Poly b) z j := fun j ↦ by
    rw [Int.cast_mul, hlow2 j b]
    unfold pairLow3Bilin
    have hbil_top : bilinH (w10Poly a) (linLowerPlus z j) (Function.update 0 top4V (pairLow2 (w10Poly b) z j)) =
        (dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt j.val) : K) *
          pairLow2 (w10Poly b) z j := by
      have hsp_g : w10Grad15Sparse.getD a.val [] =
          (toSparsePairs (w10BasisZ.getD a.val [])).filterMap fun (p, q, c) ↦ if q == 15 then some (p, c) else none := by
        have ha1 : a.val < w10BasisSparse.length := by rw [w10BasisSparse, List.length_map]; exact a.isLt
        have ha2 : a.val < w10BasisZ.length := a.isLt
        simp [w10Grad15Sparse, w10BasisSparse, List.getD_eq_getElem?_getD, ha2]
      have hg_eq : (dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt j.val) : K) =
          ∑ m : Fin 120,
            let pq := allPairs16.getD m.val (0, 0)
            if pq.2 = 15 then ((w10BasisZ.getD a.val []).getD m.val 0 : K) * linLowerPlus z j (maskToV4 pq.1) else 0 := by
        rw [hsp_g]
        have hf1 : ∀ (ls : List (Nat × Int)) (init : Int),
            ls.foldl (fun acc (u, c) ↦ acc + c * (linLowerPlusFaceZ pt j.val).getD u 0) init =
            init + (ls.map fun (u, c) ↦ c * (linLowerPlusFaceZ pt j.val).getD u 0).sum := by
          intro ls; induction ls with
          | nil => intro init; simp
          | cons x rest ih => intro init; rcases x with ⟨u, c⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
        unfold dotSparseInt; rw [hf1, zero_add]
        have hf2 : ∀ ls : List ((Nat × Nat) × Int),
            (((ls.filterMap fun ((p, q), c) ↦ if c == 0 then none else some (p, q, c)).filterMap
              fun (p, q, c) ↦ if q == 15 then some (p, c) else none).map
              fun (u, c) ↦ c * (linLowerPlusFaceZ pt j.val).getD u 0).sum =
            (ls.map fun ((p, q), c) ↦ if q = 15 then c * (linLowerPlusFaceZ pt j.val).getD p 0 else 0).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons x rest ih =>
            rcases x with ⟨⟨p, q⟩, c⟩
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            by_cases hc : c = 0
            · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, ite_self, zero_add, ih]
            · have hne : (c == 0) = false := by simp [hc]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
              by_cases hq : q = 15
              · subst hq; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
              · have hqne : (q == 15) = false := by simp [hq]
                simp only [hqne, Bool.false_eq_true, ↓reduceIte, hq, zero_add, ih]
        unfold toSparsePairs; rw [hf2]
        have hzip : ((allPairs16.zip (w10BasisZ.getD a.val [])).map
            fun ((p, q), c) ↦ if q = 15 then c * (linLowerPlusFaceZ pt j.val).getD p 0 else 0).sum =
            ∑ m : Fin 120,
              let pq := allPairs16.getD m.val (0, 0)
              if pq.2 = 15 then (w10BasisZ.getD a.val []).getD m.val 0 * (linLowerPlusFaceZ pt j.val).getD pq.1 0 else 0 := by
          set bs := w10BasisZ.getD a.val []
          have hlen1 : allPairs16.length = 120 := allPairs16_length
          have hlen2 : bs.length = 120 := w10BasisZ_lengths a
          have hzl : (allPairs16.zip bs).length = 120 := by
            rw [List.length_zip, hlen1, hlen2, min_self]
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by rw [List.length_map, hzl, List.length_ofFn])
          intro idx h1 h2
          have hi120 : idx < 120 := by rwa [List.length_map, hzl] at h1
          simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD]
          have h1' : allPairs16[idx]? = some (allPairs16[idx]'(hlen1.symm ▸ hi120)) := List.getElem?_eq_getElem _
          have h2' : bs[idx]? = some (bs[idx]'(hlen2.symm ▸ hi120)) := List.getElem?_eq_getElem _
          rw [h1', h2']; rfl
        rw [hzip, Int.cast_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hlt := allPairs16_lt m
        dsimp only
        split_ifs
        · rw [Int.cast_mul, linLowerPlusFaceZ_eq_linLowerPlus pt j ⟨(allPairs16.getD m.val (0, 0)).1, by omega⟩]
        · simp
      rw [hg_eq, Finset.sum_mul]
      unfold bilinH w10Poly
      simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hlt := allPairs16_lt m
      set pq := allPairs16.getD m.val (0, 0)
      have hne1 : maskToV4 pq.1 ≠ top4V := by
        intro heq; have : v4ToMask (maskToV4 pq.1) = v4ToMask top4V := congrArg v4ToMask heq
        rw [v4ToMask_maskToV4 pq.1 (by omega)] at this
        have htop15 : v4ToMask top4V = 15 := rfl
        omega
      rw [Function.update_of_ne hne1, Pi.zero_apply, add_zero]
      by_cases hq15 : pq.2 = 15
      · have htop : maskToV4 pq.2 = top4V := by rw [hq15]; decide
        rw [ite_eq_left hq15, htop, Function.update_self]; ring
      · have hne2 : maskToV4 pq.2 ≠ top4V := by
          intro heq; have : v4ToMask (maskToV4 pq.2) = v4ToMask top4V := congrArg v4ToMask heq
          rw [v4ToMask_maskToV4 pq.2 (by omega)] at this
          have htop15 : v4ToMask top4V = 15 := rfl
          exact hq15 (by omega)
        rw [ite_eq_right hq15, Function.update_of_ne hne2, Pi.zero_apply]; ring
    exact hbil_top.symm
  have hup3 : ∀ k : Fin 5,
      let refs := upperWeight4Refs k.val
      let au := antiFaceZ (linUpperPlusFaceZ pt lowTops k.val)
      let s4 := refs.foldl (fun acc (_, j) ↦ acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0
      let topVal := -s4 + evalQuadSparse (w10BasisSparse.getD b.val []) au
      let antiUp2 := (List.range 16).map fun v ↦
        let w := 15 - v
        if w == 15 then topVal
        else match refs.find? (fun p ↦ p.1 == w) with
          | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
          | none => 0
      ((-evalBilinSparse (w10BasisSparse.getD a.val []) au antiUp2 : Int) : K) =
        pairUp3Bilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) z k := by
    intro k
    dsimp only
    set refs := upperWeight4Refs k.val
    set au := antiFaceZ (linUpperPlusFaceZ pt lowTops k.val)
    set s4 := refs.foldl (fun acc (_, j) ↦ acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0
    set topVal := -s4 + evalQuadSparse (w10BasisSparse.getD b.val []) au
    set antiUp2 := (List.range 16).map fun v ↦
      let w := 15 - v
      if w == 15 then topVal
      else match refs.find? (fun p ↦ p.1 == w) with
        | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
        | none => 0
    -- Show `antiUp2[v]` casts to `pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k (anti4V (maskToV4 v))`!
    have hau2 : ∀ v : Fin 16, (antiUp2.getD v.val 0 : K) =
        pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k (anti4V (maskToV4 v.val)) := by
      have hs4_eq : (s4 : K) = ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          pairExt2 (w10Poly b) z (Fin.insertNth k true u) := by
        -- Directly match the 4 vertices `14, 13, 11, 7`!
        have hexpand_rhs : ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            pairExt2 (w10Poly b) z (Fin.insertNth k true u) =
            pairLow2 (w10Poly b) z ⟨if 0 < k.val then 0 else 1, by split_ifs <;> omega⟩ +
            pairLow2 (w10Poly b) z ⟨if 1 < k.val then 1 else 2, by split_ifs <;> omega⟩ +
            pairLow2 (w10Poly b) z ⟨if 2 < k.val then 2 else 3, by split_ifs <;> omega⟩ +
            pairLow2 (w10Poly b) z ⟨if 3 < k.val then 3 else 4, by split_ifs <;> omega⟩ := by
          have hsub : ({maskToV4 14, maskToV4 13, maskToV4 11, maskToV4 7} : Finset (Vertex 4)) ⊆
              (Finset.univ : Finset (Vertex 4)).erase top4V := by decide
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_singleton]
            have hm : ∀ (i : Fin 5),
                weight (Fin.insertNth i true (maskToV4 14)) = 4 ∧
                missCoord (Fin.insertNth i true (maskToV4 14)) = ⟨if 0 < i.val then 0 else 1, by split_ifs <;> omega⟩ ∧
                weight (Fin.insertNth i true (maskToV4 13)) = 4 ∧
                missCoord (Fin.insertNth i true (maskToV4 13)) = ⟨if 1 < i.val then 1 else 2, by split_ifs <;> omega⟩ ∧
                weight (Fin.insertNth i true (maskToV4 11)) = 4 ∧
                missCoord (Fin.insertNth i true (maskToV4 11)) = ⟨if 2 < i.val then 2 else 3, by split_ifs <;> omega⟩ ∧
                weight (Fin.insertNth i true (maskToV4 7)) = 4 ∧
                missCoord (Fin.insertNth i true (maskToV4 7)) = ⟨if 3 < i.val then 3 else 4, by split_ifs <;> omega⟩ := by
              decide
            obtain ⟨w1, m1, w2, m2, w3, m3, w4, m4⟩ := hm k
            simp only [pairExt2, w1, w2, w3, w4, m1, m2, m3, m4, ↓reduceIte]; ring
          · intro u hu hnot
            have hw : weight (Fin.insertNth k true u) ≠ 4 := by
              rw [← maskToV4_v4ToMask u] at hu hnot ⊢
              have : ∀ (i : Fin 5) (x : Fin 16), maskToV4 x.val ∈ (Finset.univ : Finset (Vertex 4)).erase top4V →
                  maskToV4 x.val ∉ ({maskToV4 14, maskToV4 13, maskToV4 11, maskToV4 7} : Finset (Vertex 4)) →
                  weight (Fin.insertNth i true (maskToV4 x.val)) ≠ 4 := by decide
              exact this k ⟨v4ToMask u, v4ToMask_lt u⟩ hu hnot
            simp [pairExt2, hw]
        rw [hexpand_rhs]
        unfold s4 refs upperWeight4Refs
        simp only [List.foldl_cons, List.foldl_nil, zero_add, Int.cast_add]
        have hl := fun (j : Fin 5) ↦ hlow2 j b
        have h0' := hl ⟨if 0 < k.val then 0 else 1, by split_ifs <;> omega⟩
        have h1' := hl ⟨if 1 < k.val then 1 else 2, by split_ifs <;> omega⟩
        have h2' := hl ⟨if 2 < k.val then 2 else 3, by split_ifs <;> omega⟩
        have h3' := hl ⟨if 3 < k.val then 3 else 4, by split_ifs <;> omega⟩
        dsimp only at h0' h1' h2' h3'
        rw [h0', h1', h2', h3']
      intro v
      have hv16 : v.val < 16 := v.isLt
      have hget : antiUp2.getD v.val 0 =
          let w := 15 - v.val
          if w == 15 then topVal
          else match refs.find? (fun p ↦ p.1 == w) with
            | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
            | none => 0 := by
        simp [antiUp2, List.getD_eq_getElem?_getD, hv16]
      rw [hget, maskToV4_anti]
      by_cases hv0 : v.val = 0
      · have hw15 : 15 - v.val = 15 := by omega
        have htop : maskToV4 15 = top4V := by decide
        simp only [hw15, beq_self_eq_true, ↓reduceIte, htop, pairUp2Face, Function.update_self, topVal,
          Int.cast_add, Int.cast_neg, hs4_eq]
        rw [map_neg, eval_antiPoly, sub_neg_eq_add]
        congr 1
        exact (eval_w10Poly_eq_evalQuadSparse b au (antiFaceZ_linUpperPlusFaceZ_eq pt k)).symm
      · have hne15 : 15 - v.val ≠ 15 := by omega
        have hne_top : maskToV4 (15 - v.val) ≠ top4V := by
          intro h; have := congrArg v4ToMask h; rw [v4ToMask_maskToV4 _ (by omega)] at this
          have h15 : v4ToMask top4V = 15 := rfl; omega
        simp only [beq_false_of_ne hne15, Bool.false_eq_true, ↓reduceIte, pairUp2Face,
          Function.update_of_ne hne_top]
        set w : Fin 16 := ⟨15 - v.val, by omega⟩
        have hm_none : ∀ (i : Fin 5) (x : Fin 16), x.val ≠ 15 →
            (upperWeight4Refs i.val).find? (fun p ↦ p.1 == x.val) = none →
            weight (Fin.insertNth i true (maskToV4 x.val)) ≠ 4 := by decide
        have hm_some : ∀ (i : Fin 5) (x : Fin 16), x.val ≠ 15 →
            ((upperWeight4Refs i.val).find? (fun p ↦ p.1 == x.val)).isSome = true →
            weight (Fin.insertNth i true (maskToV4 x.val)) = 4 ∧
            (missCoord (Fin.insertNth i true (maskToV4 x.val))).val =
              (((upperWeight4Refs i.val).find? (fun p ↦ p.1 == x.val)).map Prod.snd).getD 0 := by decide
        cases hf : (upperWeight4Refs k.val).find? (fun p ↦ p.1 == w.val) with
        | none =>
          have hnw := hm_none k w hne15 hf
          dsimp only [w] at hnw
          simp only [pairExt2, ite_eq_right hnw, Int.cast_zero]
        | some p =>
          have hsw := hm_some k w hne15 (by rw [hf]; rfl)
          rw [hf] at hsw
          simp only [Option.map_some, Option.getD_some] at hsw
          dsimp only [w] at hsw
          simp only [pairExt2, ite_eq_left hsw.1]
          have hj_eq : p.2 = (missCoord (Fin.insertNth k true (maskToV4 (15 - v.val)))).val := hsw.2.symm
          rw [hj_eq]
          exact hlow2 (missCoord (Fin.insertNth k true (maskToV4 (15 - v.val)))) b
    rw [Int.cast_neg, ← bilinH_w10Poly_eq_evalBilinSparse a au antiUp2
        (f1 := linUpperPlus z k ∘ anti4V)
        (f2 := pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k ∘ anti4V)
        (antiFaceZ_linUpperPlusFaceZ_eq pt k) hau2]
    unfold pairUp3Bilin bilinH
    simp only [map_neg, eval_antiPoly]
    have hcomp_add : (linUpperPlus z k + pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k) ∘ anti4V =
        (linUpperPlus z k ∘ anti4V) + (pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k ∘ anti4V) := rfl
    rw [hcomp_add]; ring
  -- Now unpack `computeForcing3Raw pt` at `(i, a, b)`!
  have hi5 : i.val < 5 := i.isLt
  have ha10 : a.val < 10 := a.isLt
  have hb10 : b.val < 10 := b.isLt
  have h10s : w10BasisSparse.length = 10 := by simp [w10BasisSparse, w10BasisZ]
  have h10g : w10Grad15Sparse.length = 10 := by simp [w10Grad15Sparse, h10s]
  have hraw : (((computeForcing3Raw pt).getD i.val []).getD a.val []).getD b.val 0 =
      (dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt i.val) *
        (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt i.val)) -
       dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt 0) *
        (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt 0))) +
      ((-evalBilinSparse (w10BasisSparse.getD a.val [])
          (antiFaceZ (linUpperPlusFaceZ pt lowTops i.val))
          ((List.range 16).map fun v ↦
            let w := 15 - v
            if w == 15 then
              -(upperWeight4Refs i.val).foldl (fun acc (_, j) ↦ acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0 +
                evalQuadSparse (w10BasisSparse.getD b.val []) (antiFaceZ (linUpperPlusFaceZ pt lowTops i.val))
            else match (upperWeight4Refs i.val).find? (fun p ↦ p.1 == w) with
              | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
              | none => 0)) -
       (-evalBilinSparse (w10BasisSparse.getD a.val [])
          (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
          ((List.range 16).map fun v ↦
            let w := 15 - v
            if w == 15 then
              -(upperWeight4Refs 0).foldl (fun acc (_, j) ↦ acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0 +
                evalQuadSparse (w10BasisSparse.getD b.val []) (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))
            else match (upperWeight4Refs 0).find? (fun p ↦ p.1 == w) with
              | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
              | none => 0))) := by
    unfold computeForcing3Raw
    set lowFaces := (List.range 5).map (linLowerPlusFaceZ pt)
    set low2 := lowFaces.map fun f ↦ w10BasisSparse.map fun sp ↦ -evalQuadSparse sp f
    have hlow2_get : ∀ (j : Nat), j < 5 →
        (low2.getD j []).getD b.val 0 =
        -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j) := fun j hj ↦ by
      simp only [low2, lowFaces, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem (show b.val < w10BasisSparse.length by rw [h10s]; exact hb10)]
    have hlow3_get : ∀ (k : Nat), k < 5 →
        ((((lowFaces.zip low2).map fun (f, l2) ↦
          w10Grad15Sparse.map fun g15 ↦ l2.map fun l2b ↦ dotSparseInt g15 f * l2b).getD k []).getD a.val []).getD b.val 0 =
        dotSparseInt (w10Grad15Sparse.getD a.val []) (linLowerPlusFaceZ pt k) *
          (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt k)) := fun k hk ↦ by
      have hlen_lf : lowFaces.length = 5 := by simp [lowFaces]
      have hlen_l2 : low2.length = 5 := by simp [low2, lowFaces]
      have hk_zip : k < (lowFaces.zip low2).length := by rw [List.length_zip, hlen_lf, hlen_l2, min_self]; exact hk
      have hzip_elem : (lowFaces.zip low2)[k]? = some (lowFaces[k]'(hlen_lf.symm ▸ hk), low2[k]'(hlen_l2.symm ▸ hk)) := by
        rw [List.getElem?_eq_getElem hk_zip, List.getElem_zip]
      have hlf_k : lowFaces[k]'(hlen_lf.symm ▸ hk) = linLowerPlusFaceZ pt k := by simp [lowFaces]
      have hl2_k : (low2[k]'(hlen_l2.symm ▸ hk)).getD b.val 0 =
          -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt k) := by
        have := hlow2_get k hk
        rw [List.getD_eq_getElem?_getD (l := low2), List.getElem?_eq_getElem (hlen_l2.symm ▸ hk),
            Option.getD_some] at this
        exact this
      have hl2_len : (low2[k]'(hlen_l2.symm ▸ hk)).length = 10 := by simp [low2, h10s]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hzip_elem, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem (show a.val < w10Grad15Sparse.length by rw [h10g]; exact ha10),
        List.getElem?_eq_getElem (show b.val < (low2[k]'(hlen_l2.symm ▸ hk)).length by rw [hl2_len]; exact hb10),
        hlf_k]
      have hga : w10Grad15Sparse[a.val]'(h10g.symm ▸ ha10) = w10Grad15Sparse.getD a.val [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h10g.symm ▸ ha10), Option.getD_some]
      have hlb : (low2[k]'(hlen_l2.symm ▸ hk))[b.val]'(hl2_len.symm ▸ hb10) =
          -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt k) := by
        rw [← hl2_k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl2_len.symm ▸ hb10), Option.getD_some]
      rw [hga, hlb]
      simp [List.getD_eq_getElem?_getD, h10s, h10g, ha10, hb10]
    have hfold_eq : ∀ k : Fin 5,
        (upperWeight4Refs k.val).foldl (fun acc (_, j) ↦ acc + (low2.getD j []).getD b.val 0) 0 =
        (upperWeight4Refs k.val).foldl (fun acc (_, j) ↦
          acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0 := fun k ↦ by
      unfold upperWeight4Refs
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hlow2_get _ (by split_ifs <;> omega), hlow2_get _ (by split_ifs <;> omega),
          hlow2_get _ (by split_ifs <;> omega), hlow2_get _ (by split_ifs <;> omega)]
    have hmap_eq : ∀ k : Fin 5,
        ((List.range 16).map fun v ↦
          let w := 15 - v
          if w == 15 then
            -(upperWeight4Refs k.val).foldl (fun acc (_, j) ↦ acc + (low2.getD j []).getD b.val 0) 0 +
              evalQuadSparse (w10BasisSparse.getD b.val []) (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val))
          else match (upperWeight4Refs k.val).find? (fun p ↦ p.1 == w) with
            | some (_, j) => (low2.getD j []).getD b.val 0
            | none => 0) =
        ((List.range 16).map fun v ↦
          let w := 15 - v
          if w == 15 then
            -(upperWeight4Refs k.val).foldl (fun acc (_, j) ↦
              acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0 +
              evalQuadSparse (w10BasisSparse.getD b.val []) (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val))
          else match (upperWeight4Refs k.val).find? (fun p ↦ p.1 == w) with
            | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
            | none => 0) := fun k ↦ by
      refine List.map_congr_left fun v _ ↦ ?_
      dsimp only
      rw [hfold_eq k]
      split_ifs
      · rfl
      · cases hf : (upperWeight4Refs k.val).find? (fun p ↦ p.1 == 15 - v) with
        | none => rfl
        | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          exact hlow2_get p.2 (upperWeight4Refs_spec k p hmem).2.1
    let antiUs := (List.range 5).map fun idx ↦ antiFaceZ (linUpperPlusFaceZ pt lowTops idx)
    have hup_get : ∀ k : Fin 5,
        ((((List.range 5).map fun idx ↦
          let refs := upperWeight4Refs idx
          let au := antiUs.getD idx []
          let antiUp2s := (List.range 10).map fun b' ↦
            let s4 := refs.foldl (fun acc (_, j) ↦ acc + (low2.getD j []).getD b' 0) 0
            let topVal := -s4 + evalQuadSparse (w10BasisSparse.getD b' []) au
            (List.range 16).map fun v ↦
              let w := 15 - v
              if w == 15 then topVal
              else match refs.find? (fun p ↦ p.1 == w) with
                | some (_, j) => (low2.getD j []).getD b' 0
                | none => 0
          w10BasisSparse.map fun spA ↦ antiUp2s.map fun au2b ↦ -evalBilinSparse spA au au2b).getD k.val []).getD a.val []).getD b.val 0 =
        -evalBilinSparse (w10BasisSparse.getD a.val [])
          (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val))
          ((List.range 16).map fun v ↦
            let w := 15 - v
            if w == 15 then
              -(upperWeight4Refs k.val).foldl (fun acc (_, j) ↦
                acc + (-evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j))) 0 +
                evalQuadSparse (w10BasisSparse.getD b.val []) (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val))
            else match (upperWeight4Refs k.val).find? (fun p ↦ p.1 == w) with
              | some (_, j) => -evalQuadSparse (w10BasisSparse.getD b.val []) (linLowerPlusFaceZ pt j)
              | none => 0) := fun k ↦ by
      have hgetD_map_range : ∀ {α : Type} (f : Nat → α) (n m : Nat) (d : α), m < n →
          ((List.range n).map f).getD m d = f m := fun f n m d hm ↦ by
        simp [List.getD_eq_getElem?_getD, hm]
      have hgetD_map : ∀ {α β : Type} (f : α → β) (l : List α) (m : Nat) (d1 : α) (d2 : β), m < l.length →
          (l.map f).getD m d2 = f (l.getD m d1) := fun f l m d1 d2 hm ↦ by
        simp [List.getD_eq_getElem?_getD, hm]
      have hk5 : k.val < 5 := k.isLt
      rw [hgetD_map_range _ 5 k.val ([] : List (List Int)) hk5]
      dsimp only
      rw [hgetD_map _ w10BasisSparse a.val ([] : List (Nat × Nat × Int)) ([] : List Int) (h10s.symm ▸ ha10),
          hgetD_map _ _ b.val ([] : List Int) (0 : Int) (by simp [hb10]),
          hgetD_map_range _ 10 b.val ([] : List Int) hb10]
      have hau : antiUs.getD k.val [] = antiFaceZ (linUpperPlusFaceZ pt lowTops k.val) :=
        hgetD_map_range _ 5 k.val ([] : List Int) hk5
      rw [hau]
      exact congrArg (fun l ↦ -evalBilinSparse (w10BasisSparse.getD a.val [])
        (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val)) l) (hmap_eq k)
    have hgetD_map_range : ∀ {α : Type} (f : Nat → α) (n m : Nat) (d : α), m < n →
        ((List.range n).map f).getD m d = f m := fun f n m d hm ↦ by
      simp [List.getD_eq_getElem?_getD, hm]
    rw [hgetD_map_range _ 5 i.val ([] : List (List Int)) hi5,
        hgetD_map_range _ 10 a.val ([] : List Int) ha10,
        hgetD_map_range _ 10 b.val (0 : Int) hb10]
    rw [hlow3_get i.val hi5, hlow3_get 0 (by decide), hup_get i, show (0 : Nat) = (0 : Fin 5).val from rfl, hup_get 0]
  rw [hraw]
  simp only [Int.cast_add, Int.cast_sub]
  have hlow3_0 := hlow3 0
  have hup3_0 := hup3 0
  simp only [Fin.val_zero] at hlow3_0 hup3_0
  rw [hlow3 i, hlow3_0, hup3 i, hup3_0]
  rfl

end IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
