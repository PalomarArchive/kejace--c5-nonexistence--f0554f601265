module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.LinearFaces
public import IntegrableSystems.BHCC.AllMinusAllDeg.HarmonicSpace
public import IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
public import IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge

/-!
# Bridge between computable integer face evaluations and algebraic `LinearFaces` / `HarmonicSpace` / `JetBridge`

Connects:
1. `BlockVerify.linLowerFaceZ` / `linUpperFaceZ` to `LinearFaces.linLower` / `linUpper` over `ℤ`
   and any `[CommRing K]` via `initOfPt` / `initOfPtK`.
2. `Deg23Verify.defectPairZ`, `defectTripleZ`, `defectForcingZ` to `LinearFaces.defectEval` and
   `JetBridge.deg3ForcingBilin`.
3. `BlockVerify.defectSymPairsZ` and `defectF0Z` to `HarmonicSpace.actRev4`/`actAnti4`,
   `pairProdPoly`, and `F0_deg4`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Data
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify

/-! ## 5-cube mask encoding and `initOfPt` -/

/-- Convert `Vertex 5` to its 5-bit mask `0..31`. -/
def v5ToMask (x : Vertex 5) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
  (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
  (if x 4 then 16 else 0)

theorem v5ToMask_insertNth (v : Vertex 4) (i : Fin 5) (b : Bool) :
    v5ToMask (Fin.insertNth i b v) = insertBit5 (v4ToMask v) i.val b := by
  revert v i b; decide

theorem v4ToMask_top4V : v4ToMask top4V = 15 := by decide

theorem maskToV4_15 : maskToV4 15 = top4V := by decide

theorem v4ToMask_rev4 (v : Vertex 4) : v4ToMask (rev4 v) = revMask4 (v4ToMask v) := by
  revert v; decide

theorem v4ToMask_anti4 (v : Vertex 4) : v4ToMask (anti4 v) = antiMask4 (v4ToMask v) := by
  revert v; decide

theorem maskToV4_revMask4 (m : Nat) (hm : m < 16) :
    maskToV4 (revMask4 m) = rev4 (maskToV4 m) := by
  have : ∀ k : Fin 16, maskToV4 (revMask4 k.val) = rev4 (maskToV4 k.val) := by decide
  exact this ⟨m, hm⟩

theorem maskToV4_antiMask4 (m : Nat) (hm : m < 16) :
    maskToV4 (antiMask4 m) = anti4 (maskToV4 m) := by
  have : ∀ k : Fin 16, maskToV4 (antiMask4 k.val) = anti4 (maskToV4 k.val) := by decide
  exact this ⟨m, hm⟩

/-- Initial 5-cube data over `ℤ` read from a 26-entry integer point `pt`. -/
def initOfPt (pt : List Int) : InitialData 4 ℤ :=
  fun v ↦ pt.getD (initIdx5 (v5ToMask v.val)) 0

/-- Initial 5-cube data over any commutative ring `K` read from an integer point `pt`. -/
def initOfPtK (K : Type*) [CommRing K] (pt : List Int) : InitialData 4 K :=
  fun v ↦ (initOfPt pt v : K)

private theorem foldl_add_range (n : Nat) (f : Nat → Int) :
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

theorem linLowerFaceZ_getD_eq (pt : List Int) (j : Fin 5) (v : Vertex 4) :
    (linLowerFaceZ pt j.val).getD (v4ToMask v) 0 = linLower (initOfPt pt) j v := by
  have hvs_len : ((List.range 15).map fun u ↦ pt.getD (initIdx5 (insertBit5 u j.val false)) 0).length = 15 := by
    simp
  have hvs_get : ∀ u : Nat, u < 15 →
      ((List.range 15).map fun w ↦ pt.getD (initIdx5 (insertBit5 w j.val false)) 0).getD u 0 =
        pt.getD (initIdx5 (insertBit5 u j.val false)) 0 := by
    intro u hu
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show u < (List.range 15).length by simpa using hu),
      List.getElem_range, Option.map_some, Option.getD_some]
  by_cases hv : v = top4V
  · subst hv
    rw [v4ToMask_top4V]
    unfold linLowerFaceZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hvs_len]),
      hvs_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [linLower, linSol_lowerTop, linLowerTop]
    rw [foldl_add_range]
    congr 1
    -- Biject `Finset.range 15` with `(Finset.univ : Finset (Vertex 4)).erase top4V` via `maskToV4`
    refine Finset.sum_bij (fun u _ ↦ maskToV4 u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have := congrArg v4ToMask heq
      rw [v4ToMask_maskToV4 u (by omega), v4ToMask_top4V] at this
      omega
    · intro u1 hu1 u2 hu2 heq
      have h1 := Finset.mem_range.mp hu1
      have h2 := Finset.mem_range.mp hu2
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
      rw [g4MaskZ_eq_g4Z u (by omega), hvs_get u hu15, dite_eq_left hlt4]
      dsimp only [initOfPt]
      rw [v5ToMask_insertNth, v4ToMask_maskToV4 u (by omega)]
  · have hlt15 : v4ToMask v < 15 := by
      have h16 := v4ToMask_lt v
      have hne15 : v4ToMask v ≠ 15 := fun h ↦ hv (by rw [← maskToV4_v4ToMask v, h, maskToV4_15])
      omega
    unfold linLowerFaceZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hvs_len]; exact hlt15),
      ← List.getD_eq_getElem?_getD, hvs_get (v4ToMask v) hlt15]
    rw [linLower]
    have hlt4 : weight (Fin.insertNth j false v) < 4 := lower4_of_ne_top j hv
    rw [linSol_initial (initOfPt pt) ⟨Fin.insertNth j false v, hlt4⟩]
    dsimp only [initOfPt]
    rw [v5ToMask_insertNth]

theorem linLowerTopsZ_getD_eq (pt : List Int) (j : Fin 5) :
    (linLowerTopsZ pt).getD j.val 0 = linLowerTop (initOfPt pt) j := by
  have hget : (linLowerTopsZ pt).getD j.val 0 = (linLowerFaceZ pt j.val).getD 15 0 := by
    simp only [linLowerTopsZ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show j.val < (List.range 5).length by simp),
      List.getElem_range, Option.map_some, Option.getD_some]
  rw [hget, ← v4ToMask_top4V, linLowerFaceZ_getD_eq pt j top4V, linLower, linSol_lowerTop]

theorem linExt1Z_eq (pt : List Int) (x : Vertex 5) (hx : x ≠ top5V) :
    linExt1Z pt (linLowerTopsZ pt) (v5ToMask x) = linExt1 (initOfPt pt) x := by
  rcases weight_cases x with hlt | heq4 | htop
  · have hnotw4 : v5ToMask x ≠ 30 ∧ v5ToMask x ≠ 29 ∧ v5ToMask x ≠ 27 ∧ v5ToMask x ≠ 23 ∧ v5ToMask x ≠ 15 := by
      revert x hlt; decide
    have hmatch : linExt1Z pt (linLowerTopsZ pt) (v5ToMask x) = pt.getD (initIdx5 (v5ToMask x)) 0 := by
      unfold linExt1Z
      split
      · exfalso; exact hnotw4.1 (by assumption)
      · exfalso; exact hnotw4.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.2.1 (by assumption)
      · exfalso; exact hnotw4.2.2.2.2 (by assumption)
      · rfl
    rw [hmatch, linExt1_initial (initOfPt pt) ⟨x, hlt⟩]; rfl
  · have hmiss : ∀ y : Vertex 5, weight y = 4 →
        (v5ToMask y = 30 ∧ missCoord y = 0) ∨
        (v5ToMask y = 29 ∧ missCoord y = 1) ∨
        (v5ToMask y = 27 ∧ missCoord y = 2) ∨
        (v5ToMask y = 23 ∧ missCoord y = 3) ∨
        (v5ToMask y = 15 ∧ missCoord y = 4) := by decide
    rw [linExt1, dite_eq_right (by omega), ite_eq_left heq4]
    rcases hmiss x heq4 with ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ <;>
      (rw [hm, hc, linExt1Z, ← linLowerTopsZ_getD_eq]; rfl)
  · exact absurd htop hx

theorem linUpperFaceZ_getD_eq (pt : List Int) (i : Fin 5) (v : Vertex 4) :
    (linUpperFaceZ pt (linLowerTopsZ pt) i.val).getD (v4ToMask v) 0 =
      linUpper (initOfPt pt) i v := by
  have hvs_len : ((List.range 15).map fun u ↦
      linExt1Z pt (linLowerTopsZ pt) (insertBit5 u i.val true)).length = 15 := by simp
  have hvs_get : ∀ u : Nat, u < 15 →
      ((List.range 15).map fun w ↦
        linExt1Z pt (linLowerTopsZ pt) (insertBit5 w i.val true)).getD u 0 =
        linExt1Z pt (linLowerTopsZ pt) (insertBit5 u i.val true) := by
    intro u hu
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show u < (List.range 15).length by simpa using hu),
      List.getElem_range, Option.map_some, Option.getD_some]
  by_cases hv : v = top4V
  · subst hv
    rw [v4ToMask_top4V]
    unfold linUpperFaceZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hvs_len]),
      hvs_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have htop_ins : ∀ i' : Fin 5, Fin.insertNth i' true top4V = top5V := by decide
    rw [linUpper, htop_ins i,
      linSol_top5, ← linUpperTop_agree (initOfPt pt) i, linUpperTop, foldl_add_range]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ maskToV4 u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu15 : u < 15 := Finset.mem_range.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have := congrArg v4ToMask heq
      rw [v4ToMask_maskToV4 u (by omega), v4ToMask_top4V] at this
      omega
    · intro u1 hu1 u2 hu2 heq
      have h1 := Finset.mem_range.mp hu1
      have h2 := Finset.mem_range.mp hu2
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
      rw [g4MaskZ_eq_g4Z u (by omega), hvs_get u hu15,
        show insertBit5 u i.val true = v5ToMask (Fin.insertNth i true (maskToV4 u)) by
          rw [v5ToMask_insertNth, v4ToMask_maskToV4 u (by omega)],
        linExt1Z_eq pt _ hne_top]
  · have hlt15 : v4ToMask v < 15 := by
      have h16 := v4ToMask_lt v
      have hne15 : v4ToMask v ≠ 15 := fun h ↦ hv (by rw [← maskToV4_v4ToMask v, h, maskToV4_15])
      omega
    unfold linUpperFaceZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hvs_len]; exact hlt15),
      ← List.getD_eq_getElem?_getD, hvs_get (v4ToMask v) hlt15]
    rw [linUpper]
    have hne_top : Fin.insertNth i true v ≠ top5V := fun h ↦
      hv ((insertNth_eq_top5_iff i true v).1 h).2
    rw [← v5ToMask_insertNth, linExt1Z_eq pt _ hne_top]
    rcases weight_cases (Fin.insertNth i true v) with hlt | heq4 | htop
    · rw [linExt1_initial (initOfPt pt) ⟨_, hlt⟩, linSol_initial (initOfPt pt) ⟨_, hlt⟩]
    · rw [eq_insertNth_missCoord _ heq4, linExt1_lowerTop, linSol_lowerTop]
    · exact absurd htop hne_top

theorem linLower_initOfPtK (K : Type*) [CommRing K] (pt : List Int) (j : Fin 5) (v : Vertex 4) :
    linLower (initOfPtK K pt) j v = ((linLowerFaceZ pt j.val).getD (v4ToMask v) 0 : K) := by
  rw [linLowerFaceZ_getD_eq pt j v]
  exact linLower_map (Int.castRingHom K) (initOfPt pt) j v

theorem linUpper_initOfPtK (K : Type*) [CommRing K] (pt : List Int) (i : Fin 5) (v : Vertex 4) :
    linUpper (initOfPtK K pt) i v = ((linUpperFaceZ pt (linLowerTopsZ pt) i.val).getD (v4ToMask v) 0 : K) := by
  rw [linUpperFaceZ_getD_eq pt i v]
  exact linUpper_map (Int.castRingHom K) (initOfPt pt) i v

/-! ## Bridge for Degree 2 & Degree 3 (`defectPairZ`, `defectTripleZ`, `defectForcingZ`) -/

theorem defectPairZ_eq_defectEval {K : Type*} [CommRing K] {p q : Nat} (hp : p < 16) (hq : q < 16)
    (pt : List Int) (i : Fin 5) :
    (defectPairZ p q pt i.val : K) =
      defectEval (X (maskToV4 p) * X (maskToV4 q)) (initOfPtK K pt) i := by
  simp only [defectEval, defectPairZ, map_mul, eval_X,
    linLower_initOfPtK, linUpper_initOfPtK,
    v4ToMask_maskToV4 p hp, v4ToMask_maskToV4 q hq]
  push_cast; rfl

theorem defectTripleZ_eq_defectEval {K : Type*} [CommRing K] {a b c : Nat}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (pt : List Int) (i : Fin 5) :
    (defectTripleZ a b c pt i.val : K) =
      defectEval (X (maskToV4 a) * X (maskToV4 b) * X (maskToV4 c)) (initOfPtK K pt) i := by
  simp only [defectEval, defectTripleZ, map_mul, eval_X,
    linLower_initOfPtK, linUpper_initOfPtK,
    v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb, v4ToMask_maskToV4 c hc]
  push_cast; rfl

/-- The 11 integral quadratic kernel basis polynomials `HBasisPoly r : MvPolynomial (Vertex 4) ℤ`. -/
noncomputable def HBasisPoly (r : Fin 11) : MvPolynomial (Vertex 4) ℤ :=
  ∑ j : Fin 120,
    let pq := allPairs16.getD j.val (0, 0)
    C ((HBasisZ.getD r.val []).getD j.val 0) * (X (maskToV4 pq.1) * X (maskToV4 pq.2))

theorem homogSqPart_two_HBasisPoly (r : Fin 11) :
    homogSqPart 2 (HBasisPoly r) = HBasisPoly r := by
  unfold HBasisPoly
  rw [show homogSqPart 2 (∑ j : Fin 120,
      C ((HBasisZ.getD r.val []).getD j.val 0) *
        (X (maskToV4 (allPairs16.getD j.val (0, 0)).1) *
         X (maskToV4 (allPairs16.getD j.val (0, 0)).2))) =
    ∑ j : Fin 120, homogSqPart 2 (C ((HBasisZ.getD r.val []).getD j.val 0) *
      (X (maskToV4 (allPairs16.getD j.val (0, 0)).1) *
       X (maskToV4 (allPairs16.getD j.val (0, 0)).2))) by
    induction (Finset.univ : Finset (Fin 120)) using Finset.induction_on with
    | empty => simp [homogSqPart]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogSqPart_add, ih]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [homogSqPart_C_mul]
  congr 1
  have hlt := allPairs16_lt j
  set pq := allPairs16.getD j.val (0, 0)
  have hne : maskToV4 pq.1 ≠ maskToV4 pq.2 := by
    intro h
    have := congrArg v4ToMask h
    rw [v4ToMask_maskToV4 pq.1 (by omega), v4ToMask_maskToV4 pq.2 hlt.2] at this
    omega
  have hprod : X (maskToV4 pq.1) * X (maskToV4 pq.2) =
      ∏ v ∈ ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)), (X v : MvPolynomial (Vertex 4) ℤ) := by
    rw [Finset.prod_pair hne]
  rw [hprod]
  unfold homogSqPart
  rw [Finset.sum_eq_single ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4))]
  · rw [← monomial_sqExp, coeff_monomial, ite_eq_left rfl, map_one, one_mul]
  · intro S _ hSne
    rw [← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hSne (sqExp_injective h).symm),
      map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩) hnot

private theorem eval_HBasisPoly_eq (r : Fin 11) (face : List Int) (f : Vertex 4 → ℤ)
    (hf : ∀ v, f v = face.getD (v4ToMask v) 0) :
    eval f (HBasisPoly r) = evalQuadSparse (HBasisSparse.getD r.val []) face := by
  rw [evalQuadSparse_HBasis r face]
  unfold HBasisPoly evalQuadDense
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt := allPairs16_lt j
  set pq := allPairs16.getD j.val (0, 0)
  simp only [map_mul, eval_C, eval_X, hf, v4ToMask_maskToV4 pq.1 (by omega),
    v4ToMask_maskToV4 pq.2 hlt.2]
  ring

private theorem bilinH_HBasisPoly_eq (r : Fin 11) (f g : Vertex 4 → ℤ) :
    bilinH (HBasisPoly r) f g =
      ∑ v : Vertex 4, (∑ u : Vertex 4, HEntryZ r.val (v4ToMask v) (v4ToMask u) * f u) * g v := by
  have hbilin_pair : ∀ (v1 v2 : Vertex 4),
      bilinH (X v1 * X v2 : MvPolynomial (Vertex 4) ℤ) f g = f v1 * g v2 + f v2 * g v1 := by
    intro v1 v2; unfold bilinH; simp; ring
  have hbilin_sum : bilinH (HBasisPoly r) f g =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (HBasisZ.getD r.val []).getD j.val 0 *
          (f (maskToV4 pq.1) * g (maskToV4 pq.2) + f (maskToV4 pq.2) * g (maskToV4 pq.1)) := by
    unfold HBasisPoly bilinH
    simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbilin_sum]
  -- Expand RHS over ordered pairs `(v, u)` with `v ≠ u`, split into `u < v` and `v < u`!
  have hsym : ∀ p q : Nat, HEntryZ r.val p q = HEntryZ r.val q p := by
    intro p q
    unfold HEntryZ pairIndex16
    by_cases hpq : p = q
    · subst hpq; simp
    · have h1 : (p == q) = false := by simp [hpq]
      have h2 : (q == p) = false := by simp [Ne.symm hpq]
      simp [h1, h2, Nat.min_comm, Nat.max_comm]
  have hrhs : ∑ v : Vertex 4, (∑ u : Vertex 4, HEntryZ r.val (v4ToMask v) (v4ToMask u) * f u) * g v =
      ∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
        HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) := by
    have hbij : ∀ (h : Vertex 4 → ℤ),
        ∑ v : Vertex 4, h v = ∑ p ∈ Finset.range 16, h (maskToV4 p) := fun h ↦ by
      symm
      refine Finset.sum_bij (fun p _ ↦ maskToV4 p) (fun _ _ ↦ Finset.mem_univ _)
        (fun p1 hp1 p2 hp2 heq ↦ by
          have := congrArg v4ToMask heq
          rwa [v4ToMask_maskToV4 _ (Finset.mem_range.mp hp1),
            v4ToMask_maskToV4 _ (Finset.mem_range.mp hp2)] at this)
        (fun v _ ↦ ⟨v4ToMask v, Finset.mem_range.mpr (v4ToMask_lt v), maskToV4_v4ToMask v⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_mul, hbij]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [v4ToMask_maskToV4 p (Finset.mem_range.mp hp), v4ToMask_maskToV4 q (Finset.mem_range.mp hq)]
  rw [hrhs]
  -- Split `range 16 × range 16` into `p < q`, `q < p`, `p = q` (where HEntryZ = 0)
  have hsplit : ∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
      HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) =
      ∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
        if p < q then
          HEntryZ r.val p q * (f (maskToV4 p) * g (maskToV4 q) + f (maskToV4 q) * g (maskToV4 p))
        else 0 := by
    have h1 : ∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
        HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) =
        (∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
          if p < q then HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) else 0) +
        (∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
          if q < p then HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [hlt, show ¬ q < p by omega]
      · simp [HEntryZ]
      · simp [hgt, show ¬ p < q by omega]
    rw [h1]
    have hswap : (∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
          if q < p then HEntryZ r.val p q * f (maskToV4 q) * g (maskToV4 p) else 0) =
        ∑ p ∈ Finset.range 16, ∑ q ∈ Finset.range 16,
          if p < q then HEntryZ r.val p q * f (maskToV4 p) * g (maskToV4 q) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hsym q p]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, ← Finset.sum_product', ← Finset.sum_filter]
  -- Biject `Fin 120` with `(range 16 × range 16).filter (p < q)` via `allPairs16`
  let e : Fin 120 → Nat × Nat := fun j ↦ allPairs16.getD j.val (0, 0)
  have he_inj : Function.Injective e := by
    intro j1 j2 h
    have h1 := (pairIndex16_spec j1).1
    have h2 := (pairIndex16_spec j2).1
    dsimp only [e] at h
    rw [h] at h1
    exact Fin.ext (h1.symm.trans h2)
  have he_mem : ∀ j : Fin 120, e j ∈ (Finset.range 16 ×ˢ Finset.range 16).filter (fun pq ↦ pq.1 < pq.2) := by
    intro j
    have hlt := allPairs16_lt j
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, e]
    omega
  have he_card : (Finset.univ.image e).card =
      ((Finset.range 16 ×ˢ Finset.range 16).filter (fun pq ↦ pq.1 < pq.2)).card := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin,
      Finset.card_filter, Finset.sum_product]
    have hrow : ∀ p ∈ Finset.range 16,
        (∑ q ∈ Finset.range 16, if p < q then 1 else 0) = 15 - p := by
      intro p hp
      have hp16 : p < 16 := Finset.mem_range.mp hp
      rw [← Finset.card_filter]
      have hset : (Finset.range 16).filter (fun q ↦ p < q) = Finset.Ico (p + 1) 16 := by
        ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hrow]
    decide
  have he_eq : ((Finset.range 16 ×ˢ Finset.range 16).filter (fun pq ↦ pq.1 < pq.2)) = Finset.univ.image e :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact he_mem j) he_card.ge).symm
  rw [he_eq, Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : (e j).1 < (e j).2 ∧ (e j).2 < 16 := allPairs16_lt j
  have hpidx := (pairIndex16_spec j).1
  have hne : ((e j).1 == (e j).2) = false := beq_false_of_ne (by omega)
  simp only [HEntryZ, hne, Bool.false_eq_true, ↓reduceIte, e, hpidx]

private theorem dotSparseInt_HGradSparse_eq (r : Fin 11) (v : Nat) (hv : v < 16) (face : List Int) :
    dotSparseInt ((HGradSparse.getD r.val []).getD v []) face =
      ∑ u : Vertex 4, HEntryZ r.val v (v4ToMask u) * face.getD (v4ToMask u) 0 := by
  have hget1 : HGradSparse.getD r.val [] = (List.range 16).map fun v' ↦
      (List.range 16).filterMap fun u ↦ let c := HEntryZ r.val v' u; if c == 0 then none else some (u, c) := by
    simp only [HGradSparse, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show r.val < (List.range 11).length by simp),
      List.getElem_range, Option.map_some, Option.getD_some]
  have hget2 : (HGradSparse.getD r.val []).getD v [] =
      (List.range 16).filterMap fun u ↦ let c := HEntryZ r.val v u; if c == 0 then none else some (u, c) := by
    rw [hget1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show v < (List.range 16).length by simpa using hv),
      List.getElem_range, Option.map_some, Option.getD_some]
  rw [hget2, dotSparseInt]
  have hfold : ∀ (ls : List (Nat × Int)) (init : Int),
      ls.foldl (fun acc (u, c) ↦ acc + c * face.getD u 0) init =
        init + (ls.map fun (u, c) ↦ c * face.getD u 0).sum := by
    intro ls; induction ls with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; rcases x with ⟨u, c⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; ring
  rw [hfold, zero_add]
  have hfm : ∀ ls : List Nat,
      ((ls.filterMap fun u ↦ let c := HEntryZ r.val v u; if c == 0 then none else some (u, c)).map
        fun (u, c) ↦ c * face.getD u 0).sum =
      (ls.map fun u ↦ HEntryZ r.val v u * face.getD u 0).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons u rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hc : HEntryZ r.val v u = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte, zero_mul, zero_add]; exact ih
      · have hne : (HEntryZ r.val v u == 0) = false := by simp [hc]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
  rw [hfm]
  have hrange : ∀ n, ((List.range n).map fun u ↦ HEntryZ r.val v u * face.getD u 0).sum =
      ∑ u ∈ Finset.range n, HEntryZ r.val v u * face.getD u 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hrange]
  refine Finset.sum_bij (fun u _ ↦ maskToV4 u) (fun _ _ ↦ Finset.mem_univ _)
    (fun u1 h1 u2 h2 heq ↦ by
      have := congrArg v4ToMask heq
      rwa [v4ToMask_maskToV4 _ (Finset.mem_range.mp h1),
        v4ToMask_maskToV4 _ (Finset.mem_range.mp h2)] at this)
    (fun u _ ↦ ⟨v4ToMask u, Finset.mem_range.mpr (v4ToMask_lt u), maskToV4_v4ToMask u⟩)
    (fun u hu ↦ by rw [v4ToMask_maskToV4 u (Finset.mem_range.mp hu)])

/-- Symmetrized forcing identity: `defectForcingZ a b pt i` matches the exact symmetrized
`JetBridge.deg3ForcingBilin` on `HBasisPoly a` and `HBasisPoly b`! -/
theorem defectForcingZ_eq_deg3ForcingBilin (pt : List Int) (i : Fin 5) (a b : Fin 11) :
    defectForcingZ a.val b.val pt i.val =
      if a = b then
        deg3ForcingBilin (HBasisPoly a) (HBasisPoly a) (initOfPt pt) i
      else
        deg3ForcingBilin (HBasisPoly a) (HBasisPoly b) (initOfPt pt) i +
          deg3ForcingBilin (HBasisPoly b) (HBasisPoly a) (initOfPt pt) i := by
  -- Show for any upper face `k : Fin 5` and any `a b : Fin 11`:
  -- `up3BilinZ pt k a b = (∑ j ≠ k, low3ForcingBilin (H_b) (H_a) z j) - bilinH (H_a) (linUpper z k) (up2Face (H_b) z k)`!
  have hlows_eq : (computeLowData pt).1.map (fun f ↦ f.getD 15 0) = linLowerTopsZ pt := by
    simp [computeLowData, linLowerTopsZ, List.map_map, Function.comp_def]
  have hup3 : ∀ (k : Fin 5) (r s : Fin 11),
      up3BilinZ pt k.val r.val s.val =
        (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          low3ForcingBilin (HBasisPoly s) (HBasisPoly r) (initOfPt pt) j) -
        bilinH (HBasisPoly r) (linUpper (initOfPt pt) k) (up2Face (HBasisPoly s) (initOfPt pt) k) := by
    intro k r s
    -- Unpack `computeLowData pt`
    have hlow2 : ∀ (j : Fin 5) (t : Fin 11),
        ((computeLowData pt).2.1.getD j.val []).getD t.val 0 = low2 (HBasisPoly t) (initOfPt pt) j := by
      intro j t
      have h1 : (computeLowData pt).2.1.getD j.val [] =
          HBasisSparse.map fun sp ↦ -evalQuadSparse sp (linLowerFaceZ pt j.val) := by
        simp only [computeLowData, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show j.val < (List.range 5).length by simp),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [h1]
      have hlen : t.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact t.isLt
      have hsp_get : HBasisSparse[t.val]'hlen = HBasisSparse.getD t.val [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]
      rw [hsp_get, low2, eval_HBasisPoly_eq t (linLowerFaceZ pt j.val) (linLower (initOfPt pt) j)
        (fun v ↦ (linLowerFaceZ_getD_eq pt j v).symm)]
    have hlow3 : ∀ (j : Fin 5) (r' s' : Fin 11),
        (((computeLowData pt).2.2.getD j.val []).getD r'.val []).getD s'.val 0 =
          low3ForcingBilin (HBasisPoly s') (HBasisPoly r') (initOfPt pt) j := by
      intro j r' s'
      set L1 := ((List.range 5).map (linLowerFaceZ pt)).map fun f ↦
        HBasisSparse.map fun sp ↦ -evalQuadSparse sp f
      set L2 := ((List.range 5).map (linLowerFaceZ pt)).map fun f ↦
        (List.range 11).map fun b' ↦ dotSparseInt ((HGradSparse.getD b' []).getD 15 []) f
      have hzip_len : j.val < (L1.zip L2).length := by
        simp [L1, L2]
      have h1 : (computeLowData pt).2.2.getD j.val [] =
          (HBasisSparse.map fun sp ↦ -evalQuadSparse sp (linLowerFaceZ pt j.val)).map fun l2a ↦
            ((List.range 11).map fun b' ↦
              dotSparseInt ((HGradSparse.getD b' []).getD 15 []) (linLowerFaceZ pt j.val)).map
              fun llb ↦ -(l2a * llb) := by
        change ((L1.zip L2).map fun (l2, ll) ↦
          l2.map fun l2a ↦ ll.map fun llb ↦ -(l2a * llb)).getD j.val [] = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hzip_len,
          Option.map_some, Option.getD_some, List.getElem_zip]
        simp only [L1, L2, List.getElem_map, List.getElem_range]
      rw [h1]
      set rowA := HBasisSparse.map fun sp ↦ -evalQuadSparse sp (linLowerFaceZ pt j.val)
      set rowB := (List.range 11).map fun b' ↦
        dotSparseInt ((HGradSparse.getD b' []).getD 15 []) (linLowerFaceZ pt j.val)
      have hlen1 : r'.val < rowA.length := by
        rw [List.length_map, HBasisSparse, List.length_map]; exact r'.isLt
      have hlen2 : s'.val < rowB.length := by simp [rowB]
      have hstep1 : (rowA.map fun l2a ↦ rowB.map fun llb ↦ -(l2a * llb)).getD r'.val [] =
          rowB.map fun llb ↦ -(rowA[r'.val]'hlen1 * llb) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen1,
          Option.map_some, Option.getD_some]
      have hstep2 : (rowB.map fun llb ↦ -(rowA[r'.val]'hlen1 * llb)).getD s'.val 0 =
          -(rowA[r'.val]'hlen1 * rowB[s'.val]'hlen2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen2,
          Option.map_some, Option.getD_some]
      have hl2_eq : rowA[r'.val]'hlen1 = low2 (HBasisPoly r') (initOfPt pt) j := by
        have hlen_sp : r'.val < HBasisSparse.length := by rw [HBasisSparse, List.length_map]; exact r'.isLt
        have hsp_get : HBasisSparse[r'.val]'hlen_sp = HBasisSparse.getD r'.val [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_sp, Option.getD_some]
        rw [List.getElem_map, hsp_get, low2, eval_HBasisPoly_eq r' (linLowerFaceZ pt j.val)
          (linLower (initOfPt pt) j) (fun v ↦ (linLowerFaceZ_getD_eq pt j v).symm)]
      have hll_eq : rowB[s'.val]'hlen2 =
          dotSparseInt ((HGradSparse.getD s'.val []).getD 15 []) (linLowerFaceZ pt j.val) := by
        simp only [rowB, List.getElem_map, List.getElem_range]
      rw [hstep1, hstep2, hl2_eq, hll_eq,
        dotSparseInt_HGradSparse_eq s' 15 (by decide) (linLowerFaceZ pt j.val)]
      rw [low3ForcingBilin, bilinH_HBasisPoly_eq]
      symm
      rw [Finset.sum_eq_single top4V]
      · rw [Function.update_self, v4ToMask_top4V]
        have hsum : ∑ u : Vertex 4, HEntryZ s'.val 15 (v4ToMask u) * (linLowerFaceZ pt j.val).getD (v4ToMask u) 0 =
            ∑ u : Vertex 4, HEntryZ s'.val 15 (v4ToMask u) * linLower (initOfPt pt) j u :=
          Finset.sum_congr rfl fun u _ ↦ by rw [linLowerFaceZ_getD_eq pt j u]
        rw [hsum]; ring
      · intro v _ hv; rw [Function.update_of_ne hv, Pi.zero_apply, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Relate `upperWeight4Refs k.val` to `(Finset.univ : Finset (Fin 5)).erase k`!
    have hfold_refs : ∀ (f : Nat × Nat → Int),
        (upperWeight4Refs k.val).foldl (fun acc p ↦ acc + f p) 0 =
          ((upperWeight4Refs k.val).map f).sum := by
      intro f
      have : ∀ (ls : List (Nat × Nat)) (init : Int),
          ls.foldl (fun acc p ↦ acc + f p) init = init + (ls.map f).sum := by
        intro ls; induction ls with
        | nil => intro init; simp
        | cons x rest ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
      rw [this, zero_add]
    have hrefs_sum : ∀ (g : Fin 5 → Int),
        ((upperWeight4Refs k.val).map fun (_, j) ↦ g ⟨j % 5, Nat.mod_lt _ (by decide)⟩).sum =
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, g j := by
      intro g
      fin_cases k <;>
        simp [upperWeight4Refs, Fin.sum_univ_five, Finset.sum_erase_eq_sub, Finset.mem_univ] <;>
        ring
    have hrefs_lt : ∀ p ∈ upperWeight4Refs k.val, p.2 < 5 :=
      fun p hp ↦ (upperWeight4Refs_spec k p hp).2.1
    -- Unfold `up3BilinZ` and evaluate the two sums!
    unfold up3BilinZ
    dsimp only
    rw [hlows_eq]
    unfold computeUp3Bilin
    have hget_r : r.val < (List.range 11).length := by simp
    have hget_s : s.val < (List.range 11).length := by simp
    have hout_r : ∀ (f : Nat → List Int), ((List.range 11).map f).getD r.val [] = f r.val := fun f ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hget_r,
        List.getElem_range, Option.map_some, Option.getD_some]
    have hout_s : ∀ (f : Nat → Int), ((List.range 11).map f).getD s.val 0 = f s.val := fun f ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hget_s,
        List.getElem_range, Option.map_some, Option.getD_some]
    dsimp only
    rw [hout_r, hout_s]
    congr 1
    · -- First term: ∑ (_, j) ∈ upperWeight4Refs k, low3Bilin[j][r][s]
      rw [hfold_refs]
      have hmap : ((upperWeight4Refs k.val).map fun x ↦
          (((computeLowData pt).2.2.getD x.2 []).getD r.val []).getD s.val 0) =
          (upperWeight4Refs k.val).map fun (_, j) ↦
            low3ForcingBilin (HBasisPoly s) (HBasisPoly r) (initOfPt pt) ⟨j % 5, Nat.mod_lt _ (by decide)⟩ := by
        refine List.map_congr_left fun p hp ↦ ?_
        have hp5 := hrefs_lt p hp
        exact (hlow3 ⟨p.2, hp5⟩ r s).trans (congrArg _ (Fin.ext (Nat.mod_eq_of_lt hp5).symm))
      rw [hmap, hrefs_sum]
    · -- Second term: sum over the 5 slots equals `bilinH (H_r) (linUpper z k) (up2Face H_s z k)`!
      rw [bilinH_HBasisPoly_eq]
      -- Compute `up2Face (HBasisPoly s) (initOfPt pt) k v` on all 16 vertices!
      have htop2_eq :
          ((upperWeight4Refs k.val).foldl (fun acc x ↦ acc + ((computeLowData pt).2.1.getD x.2 []).getD s.val 0) 0 -
            evalQuadSparse (HBasisSparse.getD s.val []) (linUpperFaceZ pt (linLowerTopsZ pt) k.val)) =
          up2Face (HBasisPoly s) (initOfPt pt) k top4V := by
        rw [hfold_refs, up2Face, Function.update_self,
          ← eval_HBasisPoly_eq s (linUpperFaceZ pt (linLowerTopsZ pt) k.val)
            (linUpper (initOfPt pt) k) (fun v ↦ (linUpperFaceZ_getD_eq pt k v).symm)]
        congr 1
        have hmap : ((upperWeight4Refs k.val).map fun x ↦
            ((computeLowData pt).2.1.getD x.2 []).getD s.val 0) =
            (upperWeight4Refs k.val).map fun (_, j) ↦
              low2 (HBasisPoly s) (initOfPt pt) ⟨j % 5, Nat.mod_lt _ (by decide)⟩ := by
          refine List.map_congr_left fun p hp ↦ ?_
          have hp5 := hrefs_lt p hp
          exact (hlow2 ⟨p.2, hp5⟩ s).trans (congrArg _ (Fin.ext (Nat.mod_eq_of_lt hp5).symm))
        rw [hmap, hrefs_sum]
        -- Show `-∑ v ∈ univ.erase top4V, g4 v * ext2 H_s z (insertNth k true v) = ∑ j ≠ k, low2 H_s z j`
        have hex : ∀ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * ext2 (HBasisPoly s) (initOfPt pt) (Fin.insertNth k true v) =
            if weight v = 3 then -low2 (HBasisPoly s) (initOfPt pt) (missCoord (Fin.insertNth k true v)) else 0 := by
          intro v _
          by_cases hw : weight v = 3
          · have hw4 : weight (Fin.insertNth k true v) = 4 := by rw [weight_insertNth_true, hw]
            have hgv : g4 (R := ℤ) v = -1 := by norm_num [g4, altSign, hw]
            simp [ext2, hw, hw4, hgv]
          · have hw4 : weight (Fin.insertNth k true v) ≠ 4 := by rw [weight_insertNth_true]; omega
            simp [ext2, hw, hw4]
        rw [Finset.sum_congr rfl hex, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
        -- Biject `univ.erase k` with `(univ.erase top4V).filter (weight = 3)` via `upperPos k`!
        have hup_ne : ∀ (k' j' : Fin 5), j' ≠ k' → upperPos k' j' ≠ top4V := by decide
        have hup_inj : ∀ (k' j1' j2' : Fin 5), j1' ≠ k' → j2' ≠ k' →
            upperPos k' j1' = upperPos k' j2' → j1' = j2' := by decide
        have hup_mk : ∀ (k' : Fin 5) (v' : Vertex 4), weight v' = 3 →
            missCoord (Fin.insertNth k' true v') ≠ k' := by decide
        have hup_inv : ∀ (k' : Fin 5) (v' : Vertex 4), weight v' = 3 →
            upperPos k' (missCoord (Fin.insertNth k' true v')) = v' := by decide
        have hup_mc : ∀ (k' j' : Fin 5), j' ≠ k' →
            missCoord (Fin.insertNth k' true (upperPos k' j')) = j' := by decide
        refine Finset.sum_bij (fun j _ ↦ upperPos k j) ?_ ?_ ?_ ?_
        · intro j hj
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hup_ne k j hjk, Finset.mem_univ _⟩, weight_upperPos hjk⟩
        · intro j1 hj1 j2 hj2 heq
          exact hup_inj k j1 j2 (Finset.mem_erase.mp hj1).1 (Finset.mem_erase.mp hj2).1 heq
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          exact ⟨missCoord (Fin.insertNth k true v), Finset.mem_erase.mpr ⟨hup_mk k v hv', Finset.mem_univ _⟩,
            hup_inv k v hv'⟩
        · intro j hj
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [hup_mc k j hjk]
      -- Now expand the 5-element foldl on the LHS and match with the 5 nonzero terms on the RHS!
      have hgrad_eq : ∀ v : Nat, v < 16 →
          dotSparseInt ((HGradSparse.getD r.val []).getD v []) (linUpperFaceZ pt (linLowerTopsZ pt) k.val) =
          ∑ u : Vertex 4, HEntryZ r.val v (v4ToMask u) * linUpper (initOfPt pt) k u := by
        intro v hv
        rw [dotSparseInt_HGradSparse_eq r v hv]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [linUpperFaceZ_getD_eq pt k u]
      have hslot_val : ∀ (v j : Nat), (v, j) ∈ upperWeight4Refs k.val →
          ((computeLowData pt).2.1.getD j []).getD s.val 0 =
            up2Face (HBasisPoly s) (initOfPt pt) k (maskToV4 v) := by
        intro v j hp
        have hsp := upperWeight4Refs_spec k (v, j) hp
        have hlt15 : v < 15 := hsp.1
        have hlt5 : j < 5 := hsp.2.1
        have hne_top : maskToV4 v ≠ top4V := fun h ↦ by
          have := congrArg v4ToMask h
          rw [v4ToMask_maskToV4 v (by omega), v4ToMask_top4V] at this; omega
        rw [up2Face, Function.update_of_ne hne_top]
        have hinfo : ∀ (k' : Fin 5) (p : Nat × Nat), p ∈ upperWeight4Refs k'.val →
            weight (Fin.insertNth k' true (maskToV4 p.1)) = 4 ∧
            (missCoord (Fin.insertNth k' true (maskToV4 p.1))).val = p.2 := by decide
        have hi := hinfo k (v, j) hp
        rw [ext2, ite_eq_left hi.1]
        have hmiss_eq : missCoord (Fin.insertNth k true (maskToV4 v)) = ⟨j, hlt5⟩ := Fin.ext hi.2
        rw [hmiss_eq]
        exact hlow2 ⟨j, hlt5⟩ s
      have hzero_other : ∀ v : Vertex 4,
          v ≠ top4V → v4ToMask v ≠ 14 → v4ToMask v ≠ 13 → v4ToMask v ≠ 11 → v4ToMask v ≠ 7 →
          up2Face (HBasisPoly s) (initOfPt pt) k v = 0 := by
        have hwne_all : ∀ (k' : Fin 5) (v' : Vertex 4),
            v' ≠ top4V → v4ToMask v' ≠ 14 → v4ToMask v' ≠ 13 → v4ToMask v' ≠ 11 → v4ToMask v' ≠ 7 →
            weight (Fin.insertNth k' true v') ≠ 4 := by decide
        intro v htop h14 h13 h11 h7
        rw [up2Face, Function.update_of_ne htop, ext2,
          ite_eq_right (hwne_all k v htop h14 h13 h11 h7)]
      -- Simplify the 5-term foldl directly!
      have htop_get : ((List.range 11).map fun b ↦
          ((upperWeight4Refs k.val).foldl (fun acc x ↦ acc + ((computeLowData pt).2.1.getD x.2 []).getD b 0) 0) -
          evalQuadSparse (HBasisSparse.getD b []) (linUpperFaceZ pt (linLowerTopsZ pt) k.val)).getD s.val 0 =
          up2Face (HBasisPoly s) (initOfPt pt) k top4V := by
        rw [hout_s]
        exact htop2_eq
      have h5sum : ∑ v : Vertex 4,
          (∑ u : Vertex 4, HEntryZ r.val (v4ToMask v) (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k v =
          (∑ u : Vertex 4, HEntryZ r.val 14 (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k (maskToV4 14) +
          (∑ u : Vertex 4, HEntryZ r.val 13 (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k (maskToV4 13) +
          (∑ u : Vertex 4, HEntryZ r.val 11 (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k (maskToV4 11) +
          (∑ u : Vertex 4, HEntryZ r.val 7 (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k (maskToV4 7) +
          (∑ u : Vertex 4, HEntryZ r.val 15 (v4ToMask u) * linUpper (initOfPt pt) k u) *
            up2Face (HBasisPoly s) (initOfPt pt) k top4V := by
        let S5 : Finset (Vertex 4) := {maskToV4 14, maskToV4 13, maskToV4 11, maskToV4 7, top4V}
        rw [← Finset.sum_subset (Finset.subset_univ S5)]
        · have hdisj : maskToV4 14 ≠ maskToV4 13 ∧ maskToV4 14 ≠ maskToV4 11 ∧ maskToV4 14 ≠ maskToV4 7 ∧
              maskToV4 14 ≠ top4V ∧ maskToV4 13 ≠ maskToV4 11 ∧ maskToV4 13 ≠ maskToV4 7 ∧
              maskToV4 13 ≠ top4V ∧ maskToV4 11 ≠ maskToV4 7 ∧ maskToV4 11 ≠ top4V ∧
              maskToV4 7 ≠ top4V := by decide
          simp only [S5, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, not_or, hdisj, not_false_eq_true, and_self,
            v4ToMask_maskToV4 14 (by decide), v4ToMask_maskToV4 13 (by decide),
            v4ToMask_maskToV4 11 (by decide), v4ToMask_maskToV4 7 (by decide), v4ToMask_top4V]
          ring
        · intro v _ hv
          simp only [S5, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          have h14 : v4ToMask v ≠ 14 := fun h ↦ hv.1 (by rw [← maskToV4_v4ToMask v, h])
          have h13 : v4ToMask v ≠ 13 := fun h ↦ hv.2.1 (by rw [← maskToV4_v4ToMask v, h])
          have h11 : v4ToMask v ≠ 11 := fun h ↦ hv.2.2.1 (by rw [← maskToV4_v4ToMask v, h])
          have h7  : v4ToMask v ≠ 7  := fun h ↦ hv.2.2.2.1 (by rw [← maskToV4_v4ToMask v, h])
          rw [hzero_other v hv.2.2.2.2 h14 h13 h11 h7, mul_zero]
      rw [h5sum]
      set top2 : List Int := (List.range 11).map fun b ↦
        ((upperWeight4Refs k.val).foldl (fun acc x ↦ acc + ((computeLowData pt).2.1.getD x.2 []).getD b 0) 0) -
        evalQuadSparse (HBasisSparse.getD b []) (linUpperFaceZ pt (linLowerTopsZ pt) k.val)
      have htop_get' : top2.getD s.val 0 = up2Face (HBasisPoly s) (initOfPt pt) k top4V := htop_get
      simp only [upperWeight4Refs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, zero_add]
      rw [hgrad_eq 14 (by decide), hgrad_eq 13 (by decide), hgrad_eq 11 (by decide),
        hgrad_eq 7 (by decide), hgrad_eq 15 (by decide), htop_get',
        hslot_val 14 _ (by simp [upperWeight4Refs]),
        hslot_val 13 _ (by simp [upperWeight4Refs]),
        hslot_val 11 _ (by simp [upperWeight4Refs]),
        hslot_val 7 _ (by simp [upperWeight4Refs])]
  -- Now finish `defectForcingZ` by comparing symmetric sums!
  have hup3F : ∀ (k : Fin 5) (r s : Fin 11),
      up3ForcingBilin (HBasisPoly r) (HBasisPoly s) (initOfPt pt) k =
        (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          low3ForcingBilin (HBasisPoly r) (HBasisPoly s) (initOfPt pt) j) -
        bilinH (HBasisPoly r) (linUpper (initOfPt pt) k) (up2Face (HBasisPoly s) (initOfPt pt) k) := by
    intro k r s
    unfold up3ForcingBilin
    simp only [neg_one_mul, Finset.sum_neg_distrib, neg_neg]
  unfold defectForcingZ deg3ForcingBilin
  have hup3_0 : ∀ r s : Fin 11, up3BilinZ pt 0 r.val s.val =
      (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0,
        low3ForcingBilin (HBasisPoly s) (HBasisPoly r) (initOfPt pt) j) -
      bilinH (HBasisPoly r) (linUpper (initOfPt pt) 0) (up2Face (HBasisPoly s) (initOfPt pt) 0) :=
    hup3 0
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte, hup3 i a a, hup3_0 a a, hup3F i a a, hup3F 0 a a]
  · have hne : (a.val == b.val) = false := by simp; exact fun h ↦ hab (Fin.ext h)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hab,
      hup3 i a b, hup3 i b a, hup3_0 a b, hup3_0 b a,
      hup3F i a b, hup3F i b a, hup3F 0 a b, hup3F 0 b a]
    ring

/-! ## Bridge for Degree 4–8 `C₂ × C₂` symmetrized blocks and `F0_deg4` -/

/-- Build the `C₂ × C₂`-symmetrized harmonic vector in `V d K` from a basis list of vertex-mask pairs. -/
noncomputable def symBasisVec {K : Type*} [CommRing K] (d : ℕ) (negR negA : Bool)
    (ps : List (Nat × Nat)) : V d K :=
  let v0 : V d K := ofMvPoly d (pairProdPoly (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)))
  let sr : K := (signInt negR : K)
  let sa : K := (signInt negA : K)
  v0 + sr • actRev4 d v0 + sa • actAnti4 d v0 + (sr * sa) • actRev4 d (actAnti4 d v0)

theorem actRev4_symBasisVec {K : Type*} [CommRing K] (d : ℕ) (negR negA : Bool)
    (ps : List (Nat × Nat)) :
    actRev4 d (symBasisVec (K := K) d negR negA ps) =
      (signInt negR : K) • symBasisVec d negR negA ps := by
  unfold symBasisVec
  simp only [map_add, map_smul, actRev4_actRev4]
  cases negR <;> cases negA <;> simp [signInt] <;> abel

theorem actAnti4_symBasisVec {K : Type*} [CommRing K] (d : ℕ) (negR negA : Bool)
    (ps : List (Nat × Nat)) :
    actAnti4 d (symBasisVec (K := K) d negR negA ps) =
      (signInt negA : K) • symBasisVec d negR negA ps := by
  unfold symBasisVec
  simp only [map_add, map_smul, ← actRev4_actAnti4, actAnti4_actAnti4]
  cases negR <;> cases negA <;> simp [signInt] <;> abel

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

theorem symBasisVec_mem_ker_delta {K : Type*} [CommRing K] {d : ℕ} (negR negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16) :
    symBasisVec (K := K) (d + 1) negR negA ps ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hflat_len : (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * (d + 1) := by
    have : ∀ ls : List (Nat × Nat), (ls.flatMap fun p ↦ [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons p rest ih => simp [ih]; omega
    rw [this, hlen]
  have hnodup_nat : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup :=
    nodup_of_eraseDups_length _ (by rw [hnodup, hflat_len])
  have hnodup_v4 : ((ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]).Nodup := by
    have heq : ∀ ls : List (Nat × Nat),
        ((ls.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]) =
        (ls.flatMap fun p ↦ [p.1, p.2]).map maskToV4 := fun ls ↦ by
      induction ls with
      | nil => simp
      | cons p rest ih => simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]
    rw [heq]
    refine List.Nodup.map_on ?_ hnodup_nat
    intro x hx y hy hxy
    have hx16 : x < 16 := by
      rw [List.mem_flatMap] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · exact (hlt p hp).1
      · exact (hlt p hp).2
    have hy16 : y < 16 := by
      rw [List.mem_flatMap] at hy
      obtain ⟨p, hp, hyp⟩ := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hyp
      rcases hyp with rfl | rfl
      · exact (hlt p hp).1
      · exact (hlt p hp).2
    have := congrArg v4ToMask hxy
    rwa [v4ToMask_maskToV4 x hx16, v4ToMask_maskToV4 y hy16] at this
  have hv0 : ofMvPoly (d + 1) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) ∈
      LinearMap.ker (deltaStep d (R := K)) :=
    ofMvPoly_pairProdPoly_mem_ker_deltaStep _ (by simp [hlen]) hnodup_v4
  rw [LinearMap.mem_ker] at hv0 ⊢
  unfold symBasisVec
  simp only [map_add, map_smul, deltaStep_actRev4, deltaStep_actAnti4, hv0, map_zero, smul_zero, add_zero]

theorem eval_pairProdPoly_eq {K : Type*} [CommRing K] (ps : List (Nat × Nat))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16) (face : List Int) (f : Vertex 4 → K)
    (hf : ∀ v, f v = (face.getD (v4ToMask v) 0 : K)) :
    eval f (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
      (evalPairsZ ps face : K) := by
  unfold pairProdPoly evalPairsZ
  rw [List.map_map, map_list_prod, Int.cast_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have h1 := (hlt p hp).1
  have h2 := (hlt p hp).2
  simp only [Function.comp_def, map_sub, eval_X, hf,
    v4ToMask_maskToV4 p.1 h1, v4ToMask_maskToV4 p.2 h2]
  push_cast; rfl

theorem defectEval_symBasisVec_eq {K : Type*} [CommRing K] {d : ℕ} (negR negA : Bool)
    (ps : List (Nat × Nat))
    (hlen : ps.length = d + 1)
    (hnodup : (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * (d + 1))
    (hlt : ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16)
    (pt : List Int) (i : Fin 5) :
    defectEval (toMvPoly (d + 1) (symBasisVec (K := K) (d + 1) negR negA ps)) (initOfPtK K pt) i =
      (defectSymPairsZ (signInt negR) (signInt negA) ps pt i.val : K) := by
  -- First show `toMvPoly (d+1) v0 = pairProdPoly ...`
  have hflat_len : (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * (d + 1) := by
    have : ∀ ls : List (Nat × Nat), (ls.flatMap fun p ↦ [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons p rest ih => simp [ih]; omega
    rw [this, hlen]
  have hnodup_nat : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup :=
    nodup_of_eraseDups_length _ (by rw [hnodup, hflat_len])
  have hnodup_v4 : ((ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]).Nodup := by
    have heq : ∀ ls : List (Nat × Nat),
        ((ls.map fun p ↦ (maskToV4 p.1, maskToV4 p.2)).flatMap fun p ↦ [p.1, p.2]) =
        (ls.flatMap fun p ↦ [p.1, p.2]).map maskToV4 := fun ls ↦ by
      induction ls with
      | nil => simp
      | cons p rest ih => simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]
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
  -- Helper: evaluate `toMvPoly (d+1) (symBasisVec ...)` on any face `f` matching `face : List Int`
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
    have h0 := eval_pairProdPoly_eq ps hlt face f hf
    have hR : eval (f ∘ rev4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b)) face : K) := by
      rw [← eval_pairProdPoly_eq (ps.map fun (a, b) ↦ (revMask4 a, revMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨revMask4_lt _ (hlt q hq).1, revMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly
      simp only [List.map_map, map_list_prod]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      simp only [Function.comp_def, map_sub, eval_X, maskToV4_revMask4 _ (hlt p hp).1,
        maskToV4_revMask4 _ (hlt p hp).2]
    have hA : eval (f ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b)) face : K) := by
      rw [← eval_pairProdPoly_eq (ps.map fun (a, b) ↦ (antiMask4 a, antiMask4 b))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨antiMask4_lt _ (hlt q hq).1, antiMask4_lt _ (hlt q hq).2⟩) face f hf]
      unfold pairProdPoly
      simp only [List.map_map, map_list_prod]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      simp only [Function.comp_def, map_sub, eval_X, maskToV4_antiMask4 _ (hlt p hp).1,
        maskToV4_antiMask4 _ (hlt p hp).2]
    have hRA : eval (f ∘ rev4 ∘ anti4) (pairProdPoly (R := K) (ps.map fun p ↦ (maskToV4 p.1, maskToV4 p.2))) =
        (evalPairsZ (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b))) face : K) := by
      rw [← eval_pairProdPoly_eq (ps.map fun (a, b) ↦ (revMask4 (antiMask4 a), revMask4 (antiMask4 b)))
        (fun p hp ↦ by
          rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨revMask4_lt _ (antiMask4_lt _ (hlt q hq).1), revMask4_lt _ (antiMask4_lt _ (hlt q hq).2)⟩) face f hf]
      unfold pairProdPoly
      simp only [List.map_map, map_list_prod]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      simp only [Function.comp_def, map_sub, eval_X,
        maskToV4_revMask4 _ (antiMask4_lt _ (hlt p hp).1),
        maskToV4_revMask4 _ (antiMask4_lt _ (hlt p hp).2),
        maskToV4_antiMask4 _ (hlt p hp).1, maskToV4_antiMask4 _ (hlt p hp).2]
    have hcomp : ((f ∘ ⇑rev4) ∘ ⇑anti4) = f ∘ ⇑rev4 ∘ ⇑anti4 := rfl
    rw [h0, hR, hA, hcomp, hRA]
    push_cast; ring
  unfold defectEval defectSymPairsZ
  rw [heval_face _ _ (linLower_initOfPtK K pt i),
    heval_face _ _ (linLower_initOfPtK K pt 0),
    heval_face _ _ (linUpper_initOfPtK K pt i),
    heval_face _ _ (linUpper_initOfPtK K pt 0)]
  push_cast; rfl

theorem defectEval_F0_deg4_eq {K : Type*} [CommRing K] (pt : List Int) (i : Fin 5) :
    defectEval (toMvPoly 4 (F0_deg4 (R := K))) (initOfPtK K pt) i =
      (defectF0Z pt i.val : K) := by
  have heval_face : ∀ (face : List Int) (f : Vertex 4 → K),
      (∀ v, f v = (face.getD (v4ToMask v) 0 : K)) →
      eval f (toMvPoly 4 (F0_deg4 (R := K))) = (evalF0FaceZ face : K) := by
    intro face f hf
    unfold toMvPoly F0_deg4 evalF0FaceZ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, eval_C, map_prod, eval_X]
    push_cast
    -- Biject `SqSet 4` with `(Finset.range 16).powersetCard 4` via `image v4ToMask`
    refine Finset.sum_bij (fun S _ ↦ S.1.image v4ToMask) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powersetCard]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (v4ToMask_lt v)
      · rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          rw [← maskToV4_v4ToMask a, ← maskToV4_v4ToMask b, h]), S.2]
    · intro S1 _ S2 _ heq
      apply Subtype.ext; ext v
      have := congrArg (v4ToMask v ∈ ·) heq
      simp only [Finset.mem_image] at this
      constructor
      · intro hv
        obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩
        rwa [show v = u by rw [← maskToV4_v4ToMask v, ← maskToV4_v4ToMask u, huv]]
      · intro hv
        obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩
        rwa [show v = u by rw [← maskToV4_v4ToMask v, ← maskToV4_v4ToMask u, huv]]
    · intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hcard' : (T.image maskToV4).card = 4 := by
        rw [Finset.card_image_of_injOn, hcard]
        intro a ha b hb hab
        have := congrArg v4ToMask hab
        rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha)),
          v4ToMask_maskToV4 b (Finset.mem_range.mp (hsub hb))] at this
      refine ⟨⟨T.image maskToV4, hcard'⟩, Finset.mem_univ _, ?_⟩
      ext m
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩
        rwa [v4ToMask_maskToV4 a (Finset.mem_range.mp (hsub ha))]
      · intro hm
        exact ⟨maskToV4 m, ⟨m, hm, rfl⟩, v4ToMask_maskToV4 m (Finset.mem_range.mp (hsub hm))⟩
    · intro S _
      have hinj : Function.Injective v4ToMask := fun a b h ↦ by
        rw [← maskToV4_v4ToMask a, ← maskToV4_v4ToMask b, h]
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h),
        Finset.sum_image (fun a _ b _ h ↦ hinj h),
        Finset.prod_image (fun a _ b _ h ↦ hinj h)]
      have hg : ∀ v : Vertex 4, (g4MaskZ (v4ToMask v) : K) = g4 v := fun v ↦ by
        rw [g4MaskZ_eq_g4Z _ (v4ToMask_lt v), maskToV4_v4ToMask v]
        simp [g4Z, g4, altSign]
      simp_rw [hg, hf]
  unfold defectEval defectF0Z
  rw [heval_face _ _ (linLower_initOfPtK K pt i),
    heval_face _ _ (linLower_initOfPtK K pt 0),
    heval_face _ _ (linUpper_initOfPtK K pt i),
    heval_face _ _ (linUpper_initOfPtK K pt 0)]
  push_cast; rfl

end IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
