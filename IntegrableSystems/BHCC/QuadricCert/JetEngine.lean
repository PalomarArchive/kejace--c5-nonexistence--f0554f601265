module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.PolynomialJetTower

/-!
# Exact second-, third-, and fourth-jet extraction engine for normalized O1 quadrics

Derives all necessary constant-root jet identities directly from `Consistent5 (polyFn (quadPoly r h))`
via the kernel-checked `exists_jet_tower` bridge (`PolynomialJetTower.lean`), and provides computable
pure-kernel symbolic evaluators:
* `secondJetRow (face : Fin 5) (a b : Fin 26) : LinRow` (exact `e_a * e_b` second-jet linear row in `h`
  over `ℤ[r₀,r₁,r₂,r₃]`), with master soundness `linEval_secondJetRow_eq_zero`;
* `evalΔ3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly`
  (exact third-jet discrepancy along any integer initial tangent `e`), with `thirdJetMonom`
  extracting any cubic monomial `e_a e_b e_c` (`e_a^3`, `2 e_a e_b^2`, or `e_a e_b e_c`);
* `evalΔ4ZeroSym (hSym : Fin 120 → FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly`
  (exact fourth-jet discrepancy at the all-zero Segre point `r = 0`), with `fourthJetZeroSq2`
  extracting `2 e_a^2 e_b e_c`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert

open Cube MvPolynomial Function PolynomialJetTower ConstantGradient
  CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Canonical 5-cube bit indexing matching Python `first_order.py` / `jet_operator.py` -/

/-- Bit-indexed vertex of the 5-cube (`vtx5 n i = n.val.testBit i`). -/
def vtx5 (n : Fin 32) : Vertex 5 := OppositeVertex4.vertex (n := 5) n.val

/-- Inverse bit-encoding of a 5-cube vertex into `Fin 32`. -/
def vtx5Bit (v : Vertex 5) : Fin 32 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
    (if v 3 then 8 else 0) + (if v 4 then 16 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide⟩

theorem vtx5Bit_vtx5 (n : Fin 32) : vtx5Bit (vtx5 n) = n := by
  revert n; decide

theorem vtx5_vtx5Bit (v : Vertex 5) : vtx5 (vtx5Bit v) = v := by
  funext i
  have hv : v = ![v 0, v 1, v 2, v 3, v 4] := by funext j; fin_cases j <;> rfl
  rw [hv]
  generalize v 0 = b0, v 1 = b1, v 2 = b2, v 3 = b3, v 4 = b4
  revert b0 b1 b2 b3 b4 i; decide

/-- Insert bit `b` at position `i : Fin 5` into a 4-bit integer `v : Fin 16`. -/
def insertBit (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  vtx5Bit (Fin.insertNth i b (vtx v))

theorem vtx5_insertBit (v : Fin 16) (i : Fin 5) (b : Bool) :
    vtx5 (insertBit v i b) = Fin.insertNth i b (vtx v) :=
  vtx5_vtx5Bit _

/-- Bit-index of the weight-4 vertex `31 ^ (1 << j)` missing coordinate `j : Fin 5`. -/
def w4Bit (j : Fin 5) : Fin 32 := insertBit 15 j false

theorem vtx5_w4Bit (j : Fin 5) : vtx5 (w4Bit j) = Fin.insertNth j false top4V := by
  rw [w4Bit, vtx5_insertBit, vtx_top]

/-- Ordered list of the 26 initial 5-cube bit-indices (weight < 4), matching Python. -/
def initList : List (Fin 32) :=
  (List.finRange 32).filter fun w ↦ decide (weight (vtx5 w) < 4)

theorem initList_length : initList.length = 26 := by decide +kernel

/-- Bit-index of the `a`-th initial vertex (`a : Fin 26`). -/
def initBit (a : Fin 26) : Fin 32 := initList.getD a.val 0

theorem initBit_weight_lt (a : Fin 26) : weight (vtx5 (initBit a)) < 4 := by
  have h : ∀ a : Fin 26, weight (vtx5 (initBit a)) < 4 := by decide +kernel
  exact h a

/-- Canonical `InitialVertex 4` for `a : Fin 26`. -/
def initVtx (a : Fin 26) : InitialVertex 4 :=
  ⟨vtx5 (initBit a), initBit_weight_lt a⟩

/-- Look up the `Fin 26` index of a 5-cube bit-index `w : Fin 32` (returns `none` if weight ≥ 4). -/
def initIdxOpt (w : Fin 32) : Option (Fin 26) :=
  (List.finRange 26).find? fun a ↦ decide (initBit a = w)

theorem initIdxOpt_initBit (a : Fin 26) : initIdxOpt (initBit a) = some a := by
  have h : ∀ a : Fin 26, initIdxOpt (initBit a) = some a := by decide +kernel
  exact h a

theorem initIdxOpt_some_iff (w : Fin 32) (a : Fin 26) :
    initIdxOpt w = some a ↔ initBit a = w := by
  have h : ∀ (w : Fin 32) (a : Fin 26), initIdxOpt w = some a ↔ initBit a = w := by decide +kernel
  exact h w a

theorem initIdxOpt_none_iff (w : Fin 32) :
    initIdxOpt w = none ↔ 4 ≤ weight (vtx5 w) := by
  have h : ∀ w : Fin 32, initIdxOpt w = none ↔ 4 ≤ weight (vtx5 w) := by decide +kernel
  exact h w

theorem insertBit_false_lt_top (v : Fin 16) (hv : v ≠ 15) (j : Fin 5) :
    weight (vtx5 (insertBit v j false)) < 4 := by
  have h : ∀ (v : Fin 16), v ≠ 15 → ∀ j : Fin 5, weight (vtx5 (insertBit v j false)) < 4 := by
    decide +kernel
  exact h v hv j

theorem insertBit_true_top (i : Fin 5) : insertBit 15 i true = 31 := by
  revert i; decide

theorem insertBit_true_ne_top (v : Fin 16) (hv : v ≠ 15) (i : Fin 5) :
    insertBit v i true ≠ 31 := by
  have h : ∀ (v : Fin 16), v ≠ 15 → ∀ i : Fin 5, insertBit v i true ≠ 31 := by decide +kernel
  exact h v hv i

/-- Missing coordinate of a weight-4 bit-index `w : Fin 32`. -/
def missBit (w : Fin 32) : Fin 5 := missCoord (vtx5 w)

theorem w4Bit_missBit_of_none (w : Fin 32) (hw : w ≠ 31) (hn : initIdxOpt w = none) :
    w4Bit (missBit w) = w := by
  have h : ∀ w : Fin 32, w ≠ 31 → initIdxOpt w = none → w4Bit (missBit w) = w := by decide +kernel
  exact h w hw hn

theorem initBit_injective : Function.Injective initBit := by
  have h : ∀ a b : Fin 26, initBit a = initBit b → a = b := by decide +kernel
  exact h

/-- Convert `e : Fin 26 → K` to `InitialData 4 K`. -/
def toInitialData {K : Type*} [Zero K] (e : Fin 26 → K) (v : InitialVertex 4) : K :=
  match initIdxOpt (vtx5Bit v.val) with
  | some a => e a
  | none => 0

theorem toInitialData_initVtx {K : Type*} [Zero K] (e : Fin 26 → K) (a : Fin 26) :
    toInitialData e (initVtx a) = e a := by
  simp [toInitialData, initVtx, vtx5Bit_vtx5, initIdxOpt_initBit]

/-! ## 2. Exact power-series jet recurrence for `quadPoly r h` -/

section JetDefs

variable {K : Type*} [CommRing K]

/-- First-order lower solve `L1`. -/
def L1 (r : Fin 4 → K) (e : Fin 26 → K) (j : Fin 5) : K :=
  -∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
    segreGrad r v * match initIdxOpt (insertBit v j false) with
      | some a => e a
      | none => 0

/-- First-order value at any 5-cube vertex `w : Fin 32` (given `t1` at vertex 31). -/
def z1Val (r : Fin 4 → K) (e : Fin 26 → K) (t1 : K) (w : Fin 32) : K :=
  match initIdxOpt w with
  | some a => e a
  | none => if w = 31 then t1 else L1 r e (missBit w)

/-- First-order upper solve `T1` on face `i : Fin 5`. -/
def T1 (r : Fin 4 → K) (e : Fin 26 → K) (i : Fin 5) : K :=
  -∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
    segreGrad r v * z1Val r e 0 (insertBit v i true)

/-- Second-order lower solve `B2` on face `j : Fin 5`. -/
def B2 (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (j : Fin 5) : K :=
  -∑ k : Fin 120, h k *
    z1Val r e 0 (insertBit (pairOf k).1 j false) *
    z1Val r e 0 (insertBit (pairOf k).2 j false)

/-- Second-order value at any 5-cube vertex `w : Fin 32` (given `t2` at vertex 31). -/
def z2Val (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (t2 : K) (w : Fin 32) : K :=
  match initIdxOpt w with
  | some _ => 0
  | none => if w = 31 then t2 else B2 r h e (missBit w)

/-- Second-order upper solve `Q2` on face `i : Fin 5` (using `T1 r e 0` at vertex 31). -/
def Q2 (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (i : Fin 5) : K :=
  -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * z2Val r h e 0 (insertBit v i true)) -
    ∑ k : Fin 120, h k *
      z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
      z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)

/-- Third-order lower solve `B3` on face `j : Fin 5`. -/
def B3 (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (j : Fin 5) : K :=
  -∑ k : Fin 120, h k *
    (z1Val r e 0 (insertBit (pairOf k).1 j false) * z2Val r h e 0 (insertBit (pairOf k).2 j false) +
     z2Val r h e 0 (insertBit (pairOf k).1 j false) * z1Val r e 0 (insertBit (pairOf k).2 j false))

/-- Third-order value at any 5-cube vertex `w : Fin 32` (given `t3` at vertex 31). -/
def z3Val (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (t3 : K) (w : Fin 32) : K :=
  match initIdxOpt w with
  | some _ => 0
  | none => if w = 31 then t3 else B3 r h e (missBit w)

/-- Third-order upper solve `Q3` on face `i : Fin 5` (using `T1 r e 0` and `Q2 r h e 0` at 31). -/
def Q3 (r : Fin 4 → K) (h : Fin 120 → K) (e : Fin 26 → K) (i : Fin 5) : K :=
  -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * z3Val r h e 0 (insertBit v i true)) -
    ∑ k : Fin 120, h k *
      (z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
       z2Val r h e (Q2 r h e 0) (insertBit (pairOf k).2 i true) +
       z2Val r h e (Q2 r h e 0) (insertBit (pairOf k).1 i true) *
       z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true))

/-- Fourth-order upper solve `Q4` on face `i : Fin 5` at `r = 0`. -/
def Q4Zero (h : Fin 120 → K) (e : Fin 26 → K) (i : Fin 5) : K :=
  let r0 : Fin 4 → K := fun _ ↦ 0;
  -(∑ k : Fin 120, h k *
    (z1Val r0 e 0 (insertBit (pairOf k).1 i true) *
     z3Val r0 h e (Q3 r0 h e 0) (insertBit (pairOf k).2 i true) +
     z2Val r0 h e (Q2 r0 h e 0) (insertBit (pairOf k).1 i true) *
     z2Val r0 h e (Q2 r0 h e 0) (insertBit (pairOf k).2 i true) +
     z3Val r0 h e (Q3 r0 h e 0) (insertBit (pairOf k).1 i true) *
     z1Val r0 e 0 (insertBit (pairOf k).2 i true)))

end JetDefs

section JetRecurrence

variable {K : Type*} [Field K]

/-- On `quadPoly r h`, the `faceJetForcing` at order `N > 0` is explicitly the quadratic
convolution of strict lower-order coefficients. -/
theorem faceJetForcing_quadPoly (r : Fin 4 → K) (h : Fin 120 → K)
    (N : ℕ) (hN : 0 < N) (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) :
    faceJetForcing (quadPoly r h) N x i b =
      ∑ k : Fin 120, h k *
        ∑ m ∈ Finset.Ioo 0 N,
          PowerSeries.coeff m (x (vtx5 (insertBit (pairOf k).1 i b))) *
          PowerSeries.coeff (N - m) (x (vtx5 (insertBit (pairOf k).2 i b))) := by
  unfold faceJetForcing
  simp only [quadPoly, eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, map_add, map_sum]
  have hlin : ∑ v : Fin 16,
      PowerSeries.coeff N (PowerSeries.C (segreGrad r v) *
        jetPrefix N (fun w ↦ x (Fin.insertNth i b w)) (vtx v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_prefix, ite_eq_right (lt_irrefl N), mul_zero]
  rw [hlin, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c ↦
    PowerSeries.coeff a (jetPrefix N (fun w ↦ x (Fin.insertNth i b w)) (vtx (pairOf k).1)) *
    PowerSeries.coeff c (jetPrefix N (fun w ↦ x (Fin.insertNth i b w)) (vtx (pairOf k).2)))]
  rw [Finset.sum_range_succ, coeff_prefix, ite_eq_right (lt_irrefl N), zero_mul, add_zero]
  have hrange : Finset.range N = insert 0 (Finset.Ioo 0 N) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero : PowerSeries.coeff 0 (jetPrefix N (fun w ↦ x (Fin.insertNth i b w)) (vtx (pairOf k).1)) *
      PowerSeries.coeff (N - 0) (jetPrefix N (fun w ↦ x (Fin.insertNth i b w)) (vtx (pairOf k).2)) = 0 := by
    rw [Nat.sub_zero, coeff_prefix N N, ite_eq_right (lt_irrefl N), mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_pos : 0 < m := (Finset.mem_Ioo.mp hm).1
  have hm_lt : m < N := (Finset.mem_Ioo.mp hm).2
  have hNm_lt : N - m < N := by omega
  rw [coeff_prefix, ite_eq_left hm_lt, coeff_prefix, ite_eq_left hNm_lt,
    vtx5_insertBit, vtx5_insertBit]

private theorem sum_vertex4_eq_fin16 (f : Vertex 4 → K) :
    ∑ v : Vertex 4, f v = ∑ n : Fin 16, f (vtx n) :=
  (Fintype.sum_equiv vtxEquiv (fun n ↦ f (vtx n)) f fun _ ↦ rfl).symm

private theorem insertBit_false_ne_31 (v : Fin 16) (j : Fin 5) : insertBit v j false ≠ 31 := by
  revert v j; decide

private theorem insertBit_false_top_eq_w4 (j : Fin 5) : insertBit 15 j false = w4Bit j := rfl

private theorem initIdxOpt_31 : initIdxOpt 31 = none := by decide

private theorem segreGrad_zero_of_lt (v : Fin 16) (hv : v ≠ 15) :
    segreGrad (fun _ : Fin 4 ↦ (0 : K)) v = 0 := by
  have hex : ∃ i : Fin 4, vtx v i = false := by
    revert v hv; decide
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Master Jet Tower Extraction Theorem (Orders 1, 2, 3, and Order 4 at `r = 0`)**:
For any consistent normalized quadric `quadPoly r h` and any initial tangent `e : Fin 26 → K`,
all five upper faces agree at orders 1, 2, 3 (and order 4 when `r = 0`). -/
theorem jet_tower_agreements [Infinite K] {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h))) (e : Fin 26 → K) :
    (∀ i : Fin 5, T1 r e i = T1 r e 0) ∧
    (∀ i : Fin 5, Q2 r h e i = Q2 r h e 0) ∧
    (∀ i : Fin 5, Q3 r h e i = Q3 r h e 0) ∧
    (r = (fun _ ↦ 0) → ∀ i : Fin 5, Q4Zero h e i = Q4Zero h e 0) := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦
    PowerSeries.monomial 1 (toInitialData e v)
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
    simp
  have ha1 : ∀ v, PowerSeries.coeff 1 (a v) = toInitialData e v := fun v ↦ by
    simp [a]
  have ha_ge2 : ∀ v N, 2 ≤ N → PowerSeries.coeff N (a v) = 0 := fun v N hN ↦ by
    rw [PowerSeries.coeff_monomial, ite_eq_right (by omega)]
  have hma := degreeOf_quadPoly_le_one r h
  have hroot := eval_zero_quadPoly r h
  have hreg : slope4 (polyFn (quadPoly r h)) (fun _ ↦ 0) ≠ 0 := by
    rw [slope4_quadPoly_zero]; exact one_ne_zero
  obtain ⟨x, hx_init, _, hrec⟩ := exists_jet_tower hma hc hroot hreg a ha0
  have hface (N : ℕ) (hN : 0 < N) (i : Fin 5) (b : Bool) :
      PowerSeries.coeff N (x (vtx5 (insertBit 15 i b))) =
        -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r v * PowerSeries.coeff N (x (vtx5 (insertBit v i b)))) -
          ∑ k : Fin 120, h k *
            ∑ m ∈ Finset.Ioo 0 N,
              PowerSeries.coeff m (x (vtx5 (insertBit (pairOf k).1 i b))) *
              PowerSeries.coeff (N - m) (x (vtx5 (insertBit (pairOf k).2 i b))) := by
    have hr := hrec N hN i b
    rw [faceJetForcing_quadPoly r h N hN x i b, sum_vertex4_eq_fin16] at hr
    have hgrad : ∀ v : Fin 16, gradient (quadPoly r h) 0 (vtx v) = segreGrad r v :=
      pderiv_quadPoly_zero r h
    have hsum : ∑ n : Fin 16, gradient (quadPoly r h) 0 (vtx n) *
          PowerSeries.coeff N (x (Fin.insertNth i b (vtx n))) =
        ∑ n : Fin 16, segreGrad r n *
          PowerSeries.coeff N (x (vtx5 (insertBit n i b))) := by
      refine Finset.sum_congr rfl fun n _ ↦ by rw [hgrad n, vtx5_insertBit]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hr
    linear_combination hr
  have hx1_init (w : Fin 32) (a' : Fin 26) (hw : initIdxOpt w = some a') :
      PowerSeries.coeff 1 (x (vtx5 w)) = e a' := by
    have hbit : initBit a' = w := (initIdxOpt_some_iff w a').mp hw
    subst hbit
    have := hx_init (initVtx a')
    change x (vtx5 (initBit a')) = a (initVtx a') at this
    rw [this, ha1, toInitialData_initVtx]
  have hxN_init (w : Fin 32) (a' : Fin 26) (hw : initIdxOpt w = some a') (N : ℕ) (hN : 2 ≤ N) :
      PowerSeries.coeff N (x (vtx5 w)) = 0 := by
    have hbit : initBit a' = w := (initIdxOpt_some_iff w a').mp hw
    subst hbit
    have := hx_init (initVtx a')
    change x (vtx5 (initBit a')) = a (initVtx a') at this
    rw [this, ha_ge2 _ N hN]
  -- Order 1
  have hIoo1 : Finset.Ioo 0 1 = ∅ := by decide
  have hc1_w4 (j : Fin 5) : PowerSeries.coeff 1 (x (vtx5 (w4Bit j))) = L1 r e j := by
    have hf := hface 1 (by omega) j false
    simp only [hIoo1, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero, sub_zero] at hf
    rw [insertBit_false_top_eq_w4] at hf
    rw [hf, L1]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
    have hlt : weight (vtx5 (insertBit v j false)) < 4 := insertBit_false_lt_top v hv15 j
    cases ho : initIdxOpt (insertBit v j false) with
    | none => exfalso; have := (initIdxOpt_none_iff _).mp ho; omega
    | some a' => rw [hx1_init _ a' ho]
  have hc1_ne31 (w : Fin 32) (hw : w ≠ 31) :
      PowerSeries.coeff 1 (x (vtx5 w)) = z1Val r e 0 w := by
    unfold z1Val
    cases ho : initIdxOpt w with
    | some a' => exact hx1_init w a' ho
    | none =>
      rw [ite_eq_right hw]
      have hwb := w4Bit_missBit_of_none w hw ho
      conv_lhs => rw [← hwb]
      exact hc1_w4 (missBit w)
  have hc1_31 (i : Fin 5) : PowerSeries.coeff 1 (x (vtx5 31)) = T1 r e i := by
    have hf := hface 1 (by omega) i true
    simp only [hIoo1, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero, sub_zero, insertBit_true_top] at hf
    rw [hf, T1]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
    rw [hc1_ne31 _ (insertBit_true_ne_top v hv15 i)]
  have hT1_agree : ∀ i : Fin 5, T1 r e i = T1 r e 0 := fun i ↦ (hc1_31 i).symm.trans (hc1_31 0)
  have hc1_all (w : Fin 32) : PowerSeries.coeff 1 (x (vtx5 w)) = z1Val r e (T1 r e 0) w := by
    by_cases hw : w = 31
    · subst hw; rw [hc1_31 0]; simp [z1Val, initIdxOpt_31]
    · rw [hc1_ne31 w hw]
      unfold z1Val; cases initIdxOpt w <;> simp [hw]
  -- Order 2
  have hIoo2 : Finset.Ioo 0 2 = {1} := by decide
  have hc2_w4 (j : Fin 5) : PowerSeries.coeff 2 (x (vtx5 (w4Bit j))) = B2 r h e j := by
    have hf := hface 2 (by omega) j false
    rw [insertBit_false_top_eq_w4, hIoo2] at hf
    have hlin0 : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v * PowerSeries.coeff 2 (x (vtx5 (insertBit v j false))) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
      have hlt : weight (vtx5 (insertBit v j false)) < 4 := insertBit_false_lt_top v hv15 j
      cases ho : initIdxOpt (insertBit v j false) with
      | none => exfalso; have := (initIdxOpt_none_iff _).mp ho; omega
      | some a' => rw [hxN_init _ a' ho 2 le_rfl, mul_zero]
    rw [hlin0, neg_zero, zero_sub] at hf
    rw [hf, B2]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_singleton, show 2 - 1 = 1 by rfl,
      hc1_ne31 _ (insertBit_false_ne_31 _ j)]
    ring
  have hc2_ne31 (w : Fin 32) (hw : w ≠ 31) :
      PowerSeries.coeff 2 (x (vtx5 w)) = z2Val r h e 0 w := by
    unfold z2Val
    cases ho : initIdxOpt w with
    | some a' => exact hxN_init w a' ho 2 le_rfl
    | none =>
      rw [ite_eq_right hw]
      have hwb := w4Bit_missBit_of_none w hw ho
      conv_lhs => rw [← hwb]
      exact hc2_w4 (missBit w)
  have hc2_31 (i : Fin 5) : PowerSeries.coeff 2 (x (vtx5 31)) = Q2 r h e i := by
    have hf := hface 2 (by omega) i true
    rw [insertBit_true_top, hIoo2] at hf
    rw [hf, Q2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
      rw [hc2_ne31 _ (insertBit_true_ne_top v hv15 i)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_singleton, show 2 - 1 = 1 by rfl, hc1_all]
      ring
  have hQ2_agree : ∀ i : Fin 5, Q2 r h e i = Q2 r h e 0 := fun i ↦ (hc2_31 i).symm.trans (hc2_31 0)
  have hc2_all (w : Fin 32) : PowerSeries.coeff 2 (x (vtx5 w)) = z2Val r h e (Q2 r h e 0) w := by
    by_cases hw : w = 31
    · subst hw; rw [hc2_31 0]; simp [z2Val, initIdxOpt_31]
    · rw [hc2_ne31 w hw]
      unfold z2Val; cases initIdxOpt w <;> simp [hw]
  -- Order 3
  have hIoo3 : Finset.Ioo 0 3 = {1, 2} := by decide
  have hc3_w4 (j : Fin 5) : PowerSeries.coeff 3 (x (vtx5 (w4Bit j))) = B3 r h e j := by
    have hf := hface 3 (by omega) j false
    rw [insertBit_false_top_eq_w4, hIoo3] at hf
    have hlin0 : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v * PowerSeries.coeff 3 (x (vtx5 (insertBit v j false))) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
      have hlt : weight (vtx5 (insertBit v j false)) < 4 := insertBit_false_lt_top v hv15 j
      cases ho : initIdxOpt (insertBit v j false) with
      | none => exfalso; have := (initIdxOpt_none_iff _).mp ho; omega
      | some a' => rw [hxN_init _ a' ho 3 (by omega), mul_zero]
    rw [hlin0, neg_zero, zero_sub] at hf
    rw [hf, B3]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
      hc1_ne31 _ (insertBit_false_ne_31 _ j), hc2_ne31 _ (insertBit_false_ne_31 _ j)]
  have hc3_ne31 (w : Fin 32) (hw : w ≠ 31) :
      PowerSeries.coeff 3 (x (vtx5 w)) = z3Val r h e 0 w := by
    unfold z3Val
    cases ho : initIdxOpt w with
    | some a' => exact hxN_init w a' ho 3 (by omega)
    | none =>
      rw [ite_eq_right hw]
      have hwb := w4Bit_missBit_of_none w hw ho
      conv_lhs => rw [← hwb]
      exact hc3_w4 (missBit w)
  have hc3_31 (i : Fin 5) : PowerSeries.coeff 3 (x (vtx5 31)) = Q3 r h e i := by
    have hf := hface 3 (by omega) i true
    rw [insertBit_true_top, hIoo3] at hf
    rw [hf, Q3]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
      rw [hc3_ne31 _ (insertBit_true_ne_top v hv15 i)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, hc1_all, hc2_all]
  have hQ3_agree : ∀ i : Fin 5, Q3 r h e i = Q3 r h e 0 := fun i ↦ (hc3_31 i).symm.trans (hc3_31 0)
  have hc3_all (w : Fin 32) : PowerSeries.coeff 3 (x (vtx5 w)) = z3Val r h e (Q3 r h e 0) w := by
    by_cases hw : w = 31
    · subst hw; rw [hc3_31 0]; simp [z3Val, initIdxOpt_31]
    · rw [hc3_ne31 w hw]
      unfold z3Val; cases initIdxOpt w <;> simp [hw]
  refine ⟨hT1_agree, hQ2_agree, hQ3_agree, ?_⟩
  -- Order 4 when `r = 0`
  intro hr0 i
  subst hr0
  have hT1_zero : T1 (fun _ ↦ 0) e 0 = 0 := by
    unfold T1
    rw [Finset.sum_eq_zero]
    · simp
    · intro v hv; rw [segreGrad_zero_of_lt v (Finset.ne_of_mem_erase hv), zero_mul]
  have hIoo4 : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  have hc4_31 (j : Fin 5) : PowerSeries.coeff 4 (x (vtx5 31)) = Q4Zero h e j := by
    have hf := hface 4 (by omega) j true
    rw [insertBit_true_top, hIoo4] at hf
    have hlin0 : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad (fun _ ↦ 0) v * PowerSeries.coeff 4 (x (vtx5 (insertBit v j true))) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [segreGrad_zero_of_lt v (Finset.ne_of_mem_erase hv), zero_mul]
    rw [hlin0, neg_zero, zero_sub] at hf
    rw [hf, Q4Zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum3 : ∀ f : ℕ → K, ∑ m ∈ ({1, 2, 3} : Finset ℕ), f m = f 1 + f 2 + f 3 := by
      intro f; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    rw [hsum3]
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      hc1_all, hc2_all, hc3_all, hT1_zero]
  exact (hc4_31 i).symm.trans (hc4_31 0)

theorem secondJet_eq_zero [Infinite K] {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (e : Fin 26 → K) :
    Q2 r h e face - Q2 r h e 0 = 0 :=
  sub_eq_zero.mpr ((jet_tower_agreements hc e).2.1 face)

theorem thirdJet_eq_zero [Infinite K] {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (e : Fin 26 → K) :
    Q3 r h e face - Q3 r h e 0 = 0 :=
  sub_eq_zero.mpr ((jet_tower_agreements hc e).2.2.1 face)

theorem fourthJetZero_eq_zero [Infinite K] {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h))) (face : Fin 5) (e : Fin 26 → K) :
    Q4Zero h e face - Q4Zero h e 0 = 0 :=
  sub_eq_zero.mpr ((jet_tower_agreements hc e).2.2.2 rfl face)

end JetRecurrence

/-! ## 3. Computable symbolic second-jet row generator (`secondJetRow`) + Soundness -/

/-- Symbolic Segre gradient `g_v` as an `FPoly`, given symbolic parameters `rSym : Fin 4 → FPoly`. -/
def segreGradSym (rSym : Fin 4 → FPoly) (v : Fin 16) : FPoly :=
  (List.finRange 4).foldl (fun acc i ↦ if vtx v i then acc else pmul acc (rSym i)) [(1, [])]

/-- Standard parameter `rSym` mapping `i : Fin 4` to `FPoly.var i.val`. -/
def stdRSym : Fin 4 → FPoly := fun i ↦ FPoly.var i.val

/-- Parameter map `Fin 4 → K` extended to `ℕ → K` (zeros elsewhere). -/
def extR {K : Type*} [Zero K] (r : Fin 4 → K) : ℕ → K
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => r 3
  | _ => 0

/-- Hessian map `Fin 120 → K` extended to `ℕ → K` (zeros elsewhere). -/
def extH {K : Type*} [Zero K] (h : Fin 120 → K) (n : ℕ) : K :=
  if hn : n < 120 then h ⟨n, hn⟩ else 0

theorem eval_segreGradSym {K : Type*} [CommRing K] (rSym : Fin 4 → FPoly) (c : ℕ → K)
    (v : Fin 16) :
    FPoly.eval (segreGradSym rSym v) c = segreGrad (fun i ↦ FPoly.eval (rSym i) c) v := by
  unfold segreGradSym segreGrad
  rw [Fin.prod_univ_four]
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil]
  cases vtx v 0 <;> cases vtx v 1 <;> cases vtx v 2 <;> cases vtx v 3 <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, eval_pmul, FPoly.eval_cons,
      FPoly.eval_nil, FMono.eval_nil, Int.cast_one, mul_one, add_zero] <;> ring

theorem eval_stdRSym {K : Type*} [CommRing K] (r : Fin 4 → K) (i : Fin 4) :
    FPoly.eval (stdRSym i) (extR r) = r i := by
  fin_cases i <;> simp [stdRSym, FPoly.var, extR, FPoly.eval, FMono.eval]

/-- Symbolic first-order lower solve `L1Sym rSym e j` for an integer initial tangent `e : Fin 26 → ℤ`. -/
def L1Sym (rSym : Fin 4 → FPoly) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 32 <| ((List.finRange 16).filter (· ≠ 15)).map fun v ↦
    match initIdxOpt (insertBit v j false) with
    | some a => if izero (e a) then [] else pscale (e a, []) (segreGradSym rSym v)
    | none => []

/-- Symbolic first-order value at `w : Fin 32` (given `t1 : FPoly` at vertex 31). -/
def z1Sym (rSym : Fin 4 → FPoly) (e : Fin 26 → ℤ) (t1 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOpt w with
  | some a => if izero (e a) then [] else [(e a, [])]
  | none => if w = 31 then t1 else L1Sym rSym e (missBit w)

/-- Symbolic first-order upper solve `T1Sym rSym e i`. -/
def T1Sym (rSym : Fin 4 → FPoly) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 32 <| ((List.finRange 16).filter (· ≠ 15)).map fun v ↦
    pmul (segreGradSym rSym v) (z1Sym rSym e [] (insertBit v i true))

/-- Symbolic second-jet coefficient of `h_k` on upper face `i` for tangent `e : Fin 26 → ℤ`:
this is the coefficient of `h_k` in `Q2 r h e i`. -/
def q2CoeffSym (rSym : Fin 4 → FPoly) (e : Fin 26 → ℤ) (i : Fin 5) (k : Fin 120) : FPoly :=
  let t1 := T1Sym rSym e 0
  let p := pairOf k
  let upTerm := pscale (-1, []) (pmul (z1Sym rSym e t1 (insertBit p.1 i true))
                                      (z1Sym rSym e t1 (insertBit p.2 i true)))
  let lowTerms := ((List.finRange 16).filter (· ≠ 15)).map fun v ↦
    let w := insertBit v i true
    match initIdxOpt w with
    | some _ => []
    | none =>
      if w = 31 then []
      else
        let j := missBit w
        pmul (segreGradSym rSym v)
          (pmul (z1Sym rSym e [] (insertBit p.1 j false))
                (z1Sym rSym e [] (insertBit p.2 j false)))
  padd upTerm (psum 32 lowTerms)

/-- Symbolic second-jet `LinRow` for `Q2 r h e face - Q2 r h e 0`. -/
def secondJetRowOfTangent (rSym : Fin 4 → FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : LinRow :=
  ((List.finRange 120).filterMap fun k ↦
    let c := padd (q2CoeffSym rSym e face k) (pscale (-1, []) (q2CoeffSym rSym e 0 k))
    if fpolyEmpty c then none else some (k.val, c))

/-- Basis integer tangent `δ_a` on `Fin 26`. -/
def basisInt (a : Fin 26) : Fin 26 → ℤ := fun x ↦ if x = a then 1 else 0

/-- Exact symbolic second-jet linear row for monomial `e_a * e_b` on upper face `face`. -/
def secondJetRowSym (rSym : Fin 4 → FPoly) (face : Fin 5) (a b : Fin 26) : LinRow :=
  if a = b then
    secondJetRowOfTangent rSym face (basisInt a)
  else
    linAdd
      (secondJetRowOfTangent rSym face (fun x ↦ basisInt a x + basisInt b x))
      (linScale [(-1, [])]
        (linAdd (secondJetRowOfTangent rSym face (basisInt a))
                (secondJetRowOfTangent rSym face (basisInt b))))

/-- Standard symbolic second-jet row in variables `r₀, r₁, r₂, r₃` (`0, 1, 2, 3`). -/
def secondJetRow (face : Fin 5) (a b : Fin 26) : LinRow :=
  secondJetRowSym stdRSym face a b

section SecondJetSoundness

variable {K : Type*} [CommRing K]

private theorem sum_finRange_filter_ne15 (f : Fin 16 → K) :
    (((List.finRange 16).filter (· ≠ 15)).map f).sum =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := by
  have hnodup : ((List.finRange 16).filter (· ≠ 15)).Nodup :=
    (List.nodup_finRange 16).filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp [Finset.mem_erase]

private theorem sum_finRange_eq_univ {n : ℕ} (f : Fin n → K) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

private theorem eval_L1Sym (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (L1Sym rSym e j) c = L1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) j := by
  unfold L1Sym L1
  rw [eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_finRange_filter_ne15]
  congr 1
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_apply]
  cases ho : initIdxOpt (insertBit v j false) with
  | none => simp
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · rw [eval_pscale, eval_segreGradSym]; simp [mul_comm]

private theorem eval_z1Sym (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ)
    (t1 : FPoly) (w : Fin 32) :
    FPoly.eval (z1Sym rSym e t1 w) c =
      z1Val (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) (FPoly.eval t1 c) w := by
  unfold z1Sym z1Val
  cases ho : initIdxOpt w with
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [FPoly.eval]
  | none =>
    dsimp only
    split_ifs
    · rfl
    · exact eval_L1Sym rSym c e (missBit w)

private theorem eval_T1Sym (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (T1Sym rSym e i) c = T1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) i := by
  unfold T1Sym T1
  rw [eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_finRange_filter_ne15]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [eval_pmul, eval_segreGradSym, eval_z1Sym]

private theorem eval_q2CoeffSym (rSym : Fin 4 → FPoly) (c : ℕ → K) (h : Fin 120 → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    ∑ k : Fin 120, FPoly.eval (q2CoeffSym rSym e i k) c * h k =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) i := by
  set r : Fin 4 → K := fun m ↦ FPoly.eval (rSym m) c
  set eK : Fin 26 → K := fun a ↦ (e a : K)
  have hterm (k : Fin 120) :
      FPoly.eval (q2CoeffSym rSym e i k) c =
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) +
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none =>
               if insertBit v i true = 31 then 0
               else z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                    z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
    unfold q2CoeffSym
    rw [eval_padd, eval_pscale, eval_pmul, eval_z1Sym, eval_z1Sym, eval_T1Sym,
      eval_psum, List.map_map, ← sum_finRange_filter_ne15]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    congr 1
    congr 1
    apply List.map_congr_left
    intro v _
    dsimp only [Function.comp_apply]
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none =>
      split_ifs
      · simp
      · simp [eval_pmul, eval_segreGradSym, eval_z1Sym, r, eK]
  simp_rw [hterm, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold Q2
  have h1 : (∑ k : Fin 120,
      -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) * h k) =
      -∑ k : Fin 120, h k *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, ∑ k : Fin 120,
      segreGrad r v *
        (match initIdxOpt (insertBit v i true) with
         | some _ => 0
         | none =>
           if insertBit v i true = 31 then 0
           else z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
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
      · unfold B2
        simp only [mul_neg, neg_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  ring

private theorem linEval_filterMap_finRange {n : ℕ} (f : Fin n → FPoly) (c h : ℕ → K) :
    linEval c h ((List.finRange n).filterMap fun k ↦
      if fpolyEmpty (f k) then none else some (k.val, f k)) =
      ∑ k : Fin n, FPoly.eval (f k) c * h k.val := by
  have hgen : ∀ l : List (Fin n),
      linEval c h (l.filterMap fun k ↦
        if fpolyEmpty (f k) then none else some (k.val, f k)) =
        (l.map fun k ↦ FPoly.eval (f k) c * h k.val).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with he
      · simp [eval_eq_zero_of_fpolyEmpty he c, ih]
      · simp [linEval_cons, ih]
  rw [hgen, sum_finRange_eq_univ]

theorem linEval_secondJetRowOfTangent (rSym : Fin 4 → FPoly) (c : ℕ → K) (h : Fin 120 → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    linEval c (extH h) (secondJetRowOfTangent rSym face e) =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) face -
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) 0 := by
  unfold secondJetRowOfTangent
  rw [linEval_filterMap_finRange]
  simp only [extH, Fin.is_lt, dite_eq_left, eval_padd, eval_pscale, FMono.eval_nil, Int.cast_neg,
    Int.cast_one, mul_one, neg_one_mul]
  have hsplit : (∑ k : Fin 120,
      (FPoly.eval (q2CoeffSym rSym e face k) c + -FPoly.eval (q2CoeffSym rSym e 0 k) c) * h k) =
      (∑ k : Fin 120, FPoly.eval (q2CoeffSym rSym e face k) c * h k) -
      (∑ k : Fin 120, FPoly.eval (q2CoeffSym rSym e 0 k) c * h k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, eval_q2CoeffSym, eval_q2CoeffSym]

end SecondJetSoundness

/-- **Master Soundness Theorem for `secondJetRowSym`**:
every symbolic second-jet row vanishes at `(c, extH h)` whenever `quadPoly r h` is `Consistent5`
and `rSym` evaluates to `r` at `c`. -/
theorem linEval_secondJetRowSym_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (c : ℕ → K) (hr : ∀ i, FPoly.eval (rSym i) c = r i)
    (face : Fin 5) (a b : Fin 26) :
    linEval c (extH h) (secondJetRowSym rSym face a b) = 0 := by
  have hfun : (fun m ↦ FPoly.eval (rSym m) c) = r := funext hr
  unfold secondJetRowSym
  split_ifs
  · rw [linEval_secondJetRowOfTangent, hfun]
    exact secondJet_eq_zero hc face _
  · rw [linEval_linAdd, linEval_linScale, linEval_linAdd,
      linEval_secondJetRowOfTangent, linEval_secondJetRowOfTangent, linEval_secondJetRowOfTangent,
      hfun]
    rw [secondJet_eq_zero hc face _, secondJet_eq_zero hc face _, secondJet_eq_zero hc face _]
    ring

/-- **Standard Soundness Theorem for `secondJetRow`** (in variables `r₀, r₁, r₂, r₃`):
for ANY consistent normalized quadric `quadPoly r h`, every `secondJetRow face a b` vanishes! -/
theorem linEval_secondJetRow_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (secondJetRow face a b) = 0 :=
  linEval_secondJetRowSym_eq_zero hc stdRSym (extR r) (eval_stdRSym r) face a b

/-! ## 4. Computable symbolic third-jet and fourth-jet (`r = 0`) evaluators + Soundness -/

/-- Symbolic `B2` for parametrized `(rSym, hSym)` and integer tangent `e`. -/
def B2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| (List.finRange 120).map fun k ↦
    let hk := hSym k
    if fpolyEmpty hk then []
    else
      let p := pairOf k
      pmul hk (pmul (z1Sym rSym e [] (insertBit p.1 j false))
                    (z1Sym rSym e [] (insertBit p.2 j false)))

/-- Symbolic `z2` at `w : Fin 32`. -/
def z2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ)
    (t2 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOpt w with
  | some _ => []
  | none => if w = 31 then t2 else B2Sym rSym hSym e (missBit w)

/-- Symbolic `Q2` on upper face `i`. -/
def Q2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  let t1 := T1Sym rSym e 0
  let linPart := pscale (-1, []) <| psum 32 <| ((List.finRange 16).filter (· ≠ 15)).map fun v ↦
    let g := segreGradSym rSym v
    if fpolyEmpty g then [] else pmul g (z2Sym rSym hSym e [] (insertBit v i true))
  let quadPart := pscale (-1, []) <| psum 64 <| (List.finRange 120).map fun k ↦
    let hk := hSym k
    if fpolyEmpty hk then []
    else
      let p := pairOf k
      pmul hk (pmul (z1Sym rSym e t1 (insertBit p.1 i true))
                    (z1Sym rSym e t1 (insertBit p.2 i true)))
  padd linPart quadPart

/-- Symbolic `B3` on lower face `j`. -/
def B3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| (List.finRange 120).map fun k ↦
    let hk := hSym k
    if fpolyEmpty hk then []
    else
      let p := pairOf k
      let u := insertBit p.1 j false
      let v := insertBit p.2 j false
      pmul hk (padd (pmul (z1Sym rSym e [] u) (z2Sym rSym hSym e [] v))
                    (pmul (z2Sym rSym hSym e [] u) (z1Sym rSym e [] v)))

/-- Symbolic `z3` at `w : Fin 32`. -/
def z3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ)
    (t3 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOpt w with
  | some _ => []
  | none => if w = 31 then t3 else B3Sym rSym hSym e (missBit w)

/-- Symbolic `Q3` on upper face `i`. -/
def Q3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  let t1 := T1Sym rSym e 0
  let t2 := Q2Sym rSym hSym e 0
  let linPart := pscale (-1, []) <| psum 32 <| ((List.finRange 16).filter (· ≠ 15)).map fun v ↦
    let g := segreGradSym rSym v
    if fpolyEmpty g then [] else pmul g (z3Sym rSym hSym e [] (insertBit v i true))
  let quadPart := pscale (-1, []) <| psum 64 <| (List.finRange 120).map fun k ↦
    let hk := hSym k
    if fpolyEmpty hk then []
    else
      let p := pairOf k
      let u := insertBit p.1 i true
      let v := insertBit p.2 i true
      pmul hk (padd (pmul (z1Sym rSym e t1 u) (z2Sym rSym hSym e t2 v))
                    (pmul (z2Sym rSym hSym e t2 u) (z1Sym rSym e t1 v)))
  padd linPart quadPart

/-- Symbolic third-jet discrepancy `Q3(face) - Q3(0)` along an integer tangent `e : Fin 26 → ℤ`. -/
def evalΔ3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (face : Fin 5)
    (e : Fin 26 → ℤ) : FPoly :=
  padd (Q3Sym rSym hSym e face) (pscale (-1, []) (Q3Sym rSym hSym e 0))

/-- Extract the polarized cubic monomial coefficient of `e_a * e_b * e_c` from `evalΔ3Sym`. -/
def thirdJetMonom (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (face : Fin 5)
    (a b c : Fin 26) : FPoly :=
  let eval := evalΔ3Sym rSym hSym face
  if a = b ∧ b = c then
    eval (basisInt a)
  else if a = b then
    padd (padd (eval (fun x ↦ basisInt c x + basisInt a x))
               (eval (fun x ↦ basisInt c x - basisInt a x)))
         (pscale (-2, []) (eval (basisInt c)))
  else if a = c then
    padd (padd (eval (fun x ↦ basisInt b x + basisInt a x))
               (eval (fun x ↦ basisInt b x - basisInt a x)))
         (pscale (-2, []) (eval (basisInt b)))
  else if b = c then
    padd (padd (eval (fun x ↦ basisInt a x + basisInt b x))
               (eval (fun x ↦ basisInt a x - basisInt b x)))
         (pscale (-2, []) (eval (basisInt a)))
  else
    psum 16
      [ eval (fun x ↦ basisInt a x + basisInt b x + basisInt c x),
        pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt b x)),
        pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt c x)),
        pscale (-1, []) (eval (fun x ↦ basisInt b x + basisInt c x)),
        eval (basisInt a),
        eval (basisInt b),
        eval (basisInt c) ]

/-- Symbolic `Q4` at `r = 0`. -/
def Q4ZeroSym (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  let r0 : Fin 4 → FPoly := fun _ ↦ []
  let t2 := Q2Sym r0 hSym e 0
  let t3 := Q3Sym r0 hSym e 0
  pscale (-1, []) <| psum 64 <| (List.finRange 120).map fun k ↦
    let hk := hSym k
    if fpolyEmpty hk then []
    else
      let p := pairOf k
      let u := insertBit p.1 i true
      let v := insertBit p.2 i true
      pmul hk (padd (padd (pmul (z1Sym r0 e [] u) (z3Sym r0 hSym e t3 v))
                          (pmul (z2Sym r0 hSym e t2 u) (z2Sym r0 hSym e t2 v)))
                    (pmul (z3Sym r0 hSym e t3 u) (z1Sym r0 e [] v)))

/-- Symbolic fourth-jet discrepancy at `r = 0`: `Q4Zero(face) - Q4Zero(0)`. -/
def evalΔ4ZeroSym (hSym : Fin 120 → FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly :=
  padd (Q4ZeroSym hSym e face) (pscale (-1, []) (Q4ZeroSym hSym e 0))

/-- Extract the polarized quartic coefficient of `2 * e_a^2 * e_b * e_c` from `evalΔ4ZeroSym`. -/
def fourthJetZeroSq2 (hSym : Fin 120 → FPoly) (face : Fin 5) (a b c : Fin 26) : FPoly :=
  let eval := evalΔ4ZeroSym hSym face
  psum 16
    [ eval (fun x ↦ basisInt a x + basisInt b x + basisInt c x),
      eval (fun x ↦ -basisInt a x + basisInt b x + basisInt c x),
      pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt b x)),
      pscale (-1, []) (eval (fun x ↦ -basisInt a x + basisInt b x)),
      pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt c x)),
      pscale (-1, []) (eval (fun x ↦ -basisInt a x + basisInt c x)),
      pscale (2, []) (eval (basisInt a)),
      pscale (-2, []) (eval (fun x ↦ basisInt b x + basisInt c x)),
      pscale (2, []) (eval (basisInt b)),
      pscale (2, []) (eval (basisInt c)) ]

section HigherJetSoundness

variable {K : Type*} [CommRing K]

private theorem eval_B2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (B2Sym rSym hSym e j) c =
      B2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j := by
  unfold B2Sym B2
  rw [eval_pscale, eval_psum, List.map_map, sum_finRange_eq_univ]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with he
  · simp [eval_eq_zero_of_fpolyEmpty he c]
  · simp [eval_pmul, eval_z1Sym, mul_assoc]

private theorem eval_z2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (t2 : FPoly) (w : Fin 32) :
    FPoly.eval (z2Sym rSym hSym e t2 w) c =
      z2Val (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c)
        (fun a ↦ (e a : K)) (FPoly.eval t2 c) w := by
  unfold z2Sym z2Val
  cases initIdxOpt w with
  | some _ => rfl
  | none =>
    split_ifs
    · rfl
    · exact eval_B2Sym rSym hSym c e (missBit w)

private theorem eval_Q2Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (Q2Sym rSym hSym e i) c =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) i := by
  unfold Q2Sym Q2
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_finRange_filter_ne15, sum_finRange_eq_univ]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · rw [← eval_segreGradSym rSym c v, eval_eq_zero_of_fpolyEmpty he c, zero_mul]; rfl
    · simp [eval_pmul, eval_segreGradSym, eval_z2Sym]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · simp [eval_eq_zero_of_fpolyEmpty he c]
    · simp [eval_pmul, eval_z1Sym, eval_T1Sym, mul_assoc]

private theorem eval_B3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (B3Sym rSym hSym e j) c =
      B3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j := by
  unfold B3Sym B3
  rw [eval_pscale, eval_psum, List.map_map, sum_finRange_eq_univ]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with he
  · simp [eval_eq_zero_of_fpolyEmpty he c]
  · simp [eval_pmul, eval_padd, eval_z1Sym, eval_z2Sym]

private theorem eval_z3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (t3 : FPoly) (w : Fin 32) :
    FPoly.eval (z3Sym rSym hSym e t3 w) c =
      z3Val (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c)
        (fun a ↦ (e a : K)) (FPoly.eval t3 c) w := by
  unfold z3Sym z3Val
  cases initIdxOpt w with
  | some _ => rfl
  | none =>
    split_ifs
    · rfl
    · exact eval_B3Sym rSym hSym c e (missBit w)

private theorem eval_Q3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (Q3Sym rSym hSym e i) c =
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) i := by
  unfold Q3Sym Q3
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_finRange_filter_ne15, sum_finRange_eq_univ]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · rw [← eval_segreGradSym rSym c v, eval_eq_zero_of_fpolyEmpty he c, zero_mul]; rfl
    · simp [eval_pmul, eval_segreGradSym, eval_z3Sym]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · simp [eval_eq_zero_of_fpolyEmpty he c]
    · simp [eval_pmul, eval_padd, eval_z1Sym, eval_z2Sym, eval_T1Sym, eval_Q2Sym]

theorem eval_evalΔ3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (evalΔ3Sym rSym hSym face e) c =
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) face -
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) 0 := by
  unfold evalΔ3Sym
  rw [eval_padd, eval_pscale, eval_Q3Sym, eval_Q3Sym]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  ring

private theorem eval_Q4ZeroSym (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (Q4ZeroSym hSym e i) c =
      Q4Zero (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) i := by
  unfold Q4ZeroSym Q4Zero
  dsimp only
  rw [eval_pscale, eval_psum, List.map_map, sum_finRange_eq_univ]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with he
  · simp [eval_eq_zero_of_fpolyEmpty he c]
  · simp only [eval_pmul, eval_padd, eval_z1Sym, eval_z2Sym, eval_z3Sym, eval_Q2Sym, eval_Q3Sym,
      FPoly.eval_nil]

theorem eval_evalΔ4ZeroSym (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (evalΔ4ZeroSym hSym face e) c =
      Q4Zero (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) face -
      Q4Zero (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) 0 := by
  unfold evalΔ4ZeroSym
  rw [eval_padd, eval_pscale, eval_Q4ZeroSym, eval_Q4ZeroSym]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  ring

end HigherJetSoundness

/-- **Master Soundness Theorem for `evalΔ3Sym`**:
any integer-tangent third-jet discrepancy vanishes at `c`. -/
theorem evalΔ3Sym_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (hr : ∀ i, FPoly.eval (rSym i) c = r i) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (evalΔ3Sym rSym hSym face e) c = 0 := by
  rw [eval_evalΔ3Sym]
  have hrf : (fun m ↦ FPoly.eval (rSym m) c) = r := funext hr
  have hhf : (fun k ↦ FPoly.eval (hSym k) c) = h := funext hh
  rw [hrf, hhf]
  exact thirdJet_eq_zero hc face _

/-- **Master Soundness Theorem for `thirdJetMonom`**:
any polarized cubic monomial third-jet coefficient vanishes at `c`. -/
theorem thirdJetMonom_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (hr : ∀ i, FPoly.eval (rSym i) c = r i) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (a b c' : Fin 26) :
    FPoly.eval (thirdJetMonom rSym hSym face a b c') c = 0 := by
  have hz := fun e ↦ evalΔ3Sym_eq_zero hc rSym hSym c hr hh face e
  unfold thirdJetMonom
  split_ifs
  · exact hz _
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_padd, eval_pscale, hz]
  · simp [eval_psum, eval_pscale, hz]

/-- **Master Soundness Theorem for `evalΔ4ZeroSym`** (at `r = 0`). -/
theorem evalΔ4ZeroSym_eq_zero {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (hSym : Fin 120 → FPoly) (c : ℕ → K) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (evalΔ4ZeroSym hSym face e) c = 0 := by
  rw [eval_evalΔ4ZeroSym]
  have hhf : (fun k ↦ FPoly.eval (hSym k) c) = h := funext hh
  rw [hhf]
  exact fourthJetZero_eq_zero hc face _

/-- **Master Soundness Theorem for `fourthJetZeroSq2`** (at `r = 0`). -/
theorem fourthJetZeroSq2_eq_zero {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (hSym : Fin 120 → FPoly) (c : ℕ → K) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (a b c' : Fin 26) :
    FPoly.eval (fourthJetZeroSq2 hSym face a b c') c = 0 := by
  have hz := fun e ↦ evalΔ4ZeroSym_eq_zero hc hSym c hh face e
  unfold fourthJetZeroSq2
  simp [eval_psum, eval_pscale, hz]

end IntegrableSystems.BHCC.QuadricCert
