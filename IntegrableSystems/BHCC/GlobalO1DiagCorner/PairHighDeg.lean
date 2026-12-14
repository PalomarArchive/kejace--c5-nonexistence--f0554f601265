module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDegData
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusJetBridge
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairJetBridge
import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg4
import IntegrableSystems.BHCC.GlobalO1Branch1.PairHighDeg

/-!
# Zero-Matrix Higher-Degree Pair Injectivity (`d ≥ 6`) & Degree-5 Lower-Rule Reduction

Proves unconditionally over every `[Field K] [CharZero K]` at `r = (1, 1, 1, 1)`:
1. `pair_lowerRule_relation`: every one of the 12 lower-only clean rules acts PURELY on `Flo`
   (the upper polynomial `Fup` drops out identically because `adjSol` has empty support on
   `(k, true)` and `(k+1, true)`!).
2. `pair_signed_lowering`: differentiating `pairDefectPlus Flo Fup = 0` along the alternating
   5-cube solution `g5` gives `pairDefectPlus (dirDeriv g4 Flo) (dirDeriv (-g4) Fup) = 0`.
3. `pair_ge11_flo_eq_zero`: 10-line Pigeonhole proof that `ker D_d^pair(1,1,1,1) = 0` for ALL `d ≥ 11`.
4. `pair_ge7_eq_zero`: pure-`Bool` MaskTrie verification (zero matrices!) that
   `ker D_d^pair(1,1,1,1) = 0` for all `d ≥ 7`.
5. `pair_deg6_eq_zero_of_deg5_inj`: pure-`Bool` MaskTrie verification (zero matrices!) that
   `ker D_5^pair = 0 → ker D_6^pair = 0` (using lower-only clean rules + `δ_± = 0`).
6. `pair_deg5_trie_sound`: pure-`Bool` MaskTrie verification killing `2428 / 4368` degree-5
   coefficients of `Flo`, leaving only the `1940` surviving 5-subsets for `Deg5Cert`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.ConstBgAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDegData

/-! ## 1. Connecting `linSolPlus` to `linSolTorus (fun _ ↦ 1)` -/

section TorusLink

variable {K : Type*} [Field K]

/-- Convert `e : Fin 26 → K` to `InitialData 4 K` matching `linSolTorus`. -/
def initOfFin26 (e : Fin 26 → K) : InitialData 4 K :=
  fun v ↦
    match initIdxOpt (vtx5Bit v.val) with
    | some a => e a
    | none => 0

private theorem initIdxOpt_vtx5Bit_initBit (a : Fin 26) :
    initIdxOpt (vtx5Bit (vtx5 (initBit a))) = some a := by
  revert a; decide +kernel

/-- `linSolTorus (fun _ ↦ 1) e` equals `linSolPlus (initOfFin26 e)` at every vertex! -/
theorem linSolTorus_one_eq_linSolPlus (e : Fin 26 → K) (w : Fin 32) :
    linSolTorus (fun _ : Fin 4 ↦ (1 : K)) e w = linSolPlus (initOfFin26 e) (vtx5 w) := by
  have h1 : (fun w : Fin 32 ↦ linSolPlus (initOfFin26 e) (vtx5 w)) =
      linSolTorus (fun _ : Fin 4 ↦ (1 : K)) e := by
    have hseg : ∀ v : Fin 16, segreGrad (fun _ : Fin 4 ↦ (1 : K)) v = 1 := fun v ↦ by
      unfold segreGrad; refine Finset.prod_eq_one fun i _ ↦ by split_ifs <;> rfl
    have huniq := linSolTorus_unique (r := fun _ : Fin 4 ↦ (1 : K))
      (x := fun w : Fin 32 ↦ linSolPlus (initOfFin26 e) (vtx5 w))
      (fun j ↦ by
        simp_rw [hseg, one_mul, vtx_insertBit_eq']
        have hbij := Fintype.sum_bijective vtx vtxEquiv.bijective
          (fun u : Fin 16 ↦ linSolPlus (initOfFin26 e) (Fin.insertNth j false (vtx u)))
          (fun v : Vertex 4 ↦ linSolPlus (initOfFin26 e) (Fin.insertNth j false v))
          (fun _ ↦ rfl)
        rw [hbij, linSolPlus_face])
      (by
        simp_rw [hseg, one_mul, vtx_insertBit_eq']
        have hbij := Fintype.sum_bijective vtx vtxEquiv.bijective
          (fun u : Fin 16 ↦ linSolPlus (initOfFin26 e) (Fin.insertNth 0 true (vtx u)))
          (fun v : Vertex 4 ↦ linSolPlus (initOfFin26 e) (Fin.insertNth 0 true v))
          (fun _ ↦ rfl)
        rw [hbij, linSolPlus_face])
    have hinit_eq : (fun a : Fin 26 ↦ linSolPlus (initOfFin26 e) (vtx5 (initBit a))) = e := by
      funext a
      have hlt : weight (vtx5 (initBit a)) < 4 := initBit_vtx5' a
      have := linSolPlus_initial (initOfFin26 e) ⟨vtx5 (initBit a), hlt⟩
      simpa [initOfFin26, initIdxOpt_vtx5Bit_initBit a] using this
    rw [hinit_eq] at huniq
    exact huniq
  exact (congrFun h1 w).symm

/-- Pair consecutive defect in `TorusJetBridge` coordinates `e : Fin 26 → K`. -/
theorem pairConsecDefect_torus {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) (e : Fin 26 → K) (k : Fin 4) :
    (eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.castSucc false) Flo -
     eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.succ false) Flo) +
    (eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.castSucc true) Fup -
     eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.succ true) Fup) = 0 := by
  have hL (j : Fin 5) : faceEval (linSolTorus (fun _ ↦ 1) e) j false =
      linLowerPlus (initOfFin26 e) j := by
    funext v; simp only [faceEval, linLowerPlus, linSolTorus_one_eq_linSolPlus, vtx_insertBit_eq', vtx_vtxBit]
  have hU (j : Fin 5) : faceEval (linSolTorus (fun _ ↦ 1) e) j true =
      linUpperPlus (initOfFin26 e) j := by
    funext v; simp only [faceEval, linUpperPlus, linSolTorus_one_eq_linSolPlus, vtx_insertBit_eq', vtx_vtxBit]
  rw [hL, hL, hU, hU]
  exact (pairDefectPlus_zero_iff_consec Flo Fup (initOfFin26 e)).mp (hdef _) k

end TorusLink

/-! ## 2. The 12 lower-only clean rules acting PURELY on `Flo` -/

section LowerCleanRules

/-- A lower-only clean adjacent-pair lowering rule: `(j, b, k)` together with its 4-vertex
2-face `Q` and trigger axis `tAxis` (with `tBad = true`, `isUpper = false`). -/
structure LowerRule where
  j : Fin 4
  b0 : Bool
  b1 : Bool
  b2 : Bool
  k : Fin 4
  q0 : Fin 16
  q1 : Fin 16
  q2 : Fin 16
  q3 : Fin 16
  tAxis : Fin 4
  deriving DecidableEq

def LowerRule.b (R : LowerRule) : Fin 3 → Bool := ![R.b0, R.b1, R.b2]
def LowerRule.qList (R : LowerRule) : List (Fin 16) := [R.q0, R.q1, R.q2, R.q3]
def LowerRule.qMask (R : LowerRule) : ℕ :=
  (1 <<< R.q0.val) ||| (1 <<< R.q1.val) ||| (1 <<< R.q2.val) ||| (1 <<< R.q3.val)
def LowerRule.qFinset (R : LowerRule) : Finset (Vertex 4) :=
  {vtx R.q0, vtx R.q1, vtx R.q2, vtx R.q3}

def lowerRulesList : List LowerRule := [
  ⟨0, false, false, false, 2, 0,  1,  2,  3, 2⟩,
  ⟨0, false, false, false, 3, 0,  1,  2,  3, 3⟩,
  ⟨0, false, false, true,  2, 8,  9, 10, 11, 2⟩,
  ⟨0, true,  false, false, 3, 4,  5,  6,  7, 3⟩,
  ⟨1, false, false, false, 3, 0,  2,  4,  6, 3⟩,
  ⟨1, true,  false, false, 3, 1,  3,  5,  7, 3⟩,
  ⟨2, false, false, false, 0, 0,  2,  4,  6, 0⟩,
  ⟨2, false, false, true,  0, 8, 10, 12, 14, 0⟩,
  ⟨3, false, false, false, 0, 0,  4,  8, 12, 0⟩,
  ⟨3, false, false, false, 1, 0,  4,  8, 12, 1⟩,
  ⟨3, false, false, true,  0, 2,  6, 10, 14, 0⟩,
  ⟨3, true,  false, false, 1, 1,  5,  9, 13, 1⟩
]

theorem lowerRulesList_length : lowerRulesList.length = 12 := rfl

/-- The `idx`-th lower-only clean rule (`idx : Fin 12`). -/
def lowerRule (idx : Fin 12) : LowerRule :=
  lowerRulesList[idx.val]'(by rw [lowerRulesList_length]; exact idx.isLt)

private def adjSupp (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) : Bool :=
  let v := vtx5 w
  (v (otherCoords j 0) == b 0) && (v (otherCoords j 1) == b 1) && (v (otherCoords j 2) == b 2)

private def checkLowerRule (R : LowerRule) : Bool :=
  let b := R.b
  (List.finRange 16).all (fun v ↦
    !adjSupp R.j b (insertBit v R.k.castSucc true) &&
    !adjSupp R.j b (insertBit v R.k.succ true)) &&
  (List.finRange 16).all (fun v ↦
    let w0 := insertBit v R.k.castSucc false
    let w1 := insertBit v R.k.succ false
    let s0 := adjSupp R.j b w0
    let s1 := adjSupp R.j b w1
    let e0 := (if vtx5 w0 R.j.castSucc then 1 else 0) + (if vtx5 w0 R.j.succ then 1 else 0)
    let e1 := (if vtx5 w1 R.j.castSucc then 1 else 0) + (if vtx5 w1 R.j.succ then 1 else 0)
    (s0 == s1) && (!s0 || e0 == e1) && (s0 == R.qList.elem v)) &&
  (R.q0 < R.q1) && (R.q1 < R.q2) && (R.q2 < R.q3) && (R.tAxis == R.k)

private theorem all_lowerRules_ok : lowerRulesList.all checkLowerRule = true := rfl

private theorem degreeOf_homogSqPart_le_one {K : Type*} [CommRing K]
    (d : ℕ) (F : MvPolynomial (Vertex 4) K) (u : Vertex 4) :
    (homogSqPart d F).degreeOf u ≤ 1 := by
  classical
  unfold homogSqPart
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S u)

/-- Helper: directional derivative of `eval (a + t * b) P` at `t = 0` equals `eval a (dirDeriv b P)`. -/
private theorem coeff_one_eval_add_smul {K : Type*} [Field K]
    (P : MvPolynomial (Vertex 4) K) (a b : Vertex 4 → K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) P).coeff 1 =
      eval a (dirDeriv b P) := by
  have hc0 : ∀ q : MvPolynomial (Vertex 4) K,
      (eval₂ Polynomial.C (fun w ↦ Polynomial.C (a w) + Polynomial.C (b w) * Polynomial.X) q).coeff 0 =
        eval a q := by
    intro q
    rw [Polynomial.coeff_zero_eq_eval_zero]
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih1 ih2 => simp [ih1, ih2]
    | mul_X p₁ u ih1 => simp [ih1]
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [dirDeriv]
  | add p q ihp ihq =>
    simp only [eval₂_add, Polynomial.coeff_add, ihp, ihq, dirDeriv, map_add, Finset.sum_add_distrib,
      mul_add]
  | mul_X p v ih =>
    rw [eval₂_mul, eval₂_X, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal 1,
        (eval₂ Polynomial.C (fun w ↦ Polynomial.C (a w) + Polynomial.C (b w) * Polynomial.X) p).coeff x.1 *
        (Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X).coeff x.2 =
        (eval₂ Polynomial.C (fun w ↦ Polynomial.C (a w) + Polynomial.C (b w) * Polynomial.X) p).coeff 0 * b v +
        (eval₂ Polynomial.C (fun w ↦ Polynomial.C (a w) + Polynomial.C (b w) * Polynomial.X) p).coeff 1 * a v := by
      rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
      simp [Polynomial.coeff_C, Polynomial.coeff_X]
    rw [h1, ih, hc0 p]
    unfold dirDeriv
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_sum, map_mul, map_add, eval_C, eval_X]
    have hsplit : ∑ w : Vertex 4, b w * (eval a p * eval a (Pi.single (M := fun _ ↦ MvPolynomial (Vertex 4) K) w 1 v) + a v * eval a (pderiv w p)) =
        (∑ w : Vertex 4, b w * eval a (pderiv w p)) * a v +
        eval a p * ∑ w : Vertex 4, b w * eval a (Pi.single (M := fun _ ↦ MvPolynomial (Vertex 4) K) w 1 v) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hsing : ∑ w : Vertex 4, b w * eval a (Pi.single (M := fun _ ↦ MvPolynomial (Vertex 4) K) w 1 v) = b v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [Pi.single_eq_of_ne (Ne.symm hwv)]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsplit, hsing]
    ring

/-- **Pair Lower-Face Equality from a Lower-Only Clean Rule:**
When `adjSol (fun _ ↦ 1) j b` vanishes identically on `(k, true)` and `(k+1, true)`,
differentiating `pairConsecDefect Flo Fup = 0` along `adjSol` kills `Fup` completely and gives
`(dirDeriv w Flo)(L_k) = (dirDeriv w Flo)(L_{k+1})`! -/
private theorem pair_dirDeriv_L_faceEq {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    (j : Fin 4) (b : Fin 3 → Bool) (k : Fin 4)
    (hU0 : ∀ v : Vertex 4, faceEval (adjSol (fun _ : Fin 4 ↦ (1 : K)) j b) k.castSucc true v = 0)
    (hU1 : ∀ v : Vertex 4, faceEval (adjSol (fun _ : Fin 4 ↦ (1 : K)) j b) k.succ true v = 0)
    (hLeq : faceEval (adjSol (fun _ : Fin 4 ↦ (1 : K)) j b) k.castSucc false =
            faceEval (adjSol (fun _ : Fin 4 ↦ (1 : K)) j b) k.succ false)
    (e : Fin 26 → K) :
    let w := faceEval (adjSol (fun _ : Fin 4 ↦ (1 : K)) j b) k.castSucc false
    eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.castSucc false) (dirDeriv w Flo) =
    eval (faceEval (linSolTorus (fun _ ↦ 1) e) k.succ false) (dirDeriv w Flo) := by
  let y := adjSol (fun _ : Fin 4 ↦ (1 : K)) j b
  let e_y : Fin 26 → K := fun a ↦ y (initBit a)
  have hy_lin : linSolTorus (fun _ : Fin 4 ↦ (1 : K)) e_y = y :=
    (adjSol_eq_linSolTorus (fun _ : Fin 4 ↦ (1 : K)) j b).symm
  let poly : Polynomial K :=
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval (linSolTorus (fun _ ↦ 1) e) k.castSucc false v) +
        Polynomial.C (faceEval y k.castSucc false v) * Polynomial.X) Flo -
     eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval (linSolTorus (fun _ ↦ 1) e) k.succ false v) +
        Polynomial.C (faceEval y k.succ false v) * Polynomial.X) Flo) +
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval (linSolTorus (fun _ ↦ 1) e) k.castSucc true v) +
        Polynomial.C (faceEval y k.castSucc true v) * Polynomial.X) Fup -
     eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval (linSolTorus (fun _ ↦ 1) e) k.succ true v) +
        Polynomial.C (faceEval y k.succ true v) * Polynomial.X) Fup)
  have hpoly_eval : ∀ t : K, poly.eval t = 0 := by
    intro t
    have hlin : ∀ u : Fin 32, linSolTorus (fun _ : Fin 4 ↦ (1 : K)) (fun a ↦ e a + t * e_y a) u =
        linSolTorus (fun _ : Fin 4 ↦ (1 : K)) e u + t * y u := by
      intro u
      rw [linSolTorus_add_smul, hy_lin]
    have hev (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (side : Bool) :
        Polynomial.eval t (eval₂ Polynomial.C
          (fun v ↦ Polynomial.C (faceEval (linSolTorus (fun _ ↦ 1) e) i side v) +
            Polynomial.C (faceEval y i side v) * Polynomial.X) P) =
        eval (faceEval (linSolTorus (fun _ ↦ 1) (fun a ↦ e a + t * e_y a)) i side) P := by
      have harg : (fun v ↦ faceEval (linSolTorus (fun _ ↦ 1) e) i side v + faceEval y i side v * t) =
          faceEval (linSolTorus (fun _ ↦ 1) (fun a ↦ e a + t * e_y a)) i side := by
        funext v; simp only [faceEval, hlin]; ring
      rw [← harg]
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p v ih => simp [ih]
    simp only [poly, Polynomial.eval_add, Polynomial.eval_sub, hev]
    exact pairConsecDefect_torus hdef (fun a ↦ e a + t * e_y a) k
  have hpoly0 : poly = 0 := Polynomial.funext fun t ↦ by rw [hpoly_eval t, Polynomial.eval_zero]
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly0
  simp only [poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero,
    coeff_one_eval_add_smul] at hc1
  have hdir0 : ∀ (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K),
      (∀ v, f v = 0) → dirDeriv f P = 0 := fun P f hf ↦ by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hf v, map_zero, zero_mul]
  rw [hdir0 Fup _ hU0, hdir0 Fup _ hU1, map_zero, map_zero, sub_self, add_zero, ← hLeq] at hc1
  exact sub_eq_zero.mp hc1

/-- **Master 12-Rule Lower-Only Linear Relation on `Flo`:**
Works directly on the lower component `Flo` of ANY pair `(Flo, Fup)` with `pairDefectPlus Flo Fup = 0`! -/
theorem pair_lowerRule_relation {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFloma : ∀ v, Flo.degreeOf v ≤ 1)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    (idx : Fin 12) :
    ∃ w : Vertex 4 → K,
      (∀ v ∈ (lowerRule idx).qFinset, w v ≠ 0) ∧
      ∀ T : Finset (Vertex 4),
        2 ≤ (T.filter fun v ↦ v (lowerRule idx).tAxis = true).card →
        ∑ v ∈ (lowerRule idx).qFinset,
          (if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T))) = 0 := by
  classical
  let r1 : Fin 4 → K := fun _ ↦ 1
  have hr1 : ∀ i : Fin 4, r1 i ≠ 0 := fun _ ↦ one_ne_zero
  set R : LowerRule := lowerRule idx
  have hR_ok : checkLowerRule R = true :=
    List.all_eq_true.mp all_lowerRules_ok R (List.getElem_mem _)
  unfold checkLowerRule at hR_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hR_ok
  obtain ⟨⟨⟨⟨⟨hopp, hsame⟩, _⟩, _⟩, _⟩, htAx⟩ := hR_ok
  let w : Vertex 4 → K := faceEval (adjSol r1 R.j R.b) R.k.castSucc false
  have hadj_iff : ∀ u : Fin 32, adjSupp R.j R.b u = true ↔
      (vtx5 u (otherCoords R.j 0) = R.b 0 ∧
       vtx5 u (otherCoords R.j 1) = R.b 1 ∧
       vtx5 u (otherCoords R.j 2) = R.b 2) := by
    intro u; simp [adjSupp, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hadj_zero : ∀ u : Fin 32, adjSupp R.j R.b u = false → adjSol r1 R.j R.b u = 0 := by
    intro u hu; unfold adjSol; rw [ite_eq_right]
    intro h; have := (hadj_iff u).mpr h; rw [hu] at this; exact Bool.noConfusion this
  have hadj_ne : ∀ u : Fin 32, adjSupp R.j R.b u = true → adjSol r1 R.j R.b u ≠ 0 := by
    intro u hu; unfold adjSol; rw [ite_eq_left ((hadj_iff u).mp hu)]
    exact pow_ne_zero _ (neg_ne_zero.mpr (hr1 R.j))
  have hopp0 : ∀ v : Vertex 4, faceEval (adjSol r1 R.j R.b) R.k.castSucc true v = 0 := by
    intro v; unfold faceEval
    exact hadj_zero _ (hopp (vtxBit v) (List.mem_finRange _)).1
  have hopp1 : ∀ v : Vertex 4, faceEval (adjSol r1 R.j R.b) R.k.succ true v = 0 := by
    intro v; unfold faceEval
    exact hadj_zero _ (hopp (vtxBit v) (List.mem_finRange _)).2
  have hface_eq : faceEval (adjSol r1 R.j R.b) R.k.castSucc false =
      faceEval (adjSol r1 R.j R.b) R.k.succ false := by
    funext v
    have hs := hsame (vtxBit v) (List.mem_finRange _)
    cases h0 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false)
    · have h1 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.succ false) = false := by rw [← hs.1.1, h0]
      simp only [faceEval, hadj_zero _ h0, hadj_zero _ h1]
    · have h1 : adjSupp R.j R.b (insertBit (vtxBit v) R.k.succ false) = true := by rw [← hs.1.1, h0]
      have hexp := hs.1.2.resolve_left (by simp [h0])
      unfold faceEval adjSol
      rw [ite_eq_left ((hadj_iff _).mp h0), ite_eq_left ((hadj_iff _).mp h1), hexp]
  have hw_mem_iff : ∀ v : Vertex 4, v ∈ R.qFinset ↔ adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false) = true := by
    intro v
    have hs := (hsame (vtxBit v) (List.mem_finRange _)).2
    rw [hs]
    simp only [LowerRule.qFinset, LowerRule.qList, List.elem_eq_mem, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp [vtxBit_vtx]
    · rintro (h | h | h | h)
      · left; rw [← vtx_vtxBit v, h]
      · right; left; rw [← vtx_vtxBit v, h]
      · right; right; left; rw [← vtx_vtxBit v, h]
      · right; right; right; rw [← vtx_vtxBit v, h]
  refine ⟨w, fun v hv ↦ hadj_ne _ ((hw_mem_iff v).mp hv), fun T hT ↦ ?_⟩
  have hfeq : ∀ e : Fin 26 → K,
      eval (faceEval (linSolTorus r1 e) R.k.castSucc false) (dirDeriv w Flo) =
      eval (faceEval (linSolTorus r1 e) R.k.succ false) (dirDeriv w Flo) :=
    pair_dirDeriv_L_faceEq hdef R.j R.b R.k hopp0 hopp1 hface_eq
  have hdir_ma : ∀ u, (dirDeriv w Flo).degreeOf u ≤ 1 := fun u ↦ by
    unfold dirDeriv
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    have hpd : (pderiv v Flo).degreeOf u ≤ Flo.degreeOf u := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (pderiv v Flo).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : Flo.coeff (m + Finsupp.single v (1 : ℕ)) ≠ 0 := fun h ↦ hne (by simp [h])
      exact (by simp : m u ≤ (m + Finsupp.single v (1 : ℕ)) u).trans
        (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))
    exact hpd.trans (hFloma u)
  rw [htAx] at hT
  have hG0 : (dirDeriv w Flo).coeff (sqExp T) = 0 := cond1_L_of_faceEq hr1 hdir_ma hfeq hT
  -- Expand `(dirDeriv w Flo).coeff (sqExp T)` cleanly:
  have hcoeff_dir : (dirDeriv w Flo).coeff (sqExp T) =
      ∑ v : Vertex 4, if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T)) := by
    unfold dirDeriv; rw [coeff_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_pderiv]
    by_cases hv : v ∈ T
    · rw [ite_eq_left hv]
      have hgt : 1 < (sqExp T + Finsupp.single v (1 : ℕ)) v := by simp [sqExp_apply, hv]
      have hnot : sqExp T + Finsupp.single v (1 : ℕ) ∉ Flo.support := fun hmem ↦ by
        have := (monomial_le_degreeOf v hmem).trans (hFloma v); omega
      rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
    · rw [ite_eq_right hv]
      have hsq : sqExp T + Finsupp.single v (1 : ℕ) = sqExp (insert v T) := by
        ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases huv : u = v
        · subst huv; simp [hv]
        · simp [huv, Ne.symm huv]
      rw [hsq, show (sqExp T v : ℕ) = 0 by simp [sqExp_apply, hv]]; simp
  rw [hcoeff_dir] at hG0
  trans (∑ v : Vertex 4, if v ∈ T then 0 else w v * Flo.coeff (sqExp (insert v T)))
  · refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
    have hsuppF : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false) = false := by
      cases h : adjSupp R.j R.b (insertBit (vtxBit v) R.k.castSucc false)
      · rfl
      · exact absurd ((hw_mem_iff v).mpr h) hvnot
    have hw0 : w v = 0 := hadj_zero _ hsuppF
    split_ifs <;> simp [hw0]
  · exact hG0

/-- **Stage-0 Zero Rule for `Flo`:** if `3 ≤ |S ∩ Q|` and `S \ Q` satisfies the trigger of a
lower-only clean rule `idx : Fin 12`, then `Flo.coeff (sqExp S) = 0`! -/
theorem pair_stage0_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFloma : ∀ v, Flo.degreeOf v ≤ 1)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    (idx : Fin 12) {S : Finset (Vertex 4)}
    (hcard : 3 ≤ (S ∩ (lowerRule idx).qFinset).card)
    (htrig : 2 ≤ ((S \ (lowerRule idx).qFinset).filter fun v ↦
      v (lowerRule idx).tAxis = true).card) :
    Flo.coeff (sqExp S) = 0 := by
  classical
  obtain ⟨w, hw_ne, hrel⟩ := pair_lowerRule_relation hFloma hdef idx
  set Q := (lowerRule idx).qFinset
  have hQ4 : Q.card = 4 := by
    have hR_ok := List.all_eq_true.mp all_lowerRules_ok (lowerRule idx) (List.getElem_mem _)
    unfold checkLowerRule at hR_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_ok
    obtain ⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩ := hR_ok
    have hne01 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
    have hne02 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
    have hne03 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
    have hne12 : vtx (lowerRule idx).q1 ≠ vtx (lowerRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
    have hne13 : vtx (lowerRule idx).q1 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
    have hne23 : vtx (lowerRule idx).q2 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
    simp only [Q, LowerRule.qFinset]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
  have htrig_mono : ∀ T : Finset (Vertex 4), S \ Q ⊆ T →
      2 ≤ (T.filter fun v ↦ v (lowerRule idx).tAxis = true).card := fun T hsub ↦
    htrig.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  have hle4 : (S ∩ Q).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans hQ4.le
  rcases Nat.eq_or_lt_of_le hle4 with h4 | hlt4
  · have hQS : Q ⊆ S :=
      (Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := S) (s₂ := Q)) (by omega)) ▸
        Finset.inter_subset_left
    let v := vtx (lowerRule idx).q0
    have hvQ : v ∈ Q := by simp [Q, LowerRule.qFinset, v]
    have hvS : v ∈ S := hQS hvQ
    have hsub : S \ Q ⊆ S.erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hvQ), (Finset.mem_sdiff.mp hx).1⟩
    have h0 := hrel (S.erase v) (htrig_mono _ hsub)
    rw [Finset.sum_eq_single v] at h0
    · rw [ite_eq_right (Finset.notMem_erase v S), Finset.insert_erase hvS] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hw_ne v hvQ)
    · intro u hu huv; rw [ite_eq_left (Finset.mem_erase.mpr ⟨huv, hQS hu⟩)]
    · intro h; exact absurd hvQ h
  · have hcard3 : (S ∩ Q).card = 3 := by omega
    have hdiff1 : (Q \ S).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter Q S
      rw [Finset.inter_comm, hcard3, hQ4] at h; omega
    obtain ⟨d4, hd4_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hd4Q : d4 ∈ Q := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).1
    have hd4S : d4 ∉ S := (Finset.mem_sdiff.mp (by rw [hd4_eq]; simp)).2
    obtain ⟨a, b, c, hab, hac, hbc, hSQ_eq⟩ := Finset.card_eq_three.mp hcard3
    have haSQ : a ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have hbSQ : b ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have hcSQ : c ∈ S ∩ Q := by rw [hSQ_eq]; simp
    have haS := (Finset.mem_inter.mp haSQ).1; have haQ := (Finset.mem_inter.mp haSQ).2
    have hbS := (Finset.mem_inter.mp hbSQ).1; have hbQ := (Finset.mem_inter.mp hbSQ).2
    have hcS := (Finset.mem_inter.mp hcSQ).1; have hcQ := (Finset.mem_inter.mp hcSQ).2
    have had4 : a ≠ d4 := fun h ↦ hd4S (h ▸ haS)
    have hbd4 : b ≠ d4 := fun h ↦ hd4S (h ▸ hbS)
    have hcd4 : c ≠ d4 := fun h ↦ hd4S (h ▸ hcS)
    have hQ_eq : Q = {a, b, c, d4} := by
      have hsub : {a, b, c, d4} ⊆ Q := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({a, b, c, d4} : Finset (Vertex 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had4]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd4]), Finset.card_pair hcd4]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let U := S \ Q
    have hS_eq : S = insert a (insert b (insert c U)) := by
      ext x; simp only [U, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · intro hx; by_cases hxQ : x ∈ Q
        · have hxSQ : x ∈ S ∩ Q := Finset.mem_inter.mpr ⟨hx, hxQ⟩
          rw [hSQ_eq] at hxSQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxSQ; tauto
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hxQ⟩))
      · rintro (rfl | rfl | rfl | ⟨hx, _⟩) <;> assumption
    have hU_disj : ∀ x ∈ Q, x ∉ U := fun x hx h ↦ (Finset.mem_sdiff.mp h).2 hx
    have hrel2 : ∀ (p1 p2 p3 p4 : Vertex 4), Q = {p1, p2, p3, p4} →
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        w p3 * Flo.coeff (sqExp (insert p3 (insert p1 (insert p2 U)))) +
        w p4 * Flo.coeff (sqExp (insert p4 (insert p1 (insert p2 U)))) = 0 := by
      intro p1 p2 p3 p4 hQp h12 h13 h14 h23 h24 h34
      let T := insert p1 (insert p2 U)
      have h0 := hrel T (htrig_mono T (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
      rw [hQp, Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34] at h0
      have hp1T : p1 ∈ T := Finset.mem_insert_self _ _
      have hp2T : p2 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp3T : p3 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h13.symm, h23.symm, hU_disj p3 (by rw [hQp]; simp)⟩
      have hp4T : p4 ∉ T := by
        simp only [T, Finset.mem_insert, not_or]
        exact ⟨h14.symm, h24.symm, hU_disj p4 (by rw [hQp]; simp)⟩
      simp only [hp1T, hp2T, hp3T, hp4T, ite_true, ite_false, zero_add] at h0
      exact h0
    have hQ_acbd : Q = {a, c, b, d4} := by
      rw [hQ_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have hQ_adbc : Q = {a, d4, b, c} := by
      rw [hQ_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have heq1 := hrel2 a b c d4 hQ_eq hab hac had4 hbc hbd4 hcd4
    have heq2 := hrel2 a c b d4 hQ_acbd hac hab had4 hbc.symm hcd4 hbd4
    have heq3 := hrel2 a d4 b c hQ_adbc had4 hab hac hbd4.symm hcd4.symm hbc
    have hs_abc : insert c (insert a (insert b U)) = S := by
      rw [hS_eq]; ext x; simp only [Finset.mem_insert]
      constructor <;> (rintro (rfl | rfl | rfl | h) <;> simp [*])
    have hs_abc2 : insert b (insert a (insert c U)) = S := by
      rw [hS_eq]; ext x; simp only [Finset.mem_insert]
      constructor <;> (rintro (rfl | rfl | rfl | h) <;> simp [*])
    have hs_abd : insert d4 (insert a (insert b U)) = insert b (insert a (insert d4 U)) := by
      ext x; simp only [Finset.mem_insert]
      constructor <;> (rintro (rfl | rfl | rfl | h) <;> simp [*])
    have hs_acd : insert d4 (insert a (insert c U)) = insert c (insert a (insert d4 U)) := by
      ext x; simp only [Finset.mem_insert]
      constructor <;> (rintro (rfl | rfl | rfl | h) <;> simp [*])
    rw [hs_abc, hs_abd] at heq1; rw [hs_abc2, hs_acd] at heq2
    have h2S : (2 : K) * w b * w c * Flo.coeff (sqExp S) = 0 := by
      linear_combination w b * heq1 + w c * heq2 - w d4 * heq3
    exact (mul_eq_zero.mp h2S).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (hw_ne b hbQ)) (hw_ne c hcQ))

/-- **Signed Lowering Commutation (`δ_±`):**
Differentiating `pairDefectPlus Flo Fup = 0` along the alternating 5-cube solution `g5` gives
`pairDefectPlus (dirDeriv g4 Flo) (dirDeriv (-g4) Fup) = 0`! -/
theorem pair_signed_lowering {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    ∀ z i, pairDefectPlus (dirDeriv (g4 (R := K)) Flo) (dirDeriv (-g4 (R := K)) Fup) z i = 0 := by
  have hg5_face : ∀ (j : Fin 5) (b : Bool), ∑ v : Vertex 4, g5 (R := K) (Fin.insertNth j b v) = 0 := by
    intro j b
    have hsum_g4 : ∑ v : Vertex 4, g4 (R := K) v = 0 := by
      have hbij : ∑ v : Vertex 4, g4 (R := K) v = ∑ m : Fin 16, (((-1 : ℤ) ^ (weight (vtx m)) : ℤ) : K) := by
        refine (Fintype.sum_bijective vtx vtxEquiv.bijective _ _ fun m ↦ ?_).symm
        simp only [g4, altSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [hbij, ← Int.cast_sum]
      have h0 : ∑ m : Fin 16, (-1 : ℤ) ^ weight (vtx m) = 0 := by decide +kernel
      rw [h0, Int.cast_zero]
    cases b
    · simp only [g5_insertNth_false]; exact hsum_g4
    · simp only [g5_insertNth_true, Finset.sum_neg_distrib, hsum_g4, neg_zero]
  have hg5_lin : linSolPlus (fun v : InitialVertex 4 ↦ g5 (R := K) v.val) = g5 := by
    symm; exact linSolPlus_unique (fun _ ↦ rfl) (fun j ↦ hg5_face j false) (hg5_face 0 true)
  intro z i
  let z_g5 : InitialData 4 K := fun v ↦ g5 v.val
  let poly : Polynomial K :=
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLowerPlus z i v) + Polynomial.C (g4 v) * Polynomial.X) Flo -
     eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLowerPlus z 0 v) + Polynomial.C (g4 v) * Polynomial.X) Flo) +
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpperPlus z i v) + Polynomial.C (-g4 v) * Polynomial.X) Fup -
     eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpperPlus z 0 v) + Polynomial.C (-g4 v) * Polynomial.X) Fup)
  have hpoly_eval : ∀ t : K, poly.eval t = 0 := by
    intro t
    have hadd_sol : ∀ w : Vertex 5, linSolPlus (fun v ↦ z v + t * z_g5 v) w =
        linSolPlus z w + t * g5 w := by
      have huniq : (fun w ↦ linSolPlus z w + t * g5 w) = linSolPlus (fun v ↦ z v + t * z_g5 v) := by
        refine linSolPlus_unique (fun v ↦ by simp [z_g5, linSolPlus_initial]) (fun j ↦ ?_) ?_
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, linSolPlus_face, hg5_face j false, mul_zero, add_zero]
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, linSolPlus_face, hg5_face 0 true, mul_zero, add_zero]
      intro w; exact (congrFun huniq w).symm
    have heval_poly (P : MvPolynomial (Vertex 4) K) (a b : Vertex 4 → K) :
        Polynomial.eval t (eval₂ Polynomial.C (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) P) =
        eval (fun v ↦ a v + b v * t) P := by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p v ih => simp [ih]
    have hevL (j : Fin 5) :
        Polynomial.eval t (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLowerPlus z j v) + Polynomial.C (g4 v) * Polynomial.X) Flo) =
        eval (linLowerPlus (fun v ↦ z v + t * z_g5 v) j) Flo := by
      have harg : (fun v ↦ linLowerPlus z j v + g4 v * t) = linLowerPlus (fun v ↦ z v + t * z_g5 v) j := by
        funext v; simp only [linLowerPlus, hadd_sol, g5_insertNth_false]; ring
      rw [heval_poly, harg]
    have hevU (j : Fin 5) :
        Polynomial.eval t (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpperPlus z j v) + Polynomial.C (-g4 v) * Polynomial.X) Fup) =
        eval (linUpperPlus (fun v ↦ z v + t * z_g5 v) j) Fup := by
      have harg : (fun v ↦ linUpperPlus z j v + -g4 v * t) = linUpperPlus (fun v ↦ z v + t * z_g5 v) j := by
        funext v; simp only [linUpperPlus, hadd_sol, g5_insertNth_true]; ring
      rw [heval_poly, harg]
    simp only [poly, Polynomial.eval_add, Polynomial.eval_sub, hevL, hevU]
    exact hdef (fun v ↦ z v + t * z_g5 v) i
  have hpoly0 : poly = 0 := Polynomial.funext fun t ↦ by rw [hpoly_eval t, Polynomial.eval_zero]
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly0
  simp only [poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero,
    coeff_one_eval_add_smul] at hc1
  exact hc1

end LowerCleanRules

/-! ## 3. Degrees `d ≥ 11`: 10-line Pigeonhole proof (ZERO data, ZERO matrices!) -/

section Ge11

/-- **Degrees `d ≥ 11` Pair Injectivity (Pigeonhole Principle):**
For EVERY `d ≥ 11`, `ker D_d^pair(1,1,1,1) = 0`! -/
theorem pair_ge11_flo_eq_zero {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 11 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart d Flo = Flo)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 := by
  classical
  have hFloma : ∀ v, Flo.degreeOf v ≤ 1 := by
    rw [← hFlo]; exact fun v ↦ degreeOf_homogSqPart_le_one d Flo v
  rw [← hFlo]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcardS : S.card = d := (Finset.mem_powersetCard.mp hS).2
  -- Partition `Vertex 4` into `Q0 = {0,1,2,3}`, `Q1 = {4,5,6,7}`, `Q2 = {8,9,10,11}`, `Q3 = {12,13,14,15}`!
  let Q0 := (lowerRule 0).qFinset  -- `{0,1,2,3}` (rules 0 and 1)
  let Q1 := (lowerRule 3).qFinset  -- `{4,5,6,7}` (rule 3, tAxis=3)
  let Q2 := (lowerRule 2).qFinset  -- `{8,9,10,11}` (rule 2, tAxis=2)
  let Q3 : Finset (Vertex 4) := {vtx 12, vtx 13, vtx 14, vtx 15}
  have hcov : ∀ v : Vertex 4, v ∈ Q0 ∨ v ∈ Q1 ∨ v ∈ Q2 ∨ v ∈ Q3 := by
    intro v; rw [← vtx_vtxBit v]; generalize vtxBit v = x; revert x; decide +kernel
  have hQ3_le : (S ∩ Q3).card ≤ 4 := by
    have h4 : Q3.card ≤ 4 := by
      simp only [Q3]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    exact (Finset.card_le_card Finset.inter_subset_right).trans h4
  have hsum_ge : S.card ≤ (S ∩ Q0).card + (S ∩ Q1).card + (S ∩ Q2).card + (S ∩ Q3).card := by
    have hsub : S ⊆ ((S ∩ Q0) ∪ (S ∩ Q1)) ∪ ((S ∩ Q2) ∪ (S ∩ Q3)) := by
      intro v hv; simp only [Finset.mem_union, Finset.mem_inter]
      rcases hcov v with h | h | h | h <;> tauto
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) |>.trans (by omega))
  have hQcard_le4 (idx : Fin 12) : (lowerRule idx).qFinset.card ≤ 4 := by
    simp only [LowerRule.qFinset]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have hc0 : Flo.coeff (sqExp S) = 0 := by
    by_cases h0 : 3 ≤ (S ∩ Q0).card
    · -- `|S \ Q0| ≥ 7`, and every `v ∉ Q0` has `v 2 = true ∨ v 3 = true`!
      have hUge7 : 7 ≤ (S \ Q0).card := by
        have h := Finset.card_sdiff_add_card_inter S Q0
        have hi : (S ∩ Q0).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans (hQcard_le4 0)
        omega
      have hUcov : (S \ Q0).card ≤
          ((S \ Q0).filter fun v ↦ v (lowerRule 0).tAxis = true).card +
          ((S \ Q0).filter fun v ↦ v (lowerRule 1).tAxis = true).card := by
        have hsub : S \ Q0 ⊆ ((S \ Q0).filter fun v ↦ v (lowerRule 0).tAxis = true) ∪
            ((S \ Q0).filter fun v ↦ v (lowerRule 1).tAxis = true) := by
          intro v hv; simp only [Finset.mem_union, Finset.mem_filter]
          have hnot : v ∉ Q0 := (Finset.mem_sdiff.mp hv).2
          have hor : v (lowerRule 0).tAxis = true ∨ v (lowerRule 1).tAxis = true := by
            rw [← vtx_vtxBit v] at hnot ⊢; generalize vtxBit v = x at hnot ⊢; revert x hnot; decide +kernel
          rcases hor with ha | hb
          · exact Or.inl ⟨hv, ha⟩
          · exact Or.inr ⟨hv, hb⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases ht0 : 2 ≤ ((S \ Q0).filter fun v ↦ v (lowerRule 0).tAxis = true).card
      · exact pair_stage0_zero hFloma hdef 0 h0 ht0
      · have hQ01 : (lowerRule 1).qFinset = Q0 := by decide +kernel
        exact pair_stage0_zero hFloma hdef 1 (hQ01 ▸ h0) (by rw [hQ01]; omega)
    · by_cases h1 : 3 ≤ (S ∩ Q1).card
      · -- `|S \ Q1| ≥ 7`, and among `v ∉ Q1`, only `Q0` (size 4) has `v 3 = false`!
        have hUge7 : 7 ≤ (S \ Q1).card := by
          have h := Finset.card_sdiff_add_card_inter S Q1
          have hi : (S ∩ Q1).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans (hQcard_le4 3)
          omega
        have hbad : (S \ Q1).card ≤
            ((S \ Q1).filter fun v ↦ v (lowerRule 3).tAxis = true).card + Q0.card := by
          have hsub : S \ Q1 ⊆ ((S \ Q1).filter fun v ↦ v (lowerRule 3).tAxis = true) ∪ Q0 := by
            intro v hv; simp only [Finset.mem_union, Finset.mem_filter]
            have hnot : v ∉ Q1 := (Finset.mem_sdiff.mp hv).2
            have hor : v (lowerRule 3).tAxis = true ∨ v ∈ Q0 := by
              rw [← vtx_vtxBit v] at hnot ⊢; generalize vtxBit v = x at hnot ⊢; revert x hnot; decide +kernel
            rcases hor with ha | hb
            · exact Or.inl ⟨hv, ha⟩
            · exact Or.inr hb
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hQ0_le : Q0.card ≤ 4 := hQcard_le4 0
        exact pair_stage0_zero hFloma hdef 3 h1 (show 2 ≤ ((S \ Q1).filter fun v ↦ v (lowerRule 3).tAxis = true).card by omega)
      · have h2 : 3 ≤ (S ∩ Q2).card := by omega
        -- `|S \ Q2| ≥ 7`, and among `v ∉ Q2`, only `Q0` (size 4) has `v 2 = false`!
        have hUge7 : 7 ≤ (S \ Q2).card := by
          have h := Finset.card_sdiff_add_card_inter S Q2
          have hi : (S ∩ Q2).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans (hQcard_le4 2)
          omega
        have hbad : (S \ Q2).card ≤
            ((S \ Q2).filter fun v ↦ v (lowerRule 2).tAxis = true).card + Q0.card := by
          have hsub : S \ Q2 ⊆ ((S \ Q2).filter fun v ↦ v (lowerRule 2).tAxis = true) ∪ Q0 := by
            intro v hv; simp only [Finset.mem_union, Finset.mem_filter]
            have hnot : v ∉ Q2 := (Finset.mem_sdiff.mp hv).2
            have hor : v (lowerRule 2).tAxis = true ∨ v ∈ Q0 := by
              rw [← vtx_vtxBit v] at hnot ⊢; generalize vtxBit v = x at hnot ⊢; revert x hnot; decide +kernel
            rcases hor with ha | hb
            · exact Or.inl ⟨hv, ha⟩
            · exact Or.inr hb
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hQ0_le : Q0.card ≤ 4 := hQcard_le4 0
        exact pair_stage0_zero hFloma hdef 2 h2 (show 2 ≤ ((S \ Q2).filter fun v ↦ v (lowerRule 2).tAxis = true).card by omega)
  rw [hc0, map_zero, zero_mul]

end Ge11

/-! ## 4. Fast depth-16 `MaskTrie` pure-`Bool` verifier for `d = 5, 6, 7, 8, 9, 10` -/

section MaskTriePair

/-- Bitmask of a `Finset (Vertex 4)` (`0 ≤ mask < 65536`). -/
def maskOf (S : Finset (Vertex 4)) : ℕ :=
  ∑ v ∈ S, 1 <<< (vtxBit v).val

/-- Reconstruct a `Finset (Vertex 4)` from a 16-bit mask. -/
def finsetOfMask (m : ℕ) : Finset (Vertex 4) :=
  (Finset.univ : Finset (Fin 16)).filter (fun u ↦ m.testBit u.val) |>.image vtx

theorem mem_finsetOfMask (m : ℕ) (v : Vertex 4) :
    v ∈ finsetOfMask m ↔ m.testBit (vtxBit v).val = true := by
  classical
  simp only [finsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [vtxBit_vtx]
  · intro h; exact ⟨vtxBit v, h, vtx_vtxBit v⟩

private theorem nat_add_eq_or_of_and_zero : ∀ (n a b : ℕ), a + b ≤ n → a &&& b = 0 → a + b = a ||| b
  | 0, a, b, hle, _ => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | n + 1, a, b, hle, hand => by
    by_cases hz : a = 0 ∨ b = 0
    · rcases hz with rfl | rfl <;> simp
    · push Not at hz
      have h0 := congrArg (fun x ↦ x.testBit 0) hand
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hmod0 : a % 2 = 0 ∨ b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb] at h0 ⊢
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun x ↦ x.testBit (i + 1)) hand
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at h1
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact h1
      have ih := nat_add_eq_or_of_and_zero n (a / 2) (b / 2) (by omega) hand_div
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · simp [show (a + b) % 2 = 0 by omega, ha, hb]
        · simp [show (a + b) % 2 = 1 by omega, ha, hb]
        · simp [show (a + b) % 2 = 1 by omega, ha, hb]
        · omega
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv_add, ih, Nat.testBit_or]

private theorem testBit_sum_pow2 (S : Finset (Fin 16)) (u : Fin 16) :
    (∑ x ∈ S, 1 <<< x.val).testBit u.val = decide (u ∈ S) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (1 <<< a.val) &&& (∑ x ∈ S, 1 <<< x.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
      by_cases hia : i = a.val
      · subst hia
        have := ih a
        simp only [ha, decide_false] at this
        simp [this]
      · by_cases hle : a.val ≤ i
        · have hpos : i - a.val ≠ 0 := by omega
          have h0 : Nat.testBit 1 (i - a.val) = false := by
            cases hsub : i - a.val with
            | zero => exact absurd hsub hpos
            | succ k => simp [Nat.testBit_succ]
          simp [hle, h0]
        · simp [hle]
    rw [nat_add_eq_or_of_and_zero _ _ _ le_rfl hdisj, Nat.testBit_or, ih]
    by_cases hua : u = a
    · subst hua; simp
    · have h0 : (1 <<< a.val).testBit u.val = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : a.val ≤ u.val
        · have hpos : u.val - a.val ≠ 0 := by omega
          cases hsub : u.val - a.val with
          | zero => exact absurd hsub hpos
          | succ k => simp [hle, Nat.testBit_succ]
        · simp [hle]
      simp [h0, hua]

theorem finsetOfMask_maskOf (S : Finset (Vertex 4)) : finsetOfMask (maskOf S) = S := by
  classical
  ext v
  rw [mem_finsetOfMask]
  have hm : maskOf S = ∑ x ∈ S.image vtxBit, 1 <<< x.val := by
    unfold maskOf
    rw [Finset.sum_image (fun a _ b _ h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])]
  rw [hm, testBit_sum_pow2]
  simp only [Finset.mem_image, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, heq⟩
    have : u = v := by rw [← vtx_vtxBit u, ← vtx_vtxBit v, heq]
    rwa [← this]
  · intro hv; exact ⟨v, hv, rfl⟩

/-- Fast 4-bit nibble popcount tables encoded as 48-bit GMP `Nat` constants (3 bits per entry). -/
@[inline] def pop4 (n : ℕ) : ℕ := (155746543670344 / 8 ^ n) % 8
@[inline] def pop4Ax0 (n : ℕ) : ℕ := (79802793198144 / 8 ^ n) % 8
@[inline] def pop4Ax1 (n : ℕ) : ℕ := (80411604848640 / 8 ^ n) % 8

def _p_GlobalO1DiagCorner_PairHighDeg_countAx (m ax : ℕ) : ℕ :=
  if ax == 0 then
    pop4Ax0 (m % 16) + pop4Ax0 ((m / 16) % 16) + pop4Ax0 ((m / 256) % 16) + pop4Ax0 ((m / 4096) % 16)
  else if ax == 1 then
    pop4Ax1 (m % 16) + pop4Ax1 ((m / 16) % 16) + pop4Ax1 ((m / 256) % 16) + pop4Ax1 ((m / 4096) % 16)
  else if ax == 2 then
    pop4 ((m / 16) % 16) + pop4 ((m / 4096) % 16)
  else
    pop4 ((m / 256) % 16) + pop4 ((m / 4096) % 16)

@[inline] def b1 (m p : ℕ) : ℕ := (m / p) % 2

def _p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule (m code : ℕ) : Bool :=
  if code == 0 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 2) && Nat.ble 3 (pop4 (m % 16))
  else if code == 1 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 3) && Nat.ble 3 (pop4 (m % 16))
  else if code == 2 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 2) && Nat.ble 3 (pop4 ((m / 256) % 16))
  else if code == 3 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 3) && Nat.ble 3 (pop4 ((m / 16) % 16))
  else if code == 4 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 3) && Nat.ble 3 (b1 m 1 + b1 m 4 + b1 m 16 + b1 m 64)
  else if code == 5 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 3) && Nat.ble 3 (b1 m 2 + b1 m 8 + b1 m 32 + b1 m 128)
  else if code == 6 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 0) && Nat.ble 3 (b1 m 1 + b1 m 4 + b1 m 16 + b1 m 64)
  else if code == 7 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 0) && Nat.ble 3 (b1 m 256 + b1 m 1024 + b1 m 4096 + b1 m 16384)
  else if code == 8 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 0) && Nat.ble 3 (b1 m 1 + b1 m 16 + b1 m 256 + b1 m 4096)
  else if code == 9 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 1) && Nat.ble 3 (b1 m 1 + b1 m 16 + b1 m 256 + b1 m 4096)
  else if code == 10 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 0) && Nat.ble 3 (b1 m 4 + b1 m 64 + b1 m 1024 + b1 m 16384)
  else if code == 11 then Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx m 1) && Nat.ble 3 (b1 m 2 + b1 m 32 + b1 m 512 + b1 m 8192)
  else false

def _p_GlobalO1DiagCorner_PairHighDeg_qPow (code : ℕ) : List ℕ :=
  if code == 0 then [1, 2, 4, 8]
  else if code == 1 then [1, 2, 4, 8]
  else if code == 2 then [256, 512, 1024, 2048]
  else if code == 3 then [16, 32, 64, 128]
  else if code == 4 then [1, 4, 16, 64]
  else if code == 5 then [2, 8, 32, 128]
  else if code == 6 then [1, 4, 16, 64]
  else if code == 7 then [256, 1024, 4096, 16384]
  else if code == 8 then [1, 16, 256, 4096]
  else if code == 9 then [1, 16, 256, 4096]
  else if code == 10 then [4, 64, 1024, 16384]
  else [2, 32, 512, 8192]

def _p_GlobalO1DiagCorner_PairHighDeg_qAx (code : ℕ) : ℕ :=
  if code == 0 then 2 else if code == 1 then 3 else if code == 2 then 2
  else if code == 3 then 3 else if code == 4 then 3 else if code == 5 then 3
  else if code == 6 then 0 else if code == 7 then 0 else if code == 8 then 0
  else if code == 9 then 1 else if code == 10 then 0 else 1

def _p_GlobalO1DiagCorner_PairHighDeg_all16Pow : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768]

/-- Read the 4-bit rank (`0..15`) of mask `idx` from a depth-`k` `RTree`. -/
def rtreeGetRank : ℕ → RTree → ℕ → ℕ
  | _, .all15, _ => 15
  | 0, .leaf bits, idx => (bits / 4096 ^ idx) % 16
  | k + 1, .node l r, idx =>
    if Nat.blt idx (2 ^ (k + 4)) then rtreeGetRank k l idx else rtreeGetRank k r (idx - 2 ^ (k + 4))
  | _, _, _ => 15

/-- Read the full 12-bit packed entry (`rank + 16*u + 256*code`) of mask `idx`. -/
def rtreeGetEntry : ℕ → RTree → ℕ → ℕ
  | _, .all15, _ => 15
  | 0, .leaf bits, idx => (bits / 4096 ^ idx) % 4096
  | k + 1, .node l r, idx =>
    if Nat.blt idx (2 ^ (k + 4)) then rtreeGetEntry k l idx else rtreeGetEntry k r (idx - 2 ^ (k + 4))
  | _, _, _ => 15

def _p_GlobalO1DiagCorner_PairHighDeg_checkLowerWit (root : RTree) (T pu r code : ℕ) : Bool :=
  Nat.ble 2 (_p_GlobalO1DiagCorner_PairHighDeg_countAx T (_p_GlobalO1DiagCorner_PairHighDeg_qAx code)) &&
  (_p_GlobalO1DiagCorner_PairHighDeg_qPow code).elem pu &&
  (_p_GlobalO1DiagCorner_PairHighDeg_qPow code).all fun pw ↦
    pw == pu || (T / pw) % 2 == 1 || Nat.blt (rtreeGetRank 12 root (T + pw)) r

def _p_GlobalO1DiagCorner_PairHighDeg_checkDeltaWit (root : RTree) (T pu r : ℕ) : Bool :=
  _p_GlobalO1DiagCorner_PairHighDeg_all16Pow.all fun pw ↦
    pw == pu || (T / pw) % 2 == 1 || Nat.blt (rtreeGetRank 12 root (T + pw)) r

def _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal (root : RTree) (allowDelta requireAll : Bool) (m r u code : ℕ) : Bool :=
  if r == 0 then _p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule m code
  else if Nat.blt r 15 then
    if (m / 2 ^ u) % 2 == 1 then
      if Nat.blt code 12 then _p_GlobalO1DiagCorner_PairHighDeg_checkLowerWit root (m - 2 ^ u) (2 ^ u) r code
      else if allowDelta && code == 12 then _p_GlobalO1DiagCorner_PairHighDeg_checkDeltaWit root (m - 2 ^ u) (2 ^ u) r
      else false
    else false
  else !requireAll

def _p_GlobalO1DiagCorner_PairHighDeg_checkEntry (root : RTree) (allowDelta requireAll : Bool) (m entry : ℕ) : Bool :=
  _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal root allowDelta requireAll m (entry % 16) ((entry / 16) % 16) (entry / 256)

def _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf (root : RTree) (allowDelta requireAll : Bool) (bits base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, rem, off =>
    if rem == 0 then _p_GlobalO1DiagCorner_PairHighDeg_checkEntry root allowDelta requireAll (base + off) ((bits / 4096 ^ off) % 4096) else true
  | k + 1, rem, off =>
    (if Nat.ble rem k then _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf root allowDelta requireAll bits base k rem off else true) &&
    (if Nat.blt 0 rem then _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf root allowDelta requireAll bits base k (rem - 1) (off + 2 ^ k) else true)

def verifyRTree (root : RTree) (allowDelta requireAll : Bool) : ℕ → RTree → ℕ → ℕ → Bool
  | _, .all15, _, _ => !requireAll
  | 0, .leaf bits, rem, base => _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf root allowDelta requireAll bits base 4 rem 0
  | k + 1, .node l r, rem, base =>
    (if Nat.ble rem (k + 4) then verifyRTree root allowDelta requireAll k l rem base else true) &&
    (if Nat.blt 0 rem then verifyRTree root allowDelta requireAll k r (rem - 1) (base + 2 ^ (k + 4)) else true)
  | _, _, _, _ => false

/-! ### Bit-level arithmetic lemmas for `RTree` soundness -/

private theorem rtreeGetRank_eq_mod (k : ℕ) (t : RTree) (idx : ℕ) :
    rtreeGetRank k t idx = rtreeGetEntry k t idx % 16 := by
  induction k generalizing t idx with
  | zero =>
    cases t with
    | all15 => rfl
    | leaf bits =>
      have h1 := Nat.mod_mul_right_mod (bits / 4096 ^ idx) 16 256
      simp [rtreeGetRank, rtreeGetEntry]
    | node _ _ => rfl
  | succ k ih =>
    cases t with
    | all15 => rfl
    | leaf _ => rfl
    | node l r =>
      unfold rtreeGetRank rtreeGetEntry
      split_ifs
      · exact ih l idx
      · exact ih r (idx - 2 ^ (k + 4))

private theorem pop4_eq_card (n : Fin 16) :
    pop4 n.val = ((Finset.univ : Finset (Fin 4)).filter fun j ↦ n.val.testBit j.val).card := by
  revert n; decide +kernel

private theorem pop4Ax0_eq_card (n : Fin 16) :
    pop4Ax0 n.val = ((Finset.univ : Finset (Fin 4)).filter fun j ↦
      n.val.testBit j.val && (j.val % 2 == 1)).card := by
  revert n; decide +kernel

private theorem pop4Ax1_eq_card (n : Fin 16) :
    pop4Ax1 n.val = ((Finset.univ : Finset (Fin 4)).filter fun j ↦
      n.val.testBit j.val && Nat.ble 2 j.val).card := by
  revert n; decide +kernel

private theorem testBit_nibble (m k : ℕ) (j : Fin 4) :
    ((m / 2 ^ (4 * k)) % 16).testBit j.val = m.testBit (4 * k + j.val) := by
  have h1 : (m / 2 ^ (4 * k)) % 16 = (m >>> (4 * k)) &&& 15 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 4]
  rw [h1, Nat.testBit_and, Nat.testBit_shiftRight]
  have h15 : (15 : ℕ).testBit j.val = true := by revert j; decide +kernel
  rw [h15, Bool.and_true]

private theorem b1_eq_ite_testBit (m k : ℕ) :
    b1 m (2 ^ k) = if m.testBit k = true then 1 else 0 := by
  unfold b1
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

private theorem pop4_nibble_eq_sum_b1 (m k : ℕ) :
    pop4 ((m / 2 ^ (4 * k)) % 16) =
      b1 m (2 ^ (4 * k)) + b1 m (2 ^ (4 * k + 1)) + b1 m (2 ^ (4 * k + 2)) + b1 m (2 ^ (4 * k + 3)) := by
  rw [pop4_eq_card ⟨(m / 2 ^ (4 * k)) % 16, Nat.mod_lt _ (by decide)⟩, Finset.card_filter]
  have hcongr : (∑ j : Fin 4, if ((m / 2 ^ (4 * k)) % 16).testBit j.val = true then 1 else 0) =
      ∑ j : Fin 4, if m.testBit (4 * k + j.val) = true then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [testBit_nibble]
  rw [hcongr, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.add_zero, b1_eq_ite_testBit]

private theorem vtx_nibble_ax0 : ∀ k j : Fin 4,
    (vtx ⟨4 * k.val + j.val, by omega⟩ 0 == true) = (j.val % 2 == 1) := by decide +kernel
private theorem vtx_nibble_ax1 : ∀ k j : Fin 4,
    (vtx ⟨4 * k.val + j.val, by omega⟩ 1 == true) = Nat.ble 2 j.val := by decide +kernel
private theorem vtx_nibble_ax2 : ∀ k j : Fin 4,
    (vtx ⟨4 * k.val + j.val, by omega⟩ 2 == true) = (k.val % 2 == 1) := by decide +kernel
private theorem vtx_nibble_ax3 : ∀ k j : Fin 4,
    (vtx ⟨4 * k.val + j.val, by omega⟩ 3 == true) = Nat.ble 2 k.val := by decide +kernel

private theorem countAx_eq_card (m : ℕ) (ax : Fin 4) :
    _p_GlobalO1DiagCorner_PairHighDeg_countAx m ax.val = ((finsetOfMask m).filter fun v ↦ v ax = true).card := by
  have hcard : ((finsetOfMask m).filter fun v ↦ v ax = true).card =
      ((Finset.univ : Finset (Fin 16)).filter fun u ↦ m.testBit u.val && (vtx u ax == true)).card := by
    refine Finset.card_bij (fun v _ ↦ vtxBit v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_finsetOfMask, Finset.mem_univ, true_and,
        Bool.and_eq_true, beq_iff_eq, vtx_vtxBit] at hv ⊢
      exact hv
    · intro v1 _ v2 _ h; rw [← vtx_vtxBit v1, ← vtx_vtxBit v2, h]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hu
      exact ⟨vtx u, by simp [mem_finsetOfMask, vtxBit_vtx, hu.1, hu.2], vtxBit_vtx u⟩
  rw [hcard, Finset.card_filter]
  let e : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun p ↦ ⟨4 * p.1.val + p.2.val, by omega⟩
      invFun := fun u ↦ (⟨u.val / 4, by omega⟩, ⟨u.val % 4, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp ; omega
      right_inv := fun u ↦ by ext; simp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hblk0 (k : ℕ) :
      pop4Ax0 ((m / 2 ^ (4 * k)) % 16) =
      ∑ j : Fin 4, if (m.testBit (4 * k + j.val) && (j.val % 2 == 1)) = true then 1 else 0 := by
    rw [pop4Ax0_eq_card ⟨(m / 2 ^ (4 * k)) % 16, Nat.mod_lt _ (by decide)⟩, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [testBit_nibble]
  have hblk1 (k : ℕ) :
      pop4Ax1 ((m / 2 ^ (4 * k)) % 16) =
      ∑ j : Fin 4, if (m.testBit (4 * k + j.val) && Nat.ble 2 j.val) = true then 1 else 0 := by
    rw [pop4Ax1_eq_card ⟨(m / 2 ^ (4 * k)) % 16, Nat.mod_lt _ (by decide)⟩, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [testBit_nibble]
  have hblk (k : ℕ) :
      pop4 ((m / 2 ^ (4 * k)) % 16) =
      ∑ j : Fin 4, if m.testBit (4 * k + j.val) = true then 1 else 0 := by
    rw [pop4_eq_card ⟨(m / 2 ^ (4 * k)) % 16, Nat.mod_lt _ (by decide)⟩, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [testBit_nibble]
  have hm0 : m % 16 = (m / 2 ^ (4 * 0)) % 16 := by simp
  have hm1 : (m / 16) % 16 = (m / 2 ^ (4 * 1)) % 16 := by norm_num
  have hm2 : (m / 256) % 16 = (m / 2 ^ (4 * 2)) % 16 := by norm_num
  have hm3 : (m / 4096) % 16 = (m / 2 ^ (4 * 3)) % 16 := by norm_num
  have h0_def : _p_GlobalO1DiagCorner_PairHighDeg_countAx m 0 = pop4Ax0 (m % 16) + pop4Ax0 ((m / 16) % 16) + pop4Ax0 ((m / 256) % 16) + pop4Ax0 ((m / 4096) % 16) := rfl
  have h1_def : _p_GlobalO1DiagCorner_PairHighDeg_countAx m 1 = pop4Ax1 (m % 16) + pop4Ax1 ((m / 16) % 16) + pop4Ax1 ((m / 256) % 16) + pop4Ax1 ((m / 4096) % 16) := rfl
  have h2_def : _p_GlobalO1DiagCorner_PairHighDeg_countAx m 2 = pop4 ((m / 16) % 16) + pop4 ((m / 4096) % 16) := rfl
  have h3_def : _p_GlobalO1DiagCorner_PairHighDeg_countAx m 3 = pop4 ((m / 256) % 16) + pop4 ((m / 4096) % 16) := rfl
  fin_cases ax
  · change _p_GlobalO1DiagCorner_PairHighDeg_countAx m 0 = ∑ k : Fin 4, ∑ j : Fin 4, if (m.testBit (4 * k.val + j.val) && (vtx ⟨4 * k.val + j.val, by omega⟩ 0 == true)) = true then 1 else 0
    simp_rw [vtx_nibble_ax0]
    rw [h0_def, hm0, hm1, hm2, hm3, hblk0 0, hblk0 1, hblk0 2, hblk0 3]
    conv_rhs => rw [Fin.sum_univ_four]
    rfl
  · change _p_GlobalO1DiagCorner_PairHighDeg_countAx m 1 = ∑ k : Fin 4, ∑ j : Fin 4, if (m.testBit (4 * k.val + j.val) && (vtx ⟨4 * k.val + j.val, by omega⟩ 1 == true)) = true then 1 else 0
    simp_rw [vtx_nibble_ax1]
    rw [h1_def, hm0, hm1, hm2, hm3, hblk1 0, hblk1 1, hblk1 2, hblk1 3]
    conv_rhs => rw [Fin.sum_univ_four]
    rfl
  · change _p_GlobalO1DiagCorner_PairHighDeg_countAx m 2 = ∑ k : Fin 4, ∑ j : Fin 4, if (m.testBit (4 * k.val + j.val) && (vtx ⟨4 * k.val + j.val, by omega⟩ 2 == true)) = true then 1 else 0
    simp_rw [vtx_nibble_ax2]
    rw [h2_def, hm1, hm3, hblk 1, hblk 3]
    conv_rhs => rw [Fin.sum_univ_four]
    simp
  · change _p_GlobalO1DiagCorner_PairHighDeg_countAx m 3 = ∑ k : Fin 4, ∑ j : Fin 4, if (m.testBit (4 * k.val + j.val) && (vtx ⟨4 * k.val + j.val, by omega⟩ 3 == true)) = true then 1 else 0
    simp_rw [vtx_nibble_ax3]
    rw [h3_def, hm2, hm3, hblk 2, hblk 3]
    conv_rhs => rw [Fin.sum_univ_four]
    simp

private theorem lowerRule_qFinset_disjoint_tAxis (idx : Fin 12) (v : Vertex 4)
    (hv : v ∈ (lowerRule idx).qFinset) : v (lowerRule idx).tAxis = false := by
  revert idx v; decide +kernel

private theorem qFinset_inter_card (m : ℕ) (idx : Fin 12) :
    (finsetOfMask m ∩ (lowerRule idx).qFinset).card =
      b1 m (2 ^ (lowerRule idx).q0.val) + b1 m (2 ^ (lowerRule idx).q1.val) +
      b1 m (2 ^ (lowerRule idx).q2.val) + b1 m (2 ^ (lowerRule idx).q3.val) := by
  have hR_ok := List.all_eq_true.mp all_lowerRules_ok (lowerRule idx) (List.getElem_mem _)
  unfold checkLowerRule at hR_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_ok
  obtain ⟨⟨⟨⟨_, h01⟩, h12⟩, h23⟩, _⟩ := hR_ok
  have hne01 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q1 := vtx_injective.ne (ne_of_lt h01)
  have hne02 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans h01 h12))
  have hne03 : vtx (lowerRule idx).q0 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
  have hne12 : vtx (lowerRule idx).q1 ≠ vtx (lowerRule idx).q2 := vtx_injective.ne (ne_of_lt h12)
  have hne13 : vtx (lowerRule idx).q1 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans h12 h23))
  have hne23 : vtx (lowerRule idx).q2 ≠ vtx (lowerRule idx).q3 := vtx_injective.ne (ne_of_lt h23)
  have heq : finsetOfMask m ∩ (lowerRule idx).qFinset =
      (lowerRule idx).qFinset.filter (· ∈ finsetOfMask m) := by
    ext v; simp [and_comm]
  rw [heq, Finset.card_filter, LowerRule.qFinset,
      Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
  simp only [mem_finsetOfMask, vtxBit_vtx, b1_eq_ite_testBit]
  ring

private theorem checkS0Rule_sound {m code : ℕ} (h : _p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule m code = true) :
    ∃ idx : Fin 12,
      3 ≤ (finsetOfMask m ∩ (lowerRule idx).qFinset).card ∧
      2 ≤ ((finsetOfMask m \ (lowerRule idx).qFinset).filter fun v ↦
        v (lowerRule idx).tAxis = true).card := by
  have hfilt (idx : Fin 12) :
      ((finsetOfMask m \ (lowerRule idx).qFinset).filter fun v ↦ v (lowerRule idx).tAxis = true) =
      (finsetOfMask m).filter fun v ↦ v (lowerRule idx).tAxis = true := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hm, _⟩, ht⟩; exact ⟨hm, ht⟩
    · rintro ⟨hm, ht⟩
      refine ⟨⟨hm, fun hvQ ↦ ?_⟩, ht⟩
      have := lowerRule_qFinset_disjoint_tAxis idx v hvQ
      rw [ht] at this; exact Bool.noConfusion this
  have hstep (idx : Fin 12)
      (h1 : 2 ≤ _p_GlobalO1DiagCorner_PairHighDeg_countAx m (lowerRule idx).tAxis.val)
      (h2 : 3 ≤ b1 m (2 ^ (lowerRule idx).q0.val) + b1 m (2 ^ (lowerRule idx).q1.val) +
          b1 m (2 ^ (lowerRule idx).q2.val) + b1 m (2 ^ (lowerRule idx).q3.val)) :
      ∃ i : Fin 12,
        3 ≤ (finsetOfMask m ∩ (lowerRule i).qFinset).card ∧
        2 ≤ ((finsetOfMask m \ (lowerRule i).qFinset).filter fun v ↦ v (lowerRule i).tAxis = true).card := by
    refine ⟨idx, ?_, ?_⟩
    · rwa [qFinset_inter_card]
    · rw [hfilt, ← countAx_eq_card]; exact h1
  have hp0 : pop4 (m % 16) = b1 m 1 + b1 m 2 + b1 m 4 + b1 m 8 := by
    simpa using pop4_nibble_eq_sum_b1 m 0
  have hp1 : pop4 ((m / 16) % 16) = b1 m 16 + b1 m 32 + b1 m 64 + b1 m 128 := by
    simpa [show (2 ^ (4 * 1) : ℕ) = 16 by norm_num] using pop4_nibble_eq_sum_b1 m 1
  have hp2 : pop4 ((m / 256) % 16) = b1 m 256 + b1 m 512 + b1 m 1024 + b1 m 2048 := by
    simpa [show (2 ^ (4 * 2) : ℕ) = 256 by norm_num] using pop4_nibble_eq_sum_b1 m 2
  rcases Nat.lt_or_ge code 12 with hlt | hge
  · interval_cases code
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, hp0] at h; exact hstep 0 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (1 : ℕ) == 0 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, hp0] at h; exact hstep 1 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (2 : ℕ) == 0 ↔ False by decide, show (2 : ℕ) == 1 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, hp2] at h; exact hstep 2 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (3 : ℕ) == 0 ↔ False by decide, show (3 : ℕ) == 1 ↔ False by decide, show (3 : ℕ) == 2 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, hp1] at h; exact hstep 3 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (4 : ℕ) == 0 ↔ False by decide, show (4 : ℕ) == 1 ↔ False by decide, show (4 : ℕ) == 2 ↔ False by decide, show (4 : ℕ) == 3 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 4 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (5 : ℕ) == 0 ↔ False by decide, show (5 : ℕ) == 1 ↔ False by decide, show (5 : ℕ) == 2 ↔ False by decide, show (5 : ℕ) == 3 ↔ False by decide, show (5 : ℕ) == 4 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 5 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (6 : ℕ) == 0 ↔ False by decide, show (6 : ℕ) == 1 ↔ False by decide, show (6 : ℕ) == 2 ↔ False by decide, show (6 : ℕ) == 3 ↔ False by decide, show (6 : ℕ) == 4 ↔ False by decide, show (6 : ℕ) == 5 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 6 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (7 : ℕ) == 0 ↔ False by decide, show (7 : ℕ) == 1 ↔ False by decide, show (7 : ℕ) == 2 ↔ False by decide, show (7 : ℕ) == 3 ↔ False by decide, show (7 : ℕ) == 4 ↔ False by decide, show (7 : ℕ) == 5 ↔ False by decide, show (7 : ℕ) == 6 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 7 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (8 : ℕ) == 0 ↔ False by decide, show (8 : ℕ) == 1 ↔ False by decide, show (8 : ℕ) == 2 ↔ False by decide, show (8 : ℕ) == 3 ↔ False by decide, show (8 : ℕ) == 4 ↔ False by decide, show (8 : ℕ) == 5 ↔ False by decide, show (8 : ℕ) == 6 ↔ False by decide, show (8 : ℕ) == 7 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 8 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (9 : ℕ) == 0 ↔ False by decide, show (9 : ℕ) == 1 ↔ False by decide, show (9 : ℕ) == 2 ↔ False by decide, show (9 : ℕ) == 3 ↔ False by decide, show (9 : ℕ) == 4 ↔ False by decide, show (9 : ℕ) == 5 ↔ False by decide, show (9 : ℕ) == 6 ↔ False by decide, show (9 : ℕ) == 7 ↔ False by decide, show (9 : ℕ) == 8 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 9 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (10 : ℕ) == 0 ↔ False by decide, show (10 : ℕ) == 1 ↔ False by decide, show (10 : ℕ) == 2 ↔ False by decide, show (10 : ℕ) == 3 ↔ False by decide, show (10 : ℕ) == 4 ↔ False by decide, show (10 : ℕ) == 5 ↔ False by decide, show (10 : ℕ) == 6 ↔ False by decide, show (10 : ℕ) == 7 ↔ False by decide, show (10 : ℕ) == 8 ↔ False by decide, show (10 : ℕ) == 9 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 10 h.1 h.2
    · simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, show (11 : ℕ) == 0 ↔ False by decide, show (11 : ℕ) == 1 ↔ False by decide, show (11 : ℕ) == 2 ↔ False by decide, show (11 : ℕ) == 3 ↔ False by decide, show (11 : ℕ) == 4 ↔ False by decide, show (11 : ℕ) == 5 ↔ False by decide, show (11 : ℕ) == 6 ↔ False by decide, show (11 : ℕ) == 7 ↔ False by decide, show (11 : ℕ) == 8 ↔ False by decide, show (11 : ℕ) == 9 ↔ False by decide, show (11 : ℕ) == 10 ↔ False by decide, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h; exact hstep 11 h.1 h.2
  · have hne (k : ℕ) (hk : k < 12) : (code == k) = false := beq_false_of_ne (by omega)
    simp only [_p_GlobalO1DiagCorner_PairHighDeg_checkS0Rule, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega),
      hne 9 (by omega), hne 10 (by omega), hne 11 (by omega), Bool.false_eq_true, ↓reduceIte] at h

private theorem finsetOfMask_or_single (T : ℕ) (u : Fin 16) :
    finsetOfMask (T ||| (1 <<< u.val)) = insert (vtx u) (finsetOfMask T) := by
  ext v
  simp only [Finset.mem_insert, mem_finsetOfMask, Nat.testBit_or, Bool.or_eq_true]
  have h1 : (1 <<< u.val).testBit (vtxBit v).val = true ↔ v = vtx u := by
    have hbit : ∀ (a b : Fin 16), (1 <<< a.val).testBit b.val = decide (a = b) := by decide +kernel
    rw [hbit u (vtxBit v), decide_eq_true_eq]
    constructor
    · intro h; rw [← vtx_vtxBit v, ← h]
    · rintro rfl; rw [vtxBit_vtx]
  rw [h1, or_comm]

private theorem or_single_lt {T : ℕ} (hT : T < 65536) (u : Fin 16) :
    (T ||| (1 <<< u.val)) < 65536 := by
  have hpow : (1 <<< u.val) < 2 ^ 16 := by revert u; decide +kernel
  exact Nat.or_lt_two_pow (n := 16) hT hpow

private theorem add_pow2_eq_or {s k : ℕ} (hk : s.testBit k = false) :
    s + 2 ^ k = s ||| (1 <<< k) := by
  have hpow : (1 <<< k : ℕ) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hpow]
  refine nat_add_eq_or_of_and_zero _ _ _ le_rfl ?_
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hjk : k = j
  · subst hjk; simp [hk]
  · simp [hjk]

private theorem pow2_le_of_testBit {m u : ℕ} (h : m.testBit u = true) : 2 ^ u ≤ m := by
  by_contra hlt
  have hlt' : m < 2 ^ u := Nat.lt_of_not_ge hlt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt'] at h
  exact Bool.noConfusion h

private theorem testBit_sub_pow2_self {m u : ℕ} (h : m.testBit u = true) :
    (m - 2 ^ u).testBit u = false := by
  have hle : 2 ^ u ≤ m := pow2_le_of_testBit h
  have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
  have hdiv : (m - 2 ^ u) / 2 ^ u = m / 2 ^ u - 1 := by
    have h1 : (m - 2 ^ u + 2 ^ u) / 2 ^ u = (m - 2 ^ u) / 2 ^ u + 1 := Nat.add_div_right _ hpos
    rw [Nat.sub_add_cancel hle] at h1
    exact Nat.eq_sub_of_add_eq h1.symm
  have hmod1 : (m / 2 ^ u) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ u) with h0 | h1
    · rw [h0] at h; exact Bool.noConfusion h
    · exact h1
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
  have hmod0 : (m / 2 ^ u - 1) % 2 = 0 := by omega
  rw [hmod0]; rfl

private theorem testBit_sub_pow2_lt {m k j : ℕ} (hle : 2 ^ k ≤ m) (hjk : j < k) :
    (m - 2 ^ k).testBit j = m.testBit j := by
  have hdvd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  have hmod : (m - 2 ^ k) % 2 ^ (j + 1) = m % 2 ^ (j + 1) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_le : 2 ^ (j + 1) * q ≤ m := hq ▸ hle
    have h1 := Nat.add_mul_mod_self_left (m - 2 ^ (j + 1) * q) (2 ^ (j + 1)) q
    rw [Nat.sub_add_cancel hq_le] at h1
    rw [hq, h1]
  have htb : ∀ x : ℕ, x.testBit j = (x % 2 ^ (j + 1)).testBit j := fun x ↦ by
    rw [Nat.testBit_mod_two_pow]; simp [Nat.lt_succ_self j]
  rw [htb (m - 2 ^ k), htb m, hmod]

private theorem verifyLeaf_spec (root : RTree) (allowDelta requireAll : Bool) (bits base : ℕ)
    (k rem off : ℕ) (hchk : _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf root allowDelta requireAll bits base k rem off = true)
    (m : ℕ) (hhi : ∀ j, k ≤ j → m.testBit j = off.testBit j)
    (hlo : ∀ j < k, off.testBit j = false)
    (hcnt : ((Finset.range k).filter fun j ↦ m.testBit j).card = rem) :
    _p_GlobalO1DiagCorner_PairHighDeg_checkEntry root allowDelta requireAll (base + m) ((bits / 4096 ^ m) % 4096) = true := by
  induction k generalizing rem off with
  | zero =>
    have hrem0 : rem = 0 := by simpa using hcnt.symm
    subst hrem0
    have hmeq : m = off := Nat.eq_of_testBit_eq fun j ↦ hhi j (Nat.zero_le j)
    subst hmeq
    simpa [_p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf] using hchk
  | succ k ih =>
    unfold _p_GlobalO1DiagCorner_PairHighDeg_verifyLeaf at hchk
    simp only [Bool.and_eq_true] at hchk
    have hcard_split : ((Finset.range (k + 1)).filter fun j ↦ m.testBit j).card =
        ((Finset.range k).filter fun j ↦ m.testBit j).card + (if m.testBit k then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    by_cases hmk : m.testBit k = true
    · have hpos : 0 < rem := by simp only [hmk, ↓reduceIte] at hcard_split; omega
      have h2 := hchk.2
      rw [ite_eq_left (Nat.blt_eq.mpr hpos)] at h2
      have hoff_k : off.testBit k = false := hlo k (Nat.lt_succ_self k)
      have hoff_add : off + 2 ^ k = off ||| (1 <<< k) := add_pow2_eq_or hoff_k
      refine ih (rem - 1) (off + 2 ^ k) h2 ?_ ?_ ?_
      · intro j hj
        rw [hoff_add]
        by_cases hjk : j = k
        · subst hjk; rw [hmk, Nat.testBit_or, Nat.testBit_shiftLeft]; simp
        · rw [hhi j (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1 : Nat.testBit 1 (j - k) = false := by
            cases hsub : j - k with
            | zero => omega
            | succ r => simp [Nat.testBit_succ]
          simp [show k ≤ j by omega, h1]
      · intro j hj
        rw [hoff_add]
        simp [Nat.testBit_or, hlo j (by omega), Nat.testBit_shiftLeft, show ¬(k ≤ j) by omega]
      · simp only [hmk, ↓reduceIte] at hcard_split; omega
    · have hmkf : m.testBit k = false := Bool.eq_false_iff.mpr hmk
      have hle : rem ≤ k := by
        simp only [hmkf, Bool.false_eq_true, ↓reduceIte, add_zero] at hcard_split
        have := (Finset.card_filter_le (Finset.range k) (fun j ↦ m.testBit j)).trans_eq (Finset.card_range k)
        omega
      have h1 := hchk.1
      rw [ite_eq_left (Nat.ble_eq.mpr hle)] at h1
      refine ih rem off h1 ?_ (fun j hj ↦ hlo j (by omega)) ?_
      · intro j hj
        by_cases hjk : j = k
        · rw [hjk, hmkf, hlo k (Nat.lt_succ_self k)]
        · exact hhi j (by omega)
      · simp only [hmkf, Bool.false_eq_true, ↓reduceIte, add_zero] at hcard_split; omega

private theorem verifyRTree_spec (root : RTree) (allowDelta requireAll : Bool) :
    ∀ (k : ℕ) (sub : RTree) (rem base : ℕ),
      verifyRTree root allowDelta requireAll k sub rem base = true →
      ∀ m : ℕ, m < 2 ^ (k + 4) →
      ((Finset.range (k + 4)).filter fun j ↦ m.testBit j).card = rem →
      _p_GlobalO1DiagCorner_PairHighDeg_checkEntry root allowDelta requireAll (base + m) (rtreeGetEntry k sub m) = true
  | 0, .all15, rem, base, hchk, m, _, _ => by
    unfold verifyRTree at hchk
    simp [rtreeGetEntry, _p_GlobalO1DiagCorner_PairHighDeg_checkEntry, _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal, hchk]
  | 0, .leaf bits, rem, base, hchk, m, hm, hcnt => by
    unfold verifyRTree at hchk
    unfold rtreeGetEntry
    refine verifyLeaf_spec root allowDelta requireAll bits base 4 rem 0 hchk m ?_ (fun _ _ ↦ by simp) hcnt
    intro j hj
    have hlt : m < 2 ^ j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hj)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; simp
  | 0, .node _ _, _, _, hchk, _, _, _ => by simp [verifyRTree] at hchk
  | k + 1, .all15, rem, base, hchk, m, _, _ => by
    unfold verifyRTree at hchk
    simp [rtreeGetEntry, _p_GlobalO1DiagCorner_PairHighDeg_checkEntry, _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal, hchk]
  | k + 1, .leaf _, _, _, hchk, _, _, _ => by simp [verifyRTree] at hchk
  | k + 1, .node l r, rem, base, hchk, m, hm, hcnt => by
    unfold verifyRTree at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold rtreeGetEntry
    have hpow_split : 2 ^ (k + 1 + 4) = 2 ^ (k + 4) + 2 ^ (k + 4) := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring
    have hcard_split : ((Finset.range (k + 1 + 4)).filter fun j ↦ m.testBit j).card =
        ((Finset.range (k + 4)).filter fun j ↦ m.testBit j).card + (if m.testBit (k + 4) then 1 else 0) := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    by_cases hlt : m < 2 ^ (k + 4)
    · rw [ite_eq_left (Nat.blt_eq.mpr hlt)]
      have hmkf : m.testBit (k + 4) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      have hle : rem ≤ k + 4 := by
        rw [hmkf] at hcard_split
        have := (Finset.card_filter_le (Finset.range (k + 4)) (fun j ↦ m.testBit j)).trans_eq (Finset.card_range (k + 4))
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcard_split
        omega
      have h1 := hchk.1
      rw [ite_eq_left (Nat.ble_eq.mpr hle)] at h1
      exact verifyRTree_spec root allowDelta requireAll k l rem base h1 m hlt (by
        simp only [hmkf, Bool.false_eq_true, ↓reduceIte, add_zero] at hcard_split; omega)
    · have hge : 2 ^ (k + 4) ≤ m := Nat.le_of_not_lt hlt
      have hbltf : Nat.blt m (2 ^ (k + 4)) = false := by
        cases hb : Nat.blt m (2 ^ (k + 4))
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hlt
      rw [ite_eq_right (by simp [hbltf])]
      have hdiv1 : m / 2 ^ (k + 4) = 1 := by
        have hlt2 : m < 2 * 2 ^ (k + 4) := by omega
        have hpos : 0 < 2 ^ (k + 4) := Nat.two_pow_pos _
        have hle1 : 1 ≤ m / 2 ^ (k + 4) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have hlt2' : m / 2 ^ (k + 4) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      have hmkt : m.testBit (k + 4) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
      have hpos : 0 < rem := by simp only [hmkt, ↓reduceIte] at hcard_split; omega
      have h2 := hchk.2
      rw [ite_eq_left (Nat.blt_eq.mpr hpos)] at h2
      have hcnt' : ((Finset.range (k + 4)).filter fun j ↦ (m - 2 ^ (k + 4)).testBit j).card = rem - 1 := by
        have heq : ((Finset.range (k + 4)).filter fun j ↦ (m - 2 ^ (k + 4)).testBit j) =
            ((Finset.range (k + 4)).filter fun j ↦ m.testBit j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, hb⟩; exact ⟨hj, (testBit_sub_pow2_lt hge hj).symm ▸ hb⟩
          · rintro ⟨hj, hb⟩; exact ⟨hj, (testBit_sub_pow2_lt hge hj).symm ▸ hb⟩
        rw [heq]
        simp only [hmkt, ↓reduceIte] at hcard_split
        omega
      have hres := verifyRTree_spec root allowDelta requireAll k r (rem - 1) (base + 2 ^ (k + 4)) h2
        (m - 2 ^ (k + 4)) (by omega) hcnt'
      rwa [show base + 2 ^ (k + 4) + (m - 2 ^ (k + 4)) = base + m by omega] at hres

private theorem card_range16_eq_card_finsetOfMask (m : ℕ) :
    ((Finset.range 16).filter fun j ↦ m.testBit j).card = (finsetOfMask m).card := by
  have hbij : ((Finset.range 16).filter fun j ↦ m.testBit j).card =
      ((Finset.univ : Finset (Fin 16)).filter fun u ↦ m.testBit u.val).card := by
    symm
    refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
      exact ⟨u.isLt, hu⟩
    · intro u1 _ u2 _ h; exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
  rw [hbij, ← Finset.card_image_of_injective _ vtx_injective]
  rfl

private theorem qPow_elem_iff (idx : Fin 12) (v : Fin 16) :
    (_p_GlobalO1DiagCorner_PairHighDeg_qPow idx.val).elem (2 ^ v.val) = decide (vtx v ∈ (lowerRule idx).qFinset) := by
  revert idx v; decide +kernel

private theorem qAx_eq_tAxis (idx : Fin 12) :
    _p_GlobalO1DiagCorner_PairHighDeg_qAx idx.val = (lowerRule idx).tAxis.val := by
  revert idx; decide +kernel

private theorem all16Pow_mem (v : Fin 16) : 2 ^ v.val ∈ _p_GlobalO1DiagCorner_PairHighDeg_all16Pow := by
  revert v; decide +kernel

private theorem verifyRTree_rank_sound {K : Type*} [Field K] [CharZero K]
    (root : RTree) (d : ℕ) (allowDelta requireAll : Bool)
    (hver : verifyRTree root allowDelta requireAll 12 root d 0 = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFloma : ∀ v, Flo.degreeOf v ≤ 1)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    (hdelta : allowDelta = true → ∀ T : Finset (Vertex 4),
      ∑ v : Vertex 4, (if v ∈ T then 0 else g4 (R := K) v * Flo.coeff (sqExp (insert v T))) = 0) :
    ∀ (r : ℕ), r < 15 → ∀ m : ℕ, m < 65536 → (finsetOfMask m).card = d →
      rtreeGetRank 12 root m = r → Flo.coeff (sqExp (finsetOfMask m)) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr15 m hm hcard hrank
    have hchk : _p_GlobalO1DiagCorner_PairHighDeg_checkEntry root allowDelta requireAll m (rtreeGetEntry 12 root m) = true := by
      have hcnt : ((Finset.range (12 + 4)).filter fun j ↦ m.testBit j).card = d := by
        rw [show 12 + 4 = 16 by norm_num, card_range16_eq_card_finsetOfMask, hcard]
      simpa using verifyRTree_spec root allowDelta requireAll 12 root d 0 hver m (by norm_num; exact hm) hcnt
    unfold _p_GlobalO1DiagCorner_PairHighDeg_checkEntry _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal at hchk
    rw [← rtreeGetRank_eq_mod, hrank] at hchk
    set u := (rtreeGetEntry 12 root m / 16) % 16
    set code := rtreeGetEntry 12 root m / 256
    by_cases hr0 : r = 0
    · subst hr0
      simp only [beq_self_eq_true, ↓reduceIte] at hchk
      obtain ⟨idx, h1, h2⟩ := checkS0Rule_sound hchk
      exact pair_stage0_zero hFloma hdef idx h1 h2
    · have hr0f : (r == 0) = false := beq_false_of_ne hr0
      simp only [hr0f, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq.mpr hr15] at hchk
      split_ifs at hchk with hm_bit hcode12 hdel
      · -- Lower-only clean rule `idx = ⟨code, _⟩`!
        have hc12 : code < 12 := Nat.blt_eq.mp hcode12
        set idx : Fin 12 := ⟨code, hc12⟩
        have hu16 : u < 16 := Nat.mod_lt _ (by decide)
        set uf : Fin 16 := ⟨u, hu16⟩
        have hm_tb : m.testBit u = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
          exact beq_iff_eq.mp hm_bit ▸ rfl
        set T := m - 2 ^ u
        have hle_u : 2 ^ u ≤ m := pow2_le_of_testBit hm_tb
        have hT_lt : T < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
        have hT_tb : T.testBit u = false := testBit_sub_pow2_self hm_tb
        have hTm : T + 2 ^ u = m := Nat.sub_add_cancel hle_u
        have hm_ins : finsetOfMask m = insert (vtx uf) (finsetOfMask T) := by
          rw [← hTm, add_pow2_eq_or hT_tb]; exact finsetOfMask_or_single T uf
        have hu_notT : vtx uf ∉ finsetOfMask T := by
          rw [mem_finsetOfMask, vtxBit_vtx, hT_tb]; exact Bool.false_ne_true
        have hT_card : (finsetOfMask T).card + 1 = d := by
          rw [hm_ins, Finset.card_insert_of_notMem hu_notT] at hcard; exact hcard
        unfold _p_GlobalO1DiagCorner_PairHighDeg_checkLowerWit at hchk
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, Nat.blt_eq] at hchk
        obtain ⟨⟨htrig, hu_elem⟩, hall⟩ := hchk
        rw [qAx_eq_tAxis idx, countAx_eq_card] at htrig
        have hu_memQ : vtx uf ∈ (lowerRule idx).qFinset := by
          have := qPow_elem_iff idx uf
          rw [hu_elem] at this
          exact of_decide_eq_true this.symm
        obtain ⟨w, hw_ne, hrel⟩ := pair_lowerRule_relation hFloma hdef idx
        have h0 := hrel (finsetOfMask T) htrig
        rw [Finset.sum_eq_single (vtx uf)] at h0
        · rw [ite_eq_right hu_notT, ← hm_ins] at h0
          exact (mul_eq_zero.mp h0).resolve_left (hw_ne (vtx uf) hu_memQ)
        · intro v hvQ hvu
          by_cases hvT : v ∈ finsetOfMask T
          · rw [ite_eq_left hvT]
          · rw [ite_eq_right hvT]
            have hv_tb : T.testBit (vtxBit v).val = false := by
              cases h : T.testBit (vtxBit v).val
              · rfl
              · exact absurd ((mem_finsetOfMask T v).mpr h) hvT
            have hpw_mem : 2 ^ (vtxBit v).val ∈ _p_GlobalO1DiagCorner_PairHighDeg_qPow code := by
              have h1 := qPow_elem_iff idx (vtxBit v)
              rw [vtx_vtxBit, decide_eq_true hvQ] at h1
              exact of_decide_eq_true (List.elem_eq_mem (as := _p_GlobalO1DiagCorner_PairHighDeg_qPow code) (a := 2 ^ (vtxBit v).val) ▸ h1)
            have hpw_ne : 2 ^ (vtxBit v).val ≠ 2 ^ u := by
              intro hpow
              have heq_val : (vtxBit v).val = u := Nat.pow_right_injective (by norm_num) hpow
              exact hvu (by rw [← vtx_vtxBit v]; congr 1; exact Fin.ext heq_val)
            have hdiv_ne : (T / 2 ^ (vtxBit v).val) % 2 ≠ 1 := by
              intro h1
              have : T.testBit (vtxBit v).val = true := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, h1]; rfl
              rw [hv_tb] at this; exact Bool.noConfusion this
            have hlt_r : rtreeGetRank 12 root (T + 2 ^ (vtxBit v).val) < r := by
              rcases hall _ hpw_mem with (h1 | h2) | h3
              · exact absurd h1 hpw_ne
              · exact absurd h2 hdiv_ne
              · exact h3
            have hadd_eq : T + 2 ^ (vtxBit v).val = T ||| (1 <<< (vtxBit v).val) := add_pow2_eq_or hv_tb
            have hadd_lt : T + 2 ^ (vtxBit v).val < 65536 := hadd_eq ▸ or_single_lt hT_lt (vtxBit v)
            have hadd_set : finsetOfMask (T + 2 ^ (vtxBit v).val) = insert v (finsetOfMask T) := by
              rw [hadd_eq, finsetOfMask_or_single, vtx_vtxBit]
            have hadd_card : (finsetOfMask (T + 2 ^ (vtxBit v).val)).card = d := by
              rw [hadd_set, Finset.card_insert_of_notMem hvT, hT_card]
            have hcz := ih _ hlt_r (lt_trans hlt_r hr15) _ hadd_lt hadd_card rfl
            rw [hadd_set] at hcz
            rw [hcz, mul_zero]
        · intro h; exact absurd hu_memQ h
      · -- Signed lowering `δ_± = 0` step (`allowDelta = true`, `code = 12`)!
        have hallow : allowDelta = true := (Bool.and_eq_true _ _ ▸ hdel).1
        have hu16 : u < 16 := Nat.mod_lt _ (by decide)
        set uf : Fin 16 := ⟨u, hu16⟩
        have hm_tb : m.testBit u = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
          exact beq_iff_eq.mp hm_bit ▸ rfl
        set T := m - 2 ^ u
        have hle_u : 2 ^ u ≤ m := pow2_le_of_testBit hm_tb
        have hT_lt : T < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
        have hT_tb : T.testBit u = false := testBit_sub_pow2_self hm_tb
        have hTm : T + 2 ^ u = m := Nat.sub_add_cancel hle_u
        have hm_ins : finsetOfMask m = insert (vtx uf) (finsetOfMask T) := by
          rw [← hTm, add_pow2_eq_or hT_tb]; exact finsetOfMask_or_single T uf
        have hu_notT : vtx uf ∉ finsetOfMask T := by
          rw [mem_finsetOfMask, vtxBit_vtx, hT_tb]; exact Bool.false_ne_true
        have hT_card : (finsetOfMask T).card + 1 = d := by
          rw [hm_ins, Finset.card_insert_of_notMem hu_notT] at hcard; exact hcard
        unfold _p_GlobalO1DiagCorner_PairHighDeg_checkDeltaWit at hchk
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hchk
        have h0 := hdelta hallow (finsetOfMask T)
        rw [Finset.sum_eq_single (vtx uf)] at h0
        · rw [ite_eq_right hu_notT, ← hm_ins] at h0
          have hg_ne : g4 (R := K) (vtx uf) ≠ 0 := by
            intro hz
            have hsq : g4 (R := K) (vtx uf) * g4 (vtx uf) = 1 := altSign_sq (vtx uf)
            rw [hz, zero_mul] at hsq; exact zero_ne_one hsq
          exact (mul_eq_zero.mp h0).resolve_left hg_ne
        · intro v _ hvu
          by_cases hvT : v ∈ finsetOfMask T
          · rw [ite_eq_left hvT]
          · rw [ite_eq_right hvT]
            have hv_tb : T.testBit (vtxBit v).val = false := by
              cases h : T.testBit (vtxBit v).val
              · rfl
              · exact absurd ((mem_finsetOfMask T v).mpr h) hvT
            have hpw_ne : 2 ^ (vtxBit v).val ≠ 2 ^ u := by
              intro hpow
              have heq_val : (vtxBit v).val = u := Nat.pow_right_injective (by norm_num) hpow
              exact hvu (by rw [← vtx_vtxBit v]; congr 1; exact Fin.ext heq_val)
            have hdiv_ne : (T / 2 ^ (vtxBit v).val) % 2 ≠ 1 := by
              intro h1
              have : T.testBit (vtxBit v).val = true := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, h1]; rfl
              rw [hv_tb] at this; exact Bool.noConfusion this
            have hlt_r : rtreeGetRank 12 root (T + 2 ^ (vtxBit v).val) < r := by
              rcases hchk _ (all16Pow_mem (vtxBit v)) with (h1 | h2) | h3
              · exact absurd h1 hpw_ne
              · exact absurd h2 hdiv_ne
              · exact h3
            have hadd_eq : T + 2 ^ (vtxBit v).val = T ||| (1 <<< (vtxBit v).val) := add_pow2_eq_or hv_tb
            have hadd_lt : T + 2 ^ (vtxBit v).val < 65536 := hadd_eq ▸ or_single_lt hT_lt (vtxBit v)
            have hadd_set : finsetOfMask (T + 2 ^ (vtxBit v).val) = insert v (finsetOfMask T) := by
              rw [hadd_eq, finsetOfMask_or_single, vtx_vtxBit]
            have hadd_card : (finsetOfMask (T + 2 ^ (vtxBit v).val)).card = d := by
              rw [hadd_set, Finset.card_insert_of_notMem hvT, hT_card]
            have hcz := ih _ hlt_r (lt_trans hlt_r hr15) _ hadd_lt hadd_card rfl
            rw [hadd_set] at hcz
            rw [hcz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

private theorem maskOf_lt (S : Finset (Vertex 4)) : maskOf S < 65536 := by
  have hlt : maskOf S ≤ ∑ v : Vertex 4, 1 <<< (vtxBit v).val := by
    unfold maskOf
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum : ∑ v : Vertex 4, 1 <<< (vtxBit v).val = 65535 := by
    have hbij : ∑ v : Vertex 4, 1 <<< (vtxBit v).val = ∑ u : Fin 16, 1 <<< u.val := by
      refine (Fintype.sum_bijective vtx vtxEquiv.bijective _ _ fun u ↦ ?_).symm
      simp [vtxBit_vtx]
    rw [hbij]; decide +kernel
  omega

private theorem verifyRTree_eq_zero {K : Type*} [Field K] [CharZero K]
    (root : RTree) (d : ℕ) (allowDelta : Bool)
    (hver : verifyRTree root allowDelta true 12 root d 0 = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart d Flo = Flo)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    (hdelta : allowDelta = true → ∀ T : Finset (Vertex 4),
      ∑ v : Vertex 4, (if v ∈ T then 0 else g4 (R := K) v * Flo.coeff (sqExp (insert v T))) = 0) :
    Flo = 0 := by
  classical
  have hFloma : ∀ v, Flo.degreeOf v ≤ 1 := by
    rw [← hFlo]; exact fun v ↦ degreeOf_homogSqPart_le_one d Flo v
  have hsound := verifyRTree_rank_sound root d allowDelta true hver hFloma hdef hdelta
  rw [← hFlo]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcardS : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hm_lt : maskOf S < 65536 := maskOf_lt S
  have hcardM : (finsetOfMask (maskOf S)).card = d := by rw [finsetOfMask_maskOf, hcardS]
  have hrank_lt : rtreeGetRank 12 root (maskOf S) < 15 := by
    have hchk : _p_GlobalO1DiagCorner_PairHighDeg_checkEntry root allowDelta true (maskOf S) (rtreeGetEntry 12 root (maskOf S)) = true := by
      have hcnt : ((Finset.range (12 + 4)).filter fun j ↦ (maskOf S).testBit j).card = d := by
        rw [show 12 + 4 = 16 by norm_num, card_range16_eq_card_finsetOfMask, hcardM]
      simpa using verifyRTree_spec root allowDelta true 12 root d 0 hver (maskOf S) (by norm_num; exact hm_lt) hcnt
    unfold _p_GlobalO1DiagCorner_PairHighDeg_checkEntry _p_GlobalO1DiagCorner_PairHighDeg_checkEntryVal at hchk
    rw [← rtreeGetRank_eq_mod] at hchk
    by_contra hge
    have hge' : 15 ≤ rtreeGetRank 12 root (maskOf S) := Nat.le_of_not_lt hge
    have hne0 : (rtreeGetRank 12 root (maskOf S) == 0) = false := beq_false_of_ne (by omega)
    have hbltf : Nat.blt (rtreeGetRank 12 root (maskOf S)) 15 = false := by
      cases hb : Nat.blt (rtreeGetRank 12 root (maskOf S)) 15
      · rfl
      · have := Nat.blt_eq.mp hb; omega
    simp [hne0, hbltf] at hchk
  have hc0 := hsound _ hrank_lt (maskOf S) hm_lt hcardM rfl
  rw [finsetOfMask_maskOf] at hc0
  rw [hc0, map_zero, zero_mul]

/-! ### Pure-kernel `decide +kernel` checks for `d = 10, 9, 8, 7, 6, 5`! -/

set_option maxRecDepth 200000 in
private theorem verifyDeg10_ok : verifyRTree treeDeg10 false true 12 treeDeg10 10 0 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verifyDeg9_ok  : verifyRTree treeDeg9  false true 12 treeDeg9  9  0 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verifyDeg8_ok  : verifyRTree treeDeg8  false true 12 treeDeg8  8  0 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verifyDeg7_ok  : verifyRTree treeDeg7  false true 12 treeDeg7  7  0 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verifyDeg6_ok  : verifyRTree treeDeg6  true  true 12 treeDeg6  6  0 = true := by decide +kernel

set_option maxRecDepth 200000 in
private theorem verifyDeg5_ok  : verifyRTree treeDeg5  false false 12 treeDeg5 5 0 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- **Degrees `d ≥ 7` Complete Pair Injectivity (ZERO MATRICES!):** -/
theorem pair_ge7_eq_zero {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 7 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart d Flo = Flo) (hFup : homogSqPart d Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hflo_aux : ∀ {A B : MvPolynomial (Vertex 4) K},
      homogSqPart d A = A → (∀ z i, pairDefectPlus A B z i = 0) → A = 0 := by
    intro A B hA hAB
    by_cases h11 : 11 ≤ d
    · exact pair_ge11_flo_eq_zero h11 hA hAB
    · interval_cases d
      · exact verifyRTree_eq_zero treeDeg7  7  false verifyDeg7_ok  hA hAB (fun h ↦ Bool.noConfusion h)
      · exact verifyRTree_eq_zero treeDeg8  8  false verifyDeg8_ok  hA hAB (fun h ↦ Bool.noConfusion h)
      · exact verifyRTree_eq_zero treeDeg9  9  false verifyDeg9_ok  hA hAB (fun h ↦ Bool.noConfusion h)
      · exact verifyRTree_eq_zero treeDeg10 10 false verifyDeg10_ok hA hAB (fun h ↦ Bool.noConfusion h)
  have hFlo0 : Flo = 0 := hflo_aux hFlo hdef
  have hFup_ma : ∀ v, Fup.degreeOf v ≤ 1 := by rw [← hFup]; exact fun v ↦ degreeOf_homogSqPart_le_one d Fup v
  have hanti_hom : homogSqPart d (antiPoly Fup) = antiPoly Fup := by
    rw [homogSqPart_antiPoly hFup_ma, hFup]
  have hsw : ∀ z i, pairDefectPlus (antiPoly Fup) (antiPoly Flo) z i = 0 := fun z i ↦ by
    rw [pairDefectPlus_swap]; exact hdef _ i
  have hanti0 : antiPoly Fup = 0 := hflo_aux hanti_hom hsw
  have hFup0 : Fup = 0 := by rw [← antiPoly_invol Fup, hanti0]; simp [antiPoly]
  exact ⟨hFlo0, hFup0⟩

set_option maxRecDepth 200000 in
/-- **Degree `d = 6` Complete Pair Injectivity (ZERO MATRICES, conditional on `d = 5`):** -/
theorem pair_deg6_eq_zero_of_deg5_inj {K : Type*} [Field K] [CharZero K]
    (hdeg5 : ∀ A B : MvPolynomial (Vertex 4) K,
      homogSqPart 5 A = A → homogSqPart 5 B = B → (∀ z i, pairDefectPlus A B z i = 0) → A = 0 ∧ B = 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart 6 Flo = Flo) (hFup : homogSqPart 6 Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hflo_aux : ∀ {A B : MvPolynomial (Vertex 4) K},
      homogSqPart 6 A = A → homogSqPart 6 B = B → (∀ z i, pairDefectPlus A B z i = 0) → A = 0 := by
    intro A B hA hB hAB
    have hAma : ∀ v, A.degreeOf v ≤ 1 := by rw [← hA]; exact fun v ↦ degreeOf_homogSqPart_le_one 6 A v
    have hBma : ∀ v, B.degreeOf v ≤ 1 := by rw [← hB]; exact fun v ↦ degreeOf_homogSqPart_le_one 6 B v
    have hdir_hom : ∀ (w : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K),
        homogSqPart 6 P = P → homogSqPart 5 (dirDeriv w P) = dirDeriv w P := by
      intro w P hP
      have hPma : ∀ v, P.degreeOf v ≤ 1 := by rw [← hP]; exact fun v ↦ degreeOf_homogSqPart_le_one 6 P v
      have hdir_ma : ∀ u, (dirDeriv w P).degreeOf u ≤ 1 := fun u ↦ by
        unfold dirDeriv
        refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ ?_)
        refine (degreeOf_C_mul_le _ _ _).trans ?_
        have hpd : (pderiv v P).degreeOf u ≤ P.degreeOf u := by
          rw [degreeOf_eq_sup, degreeOf_eq_sup]
          refine Finset.sup_le fun m hm ↦ ?_
          have hne : (pderiv v P).coeff m ≠ 0 := mem_support_iff.mp hm
          rw [coeff_pderiv] at hne
          have hne' : P.coeff (m + Finsupp.single v (1 : ℕ)) ≠ 0 := fun h ↦ hne (by simp [h])
          exact (by simp : m u ≤ (m + Finsupp.single v (1 : ℕ)) u).trans
            (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))
        exact hpd.trans (hPma u)
      conv_lhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_homogSqPart_le_one 5 _)]
      conv_rhs => rw [eq_sum_sqExp_of_multiaffine hdir_ma]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [coeff_homogSqPart_sqExp]
      by_cases hT5 : T.card = 5
      · rw [ite_eq_left hT5]
      · rw [ite_eq_right hT5]
        have h0 : (dirDeriv w P).coeff (sqExp T) = 0 := by
          unfold dirDeriv; rw [coeff_sum]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [coeff_C_mul, coeff_pderiv]
          by_cases hv : v ∈ T
          · have hnot : sqExp T + Finsupp.single v (1 : ℕ) ∉ P.support := fun hmem ↦ by
              have hle := (monomial_le_degreeOf v hmem).trans (hPma v)
              have hgt : 1 < (sqExp T + Finsupp.single v (1 : ℕ)) v := by simp [sqExp_apply, hv]
              omega
            rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
          · have hsq : sqExp T + Finsupp.single v (1 : ℕ) = sqExp (insert v T) := by
              ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
              by_cases huv : u = v
              · subst huv; simp [hv]
              · simp [huv, Ne.symm huv]
            have hcard : (insert v T).card ≠ 6 := by rw [Finset.card_insert_of_notMem hv]; omega
            have hcP0 : P.coeff (sqExp (insert v T)) = 0 := by
              rw [← hP, coeff_homogSqPart_sqExp, ite_eq_right hcard]
            rw [hsq, hcP0, zero_mul, mul_zero]
        rw [h0]
    have hdir0 : dirDeriv (g4 (R := K)) A = 0 :=
      (hdeg5 _ _ (hdir_hom _ A hA) (hdir_hom _ B hB) (pair_signed_lowering hAB)).1
    refine verifyRTree_eq_zero treeDeg6 6 true verifyDeg6_ok hA hAB fun _ T ↦ ?_
    have hcoeff : (dirDeriv (g4 (R := K)) A).coeff (sqExp T) =
        ∑ v : Vertex 4, if v ∈ T then 0 else g4 (R := K) v * A.coeff (sqExp (insert v T)) := by
      unfold dirDeriv; rw [coeff_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [coeff_C_mul, coeff_pderiv]
      by_cases hv : v ∈ T
      · rw [ite_eq_left hv]
        have hnot : sqExp T + Finsupp.single v (1 : ℕ) ∉ A.support := fun hmem ↦ by
          have hle := (monomial_le_degreeOf v hmem).trans (hAma v)
          have hgt : 1 < (sqExp T + Finsupp.single v (1 : ℕ)) v := by simp [sqExp_apply, hv]
          omega
        rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
      · rw [ite_eq_right hv]
        have hsq : sqExp T + Finsupp.single v (1 : ℕ) = sqExp (insert v T) := by
          ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp [huv, Ne.symm huv]
        rw [hsq, show (sqExp T v : ℕ) = 0 by simp [sqExp_apply, hv]]; simp
    rw [← hcoeff, hdir0, AddMonoidAlgebra.coeff_zero]; rfl
  have hFlo0 : Flo = 0 := hflo_aux hFlo hFup hdef
  have hFup_ma : ∀ v, Fup.degreeOf v ≤ 1 := by rw [← hFup]; exact fun v ↦ degreeOf_homogSqPart_le_one 6 Fup v
  have hFlo_ma : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hFlo]; exact fun v ↦ degreeOf_homogSqPart_le_one 6 Flo v
  have hanti0 : antiPoly Fup = 0 :=
    hflo_aux (by rw [homogSqPart_antiPoly hFup_ma, hFup]) (by rw [homogSqPart_antiPoly hFlo_ma, hFlo])
      (fun z i ↦ by rw [pairDefectPlus_swap]; exact hdef _ i)
  have hFup0 : Fup = 0 := by rw [← antiPoly_invol Fup, hanti0]; simp [antiPoly]
  exact ⟨hFlo0, hFup0⟩

set_option maxRecDepth 200000 in
/-- **Degree `d = 5` Lower-Only `RTree` Soundness:**
Every 5-subset `S` with `rtreeGetRank 12 treeDeg5 (maskOf S) < 15` (2,428 of the 4,368 5-subsets!)
has `Flo.coeff (sqExp S) = 0`! -/
theorem pair_deg5_tree_sound {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFloma : ∀ v, Flo.degreeOf v ≤ 1)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0)
    {S : Finset (Vertex 4)} (hS : S.card = 5)
    (hrank : rtreeGetRank 12 treeDeg5 (maskOf S) < 15) :
    Flo.coeff (sqExp S) = 0 := by
  have hsound := verifyRTree_rank_sound treeDeg5 5 false false verifyDeg5_ok hFloma hdef
    (fun h ↦ Bool.noConfusion h)
  have h := hsound _ hrank (maskOf S) (maskOf_lt S) (by rw [finsetOfMask_maskOf, hS]) rfl
  rwa [finsetOfMask_maskOf] at h

end MaskTriePair

section BranchI

variable {K : Type*} [Field K] [CharZero K] {F G : MvPolynomial (Vertex 4) K}

omit [CharZero K] in
theorem diag_consec (h : ∀ z i, pairDefectPlus F G z i = 0) :
    ∀ e j, GlobalO1Branch1.pairConsecDefect (fun _ ↦ 1) F G e j = 0 :=
  fun e j ↦ by simpa only [GlobalO1Branch1.pairConsecDefect, one_mul]
    using! (add_comm _ _).trans (pairConsecDefect_torus h e j)

theorem diag4 (hf : homogSqPart 4 F = F) (hg : homogSqPart 4 G = G)
    (h : ∀ z i, pairDefectPlus F G z i = 0) : F = 0 ∧ G = 0 :=
  GlobalO1Branch1.pair_deg4_injective (r := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    hf hg (diag_consec h)

theorem diag5plus {d : ℕ} (hd : 5 ≤ d) (hf : homogSqPart d F = F)
    (hg : homogSqPart d G = G) (h : ∀ z i, pairDefectPlus F G z i = 0) :
    F = 0 ∧ G = 0 :=
  GlobalO1Branch1.pair_high_deg_injective (r := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    hd hf hg (diag_consec h)

end BranchI

end IntegrableSystems.BHCC.GlobalO1DiagCorner
