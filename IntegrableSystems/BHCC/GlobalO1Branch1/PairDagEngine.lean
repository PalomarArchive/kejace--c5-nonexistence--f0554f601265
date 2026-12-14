module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairHighDeg

/-!
# Shared Sparse Polynomial DAG Engine, Symmetries, and `d = 4` Row Builders (`PairDagEngine`)

Provides the pure-kernel sparse polynomial linear-algebra engine shared by `d = 2`, `d = 3`, and
`d = 4` in Branch I (`allDegDisc P ≠ 0`):
1. **Generalized `checkTriangularFree` + `eq_zero_of_bankCert`**: extends
   `AllDegConstBg.TorusDeg3.NodeBank` / `BankStep` to arbitrary column count `nCols`, arbitrary
   gauge-fixed / free columns `freeCols`, and unit-scaled initial rows (`checkInitScaledChunk`).
2. **Exact Projective Scaling (`pairConsecDefect_scale`) and Coordinate Reversal
   (`pairConsecDefect_rev`)**: transfers `pairConsecDefect r Flo Fup = 0` under `r ↦ c • r`
   (`c ≠ 0`, via vertex-weight diagonal scaling `diagScale`) and `r ↦ r ∘ Fin.rev`.
3. **Degree-4 Quadruple Indexing (`1820` cols) + Y-Coordinate Row Builders & Soundness**:
   - O(1) binomial quadruple indexing `quadIdxSorted`;
   - 24-rule Condition 1 (`ruleCond1Row4`) and Condition 2 (`ruleCond2Row4`) rows in Y-coords;
   - Even-degree `U_k = -U_{k+1}` antisymmetric polarized rows (`antisymPolarRow4`), which decouple
     `Flo` from `Fup` unconditionally on the remaining 1D/0D strata (including `(1,1,1,1)`!).

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Generalized `NodeBank` / `checkTriangularFree` Pure-Kernel Verifier -/

section GenericBankEngine

/-- Walk `revOrder` (in reverse elimination order) starting from `zeroMask` (initialized with
`freeCols`), verifying that every eliminated column `< nCols` has a unit pivot and all other
entries in its row already lie in `zeroMask`. -/
def checkTriangularFreeGo (nCols : ℕ) (bank : NodeBank) (guards : List FPoly) :
    List (ℕ × ℕ × ℤ × List ℕ) → ℕ → Bool
  | [], _ => true
  | (col, nodeIdx, intC, gExps) :: rest, zeroMask =>
    let row := bank.get nodeIdx
    let uPoly := buildUnitPoly guards intC gExps
    let rowOk :=
      (col < nCols) && !izero intC &&
      row.any (fun p ↦ (p.1 == col) && pbeq p.2 uPoly) &&
      row.all (fun p ↦ if p.1 == col then pbeq p.2 uPoly else zeroMask.testBit p.1)
    rowOk && checkTriangularFreeGo nCols bank guards rest (zeroMask ||| (1 <<< col))

/-- Pure-kernel check that `freeCols` + `revOrder` cover all `nCols` columns `0..nCols-1` and
form a unit-triangular elimination system in `bank`. -/
def checkTriangularFree (nCols : ℕ) (bank : NodeBank) (guards : List FPoly)
    (freeCols : List ℕ) (revOrder : List (ℕ × ℕ × ℤ × List ℕ)) : Bool :=
  let initMask := freeCols.foldl (fun m c ↦ m ||| (1 <<< c)) 0
  let finalMask := revOrder.foldl (fun m e ↦ m ||| (1 <<< e.1)) initMask
  (finalMask == (1 <<< nCols) - 1) && checkTriangularFreeGo nCols bank guards revOrder initMask

/-- Pure-kernel check that an init chunk `(idx, spec, intC, gExps)` satisfies
`buildUnitPoly guards intC gExps * bank.get idx = initRow spec`. -/
def checkInitScaledChunk {α : Type} (bank : NodeBank) (guards : List FPoly)
    (initRow : α → LinRow) (specs : List (ℕ × α × ℤ × List ℕ)) : Bool :=
  specs.all fun s ↦
    !izero s.2.2.1 &&
      linBeq (linScale (buildUnitPoly guards s.2.2.1 s.2.2.2) (bank.get s.1)) (initRow s.2.1)

/-- Pure-kernel check that `initChunks` covers `0..nInit-1` and `stepChunks` covers
`nInit..totalNodes-1`. -/
def checkBankCoverage {α : Type} (nInit totalNodes : ℕ)
    (initChunks : List (List (ℕ × α × ℤ × List ℕ)))
    (stepChunks : List (List BankStep)) : Bool :=
  let initIdxs := initChunks.flatMap (·.map Prod.fst)
  let stepIdxs := stepChunks.flatMap (·.map BankStep.targetIdx)
  (initIdxs == List.range nInit) &&
    (stepIdxs == (List.range (totalNodes - nInit)).map (· + nInit))

/-- Helper: `eval_buildUnitPoly_ne_zero` exposed for our engine. -/
theorem eval_buildUnitPoly_ne_zero' {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {intC : ℤ} (hint : intC ≠ 0) (exps : List ℕ) :
    FPoly.eval (buildUnitPoly guards intC exps) c ≠ 0 := by
  have hpow : ∀ (acc g : FPoly) (e : ℕ),
      FPoly.eval acc c ≠ 0 → FPoly.eval g c ≠ 0 →
      FPoly.eval (buildUnitPoly.powMul acc g e) c ≠ 0 := by
    intro acc g e
    induction e generalizing acc with
    | zero => intro ha _; exact ha
    | succ n ih =>
      intro ha hg
      exact ih (fastPmul acc g) (by rw [eval_fastPmul]; exact mul_ne_zero ha hg) hg
  have hgo : ∀ (gs : List FPoly) (es : List ℕ) (acc : FPoly),
      (∀ g ∈ gs, FPoly.eval g c ≠ 0) → FPoly.eval acc c ≠ 0 →
      FPoly.eval (buildUnitPoly.go acc gs es) c ≠ 0 := by
    intro gs
    induction gs with
    | nil => intro es acc _ ha; cases es <;> exact ha
    | cons g gs ih =>
      intro es acc hgs ha
      cases es with
      | nil => exact ha
      | cons e es =>
        exact ih es _ (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))
          (hpow acc g e ha (hgs g (List.mem_cons_self ..)))
  refine hgo guards exps [(intC, [])] hguards ?_
  simp [FPoly.eval, FMono.eval, hint]

/-- Soundness of `checkInitScaledChunk` + `checkStepChunk` + `checkBankCoverage`:
every node `< totalNodes` in `bank` evaluates to `0`. -/
theorem linEval_bank_of_chunks {K : Type*} [Field K] [CharZero K] {α : Type}
    {c h : ℕ → K} {bank : NodeBank} {guards : List FPoly}
    {initRow : α → LinRow} {nInit totalNodes : ℕ}
    {initChunks : List (List (ℕ × α × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hinit_eval : ∀ s : α, linEval c h (initRow s) = 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards initRow ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true) :
    ∀ idx < totalNodes, linEval c h (bank.get idx) = 0 := by
  simp only [checkBankCoverage, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨hinit_range, hstep_range⟩ := hcov
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hlt
    by_cases hi : idx < nInit
    · have hmem : idx ∈ initChunks.flatMap (·.map Prod.fst) := by
        rw [hinit_range]; exact List.mem_range.mpr hi
      rw [List.mem_flatMap] at hmem
      obtain ⟨ch, hch, hmem'⟩ := hmem
      rw [List.mem_map] at hmem'
      obtain ⟨s, hs, rfl⟩ := hmem'
      have hok := List.all_eq_true.mp (hinit ch hch) s hs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      have hint_ne : s.2.2.1 ≠ 0 := fun h0 ↦ by rw [h0] at hok; simp [izero] at hok
      have hu_ne := eval_buildUnitPoly_ne_zero' hguards hint_ne s.2.2.2
      have heq := linEval_of_linBeq hok.2 c h
      rw [linEval_linScale, hinit_eval s.2.1] at heq
      exact (mul_eq_zero.mp heq).resolve_left hu_ne
    · have hge : nInit ≤ idx := Nat.not_lt.mp hi
      have hmem : idx ∈ stepChunks.flatMap (·.map BankStep.targetIdx) := by
        rw [hstep_range, List.mem_map]
        exact ⟨idx - nInit, List.mem_range.mpr (by omega), by omega⟩
      rw [List.mem_flatMap] at hmem
      obtain ⟨ch, hch, hmem'⟩ := hmem
      rw [List.mem_map] at hmem'
      obtain ⟨s, hs, hs_eq⟩ := hmem'
      have hok := List.all_eq_true.mp (hsteps ch hch) s hs
      rw [← hs_eq]
      exact linEval_bank_get_of_checkBankStep hguards
        (fun j hj ↦ ih j (by omega) (by omega)) hok

/-- Soundness of `checkTriangularFree`: if all nodes `< totalNodes` evaluate to `0` and every
column in `freeCols` is `0`, then `h k = 0` for all `k < nCols`! -/
theorem eq_zero_of_checkTriangularFree {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {nCols totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {freeCols : List ℕ} {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hbank : ∀ idx < totalNodes, linEval c h (bank.get idx) = 0)
    (hfree : ∀ col ∈ freeCols, h col = 0)
    (htri : checkTriangularFree nCols bank guards freeCols revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    ∀ k < nCols, h k = 0 := by
  simp only [checkTriangularFree, Bool.and_eq_true, beq_iff_eq] at htri
  obtain ⟨hmask, hgo⟩ := htri
  have hinit_zero : ∀ (ls : List ℕ) (mask : ℕ),
      (∀ j, mask.testBit j = true → h j = 0) →
      (∀ col ∈ ls, h col = 0) →
      ∀ j, (ls.foldl (fun m col ↦ m ||| (1 <<< col)) mask).testBit j = true → h j = 0 := by
    intro ls
    induction ls with
    | nil => intro mask hm _ j hj; exact hm j hj
    | cons col rest ih =>
      intro mask hm hls
      refine ih (mask ||| (1 <<< col)) (fun j hj ↦ ?_) (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj1 | hj2
      · exact hm j hj1
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hj2
        subst hj2; exact hls col (List.mem_cons_self ..)
  have hbit_zero : ∀ (ls : List (ℕ × ℕ × ℤ × List ℕ)) (mask : ℕ),
      (∀ e ∈ ls, e.2.1 < totalNodes) →
      (∀ j, mask.testBit j = true → h j = 0) →
      checkTriangularFreeGo nCols bank guards ls mask = true →
      ∀ j, (ls.foldl (fun m e ↦ m ||| (1 <<< e.1)) mask).testBit j = true → h j = 0 := by
    intro ls
    induction ls with
    | nil => intro mask _ hm _ j hj; exact hm j hj
    | cons entry rest ih =>
      rcases entry with ⟨col, nodeIdx, intC, gExps⟩
      intro mask hbl hm hchk
      simp only [checkTriangularFreeGo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.any_eq_true, List.all_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨_, hnz⟩, ⟨⟨pcol, ppoly⟩, hpmem, hpcol, _⟩⟩, hall⟩, hrest⟩ := hchk
      subst hpcol
      have hint_ne : intC ≠ 0 := fun h0 ↦ by subst h0; simp [izero] at hnz
      have hu_ne : FPoly.eval (buildUnitPoly guards intC gExps) c ≠ 0 :=
        eval_buildUnitPoly_ne_zero' hguards hint_ne gExps
      have hrow0 : linEval c h (bank.get nodeIdx) = 0 := hbank nodeIdx (hbl _ (List.mem_cons_self ..))
      have hsplit : ∀ (row : LinRow),
          (∀ p ∈ row, if p.1 = pcol then pbeq p.2 (buildUnitPoly guards intC gExps) = true
                    else mask.testBit p.1 = true) →
          linEval c h row =
            ((row.countP (fun p ↦ p.1 == pcol) : ℕ) : K) *
              (FPoly.eval (buildUnitPoly guards intC gExps) c * h pcol) := by
        intro row
        induction row with
        | nil => intro _; simp [linEval]
        | cons t ts iht =>
          intro hts
          have ht := hts t (List.mem_cons_self ..)
          have hrest' := iht (fun p hp ↦ hts p (List.mem_cons_of_mem t hp))
          rw [linEval_cons, hrest', List.countP_cons]
          by_cases htc : t.1 = pcol
          · simp only [htc, ite_true] at ht
            simp only [htc, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, eq_of_pbeq ht]
            ring
          · simp only [htc, ite_false] at ht
            simp only [beq_false_of_ne htc, Bool.false_eq_true, ite_false, hm t.1 ht, mul_zero,
              zero_add, add_zero]
      have hcnt_pos : 0 < (bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) :=
        List.countP_pos_iff.mpr ⟨(pcol, ppoly), hpmem, beq_self_eq_true _⟩
      have hmul0 := hsplit (bank.get nodeIdx) (fun p hp ↦ by
        have h := hall p hp
        by_cases hpc : p.1 = pcol
        · simp only [hpc, ite_true] at h ⊢; exact h
        · simp only [hpc, ite_false] at h ⊢; exact h)
      rw [hrow0] at hmul0
      have hcnt_ne : (((bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcnt_pos)
      have hpcol0 : h pcol = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul0.symm).resolve_left hcnt_ne)).resolve_left hu_ne
      refine ih (mask ||| (1 <<< pcol))
        (fun e he ↦ hbl e (List.mem_cons_of_mem _ he)) (fun j hj ↦ ?_) hrest
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj1 | hj2
      · exact hm j hj1
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hj2
        subst hj2; exact hpcol0
  have hall0 := hbit_zero revOrder (freeCols.foldl (fun m col ↦ m ||| (1 <<< col)) 0) hbound
    (hinit_zero freeCols 0 (fun _ h ↦ by simp at h) hfree) hgo
  rw [hmask] at hall0
  intro k hk
  refine hall0 k ?_
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hk

/-- **Master One-Shot Bank Certificate Soundness Theorem** (works for `d = 2, 3, 4` on every chart!). -/
theorem eq_zero_of_bankCert {K : Type*} [Field K] [CharZero K] {α : Type}
    {c h : ℕ → K} {nCols nInit totalNodes : ℕ}
    {bank : NodeBank} {guards : List FPoly} {initRow : α → LinRow}
    {freeCols : List ℕ}
    {initChunks : List (List (ℕ × α × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hfree : ∀ col ∈ freeCols, h col = 0)
    (hinit_eval : ∀ s : α, linEval c h (initRow s) = 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards initRow ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree nCols bank guards freeCols revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    ∀ k < nCols, h k = 0 :=
  eq_zero_of_checkTriangularFree hguards
    (linEval_bank_of_chunks hguards hinit_eval hcov hinit hsteps) hfree htri hbound

end GenericBankEngine

/-! ## 2. Exact Projective Scaling (`r ↦ c • r`) and Coordinate Reversal (`Fin.rev`) Symmetries -/

section PairDefectSymmetries

/-- Diagonal rescaling of variables `X v ↦ C (w v) * X v`. -/
noncomputable def diagScale {K : Type*} [CommRing K] (w : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ C (w v) * X v) F

theorem eval_diagScale {K : Type*} [CommRing K] (w x : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    eval x (diagScale w F) = eval (fun v ↦ w v * x v) F := by
  unfold diagScale
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p v ih => rw [map_mul, map_mul, aeval_X, map_mul, eval_mul, eval_C, eval_X, eval_X, ih]

theorem diagScale_homogSqPart {K : Type*} [CommRing K] (d : ℕ) (w : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    diagScale w (homogSqPart d F) =
      ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        C ((∏ v ∈ S, w v) * F.coeff (sqExp S)) * ∏ v ∈ S, X v := by
  classical
  unfold diagScale homogSqPart
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, aeval_C, map_prod]
  simp only [aeval_X, Finset.prod_mul_distrib, ← map_prod, algebraMap_eq]
  rw [map_mul]; ring

theorem homogSqPart_diagScale {K : Type*} [CommRing K] (d : ℕ) (w : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    homogSqPart d (diagScale w F) = diagScale w F := by
  classical
  have h1 : diagScale w F = ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
      C ((∏ v ∈ S, w v) * F.coeff (sqExp S)) * ∏ v ∈ S, X v := by
    conv_lhs => rw [← hF]
    exact diagScale_homogSqPart d w F
  rw [h1]
  unfold homogSqPart
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  congr 2
  rw [coeff_sum, Finset.sum_eq_single S]
  · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro T _ hne
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
  · intro hnot; exact absurd hS hnot

theorem diagScale_eq_zero_iff {K : Type*} [Field K] {w : Vertex 4 → K}
    (hw : ∀ v, w v ≠ 0) (F : MvPolynomial (Vertex 4) K) :
    diagScale w F = 0 ↔ F = 0 := by
  have hcomp : diagScale (fun v ↦ (w v)⁻¹) (diagScale w F) = F := by
    unfold diagScale
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, ih]
      have h1 : C (w v) * C (w v)⁻¹ = (1 : MvPolynomial (Vertex 4) K) := by
        rw [← map_mul, mul_inv_cancel₀ (hw v), map_one]
      linear_combination p * X v * h1
  constructor
  · intro h; rw [← hcomp, h]; unfold diagScale; rw [map_zero]
  · intro h; rw [h]; unfold diagScale; rw [map_zero]

private theorem weight_insertBit_false (v : Fin 16) (i : Fin 5) :
    weight (vtx5 (insertBit v i false)) = weight (vtx v) := by
  revert v i; decide +kernel

private theorem weight_insertBit_true (v : Fin 16) (i : Fin 5) :
    weight (vtx5 (insertBit v i true)) = weight (vtx v) + 1 := by
  revert v i; decide +kernel

private theorem segreGrad_smul {K : Type*} [CommRing K] (c : K) (r : Fin 4 → K) (v : Fin 16) :
    segreGrad (fun i ↦ c * r i) v = c ^ (4 - weight (vtx v)) * segreGrad r v := by
  have h1 : ∀ v : Fin 16,
      (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false).card = 4 - weight (vtx v) := by
    decide +kernel
  unfold segreGrad
  have hsplit : (Finset.univ : Finset (Fin 4)) =
      Finset.univ.filter (fun i ↦ vtx v i = true) ∪ Finset.univ.filter (fun i ↦ vtx v i = false) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases vtx v i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = true)
      (Finset.univ.filter fun i : Fin 4 ↦ vtx v i = false) := by
    rw [Finset.disjoint_left]; intro i h1' h2'
    simp only [Finset.mem_filter] at h1' h2'; rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
  have ht1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = true), (if vtx v i = true then (1 : K) else c * r i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have ht2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = true), (if vtx v i = true then (1 : K) else r i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [ht1, ht2, one_mul, one_mul]
  have hf1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), (if vtx v i = true then (1 : K) else c * r i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), (c * r i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hf2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), (if vtx v i = true then (1 : K) else r i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx v i = false), r i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [hf1, hf2, Finset.prod_mul_distrib, Finset.prod_const, h1 v]

private theorem eval_homogSqPart_smul {K : Type*} [CommRing K] (d : ℕ) (a : K) (x : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    eval (fun v ↦ a * x v) F = a ^ d * eval x F := by
  classical
  rw [← hF]; unfold homogSqPart
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]; ring

/-- **Projective Scaling Transfer (`r ↦ c • r`, `c ≠ 0`):**
Reduces `pairConsecDefect r Flo Fup = 0` to `pairConsecDefect (fun i ↦ c * r i) Flo' Fup' = 0`
(so we may assume `r 2 = 1` or `r 3 = 1` WLOG at every degree `d ≥ 1`!). -/
theorem pairConsecDefect_scale {K : Type*} [Field K]
    {r : Fin 4 → K} {c : K} (hc : c ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUp : homogSqPart d Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    let Flo' := diagScale (fun v ↦ (c⁻¹) ^ weight v) Flo
    let Fup' := C ((c⁻¹) ^ (d - 1)) * diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup
    homogSqPart d Flo' = Flo' ∧ homogSqPart d Fup' = Fup' ∧
    (∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (fun i ↦ c * r i) Flo' Fup' e face = 0) ∧
    (Flo' = 0 → Flo = 0) ∧ (Fup' = 0 → Fup = 0) := by
  dsimp only
  have hLo' : homogSqPart d (diagScale (fun v ↦ (c⁻¹) ^ weight v) Flo) =
      diagScale (fun v ↦ (c⁻¹) ^ weight v) Flo := homogSqPart_diagScale d _ hLo
  have hUp1 : homogSqPart d (diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup) =
      diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup := homogSqPart_diagScale d _ hUp
  have hUp' : homogSqPart d (C ((c⁻¹) ^ (d - 1)) * diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup) =
      C ((c⁻¹) ^ (d - 1)) * diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup := by
    rw [homogSqPart_C_mul, hUp1]
  refine ⟨hLo', hUp', ?_, ?_, ?_⟩
  · intro e face
    let x' := linSolTorus (fun i ↦ c * r i) e
    let y : Fin 32 → K := fun w ↦ (c⁻¹) ^ weight (vtx5 w) * x' w
    have hlow_y : ∀ j : Fin 5, ∑ v : Fin 16, segreGrad r v * y (insertBit v j false) = 0 := by
      intro j
      have hf := linSolTorus_lower_face (fun i ↦ c * r i) e j
      have hscale : ∑ v : Fin 16, segreGrad (fun i ↦ c * r i) v * x' (insertBit v j false) =
          c ^ 4 * ∑ v : Fin 16, segreGrad r v * y (insertBit v j false) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [segreGrad_smul]; dsimp only [y]; rw [weight_insertBit_false]
        have hw4 : weight (vtx v) ≤ 4 := by
          unfold weight; exact (Finset.card_le_univ _).trans (by decide)
        have hcp : c ^ (4 - weight (vtx v)) = c ^ 4 * (c⁻¹) ^ weight (vtx v) := by
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hc), ← pow_add, Nat.sub_add_cancel hw4]
        rw [hcp]; ring
      rw [hscale] at hf
      exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 4 hc)
    have hup0_y : ∑ v : Fin 16, segreGrad r v * y (insertBit v 0 true) = 0 := by
      have hf := linSolTorus_upper0_face (fun i ↦ c * r i) e
      have hscale : ∑ v : Fin 16, segreGrad (fun i ↦ c * r i) v * x' (insertBit v 0 true) =
          c ^ 5 * ∑ v : Fin 16, segreGrad r v * y (insertBit v 0 true) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [segreGrad_smul]; dsimp only [y]; rw [weight_insertBit_true]
        have hw4 : weight (vtx v) ≤ 4 := by
          unfold weight; exact (Finset.card_le_univ _).trans (by decide)
        have hcp : c ^ (4 - weight (vtx v)) = c ^ 5 * (c⁻¹) ^ (weight (vtx v) + 1) := by
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hc), ← pow_add]
          congr 1; omega
        rw [hcp]; ring
      rw [hscale] at hf
      exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 5 hc)
    have hy_eq : y = linSolTorus r (fun a ↦ y (initBit a)) := linSolTorus_unique hlow_y hup0_y
    have hfl (i : Fin 5) :
        MvPolynomial.eval (faceEval x' i false) (diagScale (fun v ↦ (c⁻¹) ^ weight v) Flo) =
        MvPolynomial.eval (faceEval y i false) Flo := by
      rw [eval_diagScale]
      refine congrArg (fun f ↦ MvPolynomial.eval f Flo) ?_; funext v
      simp only [faceEval, y, weight_insertBit_false, vtx_vtxBit]
    have hfu (i : Fin 5) :
        MvPolynomial.eval (faceEval x' i true) (C ((c⁻¹) ^ (d - 1)) * diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup) =
        c * MvPolynomial.eval (faceEval y i true) Fup := by
      rw [map_mul, eval_C, eval_diagScale]
      have harg : (fun v : Vertex 4 ↦ (c⁻¹) ^ weight v * faceEval x' i true v) =
          fun v ↦ c * faceEval y i true v := by
        funext v; simp only [faceEval, y, weight_insertBit_true, vtx_vtxBit, pow_succ]
        have : c * ((c⁻¹) ^ weight v * c⁻¹) = (c⁻¹) ^ weight v := by field_simp
        rw [← mul_assoc, this]
      rw [harg, eval_homogSqPart_smul d c _ hUp]
      have hc1 : (c⁻¹) ^ (d - 1) * c ^ d = c := by
        rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hc), ← pow_succ, Nat.sub_add_cancel hd]
      rw [← mul_assoc, hc1]
    unfold pairConsecDefect; dsimp only
    change MvPolynomial.eval (faceEval x' face.castSucc true) _ -
      MvPolynomial.eval (faceEval x' face.succ true) _ +
      (c * r face) * (MvPolynomial.eval (faceEval x' face.castSucc false) _ -
        MvPolynomial.eval (faceEval x' face.succ false) _) = 0
    rw [hfu face.castSucc, hfu face.succ, hfl face.castSucc, hfl face.succ]
    have hd0 := hdef (fun a ↦ y (initBit a)) face
    unfold pairConsecDefect at hd0; dsimp only at hd0; rw [← hy_eq] at hd0
    linear_combination c * hd0
  · intro h; exact (diagScale_eq_zero_iff (fun v ↦ pow_ne_zero _ (inv_ne_zero hc)) Flo).mp h
  · intro h
    have h1 : diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup = 0 := by
      have hsc : C (c ^ (d - 1)) * (C ((c⁻¹) ^ (d - 1)) * diagScale (fun v ↦ (c⁻¹) ^ weight v) Fup) = 0 := by
        rw [h, mul_zero]
      rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, map_one, one_mul] at hsc
      exact hsc
    exact (diagScale_eq_zero_iff (fun v ↦ pow_ne_zero _ (inv_ne_zero hc)) Fup).mp h1

private def revBit5 (w : Fin 32) : Fin 32 := vtx5Bit (revV5 (vtx5 w))

private theorem revBit5_invol (w : Fin 32) : revBit5 (revBit5 w) = w := by revert w; decide +kernel
private theorem revBit5_insertBit (v : Fin 16) (i : Fin 5) (b : Bool) :
    revBit5 (insertBit v i b) = insertBit (revBit v) i.rev b := by revert v i b; decide +kernel
private theorem rev_castSucc (f : Fin 4) : f.castSucc.rev = f.rev.succ := by revert f; decide
private theorem rev_succ (f : Fin 4) : f.succ.rev = f.rev.castSucc := by revert f; decide

theorem homogSqPart_rename_revV4 {K : Type*} [CommRing K] (d : ℕ)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    homogSqPart d (rename revV4 F) = rename revV4 F := by
  classical
  have hR_eq : rename revV4 F = ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
      C (F.coeff (sqExp S)) * ∏ v ∈ S.image revV4, X v := by
    conv_lhs => rw [← hF]
    unfold homogSqPart; rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, rename_C, map_prod]; simp_rw [rename_X]
    rw [Finset.prod_image (fun a _ b _ h ↦ by have := congrArg revV4 h; simpa using this)]
  have hinj : Function.Injective revV4 := fun a b h ↦ by have := congrArg revV4 h; simpa using this
  have himg_invol : ∀ T : Finset (Vertex 4), (T.image revV4).image revV4 = T := fun T ↦ by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, revV4_revV4]; exact hw,
           fun hv ↦ ⟨revV4 v, ⟨v, hv, rfl⟩, revV4_revV4 v⟩⟩
  rw [hR_eq]
  have hcoeff : ∀ T : Finset (Vertex 4),
      (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        C (F.coeff (sqExp S)) * ∏ v ∈ S.image revV4, X v).coeff (sqExp T) =
      if T.card = d then F.coeff (sqExp (T.image revV4)) else 0 := by
    intro T; rw [coeff_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (C (F.coeff (sqExp S)) * ∏ v ∈ S.image revV4, X v).coeff (sqExp T) =
        if S = T.image revV4 then F.coeff (sqExp (T.image revV4)) else 0 := by
      intro S _
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      have hiff : sqExp (S.image revV4) = sqExp T ↔ S = T.image revV4 := by
        constructor
        · intro h
          have himg := sqExp_injective h
          rw [← himg_invol S, himg]
        · rintro rfl; rw [himg_invol T]
      by_cases h : S = T.image revV4
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h, mul_one]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hTd : T.card = d
    · rw [ite_eq_left hTd, Finset.sum_eq_single (T.image revV4)]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective _ hinj).trans hTd⟩
    · rw [ite_eq_right hTd]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ T.image revV4 := fun h ↦ hTd (by
        have h1 := (Finset.mem_powersetCard.mp hS).2
        rw [h, Finset.card_image_of_injective _ hinj] at h1; exact h1)
      simp [hne]
  unfold homogSqPart
  refine Finset.sum_bij (fun T _ ↦ T.image revV4) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ hinj).trans (Finset.mem_powersetCard.mp hT).2⟩
  · intro T1 _ T2 _ h
    ext v; have := congrArg (revV4 v ∈ ·) h
    simpa [Finset.mem_image, hinj.eq_iff] using this
  · intro S hS
    exact ⟨S.image revV4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ hinj).trans (Finset.mem_powersetCard.mp hS).2⟩,
      himg_invol S⟩
  · intro T hT
    rw [hcoeff T, ite_eq_left (Finset.mem_powersetCard.mp hT).2, himg_invol T]

/-- **Coordinate-Reversal Symmetry Transfer (`Fin.rev`):**
Transfers `pairConsecDefect r Flo Fup = 0` to `pairConsecDefect (r ∘ Fin.rev) (rename revV4 Flo) (rename revV4 Fup) = 0`. -/
theorem pairConsecDefect_rev {K : Type*} [Field K]
    {r : Fin 4 → K}
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    ∀ (e : Fin 26 → K) (face : Fin 4),
      pairConsecDefect (r ∘ Fin.rev) (rename revV4 Flo) (rename revV4 Fup) e face = 0 := by
  intro e face
  let x' := linSolTorus (r ∘ Fin.rev) e
  let y : Fin 32 → K := fun w ↦ x' (revBit5 w)
  have hface_y : ∀ (i : Fin 5) (side : Bool),
      ∑ v : Fin 16, segreGrad r v * y (insertBit v i side) =
      ∑ v : Fin 16, segreGrad (r ∘ Fin.rev) v * x' (insertBit v i.rev side) := by
    intro i side
    refine Fintype.sum_equiv revBitEquiv _ _ fun v ↦ ?_
    simp only [revBitEquiv, Equiv.coe_fn_mk, y, revBit5_insertBit]
    have hsg : segreGrad r v = segreGrad (r ∘ Fin.rev) (revBit v) := by
      have h := segreGrad_rev r (revBit v); rw [revBit_revBit] at h; exact h.symm
    rw [hsg]
  have hlow_y : ∀ j : Fin 5, ∑ v : Fin 16, segreGrad r v * y (insertBit v j false) = 0 := fun j ↦ by
    rw [hface_y j false]; exact linSolTorus_lower_face (r ∘ Fin.rev) e j.rev
  have hup0_y : ∑ v : Fin 16, segreGrad r v * y (insertBit v 0 true) = 0 := by
    rw [hface_y 0 true]
    -- All 5 upper face sums of `x' = linSolTorus (r ∘ Fin.rev) e` vanish by telescoping
    -- the linear 5-cube identity `L(U_k) - L(U_{k+1}) + r'_k (L(L_k) - L(L_{k+1})) = 0`!
    have hseg_id : ∀ (r' : Fin 4 → K) (z : Fin 32 → K) (k : Fin 4),
        (∑ v : Fin 16, segreGrad r' v * z (insertBit v k.castSucc true) -
         ∑ v : Fin 16, segreGrad r' v * z (insertBit v k.succ true)) +
        r' k * (∑ v : Fin 16, segreGrad r' v * z (insertBit v k.castSucc false) -
                ∑ v : Fin 16, segreGrad r' v * z (insertBit v k.succ false)) = 0 := by
      intro r' z k
      -- Rewrite each `Fin 16` sum as a `Fin 32` sum by `insertBit`, then check pointwise for each `w : Fin 32`!
      have hface_sum (i : Fin 5) (side : Bool) :
          ∑ v : Fin 16, segreGrad r' v * z (insertBit v i side) =
          ∑ w : Fin 32, (if vtx5 w i = side then segreGrad r' (vtxBit (fun j ↦ vtx5 w (i.succAbove j))) else 0) * z w := by
        symm
        have hif : ∑ w : Fin 32, (if vtx5 w i = side then segreGrad r' (vtxBit (fun j ↦ vtx5 w (i.succAbove j))) else 0) * z w =
            ∑ w ∈ Finset.univ.filter (fun w : Fin 32 ↦ vtx5 w i = side),
              segreGrad r' (vtxBit (fun j ↦ vtx5 w (i.succAbove j))) * z w := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
        rw [hif]
        refine Finset.sum_bij (fun w _ ↦ vtxBit (fun j ↦ vtx5 w (i.succAbove j))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w1 hw1 w2 hw2 heq
          have h1 := (Finset.mem_filter.mp hw1).2
          have h2 := (Finset.mem_filter.mp hw2).2
          have hv : ∀ j : Fin 4, vtx5 w1 (i.succAbove j) = vtx5 w2 (i.succAbove j) := by
            intro j
            have := congrFun (congrArg vtx heq) j
            simpa only [vtx_vtxBit] using this
          have h5inj : ∀ u v : Fin 32, vtx5 u = vtx5 v → u = v := by decide +kernel
          have hcov : ∀ (a m : Fin 5), m = a ∨ ∃ j : Fin 4, m = a.succAbove j := by decide
          apply h5inj; funext m
          rcases hcov i m with rfl | ⟨j, rfl⟩
          · exact h1.trans h2.symm
          · exact hv j
        · intro v _
          refine ⟨insertBit v i side, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [vtx_insertBit_eq']; simp
          · apply vtx_injective; funext j; rw [vtx_vtxBit, vtx_insertBit_eq']; simp
        · intro w hw
          have hwi := (Finset.mem_filter.mp hw).2
          have h5inj : ∀ u v : Fin 32, vtx5 u = vtx5 v → u = v := by decide +kernel
          have hcov : ∀ (a m : Fin 5), m = a ∨ ∃ j : Fin 4, m = a.succAbove j := by decide
          have hrew : insertBit (vtxBit (fun j ↦ vtx5 w (i.succAbove j))) i side = w := by
            apply h5inj; funext m; rw [vtx_insertBit_eq']
            rcases hcov i m with rfl | ⟨j, rfl⟩
            · simpa using hwi.symm
            · simp [vtx_vtxBit]
          rw [hrew]
      rw [hface_sum k.castSucc true, hface_sum k.succ true, hface_sum k.castSucc false, hface_sum k.succ false]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hfactor : ∀ (a b c d x : K), (a * x - b * x) + r' k * (c * x - d * x) =
          ((a - b) + r' k * (c - d)) * x := fun _ _ _ _ _ ↦ by ring
      rw [hfactor]
      have hpt : (if vtx5 w k.castSucc = true then segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.castSucc.succAbove j))) else 0) -
          (if vtx5 w k.succ = true then segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.succ.succAbove j))) else 0) +
          r' k * ((if vtx5 w k.castSucc = false then segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.castSucc.succAbove j))) else 0) -
                  (if vtx5 w k.succ = false then segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.succ.succAbove j))) else 0)) = 0 := by
        have hgrad_eq : ∀ (a b : Bool), vtx5 w k.castSucc = a → vtx5 w k.succ = b →
            (if b = true then (1 : K) else r' k) *
              segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.succ.succAbove j))) =
            (if a = true then (1 : K) else r' k) *
              segreGrad r' (vtxBit (fun j ↦ vtx5 w (k.castSucc.succAbove j))) := by
          intro a b ha hb
          unfold segreGrad
          simp only [vtx_vtxBit]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have hcs : k.castSucc.succAbove k = k.succ := by
            apply Fin.ext; simp [Fin.succAbove]
          have hs : k.succ.succAbove k = k.castSucc := by
            apply Fin.ext; simp [Fin.succAbove]
          rw [hcs, hs, ha, hb]
          have hprod_eq : ∏ j ∈ Finset.univ.erase k,
              (if vtx5 w (k.succ.succAbove j) = true then (1 : K) else r' j) =
              ∏ j ∈ Finset.univ.erase k,
              (if vtx5 w (k.castSucc.succAbove j) = true then (1 : K) else r' j) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j.val ≠ k.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
            have hidx : k.succ.succAbove j = k.castSucc.succAbove j := by
              apply Fin.ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
              split_ifs <;> omega
            rw [hidx]
          rw [hprod_eq]; ring
        cases ha : vtx5 w k.castSucc <;> cases hb : vtx5 w k.succ
        · have hg := hgrad_eq false false ha hb; simp only [Bool.false_eq_true, ite_false] at hg
          simp only [Bool.false_eq_true, ite_false, ite_true, sub_self, zero_add]
          linear_combination -hg
        · have hg := hgrad_eq false true ha hb; simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at hg
          simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, sub_zero, zero_sub]
          linear_combination -hg
        · have hg := hgrad_eq true false ha hb; simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at hg
          simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, sub_zero, zero_sub]
          linear_combination -hg
        · have hg := hgrad_eq true true ha hb; simp only [ite_true, one_mul] at hg
          simp only [Bool.true_eq_false, ite_false, ite_true, sub_self, mul_zero, add_zero]
          linear_combination -hg
      rw [hpt, zero_mul]
    have hall_up : ∀ (n : ℕ) (hn : n < 5),
        ∑ v : Fin 16, segreGrad (r ∘ Fin.rev) v * x' (insertBit v ⟨n, hn⟩ true) = 0 := by
      intro n
      induction n with
      | zero => intro _; exact linSolTorus_upper0_face (r ∘ Fin.rev) e
      | succ m ih =>
        intro hm
        have hm' : m < 5 := by omega
        have hk : m < 4 := by omega
        have hstep := hseg_id (r ∘ Fin.rev) x' ⟨m, hk⟩
        have h0 : ∑ v : Fin 16, segreGrad (r ∘ Fin.rev) v * x' (insertBit v (⟨m, hk⟩ : Fin 4).castSucc true) = 0 := ih hm'
        have hl0 := linSolTorus_lower_face (r ∘ Fin.rev) e (⟨m, hk⟩ : Fin 4).castSucc
        have hl1 := linSolTorus_lower_face (r ∘ Fin.rev) e (⟨m, hk⟩ : Fin 4).succ
        rw [h0, hl0, hl1] at hstep
        have hsucc : (⟨m, hk⟩ : Fin 4).succ = ⟨m + 1, hm⟩ := rfl
        rw [hsucc] at hstep
        linear_combination -hstep
    exact hall_up (0 : Fin 5).rev.val (0 : Fin 5).rev.isLt
  have hy_eq : y = linSolTorus r (fun a ↦ y (initBit a)) := linSolTorus_unique hlow_y hup0_y
  have hev (F : MvPolynomial (Vertex 4) K) (i : Fin 5) (side : Bool) :
      MvPolynomial.eval (faceEval x' i side) (rename revV4 F) = MvPolynomial.eval (faceEval y i.rev side) F := by
    rw [eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f F) ?_; funext v
    simp only [Function.comp_apply, faceEval, y, revBit5_insertBit, Fin.rev_rev]
    congr 2; conv_lhs => rw [← vtx_vtxBit v]
    rw [← vtx_revBit, vtxBit_vtx]
  unfold pairConsecDefect; dsimp only
  change MvPolynomial.eval (faceEval x' face.castSucc true) (rename revV4 Fup) -
    MvPolynomial.eval (faceEval x' face.succ true) (rename revV4 Fup) +
    (r ∘ Fin.rev) face * (MvPolynomial.eval (faceEval x' face.castSucc false) (rename revV4 Flo) -
      MvPolynomial.eval (faceEval x' face.succ false) (rename revV4 Flo)) = 0
  rw [hev Fup face.castSucc true, hev Fup face.succ true,
      hev Flo face.castSucc false, hev Flo face.succ false,
      rev_castSucc, rev_succ]
  have hd0 := hdef (fun a ↦ y (initBit a)) face.rev
  unfold pairConsecDefect at hd0; dsimp only at hd0; rw [← hy_eq] at hd0
  dsimp only [Function.comp_apply]
  linear_combination -hd0

end PairDefectSymmetries

/-! ## 3. Degree-4 Quadruple Indexing (`1820` cols) + Y-Coord 24-Rule & Antisym Row Builders -/

section Degree4Rows

/-- All 1,820 strictly increasing quadruples `(a, b, c, d)` in `Fin 16` in lexicographic order. -/
def allQuadsList : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun a ↦
    (List.finRange 16).flatMap fun b ↦
      if a < b then
        (List.finRange 16).flatMap fun c ↦
          if b < c then
            (List.finRange 16).filterMap fun d ↦ if c < d then some (a, b, c, d) else none
          else []
      else []

set_option maxRecDepth 200000 in
theorem allQuadsList_length : allQuadsList.length = 1820 := by decide +kernel

/-- The `k`-th strictly increasing quadruple `(a, b, c, d)` in `Fin 16`. -/
def quadOf (k : Fin 1820) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  allQuadsList[k.val]'(by rw [allQuadsList_length]; exact k.isLt)

def _p_GlobalO1Branch1_PairDagEngine_binom4 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) / 24
def _p_GlobalO1Branch1_PairDagEngine_binom3 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6
def _p_GlobalO1Branch1_PairDagEngine_binom2 (n : ℕ) : ℕ := n * (n - 1) / 2

/-- O(1) lexicographic index in `0..1819` of a strictly increasing quadruple `0 ≤ a < b < c < d < 16`. -/
def quadIdxSorted (a b c d : ℕ) : ℕ :=
  (1820 - _p_GlobalO1Branch1_PairDagEngine_binom4 (16 - a)) + (_p_GlobalO1Branch1_PairDagEngine_binom3 (15 - a) - _p_GlobalO1Branch1_PairDagEngine_binom3 (16 - b)) +
  (_p_GlobalO1Branch1_PairDagEngine_binom2 (15 - b) - _p_GlobalO1Branch1_PairDagEngine_binom2 (16 - c)) + (d - c - 1)

/-- Sort 4 `Fin 16` values into ascending order (4-element sorting network). -/
def sort4 (a b c d : Fin 16) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  let p1 := if a ≤ b then (a, b) else (b, a)
  let p2 := if c ≤ d then (c, d) else (d, c)
  let p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  let p4 := if p1.2 ≤ p2.2 then (p1.2, p2.2) else (p2.2, p1.2)
  let p5 := if p3.2 ≤ p4.1 then (p3.2, p4.1) else (p4.1, p3.2)
  (p3.1, p5.1, p5.2, p4.2)

/-- O(1) column index in `0..1819` of an unordered 4-tuple of distinct elements in `Fin 16`. -/
def quadIdx4 (a b c d : Fin 16) : ℕ :=
  let q := sort4 a b c d
  quadIdxSorted q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val

private def checkAllQuadsIdx : Bool :=
  let rec go (idx : ℕ) : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) → Bool
    | [] => idx == 1820
    | (a, b, c, d) :: rest =>
      decide (a < b) && decide (b < c) && decide (c < d) &&
      (quadIdxSorted a.val b.val c.val d.val == idx) && go (idx + 1) rest
  go 0 allQuadsList

set_option maxRecDepth 200000 in
private theorem allQuadsIdx_ok : checkAllQuadsIdx = true := by decide +kernel

private theorem quadOf_spec (k : Fin 1820) :
    let q := quadOf k
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    quadIdxSorted q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val = k.val := by
  have hgo : ∀ (ls : List (Fin 16 × Fin 16 × Fin 16 × Fin 16)) (idx : ℕ),
      checkAllQuadsIdx.go idx ls = true →
      ∀ (j : ℕ) (hj : j < ls.length),
        let q := ls[j]'hj
        q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
        quadIdxSorted q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val = idx + j := by
    intro ls
    induction ls with
    | nil => intro _ _ j hj; simp at hj
    | cons q rest ih =>
      intro idx hok j hj
      rcases q with ⟨a, b, c, d⟩
      simp only [checkAllQuadsIdx.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      cases j with
      | zero => exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, by simpa using hok.1.2⟩
      | succ j' =>
        have hres := ih (idx + 1) hok.2 j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
  have h := hgo allQuadsList 0 allQuadsIdx_ok k.val (by rw [allQuadsList_length]; exact k.isLt)
  simpa [quadOf] using h

theorem quadIdxSorted_lt_1820 {a b c d : Fin 16} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    quadIdxSorted a.val b.val c.val d.val < 1820 := by
  have hall : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      quadIdxSorted a.val b.val c.val d.val < 1820 := by decide +kernel
  exact hall a b c d hab hbc hcd

theorem quadOf_quadIdxSorted {a b c d : Fin 16} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    quadOf ⟨quadIdxSorted a.val b.val c.val d.val, quadIdxSorted_lt_1820 hab hbc hcd⟩ = (a, b, c, d) := by
  -- Prove by injectivity of `quadIdxSorted` on strictly increasing 4-tuples, plus surjectivity of `quadOf`!
  have hinj : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Fin 16,
      a1 < b1 → b1 < c1 → c1 < d1 → a2 < b2 → b2 < c2 → c2 < d2 →
      quadIdxSorted a1.val b1.val c1.val d1.val = quadIdxSorted a2.val b2.val c2.val d2.val →
      (a1, b1, c1, d1) = (a2, b2, c2, d2) := by
    intro a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 h5 h6 heq
    have hmono_a : ∀ x y : Fin 16, x < y →
        1820 - _p_GlobalO1Branch1_PairDagEngine_binom4 (16 - x.val) + _p_GlobalO1Branch1_PairDagEngine_binom3 (15 - x.val) ≤ 1820 - _p_GlobalO1Branch1_PairDagEngine_binom4 (16 - y.val) := by decide +kernel
    have hlt_b : ∀ x y : Fin 16, x < y →
        (_p_GlobalO1Branch1_PairDagEngine_binom3 (15 - x.val) - _p_GlobalO1Branch1_PairDagEngine_binom3 (16 - y.val)) + _p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y.val) ≤ _p_GlobalO1Branch1_PairDagEngine_binom3 (15 - x.val) := by decide +kernel
    have hlt_c : ∀ y z w : Fin 16, y < z → z < w →
        (_p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y.val) - _p_GlobalO1Branch1_PairDagEngine_binom2 (16 - z.val)) + (w.val - z.val - 1) < _p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y.val) := by decide +kernel
    have hmono_b : ∀ x y1 y2 : Fin 16, x < y1 → y1 < y2 →
        (_p_GlobalO1Branch1_PairDagEngine_binom3 (15 - x.val) - _p_GlobalO1Branch1_PairDagEngine_binom3 (16 - y1.val)) + _p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y1.val) ≤
          _p_GlobalO1Branch1_PairDagEngine_binom3 (15 - x.val) - _p_GlobalO1Branch1_PairDagEngine_binom3 (16 - y2.val) := by decide +kernel
    have hmono_c : ∀ y z1 z2 w1 : Fin 16, y < z1 → z1 < z2 → z1 < w1 →
        (_p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y.val) - _p_GlobalO1Branch1_PairDagEngine_binom2 (16 - z1.val)) + (w1.val - z1.val - 1) <
          _p_GlobalO1Branch1_PairDagEngine_binom2 (15 - y.val) - _p_GlobalO1Branch1_PairDagEngine_binom2 (16 - z2.val) := by decide +kernel
    have ha : a1 = a2 := by
      rcases lt_trichotomy a1 a2 with hlt | he | hgt
      · exfalso
        have hA := hmono_a a1 a2 hlt
        have hB := hlt_b a1 b1 h1
        have hC := hlt_c b1 c1 d1 h2 h3
        unfold quadIdxSorted at heq; omega
      · exact he
      · exfalso
        have hA := hmono_a a2 a1 hgt
        have hB := hlt_b a2 b2 h4
        have hC := hlt_c b2 c2 d2 h5 h6
        unfold quadIdxSorted at heq; omega
    subst ha
    have hb : b1 = b2 := by
      rcases lt_trichotomy b1 b2 with hlt | he | hgt
      · exfalso
        have hB := hmono_b a1 b1 b2 h1 hlt
        have hC := hlt_c b1 c1 d1 h2 h3
        unfold quadIdxSorted at heq; omega
      · exact he
      · exfalso
        have hB := hmono_b a1 b2 b1 h4 hgt
        have hC := hlt_c b2 c2 d2 h5 h6
        unfold quadIdxSorted at heq; omega
    subst hb
    have hc : c1 = c2 := by
      rcases lt_trichotomy c1 c2 with hlt | he | hgt
      · exfalso
        have hC := hmono_c b1 c1 c2 d1 h2 hlt h3
        unfold quadIdxSorted at heq; omega
      · exact he
      · exfalso
        have hC := hmono_c b1 c2 c1 d2 h5 hgt h6
        unfold quadIdxSorted at heq; omega
    subst hc
    have hd : d1 = d2 := by
      apply Fin.ext; unfold quadIdxSorted at heq
      have : c1.val < d1.val := h3; have : c1.val < d2.val := h6; omega
    subst hd; rfl
  let k : Fin 1820 := ⟨quadIdxSorted a.val b.val c.val d.val, quadIdxSorted_lt_1820 hab hbc hcd⟩
  have hsp := quadOf_spec k
  exact hinj _ _ _ _ a b c d hsp.1 hsp.2.1 hsp.2.2.1 hab hbc hcd hsp.2.2.2

/-- Y-coordinate vector `yLo4 r Flo : ℕ → K` for degree-4 multiaffine `Flo`:
`yLo4 r Flo k = (g_{q0} * g_{q1} * g_{q2} * g_{q3})⁻¹ * Flo.coeff (sqExp {vtx q0, vtx q1, vtx q2, vtx q3})`. -/
noncomputable def yLo4 {K : Type*} [Field K] (r : Fin 4 → K)
    (Flo : MvPolynomial (Vertex 4) K) (k : ℕ) : K :=
  if h : k < 1820 then
    let q := quadOf ⟨k, h⟩
    (segreGrad r q.1 * segreGrad r q.2.1 * segreGrad r q.2.2.1 * segreGrad r q.2.2.2)⁻¹ *
      Flo.coeff (sqExp ({vtx q.1, vtx q.2.1, vtx q.2.2.1, vtx q.2.2.2} : Finset (Vertex 4)))
  else 0

theorem pSegreGrad_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) : segreGrad r v ≠ 0 := by
  unfold segreGrad
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs
  · exact one_ne_zero
  · exact hr i

private theorem sort4_spec {a b c d : Fin 16}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let q := sort4 a b c d
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 16)) = {a, b, c, d} := by
  have hle_set : ∀ (x y : Fin 16) (p : Fin 16 × Fin 16), p = (if x ≤ y then (x, y) else (y, x)) →
      p.1 ≤ p.2 ∧ p.1 ≤ x ∧ p.1 ≤ y ∧ x ≤ p.2 ∧ y ≤ p.2 ∧
      (p.1 = x ∨ p.1 = y) ∧ (p.2 = x ∨ p.2 = y) ∧
      ({p.1, p.2} : Finset (Fin 16)) = {x, y} := by
    intro x y p hp; subst hp; split_ifs with h
    · exact ⟨h, le_rfl, h, h, le_rfl, Or.inl rfl, Or.inr rfl, rfl⟩
    · have h' := le_of_not_ge h
      exact ⟨h', h', le_rfl, le_rfl, h', Or.inr rfl, Or.inl rfl, Finset.pair_comm y x⟩
  dsimp only [sort4]
  generalize hp1_eq : (if a ≤ b then (a, b) else (b, a)) = p1
  generalize hp2_eq : (if c ≤ d then (c, d) else (d, c)) = p2
  generalize hp3_eq : (if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)) = p3
  generalize hp4_eq : (if p1.2 ≤ p2.2 then (p1.2, p2.2) else (p2.2, p1.2)) = p4
  generalize hp5_eq : (if p3.2 ≤ p4.1 then (p3.2, p4.1) else (p4.1, p3.2)) = p5
  obtain ⟨h1_le, _, _, _, _, _, _, h1_set⟩ := hle_set a b p1 hp1_eq.symm
  obtain ⟨h2_le, _, _, _, _, _, _, h2_set⟩ := hle_set c d p2 hp2_eq.symm
  obtain ⟨h3_le, h3_l1, h3_l2, _, _, _, h3_r, h3_set⟩ := hle_set p1.1 p2.1 p3 hp3_eq.symm
  obtain ⟨h4_le, _, _, h4_u1, h4_u2, h4_l, _, h4_set⟩ := hle_set p1.2 p2.2 p4 hp4_eq.symm
  obtain ⟨h5_le, _, _, _, _, h5_l, h5_r, h5_set⟩ := hle_set p3.2 p4.1 p5 hp5_eq.symm
  have hset : ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16)) = {a, b, c, d} := by
    have hpair_union : ∀ w x y z : Fin 16,
        ({w, x, y, z} : Finset (Fin 16)) = {w, x} ∪ {y, z} := fun w x y z ↦ by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
    have hswap_mid : ∀ w x y z : Fin 16,
        ({w, x, y, z} : Finset (Fin 16)) = {w, z} ∪ {x, y} := fun w x y z ↦ by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    have hswap_alt : ∀ w x y z : Fin 16,
        ({w, x, y, z} : Finset (Fin 16)) = {w, y} ∪ {x, z} := fun w x y z ↦ by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    calc ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16))
        = {p3.1, p4.2} ∪ {p5.1, p5.2} := hswap_mid _ _ _ _
      _ = {p3.1, p4.2} ∪ {p3.2, p4.1} := by rw [h5_set]
      _ = {p3.1, p3.2} ∪ {p4.1, p4.2} := by
          rw [← hswap_mid, hpair_union]
      _ = {p1.1, p2.1} ∪ {p1.2, p2.2} := by rw [h3_set, h4_set]
      _ = {p1.1, p1.2} ∪ {p2.1, p2.2} := by
          rw [← hpair_union, hswap_alt]
      _ = {a, b} ∪ {c, d} := by rw [h1_set, h2_set]
      _ = {a, b, c, d} := (hpair_union _ _ _ _).symm
  have hle1 : p3.1 ≤ p5.1 := by
    rcases h5_l with h | h <;> rw [h]
    · exact h3_le
    · rcases h4_l with h4 | h4 <;> rw [h4]
      · exact le_trans h3_l1 h1_le
      · exact le_trans h3_l2 h2_le
  have hle3 : p5.2 ≤ p4.2 := by
    rcases h5_r with h | h <;> rw [h]
    · rcases h3_r with h3 | h3 <;> rw [h3]
      · exact le_trans h1_le h4_u1
      · exact le_trans h2_le h4_u2
    · exact h4_le
  have hcard : ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16)).card = 4 := by
    rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hle3card : ∀ x y z : Fin 16, ({x, y, z} : Finset (Fin 16)).card ≤ 3 := fun x y z ↦ by
    have hA := Finset.card_insert_le x ({y, z} : Finset (Fin 16))
    have hB := Finset.card_insert_le y ({z} : Finset (Fin 16))
    rw [Finset.card_singleton] at hB; omega
  have hne1 : p3.1 ≠ p5.1 := fun h ↦ by
    have hs : ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16)) = {p5.1, p5.2, p4.2} := by
      rw [h]; ext z; simp
    rw [hs] at hcard; have := hle3card p5.1 p5.2 p4.2; omega
  have hne2 : p5.1 ≠ p5.2 := fun h ↦ by
    have hs : ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16)) = {p3.1, p5.2, p4.2} := by
      rw [h]; ext z; simp
    rw [hs] at hcard; have := hle3card p3.1 p5.2 p4.2; omega
  have hne3 : p5.2 ≠ p4.2 := fun h ↦ by
    have hs : ({p3.1, p5.1, p5.2, p4.2} : Finset (Fin 16)) = {p3.1, p5.1, p4.2} := by
      rw [h]; ext z; simp
    rw [hs] at hcard; have := hle3card p3.1 p5.1 p4.2; omega
  exact ⟨lt_of_le_of_ne hle1 hne1, lt_of_le_of_ne h5_le hne2, lt_of_le_of_ne hle3 hne3, hset⟩

theorem yLo4_quadIdx4 {K : Type*} [Field K] {r : Fin 4 → K}
    (Flo : MvPolynomial (Vertex 4) K) {a b c d : Fin 16}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    yLo4 r Flo (quadIdx4 a b c d) =
      (segreGrad r a * segreGrad r b * segreGrad r c * segreGrad r d)⁻¹ *
        Flo.coeff (sqExp ({vtx a, vtx b, vtx c, vtx d} : Finset (Vertex 4))) := by
  obtain ⟨h1, h2, h3, hset⟩ := sort4_spec hab hac had hbc hbd hcd
  set q := sort4 a b c d
  have hlt : quadIdx4 a b c d < 1820 := quadIdxSorted_lt_1820 h1 h2 h3
  unfold yLo4; rw [dite_eq_left hlt]; dsimp only
  have hq : quadOf ⟨quadIdx4 a b c d, hlt⟩ = q := quadOf_quadIdxSorted h1 h2 h3
  rw [hq]
  have hfin : ({vtx q.1, vtx q.2.1, vtx q.2.2.1, vtx q.2.2.2} : Finset (Vertex 4)) =
      {vtx a, vtx b, vtx c, vtx d} := by
    have := congrArg (Finset.image vtx) hset
    simpa [Finset.image_insert, Finset.image_singleton] using this
  have hprod : segreGrad r q.1 * segreGrad r q.2.1 * segreGrad r q.2.2.1 * segreGrad r q.2.2.2 =
      segreGrad r a * segreGrad r b * segreGrad r c * segreGrad r d := by
    have hq01 : q.1 ≠ q.2.1 := ne_of_lt h1
    have hq02 : q.1 ≠ q.2.2.1 := ne_of_lt (lt_trans h1 h2)
    have hq03 : q.1 ≠ q.2.2.2 := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
    have hq12 : q.2.1 ≠ q.2.2.1 := ne_of_lt h2
    have hq13 : q.2.1 ≠ q.2.2.2 := ne_of_lt (lt_trans h2 h3)
    have hq23 : q.2.2.1 ≠ q.2.2.2 := ne_of_lt h3
    have hp := congrArg (fun S : Finset (Fin 16) ↦ ∏ x ∈ S, segreGrad r x) hset
    rw [Finset.prod_insert (by simp [hq01, hq02, hq03]),
        Finset.prod_insert (by simp [hq12, hq13]), Finset.prod_pair hq23,
        Finset.prod_insert (by simp [hab, hac, had]),
        Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd] at hp
    linear_combination hp
  rw [hfin, hprod]

theorem homogSqPart_four_eq_zero_of_yLo4 {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo : MvPolynomial (Vertex 4) K} (hLo : homogSqPart 4 Flo = Flo)
    (hy : ∀ k < 1820, yLo4 r Flo k = 0) : Flo = 0 := by
  classical
  rw [← hLo]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
  have hSimg : (S.image vtxBit).card = 4 :=
    (Finset.card_image_of_injective _ (fun a b h ↦ by rw [← vtx_vtxBit a, ← vtx_vtxBit b, h])).trans hcard
  obtain ⟨a, ha, hrest3⟩ := Finset.card_eq_succ.mp hSimg
  obtain ⟨b, hb, hrest2⟩ := Finset.card_eq_succ.mp hrest3.2.2
  obtain ⟨c, d, hcd, hrest_eq⟩ := Finset.card_eq_two.mp hrest2.2.2
  have hSeq : S.image vtxBit = {a, b, c, d} := by rw [← hrest3.2.1, ← hrest2.2.1, hrest_eq]
  have hab : a ≠ b := fun h ↦ hrest3.1 (by rw [← hrest2.2.1, h]; simp)
  have hac : a ≠ c := fun h ↦ hrest3.1 (by rw [← hrest2.2.1, hrest_eq, h]; simp)
  have had : a ≠ d := fun h ↦ hrest3.1 (by rw [← hrest2.2.1, hrest_eq, h]; simp)
  have hbc : b ≠ c := fun h ↦ hrest2.1 (by rw [hrest_eq, h]; simp)
  have hbd : b ≠ d := fun h ↦ hrest2.1 (by rw [hrest_eq, h]; simp)
  have hSv : S = {vtx a, vtx b, vtx c, vtx d} := by
    have := congrArg (Finset.image vtx) hSeq
    have hleft : (S.image vtxBit).image vtx = S := by
      ext v; simp only [Finset.mem_image]
      exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, vtx_vtxBit]; exact hw,
             fun hv ↦ ⟨vtxBit v, ⟨v, hv, rfl⟩, vtx_vtxBit v⟩⟩
    simpa [hleft, Finset.image_insert, Finset.image_singleton] using this
  have hlt : quadIdx4 a b c d < 1820 := by
    obtain ⟨h1, h2, h3, _⟩ := sort4_spec hab hac had hbc hbd hcd
    exact quadIdxSorted_lt_1820 h1 h2 h3
  have hy0 := hy (quadIdx4 a b c d) hlt
  rw [yLo4_quadIdx4 Flo hab hac had hbc hbd hcd, ← hSv] at hy0
  have hne : (segreGrad r a * segreGrad r b * segreGrad r c * segreGrad r d)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr a)
      (pSegreGrad_ne_zero hr b)) (pSegreGrad_ne_zero hr c)) (pSegreGrad_ne_zero hr d))
  rw [(mul_eq_zero.mp hy0).resolve_left hne, map_zero, zero_mul]

/-- Fast pure-`Nat` bit test for `Fin 16` vertices (avoids `OppositeVertex4` in kernel reduction). -/
def vtxFast (a : Fin 16) (i : Fin 4) : Bool := ((a.val >>> i.val) &&& 1) == 1

theorem vtxFast_eq (a : Fin 16) (i : Fin 4) : vtxFast a i = vtx a i := by
  revert a i; decide +kernel

/-- Fast pure-`Nat` bit test for `Fin 32` vertices. -/
def vtx5Fast (w : Fin 32) (i : Fin 5) : Bool := ((w.val >>> i.val) &&& 1) == 1

theorem vtx5Fast_eq (w : Fin 32) (i : Fin 5) : vtx5Fast w i = vtx5 w i := by
  revert w i; decide +kernel

/-- Fast pure-`Nat` support check for `adjSol`. -/
def pairAdjSuppFast (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) : Bool :=
  match j.val with
  | 0 => (vtx5Fast w 2 == b 0) && (vtx5Fast w 3 == b 1) && (vtx5Fast w 4 == b 2)
  | 1 => (vtx5Fast w 0 == b 0) && (vtx5Fast w 3 == b 1) && (vtx5Fast w 4 == b 2)
  | 2 => (vtx5Fast w 0 == b 0) && (vtx5Fast w 1 == b 1) && (vtx5Fast w 4 == b 2)
  | _ => (vtx5Fast w 0 == b 0) && (vtx5Fast w 1 == b 1) && (vtx5Fast w 2 == b 2)

theorem pairAdjSuppFast_eq (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) :
    pairAdjSuppFast j b w = pairAdjSupp j b w := by
  have hb : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
  rw [hb]; generalize b 0 = b0, b 1 = b1, b 2 = b2
  revert j b0 b1 b2 w; decide +kernel

/-- Fast symbolic `segreGrad` using `vtxFast` (zero `List.finRange` or `OppositeVertex4` overhead). -/
def segreGradFast (rSub : Fin 4 → FPoly) (v : Fin 16) : FPoly :=
  let p0 := if vtxFast v 0 then [(1, [])] else rSub 0
  let p1 := if vtxFast v 1 then p0 else fastPmul p0 (rSub 1)
  let p2 := if vtxFast v 2 then p1 else fastPmul p1 (rSub 2)
  if vtxFast v 3 then p2 else fastPmul p2 (rSub 3)

theorem eval_segreGradFast {K : Type*} [CommRing K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hrSub : ∀ i, FPoly.eval (rSub i) c = r i) (v : Fin 16) :
    FPoly.eval (segreGradFast rSub v) c = segreGrad r v := by
  unfold segreGradFast segreGrad
  rw [Fin.prod_univ_four, vtxFast_eq, vtxFast_eq, vtxFast_eq, vtxFast_eq]
  cases vtx v 0 <;> cases vtx v 1 <;> cases vtx v 2 <;> cases vtx v 3 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, eval_fastPmul, hrSub] <;>
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, mul_one, one_mul, add_zero]

/-- Symbolic `adjSol r j b w` as an `FPoly` for an arbitrary parameter substitution `rSub`. -/
def adjSolSym (rSub : Fin 4 → FPoly) (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) : FPoly :=
  if pairAdjSuppFast j b w then
    let negRj := pscale (-1, []) (rSub j)
    let e := (if vtx5Fast w j.castSucc then 1 else 0) + (if vtx5Fast w j.succ then 1 else 0)
    match e with
    | 0 => [(1, [])]
    | 1 => negRj
    | _ => fastPmul negRj negRj
  else []

theorem eval_adjSolSym {K : Type*} [CommRing K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    (j : Fin 4) (b : Fin 3 → Bool) (w : Fin 32) :
    FPoly.eval (adjSolSym rSub j b w) c = adjSol r j b w := by
  unfold adjSolSym adjSol
  rw [pairAdjSuppFast_eq, vtx5Fast_eq, vtx5Fast_eq]
  unfold pairAdjSupp
  have hiff : ((vtx5 w (otherCoords j 0) == b 0) && (vtx5 w (otherCoords j 1) == b 1) &&
      (vtx5 w (otherCoords j 2) == b 2)) = true ↔
      (vtx5 w (otherCoords j 0) = b 0 ∧ vtx5 w (otherCoords j 1) = b 1 ∧ vtx5 w (otherCoords j 2) = b 2) := by
    simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
  by_cases hcond : vtx5 w (otherCoords j 0) = b 0 ∧ vtx5 w (otherCoords j 1) = b 1 ∧ vtx5 w (otherCoords j 2) = b 2
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    cases h1 : vtx5 w j.castSucc <;> cases h2 : vtx5 w j.succ <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, zero_add, Nat.reduceAdd,
        eval_fastPmul, eval_pscale, hrSub j, FMono.eval_nil, Int.cast_neg, Int.cast_one,
        pow_zero, pow_one, pow_two, mul_one]
    · simp [FPoly.eval, FMono.eval]
    · ring
    · ring
    · ring
  · have hf : ((vtx5 w (otherCoords j 0) == b 0) && (vtx5 w (otherCoords j 1) == b 1) &&
        (vtx5 w (otherCoords j 2) == b 2)) = false := by
      cases h : ((vtx5 w (otherCoords j 0) == b 0) && (vtx5 w (otherCoords j 1) == b 1) &&
        (vtx5 w (otherCoords j 2) == b 2))
      · rfl
      · exact absurd (hiff.mp h) hcond
    simp [hf, hcond, FPoly.eval]

/-- Raw symbolic Y-coordinate weight `segreGradFast rSub q * adjSolSym rSub R.j R.b (insertBitFast q R.k.castSucc false)`. -/
def rawRuleWeight (rSub : Fin 4 → FPoly) (idx : Fin 24) (q : Fin 16) : FPoly :=
  let R := pairCleanRule idx
  fastPmul (segreGradFast rSub q) (adjSolSym rSub R.j R.b (insertBitFast q R.k.castSucc false))

theorem eval_rawRuleWeight {K : Type*} [CommRing K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hrSub : ∀ i, FPoly.eval (rSub i) c = r i) (idx : Fin 24) (q : Fin 16) :
    FPoly.eval (rawRuleWeight rSub idx q) c =
      segreGrad r q * adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit q (pairCleanRule idx).k.castSucc false) := by
  unfold rawRuleWeight
  rw [eval_fastPmul, eval_segreGradFast hrSub, insertBitFast_eq, eval_adjSolSym hrSub]

/-- Build a single Condition-1 Y-coordinate row for rule `idx` and triple `(a, b, c)` in `d = 4`
(returns `[]` if preconditions fail, so soundness holds unconditionally for ALL specs!). -/
def ruleCond1Row4 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a b c : Fin 16) : LinRow :=
  let R := pairCleanRule idx
  let badCnt := (if vtxFast a R.tAxis == R.tBad then 1 else 0) +
                (if vtxFast b R.tAxis == R.tBad then 1 else 0) +
                (if vtxFast c R.tAxis == R.tBad then 1 else 0)
  if (a < b) && (b < c) && (2 ≤ badCnt) then
    let terms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) || (q == c) then none
      else some [(quadIdx4 a b c q, rawRuleWeight rSub idx q)]
    linSum 4 terms
  else []

/-- Build a single Condition-2 Y-coordinate row for rule `idx`, good pair `(a, b)`, and bad pair
`(u1, u2)` in `d = 4` (returns `[]` if preconditions fail). -/
def ruleCond2Row4 (rSub : Fin 4 → FPoly) (idx : Fin 24) (a b u1 u2 : Fin 16) : LinRow :=
  let R := pairCleanRule idx
  if (a < b) && (vtxFast a R.tAxis == !R.tBad) && (vtxFast b R.tAxis == !R.tBad) &&
     (vtxFast u1 R.tAxis == R.tBad) && (vtxFast u2 R.tAxis == R.tBad) then
    let posTerms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) || (q == u1) then none
      else some [(quadIdx4 a b u1 q, rawRuleWeight rSub idx q)]
    let negTerms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) || (q == u2) then none
      else some [(quadIdx4 a b u2 q, pscale (-1, []) (rawRuleWeight rSub idx q))]
    linSum 8 (posTerms ++ negTerms)
  else []

private theorem sum_qList_eq_qFinset {K : Type*} [AddCommMonoid K] (idx : Fin 24) (f : Fin 16 → K) :
    ((pairCleanRule idx).qList.map f).sum = ∑ v ∈ (pairCleanRule idx).qFinset, f (vtxBit v) := by
  have hlt : (pairCleanRule idx).q0 < (pairCleanRule idx).q1 ∧
      (pairCleanRule idx).q1 < (pairCleanRule idx).q2 ∧
      (pairCleanRule idx).q2 < (pairCleanRule idx).q3 := by
    have hall : ∀ i : Fin 24,
        (pairCleanRule i).q0 < (pairCleanRule i).q1 ∧
        (pairCleanRule i).q1 < (pairCleanRule i).q2 ∧
        (pairCleanRule i).q2 < (pairCleanRule i).q3 := by decide +kernel
    exact hall idx
  have hne01 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q1 := vtx_injective.ne (ne_of_lt hlt.1)
  have hne02 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt (lt_trans hlt.1 hlt.2.1))
  have hne03 : vtx (pairCleanRule idx).q0 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans (lt_trans hlt.1 hlt.2.1) hlt.2.2))
  have hne12 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q2 := vtx_injective.ne (ne_of_lt hlt.2.1)
  have hne13 : vtx (pairCleanRule idx).q1 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt (lt_trans hlt.2.1 hlt.2.2))
  have hne23 : vtx (pairCleanRule idx).q2 ≠ vtx (pairCleanRule idx).q3 := vtx_injective.ne (ne_of_lt hlt.2.2)
  simp only [PairCleanRule.qList, PairCleanRule.qFinset, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
  simp only [vtxBit_vtx]

private theorem eval_qTerms4 {K : Type*} [Field K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    (Flo : MvPolynomial (Vertex 4) K) (idx : Fin 24) {a b c0 : Fin 16}
    (hab : a ≠ b) (hac : a ≠ c0) (hbc : b ≠ c0) :
    let R := pairCleanRule idx
    let w : Vertex 4 → K := faceEval (adjSol r R.j R.b) R.k.castSucc false
    let terms := R.qList.filterMap fun q ↦
      if (q == a) || (q == b) || (q == c0) then none
      else some [(quadIdx4 a b c0 q, rawRuleWeight rSub idx q)]
    (segreGrad r a * segreGrad r b * segreGrad r c0) *
      (terms.map (linEval c (yLo4 r Flo))).sum =
    ∑ v ∈ R.qFinset,
      if v ∈ ({vtx a, vtx b, vtx c0} : Finset (Vertex 4)) then 0
      else w v * Flo.coeff (sqExp (insert v {vtx a, vtx b, vtx c0})) := by
  classical
  dsimp only
  have hfilt : ∀ (ls : List (Fin 16)),
      ((ls.filterMap fun q ↦
          if (q == a) || (q == b) || (q == c0) then none
          else some [(quadIdx4 a b c0 q, rawRuleWeight rSub idx q)]).map
        (linEval c (yLo4 r Flo))).sum =
      (ls.map fun q ↦
        if q = a ∨ q = b ∨ q = c0 then 0
        else FPoly.eval (rawRuleWeight rSub idx q) c * yLo4 r Flo (quadIdx4 a b c0 q)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons q qs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hq : q = a ∨ q = b ∨ q = c0
      · have hbt : ((q == a) || (q == b) || (q == c0)) = true := by
          rcases hq with rfl | rfl | rfl <;> simp
        simp only [hbt, ite_true, hq, zero_add, ih]
      · have hbf : ((q == a) || (q == b) || (q == c0)) = false := by
          push Not at hq; simp [beq_false_of_ne hq.1, beq_false_of_ne hq.2.1, beq_false_of_ne hq.2.2]
        simp only [hbf, Bool.false_eq_true, ite_false, hq, List.map_cons, List.sum_cons,
          linEval, add_zero, ih]
  rw [hfilt, sum_qList_eq_qFinset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmem : (vtxBit v = a ∨ vtxBit v = b ∨ vtxBit v = c0) ↔
      v ∈ ({vtx a, vtx b, vtx c0} : Finset (Vertex 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h) <;> rw [← vtx_vtxBit v, h] <;> simp
    · rintro (rfl | rfl | rfl) <;> simp [vtxBit_vtx]
  by_cases hv : v ∈ ({vtx a, vtx b, vtx c0} : Finset (Vertex 4))
  · rw [ite_eq_left (hmem.mpr hv), ite_eq_left hv, mul_zero]
  · have hnot : ¬ (vtxBit v = a ∨ vtxBit v = b ∨ vtxBit v = c0) := mt hmem.mp hv
    push Not at hnot
    rw [ite_eq_right (mt hmem.mp hv), ite_eq_right hv, eval_rawRuleWeight hrSub,
      yLo4_quadIdx4 Flo hab hac (Ne.symm hnot.1) hbc (Ne.symm hnot.2.1) (Ne.symm hnot.2.2)]
    have hset : ({vtx a, vtx b, vtx c0, vtx (vtxBit v)} : Finset (Vertex 4)) =
        insert v {vtx a, vtx b, vtx c0} := by
      rw [vtx_vtxBit]; ext x; simp; tauto
    rw [hset]
    have hga := pSegreGrad_ne_zero hr a
    have hgb := pSegreGrad_ne_zero hr b
    have hgc := pSegreGrad_ne_zero hr c0
    have hgv := pSegreGrad_ne_zero hr (vtxBit v)
    change _ = adjSol r (pairCleanRule idx).j (pairCleanRule idx).b
        (insertBit (vtxBit v) (pairCleanRule idx).k.castSucc false) * _
    field_simp

theorem linEval_ruleCond1Row4_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) (a b c0 : Fin 16) :
    linEval c (yLo4 r Flo) (ruleCond1Row4 rSub idx a b c0) = 0 := by
  classical
  unfold ruleCond1Row4; dsimp only
  simp only [vtxFast_eq]
  set badCnt := (if (vtx a (pairCleanRule idx).tAxis == (pairCleanRule idx).tBad) = true then 1 else 0) +
                (if (vtx b (pairCleanRule idx).tAxis == (pairCleanRule idx).tBad) = true then 1 else 0) +
                (if (vtx c0 (pairCleanRule idx).tAxis == (pairCleanRule idx).tBad) = true then 1 else 0)
  by_cases hcond : (decide (a < b) && decide (b < c0) && decide (2 ≤ badCnt)) = true
  · rw [ite_eq_left hcond]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hab, hbc⟩, hbad⟩ := hcond
    have hne_ab : a ≠ b := ne_of_lt hab
    have hne_ac : a ≠ c0 := ne_of_lt (lt_trans hab hbc)
    have hne_bc : b ≠ c0 := ne_of_lt hbc
    rw [linEval_linSum]
    have hmul := eval_qTerms4 hr hrSub Flo idx hne_ab hne_ac hne_bc
    dsimp only at hmul
    have htrig : 2 ≤ (({vtx a, vtx b, vtx c0} : Finset (Vertex 4)).filter
        fun v ↦ v (pairCleanRule idx).tAxis = (pairCleanRule idx).tBad).card := by
      have hva : vtx a ≠ vtx b := vtx_injective.ne hne_ab
      have hvb : vtx a ≠ vtx c0 := vtx_injective.ne hne_ac
      have hvc : vtx b ≠ vtx c0 := vtx_injective.ne hne_bc
      rw [Finset.card_filter, Finset.sum_insert (by simp [hva, hvb]), Finset.sum_pair hvc]
      dsimp only [badCnt] at hbad
      simp only [beq_iff_eq] at hbad; omega
    have hrel := (pairCleanRule_cond12 hr hLoMA hUpMA hdef idx).2.1 {vtx a, vtx b, vtx c0} htrig
    rw [hrel] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr a) (pSegreGrad_ne_zero hr b))
        (pSegreGrad_ne_zero hr c0))
  · rw [ite_eq_right hcond]; rfl

theorem linEval_ruleCond2Row4_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Flo.degreeOf v ≤ 1) (hUpMA : ∀ v, Fup.degreeOf v ≤ 1)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (idx : Fin 24) (a b u1 u2 : Fin 16) :
    linEval c (yLo4 r Flo) (ruleCond2Row4 rSub idx a b u1 u2) = 0 := by
  classical
  unfold ruleCond2Row4; dsimp only
  simp only [vtxFast_eq]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨hab, ha_g⟩, hb_g⟩, hu1_b⟩, hu2_b⟩ := hcond
    have hne_ab : a ≠ b := ne_of_lt hab
    have hne_au1 : a ≠ u1 := fun h ↦ by subst h; rw [hu1_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
    have hne_bu1 : b ≠ u1 := fun h ↦ by subst h; rw [hu1_b] at hb_g; cases (pairCleanRule idx).tBad <;> simp at hb_g
    have hne_au2 : a ≠ u2 := fun h ↦ by subst h; rw [hu2_b] at ha_g; cases (pairCleanRule idx).tBad <;> simp at ha_g
    have hne_bu2 : b ≠ u2 := fun h ↦ by subst h; rw [hu2_b] at hb_g; cases (pairCleanRule idx).tBad <;> simp at hb_g
    rw [linEval_linSum, List.map_append, List.sum_append]
    have hneg : ∀ (ls : List (Fin 16)),
        ((ls.filterMap fun q ↦
            if (q == a) || (q == b) || (q == u2) then none
            else some [(quadIdx4 a b u2 q, pscale (-1, []) (rawRuleWeight rSub idx q))]).map
          (linEval c (yLo4 r Flo))).sum =
        -((ls.filterMap fun q ↦
            if (q == a) || (q == b) || (q == u2) then none
            else some [(quadIdx4 a b u2 q, rawRuleWeight rSub idx q)]).map
          (linEval c (yLo4 r Flo))).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons q qs ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · exact ih
        · simp only [List.map_cons, List.sum_cons, ih, linEval, eval_pscale,
            FMono.eval_nil, Int.cast_neg, Int.cast_one]
          ring
    rw [hneg]
    have hm1 := eval_qTerms4 hr hrSub Flo idx hne_ab hne_au1 hne_bu1
    have hm2 := eval_qTerms4 hr hrSub Flo idx hne_ab hne_au2 hne_bu2
    have hc2 := (pairCleanRule_cond12 hr hLoMA hUpMA hdef idx).2.2 {vtx a, vtx b}
      (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      (vtx u1) (vtx u2) hu1_b hu2_b
    simp only [vtxBit_vtx] at hc2
    have hset1 : ({vtx a, vtx b, vtx u1} : Finset (Vertex 4)) = insert (vtx u1) {vtx a, vtx b} := by
      ext x; simp; tauto
    have hset2 : ({vtx a, vtx b, vtx u2} : Finset (Vertex 4)) = insert (vtx u2) {vtx a, vtx b} := by
      ext x; simp; tauto
    rw [hset1] at hm1; rw [hset2] at hm2
    have hga := pSegreGrad_ne_zero hr a
    have hgb := pSegreGrad_ne_zero hr b
    have hgu1 := pSegreGrad_ne_zero hr u1
    have hgu2 := pSegreGrad_ne_zero hr u2
    have hprod_eq : (segreGrad r a * segreGrad r b * segreGrad r u1 * segreGrad r u2) *
        (((pairCleanRule idx).qList.filterMap fun q ↦
            if (q == a) || (q == b) || (q == u1) then none
            else some [(quadIdx4 a b u1 q, rawRuleWeight rSub idx q)]).map (linEval c (yLo4 r Flo))).sum =
      (segreGrad r a * segreGrad r b * segreGrad r u1 * segreGrad r u2) *
        (((pairCleanRule idx).qList.filterMap fun q ↦
            if (q == a) || (q == b) || (q == u2) then none
            else some [(quadIdx4 a b u2 q, rawRuleWeight rSub idx q)]).map (linEval c (yLo4 r Flo))).sum := by
      linear_combination segreGrad r u2 * hm1 - segreGrad r u1 * hm2 + hc2
    have hsub := sub_eq_zero.mpr hprod_eq
    rw [← mul_sub] at hsub
    simpa only [sub_eq_add_neg] using
      (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hga hgb) hgu1) hgu2)
  · rfl

/-! ### Even-degree `U_k = -U_{k+1}` antisymmetric polarized rows (100% decoupled on `Flo`!) -/

/-- Sparse 5-cube vector over `FPoly`: list of `(w : Fin 32, poly : FPoly)`. -/
abbrev SymVec5 := List (Fin 32 × FPoly)

/-- Lookup entry `w` in a `SymVec5` (summing if repeated). -/
def symVec5Get (v : SymVec5) (w : Fin 32) : FPoly :=
  CubeType.JetCert.psum 32 (v.filterMap fun p ↦ if p.1 == w then some p.2 else none)

/-- Check that `v : SymVec5` satisfies all 10 linear face equations for `rSub` AND
antisymmetry `U_k(v) + U_{k+1}(v) = 0`! -/
def checkAntisymVec (rSub : Fin 4 → FPoly) (k : Fin 4) (v : SymVec5) : Bool :=
  let faceOk (i : Fin 5) (side : Bool) : Bool :=
    pbeq (CubeType.JetCert.psum 16 ((List.finRange 16).map fun u ↦
      fastPmul (segreGradFast rSub u) (symVec5Get v (insertBitFast u i side)))) []
  (List.finRange 5).all (fun i ↦ faceOk i false && faceOk i true) &&
  (List.finRange 16).all (fun u ↦
    pbeq (padd (symVec5Get v (insertBitFast u k.castSucc true))
               (symVec5Get v (insertBitFast u k.succ true))) [])

/-- Extract sparse lower-face entries `(u, segreGradFast rSub u * v[insertBitFast u i false])`. -/
def antisymFaceEntries (rSub : Fin 4 → FPoly) (i : Fin 5) (v : SymVec5) : List (Fin 16 × FPoly) :=
  (List.finRange 16).filterMap fun u ↦
    let val := symVec5Get v (insertBitFast u i false)
    if fpolyEmpty val then none else some (u, fastPmul (segreGradFast rSub u) val)

/-- Accumulate all ordered 4-tuples of distinct vertices from 4 sparse face-entry lists. -/
def polar4FaceTerms (sign : ℤ) (s0 s1 s2 s3 : List (Fin 16 × FPoly)) : List LinRow :=
  s0.flatMap fun (v0, w0) ↦
    s1.flatMap fun (v1, w1) ↦
      if v1 == v0 then []
      else
        let w01 := fastPmul w0 w1
        s2.flatMap fun (v2, w2) ↦
          if (v2 == v0) || (v2 == v1) then []
          else
            let w012 := fastPmul w01 w2
            s3.filterMap fun (v3, w3) ↦
              if (v3 == v0) || (v3 == v1) || (v3 == v2) then none
              else
                let w := fastPmul w012 w3
                some [(quadIdx4 v0 v1 v2 v3, if sign < 0 then pscale (-1, []) w else w)]

/-- Build an exact Y-coordinate antisymmetric polarized `d = 4` row on `Flo` alone from 4 sparse
vectors `v0, v1, v2, v3 ∈ ker(L_r) ∩ {U_k = -U_{k+1}}` (returns `[]` if any check fails!). -/
def antisymPolarRow4 (rSub : Fin 4 → FPoly) (k : Fin 4) (v0 v1 v2 v3 : SymVec5) : LinRow :=
  if checkAntisymVec rSub k v0 && checkAntisymVec rSub k v1 &&
     checkAntisymVec rSub k v2 && checkAntisymVec rSub k v3 then
    let pos := polar4FaceTerms 1
      (antisymFaceEntries rSub k.castSucc v0) (antisymFaceEntries rSub k.castSucc v1)
      (antisymFaceEntries rSub k.castSucc v2) (antisymFaceEntries rSub k.castSucc v3)
    let neg := polar4FaceTerms (-1)
      (antisymFaceEntries rSub k.succ v0) (antisymFaceEntries rSub k.succ v1)
      (antisymFaceEntries rSub k.succ v2) (antisymFaceEntries rSub k.succ v3)
    linSum 64 (pos ++ neg)
  else []

/-- 4-variable multilinear polarization identity over any field of char 0:
the 16-point alternating sum over `{0, 1}⁴` extracts the exact ordered 4-tuple sum! -/
private theorem polar4_sum_eq {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (a : Finset (Vertex 4) → K) (x0 x1 x2 x3 : Vertex 4 → K) :
    (∑ b0 ∈ ({0, 1} : Finset K), ∑ b1 ∈ ({0, 1} : Finset K),
     ∑ b2 ∈ ({0, 1} : Finset K), ∑ b3 ∈ ({0, 1} : Finset K),
      (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
      (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
        a S * ∏ v ∈ S, (b0 * x0 v + b1 * x1 v + b2 * x2 v + b3 * x3 v))) =
    ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16,
      (if v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 then
        a {vtx v0, vtx v1, vtx v2, vtx v3} * (x0 (vtx v0) * x1 (vtx v1) * x2 (vtx v2) * x3 (vtx v3))
      else 0) := by
  classical
  have hpol_prod : ∀ (p0 q0 r0 s0 p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3 : K),
      (∑ b0 ∈ ({0, 1} : Finset K), ∑ b1 ∈ ({0, 1} : Finset K),
       ∑ b2 ∈ ({0, 1} : Finset K), ∑ b3 ∈ ({0, 1} : Finset K),
        (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
        ((b0 * p0 + b1 * q0 + b2 * r0 + b3 * s0) *
         (b0 * p1 + b1 * q1 + b2 * r1 + b3 * s1) *
         (b0 * p2 + b1 * q2 + b2 * r2 + b3 * s2) *
         (b0 * p3 + b1 * q3 + b2 * r3 + b3 * s3))) =
      p0 * q1 * r2 * s3 + p0 * q1 * r3 * s2 + p0 * q2 * r1 * s3 + p0 * q2 * r3 * s1 +
      p0 * q3 * r1 * s2 + p0 * q3 * r2 * s1 + p1 * q0 * r2 * s3 + p1 * q0 * r3 * s2 +
      p1 * q2 * r0 * s3 + p1 * q2 * r3 * s0 + p1 * q3 * r0 * s2 + p1 * q3 * r2 * s0 +
      p2 * q0 * r1 * s3 + p2 * q0 * r3 * s1 + p2 * q1 * r0 * s3 + p2 * q1 * r3 * s0 +
      p2 * q3 * r0 * s1 + p2 * q3 * r1 * s0 + p3 * q0 * r1 * s2 + p3 * q0 * r2 * s1 +
      p3 * q1 * r0 * s2 + p3 * q1 * r2 * s0 + p3 * q2 * r0 * s1 + p3 * q2 * r1 * s0 := by
    intro p0 q0 r0 s0 p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3
    simp only [Finset.sum_pair (zero_ne_one : (0 : K) ≠ 1)]
    ring
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b1; arg 2; ext b0; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b2; arg 2; ext b1; arg 2; ext b0; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b2; arg 2; ext b1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b2; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  -- Simplify each 4-element subset `S`!
  have hinner : ∀ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
      (∑ b3 ∈ ({0, 1} : Finset K), ∑ b2 ∈ ({0, 1} : Finset K),
       ∑ b1 ∈ ({0, 1} : Finset K), ∑ b0 ∈ ({0, 1} : Finset K),
        (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
        (a S * ∏ v ∈ S, (b0 * x0 v + b1 * x1 v + b2 * x2 v + b3 * x3 v))) =
      ∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16,
        if (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2) ∧
           ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) = S then
          a S * (x0 (vtx v0) * x1 (vtx v1) * x2 (vtx v2) * x3 (vtx v3))
        else 0 := by
    intro S hS
    have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    have hSimg : (S.image vtxBit).card = 4 :=
      (Finset.card_image_of_injective _ (fun u w h ↦ by rw [← vtx_vtxBit u, ← vtx_vtxBit w, h])).trans hcard
    obtain ⟨u0, _, hr3⟩ := Finset.card_eq_succ.mp hSimg
    obtain ⟨u1, _, hr2⟩ := Finset.card_eq_succ.mp hr3.2.2
    obtain ⟨u2, u3, hu23, hreq⟩ := Finset.card_eq_two.mp hr2.2.2
    have hSeq : S.image vtxBit = {u0, u1, u2, u3} := by rw [← hr3.2.1, ← hr2.2.1, hreq]
    have h01 : u0 ≠ u1 := fun h ↦ hr3.1 (by rw [← hr2.2.1, h]; simp)
    have h02 : u0 ≠ u2 := fun h ↦ hr3.1 (by rw [← hr2.2.1, hreq, h]; simp)
    have h03 : u0 ≠ u3 := fun h ↦ hr3.1 (by rw [← hr2.2.1, hreq, h]; simp)
    have h12 : u1 ≠ u2 := fun h ↦ hr2.1 (by rw [hreq, h]; simp)
    have h13 : u1 ≠ u3 := fun h ↦ hr2.1 (by rw [hreq, h]; simp)
    have hSv : S = {vtx u0, vtx u1, vtx u2, vtx u3} := by
      have := congrArg (Finset.image vtx) hSeq
      have hl : (S.image vtxBit).image vtx = S := by
        ext v; simp only [Finset.mem_image]
        exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, vtx_vtxBit]; exact hw,
               fun hv ↦ ⟨vtxBit v, ⟨v, hv, rfl⟩, vtx_vtxBit v⟩⟩
      simpa [hl, Finset.image_insert, Finset.image_singleton] using this
    have hlhs : (∑ b3 ∈ ({0, 1} : Finset K), ∑ b2 ∈ ({0, 1} : Finset K),
        ∑ b1 ∈ ({0, 1} : Finset K), ∑ b0 ∈ ({0, 1} : Finset K),
          (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
          (a S * ∏ v ∈ S, (b0 * x0 v + b1 * x1 v + b2 * x2 v + b3 * x3 v))) =
        a S * (
          x0 (vtx u0) * x1 (vtx u1) * x2 (vtx u2) * x3 (vtx u3) +
          x0 (vtx u0) * x1 (vtx u1) * x2 (vtx u3) * x3 (vtx u2) +
          x0 (vtx u0) * x1 (vtx u2) * x2 (vtx u1) * x3 (vtx u3) +
          x0 (vtx u0) * x1 (vtx u2) * x2 (vtx u3) * x3 (vtx u1) +
          x0 (vtx u0) * x1 (vtx u3) * x2 (vtx u1) * x3 (vtx u2) +
          x0 (vtx u0) * x1 (vtx u3) * x2 (vtx u2) * x3 (vtx u1) +
          x0 (vtx u1) * x1 (vtx u0) * x2 (vtx u2) * x3 (vtx u3) +
          x0 (vtx u1) * x1 (vtx u0) * x2 (vtx u3) * x3 (vtx u2) +
          x0 (vtx u1) * x1 (vtx u2) * x2 (vtx u0) * x3 (vtx u3) +
          x0 (vtx u1) * x1 (vtx u2) * x2 (vtx u3) * x3 (vtx u0) +
          x0 (vtx u1) * x1 (vtx u3) * x2 (vtx u0) * x3 (vtx u2) +
          x0 (vtx u1) * x1 (vtx u3) * x2 (vtx u2) * x3 (vtx u0) +
          x0 (vtx u2) * x1 (vtx u0) * x2 (vtx u1) * x3 (vtx u3) +
          x0 (vtx u2) * x1 (vtx u0) * x2 (vtx u3) * x3 (vtx u1) +
          x0 (vtx u2) * x1 (vtx u1) * x2 (vtx u0) * x3 (vtx u3) +
          x0 (vtx u2) * x1 (vtx u1) * x2 (vtx u3) * x3 (vtx u0) +
          x0 (vtx u2) * x1 (vtx u3) * x2 (vtx u0) * x3 (vtx u1) +
          x0 (vtx u2) * x1 (vtx u3) * x2 (vtx u1) * x3 (vtx u0) +
          x0 (vtx u3) * x1 (vtx u0) * x2 (vtx u1) * x3 (vtx u2) +
          x0 (vtx u3) * x1 (vtx u0) * x2 (vtx u2) * x3 (vtx u1) +
          x0 (vtx u3) * x1 (vtx u1) * x2 (vtx u0) * x3 (vtx u2) +
          x0 (vtx u3) * x1 (vtx u1) * x2 (vtx u2) * x3 (vtx u0) +
          x0 (vtx u3) * x1 (vtx u2) * x2 (vtx u0) * x3 (vtx u1) +
          x0 (vtx u3) * x1 (vtx u2) * x2 (vtx u1) * x3 (vtx u0)) := by
      have hp := hpol_prod (x0 (vtx u0)) (x1 (vtx u0)) (x2 (vtx u0)) (x3 (vtx u0))
        (x0 (vtx u1)) (x1 (vtx u1)) (x2 (vtx u1)) (x3 (vtx u1))
        (x0 (vtx u2)) (x1 (vtx u2)) (x2 (vtx u2)) (x3 (vtx u2))
        (x0 (vtx u3)) (x1 (vtx u3)) (x2 (vtx u3)) (x3 (vtx u3))
      rw [← hp, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      have hv01 : vtx u0 ≠ vtx u1 := vtx_injective.ne h01
      have hv02 : vtx u0 ≠ vtx u2 := vtx_injective.ne h02
      have hv03 : vtx u0 ≠ vtx u3 := vtx_injective.ne h03
      have hv12 : vtx u1 ≠ vtx u2 := vtx_injective.ne h12
      have hv13 : vtx u1 ≠ vtx u3 := vtx_injective.ne h13
      have hv23 : vtx u2 ≠ vtx u3 := vtx_injective.ne hu23
      have hprodS : ∀ b0 b1 b2 b3 : K,
          (∏ v ∈ S, (b0 * x0 v + b1 * x1 v + b2 * x2 v + b3 * x3 v)) =
          (b0 * x0 (vtx u0) + b1 * x1 (vtx u0) + b2 * x2 (vtx u0) + b3 * x3 (vtx u0)) *
          (b0 * x0 (vtx u1) + b1 * x1 (vtx u1) + b2 * x2 (vtx u1) + b3 * x3 (vtx u1)) *
          (b0 * x0 (vtx u2) + b1 * x1 (vtx u2) + b2 * x2 (vtx u2) + b3 * x3 (vtx u2)) *
          (b0 * x0 (vtx u3) + b1 * x1 (vtx u3) + b2 * x2 (vtx u3) + b3 * x3 (vtx u3)) := by
        intro b0 b1 b2 b3
        rw [hSv, Finset.prod_insert (by simp [hv01, hv02, hv03]),
            Finset.prod_insert (by simp [hv12, hv13]), Finset.prod_pair hv23]; ring
      simp_rw [hprodS]
      simp only [Finset.sum_pair (zero_ne_one : (0 : K) ≠ 1)]
      ring
    have hrhs : (∑ v0 : Fin 16, ∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16,
        if (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2) ∧
           ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) = S then
          a S * (x0 (vtx v0) * x1 (vtx v1) * x2 (vtx v2) * x3 (vtx v3))
        else 0) =
      ∑ v0 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)),
      ∑ v1 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)),
      ∑ v2 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)),
      ∑ v3 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)),
        if v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 then
          a S * (x0 (vtx v0) * x1 (vtx v1) * x2 (vtx v2) * x3 (vtx v3))
        else 0 := by
      have hsub : ({u0, u1, u2, u3} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
      have hmem4 : ∀ (v0 v1 v2 v3 : Fin 16),
          (v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2) →
          (({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) = S ↔
            v0 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)) ∧ v1 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)) ∧
            v2 ∈ ({u0, u1, u2, u3} : Finset (Fin 16)) ∧ v3 ∈ ({u0, u1, u2, u3} : Finset (Fin 16))) := by
        intro v0 v1 v2 v3 hd
        constructor
        · intro heq
          have h1 : ∀ z : Fin 16, vtx z ∈ ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) →
              z ∈ ({u0, u1, u2, u3} : Finset (Fin 16)) := fun z hz ↦ by
            rw [heq, hSv] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton, vtx_injective.eq_iff] at hz ⊢
            exact hz
          exact ⟨h1 v0 (by simp), h1 v1 (by simp), h1 v2 (by simp), h1 v3 (by simp)⟩
        · rintro ⟨hm0, hm1, hm2, hm3⟩
          have hsub' : ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) ⊆ S := by
            intro x hx; rw [hSv]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hm0 hm1 hm2 hm3 ⊢
            rcases hx with rfl | rfl | rfl | rfl <;>
              first
              | (rcases hm0 with rfl | rfl | rfl | rfl <;> simp)
              | (rcases hm1 with rfl | rfl | rfl | rfl <;> simp)
              | (rcases hm2 with rfl | rfl | rfl | rfl <;> simp)
              | (rcases hm3 with rfl | rfl | rfl | rfl <;> simp)
          have hc4 : ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [vtx_injective.ne hd.1.symm, vtx_injective.ne hd.2.1.symm, vtx_injective.ne hd.2.2.2.1.symm]),
                Finset.card_insert_of_notMem (by simp [vtx_injective.ne hd.2.2.1.symm, vtx_injective.ne hd.2.2.2.2.1.symm]),
                Finset.card_pair (vtx_injective.ne hd.2.2.2.2.2.symm)]
          exact Finset.eq_of_subset_of_card_le hsub' (by omega)
      symm
      refine (Finset.sum_congr rfl fun v0 hv0 ↦ ?_).trans (Finset.sum_subset hsub fun v0 _ hv0 ↦ ?_)
      · refine (Finset.sum_congr rfl fun v1 hv1 ↦ ?_).trans (Finset.sum_subset hsub fun v1 _ hv1 ↦ ?_)
        · refine (Finset.sum_congr rfl fun v2 hv2 ↦ ?_).trans (Finset.sum_subset hsub fun v2 _ hv2 ↦ ?_)
          · refine (Finset.sum_congr rfl fun v3 hv3 ↦ ?_).trans (Finset.sum_subset hsub fun v3 _ hv3 ↦ ?_)
            · by_cases hd : v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2
              · have heq := (hmem4 v0 v1 v2 v3 hd).mpr ⟨hv0, hv1, hv2, hv3⟩
                simp [hd, heq]
              · simp [hd]
            · rw [ite_eq_right]; rintro ⟨hd, heq⟩
              exact hv3 ((hmem4 v0 v1 v2 v3 hd).mp heq).2.2.2
          · refine Finset.sum_eq_zero fun v3 _ ↦ ?_
            rw [ite_eq_right]; rintro ⟨hd, heq⟩
            exact hv2 ((hmem4 v0 v1 v2 v3 hd).mp heq).2.2.1
        · refine Finset.sum_eq_zero fun v2 _ ↦ Finset.sum_eq_zero fun v3 _ ↦ ?_
          rw [ite_eq_right]; rintro ⟨hd, heq⟩
          exact hv1 ((hmem4 v0 v1 v2 v3 hd).mp heq).2.1
      · refine Finset.sum_eq_zero fun v1 _ ↦ Finset.sum_eq_zero fun v2 _ ↦ Finset.sum_eq_zero fun v3 _ ↦ ?_
        rw [ite_eq_right]; rintro ⟨hd, heq⟩
        exact hv0 ((hmem4 v0 v1 v2 v3 hd).mp heq).1
    rw [hlhs, hrhs]
    simp only [Finset.sum_insert (by simp [h01, h02, h03] : u0 ∉ ({u1, u2, u3} : Finset (Fin 16))),
      Finset.sum_insert (by simp [h12, h13] : u1 ∉ ({u2, u3} : Finset (Fin 16))),
      Finset.sum_pair hu23,
      h01, h02, h03, h12, h13, hu23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, hu23.symm,
      ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false,
      add_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v0; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v0; arg 2; ext v1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v0; arg 2; ext v1; arg 2; ext v2; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v0 _ ↦ Finset.sum_congr rfl fun v1 _ ↦
    Finset.sum_congr rfl fun v2 _ ↦ Finset.sum_congr rfl fun v3 _ ↦ ?_
  by_cases hd : v1 ≠ v0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2
  · rw [ite_eq_left hd]
    have hmem : ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4)) ∈
        (Finset.univ : Finset (Vertex 4)).powersetCard 4 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp [vtx_injective.ne hd.1.symm, vtx_injective.ne hd.2.1.symm, vtx_injective.ne hd.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [vtx_injective.ne hd.2.2.1.symm, vtx_injective.ne hd.2.2.2.2.1.symm]),
          Finset.card_pair (vtx_injective.ne hd.2.2.2.2.2.symm)]
    rw [Finset.sum_eq_single ({vtx v0, vtx v1, vtx v2, vtx v3} : Finset (Vertex 4))]
    · simp [hd]
    · intro S _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun S _ ↦ by simp [hd]

private theorem eval_polar4FaceTerms {K : Type*} [Field K] {c : ℕ → K} {rSub : Fin 4 → FPoly}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    (Flo : MvPolynomial (Vertex 4) K) (sign : ℤ) (i : Fin 5) (v0 v1 v2 v3 : SymVec5) :
    let x (v : SymVec5) (w : Fin 32) : K := FPoly.eval (symVec5Get v w) c
    ((polar4FaceTerms sign
      (antisymFaceEntries rSub i v0) (antisymFaceEntries rSub i v1)
      (antisymFaceEntries rSub i v2) (antisymFaceEntries rSub i v3)).map
        (linEval c (yLo4 r Flo))).sum =
    (if sign < 0 then (-1 : K) else 1) *
      ∑ u0 : Fin 16, ∑ u1 : Fin 16, ∑ u2 : Fin 16, ∑ u3 : Fin 16,
        (if u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2 then
          Flo.coeff (sqExp {vtx u0, vtx u1, vtx u2, vtx u3}) *
            (x v0 (insertBit u0 i false) * x v1 (insertBit u1 i false) *
             x v2 (insertBit u2 i false) * x v3 (insertBit u3 i false))
        else 0) := by
  classical
  dsimp only
  -- Helper: summing over `antisymFaceEntries rSub i v` equals summing over `u : Fin 16`!
  have hfold : ∀ (v : SymVec5) (f : Fin 16 × FPoly → K),
      (∀ u p, FPoly.eval p c = 0 → f (u, p) = 0) →
      ((antisymFaceEntries rSub i v).map f).sum =
      ∑ u : Fin 16, f (u, fastPmul (segreGradFast rSub u) (symVec5Get v (insertBit u i false))) := by
    intro v f hf0
    unfold antisymFaceEntries
    have hfm : ∀ (ls : List (Fin 16)),
        ((ls.filterMap fun u ↦
            let val := symVec5Get v (insertBitFast u i false)
            if fpolyEmpty val then none else some (u, fastPmul (segreGradFast rSub u) val)).map f).sum =
        (ls.map fun u ↦ f (u, fastPmul (segreGradFast rSub u) (symVec5Get v (insertBit u i false)))).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons u us ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        split_ifs with he
        · rw [insertBitFast_eq] at he
          have hv0 : FPoly.eval (symVec5Get v (insertBit u i false)) c = 0 := by
            cases hval : symVec5Get v (insertBit u i false) with
            | nil => rfl
            | cons _ _ => rw [hval] at he; simp [fpolyEmpty] at he
          have hp0 : FPoly.eval (fastPmul (segreGradFast rSub u) (symVec5Get v (insertBit u i false))) c = 0 := by
            rw [eval_fastPmul, hv0, mul_zero]
          rw [hf0 u _ hp0, zero_add, ih]
        · rw [List.map_cons, List.sum_cons, ih, insertBitFast_eq]
    rw [hfm, ← Fin.sum_univ_def]
  have hflat : ∀ {α β : Type} (ls : List α) (g : α → List β) (h : β → K),
      ((ls.flatMap g).map h).sum = (ls.map fun a ↦ ((g a).map h).sum).sum := by
    intro α β ls g h
    induction ls with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  unfold polar4FaceTerms
  rw [hflat, hfold v0 _ (fun u0 p0 hp0 ↦ by
    dsimp only; rw [hflat]; refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨⟨u1, p1⟩, _, rfl⟩ := List.mem_map.mp hx
    dsimp only; by_cases h10' : (u1 == u0) = true
    · rw [ite_eq_left h10']; rfl
    · rw [ite_eq_right h10', hflat]; refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨⟨u2, p2⟩, _, rfl⟩ := List.mem_map.mp hy
      dsimp only; by_cases h20' : ((u2 == u0) || (u2 == u1)) = true
      · rw [ite_eq_left h20']; rfl
      · rw [ite_eq_right h20']; refine List.sum_eq_zero fun z hz ↦ ?_
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hz
        obtain ⟨⟨u3, p3⟩, _, hsome⟩ := List.mem_filterMap.mp hr0
        dsimp only at hsome
        by_cases h1 : ((u3 == u0) || (u3 == u1) || (u3 == u2)) = true
        · rw [ite_eq_left h1] at hsome; cases hsome
        · rw [ite_eq_right h1] at hsome; cases hsome
          split_ifs <;> simp only [linEval,
            add_zero, eval_pscale, eval_fastPmul, hp0, zero_mul, mul_zero])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u0 _ ↦ ?_
  dsimp only
  rw [hflat, hfold v1 _ (fun u1 p1 hp1 ↦ by
    dsimp only; by_cases h10' : (u1 == u0) = true
    · rw [ite_eq_left h10']; rfl
    · rw [ite_eq_right h10', hflat]; refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨⟨u2, p2⟩, _, rfl⟩ := List.mem_map.mp hy
      dsimp only; by_cases h20' : ((u2 == u0) || (u2 == u1)) = true
      · rw [ite_eq_left h20']; rfl
      · rw [ite_eq_right h20']; refine List.sum_eq_zero fun z hz ↦ ?_
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hz
        obtain ⟨⟨u3, p3⟩, _, hsome⟩ := List.mem_filterMap.mp hr0
        dsimp only at hsome
        by_cases h1 : ((u3 == u0) || (u3 == u1) || (u3 == u2)) = true
        · rw [ite_eq_left h1] at hsome; cases hsome
        · rw [ite_eq_right h1] at hsome; cases hsome
          split_ifs <;> simp only [linEval,
            add_zero, eval_pscale, eval_fastPmul, hp1, zero_mul, mul_zero])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u1 _ ↦ ?_
  dsimp only
  by_cases h10 : u1 = u0
  · subst h10; simp
  · simp only [beq_false_of_ne h10, Bool.false_eq_true, ite_false]
    rw [hflat, hfold v2 _ (fun u2 p2 hp2 ↦ by
      dsimp only; by_cases h20' : ((u2 == u0) || (u2 == u1)) = true
      · rw [ite_eq_left h20']; rfl
      · rw [ite_eq_right h20']; refine List.sum_eq_zero fun z hz ↦ ?_
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hz
        obtain ⟨⟨u3, p3⟩, _, hsome⟩ := List.mem_filterMap.mp hr0
        dsimp only at hsome
        by_cases h1 : ((u3 == u0) || (u3 == u1) || (u3 == u2)) = true
        · rw [ite_eq_left h1] at hsome; cases hsome
        · rw [ite_eq_right h1] at hsome; cases hsome
          split_ifs <;> simp only [linEval,
            add_zero, eval_pscale, eval_fastPmul, hp2, zero_mul, mul_zero])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u2 _ ↦ ?_
    dsimp only
    by_cases h2 : u2 = u0 ∨ u2 = u1
    · have hbt : ((u2 == u0) || (u2 == u1)) = true := by rcases h2 with rfl | rfl <;> simp
      have hnot : ¬ (u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1) := by tauto
      simp only [hbt, ite_true, List.map_nil, List.sum_nil]
      symm; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun u3 _ ↦ ?_
      rw [ite_eq_right (show ¬ (u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2) from
        fun h ↦ hnot ⟨h.1, h.2.1, h.2.2.1⟩), mul_zero]
    · push Not at h2
      have hbf : ((u2 == u0) || (u2 == u1)) = false := by
        simp [beq_false_of_ne h2.1, beq_false_of_ne h2.2]
      simp only [hbf, Bool.false_eq_true, ite_false]
      have hfm3 : ∀ (ls : List (Fin 16 × FPoly)),
          ((ls.filterMap fun (u3, w3) ↦
              if (u3 == u0) || (u3 == u1) || (u3 == u2) then none
              else
                let w := fastPmul (fastPmul (fastPmul (fastPmul (segreGradFast rSub u0) (symVec5Get v0 (insertBit u0 i false)))
                  (fastPmul (segreGradFast rSub u1) (symVec5Get v1 (insertBit u1 i false))))
                  (fastPmul (segreGradFast rSub u2) (symVec5Get v2 (insertBit u2 i false)))) w3
                some [(quadIdx4 u0 u1 u2 u3, if sign < 0 then pscale (-1, []) w else w)]).map
            (linEval c (yLo4 r Flo))).sum =
          (ls.map fun (u3, w3) ↦
            if u3 = u0 ∨ u3 = u1 ∨ u3 = u2 then 0
            else (if sign < 0 then (-1 : K) else 1) *
              (FPoly.eval (fastPmul (segreGradFast rSub u0) (symVec5Get v0 (insertBit u0 i false))) c *
               FPoly.eval (fastPmul (segreGradFast rSub u1) (symVec5Get v1 (insertBit u1 i false))) c *
               FPoly.eval (fastPmul (segreGradFast rSub u2) (symVec5Get v2 (insertBit u2 i false))) c *
               FPoly.eval w3 c) * yLo4 r Flo (quadIdx4 u0 u1 u2 u3)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons p ps ih =>
          rcases p with ⟨u3, w3⟩
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases h3 : u3 = u0 ∨ u3 = u1 ∨ u3 = u2
          · have hb3 : ((u3 == u0) || (u3 == u1) || (u3 == u2)) = true := by
              rcases h3 with rfl | rfl | rfl <;> simp
            simp only [hb3, ite_true, h3, zero_add, ih]
          · push Not at h3
            have hb3 : ((u3 == u0) || (u3 == u1) || (u3 == u2)) = false := by
              simp [beq_false_of_ne h3.1, beq_false_of_ne h3.2.1, beq_false_of_ne h3.2.2]
            simp only [hb3, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, ih]
            have hnot3 : ¬ (u3 = u0 ∨ u3 = u1 ∨ u3 = u2) := by tauto
            rw [ite_eq_right hnot3]
            split_ifs
            · simp only [linEval, add_zero, eval_pscale, eval_fastPmul, FMono.eval_nil,
                Int.cast_neg, Int.cast_one]; ring
            · simp only [linEval, add_zero, eval_fastPmul]; ring
      rw [hfm3, hfold v3 _ (fun u3 p3 hp3 ↦ by dsimp only; split_ifs <;> simp [hp3]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u3 _ ↦ ?_
      dsimp only
      by_cases h3 : u3 = u0 ∨ u3 = u1 ∨ u3 = u2
      · have hnot : ¬ (u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2) := by tauto
        rw [ite_eq_left h3, ite_eq_right hnot, mul_zero]
      · push Not at h3
        have hd : u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2 :=
          ⟨h10, h2.1, h2.2, h3.1, h3.2.1, h3.2.2⟩
        rw [ite_eq_right (show ¬ (u3 = u0 ∨ u3 = u1 ∨ u3 = u2) by tauto), ite_eq_left hd]
        rw [yLo4_quadIdx4 Flo (Ne.symm h10) h2.1.symm h3.1.symm h2.2.symm h3.2.1.symm h3.2.2.symm]
        have hsg : ∀ u : Fin 16, FPoly.eval (segreGradFast rSub u) c = segreGrad r u := fun u ↦
          eval_segreGradFast hrSub u
        simp only [eval_fastPmul, hsg]
        have hg0 := pSegreGrad_ne_zero hr u0
        have hg1 := pSegreGrad_ne_zero hr u1
        have hg2 := pSegreGrad_ne_zero hr u2
        have hg3 := pSegreGrad_ne_zero hr u3
        field_simp

/-- **Soundness of `antisymPolarRow4`:** for EVERY `r ∈ (Kˣ)⁴` and EVERY homogeneous degree-4
multiaffine pair `(Flo, Fup)` with `pairConsecDefect r Flo Fup = 0`, `antisymPolarRow4` evaluates
to `0` on `yLo4 r Flo` ALONE (because `Fup` is EVEN degree 4, so `Fup(-U) = Fup(U)`)! -/
theorem linEval_antisymPolarRow4_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (k : Fin 4) (v0 v1 v2 v3 : SymVec5) :
    linEval c (yLo4 r Flo) (antisymPolarRow4 rSub k v0 v1 v2 v3) = 0 := by
  classical
  unfold antisymPolarRow4
  split_ifs with hchk
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩ := hchk
    let x (v : SymVec5) (w : Fin 32) : K := FPoly.eval (symVec5Get v w) c
    have hvec_ok : ∀ (v : SymVec5), checkAntisymVec rSub k v = true →
        (∀ (i : Fin 5) (side : Bool), ∑ u : Fin 16, segreGrad r u * x v (insertBit u i side) = 0) ∧
        (∀ u : Fin 16, x v (insertBit u k.castSucc true) = -x v (insertBit u k.succ true)) := by
      intro v hv
      unfold checkAntisymVec at hv
      simp only [Bool.and_eq_true, List.all_eq_true] at hv
      constructor
      · intro i side
        have hfi := hv.1 i (List.mem_finRange i)
        have hside : pbeq (CubeType.JetCert.psum 16 ((List.finRange 16).map fun u ↦
            fastPmul (segreGradFast rSub u) (symVec5Get v (insertBitFast u i side)))) [] = true := by
          cases side
          · exact hfi.1
          · exact hfi.2
        have heq := congrArg (fun p ↦ FPoly.eval p c) (eq_of_pbeq hside)
        rw [eval_psum, List.map_map, ← Fin.sum_univ_def] at heq
        have hsg : ∀ u : Fin 16, FPoly.eval (segreGradFast rSub u) c = segreGrad r u := fun u ↦
          eval_segreGradFast hrSub u
        simp only [Function.comp_apply, eval_fastPmul, hsg, insertBitFast_eq] at heq
        exact heq
      · intro u
        have hu := congrArg (fun p ↦ FPoly.eval p c) (eq_of_pbeq (hv.2 u (List.mem_finRange u)))
        rw [eval_padd, insertBitFast_eq, insertBitFast_eq] at hu
        change x v (insertBit u k.castSucc true) + x v (insertBit u k.succ true) = 0 at hu
        linear_combination hu
    obtain ⟨hf0, ha0⟩ := hvec_ok v0 hv0
    obtain ⟨hf1, ha1⟩ := hvec_ok v1 hv1
    obtain ⟨hf2, ha2⟩ := hvec_ok v2 hv2
    obtain ⟨hf3, ha3⟩ := hvec_ok v3 hv3
    -- For ALL `t0, t1, t2, t3 ∈ K`, `Flo(L_k(∑ t_m x_m)) - Flo(L_{k+1}(∑ t_m x_m)) = 0`!
    have hdiff_eval : ∀ t0 t1 t2 t3 : K,
        (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
          Flo.coeff (sqExp S) * ∏ v ∈ S,
            (t0 * x v0 (insertBit (vtxBit v) k.castSucc false) +
             t1 * x v1 (insertBit (vtxBit v) k.castSucc false) +
             t2 * x v2 (insertBit (vtxBit v) k.castSucc false) +
             t3 * x v3 (insertBit (vtxBit v) k.castSucc false))) =
        (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
          Flo.coeff (sqExp S) * ∏ v ∈ S,
            (t0 * x v0 (insertBit (vtxBit v) k.succ false) +
             t1 * x v1 (insertBit (vtxBit v) k.succ false) +
             t2 * x v2 (insertBit (vtxBit v) k.succ false) +
             t3 * x v3 (insertBit (vtxBit v) k.succ false))) := by
      intro t0 t1 t2 t3
      let y : Fin 32 → K := fun w ↦ t0 * x v0 w + t1 * x v1 w + t2 * x v2 w + t3 * x v3 w
      have hy_face : ∀ (i : Fin 5) (side : Bool), ∑ u : Fin 16, segreGrad r u * y (insertBit u i side) = 0 := by
        intro i side
        have hlin : (∑ u : Fin 16, segreGrad r u * y (insertBit u i side)) =
            t0 * (∑ u : Fin 16, segreGrad r u * x v0 (insertBit u i side)) +
            t1 * (∑ u : Fin 16, segreGrad r u * x v1 (insertBit u i side)) +
            t2 * (∑ u : Fin 16, segreGrad r u * x v2 (insertBit u i side)) +
            t3 * (∑ u : Fin 16, segreGrad r u * x v3 (insertBit u i side)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [y]; ring
        rw [hlin, hf0 i side, hf1 i side, hf2 i side, hf3 i side]; ring
      have hy_eq : y = linSolTorus r (fun a ↦ y (initBit a)) :=
        linSolTorus_unique (fun j ↦ hy_face j false) (hy_face 0 true)
      have hy_anti : faceEval y k.castSucc true = fun v ↦ (-1 : K) * faceEval y k.succ true v := by
        funext v; simp only [faceEval, y, ha0, ha1, ha2, ha3]; ring
      have hup_cancel : eval (faceEval y k.castSucc true) Fup = eval (faceEval y k.succ true) Fup := by
        rw [hy_anti, eval_homogSqPart_smul 4 (-1) _ hUp]; norm_num
      have hd0 := hdef (fun a ↦ y (initBit a)) k
      unfold pairConsecDefect at hd0; dsimp only at hd0; rw [← hy_eq, hup_cancel, sub_self, zero_add] at hd0
      have hlo_eq : eval (faceEval y k.castSucc false) Flo = eval (faceEval y k.succ false) Flo :=
        sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left (hr k))
      have hev_hom : ∀ i : Fin 5, eval (faceEval y i false) Flo =
          ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
            Flo.coeff (sqExp S) * ∏ v ∈ S, faceEval y i false v := fun i ↦ by
        conv_lhs => rw [← hLo]
        unfold homogSqPart; simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
      rw [hev_hom k.castSucc, hev_hom k.succ] at hlo_eq
      exact hlo_eq
    -- Polarize `hdiff_eval` on `k.castSucc` minus `k.succ`!
    -- Wait: apply `polar4_of_homog4_eval_zero` to the difference? No, `polar4_of_homog4_eval_zero` is
    -- for a single sum, so apply the SAME 16-point identity directly to `hdiff_eval`!
    -- Even better: `polar4_of_homog4_eval_zero` applies cleanly to `f1 - f2` if we instead prove a
    -- 2-line `polar4_eq_of_homog4_eval_eq` by taking the 16-point alternating sum of `hdiff_eval`!
    -- Wait: `eval_polar4FaceTerms` gives the EXACT 4-fold sum on `k.castSucc` minus `k.succ`!
    have hpol_eq :
        (∑ u0 : Fin 16, ∑ u1 : Fin 16, ∑ u2 : Fin 16, ∑ u3 : Fin 16,
          if u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2 then
            Flo.coeff (sqExp {vtx u0, vtx u1, vtx u2, vtx u3}) *
              (x v0 (insertBit u0 k.castSucc false) * x v1 (insertBit u1 k.castSucc false) *
               x v2 (insertBit u2 k.castSucc false) * x v3 (insertBit u3 k.castSucc false))
          else 0) -
        (∑ u0 : Fin 16, ∑ u1 : Fin 16, ∑ u2 : Fin 16, ∑ u3 : Fin 16,
          if u1 ≠ u0 ∧ u2 ≠ u0 ∧ u2 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u1 ∧ u3 ≠ u2 then
            Flo.coeff (sqExp {vtx u0, vtx u1, vtx u2, vtx u3}) *
              (x v0 (insertBit u0 k.succ false) * x v1 (insertBit u1 k.succ false) *
               x v2 (insertBit u2 k.succ false) * x v3 (insertBit u3 k.succ false))
          else 0) = 0 := by
      have heq16 : (∑ b0 ∈ ({0, 1} : Finset K), ∑ b1 ∈ ({0, 1} : Finset K),
          ∑ b2 ∈ ({0, 1} : Finset K), ∑ b3 ∈ ({0, 1} : Finset K),
            (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
            (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
              Flo.coeff (sqExp S) * ∏ v ∈ S,
                (b0 * x v0 (insertBit (vtxBit v) k.castSucc false) +
                 b1 * x v1 (insertBit (vtxBit v) k.castSucc false) +
                 b2 * x v2 (insertBit (vtxBit v) k.castSucc false) +
                 b3 * x v3 (insertBit (vtxBit v) k.castSucc false)))) =
          (∑ b0 ∈ ({0, 1} : Finset K), ∑ b1 ∈ ({0, 1} : Finset K),
          ∑ b2 ∈ ({0, 1} : Finset K), ∑ b3 ∈ ({0, 1} : Finset K),
            (1 - 2 * b0) * (1 - 2 * b1) * (1 - 2 * b2) * (1 - 2 * b3) *
            (∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 4,
              Flo.coeff (sqExp S) * ∏ v ∈ S,
                (b0 * x v0 (insertBit (vtxBit v) k.succ false) +
                 b1 * x v1 (insertBit (vtxBit v) k.succ false) +
                 b2 * x v2 (insertBit (vtxBit v) k.succ false) +
                 b3 * x v3 (insertBit (vtxBit v) k.succ false)))) := by
        refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
          Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
        rw [hdiff_eval b0 b1 b2 b3]
      rw [polar4_sum_eq (fun S ↦ Flo.coeff (sqExp S))
            (fun v ↦ x v0 (insertBit (vtxBit v) k.castSucc false))
            (fun v ↦ x v1 (insertBit (vtxBit v) k.castSucc false))
            (fun v ↦ x v2 (insertBit (vtxBit v) k.castSucc false))
            (fun v ↦ x v3 (insertBit (vtxBit v) k.castSucc false)),
          polar4_sum_eq (fun S ↦ Flo.coeff (sqExp S))
            (fun v ↦ x v0 (insertBit (vtxBit v) k.succ false))
            (fun v ↦ x v1 (insertBit (vtxBit v) k.succ false))
            (fun v ↦ x v2 (insertBit (vtxBit v) k.succ false))
            (fun v ↦ x v3 (insertBit (vtxBit v) k.succ false))] at heq16
      simp only [vtxBit_vtx] at heq16
      exact sub_eq_zero.mpr heq16
    rw [linEval_linSum, List.map_append, List.sum_append,
      eval_polar4FaceTerms hr hrSub Flo 1 k.castSucc v0 v1 v2 v3,
      eval_polar4FaceTerms hr hrSub Flo (-1) k.succ v0 v1 v2 v3]
    simp only [show ¬ ((1 : ℤ) < 0) by decide, show ((-1 : ℤ) < 0) by decide, ite_true, ite_false]
    linear_combination hpol_eq
  · rfl

/-- Unified initial-row specification for degree-4 `NodeBank` certificates. -/
inductive D4InitSpec where
  | cond1 (idx : Fin 24) (a b c : Fin 16)
  | cond2 (idx : Fin 24) (a b u1 u2 : Fin 16)
  | antisym (k : Fin 4) (v0 v1 v2 v3 : SymVec5)

/-- Build the `LinRow` for any `D4InitSpec`. -/
def d4InitRow (rSub : Fin 4 → FPoly) : D4InitSpec → LinRow
  | .cond1 idx a b c => ruleCond1Row4 rSub idx a b c
  | .cond2 idx a b u1 u2 => ruleCond2Row4 rSub idx a b u1 u2
  | .antisym k v0 v1 v2 v3 => antisymPolarRow4 rSub k v0 v1 v2 v3

theorem linEval_d4InitRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (s : D4InitSpec) :
    linEval c (yLo4 r Flo) (d4InitRow rSub s) = 0 := by
  have hLoMA : ∀ v, Flo.degreeOf v ≤ 1 := by
    rw [← hLo]
    exact GlobalO1.degreeOf_homogSqPart_le_one 4 Flo
  have hUpMA : ∀ v, Fup.degreeOf v ≤ 1 := by
    rw [← hUp]
    exact GlobalO1.degreeOf_homogSqPart_le_one 4 Fup
  cases s with
  | cond1 idx a b c => exact linEval_ruleCond1Row4_eq_zero hr hrSub hLoMA hUpMA hdef idx a b c
  | cond2 idx a b u1 u2 => exact linEval_ruleCond2Row4_eq_zero hr hrSub hLoMA hUpMA hdef idx a b u1 u2
  | antisym k v0 v1 v2 v3 => exact linEval_antisymPolarRow4_eq_zero hr hrSub hLo hUp hdef k v0 v1 v2 v3

/-- **Master Degree-4 Chart Rigidity Theorem (`Flo = 0` from a `NodeBank` certificate):** -/
theorem pair_deg4_lo_eq_zero_of_cert {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {rSub : Fin 4 → FPoly} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrSub : ∀ i, FPoly.eval (rSub i) c = r i)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    {nInit totalNodes : ℕ} {bank : NodeBank} {guards : List FPoly}
    {initChunks : List (List (ℕ × D4InitSpec × ℤ × List ℕ))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hcov : checkBankCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitScaledChunk bank guards (d4InitRow rSub) ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank guards ch = true)
    (htri : checkTriangularFree 1820 bank guards [] revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    Flo = 0 :=
  homogSqPart_four_eq_zero_of_yLo4 hr hLo
    (eq_zero_of_bankCert hguards (fun _ h ↦ by simp at h)
      (linEval_d4InitRow_eq_zero hr hrSub hLo hUp hdef) hcov hinit hsteps htri hbound)

end Degree4Rows

end IntegrableSystems.BHCC.GlobalO1Branch1
