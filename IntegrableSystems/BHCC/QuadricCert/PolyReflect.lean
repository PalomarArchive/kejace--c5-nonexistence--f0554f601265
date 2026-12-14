module

public import IntegrableSystems.Classification.CubeTypeJetCertificate
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Class34x34Reflect

/-!
# Pure-kernel sparse polynomial and linear-module reflection for O1 quadrics

Zero `native_decide`; every verification reduces in the Lean kernel to `rfl` / `decide +kernel`.

Provides three engines:
1. **Linear-form algebra over `FPoly`** (`LinRow`) and a **Straight-Line Program (SLP) guarded
   elimination checker** (`checkSLP` / `eval_checkSLP_eq_zero`), supporting arbitrary linear
   combinations of rows, exact guard division (`g(r) ≠ 0`), and exact integer division (`CharZero`).
2. **Polynomial ideal membership / Nullstellensatz checker** (`polyIdealOk` / `eval_of_polyIdealOk`).
3. **Constant-matrix delta-encoded integer reflection** (`constMat_target_eq_zero`, delegating to
   `Class34x34.target_eq_zero`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert

open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Sorted sparse linear forms in `h : Fin 120 → K` over `FPoly` -/

/-- A sparse linear form `∑ (j, p_j) ↦ p_j(c) * h_j`, sorted by strictly increasing `j : ℕ`. -/
abbrev LinRow := List (ℕ × FPoly)

/-- Evaluate a `LinRow` at parameter vector `c : ℕ → K` and Hessian vector `h : ℕ → K`. -/
def linEval {K : Type*} [CommRing K] (c : ℕ → K) (h : ℕ → K) : LinRow → K
  | [] => 0
  | (j, p) :: rest => FPoly.eval p c * h j + linEval c h rest

@[simp] theorem linEval_nil {K : Type*} [CommRing K] (c h : ℕ → K) :
    linEval c h [] = 0 := rfl

@[simp] theorem linEval_cons {K : Type*} [CommRing K] (c h : ℕ → K) (j : ℕ) (p : FPoly)
    (rest : LinRow) :
    linEval c h ((j, p) :: rest) = FPoly.eval p c * h j + linEval c h rest := rfl

/-- Check whether an `FPoly` is structurally empty (after normalization). -/
def fpolyEmpty : FPoly → Bool
  | [] => true
  | _ => false

theorem eval_eq_zero_of_fpolyEmpty {K : Type*} [CommRing K] {p : FPoly}
    (hp : fpolyEmpty p = true) (c : ℕ → K) : FPoly.eval p c = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [fpolyEmpty] at hp

/-- Merge-add a head entry `(j, p)` into a sorted `LinRow`, dropping entries whose `padd` is `[]`. -/
def linAddAux (j : ℕ) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow) : LinRow → LinRow
  | [] => if fpolyEmpty p then r1 else (j, p) :: r1
  | (k, q) :: r2 =>
    if Nat.beq j k then
      let s := padd p q
      if fpolyEmpty s then rec r2 else (j, s) :: rec r2
    else if Nat.blt j k then
      (if fpolyEmpty p then rec ((k, q) :: r2) else (j, p) :: rec ((k, q) :: r2))
    else
      (k, q) :: linAddAux j p r1 rec r2

/-- Sum of two sorted `LinRow`s. -/
def linAdd : LinRow → LinRow → LinRow
  | [], r2 => r2
  | (j, p) :: r1, r2 => linAddAux j p r1 (linAdd r1) r2

/-- Scale a `LinRow` by an `FPoly`, dropping empty products. -/
def linScale (s : FPoly) : LinRow → LinRow
  | [] => []
  | (j, p) :: rest =>
    let q := pmul s p
    if fpolyEmpty q then linScale s rest else (j, q) :: linScale s rest

/-- Balanced sum of a list of `LinRow`s. -/
def linMergePairs : List LinRow → List LinRow
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => linAdd r1 r2 :: linMergePairs rest

def linSum : ℕ → List LinRow → LinRow
  | _, [] => []
  | _, [r] => r
  | 0, r :: rs => (r :: rs).foldr linAdd []
  | fuel + 1, r :: rs => linSum fuel (linMergePairs (r :: rs))

/-- Structural equality of two `LinRow`s (after normalization). -/
def linBeq : LinRow → LinRow → Bool
  | [], [] => true
  | (j, p) :: r1, (k, q) :: r2 => Nat.beq j k && pbeq p q && linBeq r1 r2
  | _, _ => false

section LinSoundness

variable {K : Type*} [CommRing K]

private theorem linEval_linAddAux (j : ℕ) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow)
    (c h : ℕ → K)
    (hrec : ∀ x, linEval c h (rec x) = linEval c h r1 + linEval c h x) (r2 : LinRow) :
    linEval c h (linAddAux j p r1 rec r2) = linEval c h ((j, p) :: r1) + linEval c h r2 := by
  induction r2 with
  | nil =>
    unfold linAddAux
    split_ifs with he
    · simp [eval_eq_zero_of_fpolyEmpty he c]
    · simp
  | cons t r2 ih =>
    rcases t with ⟨k, q⟩
    unfold linAddAux
    by_cases hjk : Nat.beq j k = true
    · simp only [hjk, ite_true]
      have hk : j = k := Nat.eq_of_beq_eq_true hjk
      subst hk
      by_cases hsum : fpolyEmpty (padd p q) = true
      · simp only [hsum, ite_true]
        have hs0 : FPoly.eval p c + FPoly.eval q c = 0 := by
          rw [← eval_padd]
          exact eval_eq_zero_of_fpolyEmpty hsum c
        simp only [hrec, linEval_cons]
        linear_combination -(h j) * hs0
      · simp only [hsum, Bool.false_eq_true, ite_false, linEval_cons, hrec, eval_padd]
        ring
    · simp only [hjk, Bool.false_eq_true, ite_false]
      by_cases hlt : Nat.blt j k = true
      · simp only [hlt, ite_true]
        by_cases hp1 : fpolyEmpty p = true
        · simp only [hp1, ite_true, hrec, linEval_cons, eval_eq_zero_of_fpolyEmpty hp1 c,
            zero_mul, zero_add]
        · simp only [hp1, Bool.false_eq_true, ite_false, linEval_cons, hrec]
          ring
      · simp only [hlt, Bool.false_eq_true, ite_false, linEval_cons, ih]
        ring

theorem linEval_linAdd (r1 r2 : LinRow) (c h : ℕ → K) :
    linEval c h (linAdd r1 r2) = linEval c h r1 + linEval c h r2 := by
  induction r1 generalizing r2 with
  | nil => simp [linAdd]
  | cons t r1 ih =>
    rcases t with ⟨j, p⟩
    exact linEval_linAddAux j p r1 (linAdd r1) c h ih r2

theorem linEval_linScale (s : FPoly) (r : LinRow) (c h : ℕ → K) :
    linEval c h (linScale s r) = FPoly.eval s c * linEval c h r := by
  induction r with
  | nil => simp [linScale]
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    unfold linScale
    dsimp only
    split_ifs with he
    · have h0 : FPoly.eval s c * FPoly.eval p c = 0 := by
        rw [← eval_pmul]
        exact eval_eq_zero_of_fpolyEmpty he c
      rw [ih, linEval_cons]
      linear_combination -(h j) * h0
    · simp only [linEval_cons, ih, eval_pmul]
      ring

private theorem linEval_linMergePairs (l : List LinRow) (c h : ℕ → K) :
    ((linMergePairs l).map fun r ↦ linEval c h r).sum = (l.map fun r ↦ linEval c h r).sum := by
  induction l using linMergePairs.induct with
  | case1 => rfl
  | case2 r => rfl
  | case3 r1 r2 rest ih =>
    simp only [linMergePairs, List.map_cons, List.sum_cons, linEval_linAdd, ih]
    ring

private theorem linEval_foldr_linAdd (l : List LinRow) (c h : ℕ → K) :
    linEval c h (l.foldr linAdd []) = (l.map fun r ↦ linEval c h r).sum := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [linEval_linAdd, ih]

theorem linEval_linSum (fuel : ℕ) (l : List LinRow) (c h : ℕ → K) :
    linEval c h (linSum fuel l) = (l.map fun r ↦ linEval c h r).sum := by
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp [linSum]
      | cons r2 rs' => exact linEval_foldr_linAdd (r :: r2 :: rs') c h
  | succ fuel ih =>
    cases l with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp [linSum]
      | cons r2 rs' =>
        simp only [linSum, ih, linEval_linMergePairs]

theorem linEval_of_linBeq {r1 r2 : LinRow} (hb : linBeq r1 r2 = true) (c h : ℕ → K) :
    linEval c h r1 = linEval c h r2 := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp [linBeq] at hb
  | cons t1 r1 ih =>
    cases r2 with
    | nil => simp [linBeq] at hb
    | cons t2 r2 =>
      rcases t1 with ⟨j, p⟩
      rcases t2 with ⟨k, q⟩
      simp only [linBeq, Bool.and_eq_true] at hb
      rw [linEval_cons, linEval_cons, Nat.eq_of_beq_eq_true hb.1.1, eq_of_pbeq hb.1.2, ih hb.2]

end LinSoundness

/-! ## 2. Straight-Line Program (SLP) Guarded Elimination Engine -/

/-- One derivation step in a guarded linear-elimination SLP.
Rows are indexed `0, 1, ...` starting with `initRows` and appending each derived row. -/
inductive ElimStep where
  /-- Sparse linear combination `∑ (idx, cof) ↦ cof * row[idx]`. -/
  | comb (terms : List (ℕ × FPoly))
  /-- Exact division of `row[prev]` by guard polynomial `guards[guardIdx]`, with claimed quotient `quot`. -/
  | divGuard (prev : ℕ) (guardIdx : ℕ) (quot : LinRow)
  /-- Exact division of `row[prev]` by nonzero integer `d`, with claimed quotient `quot`. -/
  | divInt (prev : ℕ) (d : ℤ) (quot : LinRow)

/-- Check and execute a single SLP step, returning the newly derived `LinRow` on success. -/
def execElimStep (rows : List LinRow) (guards : List FPoly) : ElimStep → Option LinRow
  | .comb terms =>
    some (linSum 32 (terms.map fun t ↦ linScale t.2 (rows.getD t.1 [])))
  | .divGuard prev gIdx quot =>
    let g := guards.getD gIdx []
    let rPrev := rows.getD prev []
    if !fpolyEmpty g && linBeq (linScale g quot) rPrev then some quot else none
  | .divInt prev d quot =>
    let rPrev := rows.getD prev []
    if !izero d && linBeq (linScale [(d, [])] quot) rPrev then some quot else none

/-- Execute a list of SLP steps in order, accumulating derived rows (in reverse for O(1) cons,
Wait: keeping forward append or reverse indexing!). Here we use reverse-indexed `revRows`?
No, forward `Array` / `List` with reverse storage makes lookup by forward index `i` via
`rows.getD i []` simple and clear. -/
def runElimSteps (guards : List FPoly) : List LinRow → List ElimStep → Option (List LinRow)
  | rows, [] => some rows
  | rows, s :: rest =>
    match execElimStep rows guards s with
    | some newRow => runElimSteps guards (rows ++ [newRow]) rest
    | none => none

/-- Check that running `steps` from `initRows` succeeds and that every `target ∈ targets`
appears at its listed index `(idx, target)` in the resulting row table. -/
def slpTargetsOk (initRows : List LinRow) (guards : List FPoly) (steps : List ElimStep)
    (targets : List (ℕ × LinRow)) : Bool :=
  match runElimSteps guards initRows steps with
  | none => false
  | some finalRows =>
    targets.all fun t ↦ linBeq (finalRows.getD t.1 []) t.2

private theorem getD_eq_zero_of_all {K : Type*} [CommRing K] {c h : ℕ → K}
    {rows : List LinRow} (hall : ∀ r ∈ rows, linEval c h r = 0) (i : ℕ) :
    linEval c h (rows.getD i []) = 0 := by
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hall _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    rfl

private theorem execElimStep_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {rows : List LinRow} {guards : List FPoly} {s : ElimStep} {newRow : LinRow}
    (hrows : ∀ r ∈ rows, linEval c h r = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execElimStep rows guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms =>
    simp only [execElimStep, Option.some.injEq] at hs
    rw [← hs, linEval_linSum, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, linEval_linScale, getD_eq_zero_of_all hrows, mul_zero]
  | divGuard prev gIdx quot =>
    simp only [execElimStep, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, getD_eq_zero_of_all hrows] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d quot =>
    simp only [execElimStep, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, getD_eq_zero_of_all hrows] at hscaled
      have hd_ne : d ≠ 0 := by
        intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by
        simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runElimSteps_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (steps : List ElimStep) (rows finalRows : List LinRow)
    (hrows : ∀ r ∈ rows, linEval c h r = 0)
    (hrun : runElimSteps guards rows steps = some finalRows) :
    ∀ r ∈ finalRows, linEval c h r = 0 := by
  induction steps generalizing rows with
  | nil =>
    simp only [runElimSteps, Option.some.injEq] at hrun
    exact hrun ▸ hrows
  | cons s rest ih =>
    simp only [runElimSteps] at hrun
    cases hx : execElimStep rows guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      have hnew := execElimStep_sound hrows hguards hx
      refine ih (rows ++ [newRow]) ?_ hrun
      intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact hrows r hr1
      · simp only [List.mem_singleton] at hr2; exact hr2 ▸ hnew

/-- **Master SLP Guarded-Elimination Soundness Theorem**:
if `slpTargetsOk initRows guards steps targets = true` (proved by `decide +kernel`),
every initial row vanishes at `(c, h)`, and every guard polynomial is nonzero at `c`,
then every target linear form vanishes at `(c, h)`. -/
theorem eval_targets_eq_zero_of_slpTargetsOk {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {initRows : List LinRow} {guards : List FPoly}
    {steps : List ElimStep} {targets : List (ℕ × LinRow)}
    (hinit : ∀ r ∈ initRows, linEval c h r = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hok : slpTargetsOk initRows guards steps targets = true) :
    ∀ t ∈ targets, linEval c h t.2 = 0 := by
  unfold slpTargetsOk at hok
  cases hrun : runElimSteps guards initRows steps with
  | none => rw [hrun] at hok; cases hok
  | some finalRows =>
    rw [hrun] at hok
    have hall := runElimSteps_sound hguards steps initRows finalRows hinit hrun
    intro t ht
    have hbeq := (List.all_eq_true.mp hok) t ht
    rw [← linEval_of_linBeq hbeq c h]
    exact getD_eq_zero_of_all hall t.1

/-! ## 3. Polynomial ideal membership reflection (`polyIdealOk`) -/

/-- Sparse polynomial linear combination `∑ cofs[i] * gens[i]`. -/
def polyLinComb (gens cofs : List FPoly) : FPoly :=
  psum 64 (List.zipWith pmul cofs gens)

/-- Pure-kernel check that `∑ cofs[i] * gens[i] = target` in `ℤ[x_0, x_1, ...]`. -/
def polyIdealOk (gens cofs : List FPoly) (target : FPoly) : Bool :=
  pbeq (padd (polyLinComb gens cofs) (pscale (-1, []) target)) []

private theorem eval_zipWith_pmul {K : Type*} [CommRing K] (c : ℕ → K)
    (cofs gens : List FPoly) (hgens : ∀ g ∈ gens, FPoly.eval g c = 0) :
    ((List.zipWith pmul cofs gens).map fun p ↦ FPoly.eval p c).sum = 0 := by
  induction cofs generalizing gens with
  | nil => rfl
  | cons a cofs ih =>
    cases gens with
    | nil => rfl
    | cons g gens =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_pmul,
        hgens g (by simp), mul_zero, zero_add]
      exact ih gens (fun x hx ↦ hgens x (by simp [hx]))

/-- If every generator vanishes at `c` and `polyIdealOk gens cofs target = true`,
then `target` vanishes at `c`. -/
theorem eval_eq_zero_of_polyIdealOk {K : Type*} [CommRing K] {c : ℕ → K}
    {gens cofs : List FPoly} {target : FPoly}
    (hgens : ∀ g ∈ gens, FPoly.eval g c = 0)
    (hok : polyIdealOk gens cofs target = true) :
    FPoly.eval target c = 0 := by
  have heq := eq_of_pbeq hok
  have heval : FPoly.eval (padd (polyLinComb gens cofs) (pscale (-1, []) target)) c = 0 := by
    rw [heq]; rfl
  rw [eval_padd, polyLinComb, eval_psum, eval_zipWith_pmul c cofs gens hgens, zero_add,
    eval_pscale] at heval
  simpa using heval

/-- Pure-kernel check that `∑ cofs[i] * gens[i] = a * guard^k` (`a ≠ 0`) excludes `guard ≠ 0`. -/
theorem false_of_polyIdealOk_guard {K : Type*} [Field K] [CharZero K] {c : ℕ → K}
    {gens cofs : List FPoly} {guard : FPoly} {a : ℤ} {k : ℕ}
    (ha : a ≠ 0)
    (hgens : ∀ g ∈ gens, FPoly.eval g c = 0)
    (hguard : FPoly.eval guard c ≠ 0)
    (hok : polyIdealOk gens cofs (pscale (a, []) (ppow guard k)) = true) :
    False := by
  have hz := eval_eq_zero_of_polyIdealOk hgens hok
  rw [eval_pscale, eval_ppow] at hz
  simp only [FMono.eval_nil, mul_one] at hz
  have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha
  exact mul_ne_zero haK (pow_ne_zero k hguard) hz

/-! ## 4. Constant-matrix sparse delta-encoded reflection (re-export for `h : ℕ → K`) -/

/-- Re-export of O2's ultra-fast pure-kernel sparse-column reflection engine. -/
theorem constMat_target_eq_zero {K : Type*} [Ring K]
    (M : ℕ → K) (cols : List (List (ℕ × ℤ))) (ws ts : List ℤ)
    (hrows : ∀ r ∈ CubeType.O2ConjS1.Class34x34.extractRows ws.length cols,
      CubeType.O2ConjS1.Class34x34.evalRow M r = 0)
    (hcheck : CubeType.O2ConjS1.Class34x34.checkCols ws cols ts = true) :
    CubeType.O2ConjS1.Class34x34.evalTargets M ts 0 = 0 :=
  CubeType.O2ConjS1.Class34x34.target_eq_zero M cols ws ts hrows hcheck

end IntegrableSystems.BHCC.QuadricCert
