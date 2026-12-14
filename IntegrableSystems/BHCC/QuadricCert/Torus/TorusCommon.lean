module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.QuadricCert.JetEngine
public import IntegrableSystems.BHCC.QuadricCert.Torus.FastEngine

/-!
# Shared torus-chart helpers for O1 quadric certificates

Provides:
* `mobiusH r k = g_u + g_v` and its symbolic counterpart `mobiusHSym`;
* `linDotMobius` and soundness `linEval_mobius_eq_zero_of_empty` for kernel-checking that any
  second-jet row annihilates the Möbius direction;
* `gaugeIdx`, `chartGuards`, and the master chart reduction `exists_mobius_of_chart_slp`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

open CubeType.TropicalCross CubeType.JetCert

/-! ## Möbius direction -/

/-- The Möbius Hessian direction `m_{u,v} = g_u + g_v`. -/
def mobiusH {K : Type*} [CommRing K] (r : Fin 4 → K) (k : Fin 120) : K :=
  segreGrad r (pairOf k).1 + segreGrad r (pairOf k).2

/-- Symbolic Möbius Hessian direction over `ℤ[r₀,r₁,r₂,r₃]`. -/
def mobiusHSym (k : Fin 120) : FPoly :=
  padd (segreGradSym stdRSym (pairOf k).1) (segreGradSym stdRSym (pairOf k).2)

theorem eval_mobiusHSym {K : Type*} [CommRing K] (r : Fin 4 → K) (k : Fin 120) :
    FPoly.eval (mobiusHSym k) (extR r) = mobiusH r k := by
  unfold mobiusHSym mobiusH
  rw [eval_padd, eval_segreGradSym, eval_segreGradSym]
  have hrf : (fun i : Fin 4 ↦ FPoly.eval (stdRSym i) (extR r)) = r := funext (eval_stdRSym r)
  rw [hrf]

/-- Symbolic dot product of a `LinRow` with `mobiusHSym`. -/
def linDotMobius (row : LinRow) : FPoly :=
  psum 64 (row.map fun t ↦ if h : t.1 < 120 then pmul t.2 (mobiusHSym ⟨t.1, h⟩) else [])

theorem eval_linDotMobius {K : Type*} [CommRing K] (r : Fin 4 → K) (row : LinRow) :
    FPoly.eval (linDotMobius row) (extR r) = linEval (extR r) (extH (mobiusH r)) row := by
  unfold linDotMobius
  rw [eval_psum, List.map_map]
  induction row with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, linEval_cons, ih]
    congr 1
    by_cases hj : j < 120
    · simp only [hj, dite_true, eval_pmul, eval_mobiusHSym, extH]
    · simp only [hj, dite_false, FPoly.eval_nil, extH, mul_zero]

theorem linEval_mobius_eq_zero_of_empty {K : Type*} [CommRing K] (r : Fin 4 → K)
    {row : LinRow} (he : fpolyEmpty (linDotMobius row) = true) :
    linEval (extR r) (extH (mobiusH r)) row = 0 := by
  rw [← eval_linDotMobius r row]
  exact eval_eq_zero_of_fpolyEmpty he (extR r)

theorem linEval_sub_smul {K : Type*} [CommRing K] (c : ℕ → K) (h m : Fin 120 → K)
    (κ : K) (row : LinRow) :
    linEval c (extH fun k ↦ h k - κ * m k) row =
      linEval c (extH h) row - κ * linEval c (extH m) row := by
  induction row with
  | nil => simp [linEval]
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [linEval_cons, ih, extH]
    by_cases hj : j < 120
    · simp only [hj, dite_true]; ring
    · simp only [hj, dite_false]; ring

/-! ## Torus chart gauge and guards -/

/-- Canonical gauge pair index `(15 ^^^ (1 <<< axis), 15)` on chart `axis`. -/
def gaugeIdx (axis : Fin 4) : Fin 120 :=
  match axis with
  | 0 => 119
  | 1 => 118
  | 2 => 113
  | 3 => 91

theorem pairOf_gaugeIdx (axis : Fin 4) : pairOf (gaugeIdx axis) = (lagIdx axis, 15) := by
  revert axis; decide +kernel

theorem mobiusH_gaugeIdx {K : Type*} [CommRing K] (r : Fin 4 → K) (axis : Fin 4) :
    mobiusH r (gaugeIdx axis) = r axis + 1 := by
  rw [mobiusH, pairOf_gaugeIdx, segreGrad_lagIdx, segreGrad_top]

/-- Guard polynomials `[r0, r1, r2, r3, r_axis + 1]` on chart `axis`. -/
def chartGuards (axis : Fin 4) : List FPoly :=
  [FPoly.var 0, FPoly.var 1, FPoly.var 2, FPoly.var 3, padd (FPoly.var axis.val) [(1, [])]]

theorem eval_chartGuards_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) {axis : Fin 4} (haxis : r axis + 1 ≠ 0) :
    ∀ g ∈ chartGuards axis, FPoly.eval g (extR r) ≠ 0 := by
  intro g hg
  simp only [chartGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 0
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 1
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 2
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 3
  · rw [eval_padd]
    have hv : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
    rw [hv]
    simpa [FPoly.eval, FMono.eval] using haxis

/-- Build the 120 single-variable SLP targets `(targetIdxs[k], [(k, 1)])`. -/
def unitTargets (targetIdxs : List ℕ) : List (ℕ × LinRow) :=
  List.zipWith (fun idx k ↦ (idx, [(k, [(1, [])])])) targetIdxs (List.range 120)

/-- Build the initial rows for a torus chart: gauge row followed by cached symbolic second-jet rows. -/
def chartInitRows (axis : Fin 4) (rowSpecs : List (Fin 5 × Fin 26 × Fin 26)) : List LinRow :=
  let g := gradCache stdRSym
  [((gaugeIdx axis).val, [(1, [])])] :: rowSpecs.map fun s ↦ fastSecondJetRow g s.1 s.2.1 s.2.2

/-- **Master Torus Chart Reduction Theorem**:
if `hmob` and `hslp` pass `decide +kernel` on chart `axis` (`r_axis + 1 ≠ 0`),
then every consistent quadric on that chart has pure Möbius Hessian `h_k = κ * (g_u + g_v)`. -/
theorem exists_mobius_of_chart_slp {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (axis : Fin 4)
    (hr : ∀ i : Fin 4, r i ≠ 0) (haxis : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep)
    (targetIdxs : List ℕ)
    (hlen : targetIdxs.length = 120)
    (hmob : (rowSpecs.map fun s ↦ fastSecondJetRow (gradCache stdRSym) s.1 s.2.1 s.2.2).all
      (fun row ↦ fpolyEmpty (linDotMobius row)) = true)
    (hslp : fastSlpTargetsOk (chartInitRows axis rowSpecs) (chartGuards axis)
      steps (unitTargets targetIdxs) = true) :
    ∃ κ : K, ∀ k : Fin 120, h k = κ * mobiusH r k := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let κ : K := h (gaugeIdx axis) / (r axis + 1)
  let h' : Fin 120 → K := fun k ↦ h k - κ * mobiusH r k
  have hgauge : h' (gaugeIdx axis) = 0 := by
    simp only [h', κ, mobiusH_gaugeIdx]
    field_simp [haxis]
    ring
  have hinit : ∀ row ∈ chartInitRows axis rowSpecs, linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    simp only [chartInitRows, List.mem_cons] at hrow
    rcases hrow with rfl | hmem
    · simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
        List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, hgauge]
    · have hmob_row : fpolyEmpty (linDotMobius row) = true := (List.all_eq_true.mp hmob) row hmem
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hmem
      rw [linEval_sub_smul, linEval_fastSecondJetRow_eq_zero hc s.1 s.2.1 s.2.2,
        linEval_mobius_eq_zero_of_empty r hmob_row, mul_zero, sub_zero]
  have htargets := eval_targets_eq_zero_of_fastSlpTargetsOk hinit
    (eval_chartGuards_ne_zero hr haxis) hslp
  refine ⟨κ, fun k ↦ ?_⟩
  have hmem : (targetIdxs[k.val]'(by omega), [(k.val, [(1, [])])]) ∈ unitTargets targetIdxs := by
    unfold unitTargets
    rw [List.mem_iff_getElem]
    refine ⟨k.val, by simp [hlen], ?_⟩
    simp
  have hzero := htargets _ hmem
  simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, h'] at hzero
  exact sub_eq_zero.mp hzero

/-- Combined single-pass kernel check for a torus chart certificate:
computes `jetRows` once, checks that every row annihilates `mobiusHSym`, and runs the fast trie SLP. -/
def chartCertOk (axis : Fin 4) (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep) (targetIdxs : List ℕ) : Bool :=
  let g := gradCache stdRSym
  let jetRows := rowSpecs.map fun s ↦ fastSecondJetRow g s.1 s.2.1 s.2.2
  jetRows.all (fun row ↦ fpolyEmpty (linDotMobius row)) &&
    fastSlpTargetsOk ([((gaugeIdx axis).val, [(1, [])])] :: jetRows)
      (chartGuards axis) steps (unitTargets targetIdxs)

theorem exists_mobius_of_chartCertOk {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (axis : Fin 4)
    (hr : ∀ i : Fin 4, r i ≠ 0) (haxis : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep)
    (targetIdxs : List ℕ)
    (hlen : targetIdxs.length = 120)
    (hok : chartCertOk axis rowSpecs steps targetIdxs = true) :
    ∃ κ : K, ∀ k : Fin 120, h k = κ * mobiusH r k := by
  unfold chartCertOk at hok
  dsimp only at hok
  rw [Bool.and_eq_true] at hok
  exact exists_mobius_of_chart_slp axis hr haxis hc rowSpecs steps targetIdxs hlen hok.1 hok.2

/-- **Master Literal-Checked Torus Chart Reduction Theorem**:
verifies the ground literal init rows once against O(1) `fastBilinRowStd`, verifies Möbius
annihilation on the literals, and verifies the literal-checked `FastStep` SLP with zero thunk blowup. -/
theorem exists_mobius_of_checked_chart {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} (axis : Fin 4)
    (hr : ∀ i : Fin 4, r i ≠ 0) (haxis : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (initLits : List LinRow)
    (steps : List FastStep)
    (targetIdxs : List ℕ)
    (hlen : targetIdxs.length = 120)
    (hmatch : rowsMatchStd rowSpecs initLits = true)
    (hmob : initLits.all (fun row ↦ fpolyEmpty (linDotMobius row)) = true)
    (hslp : fastCheckedSlpOk ([((gaugeIdx axis).val, [(1, [])])] :: initLits)
      (chartGuards axis) steps (unitTargets targetIdxs) = true) :
    ∃ κ : K, ∀ k : Fin 120, h k = κ * mobiusH r k := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let κ : K := h (gaugeIdx axis) / (r axis + 1)
  let h' : Fin 120 → K := fun k ↦ h k - κ * mobiusH r k
  have hgauge : h' (gaugeIdx axis) = 0 := by
    simp only [h', κ, mobiusH_gaugeIdx]
    field_simp [haxis]
    ring
  have hlit_zero := linEval_eq_zero_of_rowsMatchStd hc hmatch
  have hinit : ∀ row ∈ ([((gaugeIdx axis).val, [(1, [])])] :: initLits),
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    simp only [List.mem_cons] at hrow
    rcases hrow with rfl | hmem
    · simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
        List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, hgauge]
    · have hmob_row : fpolyEmpty (linDotMobius row) = true := (List.all_eq_true.mp hmob) row hmem
      rw [linEval_sub_smul, hlit_zero row hmem,
        linEval_mobius_eq_zero_of_empty r hmob_row, mul_zero, sub_zero]
  have htargets := eval_targets_eq_zero_of_fastCheckedSlpOk hinit
    (eval_chartGuards_ne_zero hr haxis) hslp
  refine ⟨κ, fun k ↦ ?_⟩
  have hmem : (targetIdxs[k.val]'(by omega), [(k.val, [(1, [])])]) ∈ unitTargets targetIdxs := by
    unfold unitTargets
    rw [List.mem_iff_getElem]
    refine ⟨k.val, by simp [hlen], ?_⟩
    simp
  have hzero := htargets _ hmem
  simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, h'] at hzero
  exact sub_eq_zero.mp hzero

end IntegrableSystems.BHCC.QuadricCert.Torus
