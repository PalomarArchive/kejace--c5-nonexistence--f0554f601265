module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.QuadricCert.JetEngine

/-!
# Shared infrastructure for zero-gradient quadric chart certificates

Provides:
* symbolic zero-stratum parameter map `rSymOfZ` and active-face predicate `inS`;
* known Hessian kernel family `hKnown` (`Q = L * (1 + A_outside) + κ * H_inside`) and its
  symbolic counterpart `hKnownSym`;
* pure-kernel SLP chart checker `chartSLPOk` with soundness theorem `h_eq_hKnown_of_chartSLPOk`;
* pure-kernel single-monomial third-jet bottom obstruction theorem `false_of_hKnown_bottom_monom`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function PolynomialJetTower ConstantGradient
  CubeType.TropicalCross CubeType.JetCert IntegrableSystems.BHCC.QuadricCert

/-! ## 1. Zero-axis stratum definitions -/

/-- Symbolic parameter map setting `r_i = 0` for `i ∈ Z` and `r_i = var i` for `i ∉ Z`. -/
def rSymOfZ (Z : Fin 4 → Bool) : Fin 4 → FPoly :=
  fun i ↦ if Z i then [] else FPoly.var i.val

/-- Whether vertex `v : Fin 16` lies in the active subcube `S = {v | ∀ i ∈ Z, v_i = true}`. -/
def inS (Z : Fin 4 → Bool) (v : Fin 16) : Bool :=
  (List.finRange 4).all fun i ↦ if Z i then vtx v i else true

theorem inS_eq_true_iff (Z : Fin 4 → Bool) (v : Fin 16) :
    inS Z v = true ↔ ∀ i : Fin 4, Z i = true → vtx v i = true := by
  unfold inS
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i (List.mem_finRange i)
    simpa [hi] using this
  · intro h i _
    by_cases hi : Z i = true
    · simp [hi, h i hi]
    · simp [hi]

theorem inS_top (Z : Fin 4 → Bool) : inS Z 15 = true := by
  rw [inS_eq_true_iff]
  intro i _
  simp [vtx_top, top4V]

theorem inS_lagIdx (Z : Fin 4 → Bool) (axis : Fin 4) (haxis : Z axis = false) :
    inS Z (lagIdx axis) = true := by
  rw [inS_eq_true_iff]
  intro i hi
  have hne : i ≠ axis := by intro heq; subst heq; simp [haxis] at hi
  have hv : ∀ (a b : Fin 4), b ≠ a → vtx (lagIdx a) b = true := by decide
  exact hv axis i hne

theorem inS_zero_eq_false (Z : Fin 4 → Bool) (hZ : ∃ i : Fin 4, Z i = true) :
    inS Z 0 = false := by
  cases h : inS Z 0 with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨i, hi⟩ := hZ
    have ht := (inS_eq_true_iff Z 0).mp h i hi
    have h0 : vtx 0 i = false := by rw [vtx_bot]
    rw [h0] at ht
    cases ht

theorem segreGrad_eq_zero_of_not_inS {K : Type*} [CommRing K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    {v : Fin 16} (hv : inS Z v = false) :
    segreGrad r v = 0 := by
  have hex : ∃ i : Fin 4, Z i = true ∧ vtx v i = false := by
    by_contra hall
    push Not at hall
    have ht : inS Z v = true := (inS_eq_true_iff Z v).mpr fun i hi ↦ by
      cases hvi : vtx v i with
      | true => rfl
      | false => exact absurd hvi (hall i hi)
    rw [ht] at hv
    cases hv
  obtain ⟨i, hiZ, hvi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi, hZ0 i hiZ])

theorem eval_rSymOfZ {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (c : ℕ → K)
    (hc0 : c 0 = r 0) (hc1 : c 1 = r 1) (hc2 : c 2 = r 2) (hc3 : c 3 = r 3) (i : Fin 4) :
    FPoly.eval (rSymOfZ Z i) c = r i := by
  unfold rSymOfZ
  by_cases hi : Z i = true
  · simp [hi, hZ0 i hi]
  · simp only [hi, Bool.false_eq_true, ite_false]
    fin_cases i <;> simp [FPoly.var, FPoly.eval, FMono.eval, hc0, hc1, hc2, hc3]

theorem eval_rSymOfZ_extR {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (i : Fin 4) :
    FPoly.eval (rSymOfZ Z i) (extR r) = r i :=
  eval_rSymOfZ Z hZ0 (extR r) rfl rfl rfl rfl i

/-! ## 2. Known Hessian kernel family and symbolic directions -/

/-- Known Hessian family `hKnown Z r a κ`: outside-factor directions `a_u g_v + a_v g_u`
(for `u, v ∉ S`) plus inside-Mobius direction `κ (g_u + g_v)` (for `u, v ∈ S`). -/
def hKnown {K : Type*} [CommRing K] (Z : Fin 4 → Bool) (r : Fin 4 → K)
    (a : Fin 16 → K) (κ : K) (k : Fin 120) : K :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  (if inS Z u then 0 else a u * segreGrad r v) +
  (if inS Z v then 0 else a v * segreGrad r u) +
  (if inS Z u && inS Z v then κ * (segreGrad r u + segreGrad r v) else 0)

/-- Outside-factor basis direction `w ∉ S`. -/
def dirOut {K : Type*} [CommRing K] (r : Fin 4 → K) (w : Fin 16) (k : Fin 120) : K :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  if u = w then segreGrad r v
  else if v = w then segreGrad r u
  else 0

/-- Inside-Mobius basis direction. -/
def dirMob {K : Type*} [CommRing K] (Z : Fin 4 → Bool) (r : Fin 4 → K) (k : Fin 120) : K :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  if inS Z u && inS Z v then segreGrad r u + segreGrad r v else 0

/-- Symbolic outside-factor basis direction `w`. -/
def dirOutSym (Z : Fin 4 → Bool) (w : Fin 16) (k : Fin 120) : FPoly :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  if u == w then segreGradSym (rSymOfZ Z) v
  else if v == w then segreGradSym (rSymOfZ Z) u
  else []

/-- Symbolic inside-Mobius basis direction. -/
def dirMobSym (Z : Fin 4 → Bool) (k : Fin 120) : FPoly :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  if inS Z u && inS Z v then
    padd (segreGradSym (rSymOfZ Z) u) (segreGradSym (rSymOfZ Z) v)
  else []

theorem eval_dirOutSym {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (w : Fin 16) (k : Fin 120) :
    FPoly.eval (dirOutSym Z w k) (extR r) = dirOut r w k := by
  unfold dirOutSym dirOut
  have hfun : (fun i ↦ FPoly.eval (rSymOfZ Z i) (extR r)) = r := funext (eval_rSymOfZ_extR Z hZ0)
  by_cases h1 : (pairOf k).1 = w
  · simp [h1, eval_segreGradSym, hfun]
  · by_cases h2 : (pairOf k).2 = w
    · simp [h1, h2, eval_segreGradSym, hfun]
    · simp [h1, h2]

theorem eval_dirMobSym {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (k : Fin 120) :
    FPoly.eval (dirMobSym Z k) (extR r) = dirMob Z r k := by
  unfold dirMobSym dirMob
  dsimp only
  have hfun : (fun i ↦ FPoly.eval (rSymOfZ Z i) (extR r)) = r := funext (eval_rSymOfZ_extR Z hZ0)
  split_ifs
  · rw [eval_padd, eval_segreGradSym, eval_segreGradSym, hfun]
  · rfl

theorem hKnown_eq_sum_dirs {K : Type*} [CommRing K] (Z : Fin 4 → Bool) (r : Fin 4 → K)
    (a : Fin 16 → K) (κ : K) (k : Fin 120) :
    hKnown Z r a κ k =
      (∑ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
        a w * dirOut r w k) +
      κ * dirMob Z r k := by
  unfold hKnown dirMob
  dsimp only
  congr 1
  · set u := (pairOf k).1
    set v := (pairOf k).2
    have huv : u ≠ v := pairOf_ne k
    have hsum : ∀ w : Fin 16,
        a w * dirOut r w k =
          (if w = u then a u * segreGrad r v else 0) +
          (if w = v then a v * segreGrad r u else 0) := by
      intro w
      unfold dirOut
      dsimp only
      change a w * (if u = w then segreGrad r v else if v = w then segreGrad r u else 0) = _
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [huv, hwu]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
    rw [Finset.sum_congr rfl fun w _ ↦ hsum w, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true']
    cases inS Z u <;> cases inS Z v <;> simp
  · split_ifs <;> ring

/-! ## 3. Linear-form algebra lemmas and symbolic kernel verification -/

theorem linEval_sub {K : Type*} [CommRing K] (c h1 h2 : ℕ → K) (row : LinRow) :
    linEval c (fun n ↦ h1 n - h2 n) row = linEval c h1 row - linEval c h2 row := by
  induction row with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [linEval_cons, ih]
    ring

theorem linEval_add {K : Type*} [CommRing K] (c h1 h2 : ℕ → K) (row : LinRow) :
    linEval c (fun n ↦ h1 n + h2 n) row = linEval c h1 row + linEval c h2 row := by
  induction row with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [linEval_cons, ih]
    ring

theorem linEval_smul {K : Type*} [CommRing K] (c : ℕ → K) (s : K) (h : ℕ → K) (row : LinRow) :
    linEval c (fun n ↦ s * h n) row = s * linEval c h row := by
  induction row with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [linEval_cons, ih]
    ring

theorem linEval_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (c : ℕ → K) (f : ι → ℕ → K) (row : LinRow) :
    linEval c (fun n ↦ ∑ i ∈ s, f i n) row = ∑ i ∈ s, linEval c (f i) row := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction row with
    | nil => rfl
    | cons t rest ih =>
      rcases t with ⟨j, p⟩
      simp [linEval_cons, ih]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [linEval_add, ih]

/-- Symbolic dot product of a `LinRow` with a vector `v : Fin 120 → FPoly`. -/
def linDot (row : LinRow) (v : Fin 120 → FPoly) : FPoly :=
  psum 32 (row.map fun t ↦ if h : t.1 < 120 then pmul t.2 (v ⟨t.1, h⟩) else [])

theorem eval_linDot {K : Type*} [CommRing K] (row : LinRow) (v : Fin 120 → FPoly)
    (dir : Fin 120 → K) (c : ℕ → K) (hv : ∀ k, FPoly.eval (v k) c = dir k) :
    FPoly.eval (linDot row v) c = linEval c (extH dir) row := by
  unfold linDot
  rw [eval_psum, List.map_map]
  induction row with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, linEval_cons, ih]
    congr 1
    by_cases hj : j < 120
    · simp [hj, extH, eval_pmul, hv]
    · simp [hj, extH]

/-- Pure-kernel check that `row` annihilates every outside-factor direction and the inside-Mobius
direction for zero stratum `Z`. -/
def rowAnnihilatesKnown (Z : Fin 4 → Bool) (row : LinRow) : Bool :=
  fpolyEmpty (linDot row (dirMobSym Z)) &&
  ((List.finRange 16).filter fun w ↦ !inS Z w).all fun w ↦
    fpolyEmpty (linDot row (dirOutSym Z w))

theorem linEval_hKnown_eq_zero_of_rowAnnihilatesKnown {K : Type*} [CommRing K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (a : Fin 16 → K) (κ : K) {row : LinRow}
    (hok : rowAnnihilatesKnown Z row = true) :
    linEval (extR r) (extH (hKnown Z r a κ)) row = 0 := by
  simp only [rowAnnihilatesKnown, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hmob, hout⟩ := hok
  have hext : extH (hKnown Z r a κ) =
      fun n ↦ (∑ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
        a w * extH (dirOut r w) n) + κ * extH (dirMob Z r) n := by
    funext n
    by_cases hn : n < 120
    · simp only [extH, hn, dite_true]
      exact hKnown_eq_sum_dirs Z r a κ ⟨n, hn⟩
    · simp only [extH, hn, dite_false, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hext, linEval_add, linEval_sum, linEval_smul]
  have hmob0 : linEval (extR r) (extH (dirMob Z r)) row = 0 := by
    rw [← eval_linDot row (dirMobSym Z) (dirMob Z r) (extR r) (eval_dirMobSym Z hZ0)]
    exact eval_eq_zero_of_fpolyEmpty hmob (extR r)
  have hout0 : ∀ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
      linEval (extR r) (fun n ↦ a w * extH (dirOut r w) n) row = 0 := by
    intro w hw
    rw [linEval_smul]
    have hwlist : w ∈ (List.finRange 16).filter (fun w ↦ !inS Z w) := by
      simp only [List.mem_filter, List.mem_finRange, true_and]
      exact (Finset.mem_filter.mp hw).2
    have hfw := hout w hwlist
    have hd0 : linEval (extR r) (extH (dirOut r w)) row = 0 := by
      rw [← eval_linDot row (dirOutSym Z w) (dirOut r w) (extR r) (eval_dirOutSym Z hZ0 w)]
      exact eval_eq_zero_of_fpolyEmpty hfw (extR r)
    rw [hd0, mul_zero]
  rw [Finset.sum_eq_zero hout0, hmob0, mul_zero, add_zero]

/-! ## 4. Guarded SLP chart checker and soundness -/

/-- Canonical list of chart guard polynomials `[r_i | i ∉ Z] ++ [r_axis + 1]`. -/
def chartGuards (Z : Fin 4 → Bool) (axis : Fin 4) : List FPoly :=
  ((List.finRange 4).filter fun i ↦ !Z i).map (fun i ↦ FPoly.var i.val) ++
    [padd (FPoly.var axis.val) [(1, [])]]

/-- Gauge coordinate indices: `(v, 15)` for `v ∉ S` and `(lagIdx axis, 15)`. -/
def gaugeIdxs (Z : Fin 4 → Bool) (axis : Fin 4) : List (Fin 120) :=
  ((List.finRange 16).filter fun v ↦ !inS Z v).map (fun v ↦ pairIdx v 15) ++
    [pairIdx (lagIdx axis) 15]

/-- Initial gauge `LinRow`s asserting `h'_k = 0` for each gauge coordinate `k`. -/
def gaugeRows (Z : Fin 4 → Bool) (axis : Fin 4) : List LinRow :=
  (gaugeIdxs Z axis).map fun k ↦ [(k.val, [(1, [])])]

/-- Pure-kernel checker for a closed proper-zero guarded chart SLP.
`targetRowIdxs` must have length 120 and list, for each `k : Fin 120`, the row index in the
SLP table equal to `[(k.val, [(1, [])])]`. -/
def chartSLPOk (Z : Fin 4 → Bool) (axis : Fin 4)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep) (targetRowIdxs : List ℕ) : Bool :=
  let jetRows := rowSpecs.map fun s ↦ secondJetRowSym (rSymOfZ Z) s.1 s.2.1 s.2.2
  let initRows := gaugeRows Z axis ++ jetRows
  let targets := (List.finRange 120).zipWith (fun k idx ↦ (idx, [(k.val, [(1, [])])])) targetRowIdxs
  Nat.beq targetRowIdxs.length 120 &&
  jetRows.all (rowAnnihilatesKnown Z) &&
  slpTargetsOk initRows (chartGuards Z axis) steps targets

private theorem eval_chartGuards_ne_zero {K : Type*} [CommRing K]
    (Z : Fin 4 → Bool) (axis : Fin 4) {r : Fin 4 → K}
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisP1 : r axis + 1 ≠ 0) :
    ∀ g ∈ chartGuards Z axis, FPoly.eval g (extR r) ≠ 0 := by
  intro g hg
  unfold chartGuards at hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg1
    have hif : Z i = false := by
      have := (List.mem_filter.mp hi).2
      simpa using this
    have hev : FPoly.eval (FPoly.var i.val) (extR r) = r i := eval_stdRSym r i
    rw [hev]
    exact hZne i hif
  · simp only [List.mem_singleton] at hg2
    subst hg2
    rw [eval_padd]
    have hev : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
    rw [hev]
    simpa [FPoly.eval] using haxisP1

/-- **Master Chart SLP Soundness Theorem**:
if `chartSLPOk Z axis rowSpecs steps targetRowIdxs = true`, then every consistent normalized
quadric on the guarded chart `(Z, axis)` has `h = hKnown Z r a κ`. -/
theorem h_eq_hKnown_of_chartSLPOk {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (axis : Fin 4)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisNotZ : Z axis = false)
    (haxisP1 : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (steps : List ElimStep) (targetRowIdxs : List ℕ)
    (hok : chartSLPOk Z axis rowSpecs steps targetRowIdxs = true) :
    ∃ (a : Fin 16 → K) (κ : K),
      (∀ v : Fin 16, inS Z v = true → a v = 0) ∧
      ∀ k : Fin 120, h k = hKnown Z r a κ k := by
  let a : Fin 16 → K := fun v ↦ if inS Z v then 0 else h (pairIdx v 15)
  let κ : K := h (pairIdx (lagIdx axis) 15) / (r axis + 1)
  have ha_supp : ∀ v : Fin 16, inS Z v = true → a v = 0 := by
    intro v hv; simp [a, hv]
  refine ⟨a, κ, ha_supp, ?_⟩
  let h' : Fin 120 → K := fun k ↦ h k - hKnown Z r a κ k
  have hsub : extH h' = fun n ↦ extH h n - extH (hKnown Z r a κ) n := by
    funext n
    by_cases hn : n < 120 <;> simp [extH, hn, h']
  -- Unpack `hok`
  unfold chartSLPOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hlen, hann⟩, hslp⟩ := hok
  have hlen' : targetRowIdxs.length = 120 := Nat.eq_of_beq_eq_true hlen
  -- Gauge vanishing on `h'`
  have hgauge_zero : ∀ k ∈ gaugeIdxs Z axis, h' k = 0 := by
    intro k hk
    unfold gaugeIdxs at hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk1
      have hv_out : inS Z v = false := by
        have := (List.mem_filter.mp hv).2
        simpa using this
      have hv_lt : v < 15 := by
        have hv15 : v ≠ 15 := by
          intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
        omega
      have hp := pairOf_pairIdx v 15 hv_lt
      change h (pairIdx v 15) - hKnown Z r a κ (pairIdx v 15) = 0
      unfold hKnown
      rw [hp]
      simp [hv_out, inS_top Z, a]
    · simp only [List.mem_singleton] at hk2
      subst hk2
      have hlag_lt : lagIdx axis < 15 := by
        fin_cases axis <;> decide
      have hp := pairOf_pairIdx (lagIdx axis) 15 hlag_lt
      have hlag_in : inS Z (lagIdx axis) = true := inS_lagIdx Z axis haxisNotZ
      change h (pairIdx (lagIdx axis) 15) - hKnown Z r a κ (pairIdx (lagIdx axis) 15) = 0
      unfold hKnown
      rw [hp]
      simp only [hlag_in, inS_top Z, Bool.and_self, ite_true, zero_add, segreGrad_lagIdx,
        segreGrad_top, κ]
      rw [div_mul_cancel₀ _ haxisP1, sub_self]
  -- Initial rows vanish on `h'`
  have hinit : ∀ row ∈ gaugeRows Z axis ++
      rowSpecs.map (fun s ↦ secondJetRowSym (rSymOfZ Z) s.1 s.2.1 s.2.2),
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hg | hj
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [linEval_cons, linEval_nil, FPoly.eval, extH, hgauge_zero k hk]
    · have hann_row : rowAnnihilatesKnown Z row = true := (List.all_eq_true.mp hann) row hj
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hj
      rw [hsub, linEval_sub]
      rw [linEval_secondJetRowSym_eq_zero hc (rSymOfZ Z) (extR r) (eval_rSymOfZ_extR Z hZ0)]
      rw [linEval_hKnown_eq_zero_of_rowAnnihilatesKnown Z hZ0 a κ hann_row, sub_self]
  -- Run SLP soundness
  have htargets := eval_targets_eq_zero_of_slpTargetsOk hinit
    (eval_chartGuards_ne_zero Z axis hZne haxisP1) hslp
  intro k
  have hmem : (targetRowIdxs[k.val]'(by omega), ([(k.val, ([(1, [])] : FPoly))] : LinRow)) ∈
      (List.finRange 120).zipWith
        (fun (k : Fin 120) (idx : ℕ) ↦ (idx, ([(k.val, ([(1, [])] : FPoly))] : LinRow)))
        targetRowIdxs := by
    rw [List.mem_iff_getElem]
    refine ⟨k.val, by simp [hlen'], ?_⟩
    simp
  have hz := htargets _ hmem
  simp only [linEval_cons, linEval_nil, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
    Int.cast_one, mul_one, add_zero, one_mul, extH, Fin.is_lt, dite_true] at hz
  exact sub_eq_zero.mp hz

/-! ## 5. Single-monomial third-jet bottom obstruction -/

/-- Symbolic Hessian `hKnownSym Z` with variables `0..3 = r`, `4 = κ`, `5+v = a_v`. -/
def hKnownSym (Z : Fin 4 → Bool) (k : Fin 120) : FPoly :=
  let u := (pairOf k).1
  let v := (pairOf k).2
  let gu := segreGradSym (rSymOfZ Z) u
  let gv := segreGradSym (rSymOfZ Z) v
  let t1 := if inS Z u then [] else pmul (FPoly.var (5 + u.val)) gv
  let t2 := if inS Z v then [] else pmul (FPoly.var (5 + v.val)) gu
  let t3 := if inS Z u && inS Z v then pmul (FPoly.var 4) (padd gu gv) else []
  padd (padd t1 t2) t3

/-- Parameter vector for `hKnownSym`: `0..3 ↦ r`, `4 ↦ κ`, `5+v ↦ a v`. -/
def extZParam {K : Type*} [Zero K] (r : Fin 4 → K) (κ : K) (a : Fin 16 → K) : ℕ → K
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => r 3
  | 4 => κ
  | n + 5 => if h : n < 16 then a ⟨n, h⟩ else 0

theorem eval_hKnownSym {K : Type*} [CommRing K] (Z : Fin 4 → Bool) {r : Fin 4 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (a : Fin 16 → K) (κ : K) (k : Fin 120) :
    FPoly.eval (hKnownSym Z k) (extZParam r κ a) = hKnown Z r a κ k := by
  have hr : ∀ i, FPoly.eval (rSymOfZ Z i) (extZParam r κ a) = r i :=
    eval_rSymOfZ Z hZ0 (extZParam r κ a) rfl rfl rfl rfl
  have hfun : (fun i ↦ FPoly.eval (rSymOfZ Z i) (extZParam r κ a)) = r := funext hr
  have ha_eval : ∀ v : Fin 16, FPoly.eval (FPoly.var (5 + v.val)) (extZParam r κ a) = a v := by
    intro v
    simp only [FPoly.var, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
      Int.cast_one, one_mul, mul_one, pow_one, add_zero]
    rw [Nat.add_comm 5 v.val]
    simp [extZParam, v.is_lt]
  have hκ_eval : FPoly.eval (FPoly.var 4) (extZParam r κ a) = κ := by
    simp [FPoly.var, FPoly.eval, FMono.eval, extZParam]
  unfold hKnownSym hKnown
  dsimp only
  rw [eval_padd, eval_padd]
  congr 1
  · congr 1
    · split_ifs
      · rfl
      · rw [eval_pmul, ha_eval, eval_segreGradSym, hfun]
    · split_ifs
      · rfl
      · rw [eval_pmul, ha_eval, eval_segreGradSym, hfun]
  · split_ifs
    · rw [eval_pmul, hκ_eval, eval_padd, eval_segreGradSym, eval_segreGradSym, hfun]
    · rfl

/-- Target `FPoly` for `κ * a_0 * coeff * r_0^e0 * r_1^e1 * r_2^e2 * r_3^e3 * (r_j + 1)?`. -/
def bottomObstructionPoly (coeff : ℤ) (e0 e1 e2 e3 : ℕ) (plusAxis : Option (Fin 4)) : FPoly :=
  let mon : FMono :=
    [(0, e0), (1, e1), (2, e2), (3, e3), (4, 1), (5, 1)].filter fun t ↦ !Nat.beq t.2 0
  let base : FPoly := [(coeff, mon)]
  match plusAxis with
  | none => base
  | some j => pmul base (padd (FPoly.var j.val) [(1, [])])

private theorem eval_mon_entry {K : Type*} [CommRing K] (c : ℕ → K) (i e : ℕ) (m : FMono) :
    FMono.eval (if (!Nat.beq e 0) = true then (i, e) :: m else m) c =
      c i ^ e * FMono.eval m c := by
  cases e with
  | zero => simp
  | succ n =>
    change FMono.eval ((i, n + 1) :: m) c = c i ^ (n + 1) * FMono.eval m c
    simp [FMono.eval_cons]

theorem eval_bottomObstructionPoly {K : Type*} [CommRing K]
    (r : Fin 4 → K) (κ : K) (a : Fin 16 → K)
    (coeff : ℤ) (e0 e1 e2 e3 : ℕ) (plusAxis : Option (Fin 4)) :
    FPoly.eval (bottomObstructionPoly coeff e0 e1 e2 e3 plusAxis) (extZParam r κ a) =
      (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * κ * a 0 *
        (match plusAxis with | none => 1 | some j => r j + 1) := by
  have hbase :
      FPoly.eval [(coeff, [(0, e0), (1, e1), (2, e2), (3, e3), (4, 1), (5, 1)].filter
        fun t ↦ !Nat.beq t.2 0)] (extZParam r κ a) =
      (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * κ * a 0 := by
    simp only [FPoly.eval_cons, FPoly.eval_nil, add_zero, List.filter_cons, List.filter_nil]
    rw [eval_mon_entry, eval_mon_entry, eval_mon_entry, eval_mon_entry, eval_mon_entry,
      eval_mon_entry]
    simp only [FMono.eval_nil, extZParam, pow_one, mul_one]
    have ha0 : extZParam r κ a 5 = a 0 := rfl
    change (coeff : K) * (r 0 ^ e0 * (r 1 ^ e1 * (r 2 ^ e2 * (r 3 ^ e3 * (κ * a 0))))) = _
    ring
  unfold bottomObstructionPoly
  dsimp only
  cases plusAxis with
  | none => rw [hbase, mul_one]
  | some j =>
    rw [eval_pmul, hbase, eval_padd]
    have hj : FPoly.eval (FPoly.var j.val) (extZParam r κ a) = r j := by
      fin_cases j <;> simp [FPoly.var, FPoly.eval, FMono.eval, extZParam]
    rw [hj]
    simp [FPoly.eval]

/-- **Master Single-Monomial Bottom Obstruction Theorem**:
given `h = hKnown Z r a κ` on a nonempty zero stratum `Z`, if a single polarized third-jet
monomial equals `coeff * r_0^e0 * r_1^e1 * r_2^e2 * r_3^e3 * κ * a_0 * (r_j + 1)?` with
nonzero factors, then `κ * a_0 = 0`, contradicting `Irreducible ∧ FullSupport`. -/
theorem false_of_hKnown_bottom_monom {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool)
    (hZnonempty : ∃ i : Fin 4, Z i = true)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z r a κ k)
    (face : Fin 5) (p q s : Fin 26)
    (coeff : ℤ) (e0 e1 e2 e3 : ℕ) (plusAxis : Option (Fin 4))
    (hcoeff : coeff ≠ 0)
    (he0 : e0 ≠ 0 → r 0 ≠ 0) (he1 : e1 ≠ 0 → r 1 ≠ 0)
    (he2 : e2 ≠ 0 → r 2 ≠ 0) (he3 : e3 ≠ 0 → r 3 ≠ 0)
    (hplus : ∀ j, plusAxis = some j → r j + 1 ≠ 0)
    (hcheck : pbeq (thirdJetMonom (rSymOfZ Z) (hKnownSym Z) face p q s)
                   (bottomObstructionPoly coeff e0 e1 e2 e3 plusAxis) = true) :
    False := by
  let c := extZParam r κ a
  have hr : ∀ i, FPoly.eval (rSymOfZ Z i) c = r i :=
    eval_rSymOfZ Z hZ0 c rfl rfl rfl rfl
  have hh_eval : ∀ k, FPoly.eval (hKnownSym Z k) c = h k := fun k ↦ by
    rw [eval_hKnownSym Z hZ0 a κ k, hh k]
  have hz := thirdJetMonom_eq_zero hc (rSymOfZ Z) (hKnownSym Z) c hr hh_eval face p q s
  rw [eq_of_pbeq hcheck, eval_bottomObstructionPoly] at hz
  have hpow : ∀ {x : K} {e : ℕ}, (e ≠ 0 → x ≠ 0) → x ^ e ≠ 0 := by
    intro x e hne
    cases e with
    | zero => simp
    | succ n => exact pow_ne_zero _ (hne (Nat.succ_ne_zero n))
  have hcoeffK : (coeff : K) ≠ 0 := Int.cast_ne_zero.mpr hcoeff
  have hka : κ * a 0 = 0 := by
    cases plusAxis with
    | none =>
      have hp : (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcoeffK (hpow he0)) (hpow he1))
          (hpow he2)) (hpow he3)
      have hz' : ((coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3) * (κ * a 0) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left hp
    | some j =>
      have hp : (coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * (r j + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcoeffK (hpow he0))
          (hpow he1)) (hpow he2)) (hpow he3)) (hplus j rfl)
      have hz' : ((coeff : K) * r 0 ^ e0 * r 1 ^ e1 * r 2 ^ e2 * r 3 ^ e3 * (r j + 1)) * (κ * a 0) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left hp
  rcases mul_eq_zero.mp hka with hκ0 | ha0
  · -- κ = 0: Q = L * (1 + A) contradicts `Irreducible ∧ FullSupport`
    obtain ⟨i0, hi0⟩ := hZnonempty
    have hzero : ∃ i : Fin 4, r i = 0 := ⟨i0, hZ0 i0 hi0⟩
    have ha_grad : ∀ v : Fin 16, segreGrad r v ≠ 0 → a v = 0 := by
      intro v hgv
      cases hvs : inS Z v with
      | true => exact ha v hvs
      | false => exact absurd (segreGrad_eq_zero_of_not_inS Z hZ0 hvs) hgv
    have hh_fac : ∀ k : Fin 120,
        h k = a (pairOf k).1 * segreGrad r (pairOf k).2 +
              a (pairOf k).2 * segreGrad r (pairOf k).1 := by
      intro k
      rw [hh k]
      unfold hKnown
      dsimp only
      rw [hκ0]
      simp only [zero_mul, ite_self, add_zero]
      cases hu : inS Z (pairOf k).1 with
      | false =>
        cases hv : inS Z (pairOf k).2 with
        | false => simp
        | true => simp [ha _ hv]
      | true =>
        cases hv : inS Z (pairOf k).2 with
        | false => simp [ha _ hu]
        | true => simp [ha _ hu, ha _ hv]
    exact not_irreducible_and_fullSupport_of_factor hzero a ha_grad hh_fac ⟨hirr, hsupp⟩
  · -- a 0 = 0: vertex 0 does not appear in Q, contradicting `FullSupport`
    have h0out : inS Z 0 = false := inS_zero_eq_false Z hZnonempty
    have hg0 : segreGrad r 0 = 0 := segreGrad_eq_zero_of_not_inS Z hZ0 h0out
    have hh0 : ∀ k : Fin 120, (pairOf k).1 = 0 → h k = 0 := by
      intro k hk
      rw [hh k]
      unfold hKnown
      dsimp only
      rw [hk, h0out, ha0, hg0]
      simp
    exact not_fullSupport_of_zero_bottom hg0 hh0 hsupp

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
