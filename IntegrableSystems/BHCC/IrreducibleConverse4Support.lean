module

public import IntegrableSystems.BHCC.IrreducibleConverse4
public import IntegrableSystems.Classification.CubeTypeN2Flatten
public import IntegrableSystems.Classification.CubeTypeN2Residual

/-!
# The irreducible converse for every support

`BHCC/IrreducibleConverse4` proves `Consistent5 → GenericAgree4` for an irreducible multiaffine
`P` only when the four weight-three vertices `w3 k` are variables of `P`. This file removes
that hypothesis. The key statement uses no consistency: an irreducible multiaffine `P` that
depends on the top has `regPoly4 (polyFn P) ≠ 0`.

* `exists_private_lower_input4`: for every support `S`, a private initial input of one read
  lower solve (combinatorics of the 5-cube; a descent along a false interval);
* `solve4_update_injOn_of_solveDet4`: with a nonzero solve determinant, the solve is injective
  along the line through `u` on the regular set;
* `exists_topCoeff`, `exists_slope4_ne_zero_of_top_mem_vars`: the top coefficient of a
  multiaffine polynomial;
* `lowerDetPoly`, `upperPullPoly`, `readSet`: the polynomials of the density induction;
* `exists_lowerRegular_upper_eval_ne_zero_of_irreducible`: density of regular upper faces for
  test polynomials supported on `vars P` (strong induction on the number of read solves);
* `upperA4_ne_zero_of_irreducible_top`, `regPoly4_ne_zero_of_irreducible_top`;
* `consistent5_iff_genericAgree4_of_irreducible`: over an infinite field,
  `Consistent5 (polyFn P) ↔ GenericAgree4 (polyFn P)` for every irreducible multiaffine `P`.

Scope: a bridge for irreducible multiaffine `P` over an infinite field; not a BHCC result.
Reducible `P` are excluded (`counterQ` is `Consistent5` but not `GenericAgree4`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- The polynomial ring of the 26 initial values of the 5-cube. -/
local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-! ## A private input for every support -/

/-- The vertex of the private-input descent: false exactly on `[j-r-1, j]` if `i < j`, and on
`[j, j+r+1]` otherwise. -/
private def chainV (i j : Fin 5) (r : ℕ) : Cube.Vertex 5 := fun k ↦
  if i < j then !(decide (k.val ≤ j.val ∧ j.val ≤ k.val + r + 1))
  else !(decide (j.val ≤ k.val ∧ k.val ≤ j.val + r + 1))

/-- The length of the descent from `j` to `i`. -/
private def chainLen (i j : Fin 5) : ℕ := if i < j then j.val - i.val - 1 else i.val - j.val - 1

private theorem chainLen_lt (i j : Fin 5) : chainLen i j < 4 := by
  revert i j; decide

private theorem chain_weight : ∀ (i j : Fin 5) (r : Fin 4), i ≠ j → r.val ≤ chainLen i j →
    Cube.weight (chainV i j r.val) < 4 := by
  decide

private theorem chain_j : ∀ (i j : Fin 5) (r : Fin 4), chainV i j r.val j = false := by
  decide

private theorem chain_zero : ∀ (i j : Fin 5), i ≠ j →
    Fin.removeNth j (chainV i j 0) = upperPos i j := by
  decide

private theorem chain_step : ∀ (i j : Fin 5) (r : Fin 4), i ≠ j → r.val < chainLen i j →
    chainV i j r.val i = true ∧
      Fin.removeNth i (chainV i j r.val) = Fin.removeNth j (chainV i j (r.val + 1)) := by
  decide

private theorem chain_end : ∀ (i j : Fin 5), i ≠ j → chainV i j (chainLen i j) i = false := by
  decide

private theorem chain_false : ∀ (i j : Fin 5) (r : Fin 4) (k : Fin 5), i ≠ j →
    r.val ≤ chainLen i j → chainV i j r.val k = false →
      (if i < j then i ≤ k ∧ k ≤ j else j ≤ k ∧ k ≤ i) := by
  decide

/-- The descent: along a chain whose consecutive upper and lower positions match, some step
is in `S` and leaves the upper face. -/
private theorem descent {S : Finset (Cube.Vertex 4)} {i j : Fin 5} {m : ℕ}
    {x : ℕ → Cube.Vertex 5}
    (hstep : ∀ r < m, x r i = true ∧ Fin.removeNth i (x r) = Fin.removeNth j (x (r + 1)))
    (hend : x m i = false) (h0 : Fin.removeNth j (x 0) ∈ S) :
    ∃ r ≤ m, Fin.removeNth j (x r) ∈ S ∧ (x r i = false ∨ Fin.removeNth i (x r) ∉ S) := by
  by_contra hno
  push Not at hno
  have hall : ∀ r ≤ m, Fin.removeNth j (x r) ∈ S := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      have hS := ih (by omega)
      rw [← (hstep r (by omega)).2]
      exact (hno r (by omega) hS).2
  exact (hno m le_rfl (hall m le_rfl)).1 hend

/-- **Private lower input.** For a support `S`, a direction `i` and a nonempty set `T ∌ i` of
lower faces whose upper positions lie in `S`, some `j ∈ T` has an initial input `x` of lower
face `j` at a position in `S`, which is not an input of upper face `i` at a position in `S`
and lies in no other lower face of `T`. Project-local combinatorics of the 5-cube. -/
theorem exists_private_lower_input4 (S : Finset (Cube.Vertex 4)) (i : Fin 5) {T : Finset (Fin 5)}
    (hT : T.Nonempty) (hi : i ∉ T) (hread : ∀ j ∈ T, upperPos i j ∈ S) :
    ∃ j ∈ T, ∃ x : Cube.InitialVertex 4, x.val j = false ∧ Fin.removeNth j x.val ∈ S ∧
      (x.val i = false ∨ Fin.removeNth i x.val ∉ S) ∧ ∀ k ∈ T, k ≠ j → x.val k = true := by
  obtain ⟨j, hjT, hj⟩ : ∃ j ∈ T, ∀ k ∈ T, k ≠ j →
      ¬ (if i < j then i ≤ k ∧ k ≤ j else j ≤ k ∧ k ≤ i) := by
    by_cases hup : ∃ k ∈ T, i < k
    · obtain ⟨j, hj, hjmin⟩ := (T.filter (i < ·)).exists_min_image id
        (by obtain ⟨k, hk, hik⟩ := hup; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hik⟩⟩)
      rw [Finset.mem_filter] at hj
      refine ⟨j, hj.1, fun k hk hkj hc ↦ ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hj.2)] at hc
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      have hik : i < k := lt_of_le_of_ne hc.1 (Ne.symm hki)
      have := hjmin k (Finset.mem_filter.mpr ⟨hk, hik⟩)
      exact hkj (le_antisymm hc.2 this)
    · push Not at hup
      obtain ⟨j, hj, hjmax⟩ := T.exists_max_image id hT
      have hji : ¬ i < j := not_lt.mpr (hup j hj)
      refine ⟨j, hj, fun k hk hkj hc ↦ ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hji)] at hc
      exact hkj (le_antisymm (hjmax k hk) hc.1)
  have hij : i ≠ j := fun h ↦ hi (h ▸ hjT)
  obtain ⟨r, hr, hS, hpriv⟩ := descent (S := S) (x := chainV i j) (m := chainLen i j)
    (fun r hr ↦ chain_step i j ⟨r, by have := chainLen_lt i j; omega⟩ hij hr)
    (chain_end i j hij) (by rw [chain_zero i j hij]; exact hread j hjT)
  have hr4 : r < 4 := lt_of_le_of_lt hr (chainLen_lt i j)
  refine ⟨j, hjT, ⟨chainV i j r, chain_weight i j ⟨r, hr4⟩ hij hr⟩, chain_j i j ⟨r, hr4⟩, hS,
    hpriv, fun k hk hkj ↦ ?_⟩
  by_contra hc
  rw [Bool.not_eq_true] at hc
  exact hj k hk hkj (chain_false i j ⟨r, hr4⟩ k hij hr hc)

/-! ## Lines through a private input -/

variable {Q : (Cube.Vertex 4 → K) → K}

omit [Field K] in
private theorem update_u_top' {u : Cube.Vertex 4} (hu : u ≠ top4V) (f : Cube.Vertex 4 → K)
    (z t : K) : update (update f u z) top4V t = update (update f top4V t) u z :=
  update_comm hu z t f

/-- Bilinear interpolation of `g(t, z) = Q (f[top := t, u := z])` (local copy). -/
private theorem solveF_bilin' (hQ : MultiAffine4 Q) {u : Cube.Vertex 4} (hu : u ≠ top4V)
    (f : Cube.Vertex 4 → K) (t z : K) :
    Q (update (update f top4V t) u z) =
      Q (update (update f top4V 0) u 0) +
        t * (Q (update (update f top4V 1) u 0) - Q (update (update f top4V 0) u 0)) +
        z * (Q (update (update f top4V 0) u 1) - Q (update (update f top4V 0) u 0)) +
        t * z * (Q (update (update f top4V 1) u 1) - Q (update (update f top4V 1) u 0) -
          Q (update (update f top4V 0) u 1) + Q (update (update f top4V 0) u 0)) := by
  have hz := hQ (update f top4V t) u z
  have ht (z' : K) := hQ (update f u z') top4V t
  simp only [update_u_top' hu] at hz ht
  rw [hz, ht 0, ht 1]
  ring

/-- **The solve is injective on a line**: with `solveDet4 Q u f ≠ 0`, `z ↦ solve4 Q (f[u := z])`
is injective where the slope is nonzero. Project-local (one-face Möbius injectivity). -/
theorem solve4_update_injOn_of_solveDet4 (hQ : MultiAffine4 Q) {u : Cube.Vertex 4}
    (hu : u ≠ top4V) {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q u f ≠ 0) :
    Set.InjOn (fun z ↦ solve4 Q (update f u z)) {z | slope4 Q (update f u z) ≠ 0} := by
  set a := Q (update (update f top4V 0) u 0) with ha
  set b := Q (update (update f top4V 1) u 0) with hb
  set c := Q (update (update f top4V 0) u 1) with hc
  set d := Q (update (update f top4V 1) u 1) with hd
  have hF := solveF_bilin' hQ hu f
  rw [← ha, ← hb, ← hc, ← hd] at hF
  have hΔ' : a * d - b * c ≠ 0 := hΔ
  have hslope (z : K) : slope4 Q (update f u z) = (b - a) + z * (d - b - c + a) := by
    rw [slope4, update_u_top' hu, update_u_top' hu, hF, hF]; ring
  have hsolve (z : K) : solve4 Q (update f u z) =
      -(a + z * (c - a)) / ((b - a) + z * (d - b - c + a)) := by
    rw [solve4, hslope, update_u_top' hu, hF]; congr 1; ring
  intro z hz z' hz' heq
  simp only [Set.mem_ofPred_eq] at hz hz'
  simp only at heq
  rw [hslope] at hz hz'
  rw [hsolve, hsolve, div_eq_div_iff hz hz'] at heq
  have h0 : (a * d - b * c) * (z - z') = 0 := by linear_combination heq
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hΔ'
  · exact sub_eq_zero.mp h

/-! ## The top coefficient -/

/-- **Top coefficient of a multiaffine polynomial**: `P = B + X_top A` with `A, B` free of the
top, `A` multiaffine with `vars A ⊆ vars P \ {top}`, the slope of `polyFn P` is evaluation of
`A`, and `A ≠ 0` when the top is a variable of `P`. Project-local (top split in the polynomial
ring on the sixteen vertices). -/
theorem exists_topCoeff {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) :
    ∃ A B : MvPolynomial (Cube.Vertex 4) K, top4V ∉ A.vars ∧ top4V ∉ B.vars ∧
      P = B + X top4V * A ∧ (∀ v, A.degreeOf v ≤ 1) ∧ A.vars ⊆ P.vars.erase top4V ∧
      (∀ f, slope4 (polyFn P) f = eval f A) ∧ (top4V ∈ P.vars → A ≠ 0) := by
  classical
  set B := aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) top4V 0) P with hB
  set A := aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) top4V 1) P - B
    with hA
  have hsplit : P = B + X top4V * A := (CubeType.affIn_of_degreeOf_le_one (hP top4V)).eq_coef
  have hsub (c : MvPolynomial (Cube.Vertex 4) K) (hc : c.vars = ∅) :
      (aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) top4V c) P).vars ⊆
        P.vars.erase top4V := by
    intro w hw
    have := CubeType.vars_aeval_update_subset top4V c P hw
    rw [hc, Finset.union_empty] at this
    exact this
  have hBv : B.vars ⊆ P.vars.erase top4V := hsub 0 (by simp)
  have hAv : A.vars ⊆ P.vars.erase top4V := fun w hw ↦
    (Finset.mem_union.mp (vars_sub_subset (p := _) (q := B) hw)).elim (fun h ↦ hsub 1 (by simp) h) (fun h ↦ hBv h)
  have htA : top4V ∉ A.vars := fun h ↦ Finset.notMem_erase _ _ (hAv h)
  have htB : top4V ∉ B.vars := fun h ↦ Finset.notMem_erase _ _ (hBv h)
  refine ⟨A, B, htA, htB, hsplit, fun v ↦ ?_, hAv, fun f ↦ ?_, fun htop hA0 ↦ ?_⟩
  · by_cases hv : v = top4V
    · subst hv
      have : A.degreeOf top4V = 0 := by
        by_contra h; exact htA (mem_vars_iff_degreeOf_ne_zero.mpr h)
      omega
    · have hAf := CubeType.affIn_of_degreeOf_le_one (hP v)
      exact ((hAf.aeval_update hv (by simp)).sub (hAf.aeval_update hv (by simp))).degreeOf_le_one
  · rw [slope4, polyFn, polyFn, hA, hB, map_sub, CubeType.eval_aeval_update,
      CubeType.eval_aeval_update, map_one, map_zero]
  · rw [hA0, mul_zero, add_zero] at hsplit
    rw [hsplit] at htop
    exact htB htop

/-- Over an infinite field, a multiaffine `P` with the top among its variables has a nonzero
slope. Project-local. -/
theorem exists_slope4_ne_zero_of_top_mem_vars [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (htop : top4V ∈ P.vars) :
    ∃ f, slope4 (polyFn P) f ≠ 0 := by
  obtain ⟨A, -, -, -, -, -, -, hslope, hA⟩ := exists_topCoeff hP
  obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr (hA htop)
  exact ⟨f, by rw [hslope]; exact hf⟩

/-! ## The lower determinant polynomial -/

private theorem eval_homog4_one' (hQ : MultiAffine4 Q) (p : Cube.InitialData 4 K)
    (V : Cube.Vertex 4 → 𝓡) : eval p (homog4 Q V 1) = Q (fun v ↦ eval p (V v)) := by
  rw [eval_homog4]
  simp only [Pi.one_apply, map_one]
  exact homog4_one hQ _

private theorem eval_lowerUVec (p : Cube.InitialData 4 K) (j : Fin 5) (u : Cube.Vertex 4)
    (t z : 𝓡) :
    (fun v ↦ eval p (update (update (lowerVec4 0 j) top4V t) u z v)) =
      update (update (lower4 p j) top4V (eval p t)) u (eval p z) := by
  show (MvPolynomial.eval p) ∘ _ = _
  rw [comp_update, comp_update]
  have := eval_lowerVec4 p 0 j
  rw [map_zero] at this
  change (MvPolynomial.eval p) ∘ lowerVec4 0 j = _ at this
  rw [this, update_idem]

variable (Q) in
/-- The solve determinant of lower face `j` at the position `u`, as a polynomial in the 26
initial values. Project-local (the line-injectivity witness of the density induction). -/
noncomputable def lowerDetPoly (j : Fin 5) (u : Cube.Vertex 4) : 𝓡 :=
  homog4 Q (update (update (lowerVec4 0 j) top4V 0) u 0) 1 *
      homog4 Q (update (update (lowerVec4 0 j) top4V 1) u 1) 1 -
    homog4 Q (update (update (lowerVec4 0 j) top4V 1) u 0) 1 *
      homog4 Q (update (update (lowerVec4 0 j) top4V 0) u 1) 1

/-- Evaluation of the lower determinant polynomial. Project-local. -/
theorem eval_lowerDetPoly (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) (j : Fin 5)
    (u : Cube.Vertex 4) : eval a (lowerDetPoly Q j u) = solveDet4 Q u (lower4 a j) := by
  simp only [lowerDetPoly, map_sub, map_mul, eval_homog4_one' hQ, eval_lowerUVec, map_zero,
    map_one, solveDet4]

/-- A nonzero solve determinant at `u` makes every lower determinant polynomial at `u`
nonzero. Project-local. -/
theorem lowerDetPoly_ne_zero (hQ : MultiAffine4 Q) {u : Cube.Vertex 4} {f : Cube.Vertex 4 → K}
    (hΔ : solveDet4 Q u f ≠ 0) (j : Fin 5) : lowerDetPoly Q j u ≠ 0 := by
  intro h0
  have := eval_lowerDetPoly hQ (fun w ↦ f (Fin.removeNth j w.val)) j u
  rw [h0, map_zero, ← solveDet4_update_top Q _ _ 0, lower4_removeNth,
    solveDet4_update_top] at this
  exact hΔ this.symm

/-! ## The pulled-back upper face -/

private theorem eval_congr_vars {σ : Type*} {F : MvPolynomial σ K} {x y : σ → K}
    (h : ∀ v ∈ F.vars, x v = y v) : eval x F = eval y F := by
  refine MvPolynomial.eval₂_congr (p := F) (f := RingHom.id K) _ _ fun {i} {c} hi hc ↦ ?_
  exact h i ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

/-- A weight-four vertex of upper face `i` is the upper position of a lower top. -/
private theorem upper_weight_four : ∀ (i : Fin 5) (v : Cube.Vertex 4),
    Cube.weight (Fin.insertNth i true v) = 4 →
      missCoord (Fin.insertNth i true v) ≠ i ∧ v = upperPos i (missCoord (Fin.insertNth i true v)) := by
  decide

/-- The read set of `F` through upper face `i`: the lower solves whose upper positions are
variables of `F`. Project-local (the induction measure of the density lemma). -/
noncomputable def readSet (i : Fin 5) (F : MvPolynomial (Cube.Vertex 4) K) : Finset (Fin 5) :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ upperPos i j ∈ F.vars

/-- Membership in the read set. Project-local. -/
theorem mem_readSet {i j : Fin 5} {F : MvPolynomial (Cube.Vertex 4) K} :
    j ∈ readSet i F ↔ j ≠ i ∧ upperPos i j ∈ F.vars := by
  simp [readSet]

/-- Upper face `i` pulled back to the initial values: `X_v ↦ X_{insertNth i true v}` when that
vertex is initial, `X_v ↦ 0` otherwise. Project-local (base case of the density lemma). -/
noncomputable def upperPullPoly (F : MvPolynomial (Cube.Vertex 4) K) (i : Fin 5) : 𝓡 :=
  aeval (fun v : Cube.Vertex 4 ↦
    if h : Cube.weight (Fin.insertNth i true v) < 4 then (X ⟨_, h⟩ : 𝓡) else 0) F

private theorem pull_weight_lt {F : MvPolynomial (Cube.Vertex 4) K} {i : Fin 5}
    (htop : top4V ∉ F.vars) (hT : readSet i F = ∅) {w : Cube.Vertex 4} (hw : w ∈ F.vars) :
    Cube.weight (Fin.insertNth i true w) < 4 := by
  rcases weight_cases (Fin.insertNth i true w) with h3 | h4 | h5
  · exact h3
  · obtain ⟨hm, hw'⟩ := upper_weight_four i w h4
    have : missCoord (Fin.insertNth i true w) ∈ readSet i F :=
      mem_readSet.mpr ⟨hm, hw' ▸ hw⟩
    rw [hT] at this
    exact absurd this (Finset.notMem_empty _)
  · exact absurd (((insertNth_eq_top5_iff i true w).1 h5).2 ▸ hw) htop

/-- Evaluation of the pulled-back upper face, for `F` reading neither the top nor a lower
solve. Project-local. -/
theorem eval_upperPullPoly (a : Cube.InitialData 4 K) (i : Fin 5)
    {F : MvPolynomial (Cube.Vertex 4) K} (htop : top4V ∉ F.vars) (hT : readSet i F = ∅) :
    eval a (upperPullPoly F i) = eval (upper4 Q a i) F := by
  rw [upperPullPoly, CubeType.eval_aeval_eq]
  refine eval_congr_vars fun w hw ↦ ?_
  have h3 := pull_weight_lt htop hT hw
  simp [upper4, ext1, h3]

/-- The pulled-back upper face of a nonzero `F` reading neither the top nor a lower solve is
nonzero. Project-local. -/
theorem upperPullPoly_ne_zero [Infinite K] {F : MvPolynomial (Cube.Vertex 4) K} {i : Fin 5}
    (hF0 : F ≠ 0) (htop : top4V ∉ F.vars) (hT : readSet i F = ∅) : upperPullPoly F i ≠ 0 := by
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF0
  intro h0
  have := congrArg (MvPolynomial.eval (fun w : Cube.InitialVertex 4 ↦ g (Fin.removeNth i w.val))) h0
  rw [map_zero, upperPullPoly, CubeType.eval_aeval_eq] at this
  apply hg
  rw [← this]
  refine eval_congr_vars fun w hw ↦ ?_
  have h3 := pull_weight_lt htop hT hw
  simp [h3, Fin.removeNth_insertNth]

/-! ## Density of regular upper faces -/

/-- Split of a multiaffine polynomial at one variable. -/
private theorem exists_split_var {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K}
    (hF : ∀ w, F.degreeOf w ≤ 1) (v : σ) :
    ∃ F₀ F₁ : MvPolynomial σ K, F = F₀ + X v * F₁ ∧ (∀ w, F₀.degreeOf w ≤ 1) ∧
      (∀ w, F₁.degreeOf w ≤ 1) ∧ F₀.vars ⊆ F.vars.erase v ∧ F₁.vars ⊆ F.vars.erase v := by
  set F₀ := aeval (update (X : σ → MvPolynomial σ K) v 0) F with h₀
  set F₁ := aeval (update (X : σ → MvPolynomial σ K) v 1) F - F₀ with h₁
  have hsplit : F = F₀ + X v * F₁ := (CubeType.affIn_of_degreeOf_le_one (hF v)).eq_coef
  have hsub (c : MvPolynomial σ K) (hc : c.vars = ∅) :
      (aeval (update (X : σ → MvPolynomial σ K) v c) F).vars ⊆ F.vars.erase v := by
    intro w hw
    have := CubeType.vars_aeval_update_subset v c F hw
    rw [hc, Finset.union_empty] at this
    exact this
  have hv₀ : F₀.vars ⊆ F.vars.erase v := hsub 0 (by simp)
  have hv₁ : F₁.vars ⊆ F.vars.erase v := fun w hw ↦
    (Finset.mem_union.mp (vars_sub_subset (p := _) (q := F₀) hw)).elim
      (fun h ↦ hsub 1 (by simp) h) (fun h ↦ hv₀ h)
  have hdeg (G : MvPolynomial σ K) (hG : G.vars ⊆ F.vars.erase v)
      (hGa : ∀ w, w ≠ v → CubeType.AffIn w G) (w : σ) : G.degreeOf w ≤ 1 := by
    by_cases hw : w = v
    · subst hw
      have : G.degreeOf w = 0 := by
        by_contra h
        exact Finset.notMem_erase _ _ (hG (mem_vars_iff_degreeOf_ne_zero.mpr h))
      omega
    · exact (hGa w hw).degreeOf_le_one
  refine ⟨F₀, F₁, hsplit, hdeg F₀ hv₀ fun w hw ↦ ?_, hdeg F₁ hv₁ fun w hw ↦ ?_, hv₀, hv₁⟩
  · exact (CubeType.affIn_of_degreeOf_le_one (hF w)).aeval_update hw (by simp)
  · have hAf := CubeType.affIn_of_degreeOf_le_one (hF w)
    exact (hAf.aeval_update hw (by simp)).sub (hAf.aeval_update hw (by simp))

/-- **Density of regular upper faces.** Over an infinite field, let `P` be multiaffine and
irreducible with the top among its variables, `F ≠ 0` multiaffine with
`vars F ⊆ vars P \ {top}`, `H ≠ 0` and `i : Fin 5`. Then some initial datum has `H ≠ 0`, all
five lower slopes nonzero, and `F ≠ 0` on upper face `i`. Project-local (strong induction on
the number of lower solves read by `F`). -/
theorem exists_lowerRegular_upper_eval_ne_zero_of_irreducible [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P)
    (htop : top4V ∈ P.vars) (i : Fin 5) (F : MvPolynomial (Cube.Vertex 4) K) (H : 𝓡)
    (hF : ∀ v, F.degreeOf v ≤ 1) (hF0 : F ≠ 0) (hFv : F.vars ⊆ P.vars.erase top4V)
    (hH : H ≠ 0) :
    ∃ a : Cube.InitialData 4 K, eval a H ≠ 0 ∧ (∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0) ∧
      eval (upper4 (polyFn P) a i) F ≠ 0 := by
  classical
  have hQ := multiAffine4_polyFn hP
  obtain ⟨g, hg⟩ := exists_slope4_ne_zero_of_top_mem_vars hP htop
  set L : 𝓡 := ∏ j, lowerA4 (polyFn P) j with hL
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ lowerA4_ne_zero_of_slope4 hQ hg j
  have hevL (a : Cube.InitialData 4 K) :
      eval a L ≠ 0 ↔ ∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0 := by
    rw [hL, map_prod, Finset.prod_ne_zero_iff]
    simp [eval_lowerA4 hQ]
  suffices hmain : ∀ n, ∀ (F : MvPolynomial (Cube.Vertex 4) K) (H : 𝓡), (readSet i F).card = n →
      (∀ v, F.degreeOf v ≤ 1) → F ≠ 0 → F.vars ⊆ P.vars.erase top4V → H ≠ 0 →
      ∃ a : Cube.InitialData 4 K, eval a H ≠ 0 ∧ (∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0) ∧
        eval (upper4 (polyFn P) a i) F ≠ 0 from hmain _ F H rfl hF hF0 hFv hH
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F H hn hF hF0 hFv hH
  have htF : top4V ∉ F.vars := fun h ↦ Finset.notMem_erase _ _ (hFv h)
  by_cases hT : readSet i F = ∅
  · have hW : H * L * upperPullPoly F i ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH hL0) (upperPullPoly_ne_zero hF0 htF hT)
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW
    rw [map_mul, map_mul] at ha
    refine ⟨a, left_ne_zero_of_mul (left_ne_zero_of_mul ha),
      (hevL a).mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha)), ?_⟩
    rw [← eval_upperPullPoly a i htF hT]
    exact right_ne_zero_of_mul ha
  -- the step
  have hTne : (readSet i F).Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
  have hiT : i ∉ readSet i F := fun h ↦ (mem_readSet.mp h).1 rfl
  have hread : ∀ j ∈ readSet i F, upperPos i j ∈ P.vars := fun j hj ↦
    Finset.mem_of_mem_erase (hFv (mem_readSet.mp hj).2)
  obtain ⟨j, hjT, x, hxj, huS, hpriv, hother⟩ :=
    exists_private_lower_input4 P.vars i hTne hiT hread
  have hvF : upperPos i j ∈ F.vars := (mem_readSet.mp hjT).2
  have hji : j ≠ i := (mem_readSet.mp hjT).1
  set u := Fin.removeNth j x.val with hudef
  have hu : u ≠ top4V := removeNth_ne_top x j hxj
  set v := upperPos i j with hvdef
  obtain ⟨F₀, F₁, hsplit, -, hF₁, hv₀, hv₁⟩ := exists_split_var hF v
  have hF₁0 : F₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hsplit
    rw [hsplit] at hvF
    exact Finset.notMem_erase _ _ (hv₀ hvF)
  have hsubT : readSet i F₁ ⊆ (readSet i F).erase j := by
    intro k hk
    obtain ⟨hki, hkF⟩ := mem_readSet.mp hk
    have hk' := hv₁ hkF
    refine Finset.mem_erase.mpr ⟨fun hkj ↦ ?_, mem_readSet.mpr ⟨hki, Finset.mem_of_mem_erase hk'⟩⟩
    subst hkj
    exact Finset.notMem_erase _ _ hk'
  have hlt : (readSet i F₁).card < n := by
    rw [← hn]
    exact lt_of_le_of_lt (Finset.card_le_card hsubT) (Finset.card_erase_lt_of_mem hjT)
  obtain ⟨f, hf⟩ := exists_solveDet4_ne_zero_of_irreducible hP hirr htop hu huS
  have hD := lowerDetPoly_ne_zero hQ hf j
  obtain ⟨a, haHD, hlow, hc⟩ := ih _ hlt F₁ (H * lowerDetPoly (polyFn P) j u) rfl hF₁ hF₁0
    (fun w hw ↦ hFv (Finset.mem_of_mem_erase (hv₁ hw))) (mul_ne_zero hH hD)
  rw [map_mul] at haHD
  have hΔ : solveDet4 (polyFn P) u (lower4 a j) ≠ 0 := by
    rw [← eval_lowerDetPoly hQ]; exact right_ne_zero_of_mul haHD
  have haG : eval a (H * L) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul haHD) ((hevL a).mpr hlow)
  have hfin := CubeType.eval_update_zeros_finite_gen haG x
  have hinf : {s : K | eval (update a x s) (H * L) = 0}ᶜ.Infinite := hfin.infinite_compl
  -- reading of the upper face along the line
  have hup_eq : ∀ s, ∀ w ∈ F.vars, w ≠ v →
      upper4 (polyFn P) (update a x s) i w = upper4 (polyFn P) a i w := by
    intro s w hw hwv
    have hwtop : w ≠ top4V := fun h ↦ htF (h ▸ hw)
    rcases weight_cases (Fin.insertNth i true w) with h3 | h4 | h5
    · simp only [upper4, ext1, h3, dite_true]
      refine update_of_ne (fun he ↦ ?_) _ _
      have hxv : x.val = Fin.insertNth i true w := (congrArg Subtype.val he).symm
      rcases hpriv with hpi | hpi
      · rw [hxv, Fin.insertNth_apply_same] at hpi
        exact Bool.noConfusion hpi
      · rw [hxv, Fin.removeNth_insertNth] at hpi
        exact hpi (Finset.mem_of_mem_erase (hFv hw))
    · obtain ⟨hm, hw'⟩ := upper_weight_four i w h4
      have hmT : missCoord (Fin.insertNth i true w) ∈ readSet i F :=
        mem_readSet.mpr ⟨hm, hw' ▸ hw⟩
      have hmj : missCoord (Fin.insertNth i true w) ≠ j := by
        intro h
        apply hwv
        rw [hw', h]
      have hxm := hother _ hmT hmj
      simp only [upper4, ext1, h4, lt_irrefl, dite_false, ite_true, lowerVal4,
        lower4_update_of_true a x s hxm]
    · exact absurd ((insertNth_eq_top5_iff i true w).1 h5).2 hwtop
  have hval : ∀ s, upper4 (polyFn P) (update a x s) i v =
      solve4 (polyFn P) (update (lower4 a j) u s) := by
    intro s
    rw [upper4, hvdef, insertNth_upperPos hji, ext1_lowerTop, lowerVal4,
      lower4_update_of_false a x s hxj]
  set b := eval (upper4 (polyFn P) a i) F₀ with hb
  set c := eval (upper4 (polyFn P) a i) F₁ with hcdef
  have heval : ∀ s, eval (upper4 (polyFn P) (update a x s) i) F =
      b + solve4 (polyFn P) (update (lower4 a j) u s) * c := by
    intro s
    have e₀ : eval (upper4 (polyFn P) (update a x s) i) F₀ = b := eval_congr_vars fun w hw ↦
      hup_eq s w (Finset.mem_of_mem_erase (hv₀ hw)) (Finset.ne_of_mem_erase (hv₀ hw))
    have e₁ : eval (upper4 (polyFn P) (update a x s) i) F₁ = c := eval_congr_vars fun w hw ↦
      hup_eq s w (Finset.mem_of_mem_erase (hv₁ hw)) (Finset.ne_of_mem_erase (hv₁ hw))
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, eval_X, e₀, e₁, hval]
  have hgood : ∀ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      eval (update a x s) H ≠ 0 ∧ ∀ k, slope4 (polyFn P) (lower4 (update a x s) k) ≠ 0 := by
    intro s hs
    have hs' : eval (update a x s) (H * L) ≠ 0 := hs
    rw [map_mul] at hs'
    exact ⟨left_ne_zero_of_mul hs', (hevL _).mp (right_ne_zero_of_mul hs')⟩
  have hslope_j : ∀ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      slope4 (polyFn P) (update (lower4 a j) u s) ≠ 0 := by
    intro s hs
    have := (hgood s hs).2 j
    rwa [lower4_update_of_false a x s hxj] at this
  obtain ⟨s₁, hs₁⟩ := hinf.nonempty
  obtain ⟨s₂, hs₂, hs₂₁⟩ := (hinf.sdiff (Set.finite_singleton s₁)).nonempty
  have hs₂₁' : s₂ ≠ s₁ := hs₂₁
  have hpick : ∃ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      b + solve4 (polyFn P) (update (lower4 a j) u s) * c ≠ 0 := by
    by_contra hall
    push Not at hall
    have e : solve4 (polyFn P) (update (lower4 a j) u s₂) =
        solve4 (polyFn P) (update (lower4 a j) u s₁) := by
      have h := (hall s₂ hs₂).trans (hall s₁ hs₁).symm
      exact mul_right_cancel₀ hc (add_left_cancel h)
    exact hs₂₁' (solve4_update_injOn_of_solveDet4 hQ hu hΔ (hslope_j s₂ hs₂)
      (hslope_j s₁ hs₁) e)
  obtain ⟨s, hs, hne⟩ := hpick
  exact ⟨update a x s, (hgood s hs).1, (hgood s hs).2, by rw [heval]; exact hne⟩

/-! ## Consequences -/

/-- **Upper factors for irreducible `P` with active top**: over an infinite field, every upper
slope polynomial of `polyFn P` is nonzero. Scope: a bridge, no consistency used; not a BHCC
result. -/
theorem upperA4_ne_zero_of_irreducible_top [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P) (htop : top4V ∈ P.vars) (i : Fin 5) :
    upperA4 (polyFn P) i ≠ 0 := by
  have hQ := multiAffine4_polyFn hP
  obtain ⟨A, -, -, -, -, hA, hAv, hslope, hA0⟩ := exists_topCoeff hP
  obtain ⟨a, -, hlow, hup⟩ := exists_lowerRegular_upper_eval_ne_zero_of_irreducible hP hirr htop
    i A 1 hA (hA0 htop) hAv one_ne_zero
  intro h0
  have := eval_upperA4 hQ a hlow i
  rw [h0, map_zero, hslope] at this
  exact mul_ne_zero (upperScale4_ne_zero hQ a hlow i) hup this.symm

/-- **`G₄ ≠ 0` for irreducible `P` with active top**: over an infinite field,
`regPoly4 (polyFn P) ≠ 0`. Scope: a bridge, no consistency used; not a BHCC result. -/
theorem regPoly4_ne_zero_of_irreducible_top [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P) (htop : top4V ∈ P.vars) :
    regPoly4 (polyFn P) ≠ 0 := by
  have hQ := multiAffine4_polyFn hP
  obtain ⟨g, hg⟩ := exists_slope4_ne_zero_of_top_mem_vars hP htop
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ lowerA4_ne_zero_of_slope4 hQ hg j)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ upperA4_ne_zero_of_irreducible_top hP hirr htop i)

/-- Consistency forces the top among the variables. -/
private theorem top_mem_vars_of_consistent5 {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) : top4V ∈ P.vars := by
  classical
  by_contra htop
  obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5 (multiAffine4_polyFn hP) hc
  apply hf
  rw [slope4, polyFn, polyFn, CubeType.eval_update_of_notMem_vars htop,
    CubeType.eval_update_of_notMem_vars htop, sub_self]

/-- **The irreducible converse, any support**: over an infinite field, for multiaffine
irreducible `P`, `Consistent5 (polyFn P)` implies `GenericAgree4 (polyFn P)`. No hypothesis on
the weight-three vertices. Scope: a bridge theorem, not a BHCC result; reducible `P` excluded
(`counterQ`). -/
theorem genericAgree4_of_consistent5_of_irreducible_any_support [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P)
    (hc : Consistent5 (polyFn P)) : GenericAgree4 (polyFn P) :=
  genericAgree4_of_consistent5_of_regPoly4_ne_zero (multiAffine4_polyFn hP) hc
    (regPoly4_ne_zero_of_irreducible_top hP hirr (top_mem_vars_of_consistent5 hP hc))

/-- **`Consistent5 ↔ GenericAgree4` for irreducible multiaffine `P`** over an infinite field.
Scope: a bridge theorem, not a BHCC result; reducible `P` excluded (`counterQ`). -/
theorem consistent5_iff_genericAgree4_of_irreducible [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P) :
    Consistent5 (polyFn P) ↔ GenericAgree4 (polyFn P) :=
  ⟨genericAgree4_of_consistent5_of_irreducible_any_support hP hirr,
    consistent5_of_genericAgree4 (multiAffine4_polyFn hP)⟩

/-- **Exclusion transfer**: over an infinite field, an irreducible multiaffine `P` with
`¬ GenericAgree4 (polyFn P)` is not `Consistent5`. Scope: a bridge, not a BHCC result. -/
theorem not_consistent5_of_irreducible_of_not_genericAgree4 [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P)
    (hng : ¬ GenericAgree4 (polyFn P)) : ¬ Consistent5 (polyFn P) :=
  fun hc ↦ hng ((consistent5_iff_genericAgree4_of_irreducible hP hirr).mp hc)

end IntegrableSystems.BHCC
