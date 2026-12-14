/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PairAlgebra
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2Cascade
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorTransfer
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Hess

/-!
# The face-zero route to the `r ≥ 2` DPV ratio lemma

The covering-dominance route `false_of_pairDom` needs the pair `(0, 1)`, so face `0` must be
dominant. This file formalizes the complementary route LO-6 of
`scripts/cas/o1-r2-dpv-c5/results/LEAN-OBJECTIVES.md`, which uses only pairs covering the
directions `{1, 2, 3}` (for example pairs among faces `1..4`) together with a hypothesis about
face `0`.

## Partial covering (LO-5 replacement)

`facePairs_substOn_dirSub`: if the face-pair identities hold for pairs covering every direction
`p` of a finite set `P ⊆ Fin 4`, then `H * σ_P L = σ_P H * L`, where `σ_P` substitutes the
constant `w v` at every vertex `v` with `v p = false` for some `p ∈ P`.

For `P = {1, 2, 3}` the unsubstituted vertices are `top4V` and `l0V := lagW3 0`
(`v = (false, true, true, true)`, the `l0` slot of LO-3). Killing the top variable, the identity
becomes `H * b(X_l0) = a(X_l0) * L` with `a b : K[Y]`, `b ≠ 0`
(`killTop_mul_aeval_l0_of_facePairs`).

## Monomial ratio lemma (LO-3)

`monomialRatio`: for `H`, `L` homogeneous, of degree at most one in `X_v`, `L ≠ 0`, and
`H * b(X_v) = a(X_v) * L` with `b ≠ 0`, one of `H = κ L`, `H = κ X_v L` (`κ ≠ 0`),
`X_v H = κ L` (`κ ≠ 0`) holds. The invariance refinement `false_of_X_mul_eq_of_invariant`
excludes the third case when `L` is invariant under a translation `g` with `g v ≠ 0`, and
`degreeOf_eq_zero_of_eq_C_mul_X` shows that in the second case `L` does not involve `X_v`.

## Face-zero incompatibility (LO-4)

The `l0` coordinate of face `j ≠ 0` is the 5-cube vertex `faceEmb 1 l0V` (missing coordinate `0`,
the value `Θ_0`), and the `l0` coordinate of face `0` is `faceEmb 0 l0V` (missing coordinate `1`,
`Θ_1`). `faceZero_eq_zero_of_eq_C_mul_X`: if `H = κ X_l0 L` with `κ ≠ 0` and the pole-path pair
identity holds, then at every good parameter with `Θ_0 ≠ Θ_1` and `L(F_j) ≠ 0`, `L(F_0) = 0`.
`faceZero_eq_zero_of_X_mul_eq_C_mul` is the same statement for `X_l0 H = κ L` and `H`.

## The second open-input route

`FaceZeroRigid R x` (an explicit open hypothesis) says that no nonzero homogeneous multiaffine
polynomial free of `X_top` and `X_l0` vanishes on face `0` in the sense of `VanishesOnFaceZero`.
`dpvR2RatioLemma_of_pairDom123_faceZero` and `false_of_pairDom123_faceZero`: covering dominance
for the directions `{1, 2, 3}` plus `FaceZeroRigid`, both at generic `x`, give `DpvR2RatioLemma`
and exclude DPV at `r ≥ 2`. This complements `false_of_pairDom` (which needs face `0` dominant)
and `false_of_dpvR2FiveFaceRankJoint`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Partial covering -/

/-- The vertices substituted by the directions in `P`: those `v` with `v p = false` for some
`p ∈ P`. -/
def dirSub (P : Finset (Fin 4)) (v : Vertex 4) : Bool := decide (∃ p ∈ P, v p = false)

theorem substOn_false (w : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K) :
    substOn (fun _ ↦ false) w Q = Q := by
  have h : (substOn (fun _ ↦ false) w : MvPolynomial (Vertex 4) K →ₐ[K] _) = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp [substOn]
  rw [h]; rfl

theorem dirSub_empty : dirSub (∅ : Finset (Fin 4)) = fun _ ↦ false := by
  funext v; simp [dirSub]

theorem dirSub_insert (p : Fin 4) (P : Finset (Fin 4)) :
    dirSub (insert p P) = fun v ↦ (!v p) || dirSub P v := by
  funext v
  simp only [dirSub, Finset.exists_mem_insert]
  cases v p <;> simp

/-- **Partial covering.** If `L ≠ 0`, `L(w) ≠ 0`, and every direction `p ∈ P` is covered by a
face pair `(i, j)` (`j = i.succAbove p` or `i = j.succAbove p`) satisfying the face-pair identity,
then `H * σ_P L = σ_P H * L`. -/
theorem facePairs_substOn_dirSub {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    {w : Vertex 4 → K} (hw : eval w L ≠ 0) (P : Finset (Fin 4))
    (hcov : ∀ p ∈ P, ∃ i j : Fin 5,
      FacePairId H L i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    H * substOn (dirSub P) w L = substOn (dirSub P) w H * L := by
  classical
  induction P using Finset.induction_on with
  | empty => rw [dirSub_empty, substOn_false, substOn_false]
  | insert p P _ ih =>
    rw [dirSub_insert]
    refine substOn_or_of hw ?_ (ih fun q hq ↦ hcov q (Finset.mem_insert_of_mem hq))
    obtain ⟨i, j, hij, hp | hp⟩ := hcov p (Finset.mem_insert_self p P)
    · subst hp; exact facePairId_substOn hL i p hij w
    · subst hp; exact facePairId_substOn hL j p hij.symm w

/-! ### The directions `{1, 2, 3}` and the `l0` slot -/

/-- The `l0` slot: `lagW3 0 = (false, true, true, true)`, the weight-3 vertex missing
coordinate `0`. -/
abbrev l0V : Vertex 4 := lagW3 0

theorem l0V_eq : l0V = ![false, true, true, true] := by decide

theorem l0V_ne_top : l0V ≠ top4V := by decide

/-- The substitution set of the directions `{1, 2, 3}`. -/
abbrev dirs123 (v : Vertex 4) : Bool := ((!v 1) || !v 2) || !v 3

theorem dirSub_123 : dirSub {1, 2, 3} = dirs123 := by
  funext v; revert v; decide

theorem dirs123_false_iff (v : Vertex 4) : dirs123 v = false ↔ v = top4V ∨ v = l0V := by
  revert v; decide

/-- The one-variable restriction: substitute `w` at the vertices of `dirs123`, `0` at the top
and `Y` at `l0V`. -/
def l0Line (w : Vertex 4 → K) : MvPolynomial (Vertex 4) K →ₐ[K] Polynomial K :=
  aeval fun v ↦ if dirs123 v then Polynomial.C (w v) else if v = top4V then 0 else Polynomial.X

/-- After killing the top variable, the `{1, 2, 3}`-substitution leaves a polynomial in the single
variable `X l0V`. -/
theorem killTop_substOn_dirs123 (w : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    killTop (substOn dirs123 w P) = Polynomial.aeval (X l0V) (l0Line w P) := by
  have h : (killTop : MvPolynomial (Vertex 4) K →ₐ[K] _).comp (substOn dirs123 w) =
      (Polynomial.aeval (X l0V : MvPolynomial (Vertex 4) K)).comp (l0Line w) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [AlgHom.comp_apply, substOn, l0Line, aeval_X]
    by_cases hv : dirs123 v = true
    · rw [ite_eq_left hv, ite_eq_left hv]
      simp [killTop]
    · have hvf : dirs123 v = false := by simpa using hv
      rw [ite_eq_right hv, ite_eq_right hv]
      rcases (dirs123_false_iff v).mp hvf with rfl | rfl
      · simp [killTop]
      · simp [killTop, l0V_ne_top]
  exact congrArg (fun φ ↦ φ P) h

/-- **Partial covering for the directions `{1, 2, 3}`.** Over an infinite field, if
`killTop L ≠ 0` and every direction `p ≠ 0` is covered by a face pair satisfying the face-pair
identity, then `killTop H * b(X_l0) = a(X_l0) * killTop L` for polynomials `a`, `b` in one
variable with `b ≠ 0`. -/
theorem killTop_mul_aeval_l0_of_facePairs [Infinite K] {H L : MvPolynomial (Vertex 4) K}
    (hL : killTop L ≠ 0)
    (hcov : ∀ p : Fin 4, p ≠ 0 → ∃ i j : Fin 5,
      FacePairId H L i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ a b : Polynomial K, b ≠ 0 ∧
      killTop H * Polynomial.aeval (X l0V) b = Polynomial.aeval (X l0V) a * killTop L := by
  classical
  have hL0 : L ≠ 0 := fun h ↦ hL (by rw [h, map_zero])
  obtain ⟨z, hz⟩ : ∃ z : Vertex 4 → K, eval z (killTop L) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (MvPolynomial.funext fun z ↦ by simp [hcon z])
  set w : Vertex 4 → K := fun v ↦ if v = top4V then 0 else z v with hw_def
  have hw : eval w L ≠ 0 := by rwa [← eval_killTop]
  have hwk : ∀ P : MvPolynomial (Vertex 4) K, eval w (killTop P) = eval w P := by
    intro P
    have hfw : (fun v ↦ if v = top4V then 0 else w v) = w := by
      funext v
      by_cases hv : v = top4V <;> simp [hw_def, hv]
    rw [eval_killTop, hfw]
  have hpart := facePairs_substOn_dirSub hL0 hw {1, 2, 3} fun p hp ↦
    hcov p (by rintro rfl; simp at hp)
  rw [dirSub_123] at hpart
  have hk := congrArg killTop hpart
  simp only [map_mul, killTop_substOn_dirs123] at hk
  refine ⟨l0Line w H, l0Line w L, fun hb ↦ hw ?_, hk⟩
  have h1 := killTop_substOn_dirs123 w L
  rw [hb, map_zero] at h1
  rw [← eval_substOn dirs123 w L, ← hwk, h1, map_zero]

/-- **Partial covering, top-independent form.** -/
theorem mul_aeval_l0_of_facePairs [Infinite K] {H L : MvPolynomial (Vertex 4) K}
    (hHt : killTop H = H) (hLt : killTop L = L) (hL : L ≠ 0)
    (hcov : ∀ p : Fin 4, p ≠ 0 → ∃ i j : Fin 5,
      FacePairId H L i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ a b : Polynomial K, b ≠ 0 ∧
      H * Polynomial.aeval (X l0V) b = Polynomial.aeval (X l0V) a * L := by
  obtain ⟨a, b, hb, h⟩ := killTop_mul_aeval_l0_of_facePairs (by rwa [hLt]) hcov
  exact ⟨a, b, hb, by rwa [hHt, hLt] at h⟩

/-! ### The monomial ratio lemma (LO-3) -/

section MonomialRatio

variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
theorem homogeneousComponent_aeval_X_mul {P : MvPolynomial σ K} {n : ℕ} (hP : P.IsHomogeneous n)
    (v : σ) (b : Polynomial K) (j : ℕ) :
    homogeneousComponent j (Polynomial.aeval (X v) b * P) =
      if n ≤ j then C (b.coeff (j - n)) * X v ^ (j - n) * P else 0 := by
  classical
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
  have hterm : ∀ i, homogeneousComponent j (b.coeff i • X v ^ i * P) =
      if j = i + n then C (b.coeff i) * X v ^ i * P else 0 := by
    intro i
    rw [smul_eq_C_mul]
    exact homogeneousComponent_of_mem ((isHomogeneous_C_mul_X_pow (b.coeff i) v i).mul hP)
  simp_rw [hterm]
  split_ifs with hnj
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + n := ⟨j - n, by omega⟩
    rw [Nat.add_sub_cancel]
    simp_rw [add_left_inj]
    rw [Finset.sum_ite_eq]
    split_ifs with hi
    · rfl
    · rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)

theorem degreeOf_X_pow_mul (v : σ) (e : ℕ) {P : MvPolynomial σ K} (hP : P ≠ 0) :
    (X v ^ e * P).degreeOf v = e + P.degreeOf v := by
  rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero v)) hP, degreeOf_pow_eq _ _ _ (X_ne_zero v),
    degreeOf_X]
  simp

omit [DecidableEq σ] in
theorem degreeOf_C_mul_of_ne {κ : K} (hκ : κ ≠ 0) (v : σ) (P : MvPolynomial σ K) :
    (C κ * P).degreeOf v = P.degreeOf v :=
  degreeOf_C_mul v κ (mem_nonZeroDivisors_of_ne_zero hκ)

/-- **Monomial ratio lemma (LO-3).** Let `H`, `L` be homogeneous of degrees `m`, `n`, of degree
at most one in `X v`, with `L ≠ 0`, and suppose `H * b(X v) = a(X v) * L` for one-variable
polynomials `a`, `b` with `b ≠ 0`. Then `H = κ X_v^d L` with `d ∈ {0, 1, -1}`: either
`H = C κ * L`, or `H = C κ * X v * L` with `κ ≠ 0`, or `X v * H = C κ * L` with `κ ≠ 0`. -/
theorem monomialRatio {H L : MvPolynomial σ K} {m n : ℕ} (hH : H.IsHomogeneous m)
    (hLh : L.IsHomogeneous n) (hL : L ≠ 0) {v : σ} (hHv : H.degreeOf v ≤ 1)
    (hLv : L.degreeOf v ≤ 1) {a b : Polynomial K} (hb : b ≠ 0)
    (h : H * Polynomial.aeval (X v) b = Polynomial.aeval (X v) a * L) :
    (∃ κ : K, H = C κ * L) ∨ (∃ κ : K, κ ≠ 0 ∧ H = C κ * X v * L) ∨
      (∃ κ : K, κ ≠ 0 ∧ X v * H = C κ * L) := by
  classical
  by_cases hH0 : H = 0
  · exact Or.inl ⟨0, by simp [hH0]⟩
  set k := b.natDegree
  have hbk : b.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
  have hc := congrArg (homogeneousComponent (k + m)) h
  rw [mul_comm H, homogeneousComponent_aeval_X_mul hH, homogeneousComponent_aeval_X_mul hLh,
    ite_eq_left (Nat.le_add_left m k), Nat.add_sub_cancel] at hc
  have hXk0 : (X v ^ k : MvPolynomial σ K) ≠ 0 := pow_ne_zero _ (X_ne_zero v)
  split_ifs at hc with hnk
  · set k' := k + m - n
    set c := a.coeff k' * (b.coeff k)⁻¹
    have hinv : C (b.coeff k)⁻¹ * C (b.coeff k) = (1 : MvPolynomial σ K) := by
      rw [← C_mul, inv_mul_cancel₀ hbk, C_1]
    have hXk : X v ^ k * H = C c * X v ^ k' * L := by
      rw [C_mul]
      linear_combination C (b.coeff k)⁻¹ * hc - X v ^ k * H * hinv
    have hc0 : c ≠ 0 := by
      rintro hc0
      rw [hc0, C_0, zero_mul, zero_mul] at hXk
      exact hH0 ((mul_eq_zero.mp hXk).resolve_left hXk0)
    have hcL : C c * L ≠ 0 := mul_ne_zero (by simpa using hc0) hL
    rcases le_or_gt k k' with hkk | hkk
    · obtain ⟨d, hd⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
      have hHd : H = X v ^ d * (C c * L) := by
        apply mul_left_cancel₀ hXk0
        rw [hXk, hd, pow_add]; ring
      have hdeg := degreeOf_X_pow_mul v d hcL
      rw [← hHd] at hdeg
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · exact Or.inl ⟨c, by rw [hHd]; ring⟩
        · exact Or.inr (Or.inl ⟨c, hc0, by rw [hHd]; ring⟩)
      · omega
    · obtain ⟨e, he⟩ : ∃ e, k = k' + e := ⟨k - k', by omega⟩
      have hXk'0 : (X v ^ k' : MvPolynomial σ K) ≠ 0 := pow_ne_zero _ (X_ne_zero v)
      have hHe : X v ^ e * H = C c * L := by
        apply mul_left_cancel₀ hXk'0
        rw [← mul_assoc, ← pow_add, ← he, hXk]; ring
      have hdeg := degreeOf_X_pow_mul v e hH0
      rw [hHe, degreeOf_C_mul_of_ne hc0] at hdeg
      rcases Nat.lt_or_ge e 2 with he2 | he2
      · interval_cases e
        · omega
        · exact Or.inr (Or.inr ⟨c, hc0, by simpa using hHe⟩)
      · omega
  · exfalso
    have hbk' : (C (b.coeff k) : MvPolynomial σ K) ≠ 0 := by simpa using hbk
    rcases mul_eq_zero.mp hc with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hbk' h2
      · exact hXk0 h2
    · exact hH0 h1

/-- **LO-3, case `d = 1`.** If `H = C κ * X v * L` with `κ ≠ 0`, `L ≠ 0` and `H` has degree at
most one in `X v`, then `L` does not involve `X v`. -/
theorem degreeOf_eq_zero_of_eq_C_mul_X {H L : MvPolynomial σ K} {v : σ} {κ : K} (hκ : κ ≠ 0)
    (hL : L ≠ 0) (hHv : H.degreeOf v ≤ 1) (hH : H = C κ * X v * L) : L.degreeOf v = 0 := by
  have h := degreeOf_X_pow_mul v 1 (mul_ne_zero (by simpa using hκ) hL : C κ * L ≠ 0)
  rw [degreeOf_C_mul_of_ne hκ, show X v ^ 1 * (C κ * L) = H by rw [hH]; ring] at h
  omega

/-- **LO-3, case `d = -1`.** If `X v * H = C κ * L` with `κ ≠ 0`, `L ≠ 0` and `L` has degree at
most one in `X v`, then `H ≠ 0` and `H` does not involve `X v`. -/
theorem degreeOf_eq_zero_of_X_mul_eq_C_mul {H L : MvPolynomial σ K} {v : σ} {κ : K}
    (hκ : κ ≠ 0) (hL : L ≠ 0) (hLv : L.degreeOf v ≤ 1) (hH : X v * H = C κ * L) :
    H ≠ 0 ∧ H.degreeOf v = 0 := by
  have hH0 : H ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hH
    exact mul_ne_zero (by simpa using hκ) hL hH.symm
  refine ⟨hH0, ?_⟩
  have h := degreeOf_X_pow_mul v 1 hH0
  rw [pow_one, hH, degreeOf_C_mul_of_ne hκ] at h
  omega

omit [DecidableEq σ] in
/-- **LO-3 invariance refinement.** Over an infinite field, the case `X v * H = C κ * L` with
`κ ≠ 0`, `L ≠ 0` is impossible when `L` is invariant under the translations `y ↦ y + s • g` for a
vector `g` with `g v ≠ 0`. -/
theorem false_of_X_mul_eq_of_invariant [Infinite K] {H L : MvPolynomial σ K} {v : σ} {κ : K}
    (hκ : κ ≠ 0) (hL : L ≠ 0) (hH : X v * H = C κ * L) {g : σ → K} (hg : g v ≠ 0)
    (hinv : ∀ (s : K) (y : σ → K), eval (y + s • g) L = eval y L) : False := by
  have hzero : X v * H = 0 := by
    apply MvPolynomial.funext
    intro y
    set y' : σ → K := y + (-(y v) / g v) • g with hy'
    have hy'v : y' v = 0 := by
      simp only [hy', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have h1 := congrArg (MvPolynomial.eval y) hH
    have h2 := congrArg (MvPolynomial.eval y') hH
    simp only [map_mul, eval_X, eval_C, map_zero] at h1 h2 ⊢
    rw [hy'v, zero_mul, hy', hinv] at h2
    rw [h1, ← h2]
  rw [hH] at hzero
  exact mul_ne_zero (by simpa using hκ) hL hzero

end MonomialRatio

/-! ### Face-zero incompatibility (LO-4) -/

/-- The `l0` coordinate of every face `j ≠ 0` is the 5-cube vertex `faceEmb 1 l0V`
(`Θ_0`, missing coordinate `0`). -/
theorem faceEmb_l0V_of_ne_zero {j : Fin 5} (hj : j ≠ 0) : faceEmb j l0V = faceEmb 1 l0V := by
  revert j; decide

theorem missCoord_faceEmb_one_l0V : missCoord (faceEmb 1 l0V) = 0 := by decide

/-- The `l0` coordinate of face `0` is `faceEmb 0 l0V` (`Θ_1`, missing coordinate `1`). -/
theorem missCoord_faceEmb_zero_l0V : missCoord (faceEmb 0 l0V) = 1 := by decide

theorem weight_faceEmb_l0V (j : Fin 5) : Cube.weight (faceEmb j l0V) = 4 := by
  revert j; decide

/-- **Face-zero incompatibility (LO-4), case `H = κ X_l0 L`.** Under the pole-path pair identity,
at every good parameter where `Θ_0 ≠ Θ_1` and `L(F_j) ≠ 0` for some face `j ≠ 0`, `L` vanishes
on face `0`. -/
theorem faceZero_eq_zero_of_eq_C_mul_X {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L) {κ : K} (hκ : κ ≠ 0)
    (hH : H = C κ * X l0V * L) {j : Fin 5} (hj : j ≠ 0) {η : Vertex 5 → K} {t : K}
    (ht : PolePathGood R x η t)
    (hθ : polePathPt5 R x η t (faceEmb 1 l0V) ≠ polePathPt5 R x η t (faceEmb 0 l0V))
    (hLj : eval (polePathVt R x η t j) L ≠ 0) : eval (polePathVt R x η t 0) L = 0 := by
  have h := hpair 0 j η t ht
  rw [hH] at h
  simp only [map_mul, eval_C, eval_X] at h
  rw [polePathVt_eq_polePathPt5 R x η t 0 l0V, polePathVt_eq_polePathPt5 R x η t j l0V,
    faceEmb_l0V_of_ne_zero hj] at h
  have h2 : (κ * (polePathPt5 R x η t (faceEmb 0 l0V) - polePathPt5 R x η t (faceEmb 1 l0V)) *
      eval (polePathVt R x η t j) L) * eval (polePathVt R x η t 0) L = 0 := by
    linear_combination h
  refine (mul_eq_zero.mp h2).resolve_left ?_
  exact mul_ne_zero (mul_ne_zero hκ (sub_ne_zero.mpr (Ne.symm hθ))) hLj

/-- **Face-zero incompatibility (LO-4), case `X_l0 H = κ L`.** Under the pole-path pair identity,
at every good parameter where `Θ_0 ≠ Θ_1` and `H(F_j) ≠ 0` for some face `j ≠ 0`, `H` vanishes
on face `0`. -/
theorem faceZero_eq_zero_of_X_mul_eq_C_mul {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L) {κ : K}
    (hX : X l0V * H = C κ * L) {j : Fin 5} (hj : j ≠ 0) {η : Vertex 5 → K} {t : K}
    (ht : PolePathGood R x η t)
    (hθ : polePathPt5 R x η t (faceEmb 1 l0V) ≠ polePathPt5 R x η t (faceEmb 0 l0V))
    (hHj : eval (polePathVt R x η t j) H ≠ 0) : eval (polePathVt R x η t 0) H = 0 := by
  have h := hpair 0 j η t ht
  have hX0 := congrArg (MvPolynomial.eval (polePathVt R x η t 0)) hX
  have hXj := congrArg (MvPolynomial.eval (polePathVt R x η t j)) hX
  simp only [map_mul, eval_C, eval_X] at hX0 hXj
  rw [polePathVt_eq_polePathPt5 R x η t 0 l0V] at hX0
  rw [polePathVt_eq_polePathPt5 R x η t j l0V, faceEmb_l0V_of_ne_zero hj] at hXj
  have h2 : ((polePathPt5 R x η t (faceEmb 1 l0V) - polePathPt5 R x η t (faceEmb 0 l0V)) *
      eval (polePathVt R x η t j) H) * eval (polePathVt R x η t 0) H = 0 := by
    linear_combination eval (polePathVt R x η t 0) H * hXj -
      eval (polePathVt R x η t j) H * hX0 + κ * h
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (sub_ne_zero.mpr hθ) hHj)

/-! ### The face-zero hypothesis and the second open-input route -/

/-- `P` **vanishes on face `0`** at `x`: for every face `j ≠ 0` and every good parameter
`(η, t)` with `Θ_0 ≠ Θ_1` (the values of `polePathPt5` at `faceEmb 1 l0V` and `faceEmb 0 l0V`)
and `P(F_j) ≠ 0`, one has `P(F_0) = 0`. When face `j` is dominant and `Θ_0 - Θ_1` is a nonzero
rational function, this is the statement that `P(F_0)` vanishes identically. -/
def VanishesOnFaceZero (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ j : Fin 5, j ≠ 0 → ∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t →
    polePathPt5 R x η t (faceEmb 1 l0V) ≠ polePathPt5 R x η t (faceEmb 0 l0V) →
    eval (polePathVt R x η t j) P ≠ 0 → eval (polePathVt R x η t 0) P = 0

/-- **Open input: face-zero rigidity at `x`** (the "no `L`" alternative of LO-6). No nonzero
polynomial `P` on the 4-cube that is homogeneous, multiaffine, free of the top variable
(`killTop P = P`) and free of `X_l0` (`degreeOf l0V P = 0`) vanishes on face `0` in the sense of
`VanishesOnFaceZero`.

It holds when face `0` is dominant (then `P(F_0) ≡ 0` forces `P = 0`). For non-dominant face `0`
(LO-7, Lemma N) it is a genuine condition on `R` and `x`. It is stronger than the LO-6 condition,
which also restricts to `P` free of `X_bot` and invariant under `D_{g2}`, `D_{g3}`; those
properties of the leading forms are not formalized. It fails for the residual witness `J*` of
LO-8. It is not proved here. -/
def FaceZeroRigid (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, P ≠ 0 → (∃ n, P.IsHomogeneous n) → IsMultiAffine P →
    killTop P = P → P.degreeOf l0V = 0 → ¬ VanishesOnFaceZero R x P

/-- **The face-zero step at one point `x`.** If the pole-path pair identity holds for
top-independent `H`, `L` (homogeneous, multiaffine, `L ≠ 0`), the directions `p ≠ 0` are covered
by dominant pairs, and `FaceZeroRigid R x`, then `H = C μ * L`. -/
theorem eq_C_mul_of_pairDom123_faceZero [Infinite K] {R : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L)
    (hHt : killTop H = H) (hLt : killTop L = L) (hL : L ≠ 0) {m n : ℕ}
    (hHh : H.IsHomogeneous m) (hLh : L.IsHomogeneous n) (hHma : IsMultiAffine H)
    (hLma : IsMultiAffine L)
    (hcov : ∀ p : Fin 4, p ≠ 0 → ∃ i j : Fin 5,
      PairDom R x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p))
    (hrigid : FaceZeroRigid R x) :
    ∃ μ : K, H = C μ * L := by
  obtain ⟨a, b, hb, hab⟩ := mul_aeval_l0_of_facePairs hHt hLt hL fun p hp ↦ by
    obtain ⟨i, j, hd, hij⟩ := hcov p hp
    have hf := facePairId_killTop_of_polePathPairR2 hpair hd
    rw [hHt, hLt] at hf
    exact ⟨i, j, hf, hij⟩
  rcases monomialRatio hHh hLh hL (hHma l0V) (hLma l0V) hb hab with h0 | ⟨κ, hκ, hH⟩ | ⟨κ, hκ, hX⟩
  · exact h0
  · exfalso
    refine hrigid L hL ⟨n, hLh⟩ hLma hLt
      (degreeOf_eq_zero_of_eq_C_mul_X hκ hL (hHma l0V) hH) ?_
    intro j hj η t ht hθ hLj
    exact faceZero_eq_zero_of_eq_C_mul_X hpair hκ hH hj ht hθ hLj
  · exfalso
    obtain ⟨hH0, hdeg⟩ := degreeOf_eq_zero_of_X_mul_eq_C_mul hκ hL (hLma l0V) hX
    refine hrigid H hH0 ⟨m, hHh⟩ hHma hHt hdeg ?_
    intro j hj η t ht hθ hHj
    exact faceZero_eq_zero_of_X_mul_eq_C_mul hpair hX hj ht hθ hHj

/-- **Plug-in for `DpvR2RatioLemma` via face zero.** If, at every `x` off a nonzero polynomial,
(a) every direction `p ≠ 0` has a pair `(i, j)` with `p = d_i(j)` or `p = d_j(i)` satisfying
`DOM_ij` (for example pairs among faces `1..4`), and (b) `FaceZeroRigid (complementPoly Q) x`,
then `DpvR2RatioLemma h` holds. -/
theorem dpvR2RatioLemma_of_pairDom123_faceZero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (∀ p : Fin 4, p ≠ 0 → ∃ i j : Fin 5,
        PairDom (complementPoly Q) x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) ∧
      FaceZeroRigid (complementPoly Q) x) :
    DpvR2RatioLemma h := by
  obtain ⟨F, hF, hFx⟩ := hgen
  refine ⟨F, hF, fun x hx c k a_ord _ ha hpair ↦ ?_⟩
  have hMA : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  have hMAt : (complementPoly Q).degreeOf top4V ≤ 1 := hMA top4V
  obtain ⟨hcov, hrigid⟩ := hFx x hx
  refine eq_C_mul_of_pairDom123_faceZero hpair
    (killTop_eq_self_of_mem_supported (homogPartBT_mem_supported _
      (shiftPolyBT_mem_supported _ (topAt_mem_supported hMAt c))))
    (killTop_eq_self_of_mem_supported (homogPartBT_mem_supported _
      (shiftPolyBT_mem_supported _ (pderiv_top_mem_supported hMAt))))
    ha.1 (homogPartBT_isHomogeneous _ _) (homogPartBT_isHomogeneous _ _) ?_ ?_ hcov hrigid
  · exact fun v ↦ (degreeOf_homogPartBT_le _ v _).trans
      ((degreeOf_shiftPolyBT_le _ _ v).trans (degreeOf_topAt_le hMA c v))
  · exact fun v ↦ (degreeOf_homogPartBT_le _ v _).trans
      ((degreeOf_shiftPolyBT_le _ _ v).trans
        ((IntegrableSystems.BHCC.GlobalO1LevelIdeal.degreeOf_pderiv_le' top4V v _).trans (hMA v)))

/-- **DPV at `r ≥ 2` modulo `{1, 2, 3}`-covering dominance and face-zero rigidity.** A
`DoublePoleVanishData` polynomial with `2 ≤ globalMinOrderBT (dpvCandR h)` for which, at generic
`x`, the directions `1, 2, 3` are covered by dominant face pairs and `FaceZeroRigid` holds, does
not exist. Complements `false_of_pairDom` (which needs a dominant pair through face `0`). -/
theorem false_of_pairDom123_faceZero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (∀ p : Fin 4, p ≠ 0 → ∃ i j : Fin 5,
        PairDom (complementPoly Q) x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) ∧
      FaceZeroRigid (complementPoly Q) x) : False :=
  false_of_dpvR2RatioLemma h hr2 (dpvR2RatioLemma_of_pairDom123_faceZero h hgen)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
