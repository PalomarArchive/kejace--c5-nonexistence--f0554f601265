/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell123Inf

/-!
# The fibre lemma (LO-G5) for the cell `{1,2,3}`, `r ≥ 3`, residual A

Lean targets of the round `docs/research/rounds/20261206-O1-r3-fibre-lemma/` (objective LO-G5 of
`scripts/cas/o1-dpv123-r3-global/results/LEAN-OBJECTIVES.md`).

## 1. The abstract derivation lemma (draft 1, Lemma 1)

Let `D` be a `k`-derivation of a domain `L`, `y` a family in `L` and `Φ, b ∈ L` with `D y = 0`,
`D Φ = 0` and `D b ≠ 0`. If `c00(y) + Φ c01(y) + b (c10(y) + Φ c11(y)) = 0` for polynomials
`c_ab` over `k`, then `c10(y) + Φ c11(y) = 0` and `c00(y) + Φ c01(y) = 0`
(`fibre_coeff_eq_zero`), hence `c00 c11 - c01 c10 = 0` at `y` (`fibre_det_eq_zero`). No degree
bound and no characteristic hypothesis. `fibre_of_cross` is the form with the common ratio
`Φ = -B_i / A_i` of a cross identity `B_i A_j = B_j A_i`.

## 2. Lines of initial data

Along a line `a + s δ` of initial data the good set `InfGood` is cofinite as soon as it contains
`a` (`infinite_infGood_line`).

## 3. The translation lemma LG5-c (draft 2, Lemma 7)

`shiftW1 s a` adds `s` to the five weight-one initial values. If the lower tops at infinity
`ttInf4` are invariant under this shift, the `s²` coefficient of the cross identity
`psiInf_cross_poly` at `shiftW1 s a` gives `c10(Y_i) c11(Y_j) = c10(Y_j) c11(Y_i)` at every good
`a` (`translation_cross`).

## 4. The special case `ttWr R (singV 0) = 0`

Varying `a({0})` moves only the bottom of `Ψ_0`; the line argument gives
`B(Ψ_i) c11(Y_0) = A(Ψ_i) c10(Y_0)` and `B(Ψ_i) c01(Y_0) = A(Ψ_i) c00(Y_0)` for every face
`i ≠ 0` at every good datum (`fibre_singV0`), and the degeneracy `c11 c00 - c10 c01 = 0` at `Y_0`
when `(A(Ψ_i), B(Ψ_i)) ≠ (0, 0)` (`fibre_singV0_disc`).

## 5. `tt*` and `tt**` are not lower tops

`ttStar kA kB kC kE` is the polynomial
`-(A + B (l1 - l2 + l3) + C (s1 (l3 - l2) + s2 (l1 - l3) + s3 (l2 - l1)) + E q2)`
of the round (`tt*` at `E = 0`, `tt**` otherwise). For `C ≠ 0` no multiaffine `R` with
`Consistent5 (polyFn R)` and `c11 ≠ 0` over an infinite field has lower top `-c10 / c11 = ttStar`
(`false_of_lowerTop_ttStar`); no DPV hypothesis and no degree bound on `c00`, `c01`. The proof:
`c10 = -tt** c11` and multiaffinity force `c11` to avoid `singV 1..3`, `lagW3 1..3`
(`c11_allowed`); the translation lemma at the pair `(2, 3)` gives
`c11(Y_2) c11(Y_3) (tt**(Y_2) - tt**(Y_3)) = 0` on the good set; and each factor is a nonzero
polynomial in the initial values, by explicit points (`pt2`, `pt3`, and `ptD`, where
`tt**(Y_2) - tt**(Y_3) = -C²`).

Inside the DPV class (cell `{1,2,3}`, `r ≥ 2`) every parameter value is excluded
(`false_of_dpv_lowerTop_ttStar`): for `C = 0` or `c11 = 0` the Wronskian `ttWr R (singV 3)`
vanishes and `false_of_dpv_cell123_ttWr_cases` applies.

## Not formalized here

The slice `S_i`, the upper-slice factorization from `hvanR` (draft 1, Lemma 3), the
identification `Φ = tt(Π_i)` and the slice-level derivations of draft 1, Lemmas 5-7. The abstract
lemma of §1 is stated for an arbitrary derivation of a domain; it is not instantiated on the
function field of `S_i`. `tt**` with `C = 0`, `E ≠ 0` is excluded only inside the DPV class.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

/-! ### 1. The abstract derivation lemma -/

section Abstract

variable {k L ι : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- A derivation that kills every `y u` kills every polynomial expression in the `y u`. -/
theorem derivation_aeval_eq_zero (D : Derivation k L L) {y : ι → L} (hy : ∀ u, D (y u) = 0)
    (p : MvPolynomial ι k) : D (aeval y p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp => rw [map_mul, aeval_X, Derivation.leibniz, hp, hy, smul_zero, smul_zero,
      add_zero]

variable [IsDomain L]

/-- **The fibre lemma, abstract form** (draft 1, Lemma 1). Let `D` be a `k`-derivation of a
domain `L` with `D (y u) = 0` for all `u`, `D Φ = 0` and `D b ≠ 0`. If
`c00(y) + Φ c01(y) + b (c10(y) + Φ c11(y)) = 0`, then `c10(y) + Φ c11(y) = 0` and
`c00(y) + Φ c01(y) = 0`. -/
theorem fibre_coeff_eq_zero (D : Derivation k L L) {y : ι → L} (hy : ∀ u, D (y u) = 0)
    {Φ b : L} (hΦ : D Φ = 0) (hb : D b ≠ 0) (c00 c01 c10 c11 : MvPolynomial ι k)
    (h : aeval y c00 + Φ * aeval y c01 + b * (aeval y c10 + Φ * aeval y c11) = 0) :
    aeval y c10 + Φ * aeval y c11 = 0 ∧ aeval y c00 + Φ * aeval y c01 = 0 := by
  have hD := congrArg D h
  have h1 : D (aeval y c10 + Φ * aeval y c11) = 0 := by
    rw [map_add, Derivation.leibniz, derivation_aeval_eq_zero D hy, derivation_aeval_eq_zero D hy,
      hΦ, smul_zero, smul_zero, add_zero, add_zero]
  have h0 : D (aeval y c00 + Φ * aeval y c01) = 0 := by
    rw [map_add, Derivation.leibniz, derivation_aeval_eq_zero D hy, derivation_aeval_eq_zero D hy,
      hΦ, smul_zero, smul_zero, add_zero, add_zero]
  rw [map_add, map_zero, h0, zero_add, Derivation.leibniz, h1, smul_zero, zero_add,
    smul_eq_mul] at hD
  have hc : aeval y c10 + Φ * aeval y c11 = 0 := (mul_eq_zero.mp hD).resolve_right hb
  refine ⟨hc, ?_⟩
  rw [hc, mul_zero, add_zero] at h
  exact h

/-- **The degeneracy of face `j`** (draft 1, Lemma 1): under the hypotheses of
`fibre_coeff_eq_zero`, `c00(y) c11(y) - c01(y) c10(y) = 0`. -/
theorem fibre_det_eq_zero (D : Derivation k L L) {y : ι → L} (hy : ∀ u, D (y u) = 0)
    {Φ b : L} (hΦ : D Φ = 0) (hb : D b ≠ 0) (c00 c01 c10 c11 : MvPolynomial ι k)
    (h : aeval y c00 + Φ * aeval y c01 + b * (aeval y c10 + Φ * aeval y c11) = 0) :
    aeval y c00 * aeval y c11 - aeval y c01 * aeval y c10 = 0 := by
  obtain ⟨h1, h0⟩ := fibre_coeff_eq_zero D hy hΦ hb c00 c01 c10 c11 h
  linear_combination aeval y c11 * h0 - aeval y c01 * h1

/-- **The bridge** (draft 1, Lemma 2, abstract): if `B_i + Φ A_i = 0` with `A_i ≠ 0` and
`B_i A_j = B_j A_i`, then `B_j + Φ A_j = 0`. -/
theorem add_mul_eq_zero_of_cross {Bi Ai Bj Aj Φ : L} (hi : Bi + Φ * Ai = 0) (hA : Ai ≠ 0)
    (hx : Bi * Aj = Bj * Ai) : Bj + Φ * Aj = 0 := by
  have : (Bj + Φ * Aj) * Ai = 0 := by linear_combination -hx + Aj * hi
  exact (mul_eq_zero.mp this).resolve_right hA

/-- **The fibre lemma with the common ratio** (draft 1, Lemmas 1 and 2). Let `L` be a field,
`Φ = -B_i / A_i` with `A_i ≠ 0`, and `B_i A_j = B_j A_i` where face `j` is affine in its bottom
`b`: `B_j = c10(y) b + c00(y)`, `A_j = c11(y) b + c01(y)`. If a `k`-derivation kills `y` and `Φ`
and moves `b`, then `c10(y) + Φ c11(y) = 0` and `c00(y) + Φ c01(y) = 0`. -/
theorem fibre_of_cross {L : Type*} [Field L] [Algebra k L] (D : Derivation k L L) {y : ι → L}
    (hy : ∀ u, D (y u) = 0) {b Bi Ai : L} (hA : Ai ≠ 0) (hΦ : D (-Bi / Ai) = 0) (hb : D b ≠ 0)
    (c00 c01 c10 c11 : MvPolynomial ι k)
    (hx : Bi * (aeval y c11 * b + aeval y c01) = (aeval y c10 * b + aeval y c00) * Ai) :
    aeval y c10 + (-Bi / Ai) * aeval y c11 = 0 ∧ aeval y c00 + (-Bi / Ai) * aeval y c01 = 0 := by
  refine fibre_coeff_eq_zero D hy hΦ hb c00 c01 c10 c11 ?_
  have hi : Bi + (-Bi / Ai) * Ai = 0 := by field_simp; ring
  have := add_mul_eq_zero_of_cross hi hA hx
  linear_combination this

end Abstract

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (InitialVertex 4) K

/-! ### 2. Lines of initial data -/

section Line

variable {σ : Type*}

/-- The restriction of a polynomial to the line `a + s δ`, as a polynomial in `s`. -/
def linePoly (a δ : σ → K) : MvPolynomial σ K →ₐ[K] Polynomial K :=
  aeval fun v ↦ Polynomial.C (a v) + Polynomial.C (δ v) * Polynomial.X

theorem eval_linePoly (a δ : σ → K) (s : K) (F : MvPolynomial σ K) :
    (linePoly a δ F).eval s = eval (fun v ↦ a v + s * δ v) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    simp only [linePoly, aeval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    ring

/-- A polynomial nonzero at `a` vanishes at only finitely many points of a line through `a`. -/
theorem finite_line_eval_eq_zero (a δ : σ → K) {F : MvPolynomial σ K} (h : eval a F ≠ 0) :
    {s : K | eval (fun v ↦ a v + s * δ v) F = 0}.Finite := by
  have h0 : (linePoly a δ F).eval 0 = eval a F := by
    rw [eval_linePoly]; simp
  have hp : linePoly a δ F ≠ 0 := by
    intro hp; rw [hp, Polynomial.eval_zero] at h0; exact h (h0.symm)
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_linePoly] at hs ⊢
  exact hs

end Line

/-- On a line through a good datum, all but finitely many data are good. -/
theorem infinite_infGood_line [Infinite K] (Q : (Vertex 4 → K) → K) {a : InitialData 4 K}
    (ha : InfGood Q a) (δ : InitialData 4 K) :
    {s : K | InfGood Q (fun M ↦ a M + s * δ M)}.Infinite := by
  have hfin : (⋃ m : Fin 5, {s : K | eval (fun M ↦ a M + s * δ M) (lowerAInf4 Q m) = 0}).Finite :=
    Set.finite_iUnion fun m ↦ finite_line_eval_eq_zero a δ (ha m)
  refine hfin.infinite_compl.mono fun s hs ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hs
  exact hs

/-! ### 3. The translation lemma LG5-c -/

/-- The direction of the weight-one initial values. -/
def w1Dir : InitialData 4 K := fun M ↦ if Cube.weight M.1 = 1 then 1 else 0

/-- Add `s` to the five weight-one initial values. -/
def shiftW1 (s : K) (a : InitialData 4 K) : InitialData 4 K := fun M ↦ a M + s * w1Dir M

theorem weight_eq_zero_iff_bot4V (v : Vertex 4) : Cube.weight v = 0 ↔ v = bot4V := by
  revert v; decide

/-- Under invariance of the lower tops, the shift moves only the bottom of `Ψ_i`. -/
theorem psiInf_shiftW1 {Q : (Vertex 4 → K) → K} {s : K} {a : InitialData 4 K}
    (hinv : ∀ m : Fin 5, ttInf4 Q m (shiftW1 s a) = ttInf4 Q m a) (i : Fin 5) :
    psiInf Q (shiftW1 s a) i = update (psiInf Q a i) bot4V (psiInf Q a i bot4V + s) := by
  funext v
  by_cases hv : v = bot4V
  · subst hv
    rw [update_self]
    unfold psiInf
    have hlt : Cube.weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := eI_lt i
    rw [dite_eq_left hlt, dite_eq_left hlt]
    simp only [shiftW1, w1Dir, c123_weight_insertNth_true, (weight_eq_zero_iff_bot4V _).2 rfl]
    simp
  · rw [update_of_ne hv]
    unfold psiInf
    split_ifs with h1 h2
    · simp only [shiftW1, w1Dir, c123_weight_insertNth_true]
      have : Cube.weight v ≠ 0 := fun h ↦ hv ((weight_eq_zero_iff_bot4V v).1 h)
      simp [this]
    · exact hinv _
    · rfl

/-- `B = killVarBT top R` is affine in the bottom value, with slope `c10` and constant `c00`. -/
theorem eval_update_bot_killTop {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (y : Vertex 4 → K) (x : K) :
    eval (update y bot4V x) (killVarBT top4V R) =
      x * eval y (botTopC10 R) + eval y (botTopC00 R) := by
  rw [eval_update_of_degreeOf_le_one
    ((GlobalO1Branch2.degreeOf_killVarBT_le top4V bot4V R).trans (hMA bot4V)), botTopC10,
    botTopC00, eval_killVarBT, eval_killVarBT, eval_killVarBT]

/-- `A = ∂_top R` is affine in the bottom value, with slope `c11` and constant `c01`. -/
theorem eval_update_bot_pderivTop {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (y : Vertex 4 → K) (x : K) :
    eval (update y bot4V x) (pderiv top4V R) =
      x * eval y (botTopC11 R) + eval y (botTopC01 R) := by
  rw [eval_update_of_degreeOf_le_one
    ((GlobalO1Branch2.pderiv_degreeOf_le_bt top4V bot4V R).trans (hMA bot4V)), botTopC11,
    botTopC01, eval_killVarBT]

/-- **LG5-c, the translation lemma** (draft 2, Lemma 7). Let `R` be multiaffine with
`Consistent5 (polyFn R)` over an infinite field, and assume the lower tops at infinity are
invariant under the shift of the five weight-one values. Then at every good datum and for all
faces `i, j`, `c10(Y_i) c11(Y_j) = c10(Y_j) c11(Y_i)`, with `Y_i = Ψ_i(a)`. -/
theorem translation_cross [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R))
    (hinv : ∀ (s : K) (a : InitialData 4 K), InfGood (polyFn R) a →
      InfGood (polyFn R) (shiftW1 s a) → ∀ m : Fin 5,
        ttInf4 (polyFn R) m (shiftW1 s a) = ttInf4 (polyFn R) m a)
    {a : InitialData 4 K} (ha : InfGood (polyFn R) a) (i j : Fin 5) :
    eval (psiInf (polyFn R) a i) (botTopC10 R) * eval (psiInf (polyFn R) a j) (botTopC11 R) =
      eval (psiInf (polyFn R) a j) (botTopC10 R) * eval (psiInf (polyFn R) a i) (botTopC11 R) := by
  classical
  set yi := psiInf (polyFn R) a i
  set yj := psiInf (polyFn R) a j
  set S := {s : K | InfGood (polyFn R) (shiftW1 s a)}
  have hS : S.Infinite := infinite_infGood_line (polyFn R) ha w1Dir
  -- the cross polynomial in `s`
  set f : K → K := fun s ↦
    ((yi bot4V + s) * eval yi (botTopC10 R) + eval yi (botTopC00 R)) *
        ((yj bot4V + s) * eval yj (botTopC11 R) + eval yj (botTopC01 R)) -
      ((yj bot4V + s) * eval yj (botTopC10 R) + eval yj (botTopC00 R)) *
        ((yi bot4V + s) * eval yi (botTopC11 R) + eval yi (botTopC01 R)) with hf
  have hzero : ∀ s ∈ S, f s = 0 := by
    intro s hs
    have hx := psiInf_cross_poly hMA hc hs i j
    rw [psiInf_shiftW1 (hinv s a ha hs) i, psiInf_shiftW1 (hinv s a ha hs) j,
      eval_update_bot_killTop hMA, eval_update_bot_killTop hMA, eval_update_bot_pderivTop hMA,
      eval_update_bot_pderivTop hMA] at hx
    simp only [hf]
    linear_combination hx
  obtain ⟨t, htS, htc⟩ := hS.exists_subset_card_eq 3
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, ht⟩ := Finset.card_eq_three.mp htc
  rw [ht] at htS
  have h1 := hzero s₁ (htS (by simp))
  have h2 := hzero s₂ (htS (by simp))
  have h3 := hzero s₃ (htS (by simp))
  simp only [hf] at h1 h2 h3
  have hprod : (eval yi (botTopC10 R) * eval yj (botTopC11 R) -
      eval yj (botTopC10 R) * eval yi (botTopC11 R)) * ((s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)) = 0 := by
    linear_combination (s₂ - s₃) * h1 - (s₁ - s₃) * h2 + (s₁ - s₂) * h3
  have hne : (s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  linear_combination (mul_eq_zero.mp hprod).resolve_right hne

/-! ### 4. The special case `ttWr R (singV 0) = 0` -/

theorem sigW_zero : ∀ m : Fin 5, m ≠ 0 → sigW 0 m = singV 0 := by decide

theorem psiInf_bot (Q : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5) :
    psiInf Q a i bot4V = a (eI i) := by
  unfold psiInf
  rw [dite_eq_left (eI_lt i)]
  exact congrArg a (Subtype.ext (eI_val i).symm)

/-- **The fibre identities `FI_i0` without a rank condition** (draft 2, Lemma 5; draft 1,
Lemma 4). If the lower tops do not depend on `singV 0` (`ttWr R (singV 0) = 0`), then at every good
datum `a` and for every face `i ≠ 0`, with `Y_0 = Ψ_0(a)`:
`B(Ψ_i) c11(Y_0) = A(Ψ_i) c10(Y_0)` and `B(Ψ_i) c01(Y_0) = A(Ψ_i) c00(Y_0)`. -/
theorem fibre_singV0 [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) (hW : ttWr R (singV 0) = 0) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) {i : Fin 5} (hi : i ≠ 0) :
    eval (psiInf (polyFn R) a i) (killVarBT top4V R) *
        eval (psiInf (polyFn R) a 0) (botTopC11 R) =
      eval (psiInf (polyFn R) a i) (pderiv top4V R) *
        eval (psiInf (polyFn R) a 0) (botTopC10 R) ∧
    eval (psiInf (polyFn R) a i) (killVarBT top4V R) *
        eval (psiInf (polyFn R) a 0) (botTopC01 R) =
      eval (psiInf (polyFn R) a i) (pderiv top4V R) *
        eval (psiInf (polyFn R) a 0) (botTopC00 R) := by
  classical
  have hindep : ∀ m : Fin 5, m ≠ 0 → ttWr R (sigW 0 m) = 0 := fun m hm ↦ by
    rw [sigW_zero m hm]; exact hW
  set δ : InitialData 4 K := Pi.single (eI 0) 1
  obtain ⟨s, hs, hs0⟩ :=
    ((infinite_infGood_line (polyFn R) ha δ).sdiff (Set.finite_singleton (0 : K))).nonempty
  replace hs0 : s ≠ 0 := hs0
  set u := a (eI 0) + s
  have hline : update a (eI 0) u = fun M ↦ a M + s * δ M := by
    funext M
    by_cases hM : M = eI 0
    · subst hM; simp [δ, u]
    · simp [δ, hM]
  have hu : InfGood (polyFn R) (update a (eI 0) u) := by rw [hline]; exact hs
  set y := psiInf (polyFn R) a 0
  set βi := eval (psiInf (polyFn R) a i) (killVarBT top4V R)
  set αi := eval (psiInf (polyFn R) a i) (pderiv top4V R)
  -- the cross identity at `a` and at the updated datum
  have h0 := psiInf_cross_poly hMA hc ha i 0
  have h1 := psiInf_cross_poly hMA hc hu i 0
  rw [psiInf_update_eI_other hMA hindep ha u hu hi, psiInf_update_eI_self hMA hindep ha u hu,
    eval_update_bot_killTop hMA, eval_update_bot_pderivTop hMA] at h1
  have hB := eval_update_bot_killTop hMA y (y bot4V)
  have hA := eval_update_bot_pderivTop hMA y (y bot4V)
  rw [update_eq_self] at hB hA
  rw [hB, hA] at h0
  have hb : y bot4V = a (eI 0) := psiInf_bot _ a 0
  -- `P x + Q = 0` at `x = a(e_0)` and `x = u`
  have hP : (βi * eval y (botTopC11 R) - αi * eval y (botTopC10 R)) * s = 0 := by
    rw [hb] at h0
    linear_combination h1 - h0
  have hP' := (mul_eq_zero.mp hP).resolve_right hs0
  refine ⟨by linear_combination hP', ?_⟩
  rw [hb] at h0
  linear_combination h0 - a (eI 0) * hP'

/-- **The degeneracy of face `0`.** Under the hypotheses of `fibre_singV0`, if
`(B(Ψ_i), A(Ψ_i)) ≠ (0, 0)`, then `c11 c00 - c10 c01 = 0` at `Y_0`. -/
theorem fibre_singV0_disc [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) (hW : ttWr R (singV 0) = 0) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) {i : Fin 5} (hi : i ≠ 0)
    (hne : eval (psiInf (polyFn R) a i) (killVarBT top4V R) ≠ 0 ∨
      eval (psiInf (polyFn R) a i) (pderiv top4V R) ≠ 0) :
    eval (psiInf (polyFn R) a 0) (botTopDisc R) = 0 := by
  obtain ⟨h1, h2⟩ := fibre_singV0 hMA hc hW ha hi
  simp only [botTopDisc, map_sub, map_mul]
  rcases hne with h | h
  · refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination eval (psiInf (polyFn R) a 0) (botTopC00 R) * h1 -
      eval (psiInf (polyFn R) a 0) (botTopC10 R) * h2
  · refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination eval (psiInf (polyFn R) a 0) (botTopC01 R) * h1 -
      eval (psiInf (polyFn R) a 0) (botTopC11 R) * h2

/-! ### 5. `tt*` and `tt**` are not lower tops -/

section TtStar

variable (kA kB kC kE : K)

/-- The candidate lower top `tt** = -(A + B (l1 - l2 + l3) + C (s1 (l3 - l2) + s2 (l1 - l3) +
s3 (l2 - l1)) + E q2)` of the round (`tt*` at `E = 0`), with `s_q = X (singV q)`,
`l_q = X (lagW3 q)` and `q2 = Y0011 (Y1001 - Y1010) + Y0101 (Y1100 - Y1001) + Y0110 (Y1010 - Y1100)`
in the weight-two variables `w2V 0, …, w2V 5`. -/
def ttStar : MvPolynomial (Vertex 4) K :=
  -(C kA + C kB * (X (lagW3 1) - X (lagW3 2) + X (lagW3 3)) +
    C kC * (X (singV 1) * (X (lagW3 3) - X (lagW3 2)) + X (singV 2) * (X (lagW3 1) - X (lagW3 3)) +
      X (singV 3) * (X (lagW3 2) - X (lagW3 1))) +
    C kE * (X (w2V 0) * (X (w2V 3) - X (w2V 4)) + X (w2V 1) * (X (w2V 5) - X (w2V 3)) +
      X (w2V 2) * (X (w2V 4) - X (w2V 5))))

variable {kA kB kC kE}

theorem eval_ttStar (z : Vertex 4 → K) :
    eval z (ttStar kA kB kC kE) =
      -(kA + kB * (z (lagW3 1) - z (lagW3 2) + z (lagW3 3)) +
        kC * (z (singV 1) * (z (lagW3 3) - z (lagW3 2)) + z (singV 2) * (z (lagW3 1) - z (lagW3 3)) +
          z (singV 3) * (z (lagW3 2) - z (lagW3 1))) +
        kE * (z (w2V 0) * (z (w2V 3) - z (w2V 4)) + z (w2V 1) * (z (w2V 5) - z (w2V 3)) +
          z (w2V 2) * (z (w2V 4) - z (w2V 5)))) := by
  simp [ttStar]

theorem lowZ_shiftW1 (s : K) (a : InitialData 4 K) (m : Fin 5) (v : Vertex 4) :
    lowZ (shiftW1 s a) m v = lowZ a m v + if Cube.weight v = 1 then s else 0 := by
  unfold lowZ
  split_ifs with h1 h2 h2
  · simp [shiftW1, w1Dir, c123_weight_insertNth_false, h2]
  · simp [shiftW1, w1Dir, c123_weight_insertNth_false, h2]
  · exact absurd (by rw [c123_weight_insertNth_false, h2]; norm_num) h1
  · simp

/-- `tt**` is invariant under the shift of the weight-one values. -/
theorem eval_ttStar_shiftW1 (s : K) (a : InitialData 4 K) (m : Fin 5) :
    eval (lowZ (shiftW1 s a) m) (ttStar kA kB kC kE) = eval (lowZ a m) (ttStar kA kB kC kE) := by
  have h1 : ∀ q : Fin 4, Cube.weight (singV q) = 1 := by decide
  have h3 : ∀ q : Fin 4, Cube.weight (lagW3 q) ≠ 1 := by decide
  have h2 : ∀ k : Fin 6, Cube.weight (w2V k) ≠ 1 := by decide
  rw [eval_ttStar, eval_ttStar]
  simp only [lowZ_shiftW1, h1, h2, h3, ite_true, ite_false]
  ring

variable {R : MvPolynomial (Vertex 4) K}

/-- With `c10 = -tt** c11`, the lower top at infinity is `tt**` wherever `c11 ≠ 0`. -/
theorem ttInf4_eq_ttStar (hMA : IsMultiAffine R)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) {a : InitialData 4 K} {m : Fin 5}
    (h : eval (lowZ a m) (botTopC11 R) ≠ 0) :
    ttInf4 (polyFn R) m a = eval (lowZ a m) (ttStar kA kB kC kE) := by
  rw [ttInf4_polyFn hMA, htt, map_mul, map_neg]
  field_simp

theorem ttStar_hinv (hMA : IsMultiAffine R)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) (s : K) (a : InitialData 4 K)
    (ha : InfGood (polyFn R) a) (hs : InfGood (polyFn R) (shiftW1 s a)) (m : Fin 5) :
    ttInf4 (polyFn R) m (shiftW1 s a) = ttInf4 (polyFn R) m a := by
  rw [ttInf4_eq_ttStar hMA htt ((infGood_polyFn_iff hMA _).mp hs m),
    ttInf4_eq_ttStar hMA htt ((infGood_polyFn_iff hMA _).mp ha m), eval_ttStar_shiftW1]

/-! #### The support of `c11` -/

theorem mem_vars_of_eval_update_ne {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {v : σ}
    (z : σ → K) (x : K) (h : eval (update z v x) F ≠ eval z F) : v ∈ F.vars := by
  by_contra hv
  apply h
  have hd : F.degreeOf v = 0 := by
    by_contra h0; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd fun w hw ↦ update_of_ne hw _ _

theorem eval_congr_of_degreeOf {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ w, F.degreeOf w ≠ 0 → f w = g w) : eval f F = eval g F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun w hw ↦ ?_
  have h1 := monomial_le_degreeOf w hs
  have h2 : s w ≠ 0 := Finsupp.mem_support_iff.mp hw
  rw [h w (by omega)]

/-- From `c10 = -T c11` and multiaffinity, `c11` does not involve any variable of `T`. -/
theorem degreeOf_c11_eq_zero (hMA : IsMultiAffine R) (h11 : botTopC11 R ≠ 0)
    {T : MvPolynomial (Vertex 4) K} (htt : botTopC10 R = -T * botTopC11 R) {v : Vertex 4}
    (hv : v ∈ T.vars) : (botTopC11 R).degreeOf v = 0 := by
  have hT : -T ≠ 0 := by
    intro h0
    rw [neg_eq_zero] at h0
    rw [h0] at hv
    simp at hv
  have hd := degreeOf_mul_eq (n := v) hT h11
  rw [← htt, degreeOf_neg] at hd
  have h1 := botTopC10_degreeOf_le hMA v
  have h2 : T.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  omega

theorem ttStar_vars (hC : kC ≠ 0) :
    singV 1 ∈ (ttStar kA kB kC kE).vars ∧ singV 2 ∈ (ttStar kA kB kC kE).vars ∧
      singV 3 ∈ (ttStar kA kB kC kE).vars ∧ lagW3 1 ∈ (ttStar kA kB kC kE).vars ∧
      lagW3 2 ∈ (ttStar kA kB kC kE).vars ∧ lagW3 3 ∈ (ttStar kA kB kC kE).vars := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_vars_of_eval_update_ne (fun w ↦ if w = lagW3 3 then 1 else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    exact hC
  · refine mem_vars_of_eval_update_ne (fun w ↦ if w = lagW3 1 then 1 else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    exact hC
  · refine mem_vars_of_eval_update_ne (fun w ↦ if w = lagW3 2 then 1 else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    exact hC
  · refine mem_vars_of_eval_update_ne
      (fun w ↦ if w = singV 2 then (1 - kB) / kC else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    field_simp
    intro h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)
  · refine mem_vars_of_eval_update_ne
      (fun w ↦ if w = singV 3 then (1 + kB) / kC else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    field_simp
    intro h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)
  · refine mem_vars_of_eval_update_ne
      (fun w ↦ if w = singV 1 then (1 - kB) / kC else 0) 1 ?_
    rw [eval_ttStar, eval_ttStar]
    simp (config := { decide := true })
    field_simp
    intro h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

/-! #### The polynomial profiles -/

/-- The polynomial profile of `Ψ_i` with the lower tops at infinity replaced by `T(z_m)`. -/
def psiPoly (T : MvPolynomial (Vertex 4) K) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then X ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
    lowSub (missCoord (Fin.insertNth i true v)) T
  else 0

theorem eval_psiPoly (T : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (i : Fin 5)
    (v : Vertex 4) :
    eval a (psiPoly T i v) =
      if h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then a ⟨_, h⟩
      else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
        eval (lowZ a (missCoord (Fin.insertNth i true v))) T
      else 0 := by
  unfold psiPoly
  split_ifs <;> simp [eval_lowSub]

theorem eval_psiPoly_lagW3 (T : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (i : Fin 5)
    (q : Fin 4) : eval a (psiPoly T i (lagW3 q)) = eval (lowZ a (i.succAbove q)) T := by
  have h4 : Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by revert i q; decide
  rw [eval_psiPoly, dite_eq_right (by omega), ite_eq_left h4, c123_missCoord_lagW3]

theorem eval_aeval_eq {σ τ : Type*} (a : σ → K) (Y : τ → MvPolynomial σ K)
    (F : MvPolynomial τ K) : eval a (aeval Y F) = eval (fun v ↦ eval a (Y v)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem psiInf_eq_eval_psiPoly (hMA : IsMultiAffine R)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (i : Fin 5) :
    psiInf (polyFn R) a i = fun v ↦ eval a (psiPoly (ttStar kA kB kC kE) i v) := by
  funext v
  rw [eval_psiPoly]
  unfold psiInf
  split_ifs with h1 h2
  · rfl
  · exact ttInf4_eq_ttStar hMA htt ((infGood_polyFn_iff hMA _).mp ha _)
  · rfl

/-- Initial data given by a function on the 5-cube. -/
def ofFun (g : Vertex 5 → K) : InitialData 4 K := fun M ↦ g M.1

theorem lowZ_ofFun (g : Vertex 5 → K) (m : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lowZ (ofFun g) m v = g (Fin.insertNth m false v) := by
  unfold lowZ
  rw [dite_eq_left (c123_insertNth_false_lt m v hv)]
  rfl

theorem eval_psiPoly_ofFun (T : MvPolynomial (Vertex 4) K) (g : Vertex 5 → K) (i : Fin 5)
    {v : Vertex 4} (h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) :
    eval (ofFun g) (psiPoly T i v) = g (Fin.insertNth i true v) := by
  rw [eval_psiPoly, dite_eq_left h]
  rfl

/-! #### Nonvanishing of the factors -/

theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ p : σ → K, eval p F ≠ 0 := by
  by_contra h
  push Not at h
  exact hF (MvPolynomial.funext fun x ↦ by simpa using h x)

theorem c11_allowed (hMA : IsMultiAffine R) (h11 : botTopC11 R ≠ 0) (hC : kC ≠ 0)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) {w : Vertex 4}
    (hw : (botTopC11 R).degreeOf w ≠ 0) :
    w = singV 0 ∨ w = lagW3 0 ∨ ∃ k : Fin 6, w = w2V k := by
  obtain ⟨v1, v2, v3, l1, l2, l3⟩ := ttStar_vars (kA := kA) (kB := kB) (kE := kE) hC
  have hd := fun {v} (hv : v ∈ (ttStar kA kB kC kE).vars) ↦ degreeOf_c11_eq_zero hMA h11 htt hv
  have hb := (botTopC11_deg_bot_top hMA).1
  have ht := (botTopC11_deg_bot_top hMA).2
  have key : ∀ w : Vertex 4, w ≠ bot4V → w ≠ top4V → w ≠ singV 1 → w ≠ singV 2 →
      w ≠ singV 3 → w ≠ lagW3 1 → w ≠ lagW3 2 → w ≠ lagW3 3 →
      w = singV 0 ∨ w = lagW3 0 ∨ ∃ k : Fin 6, w = w2V k := by decide
  refine key w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro rfl
  · exact hw hb
  · exact hw ht
  · exact hw (hd v1)
  · exact hw (hd v2)
  · exact hw (hd v3)
  · exact hw (hd l1)
  · exact hw (hd l2)
  · exact hw (hd l3)

theorem lowSub_c11_ne_zero [Infinite K] (hMA : IsMultiAffine R) (h11 : botTopC11 R ≠ 0)
    (m : Fin 5) : lowSub m (botTopC11 R) ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_eval_ne_zero h11
  intro h0
  have h := congrArg (MvPolynomial.eval (ofFun fun x ↦ p fun q ↦ x (m.succAbove q))) h0
  rw [eval_lowSub, map_zero] at h
  apply hp
  rw [← h]
  refine eval_congr_of_degreeOf fun w hw ↦ ?_
  have hwt : w ≠ top4V := by rintro rfl; exact hw (botTopC11_deg_bot_top hMA).2
  rw [lowZ_ofFun _ m hwt]
  congr 1
  funext q
  simp [Fin.insertNth_apply_succAbove]

/-- A face profile of `c11` is nonzero once the profile agrees with a nonvanishing point of
`c11` on the slots that `c11` can use. -/
theorem aeval_psiPoly_c11_ne_zero (hMA : IsMultiAffine R) (h11 : botTopC11 R ≠ 0) (hC : kC ≠ 0)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) {a : InitialData 4 K}
    {p : Vertex 4 → K} (hp : eval p (botTopC11 R) ≠ 0) (i : Fin 5)
    (hagree : ∀ w, (w = singV 0 ∨ w = lagW3 0 ∨ ∃ k : Fin 6, w = w2V k) →
      eval a (psiPoly (ttStar kA kB kC kE) i w) = p w) :
    aeval (psiPoly (ttStar kA kB kC kE) i) (botTopC11 R) ≠ 0 := by
  intro h0
  have h := congrArg (MvPolynomial.eval a) h0
  rw [eval_aeval_eq, map_zero] at h
  apply hp
  rw [← h]
  exact (eval_congr_of_degreeOf fun w hw ↦ hagree w (c11_allowed hMA h11 hC htt hw)).symm

/-- The point for face `2`: the slots of `Y_2` that `c11` can use carry `p`, and the lower top of
face `0` (the slot `lagW3 0` of `Y_2`) equals `p (lagW3 0)`. -/
def pt2 (kA kB kC : K) (p : Vertex 4 → K) (x : Vertex 5) : K :=
  if x = Fin.insertNth 2 true (singV 0) then p (singV 0)
  else if x = Fin.insertNth 2 true (w2V 0) then p (w2V 0)
  else if x = Fin.insertNth 2 true (w2V 1) then p (w2V 1)
  else if x = Fin.insertNth 2 true (w2V 2) then p (w2V 2)
  else if x = Fin.insertNth 2 true (w2V 3) then p (w2V 3)
  else if x = Fin.insertNth 2 true (w2V 4) then p (w2V 4)
  else if x = Fin.insertNth 2 true (w2V 5) then p (w2V 5)
  else if x = Fin.insertNth 0 false (lagW3 1) then p (w2V 2) + 1
  else if x = Fin.insertNth 0 false (singV 2) then
    -(p (lagW3 0) + kA + kB * (2 * p (w2V 2) + 1 - p (w2V 1))) / kC
  else 0

theorem pt2_agree (hC : kC ≠ 0) (p : Vertex 4 → K) (w : Vertex 4)
    (hw : w = singV 0 ∨ w = lagW3 0 ∨ ∃ k : Fin 6, w = w2V k) :
    eval (ofFun (pt2 kA kB kC p)) (psiPoly (ttStar kA kB kC kE) 2 w) = p w := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩
  · rw [eval_psiPoly_ofFun _ _ _ (by decide)]
    simp [pt2]
  · rw [eval_psiPoly_lagW3, eval_ttStar]
    simp (config := { decide := true }) only [lowZ_ofFun, pt2, ne_eq, ite_true, ite_false]
    field_simp
    ring
  · fin_cases k <;> rw [eval_psiPoly_ofFun _ _ _ (by decide)] <;>
      simp (config := { decide := true }) [pt2]

/-- The point for face `3`, as `pt2`. -/
def pt3 (kA kB kC : K) (p : Vertex 4 → K) (x : Vertex 5) : K :=
  if x = Fin.insertNth 3 true (singV 0) then p (singV 0)
  else if x = Fin.insertNth 3 true (w2V 0) then p (w2V 0)
  else if x = Fin.insertNth 3 true (w2V 1) then p (w2V 1)
  else if x = Fin.insertNth 3 true (w2V 2) then p (w2V 2)
  else if x = Fin.insertNth 3 true (w2V 3) then p (w2V 3)
  else if x = Fin.insertNth 3 true (w2V 4) then p (w2V 4)
  else if x = Fin.insertNth 3 true (w2V 5) then p (w2V 5)
  else if x = Fin.insertNth 0 false (lagW3 2) then p (w2V 2) - 1
  else if x = Fin.insertNth 0 false (singV 1) then
    -(p (lagW3 0) + kA + kB * (p (w2V 1) + 1)) / kC
  else 0

theorem pt3_agree (hC : kC ≠ 0) (p : Vertex 4 → K) (w : Vertex 4)
    (hw : w = singV 0 ∨ w = lagW3 0 ∨ ∃ k : Fin 6, w = w2V k) :
    eval (ofFun (pt3 kA kB kC p)) (psiPoly (ttStar kA kB kC kE) 3 w) = p w := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩
  · rw [eval_psiPoly_ofFun _ _ _ (by decide)]
    simp [pt3]
  · rw [eval_psiPoly_lagW3, eval_ttStar]
    simp (config := { decide := true }) only [lowZ_ofFun, pt3, ne_eq, ite_true, ite_false]
    field_simp
    ring
  · fin_cases k <;> rw [eval_psiPoly_ofFun _ _ _ (by decide)] <;>
      simp (config := { decide := true }) [pt3]

/-- The witness for `tt(Y_2) ≠ tt(Y_3)`: the value `1` at `{1}, {1,2}, {0,2,4}, {0,2,3}, {0,1,3}`,
`0` elsewhere. -/
def ptD (x : Vertex 5) : K :=
  if x = ![false, true, false, false, false] ∨ x = ![false, true, true, false, false] ∨
      x = ![true, false, true, false, true] ∨ x = ![true, false, true, true, false] ∨
      x = ![true, true, false, true, false] then 1 else 0

theorem eval_ttStar_diff_ptD :
    eval (ofFun ptD) (aeval (psiPoly (ttStar kA kB kC kE) 2) (ttStar kA kB kC kE) -
      aeval (psiPoly (ttStar kA kB kC kE) 3) (ttStar kA kB kC kE)) = -kC ^ 2 := by
  rw [map_sub, eval_aeval_eq, eval_aeval_eq, eval_ttStar, eval_ttStar]
  simp only [eval_psiPoly_lagW3, eval_ttStar]
  rw [eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide),
    eval_psiPoly_ofFun _ _ _ (by decide), eval_psiPoly_ofFun _ _ _ (by decide)]
  simp (config := { decide := true }) only [lowZ_ofFun, ptD, ne_eq, ite_true, ite_false]
  ring

/-- **`tt*` and `tt**` are not lower tops** (draft 2, Theorem 8, with the case `C ≠ 0`). Over an
infinite field, no multiaffine `R` with `Consistent5 (polyFn R)` and `c11 ≠ 0` has lower top
`-c10 / c11 = ttStar A B C E` (i.e. `c10 = -ttStar · c11`) with `C ≠ 0`; `A`, `B`, `E` are
arbitrary. No DPV hypothesis, no irreducibility and no degree bound on `c00`, `c01`. -/
theorem false_of_lowerTop_ttStar [Infinite K] (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) (h11 : botTopC11 R ≠ 0) (hC : kC ≠ 0)
    (htt : botTopC10 R = -ttStar kA kB kC kE * botTopC11 R) : False := by
  obtain ⟨p, hp⟩ := exists_eval_ne_zero h11
  set T := ttStar kA kB kC kE
  have hY2 := aeval_psiPoly_c11_ne_zero hMA h11 hC htt (a := ofFun (pt2 kA kB kC p)) hp 2
    (pt2_agree hC p)
  have hY3 := aeval_psiPoly_c11_ne_zero hMA h11 hC htt (a := ofFun (pt3 kA kB kC p)) hp 3
    (pt3_agree hC p)
  have hD : aeval (psiPoly T 2) T - aeval (psiPoly T 3) T ≠ 0 := by
    intro h0
    have h := eval_ttStar_diff_ptD (kA := kA) (kB := kB) (kC := kC) (kE := kE)
    rw [h0, map_zero] at h
    exact hC (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (neg_eq_zero.mp h.symm))
  have hP : (∏ m : Fin 5, lowSub m (botTopC11 R)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ lowSub_c11_ne_zero hMA h11 m
  have hG := mul_ne_zero (mul_ne_zero (mul_ne_zero hP hY2) hY3) hD
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hG
  simp only [map_mul, map_prod, map_sub, eval_aeval_eq, eval_lowSub] at ha
  have hgood : InfGood (polyFn R) a := (infGood_polyFn_iff hMA a).2 fun m h ↦ ha (by
    rw [Finset.prod_eq_zero (Finset.mem_univ m) h]; ring)
  have hx := translation_cross hMA hc (ttStar_hinv hMA htt) hgood 2 3
  rw [psiInf_eq_eval_psiPoly hMA htt hgood 2, psiInf_eq_eval_psiPoly hMA htt hgood 3, htt]
    at hx
  simp only [map_mul, map_neg] at hx
  apply ha
  linear_combination -(∏ m : Fin 5, eval (lowZ a m) (botTopC11 R)) * hx

/-- With `c10 = -T c11`, the Wronskian is `-(∂_w T) c11²`. -/
theorem ttWr_of_lowerTop {T : MvPolynomial (Vertex 4) K}
    (htt : botTopC10 R = -T * botTopC11 R) (w : Vertex 4) :
    ttWr R w = -(pderiv w T) * botTopC11 R ^ 2 := by
  rw [ttWr, htt, Derivation.leibniz, map_neg]
  simp only [smul_eq_mul]
  ring

theorem pderiv_singV3_ttStar_C_zero :
    pderiv (singV 3) (ttStar kA kB 0 kE) = 0 := by
  simp (config := { decide := true }) [ttStar, pderiv_X]

/-- **The DPV form, every parameter.** For a DPV polynomial `Q` in the cell `{1,2,3}` with
`r ≥ 2`, the lower top of `R = complementPoly Q` is not `ttStar A B C E` for any `A, B, C, E`
(in particular `tt**` with `C = 0`, `E ≠ 0` is included). For `C ≠ 0` this is
`false_of_lowerTop_ttStar` (when `c11 ≠ 0`); for `C = 0`, or `c11 = 0`, the lower top does not
depend on `singV 3` and `false_of_dpv_cell123_ttWr_cases` applies. -/
theorem false_of_dpv_lowerTop_ttStar [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (htt : botTopC10 (complementPoly Q) =
      -ttStar kA kB kC kE * botTopC11 (complementPoly Q)) : False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hC5 := dpvCandR h
  by_cases h11 : botTopC11 (complementPoly Q) = 0
  · refine false_of_dpv_cell123_ttWr_cases h hT hr (Or.inl ?_)
    rw [ttWr_of_lowerTop htt, h11]
    ring
  by_cases hC : kC = 0
  · subst hC
    refine false_of_dpv_cell123_ttWr_cases h hT hr (Or.inl ?_)
    rw [ttWr_of_lowerTop htt, pderiv_singV3_ttStar_C_zero]
    ring
  exact false_of_lowerTop_ttStar hC5.multiAffine hC5.consistent h11 hC htt

end TtStar

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
