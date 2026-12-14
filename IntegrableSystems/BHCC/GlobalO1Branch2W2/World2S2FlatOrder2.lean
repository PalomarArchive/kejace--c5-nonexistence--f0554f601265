module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorResidual

/-!
# World II, Subcase S2, case (A): the order-2 blow-up at generic pole triples (lane S2X)

**Subcase S2 is OPEN.** This module reduces case (A) of the fifth split
(`HypWorldIIS2FifthFlat`) to case (T) (`HypWorldIIS2FifthTop`) and a strictly narrower residual.

Case (A) says that at every generic pole triple `(x₀, x₁, x₂)` the weight-3 parts of `∇(∂_top Q)`
and `∇(Q|_{top = 0})` vanish at every layered point `(x₀, x₁, x₂, x₃)`. In terms of the weight-3
restrictions `topA Q x₀ x₁ x₂`, `topB Q x₀ x₁ x₂ ∈ K[y₀, y₁, y₂, y₃]` (multiaffine), this says
that both vanish to second order along the whole diagonal `y = t·(1,1,1,1)`. Such a multiaffine
polynomial lies in the span of the two cross forms `(y₀ − y₁)(y₂ − y₃)` and `(y₀ − y₂)(y₁ − y₃)`
(`eq_span_b1_b2_of_diagTaylor1_eq_zero`, level-ideal track). So:

* `topPropAt_of_poleTriple_of_order2`: at a pole triple where `topA` and `topB` vanish to order 2
  on the diagonal and their coordinate vectors in this span are linearly independent, the weight-3
  perturbation of the five-cube at order `ε²` gives lower-face limits whose five values are
  algebraically independent (`algIndep_w3_order2`), and the cross identities of the upper faces give
  `TopPropAt Q x₁ x₂ x₃` for every `x₃`. This is the pointwise core of
  `GlobalO1LevelIdeal.topAB_proportional_of_orderTwo` without the hypothesis `layerPoly = 0`.
* `topPropAt_all_of_flat_of_not_prop`: in World II, under case (A), if at one generic pole triple
  `topA` and `topB` are not proportional, then `TopPropAt Q p q r` holds at every triple (density
  over the generic pole family, `topSlotPropAt_all_of_genericPole`).
* `HypWorldIIS2FifthFlatProp` (**OPEN**, strictly narrower than `HypWorldIIS2FifthFlat`): case (A)
  and, at every generic pole triple, `topB` and `topA` are proportional on all of `K⁴`.
* `hypWorldIIS2FifthFlat_of_top_of_flatProp`: `HypWorldIIS2FifthTop K → HypWorldIIS2FifthFlatProp K →
  HypWorldIIS2FifthFlat K`.
* `hypWorldIIS2_of_sing_poleLine_flatProp`: `HypWorldIIS2` from `HypWorldIIS2FifthSing`,
  `HypWorldIIS2FifthTopPoleLine` and `HypWorldIIS2FifthFlatProp`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

variable {K : Type*} [Field K]

/-- **Order-2 blow-up at one pole triple.** Let `P` be multiaffine with vanishing cross polynomials
`crossPoly4 (polyFn P) i 0`, and let `(x₀, x₁, x₂)` be a pole triple at which `topA P x₀ x₁ x₂` and
`topB P x₀ x₁ x₂` vanish to order 2 along the whole diagonal. If the `2 × 2` determinant of their
`{0, 2}` and `{0, 1}` coefficients is nonzero, then `TopPropAt P x₁ x₂ x₃` for every `x₃`. -/
theorem topPropAt_of_poleTriple_of_order2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ : K} (hpole : PoleTriple P x₀ x₁ x₂)
    (hA1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topA P x₀ x₁ x₂) m = 0)
    (hB1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topB P x₀ x₁ x₂) m = 0)
    (hdet : (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) -
      (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) ≠ 0)
    (x₃ : K) : TopPropAt P x₁ x₂ x₃ := by
  classical
  have hA_span : topA P x₀ x₁ x₂ =
      C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) hpole.1 hA1
  have hB_span : topB P x₀ x₁ x₂ =
      C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂) hpole.2 hB1
  set p₁ := (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set p₂ := (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  set q₁ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set q₂ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C p₁ * b1Face j + C p₂ * b2Face j
  let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C q₁ * b1Face j + C q₂ * b2Face j
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    have hp1 : p₁ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 1 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) h0
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h01 : edge5Of j 0 ≠ edge5Of j 1 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h21 : edge5Of j 2 ≠ edge5Of j 1 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h23 : edge5Of j 2 ≠ edge5Of j 3 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h01, h03, h21, h23, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    have hp2 : p₂ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 2 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) h0
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h02 : edge5Of j 0 ≠ edge5Of j 2 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h12 : edge5Of j 1 ≠ edge5Of j 2 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      have h13 : edge5Of j 1 ≠ edge5Of j 3 := fun h ↦
        absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h02, h03, h12, h13, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    exact hdet (by rw [hp1, hp2]; ring)
  unfold TopPropAt
  refine proportional_of_algIndep_cross hpa_ne (algIndep_w3_order2 hdet) fun u hu ↦ ?_
  have hA_exp (j : Fin 5) : ∃ qA : Polynomial K, qA.eval 0 = eval u (pa j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) =
        ε ^ 2 * qA.eval ε := by
    refine ⟨Polynomial.C (eval u (pa j)), by simp, fun ε ↦ ?_⟩
    rw [Polynomial.eval_C, hA_span, map_add, map_mul, map_mul, eval_C, eval_C,
      eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
    simp only [pa, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face]
    ring
  have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P x₀ x₁ x₂) =
        ε ^ 2 * qB.eval ε := by
    refine ⟨Polynomial.C (eval u (pb j)), by simp, fun ε ↦ ?_⟩
    rw [Polynomial.eval_C, hB_span, map_add, map_mul, map_mul, eval_C, eval_C,
      eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
    simp only [pb, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face]
    ring
  exact crossPoly4_w3_limit hMA hcross x₀ x₁ x₂ x₃ u 2
    (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4

/-- At a pole triple where `topA`, `topB` vanish to order 2 on the diagonal and the `2 × 2`
determinant of their coordinates vanishes, `topB` and `topA` are proportional on `K⁴`. -/
theorem topAB_prop_of_order2_det_eq_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ : K} (hpole : PoleTriple P x₀ x₁ x₂)
    (hA1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topA P x₀ x₁ x₂) m = 0)
    (hB1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topB P x₀ x₁ x₂) m = 0)
    (hdet : (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) -
      (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) = 0)
    (y w : Fin 4 → K) :
    eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂) := by
  have hA_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂)
    hpole.1 hA1
  have hB_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂)
    hpole.2 hB1
  rw [hB_span, hA_span]
  simp only [map_add, map_mul, eval_C]
  linear_combination
    -(eval y (b1Poly : MvPolynomial (Fin 4) K) * eval w (b2Poly : MvPolynomial (Fin 4) K) -
      eval w (b1Poly : MvPolynomial (Fin 4) K) * eval y (b2Poly : MvPolynomial (Fin 4) K)) * hdet

/-- The order-2 determinant as a polynomial in `(x₀, x₁, x₂)`. -/
private def order2Det (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  topAB1CoeffPoly P * topBB2CoeffPoly P - topAB2CoeffPoly P * topBB1CoeffPoly P

private theorem eval_order2Det {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) :
    eval ![x₀, x₁, x₂] (order2Det P) =
      (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) -
        (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1}) * (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2}) := by
  simp only [order2Det, map_sub, map_mul, eval_topAB1CoeffPoly hMA, eval_topAB2CoeffPoly hMA,
    eval_topBB1CoeffPoly hMA, eval_topBB2CoeffPoly hMA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Case (A) gives order-2 vanishing of `topA`, `topB` on the diagonal at generic pole triples. -/
theorem diagTaylor1Vec_eq_zero_of_flat {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ : K}
    (hflat : ∀ x₃ : K, ∀ n : Fin 4,
      layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = 0) :
    (∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topA P x₀ x₁ x₂) m = 0) ∧
      ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topB P x₀ x₁ x₂) m = 0 :=
  ⟨fun t m ↦ (layeredGradA_lagW3 hMA x₀ x₁ x₂ t m) ▸ (hflat t m).1,
    fun t m ↦ (layeredGradB_lagW3 hMA x₀ x₁ x₂ t m) ▸ (hflat t m).2⟩

/-- **Case (A) outside the proportional stratum gives case (T).** In World II, if case (A) holds
and at one generic pole triple `topB` and `topA` are not proportional, then `TopPropAt P p q r`
holds at every triple. -/
theorem topPropAt_all_of_flat_of_not_prop [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hnot : ¬ ∀ x₀ x₁ x₂ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
        eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂))
    (p q r : K) : TopPropAt P p q r := by
  classical
  push Not at hnot
  obtain ⟨x₀, x₁, x₂, hgen, y, w, hne⟩ := hnot
  obtain ⟨hA1, hB1⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat x₀ x₁ x₂ · hgen)
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  have hdet : eval ![x₀, x₁, x₂] (order2Det P) ≠ 0 := by
    rw [eval_order2Det hMA]
    exact fun h0 ↦ hne (topAB_prop_of_order2_det_eq_zero hMA hpole hA1 hB1 h0 y w)
  let M : MvPolynomial (Fin 4) K := rename Fin.castSucc (order2Det P)
  have evM : ∀ z₀ z₁ z₂ z₃ : K, eval ![z₀, z₁, z₂, z₃] M = eval ![z₀, z₁, z₂] (order2Det P) := by
    intro z₀ z₁ z₂ z₃
    have hcomp : ((![z₀, z₁, z₂, z₃] : Fin 4 → K) ∘ Fin.castSucc) = ![z₀, z₁, z₂] := by
      funext i; fin_cases i <;> rfl
    simp only [M, eval_rename, hcomp]
  have hM : ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M ≠ 0 →
      ∀ m : Fin 4, TopSlotPropAt P z₁ z₂ z₃ m := by
    intro z₀ z₁ z₂ z₃ hz hMz m
    rw [evM, eval_order2Det hMA] at hMz
    obtain ⟨hzA, hzB⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat z₀ z₁ z₂ · hz)
    exact (topPropAt_of_poleTriple_of_order2 hMA hcross
      (poleTriple_of_genericPoleTriple hMA hΔ hW0R hz) hzA hzB hMz z₃).topSlotPropAt m
  refine topPropAt_of_topSlotPropAt fun m ↦ ?_
  exact topSlotPropAt_all_of_genericPole m M (fun z₀ z₁ z₂ z₃ hz hMz ↦ hM z₀ z₁ z₂ z₃ hz hMz m)
    (x₃ := 0) hgen (by rw [evM]; exact hdet) p q r

/-- **OPEN residual of S2, case (A), proportional stratum.** `Q` is in S2 and in case (A), and at
every generic pole triple `topB Q x₀ x₁ x₂` and `topA Q x₀ x₁ x₂` are proportional on `K⁴`
(both lie in the span of `(y₀ − y₁)(y₂ − y₃)`, `(y₀ − y₂)(y₁ − y₃)` with proportional
coordinates). Strictly narrower than `HypWorldIIS2FifthFlat`. -/
def HypWorldIIS2FifthFlatProp (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    False

/-- **Case (A) of S2 reduced to case (T) and the proportional stratum.** -/
theorem hypWorldIIS2FifthFlat_of_top_of_flatProp [IsAlgClosed K] [CharZero K]
    (hT : HypWorldIIS2FifthTop K) (hP : HypWorldIIS2FifthFlatProp K) :
    HypWorldIIS2FifthFlat K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i 0
  by_cases hprop : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)
  · exact hP Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop
  · have hTop := topPropAt_all_of_flat_of_not_prop hC.multiAffine hcross hΔ hW0R hflat hprop
    exact hT Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hTop
      (wronskian2_eq_zero_of_topPropAt hC.multiAffine hTop)

/-- `HypWorldIIS2` from the residuals (G), the (T)-pole-line residual and the proportional stratum
of (A). -/
theorem hypWorldIIS2_of_sing_poleLine_flatProp [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSing K) (hPL : HypWorldIIS2FifthTopPoleLine K)
    (hP : HypWorldIIS2FifthFlatProp K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_sing_flat_poleLine hG
    (hypWorldIIS2FifthFlat_of_top_of_flatProp (hypWorldIIS2FifthTop_of_sing_of_poleLine hG hPL) hP)
    hPL

end IntegrableSystems.BHCC.GlobalO1Branch2W2
