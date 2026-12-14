module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift

/-!
# World II, Subcase S2, Case (A): Exact `FlatPropBot` Dichotomy (`World2S2FlatBotDichotomy`)

In `HypWorldIIS2FifthFlatPropBotPerturbed` (and `HypWorldIIS2FifthFlatPropBotStrong`), the
proportional-bottom identity says that at every `GenericPoleTriple Q x₀ x₁ x₂`, every `x₃ : K`,
and every `y : Fin 4 → K`:

$$\beta(x_1, x_2, x_3) \cdot \mathrm{topA}_Q(x_0, x_1, x_2)(y)
  = \alpha(x_1, x_2, x_3) \cdot \mathrm{topB}_Q(x_0, x_1, x_2)(y).$$

Because `topA Q x₀ x₁ x₂` and `topB Q x₀ x₁ x₂` do **not** depend on `x₃`, differentiating in `x₃`
yields an exact, unconditional dichotomy over ANY infinite field `K` (no `[CharZero K]` needed!):

1. **`flatPropBot_wronskian2_or_topAB_zero`:**
   Either **`wronskian2 Q = 0`** (so the layered top solve `φ(x₂, x₃)` is independent of `x₃` and
   `∑_{|v|=3} G_v = 0`), **OR** **`topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0`** identically on `K⁴`
   at every `GenericPoleTriple Q x₀ x₁ x₂` (so `Q(ψ(x₁, x₂); x₁⁴; x₂⁶; y; z) = 0` for all `y ∈ K⁴`
   and `z ∈ K`, i.e., both `topA` and `topB` vanish identically along the entire pole locus on `K⁴`).
2. **`HypWorldIIS2FifthFlatPropBotW2Zero` & `HypWorldIIS2FifthFlatPropBotPoleVanish`:**
   Strictly narrower split of `HypWorldIIS2FifthFlatPropBotPerturbed` (and hence
   `HypWorldIIS2FifthFlatPropBotStrong` and `HypWorldIIS2FifthFlatPropBot`) into these two
   explicit sub-residuals.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

variable {K : Type*} [Field K]

/-! ### 1. Univariate `x₃`-slice derivative helper -/

private def slice2Poly (x₁ x₂ : K) (F : MvPolynomial (Fin 3) K) : Polynomial K :=
  aeval (![Polynomial.C x₁, Polynomial.C x₂, Polynomial.X] : Fin 3 → Polynomial K) F

private theorem eval_slice2Poly (x₁ x₂ : K) (F : MvPolynomial (Fin 3) K) (t : K) :
    (slice2Poly x₁ x₂ F).eval t = eval ![x₁, x₂, t] F := by
  unfold slice2Poly
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    fin_cases i <;> simp

private theorem deriv_slice2Poly (x₁ x₂ : K) (F : MvPolynomial (Fin 3) K) :
    (slice2Poly x₁ x₂ F).derivative = slice2Poly x₁ x₂ (pderiv 2 F) := by
  unfold slice2Poly
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, ih, Derivation.leibniz,
      pderiv_X, smul_eq_mul, map_add]
    fin_cases i
    · simp [Polynomial.derivative_C]; ring
    · simp [Polynomial.derivative_C]; ring
    · simp [Polynomial.derivative_X]; ring

private theorem wronskian2_eval_zero_of_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {x₁ x₂ : K}
    (hcross : ∀ t s : K,
      eval ![x₁, x₂, t] (allDegAlpha Q) * eval ![x₁, x₂, s] (allDegBeta Q) =
        eval ![x₁, x₂, t] (allDegBeta Q) * eval ![x₁, x₂, s] (allDegAlpha Q)) (t : K) :
    eval ![x₁, x₂, t] (wronskian2 Q) = 0 := by
  set p : Polynomial K := slice2Poly x₁ x₂ (allDegAlpha Q)
  set q : Polynomial K := slice2Poly x₁ x₂ (allDegBeta Q)
  have hpoly : Polynomial.C (p.eval t) * q = Polynomial.C (q.eval t) * p := by
    refine Polynomial.funext fun s ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, p, q, eval_slice2Poly]
    exact hcross t s
  have hder := congrArg Polynomial.derivative hpoly
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] at hder
  have hev := congrArg (Polynomial.eval t) hder
  simp only [Polynomial.eval_mul, Polynomial.eval_C, p, q, deriv_slice2Poly, eval_slice2Poly] at hev
  unfold wronskian2
  rw [map_sub, map_mul, map_mul]
  exact sub_eq_zero.mpr hev

/-! ### 2. Polynomial packaging on `(x₀, x₁, x₂, x₃)` and exact dichotomy -/

private def topAEvalPoly4 (Q : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  aeval (Sum.elim (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K) (fun n ↦ C (y n)))
    (topAPoly Q)

private def topBEvalPoly4 (Q : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  aeval (Sum.elim (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K) (fun n ↦ C (y n)))
    (topBPoly Q)

private def liftWronskian2Poly4 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  aeval (![X 1, X 2, X 3] : Fin 3 → MvPolynomial (Fin 4) K) (wronskian2 Q)

private theorem eval_topAEvalPoly4 (Q : MvPolynomial (Vertex 4) K) (y : Fin 4 → K)
    (x₀ x₁ x₂ x₃ : K) :
    eval ![x₀, x₁, x₂, x₃] (topAEvalPoly4 Q y) = eval y (topA Q x₀ x₁ x₂) := by
  rw [topAEvalPoly4, eval_aeval_eq]
  have hfun : (fun i : Fin 3 ⊕ Fin 4 ↦
      eval ![x₀, x₁, x₂, x₃] (Sum.elim (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K)
        (fun n ↦ C (y n)) i)) = Sum.elim ![x₀, x₁, x₂] y := by
    funext i; cases i with
    | inl j => fin_cases j <;> simp
    | inr n => simp
  rw [hfun, eval_topAPoly]; rfl

private theorem eval_topBEvalPoly4 (Q : MvPolynomial (Vertex 4) K) (y : Fin 4 → K)
    (x₀ x₁ x₂ x₃ : K) :
    eval ![x₀, x₁, x₂, x₃] (topBEvalPoly4 Q y) = eval y (topB Q x₀ x₁ x₂) := by
  rw [topBEvalPoly4, eval_aeval_eq]
  have hfun : (fun i : Fin 3 ⊕ Fin 4 ↦
      eval ![x₀, x₁, x₂, x₃] (Sum.elim (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K)
        (fun n ↦ C (y n)) i)) = Sum.elim ![x₀, x₁, x₂] y := by
    funext i; cases i with
    | inl j => fin_cases j <;> simp
    | inr n => simp
  rw [hfun, eval_topBPoly]; rfl

private theorem eval_liftWronskian2Poly4 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) :
    eval ![x₀, x₁, x₂, x₃] (liftWronskian2Poly4 Q) = eval ![x₁, x₂, x₃] (wronskian2 Q) := by
  rw [liftWronskian2Poly4, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f (wronskian2 Q)) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- **Exact `FlatPropBot` Dichotomy** over ANY infinite field `K`:
if `allDegAlpha Q ≠ 0` and `β(x₁, x₂, x₃) * topA(x₀, x₁, x₂)(y) = α(x₁, x₂, x₃) * topB(x₀, x₁, x₂)(y)`
at every `GenericPoleTriple Q x₀ x₁ x₂`, every `x₃`, and every `y : Fin 4 → K`, then EITHER
`wronskian2 Q = 0`, OR `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` at every `GenericPoleTriple`! -/
theorem flatPropBot_wronskian2_or_topAB_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) :
    wronskian2 Q = 0 ∨
      ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
        topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0 := by
  by_cases hW2_pole : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      eval ![x₀, x₁, x₂, x₃] (liftWronskian2Poly4 Q) = 0
  · left
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    set x₀ : K := -eval ![u 0, u 1, u 2] (allDegGamma Q) / eval ![u 0, u 1, u 2] (allDegAlpha Q)
    have hu_eq : ![u 0, u 1, u 2] = u := by funext i; fin_cases i <;> rfl
    have hαu : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by rwa [hu_eq]
    have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
      refine ⟨u 2, hαu, ?_⟩
      dsimp only [x₀]
      rw [div_mul_cancel₀ _ hαu]
      ring
    have h0 := hW2_pole x₀ (u 0) (u 1) (u 2) hgen
    rwa [eval_liftWronskian2Poly4, hu_eq] at h0
  · right
    have hprodA (y : Fin 4 → K) : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] (topAEvalPoly4 Q y) *
          eval ![x₀, x₁, x₂, x₃] (liftWronskian2Poly4 Q) = 0 := by
      intro x₀ x₁ x₂ x₃ hgen
      rw [eval_topAEvalPoly4, eval_liftWronskian2Poly4]
      by_cases hA : eval y (topA Q x₀ x₁ x₂) = 0
      · rw [hA, zero_mul]
      · rw [mul_eq_zero]; right
        refine wronskian2_eval_zero_of_cross (fun t s ↦ ?_) x₃
        have ht := hbot x₀ x₁ x₂ t hgen y
        have hs := hbot x₀ x₁ x₂ s hgen y
        have hmul : (eval ![x₁, x₂, t] (allDegAlpha Q) * eval ![x₁, x₂, s] (allDegBeta Q) -
            eval ![x₁, x₂, t] (allDegBeta Q) * eval ![x₁, x₂, s] (allDegAlpha Q)) *
            eval y (topA Q x₀ x₁ x₂) = 0 := by
          linear_combination eval ![x₁, x₂, t] (allDegAlpha Q) * hs -
            eval ![x₁, x₂, s] (allDegAlpha Q) * ht
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hA)
    have hprodB (y : Fin 4 → K) : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] (topBEvalPoly4 Q y) *
          eval ![x₀, x₁, x₂, x₃] (liftWronskian2Poly4 Q) = 0 := by
      intro x₀ x₁ x₂ x₃ hgen
      rw [eval_topBEvalPoly4, eval_liftWronskian2Poly4]
      by_cases hB : eval y (topB Q x₀ x₁ x₂) = 0
      · rw [hB, zero_mul]
      · rw [mul_eq_zero]; right
        refine wronskian2_eval_zero_of_cross (fun t s ↦ ?_) x₃
        have ht := hbot x₀ x₁ x₂ t hgen y
        have hs := hbot x₀ x₁ x₂ s hgen y
        have hmul : (eval ![x₁, x₂, t] (allDegAlpha Q) * eval ![x₁, x₂, s] (allDegBeta Q) -
            eval ![x₁, x₂, t] (allDegBeta Q) * eval ![x₁, x₂, s] (allDegAlpha Q)) *
            eval y (topB Q x₀ x₁ x₂) = 0 := by
          linear_combination eval ![x₁, x₂, t] (allDegBeta Q) * hs -
            eval ![x₁, x₂, s] (allDegBeta Q) * ht
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hB)
    intro x₀ x₁ x₂ hgen
    constructor
    · refine MvPolynomial.funext fun y ↦ ?_
      rw [map_zero]
      have hA0 := (genericPole_eval_eq_zero_or_of_mul (P := Q) (topAEvalPoly4 Q y)
        (liftWronskian2Poly4 Q) (hprodA y)).resolve_right hW2_pole x₀ x₁ x₂ 0 hgen
      rwa [eval_topAEvalPoly4] at hA0
    · refine MvPolynomial.funext fun y ↦ ?_
      rw [map_zero]
      have hB0 := (genericPole_eval_eq_zero_or_of_mul (P := Q) (topBEvalPoly4 Q y)
        (liftWronskian2Poly4 Q) (hprodB y)).resolve_right hW2_pole x₀ x₁ x₂ 0 hgen
      rwa [eval_topBEvalPoly4] at hB0

/-! ### 3. Narrower split of `HypWorldIIS2FifthFlatPropBotPerturbed` -/

/-- Branch 1 of `FlatPropBot`: `wronskian2 Q = 0` (`φ = φ(x₂)` is independent of `x₃`, so
`∑_{|v|=3} G_v = 0`). -/
def HypWorldIIS2FifthFlatPropBotW2Zero (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    wronskian2 Q = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) →
    S2ZClosureBlockedPerturbed Q →
    False

/-- Branch 2 of `FlatPropBot`: `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` identically on `K⁴` at
every `GenericPoleTriple Q x₀ x₁ x₂` (so `Q(ψ(x₁, x₂); x₁⁴; x₂⁶; y; z) = 0` for all `y, z`). -/
def HypWorldIIS2FifthFlatPropBotPoleVanish (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    False

theorem hypWorldIIS2FifthFlatPropBotPerturbed_of_dichotomy [Infinite K]
    (h1 : HypWorldIIS2FifthFlatPropBotW2Zero K)
    (h2 : HypWorldIIS2FifthFlatPropBotPoleVanish K) :
    HypWorldIIS2FifthFlatPropBotPerturbed K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot hS2Z
  rcases flatPropBot_wronskian2_or_topAB_zero hα hbot with hW2 | hvan
  · exact h1 Q hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hprop hbot hS2Z
  · exact h2 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hvan hS2Z

theorem hypWorldIIS2FifthFlatPropBotStrong_of_dichotomy [IsAlgClosed K] [CharZero K]
    (h1 : HypWorldIIS2FifthFlatPropBotW2Zero K)
    (h2 : HypWorldIIS2FifthFlatPropBotPoleVanish K) :
    HypWorldIIS2FifthFlatPropBotStrong K :=
  hypWorldIIS2FifthFlatPropBotStrong_of_perturbed
    (hypWorldIIS2FifthFlatPropBotPerturbed_of_dichotomy h1 h2)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
