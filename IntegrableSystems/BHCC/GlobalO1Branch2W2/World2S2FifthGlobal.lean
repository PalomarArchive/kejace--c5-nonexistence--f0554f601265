module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2PoleLine

/-!
# World II: the fifth split in global form (lane L7i)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`. It turns the pointwise fifth
split of lane L7h (`topSlotPropAt_all_or_weight2_degenerate`) into a global trichotomy and into a
split of S2 into three named residual statements.

Let `P` be multiaffine with all cross polynomials `crossPoly4 (polyFn P) i j` zero, `allDegDisc P = 0`
and `wronskian0 (complementPoly P) = 0` (World II; `P` need not be in S2). Write
`DA = layeredGradA P x₀ x₁ x₂ x₃`, `DB = layeredGradB P x₀ x₁ x₂ x₃` at a generic pole triple
`(x₀, x₁, x₂)` and a weight-3 value `x₃`.

* `topPropAt_of_topSlotPropAt`: slot independence for all four slots at a triple gives
  `TopPropAt` at that triple.
* `wronskian2_eq_zero_of_topPropAt`: `TopPropAt` at every triple gives `wronskian2 P = 0`
  (the layered top solve `φ` does not depend on the weight-3 value).
* `genericPole_eval_eq_zero_or_of_mul`: a product of two polynomial functions that vanishes on the
  generic pole family has a factor that vanishes on the family.
* `fifth_split_global`: **(T)** `TopPropAt P p q r` at every triple, or **(G)** the weight-2 part
  of `DA bot · DB − DB bot · DA` vanishes at every generic pole point, or **(A)** the weight-3 parts
  of `DA` and `DB` vanish at every generic pole point.
* `gradZero_or_flat_of_wronskian2_ne_zero`: if `wronskian2 P ≠ 0` (for example in the stratum
  `(1,1)`), then (G) or (A).
* `hypWorldIIS2_of_fifth_split`: `HypWorldIIS2` follows from the three residuals
  `HypWorldIIS2FifthTop`, `HypWorldIIS2FifthSing`, `HypWorldIIS2FifthFlat`. All three are open.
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

section TopOfSlots

variable {K : Type*} [Field K]

/-- The restriction of a polynomial to the line `s ↦ a + s b`, as a polynomial in `s`. -/
private theorem exists_linePoly_fg {σ : Type*} (F : MvPolynomial σ K) (a b : σ → K) :
    ∃ q : Polynomial K, ∀ s : K, q.eval s = eval (fun i ↦ a i + s * b i) F := by
  refine ⟨aeval (fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) F, fun s ↦ ?_⟩
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, ih]

/-- **All four slots give proportionality.** If the top solve on the profile `(x₁, x₂, x₃)` does
not depend on any of its four weight-3 values, then `topB P x₁ x₂ x₃` and `topA P x₁ x₂ x₃` are
proportional on `K⁴`. -/
theorem topPropAt_of_topSlotPropAt [Infinite K] {P : MvPolynomial (Vertex 4) K} {x₁ x₂ x₃ : K}
    (h : ∀ m : Fin 4, TopSlotPropAt P x₁ x₂ x₃ m) : TopPropAt P x₁ x₂ x₃ := by
  classical
  unfold TopPropAt
  set A := topA P x₁ x₂ x₃ with hAdef
  set B := topB P x₁ x₂ x₃ with hBdef
  by_cases hA0 : A = 0
  · intro y w
    simp [hA0]
  obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, eval z A ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hA0 (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ k : ℕ, k ≤ 4 → ∀ y w : Fin 4 → K, (∀ i : Fin 4, k ≤ i.val → y i = w i) →
      eval y B * eval w A = eval w B * eval y A := by
    intro k
    induction k with
    | zero =>
      intro _ y w hyw
      have hyw' : y = w := funext fun i ↦ hyw i (Nat.zero_le _)
      rw [hyw']
    | succ k ih =>
      intro hk y w hyw
      have ihk := ih (by omega)
      let m : Fin 4 := ⟨k, by omega⟩
      obtain ⟨qAy, hqAy⟩ := exists_linePoly_fg A y (fun i ↦ z i - y i)
      obtain ⟨qBy, hqBy⟩ := exists_linePoly_fg B y (fun i ↦ z i - y i)
      obtain ⟨qAw, hqAw⟩ := exists_linePoly_fg A w (fun i ↦ z i - w i)
      obtain ⟨qBw, hqBw⟩ := exists_linePoly_fg B w (fun i ↦ z i - w i)
      obtain ⟨qA', hqA'⟩ := exists_linePoly_fg A (update y m (w m))
        (fun i ↦ z i - update y m (w m) i)
      have hprod : qA' * (qBy * qAw - qBw * qAy) = 0 := by
        refine Polynomial.funext fun s ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_zero, hqAy, hqBy,
          hqAw, hqBw, hqA']
        set ys : Fin 4 → K := fun i ↦ y i + s * (z i - y i) with hys
        set ws : Fin 4 → K := fun i ↦ w i + s * (z i - w i) with hws
        have hy' : (fun i ↦ update y m (w m) i + s * (z i - update y m (w m) i)) =
            update ys m (ws m) := by
          funext i
          by_cases him : i = m
          · subst him
            simp [hws]
          · simp [update_of_ne him, hys]
        rw [hy']
        have h1 := ihk (update ys m (ws m)) ws (fun i hi ↦ by
          by_cases him : i = m
          · subst him
            simp
          · rw [update_of_ne him]
            have hne : i.val ≠ k := fun hik ↦ him (Fin.ext hik)
            have hge : k + 1 ≤ i.val := by omega
            simp only [hys, hws, hyw i hge])
        have h2 := h m ys (ws m)
        linear_combination (-(eval ws A)) * h2 + (eval ys A) * h1
      have hqA'ne : qA' ≠ 0 := by
        intro h0
        have h1 := hqA' 1
        rw [h0, Polynomial.eval_zero] at h1
        have hz1 : (fun i ↦ update y m (w m) i + 1 * (z i - update y m (w m) i)) = z := by
          funext i
          ring
        rw [hz1] at h1
        exact hz h1.symm
      have hD := (mul_eq_zero.mp hprod).resolve_left hqA'ne
      have hD0 := congrArg (Polynomial.eval 0) hD
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_zero, hqAy, hqBy,
        hqAw, hqBw] at hD0
      have hy0 : (fun i ↦ y i + 0 * (z i - y i)) = y := by
        funext i
        ring
      have hw0 : (fun i ↦ w i + 0 * (z i - w i)) = w := by
        funext i
        ring
      rw [hy0, hw0] at hD0
      exact sub_eq_zero.mp hD0
  intro y w
  exact key 4 le_rfl y w (fun i hi ↦ absurd i.isLt (by omega))

end TopOfSlots

section Wronskian2

variable {K : Type*} [Field K]

private theorem eval_allDegA_fg (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_fg (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_aeval_poly_fg {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

/-- If two polynomials in three variables satisfy the cross identity along the last variable,
their Wronskian in the last variable vanishes. -/
private theorem wronskian_of_line_cross_fg [Infinite K] {α β : MvPolynomial (Fin 3) K}
    (hcr : ∀ (x : Fin 3 → K) (t s : K),
      eval (update x 2 t) β * eval (update x 2 s) α =
        eval (update x 2 s) β * eval (update x 2 t) α) :
    α * pderiv 2 β - β * pderiv 2 α = 0 := by
  classical
  refine MvPolynomial.funext fun x ↦ ?_
  let lineMap : Fin 3 → Polynomial K :=
    fun i ↦ if i = 2 then Polynomial.X else Polynomial.C (x i)
  have hp_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval lineMap G).eval t = eval (update x 2 t) G := by
    rw [eval_aeval_poly_fg]
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    by_cases hik : i = 2 <;> simp [lineMap, hik, update]
  have hp_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval lineMap G).derivative = aeval lineMap (pderiv 2 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hik : i = 2
      · subst hik; simp [lineMap]; ring
      · simp [lineMap, hik]; ring
  set pα : Polynomial K := aeval lineMap α with hpα
  set pβ : Polynomial K := aeval lineMap β with hpβ
  have hW : pα * pβ.derivative - pβ * pα.derivative = 0 := by
    by_cases hpα0 : pα = 0
    · rw [hpα0]
      simp
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, pα.eval t₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hpα0 (Polynomial.funext fun s ↦ by rw [hcon s, Polynomial.eval_zero])
    have hβ : pβ = Polynomial.C (pβ.eval t₀ / pα.eval t₀) * pα := by
      refine Polynomial.funext fun s ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_eq_mul_div, eq_div_iff ht₀]
      have h := hcr x s t₀
      rw [← hp_eval β s, ← hp_eval α t₀, ← hp_eval β t₀, ← hp_eval α s] at h
      exact h
    rw [hβ, Polynomial.derivative_mul, Polynomial.derivative_C]
    ring
  have hev := congrArg (Polynomial.eval (x 2)) hW
  rw [hp_deriv α, hp_deriv β] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hpα, hpβ, hp_eval,
    update_eq_self] at hev
  simpa only [map_sub, map_mul, map_zero] using hev

/-- **`TopPropAt` everywhere gives `W₂ = 0`.** If `topB P p q r` and `topA P p q r` are
proportional for every triple, the layered top solve does not depend on the weight-3 value:
`wronskian2 P = 0`. -/
theorem wronskian2_eq_zero_of_topPropAt [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h : ∀ p q r : K, TopPropAt P p q r) : wronskian2 P = 0 := by
  unfold wronskian2
  refine wronskian_of_line_cross_fg fun x t s ↦ ?_
  have hup (c : K) : update x 2 c = ![x 0, x 1, c] := by
    funext i; fin_cases i <;> simp [update]
  rw [hup, hup]
  have key (p : K) := allDegB_mul_allDegA_comm_of_topPropAt hMA (h p (x 0) (x 1)) t s
  have e0 := key 0
  have e1 := key 1
  have e2 := key (-1)
  simp only [eval_allDegA_fg, eval_allDegB_fg] at e0 e1 e2
  have h2 : (2 : K) * (eval ![x 0, x 1, t] (allDegBeta P) * eval ![x 0, x 1, s] (allDegAlpha P) -
      eval ![x 0, x 1, s] (allDegBeta P) * eval ![x 0, x 1, t] (allDegAlpha P)) = 0 := by
    linear_combination e1 + e2 - 2 * e0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

end Wronskian2

section GenericPoleProduct

variable {K : Type*} [Field K]

/-- Clearing the denominator of the substitution `x₀ = num / den` in a polynomial in
`(x₀, x₁, x₂, x₃)`; the new variables are `p = (x₁, x₂, x₃, t₀)`. (A public copy of the private
lemmas of lanes L7g and L7h.) -/
theorem exists_clear_den_genericPole (M num den : MvPolynomial (Fin 4) K) :
    ∃ (N : MvPolynomial (Fin 4) K) (D : ℕ), ∀ p : Fin 4 → K, eval p den ≠ 0 →
      eval p N = eval p den ^ D * eval ![eval p num / eval p den, p 0, p 1, p 2] M := by
  induction M using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun p _ ↦ by simp⟩
  | add M₁ M₂ h₁ h₂ =>
    obtain ⟨N₁, D₁, h₁⟩ := h₁
    obtain ⟨N₂, D₂, h₂⟩ := h₂
    refine ⟨N₁ * den ^ D₂ + N₂ * den ^ D₁, D₁ + D₂, fun p hp ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, h₁ p hp, h₂ p hp]
    ring
  | mul_X M i ih =>
    obtain ⟨N, D, h⟩ := ih
    refine ⟨N * (![num, X 0 * den, X 1 * den, X 2 * den] : Fin 4 → MvPolynomial (Fin 4) K) i,
      D + 1, fun p hp ↦ ?_⟩
    rw [map_mul, h p hp, map_mul, eval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring

/-- A polynomial in `(m₀, m₁, m₂)`, read at `(p 0, p 1, p 3)`. -/
private def liftT_fg (G : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  aeval (![X 0, X 1, X 3] : Fin 3 → MvPolynomial (Fin 4) K) G

private theorem eval_liftT_fg (G : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (liftT_fg G) = eval ![p 0, p 1, p 3] G := by
  rw [liftT_fg, GlobalO1LevelIdeal.eval_aeval_eq]
  exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)

/-- The bottom value of the generic pole triple with parameters `p = (x₁, x₂, x₃, t₀)`:
`x₀ = −γ(x₁, x₂, t₀) / α(x₁, x₂, t₀)`. -/
def genericPoleX0 (P : MvPolynomial (Vertex 4) K) (p : Fin 4 → K) : K :=
  -eval ![p 0, p 1, p 3] (allDegGamma P) / eval ![p 0, p 1, p 3] (allDegAlpha P)

/-- The parametrized point of the generic pole family is a generic pole triple. -/
theorem genericPoleTriple_genericPoleX0 (P : MvPolynomial (Vertex 4) K) (p : Fin 4 → K)
    (hα : eval ![p 0, p 1, p 3] (allDegAlpha P) ≠ 0) :
    GenericPoleTriple P (genericPoleX0 P p) (p 0) (p 1) := by
  refine ⟨p 3, hα, ?_⟩
  unfold genericPoleX0
  rw [div_mul_cancel₀ _ hα]
  ring

/-- **A chart of the generic pole family.** If a polynomial `M` in `(x₀, x₁, x₂, x₃)` is nonzero
at one generic pole point, there is a nonzero polynomial `G` in `p = (x₁, x₂, x₃, t₀)` such that
every `p` with `G(p) ≠ 0` parametrizes a generic pole point at which `M` is nonzero. -/
theorem exists_genericPole_chart {P : MvPolynomial (Vertex 4) K} (M : MvPolynomial (Fin 4) K)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂)
    (hne : eval ![x₀, x₁, x₂, x₃] M ≠ 0) :
    ∃ G : MvPolynomial (Fin 4) K, G ≠ 0 ∧ ∀ p : Fin 4 → K, eval p G ≠ 0 →
      eval ![p 0, p 1, p 3] (allDegAlpha P) ≠ 0 ∧
        eval ![genericPoleX0 P p, p 0, p 1, p 2] M ≠ 0 := by
  obtain ⟨t₀, hα0, hx0⟩ := hgen
  set den : MvPolynomial (Fin 4) K := liftT_fg (allDegAlpha P) with hden
  set num : MvPolynomial (Fin 4) K := -liftT_fg (allDegGamma P) with hnum
  obtain ⟨N, D, hN⟩ := exists_clear_den_genericPole M num den
  have hdp (p : Fin 4 → K) : eval p den = eval ![p 0, p 1, p 3] (allDegAlpha P) := by
    rw [hden, eval_liftT_fg]
  have hnp (p : Fin 4 → K) : eval p num = -eval ![p 0, p 1, p 3] (allDegGamma P) := by
    rw [hnum, map_neg, eval_liftT_fg]
  refine ⟨N * den, ?_, fun p hp ↦ ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval ![x₁, x₂, x₃, t₀]) h0
    have hd : eval ![x₁, x₂, x₃, t₀] den = eval ![x₁, x₂, t₀] (allDegAlpha P) := by
      rw [hdp]; rfl
    have hn : eval ![x₁, x₂, x₃, t₀] num = -eval ![x₁, x₂, t₀] (allDegGamma P) := by
      rw [hnp]; rfl
    have hx : eval ![x₁, x₂, x₃, t₀] num / eval ![x₁, x₂, x₃, t₀] den = x₀ := by
      rw [hn, hd, div_eq_iff hα0]
      linear_combination -hx0
    rw [map_mul, map_zero, hN _ (by rw [hd]; exact hα0), hx, hd] at hev
    have h3 : (![x₀, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 0, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 1,
        (![x₁, x₂, x₃, t₀] : Fin 4 → K) 2] : Fin 4 → K) = ![x₀, x₁, x₂, x₃] := rfl
    rw [h3] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero D hα0) hne) hα0 hev
  · rw [map_mul] at hp
    have hda : eval p den ≠ 0 := right_ne_zero_of_mul hp
    have hNa : eval p N ≠ 0 := left_ne_zero_of_mul hp
    rw [hN p hda] at hNa
    have hMa := right_ne_zero_of_mul hNa
    refine ⟨by rw [← hdp]; exact hda, ?_⟩
    have hx : genericPoleX0 P p = eval p num / eval p den := by
      rw [genericPoleX0, hnp, hdp]
    rw [hx]
    exact hMa

/-- **Products on the generic pole family.** If the product of two polynomial functions of
`(x₀, x₁, x₂, x₃)` vanishes at every generic pole point, one of the factors vanishes at every
generic pole point. (The family is the image of a principal open subset of `K⁴`.) -/
theorem genericPole_eval_eq_zero_or_of_mul [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (M₁ M₂ : MvPolynomial (Fin 4) K)
    (h : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      eval ![x₀, x₁, x₂, x₃] M₁ * eval ![x₀, x₁, x₂, x₃] M₂ = 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M₁ = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M₂ = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x₀, x₁, x₂, x₃, hgen, hne⟩, ⟨y₀, y₁, y₂, y₃, hgen', hne'⟩⟩ := hcon
  obtain ⟨G₁, hG₁, hc₁⟩ := exists_genericPole_chart M₁ hgen hne
  obtain ⟨G₂, hG₂, hc₂⟩ := exists_genericPole_chart M₂ hgen' hne'
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → K, eval p (G₁ * G₂) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hG₁ hG₂ (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  rw [map_mul] at hp
  obtain ⟨hα, h1⟩ := hc₁ p (left_ne_zero_of_mul hp)
  obtain ⟨_, h2⟩ := hc₂ p (right_ne_zero_of_mul hp)
  exact mul_ne_zero h1 h2
    (h _ _ _ _ (genericPoleTriple_genericPoleX0 P p hα))

end GenericPoleProduct

section FifthGlobal

variable {K : Type*} [Field K]

/-- The layered substitution `X_v ↦ x_{|v|}` (`|v| ≤ 3`), top value `0`. -/
def _p_GlobalO1Branch2W2_World2S2FifthGlobal_layeredSubst_fg (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  if h : Cube.weight v < 4 then X ⟨Cube.weight v, h⟩ else 0

private theorem eval_layeredSubst_fg (G : MvPolynomial (Vertex 4) K) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (aeval _p_GlobalO1Branch2W2_World2S2FifthGlobal_layeredSubst_fg G) =
      eval (topProfile y₀ y₁ y₂ (fun _ ↦ y₃) 0) G := by
  rw [eval_aeval_eq]
  refine congrArg (fun f ↦ eval f G) (funext fun v ↦ ?_)
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [_p_GlobalO1Branch2W2_World2S2FifthGlobal_layeredSubst_fg, topProfile, h]

/-- `layeredGradA P · v` as a polynomial in `(x₀, x₁, x₂, x₃)`. -/
def layeredGradAPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval _p_GlobalO1Branch2W2_World2S2FifthGlobal_layeredSubst_fg (pderiv v (pderiv top4V P))

/-- `layeredGradB P · v` as a polynomial in `(x₀, x₁, x₂, x₃)`. -/
def layeredGradBPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval _p_GlobalO1Branch2W2_World2S2FifthGlobal_layeredSubst_fg (pderiv v P)

theorem eval_layeredGradAPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (layeredGradAPoly P v) = layeredGradA P y₀ y₁ y₂ y₃ v := by
  rw [layeredGradAPoly, eval_layeredSubst_fg]
  rfl

theorem eval_layeredGradBPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (layeredGradBPoly P v) = layeredGradB P y₀ y₁ y₂ y₃ v := by
  rw [layeredGradBPoly, eval_layeredSubst_fg]
  rfl

/-- At a generic pole triple with parameter `t₀`, the bottom entry of `layeredGradA` at the
weight-3 value `t₀` is `α(x₁, x₂, t₀) ≠ 0`. -/
theorem exists_layeredGradA_bot_ne_zero_of_genericPoleTriple [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) :
    ∃ t₀ : K, layeredGradA P x₀ x₁ x₂ t₀ bot4V ≠ 0 := by
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  obtain ⟨t₀, hα0, hx0⟩ := hgen
  refine ⟨t₀, ?_⟩
  rw [layeredGradA_bot hMA (hpole.1 t₀), (eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ x₂ t₀).1,
    eval_allDegA_fg]
  have h : eval ![x₁, x₂, t₀] (allDegAlpha P) * (x₀ + 1) + eval ![x₁, x₂, t₀] (allDegGamma P) =
      eval ![x₁, x₂, t₀] (allDegAlpha P) := by
    linear_combination hx0
  rw [h]
  exact hα0

/-- **Fifth split, global form.** Let `P` be multiaffine with vanishing cross polynomials,
`Δ = 0` and `W₀(REV P) = 0`. Then one of the following holds.

* **(T)** `TopPropAt P p q r` at every triple: the top solve on every profile does not depend on
  the weight-3 values.
* **(G)** At every generic pole point, `DA bot · DB v₂ − DB bot · DA v₂ = 0` for every weight-2
  vertex `v₂`: with `poleGradE = 0` and its `REV` form, the gradient of `P` vanishes at the layered
  points `(ψ, x₁, x₂, x₃, φ)`.
* **(A)** At every generic pole point, the weight-3 parts of `DA` and `DB` vanish: `topA` and
  `topB` at generic pole triples vanish to second order on the diagonal. -/
theorem fifth_split_global [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ p q r : K, TopPropAt P p q r) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
          layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂ = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ n : Fin 4,
        layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = 0 := by
  classical
  rcases topSlotPropAt_all_or_weight2_degenerate hMA hcross hΔ hW0R with hT | hprod
  · exact Or.inl fun p q r ↦ topPropAt_of_topSlotPropAt (hT p q r)
  refine Or.inr ?_
  by_cases hG : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v₂ : Vertex 4,
      Cube.weight v₂ = 2 →
        layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
          layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂ = 0
  · exact Or.inl hG
  refine Or.inr ?_
  push Not at hG
  obtain ⟨x₀, x₁, x₂, x₃, hgen, v₂, hw₂, hne⟩ := hG
  set M₀ : MvPolynomial (Fin 4) K := layeredGradAPoly P bot4V with hM₀
  set M₂ : MvPolynomial (Fin 4) K :=
    layeredGradAPoly P bot4V * layeredGradBPoly P v₂ -
      layeredGradBPoly P bot4V * layeredGradAPoly P v₂ with hM₂
  -- `M₀` does not vanish on the generic pole family
  have hM₀ne : ¬ ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ →
      eval ![y₀, y₁, y₂, y₃] M₀ = 0 := by
    intro h0
    obtain ⟨t₀, ht₀⟩ := exists_layeredGradA_bot_ne_zero_of_genericPoleTriple hMA hΔ hW0R hgen
    exact ht₀ (by rw [← eval_layeredGradAPoly]; exact h0 _ _ _ t₀ hgen)
  have hM₂ne : ¬ ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ →
      eval ![y₀, y₁, y₂, y₃] M₂ = 0 := by
    intro h0
    have h := h0 _ _ _ x₃ hgen
    simp only [hM₂, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at h
    exact hne h
  -- the weight-3 part of `DA` vanishes on the family
  have hA (n : Fin 4) : ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ →
      eval ![y₀, y₁, y₂, y₃] (layeredGradAPoly P (lagW3 n)) = 0 := by
    have h1 := genericPole_eval_eq_zero_or_of_mul (P := P)
      (M₀ * layeredGradAPoly P (lagW3 n)) M₂ (fun y₀ y₁ y₂ y₃ hg ↦ by
        have h := hprod y₀ y₁ y₂ y₃ hg n v₂ hw₂
        simp only [hM₀, hM₂, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly]
        exact h)
    have h2 := h1.resolve_right hM₂ne
    have h3 := genericPole_eval_eq_zero_or_of_mul (P := P) M₀ (layeredGradAPoly P (lagW3 n))
      (fun y₀ y₁ y₂ y₃ hg ↦ by
        have h := h2 y₀ y₁ y₂ y₃ hg
        rwa [map_mul] at h)
    exact h3.resolve_left hM₀ne
  -- the weight-3 part of `DB` vanishes on the family, by `poleGradE = 0`
  have hB (n : Fin 4) : ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ →
      eval ![y₀, y₁, y₂, y₃] (layeredGradBPoly P (lagW3 n)) = 0 := by
    have h3 := genericPole_eval_eq_zero_or_of_mul (P := P) M₀ (layeredGradBPoly P (lagW3 n))
      (fun y₀ y₁ y₂ y₃ hg ↦ by
        have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
        have hE := poleGradE_eq_zero_of_genericPoleTriple hMA hcross hΔ hW0R hg y₃ n
        have hAn := hA n y₀ y₁ y₂ y₃ hg
        unfold poleGradE at hE
        rw [eval_layeredGradAPoly] at hAn
        rw [hM₀, eval_layeredGradAPoly, eval_layeredGradBPoly, layeredGradA_bot hMA (hpole.1 y₃),
          layeredGradB_lagW3 hMA]
        rw [layeredGradA_lagW3 hMA] at hAn
        rw [hAn, mul_zero, sub_zero] at hE
        exact hE)
    exact h3.resolve_left hM₀ne
  intro y₀ y₁ y₂ y₃ hg n
  exact ⟨by rw [← eval_layeredGradAPoly]; exact hA n y₀ y₁ y₂ y₃ hg,
    by rw [← eval_layeredGradBPoly]; exact hB n y₀ y₁ y₂ y₃ hg⟩

/-- **(G) or (A) when `W₂ ≠ 0`.** In World II with `wronskian2 P ≠ 0` (the layered top solve
depends on the weight-3 value; for example the stratum `(1,1)`), case (T) of the fifth split is
impossible. So at every generic pole point the weight-2 part of the gradient vanishes, or at every
generic pole point the weight-3 parts of `DA`, `DB` vanish. -/
theorem gradZero_or_flat_of_wronskian2_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hW2 : wronskian2 P ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
          layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂ = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ n : Fin 4,
        layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = 0 :=
  (fifth_split_global hMA hcross hΔ hW0R).resolve_left
    fun hT ↦ hW2 (wronskian2_eq_zero_of_topPropAt hMA hT)

end FifthGlobal

section Candidate

variable {K : Type*} [Field K]

theorem allDegDisc_complementPoly_eq_zero_fg {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- (G) or (A) for an all-degree candidate `Q` with `Δ = 0`, `W₀(REV Q) = 0` and `W₂(Q) ≠ 0`. -/
theorem gradZero_or_flat_of_allDegCandidate [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0) (hW2 : wronskian2 Q ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
        layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 :=
  gradZero_or_flat_of_wronskian2_ne_zero hC.multiAffine
    (fun i j ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine)
      hC.consistent i j) hΔ hW0R hW2

/-- The same for `REV Q`: for an all-degree candidate `Q` with `Δ = 0`, `W₀(Q) = 0` and
`W₂(REV Q) ≠ 0`, (G) or (A) holds for `complementPoly Q`. -/
theorem gradZero_or_flat_complementPoly_of_allDegCandidate [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW2R : wronskian2 (complementPoly Q) ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ → ∀ v₂ : Vertex 4,
        Cube.weight v₂ = 2 →
        layeredGradA (complementPoly Q) x₀ x₁ x₂ x₃ bot4V *
            layeredGradB (complementPoly Q) x₀ x₁ x₂ x₃ v₂ -
          layeredGradB (complementPoly Q) x₀ x₁ x₂ x₃ bot4V *
            layeredGradA (complementPoly Q) x₀ x₁ x₂ x₃ v₂ = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ → ∀ n : Fin 4,
        layeredGradA (complementPoly Q) x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧
          layeredGradB (complementPoly Q) x₀ x₁ x₂ x₃ (lagW3 n) = 0 :=
  gradZero_or_flat_of_allDegCandidate (allDegCandidate_complementPoly hC)
    (allDegDisc_complementPoly_eq_zero_fg hΔ)
    (by rw [complementPoly_involutive]; exact hW0) hW2R

end Candidate

section S2FifthSplit

variable {K : Type*} [Field K]

/-- **OPEN residual of S2, case (T).** `Q` is in S2 and `TopPropAt Q p q r` holds at every triple
(so `wronskian2 Q = 0`: the layered top solve depends on the weight-2 value only). -/
def HypWorldIIS2FifthTop (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopPropAt Q p q r) → wronskian2 Q = 0 → False

/-- **OPEN residual of S2, case (G).** `Q` is in S2 and at every generic pole point the weight-2
part of `DA bot · DB − DB bot · DA` vanishes: `Q` is singular along the layered points
`(ψ(x₁, x₂), x₁, x₂, x₃, φ(x₂, x₃))`. -/
def HypWorldIIS2FifthSing (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    False

/-- **OPEN residual of S2, case (A).** `Q` is in S2 and at every generic pole point the weight-3
parts of `∇(∂_top Q)` and `∇(Q|_{top = 0})` vanish: `topA`, `topB` at generic pole triples vanish
to second order on the diagonal. -/
def HypWorldIIS2FifthFlat (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    False

/-- **Conditional S2, fifth split.** `HypWorldIIS2` follows from the three residuals (T), (G),
(A). All three are open. -/
theorem hypWorldIIS2_of_fifth_split [IsAlgClosed K] [CharZero K]
    (hT : HypWorldIIS2FifthTop K) (hG : HypWorldIIS2FifthSing K) (hA : HypWorldIIS2FifthFlat K) :
    HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i j
  rcases fifth_split_global hC.multiAffine hcross hΔ hW0R with h | h | h
  · exact hT Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h (wronskian2_eq_zero_of_topPropAt hC.multiAffine h)
  · exact hG Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h
  · exact hA Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 h

/-- The three residuals are together equivalent to `HypWorldIIS2`. -/
theorem hypWorldIIS2_iff_fifth_split [IsAlgClosed K] [CharZero K] :
    HypWorldIIS2 K ↔
      HypWorldIIS2FifthTop K ∧ HypWorldIIS2FifthSing K ∧ HypWorldIIS2FifthFlat K :=
  ⟨fun h ↦ ⟨fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1,
      fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1,
      fun Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1⟩,
    fun h ↦ hypWorldIIS2_of_fifth_split h.1 h.2.1 h.2.2⟩

end S2FifthSplit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
