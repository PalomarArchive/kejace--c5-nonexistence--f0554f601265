module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2PolePath

/-!
# World II: the weight-3 gradient at generic pole triples lies in four lines (lane L7g)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`.

Let `P` be multiaffine with vanishing cross polynomials, `allDegDisc P = 0` and
`wronskian0 (complementPoly P) = 0` (World II; `P` need not be in S2). At a generic pole triple
`(x₀, x₁, x₂)` and `x₃`, let `E = poleGradE P x₀ x₁ x₂ x₃ = α₃ b − β₃ a`, where `a`, `b` are the
order-1 diagonal derivative vectors of `topA`, `topB` and `α₃ = α(x₁, x₂, x₃)`,
`β₃ = β(x₁, x₂, x₃)`. For `α₃ ≠ 0`, `E / α₃` is the weight-3 part of the gradient of `P` at the
layered point `(ψ(x₁, x₂), x₁, x₂, x₃, φ)`, where both the bottom solve and the top solve of the
layer polynomial degenerate.

* `faceDet_eq_zero_of_genericPoleTriple`: every `5 × 5` minor of the face matrix
  `(j, e) ↦ faceVec E j e` vanishes.
* `faceDet_classification`: a zero-sum vector all of whose face minors vanish lies on one of
  the four lines spanned by `(1,−1,0,0)`, `(0,1,−1,0)`, `(0,0,1,−1)`, `(1,−1,1,−1)`.
* `poleGradE_strata_of_genericPoleTriple`: `E` lies on one of these four lines.

Proof of the first statement. If a face minor is nonzero at one generic pole triple, the blow-up
along the path `x₀ + ε` (`topPropAt_of_poleTriple_of_faceDet_ne_zero`) and the density step give
`TopPropAt` at every triple. Then `α₃ topB P c x₁ x₂ = β₃ topA P c x₁ x₂` for all `c ≠ x₀`, hence
for `c = x₀` (both sides are affine in `c`), so `E = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section PoleGrad

variable {K : Type*} [Field K]

private theorem diagTaylor1Vec_eq_eval_update_pq {F : MvPolynomial (Fin 4) K}
    (hFMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) {x₃ : K} (hF0 : eval (fun _ ↦ x₃) F = 0)
    (m : Fin 4) :
    diagTaylor1Vec x₃ F m = eval (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1)) F := by
  classical
  have ha := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) (x₃ + 1)
  have hb := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) x₃
  have hupd : update (fun _ : Fin 4 ↦ x₃) m x₃ = fun _ ↦ x₃ := by
    funext k; by_cases hk : k = m <;> simp [hk]
  rw [hupd, hF0] at hb
  unfold diagTaylor1Vec
  linear_combination hb - ha

/-- If `topA`, `topB` vanish at the diagonal point `x₃` of the triple `(x₀, x₁, x₂)` and are
proportional at the triples `(x₀ + 1, x₁, x₂)` and `(x₀ + 2, x₁, x₂)`, then `poleGradE = 0`. -/
theorem poleGradE_eq_zero_of_topPropAt [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ x₃ : K}
    (hA0 : eval (fun _ ↦ x₃) (topA P x₀ x₁ x₂) = 0)
    (hB0 : eval (fun _ ↦ x₃) (topB P x₀ x₁ x₂) = 0)
    (h1 : TopPropAt P (x₀ + 1) x₁ x₂) (h2 : TopPropAt P (x₀ + 2) x₁ x₂) (m : Fin 4) :
    poleGradE P x₀ x₁ x₂ x₃ m = 0 := by
  classical
  obtain ⟨DA, EA, hA⟩ := eval_topA_bot_affine hMA x₁ x₂ (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1))
  obtain ⟨DB, EB, hB⟩ := eval_topB_bot_affine hMA x₁ x₂ (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1))
  obtain ⟨DA', EA', hA'⟩ := eval_topA_bot_affine hMA x₁ x₂ (fun _ ↦ x₃)
  obtain ⟨DB', EB', hB'⟩ := eval_topB_bot_affine hMA x₁ x₂ (fun _ ↦ x₃)
  have a0 := hA' x₀
  rw [hA0] at a0
  have b0 := hB' x₀
  rw [hB0] at b0
  have p1 := h1 (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1)) (fun _ ↦ x₃)
  have p2 := h2 (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1)) (fun _ ↦ x₃)
  rw [hA (x₀ + 1), hB (x₀ + 1), hA' (x₀ + 1), hB' (x₀ + 1)] at p1
  rw [hA (x₀ + 2), hB (x₀ + 2), hA' (x₀ + 2), hB' (x₀ + 2)] at p2
  unfold poleGradE
  rw [diagTaylor1Vec_eq_eval_update_pq (isMultiAffine_topB hMA x₀ x₁ x₂) hB0,
    diagTaylor1Vec_eq_eval_update_pq (isMultiAffine_topA hMA x₀ x₁ x₂) hA0,
    hA' (x₀ + 1), hB' (x₀ + 1), hA x₀, hB x₀]
  have hEA : EA' = -(x₀ * DA') := by linear_combination -a0
  have hEB : EB' = -(x₀ * DB') := by linear_combination -b0
  subst hEA hEB
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hg : 2 * (((x₀ + 1) * DA' + -(x₀ * DA')) * (x₀ * DB + EB) -
      ((x₀ + 1) * DB' + -(x₀ * DB')) * (x₀ * DA + EA)) = 0 := by
    linear_combination 4 * p1 - p2
  exact (mul_eq_zero.mp hg).resolve_left h2ne

/-! ### `poleGradE` and its face minors as polynomials in `(x₀, x₁, x₂, x₃)` -/

private def diagShiftPoly_pq (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval (Sum.elim (![X 0 + 1, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K) (fun _ ↦ X 3)) R

private theorem eval_diagShiftPoly_pq (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) (x : Fin 4 → K) :
    eval x (diagShiftPoly_pq R) = eval (Sum.elim ![x 0 + 1, x 1, x 2] (fun _ ↦ x 3)) R := by
  rw [diagShiftPoly_pq, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f R) (funext fun i ↦ ?_)
  cases i with
  | inl j => fin_cases j <;> simp
  | inr m => simp

private def poleGradEPoly_pq (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 4) K :=
  diagShiftPoly_pq (topAPoly P) * topBDiagDerivPoly P m -
    diagShiftPoly_pq (topBPoly P) * topADiagDerivPoly P m

private theorem eval_poleGradEPoly_pq (P : MvPolynomial (Vertex 4) K) (m : Fin 4)
    (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (poleGradEPoly_pq P m) = poleGradE P y₀ y₁ y₂ y₃ m := by
  simp only [poleGradEPoly_pq, map_sub, map_mul, eval_diagShiftPoly_pq, eval_topAPoly,
    eval_topBPoly, eval_topADiagDerivPoly, eval_topBDiagDerivPoly]
  rfl

private theorem eval_faceDetPoly_pq (P : MvPolynomial (Vertex 4) K) (ι : Fin 5 → Edge5)
    (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃]
        (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradEPoly_pq P) j (ι k)).det =
      (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P y₀ y₁ y₂ y₃) j (ι k)).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  unfold faceVec
  split_ifs <;> simp [eval_poleGradEPoly_pq]

/-- **Face minors vanish at generic pole triples.** Let `P` be multiaffine with vanishing cross
polynomials, `Δ = 0` and `W₀(REV P) = 0`. At every generic pole triple `(x₀, x₁, x₂)` and every
`x₃`, all `5 × 5` minors of the face matrix of `poleGradE P x₀ x₁ x₂ x₃` vanish. -/
theorem faceDet_eq_zero_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) (ι : Fin 5 → Edge5) :
    (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P x₀ x₁ x₂ x₃) j (ι k)).det = 0 := by
  have hpoleOf {y₀ y₁ y₂ : K} (h : GenericPoleTriple P y₀ y₁ y₂) : PoleTriple P y₀ y₁ y₂ :=
    poleTriple_of_genericPoleTriple hMA hΔ hW0R h
  rcases topPropAt_all_or_eval_eq_zero_of_genericPole (P := P)
      (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradEPoly_pq P) j (ι k)).det
      (fun y₀ y₁ y₂ y₃ hg hne ↦
        topPropAt_of_poleTriple_of_faceDet_ne_zero hMA hcross (hpoleOf hg) ι
          (by rw [eval_faceDetPoly_pq] at hne; exact hne)) with h0 | hall
  · have := h0 x₀ x₁ x₂ x₃ hgen
    rw [eval_faceDetPoly_pq] at this
    exact this
  · have hpole := hpoleOf hgen
    have hz : (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P x₀ x₁ x₂ x₃) j (ι k)) = 0 := by
      ext j k
      have hE0 : ∀ m, poleGradE P x₀ x₁ x₂ x₃ m = 0 := fun m ↦
        poleGradE_eq_zero_of_topPropAt hMA (hpole.1 x₃) (hpole.2 x₃) (hall _ _ _) (hall _ _ _) m
      rw [Matrix.of_apply, Matrix.zero_apply]
      unfold faceVec
      split_ifs <;> simp [hE0]
    rw [hz]
    exact Matrix.det_zero

/-! ### Classification of the vectors with vanishing face minors -/

private theorem faceDet_ne_zero_pq (E : Fin 4 → K) (ι : Fin 5 → Edge5)
    (h : ∀ v : Fin 5 → K, (∀ k, ∑ j, v j * faceVec E j (ι k) = 0) → v = 0) :
    (Matrix.of fun j k : Fin 5 ↦ faceVec E j (ι k)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  exact hv (h v fun k ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun hvM k)

private theorem sum_faceVec_edge_pq (E : Fin 4 → K) (v : Fin 5 → K) (p q : Fin 5) (h : p < q) :
    ∑ j : Fin 5, v j * faceVec E j ⟨(p, q), h⟩ = v p * E (dIdx p q) + v q * E (dIdx q p) := by
  fin_cases p <;> fin_cases q <;> first | (exact absurd h (by decide)) |
    simp [Fin.sum_univ_five, faceVec]

private theorem dIdx_zero_eq_pq {p q : Fin 5} (h : p < q) : dIdx 0 q = dIdx p q := by
  revert p q h; decide

private theorem dIdx_one_eq_pq {p q : Fin 5} (h : p < q) (hp : 1 < p) : dIdx 1 q = dIdx p q := by
  revert p q h hp; decide

/-- A nonzero face minor when `E 0 ≠ 0`: columns `(0,1), (0,2), (0,3), (0,4), (p,q)`. -/
private theorem faceDet_bot_pq (E : Fin 4 → K) (h0 : E 0 ≠ 0) (p q : Fin 5) (hpq : p < q)
    (hp : 0 < p) (hne : E (dIdx p q) * (E (dIdx 0 p) + E (dIdx q p)) ≠ 0) :
    ∃ ι : Fin 5 → Edge5, (Matrix.of fun j k : Fin 5 ↦ faceVec E j (ι k)).det ≠ 0 := by
  refine ⟨![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
    ⟨(p, q), hpq⟩], faceDet_ne_zero_pq E _ fun v hv ↦ ?_⟩
  have h1 := hv 0
  have h2 := hv 1
  have h3 := hv 2
  have h4 := hv 3
  have h5 := hv 4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, sum_faceVec_edge_pq] at h1 h2 h3 h4 h5
  rw [show dIdx 0 1 = 0 by decide, show dIdx 1 0 = 0 by decide] at h1
  rw [show dIdx 0 2 = 1 by decide, show dIdx 2 0 = 0 by decide] at h2
  rw [show dIdx 0 3 = 2 by decide, show dIdx 3 0 = 0 by decide] at h3
  rw [show dIdx 0 4 = 3 by decide, show dIdx 4 0 = 0 by decide] at h4
  have hvk : ∀ k : Fin 5, k ≠ 0 → v k * E 0 = -(v 0 * E (dIdx 0 k)) := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      revert k; decide
    rcases hk' with rfl | rfl | rfl | rfl
    · rw [show dIdx 0 1 = 0 by decide]; linear_combination h1
    · rw [show dIdx 0 2 = 1 by decide]; linear_combination h2
    · rw [show dIdx 0 3 = 2 by decide]; linear_combination h3
    · rw [show dIdx 0 4 = 3 by decide]; linear_combination h4
  have hp0 : p ≠ 0 := Fin.pos_iff_ne_zero.mp hp
  have hq0 : q ≠ 0 := Fin.pos_iff_ne_zero.mp (hp.trans hpq)
  have hv0 : v 0 = 0 := by
    have hprod : v 0 * (E (dIdx p q) * (E (dIdx 0 p) + E (dIdx q p))) = 0 := by
      have e1 := hvk p hp0
      have e2 := hvk q hq0
      rw [dIdx_zero_eq_pq hpq] at e2
      linear_combination -E 0 * h5 + E (dIdx p q) * e1 + E (dIdx q p) * e2
    exact (mul_eq_zero.mp hprod).resolve_right hne
  funext k
  by_cases hk : k = 0
  · rw [hk]; exact hv0
  · have := hvk k hk
    rw [hv0, zero_mul, neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_right h0

/-- A nonzero face minor when `E 0 = 0`, `E 1 ≠ 0`: columns `(0,2), (1,2), (1,3), (1,4), (p,q)`. -/
private theorem faceDet_one_pq (E : Fin 4 → K) (h0 : E 0 = 0) (h1' : E 1 ≠ 0) (p q : Fin 5)
    (hpq : p < q) (hp : 1 < p) (hne : E (dIdx p q) * (E (dIdx 1 p) + E (dIdx q p)) ≠ 0) :
    ∃ ι : Fin 5 → Edge5, (Matrix.of fun j k : Fin 5 ↦ faceVec E j (ι k)).det ≠ 0 := by
  refine ⟨![⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
    ⟨(p, q), hpq⟩], faceDet_ne_zero_pq E _ fun v hv ↦ ?_⟩
  have h1 := hv 0
  have h2 := hv 1
  have h3 := hv 2
  have h4 := hv 3
  have h5 := hv 4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, sum_faceVec_edge_pq] at h1 h2 h3 h4 h5
  rw [show dIdx 0 2 = 1 by decide, show dIdx 2 0 = 0 by decide, h0, mul_zero, add_zero] at h1
  rw [show dIdx 1 2 = 1 by decide, show dIdx 2 1 = 1 by decide] at h2
  rw [show dIdx 1 3 = 2 by decide, show dIdx 3 1 = 1 by decide] at h3
  rw [show dIdx 1 4 = 3 by decide, show dIdx 4 1 = 1 by decide] at h4
  have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_right h1'
  have hvk : ∀ k : Fin 5, 1 < k → v k * E 1 = -(v 1 * E (dIdx 1 k)) := by
    intro k hk
    have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by
      revert k; decide
    rcases hk' with rfl | rfl | rfl
    · rw [show dIdx 1 2 = 1 by decide]; linear_combination h2
    · rw [show dIdx 1 3 = 2 by decide]; linear_combination h3
    · rw [show dIdx 1 4 = 3 by decide]; linear_combination h4
  have hv1 : v 1 = 0 := by
    have hprod : v 1 * (E (dIdx p q) * (E (dIdx 1 p) + E (dIdx q p))) = 0 := by
      have e1 := hvk p hp
      have e2 := hvk q (hp.trans hpq)
      rw [dIdx_one_eq_pq hpq hp] at e2
      linear_combination -E 1 * h5 + E (dIdx p q) * e1 + E (dIdx q p) * e2
    exact (mul_eq_zero.mp hprod).resolve_right hne
  funext k
  by_cases hk : 1 < k
  · have := hvk k hk
    rw [hv1, zero_mul, neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_right h1'
  · have hk' : k = 0 ∨ k = 1 := by
      revert k; decide
    rcases hk' with rfl | rfl
    · exact hv0
    · exact hv1

/-- **Classification.** A zero-sum vector `E` all of whose `5 × 5` face minors vanish lies on one
of the four lines spanned by `(1,−1,0,0)`, `(0,1,−1,0)`, `(0,0,1,−1)`, `(1,−1,1,−1)`. -/
theorem faceDet_classification (E : Fin 4 → K) (hsum : E 0 + E 1 + E 2 + E 3 = 0)
    (hdet : ∀ ι : Fin 5 → Edge5, (Matrix.of fun j k : Fin 5 ↦ faceVec E j (ι k)).det = 0) :
    (E 1 = -E 0 ∧ E 2 = 0 ∧ E 3 = 0) ∨ (E 0 = 0 ∧ E 2 = -E 1 ∧ E 3 = 0) ∨
      (E 0 = 0 ∧ E 1 = 0 ∧ E 3 = -E 2) ∨ (E 1 = -E 0 ∧ E 2 = E 0 ∧ E 3 = -E 0) := by
  by_cases h0 : E 0 = 0
  · by_cases h1 : E 1 = 0
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, by linear_combination hsum - h0 - h1⟩))
    · have n (p q : Fin 5) (hpq : p < q) (hp : 1 < p) :
          E (dIdx p q) * (E (dIdx 1 p) + E (dIdx q p)) = 0 := by
        by_contra hne
        obtain ⟨ι, hι⟩ := faceDet_one_pq E h0 h1 p q hpq hp hne
        exact hι (hdet ι)
      have n24 := n 2 4 (by decide) (by decide)
      rw [show dIdx 2 4 = 3 by decide, show dIdx 1 2 = 1 by decide,
        show dIdx 4 2 = 2 by decide] at n24
      by_cases h3 : E 3 = 0
      · exact Or.inr (Or.inl ⟨h0, by linear_combination hsum - h0 - h3, h3⟩)
      · exfalso
        have h12 := (mul_eq_zero.mp n24).resolve_left h3
        exact h3 (by linear_combination hsum - h0 - h12)
  · have n (p q : Fin 5) (hpq : p < q) (hp : 0 < p) :
        E (dIdx p q) * (E (dIdx 0 p) + E (dIdx q p)) = 0 := by
      by_contra hne
      obtain ⟨ι, hι⟩ := faceDet_bot_pq E h0 p q hpq hp hne
      exact hι (hdet ι)
    have n12 := n 1 2 (by decide) (by decide)
    have n13 := n 1 3 (by decide) (by decide)
    have n14 := n 1 4 (by decide) (by decide)
    have n23 := n 2 3 (by decide) (by decide)
    rw [show dIdx 1 2 = 1 by decide, show dIdx 0 1 = 0 by decide,
      show dIdx 2 1 = 1 by decide] at n12
    rw [show dIdx 1 3 = 2 by decide, show dIdx 0 1 = 0 by decide,
      show dIdx 3 1 = 1 by decide] at n13
    rw [show dIdx 1 4 = 3 by decide, show dIdx 0 1 = 0 by decide,
      show dIdx 4 1 = 1 by decide] at n14
    rw [show dIdx 2 3 = 2 by decide, show dIdx 0 2 = 1 by decide,
      show dIdx 3 2 = 2 by decide] at n23
    by_cases hs : E 0 + E 1 = 0
    · by_cases h2 : E 2 = 0
      · exact Or.inl ⟨by linear_combination hs, h2, by linear_combination hsum - hs - h2⟩
      · have h12 := (mul_eq_zero.mp n23).resolve_left h2
        exact Or.inr (Or.inr (Or.inr ⟨by linear_combination hs, by linear_combination h12 - hs,
          by linear_combination hsum - h12⟩))
    · exfalso
      have e1 := (mul_eq_zero.mp n12).resolve_right hs
      have e2 := (mul_eq_zero.mp n13).resolve_right hs
      have e3 := (mul_eq_zero.mp n14).resolve_right hs
      exact h0 (by linear_combination hsum - e1 - e2 - e3)

/-- **The weight-3 gradient at generic pole triples lies in four lines.** Let `P` be multiaffine
with vanishing cross polynomials, `Δ = 0` and `W₀(REV P) = 0`. At every generic pole triple
`(x₀, x₁, x₂)` and every `x₃`, the vector `E = poleGradE P x₀ x₁ x₂ x₃` is a multiple of
`(1,−1,0,0)`, `(0,1,−1,0)`, `(0,0,1,−1)` or `(1,−1,1,−1)`. -/
theorem poleGradE_strata_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) :
    (poleGradE P x₀ x₁ x₂ x₃ 1 = -poleGradE P x₀ x₁ x₂ x₃ 0 ∧ poleGradE P x₀ x₁ x₂ x₃ 2 = 0 ∧
        poleGradE P x₀ x₁ x₂ x₃ 3 = 0) ∨
      (poleGradE P x₀ x₁ x₂ x₃ 0 = 0 ∧ poleGradE P x₀ x₁ x₂ x₃ 2 = -poleGradE P x₀ x₁ x₂ x₃ 1 ∧
        poleGradE P x₀ x₁ x₂ x₃ 3 = 0) ∨
      (poleGradE P x₀ x₁ x₂ x₃ 0 = 0 ∧ poleGradE P x₀ x₁ x₂ x₃ 1 = 0 ∧
        poleGradE P x₀ x₁ x₂ x₃ 3 = -poleGradE P x₀ x₁ x₂ x₃ 2) ∨
      (poleGradE P x₀ x₁ x₂ x₃ 1 = -poleGradE P x₀ x₁ x₂ x₃ 0 ∧
        poleGradE P x₀ x₁ x₂ x₃ 2 = poleGradE P x₀ x₁ x₂ x₃ 0 ∧
        poleGradE P x₀ x₁ x₂ x₃ 3 = -poleGradE P x₀ x₁ x₂ x₃ 0) := by
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  have ha := diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) hpole.1 x₃
  have hb := diagTaylor1Vec_sum_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂) hpole.2 x₃
  rw [Fin.sum_univ_four] at ha hb
  refine faceDet_classification (poleGradE P x₀ x₁ x₂ x₃) ?_
    (faceDet_eq_zero_of_genericPoleTriple hMA hcross hΔ hW0R hgen x₃)
  unfold poleGradE
  linear_combination eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) * hb -
    eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) * ha

/-! ### `poleGradE` in terms of the layer coefficients -/

/-- The diagonal values of `topA P c x₁ x₂` and `topB P c x₁ x₂` are the layer slope and the layer
constant term. -/
theorem eval_diag_topA_topB_eq_allDeg {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (c x₁ x₂ t : K) :
    eval (fun _ ↦ t) (topA P c x₁ x₂) = eval ![c, x₁, x₂, t] (allDegA P) ∧
      eval (fun _ ↦ t) (topB P c x₁ x₂) = eval ![c, x₁, x₂, t] (allDegB P) := by
  have hlayer (z : K) :
      eval (topProfile c x₁ x₂ (fun _ ↦ t) z) P =
        eval ![c, x₁, x₂, t] (allDegA P) * z + eval ![c, x₁, x₂, t] (allDegB P) := by
    rw [topProfile_diag, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
    have hcs : ((![c, x₁, x₂, t, z] : Fin 5 → K) ∘ Fin.castSucc) = ![c, x₁, x₂, t] := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hcs]
    rfl
  have h1 := eval_topProfile_eq hMA c x₁ x₂ (fun _ ↦ t) 1
  have h0 := eval_topProfile_eq hMA c x₁ x₂ (fun _ ↦ t) 0
  rw [hlayer 1] at h1
  rw [hlayer 0] at h0
  exact ⟨by linear_combination h0 - h1, by linear_combination -h0⟩

/-- At a triple with vanishing layer slope and constant term at `x₃`,
`poleGradE = α(x₁, x₂, x₃) b − β(x₁, x₂, x₃) a`. -/
theorem poleGradE_eq_allDeg {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ x₃ : K} (hA0 : eval (fun _ ↦ x₃) (topA P x₀ x₁ x₂) = 0)
    (hB0 : eval (fun _ ↦ x₃) (topB P x₀ x₁ x₂) = 0) (m : Fin 4) :
    poleGradE P x₀ x₁ x₂ x₃ m =
      eval ![x₁, x₂, x₃] (allDegAlpha P) * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m -
        eval ![x₁, x₂, x₃] (allDegBeta P) * diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m := by
  have hs (c : K) : ((![c, x₁, x₂, x₃] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  have hA (c : K) : eval ![c, x₁, x₂, x₃] (allDegA P) =
      eval ![x₁, x₂, x₃] (allDegAlpha P) * c + eval ![x₁, x₂, x₃] (allDegGamma P) := by
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
    rfl
  have hB (c : K) : eval ![c, x₁, x₂, x₃] (allDegB P) =
      eval ![x₁, x₂, x₃] (allDegBeta P) * c + eval ![x₁, x₂, x₃] (allDegDelta P) := by
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
    rfl
  have a1 := (eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ x₂ x₃).1
  have b1 := (eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ x₂ x₃).2
  have a0 := (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  have b0 := (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2
  rw [hA] at a1 a0
  rw [hB] at b1 b0
  rw [hA0] at a0
  rw [hB0] at b0
  unfold poleGradE
  rw [a1, b1]
  linear_combination -diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m * a0 +
    diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * b0

end PoleGrad

section S2PoleGradSplit

variable {K : Type*} [Field K]

/-- `E` lies on one of the four lines spanned by `(1,−1,0,0)`, `(0,1,−1,0)`, `(0,0,1,−1)`,
`(1,−1,1,−1)`. -/
def OnFaceLine (E : Fin 4 → K) : Prop :=
  (E 1 = -E 0 ∧ E 2 = 0 ∧ E 3 = 0) ∨ (E 0 = 0 ∧ E 2 = -E 1 ∧ E 3 = 0) ∨
    (E 0 = 0 ∧ E 1 = 0 ∧ E 3 = -E 2) ∨ (E 1 = -E 0 ∧ E 2 = E 0 ∧ E 3 = -E 0)

/-- **OPEN residual of S2 (zero weight-3 gradient).** `Q` is in S2 and `poleGradE Q = 0` at every
generic pole triple and every `x₃`: the weight-3 part of the gradient of `Q` vanishes at the
layered points `(ψ(x₁, x₂), x₁, x₂, x₃, φ)`. -/
def HypWorldIIS2PoleGradZero (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      ∀ m : Fin 4, poleGradE Q x₀ x₁ x₂ x₃ m = 0) →
    False

/-- **OPEN residual of S2 (weight-3 gradient on a face line).** `Q` is in S2 and at some generic
pole triple and some `x₃`, `poleGradE Q` is nonzero. Then it lies on one of the four face lines
(`poleGradE_strata_of_genericPoleTriple`); this consequence is part of the hypotheses. -/
def HypWorldIIS2PoleGradLine (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      (∃ m : Fin 4, poleGradE Q x₀ x₁ x₂ x₃ m ≠ 0) →
      OnFaceLine (poleGradE Q x₀ x₁ x₂ x₃) → False

/-- **Conditional S2, fourth split.** `HypWorldIIS2` follows from the two weight-3 gradient
strata at generic pole triples. No residual at exceptional pole triples is needed. -/
theorem hypWorldIIS2_of_poleGrad_split [IsAlgClosed K] [CharZero K]
    (hZ : HypWorldIIS2PoleGradZero K) (hL : HypWorldIIS2PoleGradLine K) : HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i 0
  by_cases hall : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      ∀ m : Fin 4, poleGradE Q x₀ x₁ x₂ x₃ m = 0
  · exact hZ Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hall
  · push Not at hall
    obtain ⟨x₀, x₁, x₂, x₃, hgen, hne⟩ := hall
    exact hL Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x₀ x₁ x₂ x₃ hgen hne
      (poleGradE_strata_of_genericPoleTriple hC.multiAffine hcross hΔ hW0R hgen x₃)

end S2PoleGradSplit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
