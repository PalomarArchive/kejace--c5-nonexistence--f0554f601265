module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleJet

/-!
# World II, stratum `(1,1)`: the boundary pairs `(0,1)`, `(0,3)`, `(3,2)` (lane L4s)

**`HypWorldIIN11` is OPEN in Lean.** This module states, as exact named Props, the two steps of the
informal proof of `docs/conjectures/o1-branch2-world2.md`, §15, for the boundary pairs, proves
(kernel-checked) that they imply the pair statements `N11PairHyp`, and proves the algebraic lemma
that turns the limit identities of one case into the facet statement.

* `HypN11PiFacetAt K n₀ n₀'` (OPEN; Theorem 15.5 of the dossier, informal): in the `(1,1)` stratum
  at the pair `(n₀, n₀')`, the top solve of `Q` on the profiles "bottom `b`, weight 1 `x₁`, weight 2
  `x₂`, weight 3 free" depends only on the weight-3 value at `lagW3 n₀`. This is `HypN11PiFacet` at
  one pair. The informal proof takes limits of the cross identity along paths of initial data into
  a layered point on the pole of the lower solve (`crossPoly4_path_limit_pair`,
  `layeredZero_firstOrder_pair_cross` of lane L7h are the Lean tools), in three cases: `botTopDisc`
  of order 1 at the middle profile; order 2 with `β' ≠ 0`; order 2 with `β' = 0`.
* `HypN11WtOneEqOfPiFacetAt K n₀ n₀'` (OPEN; Theorem 15.6 of the dossier, informal, for
  `n₀ ∈ {0, 3}`): in the stratum, the facet statement implies that `botTopDisc Q` vanishes on every
  profile whose four weight-1 values are equal.
* `n11PairHyp_of_piFacetAt_of_wtOneEq` (kernel-checked): the two Props give `N11PairHyp K n₀ n₀'`
  (by `false_of_botTopDisc_eq_zero_of_wtOneEq`).
* `hypWorldIIN11_of_goodPureLag_of_boundaryPiFacet` (kernel-checked): `HypWorldIIN11` from the three
  good-pair statements of lane L4r and the two Props at the pairs `(0,1)`, `(0,3)`, `(3,2)`.
* `crossΞ_zero_of_poleLimits` (kernel-checked; Lemma 15.3 of the dossier with the identities of the
  case "order 2, `β' ≠ 0`"): for a pair `A`, `B` of polynomials in the four weight-3 values, of degree
  at most one in the value at slot `1`, with `A ≠ 0` at the diagonal point `φ`, the three families of
  cross identities delivered by the limit configurations C1, C3 (pair `(0,1)`) or E1, E2 (pair
  `(0,3)`) imply the cross identity for every two points with the same value at slot `0`.
  `crossΞ_vec_of_cofinite` extends a cross identity along a polynomial curve from the complement of
  finitely many points to all points (the limit identities are obtained for limit values `≠ φ`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section World2N1N1BoundarySec

variable {K : Type*} [Field K]

/-- **OPEN (Theorem 15.5 of `docs/conjectures/o1-branch2-world2.md`; informal proof for the pairs
`(0,1)`, `(0,3)`, `(3,2)`).** `HypN11PiFacet` at one pair `(n₀, n₀')`: in the `(1,1)` stratum the
pairs (constant term, slope) of `Q` in the top variable, on the profiles "bottom `b`, weight 1 `x₁`,
weight 2 `x₂`, weight 3 `u`", are proportional for two weight-3 vectors with the same value at
`n₀`. -/
def HypN11PiFacetAt (K : Type*) [Field K] (n₀ n₀' : Fin 4) : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 n₀) ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    ∀ (b x₁ x₂ : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
      eval u (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u' (GlobalO1LevelIdeal.topA Q b x₁ x₂) =
        eval u' (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u (GlobalO1LevelIdeal.topA Q b x₁ x₂)

/-- **OPEN (Theorem 15.6 of `docs/conjectures/o1-branch2-world2.md`; informal proof for
`n₀ ∈ {0, 3}`).** In the `(1,1)` stratum at the pair `(n₀, n₀')`, if the top solve on the profiles
"bottom `b`, weight 1 `x₁`, weight 2 `x₂`, weight 3 free" depends only on the weight-3 value at
`lagW3 n₀`, then `botTopDisc Q` vanishes on every profile with equal weight-1 values. -/
def HypN11WtOneEqOfPiFacetAt (K : Type*) [Field K] (n₀ n₀' : Fin 4) : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 n₀) ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    (∀ (b x₁ x₂ : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
      eval u (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u' (GlobalO1LevelIdeal.topA Q b x₁ x₂) =
        eval u' (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u (GlobalO1LevelIdeal.topA Q b x₁ x₂)) →
    ∀ M : Vertex 4 → K, WtOneEq M → eval M (botTopDisc Q) = 0

/-- **Kernel-checked.** `HypN11PiFacet` is the conjunction of its pair statements. -/
theorem hypN11PiFacet_of_forall_at (h : ∀ n₀ n₀' : Fin 4, HypN11PiFacetAt K n₀ n₀') :
    HypN11PiFacet K := by
  intro Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
  exact h n₀ n₀' Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'

/-- **Kernel-checked.** The facet statement at a pair and its consequence on the profiles with
equal weight-1 values exclude the pair: `botTopDisc Q` cannot vanish on all those profiles
(`false_of_botTopDisc_eq_zero_of_wtOneEq`). -/
theorem n11PairHyp_of_piFacetAt_of_wtOneEq [IsAlgClosed K] [CharZero K] {n₀ n₀' : Fin 4}
    (hF : HypN11PiFacetAt K n₀ n₀') (hV : HypN11WtOneEqOfPiFacetAt K n₀ n₀') :
    N11PairHyp K n₀ n₀' := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  exact false_of_botTopDisc_eq_zero_of_wtOneEq (allDegCandidate_of_isBHCCPoly hQ).1
    (allDegCandidate_of_isBHCCPoly hR).1 hα hΔ hreg hregR hn₀ hother hn₀' hother'
    (hV Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      (hF Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'))

/-- **Kernel-checked: the exact residual after lane L4s.** `HypWorldIIN11` follows from
* `HypN11UpperPureLagAt K 1 2`, `HypN11UpperPureLagAt K 1 3`, `HypN11UpperPureLagAt K 2 0`
  (OPEN in Lean; informal proof with exact certificates in §13 of the dossier), and
* `HypN11PiFacetAt` and `HypN11WtOneEqOfPiFacetAt` at the boundary pairs `(0,1)`, `(0,3)`, `(3,2)`
  (OPEN in Lean; informal proof in §15 of the dossier). -/
theorem hypWorldIIN11_of_goodPureLag_of_boundaryPiFacet [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2) (h13 : HypN11UpperPureLagAt K 1 3)
    (h20 : HypN11UpperPureLagAt K 2 0)
    (hF01 : HypN11PiFacetAt K 0 1) (hV01 : HypN11WtOneEqOfPiFacetAt K 0 1)
    (hF03 : HypN11PiFacetAt K 0 3) (hV03 : HypN11WtOneEqOfPiFacetAt K 0 3)
    (hF32 : HypN11PiFacetAt K 3 2) (hV32 : HypN11WtOneEqOfPiFacetAt K 3 2) :
    HypWorldIIN11 K :=
  hypWorldIIN11_of_goodPureLag_of_boundary h12 h13 h20
    (n11PairHyp_of_piFacetAt_of_wtOneEq hF01 hV01)
    (n11PairHyp_of_piFacetAt_of_wtOneEq hF03 hV03)
    (n11PairHyp_of_piFacetAt_of_wtOneEq hF32 hV32)

/-! ### The algebraic step (Lemma 15.3 of the dossier) -/

/-- The cross expression of a pair `(A, B)` (slope, constant term) at two points: it vanishes
exactly when the pairs `(B u, A u)` and `(B u', A u')` are proportional. -/
def crossΞ (A B : MvPolynomial (Fin 4) K) (u u' : Fin 4 → K) : K :=
  eval u B * eval u' A - eval u' B * eval u A

theorem crossΞ_symm (A B : MvPolynomial (Fin 4) K) {u u' : Fin 4 → K}
    (h : crossΞ A B u u' = 0) : crossΞ A B u' u = 0 := by
  unfold crossΞ at h ⊢
  linear_combination -h

/-- Transitivity of proportionality through a point where the slope is not zero. -/
theorem crossΞ_trans {A B : MvPolynomial (Fin 4) K} {p m n : Fin 4 → K}
    (h1 : crossΞ A B p m = 0) (h2 : crossΞ A B m n = 0) :
    eval m A * crossΞ A B p n = 0 := by
  unfold crossΞ at h1 h2 ⊢
  linear_combination (eval n A) * h1 + (eval p A) * h2

/-- The polynomial in one variable obtained by restricting `A` to a polynomial curve. -/
private def pathPoly (A : MvPolynomial (Fin 4) K) (g : Fin 4 → Polynomial K) : Polynomial K :=
  eval₂ Polynomial.C g A

private theorem pathPoly_eval (A : MvPolynomial (Fin 4) K) (g : Fin 4 → Polynomial K) (t : K) :
    (pathPoly A g).eval t = eval (fun n ↦ (g n).eval t) A := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C g A
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext a; simp
  rw [hc] at h
  exact h

private theorem eval_eq_zero_of_cofinite [Infinite K] {G H : Polynomial K} (hH : H ≠ 0)
    (h : ∀ t : K, H.eval t ≠ 0 → G.eval t = 0) (t : K) : G.eval t = 0 := by
  have hGH : G * H = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases hs : H.eval s = 0
    · rw [hs, mul_zero]
    · rw [h s hs, zero_mul]
  rcases mul_eq_zero.mp hGH with hG | hH'
  · rw [hG, Polynomial.eval_zero]
  · exact absurd hH' hH

private theorem vec4_eval (r0 r1 r2 r3 : Polynomial K) (s : K) :
    (fun n : Fin 4 ↦ ((![r0, r1, r2, r3] : Fin 4 → Polynomial K) n).eval s) =
      ![r0.eval s, r1.eval s, r2.eval s, r3.eval s] := by
  funext n
  fin_cases n <;> rfl

/-- **Kernel-checked.** A cross identity along a polynomial curve that holds at every parameter
`s ≠ c` where the slope `A` does not vanish on a second polynomial curve (not identically zero
there) holds at every parameter. -/
theorem crossΞ_vec_of_cofinite [Infinite K] (A B : MvPolynomial (Fin 4) K)
    (p0 p1 p2 p3 q0 q1 q2 q3 d0 d1 d2 d3 : Polynomial K) (c : K)
    (hH : ∃ s : K, eval ![d0.eval s, d1.eval s, d2.eval s, d3.eval s] A ≠ 0)
    (h : ∀ s : K, s ≠ c → eval ![d0.eval s, d1.eval s, d2.eval s, d3.eval s] A ≠ 0 →
      crossΞ A B ![p0.eval s, p1.eval s, p2.eval s, p3.eval s]
        ![q0.eval s, q1.eval s, q2.eval s, q3.eval s] = 0) (t : K) :
    crossΞ A B ![p0.eval t, p1.eval t, p2.eval t, p3.eval t]
      ![q0.eval t, q1.eval t, q2.eval t, q3.eval t] = 0 := by
  let G : Polynomial K := pathPoly B ![p0, p1, p2, p3] * pathPoly A ![q0, q1, q2, q3] -
    pathPoly B ![q0, q1, q2, q3] * pathPoly A ![p0, p1, p2, p3]
  have hGev : ∀ s : K, G.eval s = crossΞ A B ![p0.eval s, p1.eval s, p2.eval s, p3.eval s]
      ![q0.eval s, q1.eval s, q2.eval s, q3.eval s] := by
    intro s
    simp only [G, crossΞ, Polynomial.eval_sub, Polynomial.eval_mul, pathPoly_eval, vec4_eval]
  have hDev : ∀ s : K, (pathPoly A ![d0, d1, d2, d3]).eval s =
      eval ![d0.eval s, d1.eval s, d2.eval s, d3.eval s] A := by
    intro s
    rw [pathPoly_eval, vec4_eval]
  have hDne : pathPoly A ![d0, d1, d2, d3] ≠ 0 := by
    obtain ⟨s, hs⟩ := hH
    intro h0
    apply hs
    rw [← hDev, h0, Polynomial.eval_zero]
  have hHne : (Polynomial.X - Polynomial.C c) * pathPoly A ![d0, d1, d2, d3] ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hDne
  rw [← hGev]
  refine eval_eq_zero_of_cofinite hHne (fun s hs ↦ ?_) t
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hs
  rw [hGev]
  refine h s (fun hsc ↦ hs ?_) (fun hD ↦ hs ?_)
  · rw [hsc, sub_self, zero_mul]
  · rw [hDev, hD, mul_zero]

/-- **Kernel-checked (Lemma 15.3 of `docs/conjectures/o1-branch2-world2.md`, with the identities of
the case "`botTopDisc` of order 2, `β' ≠ 0`", `n₀ = 0`).** Let `A`, `B` have degree at most one in
the value at slot `1`, and let `A ≠ 0` at the diagonal point `(φ, φ, φ, φ)`. Suppose the cross
identities
* `h1`: between `(τ, τ, φ, φ)` and `(τ, τ, a, φ)`,
* `h2`: between `(τ, τ, a, φ)` and `(τ, τ, a, b)`,
* `h3`: between `(τ, φ, a, b)` and `(τ, τ, a, b)`
hold for all `τ, a, b`. Then the cross identity holds for every two points with the same value at
slot `0`: the quotient `-B/A` depends only on that value. (`h1`, `h2` come from the limit
configuration C1 or E1 of the dossier and `h3` from C3 or E2; they are obtained there for limit
values `≠ φ` and extend to all values by `crossΞ_vec_of_cofinite`.) -/
theorem crossΞ_zero_of_poleLimits [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hA : A.degreeOf 1 ≤ 1) (hB : B.degreeOf 1 ≤ 1) {φ : K}
    (hG1 : eval ![φ, φ, φ, φ] A ≠ 0)
    (h1 : ∀ τ a : K, crossΞ A B ![τ, τ, φ, φ] ![τ, τ, a, φ] = 0)
    (h2 : ∀ τ a b : K, crossΞ A B ![τ, τ, a, φ] ![τ, τ, a, b] = 0)
    (h3 : ∀ τ a b : K, crossΞ A B ![τ, φ, a, b] ![τ, τ, a, b] = 0)
    (u u' : Fin 4 → K) (h0 : u 0 = u' 0) : crossΞ A B u u' = 0 := by
  -- (I) at the parameters `τ` where the slope does not vanish at `(τ, τ, φ, φ)`
  have hI_good : ∀ τ : K, eval ![τ, τ, φ, φ] A ≠ 0 → ∀ a b : K,
      crossΞ A B ![τ, τ, φ, φ] ![τ, τ, a, b] = 0 := by
    intro τ hD a b
    have key := crossΞ_vec_of_cofinite A B (Polynomial.C τ) (Polynomial.C τ) (Polynomial.C φ)
      (Polynomial.C φ) (Polynomial.C τ) (Polynomial.C τ) Polynomial.X (Polynomial.C b)
      (Polynomial.C τ) (Polynomial.C τ) Polynomial.X (Polynomial.C φ) φ
      ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact hD⟩
      (by
        intro s _ hs
        simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
        exact (mul_eq_zero.mp (crossΞ_trans (h1 τ s) (h2 τ s b))).resolve_left hs) a
    simp only [Polynomial.eval_C, Polynomial.eval_X] at key
    exact key
  -- (I) for all parameters
  have hI : ∀ τ a b : K, crossΞ A B ![τ, τ, φ, φ] ![τ, τ, a, b] = 0 := by
    intro τ a b
    have key := crossΞ_vec_of_cofinite A B Polynomial.X Polynomial.X (Polynomial.C φ)
      (Polynomial.C φ) Polynomial.X Polynomial.X (Polynomial.C a) (Polynomial.C b)
      Polynomial.X Polynomial.X (Polynomial.C φ) (Polynomial.C φ) φ
      ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact hG1⟩
      (by
        intro s _ hs
        simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
        exact hI_good s hs a b) τ
    simp only [Polynomial.eval_C, Polynomial.eval_X] at key
    exact key
  -- (II): the root `φ` at slot `1`
  have hII_good : ∀ τ : K, eval ![τ, τ, φ, φ] A ≠ 0 → ∀ a b : K,
      crossΞ A B ![τ, φ, a, b] ![τ, τ, φ, φ] = 0 := by
    intro τ hD a b
    -- in `b`, for the `a` where the slope does not vanish at `(τ, τ, a, φ)`
    have hb : ∀ a : K, eval ![τ, τ, a, φ] A ≠ 0 → ∀ b : K,
        crossΞ A B ![τ, φ, a, b] ![τ, τ, φ, φ] = 0 := by
      intro a ha b
      have key := crossΞ_vec_of_cofinite A B (Polynomial.C τ) (Polynomial.C φ) (Polynomial.C a)
        Polynomial.X (Polynomial.C τ) (Polynomial.C τ) (Polynomial.C φ) (Polynomial.C φ)
        (Polynomial.C τ) (Polynomial.C τ) (Polynomial.C a) Polynomial.X φ
        ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact ha⟩
        (by
          intro s _ hs
          simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
          exact (mul_eq_zero.mp (crossΞ_trans (h3 τ a s)
            (crossΞ_symm A B (hI τ a s)))).resolve_left hs) b
      simp only [Polynomial.eval_C, Polynomial.eval_X] at key
      exact key
    have key := crossΞ_vec_of_cofinite A B (Polynomial.C τ) (Polynomial.C φ) Polynomial.X
      (Polynomial.C b) (Polynomial.C τ) (Polynomial.C τ) (Polynomial.C φ) (Polynomial.C φ)
      (Polynomial.C τ) (Polynomial.C τ) Polynomial.X (Polynomial.C φ) φ
      ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact hD⟩
      (by
        intro s _ hs
        simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
        exact hb s hs b) a
    simp only [Polynomial.eval_C, Polynomial.eval_X] at key
    exact key
  have hII : ∀ τ a b : K, crossΞ A B ![τ, φ, a, b] ![τ, τ, φ, φ] = 0 := by
    intro τ a b
    have key := crossΞ_vec_of_cofinite A B Polynomial.X (Polynomial.C φ) (Polynomial.C a)
      (Polynomial.C b) Polynomial.X Polynomial.X (Polynomial.C φ) (Polynomial.C φ)
      Polynomial.X Polynomial.X (Polynomial.C φ) (Polynomial.C φ) φ
      ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact hG1⟩
      (by
        intro s _ hs
        simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
        exact hII_good s hs a b) τ
    simp only [Polynomial.eval_C, Polynomial.eval_X] at key
    exact key
  -- two roots `τ ≠ φ` at slot `1` of an affine function
  have hroot : ∀ τ : K, τ ≠ φ → ∀ a b c : K,
      crossΞ A B ![τ, c, a, b] ![τ, τ, φ, φ] = 0 := by
    intro τ hτ a b c
    have hupd : ∀ y : K, Function.update (![τ, 0, a, b] : Fin 4 → K) 1 y = ![τ, y, a, b] := by
      intro y
      funext n
      fin_cases n <;> simp [Function.update]
    have hAy : ∀ y : K, eval ![τ, y, a, b] A =
        y * eval ![τ, 0, a, b] (pderiv 1 A) + eval ![τ, 0, a, b] A := by
      intro y
      have h := eval_update_of_degreeOf_le_one hA ![τ, 0, a, b] y
      rw [hupd y, hupd 0] at h
      exact h
    have hBy : ∀ y : K, eval ![τ, y, a, b] B =
        y * eval ![τ, 0, a, b] (pderiv 1 B) + eval ![τ, 0, a, b] B := by
      intro y
      have h := eval_update_of_degreeOf_le_one hB ![τ, 0, a, b] y
      rw [hupd y, hupd 0] at h
      exact h
    have hτr := crossΞ_symm A B (hI τ a b)
    have hφr := hII τ a b
    unfold crossΞ at hτr hφr ⊢
    rw [hAy τ, hBy τ] at hτr
    rw [hAy φ, hBy φ] at hφr
    rw [hAy c, hBy c]
    have hP1 : eval ![τ, 0, a, b] (pderiv 1 B) * eval ![τ, τ, φ, φ] A -
        eval ![τ, τ, φ, φ] B * eval ![τ, 0, a, b] (pderiv 1 A) = 0 := by
      have h' : (τ - φ) * (eval ![τ, 0, a, b] (pderiv 1 B) * eval ![τ, τ, φ, φ] A -
          eval ![τ, τ, φ, φ] B * eval ![τ, 0, a, b] (pderiv 1 A)) = 0 := by
        linear_combination hτr - hφr
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hτ)
    linear_combination hτr + (c - τ) * hP1
  -- the facet at the parameters `τ ≠ φ` with nonzero slope at `(τ, τ, φ, φ)`
  have hgood : ∀ τ : K, τ ≠ φ → eval ![τ, τ, φ, φ] A ≠ 0 → ∀ c a b c' a' b' : K,
      crossΞ A B ![τ, c, a, b] ![τ, c', a', b'] = 0 := by
    intro τ hτ hD c a b c' a' b'
    exact (mul_eq_zero.mp (crossΞ_trans (hroot τ hτ a b c)
      (crossΞ_symm A B (hroot τ hτ a' b' c')))).resolve_left hD
  -- all parameters
  have key := crossΞ_vec_of_cofinite A B Polynomial.X (Polynomial.C (u 1)) (Polynomial.C (u 2))
    (Polynomial.C (u 3)) Polynomial.X (Polynomial.C (u' 1)) (Polynomial.C (u' 2))
    (Polynomial.C (u' 3)) Polynomial.X Polynomial.X (Polynomial.C φ) (Polynomial.C φ) φ
    ⟨φ, by simp only [Polynomial.eval_C, Polynomial.eval_X]; exact hG1⟩
    (by
      intro s hsφ hs
      simp only [Polynomial.eval_C, Polynomial.eval_X] at hs ⊢
      exact hgood s hsφ hs (u 1) (u 2) (u 3) (u' 1) (u' 2) (u' 3)) (u 0)
  simp only [Polynomial.eval_C, Polynomial.eval_X] at key
  have hu : u = ![u 0, u 1, u 2, u 3] := by
    funext n
    fin_cases n <;> rfl
  have hu' : u' = ![u 0, u' 1, u' 2, u' 3] := by
    funext n
    fin_cases n
    · exact h0.symm
    · rfl
    · rfl
    · rfl
  rw [hu, hu']
  exact key

end World2N1N1BoundarySec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
