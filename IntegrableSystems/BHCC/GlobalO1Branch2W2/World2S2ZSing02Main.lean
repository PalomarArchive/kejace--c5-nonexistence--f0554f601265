/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB3a
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB3b
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4a
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b1c1s
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b1cc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5a1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5a2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5b1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5b2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5bw
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB5c
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB6i
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02NL

/-!
# Sing cell `{0,2}`: the gradient lies in the exceptional locus (`World2S2ZSing02Main`)

The reduction of `docs/conjectures/o1-sing02-close.md` (sections 4 and 6, objectives 1-3 of
section 7), kernel-checked, with one chart left as a hypothesis.

* `s02_good_of_locus`: every point of `CertTwo02Locus` with `g 1 = g 3 = 0`, `g 0 g 2 ≠ 0` and
  `c 0 + c 1 + c 2 + c 3 = 0` lies in `F1 ∪ … ∪ F7`, or has a set of onto faces with a kill K1 or
  K3 (`S02GoodP`). The case split follows the disjuncts of `CertTwo02Locus`: twelve rational charts
  (`B1 … B5c`), the piece `B5bw` of the disjunct `B5b` with `c ≠ 0` (where `t ^ 2 - t + 1 = 0`)
  and the disjunct `B6i` (`g0 ^ 2 + g2 ^ 2 = 0`, chart `g2 = i g0` with `i ^ 2 = -1`). On each
  chart the generated case tree (`World2S2ZSing02Tree*`) ends in dual closure certificates or in
  leaves of `F1 … F7`; the two algebraic charts carry the relation as a hypothesis `hrel`.
* The root of chart `B4b1` is certified (K3, faces `{1,2,4}`) only off the zero set of the
  nonlinear factor `f = c1 (c0 ^ 2 s - a5 (2 c0 + c1)) a4 - a5 c0 ^ 2 s (c0 + c1)`. Its zero set
  is covered by the charts `B4b1c1s` (`c1 = 0`), `B4b1cc` (`c0 ^ 2 s = a5 (2 c0 + c1)`) and the
  scaled chart `B4b1nl` with its nonlinear node `B4b1nlg` (`World2S2ZSing02NL`).
* `singData_two02_exc`: for `SingData Q` with `W₃` support `{0,2}`, the normalized gradient at
  every nondegenerate `x` lies in `F1 ∪ … ∪ F7` (a kill contradicts `SingData.hS2Z`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable (K : Type*) [Field K]

variable {K} [CharZero K]

/-- The zero set of the nonlinear factor of the root of chart `B4b1`: charts `B4b1c1s`,
`B4b1cc` and `B4b1nl` (`s02_chartB4b1nl`). -/
theorem s02_B4b1_nl (g0 c0 c1 s a4 a5 : K) (hg0 : g0 ≠ 0) :
    c0 ≠ 0 → (c1 + (2 * c0)) ≠ 0 → a5 ≠ 0 →
      (((-1) * a4 * a5 * (c1 ^ 2)) + ((-1) * a5 * s * (c0 ^ 3)) + (a4 * c1 * s * (c0 ^ 2)) +
        ((-1) * a5 * c1 * s * (c0 ^ 2)) + ((-2) * a4 * a5 * c0 * c1)) = 0 →
      S02GoodP c0 c1 c0 ((((-1) * c1) + ((-2) * c0))) ((c0 * s)) ((c1 * s)) a5 ((c0 * s)) a4 a5
        g0 g0 := by
  intro hc0 h2 ha5 hf
  by_cases hc1 : c1 = 0
  · subst hc1
    have hs : s = 0 := by
      have : (a5 * c0 ^ 3) * s = 0 := by linear_combination -hf
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha5 (pow_ne_zero 3 hc0))
    subst hs
    exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring) (s02_node_B4b1c1s_0 g0 c0 a4 a5 hg0)
  by_cases hD : c0 ^ 2 * s - a5 * (2 * c0 + c1) = 0
  · have hprod : (a5 * c0 ^ 2) * (s * (c0 + c1)) = 0 := by
      linear_combination -hf + c1 * a4 * hD
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero ha5 (pow_ne_zero 2 hc0))) with hs | hcc
    · exfalso
      subst hs
      exact h2 ((mul_eq_zero.mp (show a5 * (c1 + 2 * c0) = 0 by linear_combination -hD)).resolve_left ha5)
    · have hc1' : c1 = -c0 := by linear_combination hcc
      subst hc1'
      have ha5' : a5 = c0 * s := by
        have : c0 * (c0 * s - a5) = 0 := by linear_combination hD
        linear_combination -((mul_eq_zero.mp this).resolve_left hc0)
      subst ha5'
      exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring) (by ring) (by ring) (s02_node_B4b1cc_0 g0 c0 s a4 hg0)
  · exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring)
      (s02_chartB4b1nl g0 c0 c1 s a4 a5 hg0 hc0 h2 ha5 hc1 hD (by linear_combination hf))

/-- **The exceptional dichotomy on `CertTwo02Locus`.** -/
theorem s02_good_of_locus {c : Fin 4 → K} {a : Fin 6 → K}
    {g : Fin 4 → K} (hloc : CertTwo02Locus c a g) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0)
    (hc : c 0 + c 1 + c 2 + c 3 = 0) :
    S02GoodP (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 2) := by
  rcases hloc with ⟨hc0, hc2, ha0, ha3, ha4, ha25⟩ | ⟨hc0, hc1, hc2, ha2, ha3, ha4, ha5⟩ |
    ⟨hc1, hc2, ha2, lam, e1, e2, e3, e4⟩ | ⟨hg, ha25, h4⟩ | ⟨hg, h5⟩ |
    ⟨hgg, hc3, ha4, hc02, ha03, ha52, hc01, ha10⟩
  · -- B1
    obtain ⟨s, hs⟩ : ∃ s, a 2 = g 0 * s := ⟨a 2 / g 0, by field_simp⟩
    have h5 : a 5 = g 2 * s := mul_left_cancel₀ hg0 (by linear_combination ha25 + g 2 * hs)
    have h3 : c 3 = -c 1 := by linear_combination hc - hc0 - hc2
    rw [hc0, hc2, h3, ha0, ha3, ha4, hs, h5]
    exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring)
      (s02_node_B1_0 (c 1) (a 1) s (g 0) (g 2) hg0 hg2)
  · -- B2
    have h3 : c 3 = 0 := by linear_combination hc - hc0 - hc1 - hc2
    rw [hc0, hc1, hc2, h3, ha2, ha3, ha4, ha5]
    exact s02_node_B2_0 (a 0) (a 1) (g 0) (g 2) hg0 hg2
  · -- B3: the `lam` disjunct
    have hc03 : c 0 + c 3 = 0 := by linear_combination hc - hc1 - hc2
    have hg2' : g 2 = -(g 0 * lam ^ 2) := by linear_combination e1
    have hl : c 3 * (lam - 1) = 0 := by linear_combination e2 - hc03
    rcases mul_eq_zero.mp hl with h3 | hl1
    · -- B3a: `c = 0`
      have hlam : lam ≠ 0 := by
        rintro rfl; exact hg2 (by linear_combination e1)
      have h0 : c 0 = 0 := by linear_combination hc03 - h3
      have h4' : a 4 = -(a 1 * lam) := by linear_combination e3
      have h5' : a 5 = -(a 0 * lam ^ 2) - a 3 * lam :=
        mul_left_cancel₀ hg0 (by linear_combination e4 + a 0 * e1)
      rw [hc1, hc2, h3, h0, ha2, h4', h5', hg2']
      exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring) (by ring) (by ring)
        (s02_node_B3a_0 lam (g 0) (a 0) (a 1) (a 3) hg0 hlam)
    · -- B3b: `lam = 1`
      have hl1' : lam = 1 := by linear_combination hl1
      subst hl1'
      have h0 : c 0 = -c 3 := by linear_combination hc03
      have h4' : a 4 = -a 1 := by linear_combination e3
      have h5' : a 5 = -a 0 - a 3 := mul_left_cancel₀ hg0 (by linear_combination e4 + a 0 * e1)
      rw [hc1, hc2, h0, ha2, h4', h5', hg2']
      exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring) (by ring) (by ring)
        (s02_node_B3b_0 (g 0) (c 3) (a 0) (a 1) (a 3) hg0)
  · -- B4: `g 0 = g 2`, `a 2 = a 5`
    rcases h4 with ⟨hc1, ha1⟩ | ⟨hc02, ha03, hca⟩
    · -- B4a
      have h3 : c 3 = -c 0 - c 2 := by linear_combination hc - hc1
      rw [hc1, ha1, h3, ha25, ← hg]
      exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring) (by ring) (by ring)
        (s02_node_B4a_0 (g 0) (c 0) (c 2) (a 0) (a 3) (a 4) (a 5) hg0)
    · by_cases hcc : c 0 = 0 ∧ c 1 = 0
      · -- B4b2: `c = 0`
        obtain ⟨hc0, hc1⟩ := hcc
        have h2 : c 2 = 0 := by rw [← hc02, hc0]
        have h3 : c 3 = 0 := by linear_combination hc - hc0 - hc1 - h2
        rw [hc0, hc1, h2, h3, ← ha03, ha25, ← hg]
        exact s02_node_B4b2_0 (g 0) (a 0) (a 1) (a 4) (a 5) hg0
      · -- B4b1: `(a 0, a 1) = s (c 0, c 1)`
        obtain ⟨s, hs0, hs1⟩ : ∃ s, a 0 = c 0 * s ∧ a 1 = c 1 * s := by
          by_cases hc0 : c 0 = 0
          · have hc1 : c 1 ≠ 0 := fun h ↦ hcc ⟨hc0, h⟩
            refine ⟨a 1 / c 1, ?_, by field_simp⟩
            have : c 1 * a 0 = 0 := by rw [← hca, hc0, zero_mul]
            rw [(mul_eq_zero.mp this).resolve_left hc1, hc0, zero_mul]
          · refine ⟨a 0 / c 0, by field_simp, ?_⟩
            field_simp
            linear_combination hca
        have h3 : c 3 = -c 1 - 2 * c 0 := by linear_combination hc + hc02
        rw [← hc02, h3, ← ha03, hs0, hs1, ha25, ← hg]
        exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) (by ring) (by ring) (by ring)
          (s02_node_B4b1_0 (g 0) (c 0) (c 1) s (a 4) (a 5) hg0
            (s02_B4b1_nl (g 0) (c 0) (c 1) s (a 4) (a 5) hg0))
  · -- B5: `g 0 + g 2 = 0`
    have hg2' : g 2 = -g 0 := by linear_combination hg
    rcases h5 with ⟨ha0, ha3, t, e1, e2, e3, e4, e5⟩ | ⟨hc3, ha03, ha01, t, e1, e2, e3, e4⟩ |
      ⟨hc0, hc1, hc2, hc3, ha2, ha4, ha5, ha013⟩
    · by_cases hc2 : c 2 = 0
      · -- B5a1
        have h0 : c 0 = -(c 1 * t) := by linear_combination e1
        have h3 : c 3 = -c 1 + c 1 * t := by linear_combination hc - e1 - hc2
        have h5' : a 5 = -a 2 - a 2 * t := by linear_combination e4
        have h4' : a 4 = (-1 / 2) * a 2 * t + (-1 / 2) * a 2 * t ^ 2 := by
          linear_combination (1 / 2 : K) * e5 + (t / 2) * e4
        rw [h0, hc2, h3, ha0, ha3, h4', h5', hg2']
        exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) (by ring) (by ring) (by ring)
          (s02_node_B5a1_0 t (c 1) (a 1) (a 2) (g 0) hg0)
      · -- B5a2: `t = -1`
        have ht : t = -1 := by
          have := (mul_eq_zero.mp e2).resolve_right hc2
          linear_combination this
        subst ht
        have h1 : c 1 = c 0 := by linear_combination -e1
        have h3 : c 3 = -c 2 - 2 * c 0 := by linear_combination hc + e1
        have h5' : a 5 = 0 := by linear_combination e4
        have h4' : a 4 = 0 := by linear_combination (1 / 2 : K) * e5 - (1 / 2 : K) * e4
        rw [h1, h3, ha0, ha3, h4', h5', hg2']
        exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) (by ring) (by ring) (by ring)
          (s02_node_B5a2_0 (c 0) (c 2) (a 1) (a 2) (g 0) hg0)
    · by_cases hc2 : c 2 = 0
      · have hc1 : c 1 = 0 := by linear_combination e2 - (1 - t) * hc2
        have hc0 : c 0 = 0 := by linear_combination e1 - (1 - t) * hc1
        have ha0 : a 0 = -a 1 := by linear_combination ha01
        by_cases ht : t = 0
        · -- B5b2
          subst ht
          have h5' : a 5 = -a 2 := by linear_combination e3
          rw [hc0, hc1, hc2, hc3, ← ha03, ha0, h5', hg2']
          exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
            (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
            (s02_node_B5b2_0 (a 1) (a 2) (a 4) (g 0) hg0)
        · -- B5b1
          have h4' : a 4 = a 1 := by
            linear_combination -((mul_eq_zero.mp e4).resolve_left ht)
          have h5' : a 5 = -a 2 + a 2 * t := by linear_combination e3
          rw [hc0, hc1, hc2, hc3, ← ha03, ha0, h4', h5', hg2']
          exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
            (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
            (s02_node_B5b1_0 t (a 1) (a 2) (g 0) hg0)
      · -- B5bw: `c ≠ 0` forces `t ^ 2 - t + 1 = 0`
        have hrel : 1 + t ^ 2 + (-1) * t = 0 :=
          (mul_eq_zero.mp (show c 2 * (1 + t ^ 2 + (-1) * t) = 0 by
            linear_combination hc - e1 - t * e2 - hc3)).resolve_left hc2
        have ht : t ≠ 0 := by
          rintro rfl; exact one_ne_zero (by linear_combination hrel)
        have h4' : a 4 = a 1 := by
          linear_combination -((mul_eq_zero.mp e4).resolve_left ht)
        have h0 : c 0 = -(c 2 * t) := by linear_combination e1 + (t - 1) * e2 + c 2 * hrel
        have h1 : c 1 = -c 2 + c 2 * t := by linear_combination e2
        have ha0 : a 0 = -a 1 := by linear_combination ha01
        have h5' : a 5 = -a 2 + a 2 * t := by linear_combination e3
        rw [h0, h1, hc3, ← ha03, ha0, h4', h5', hg2']
        exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
          (s02_node_B5bw_0 t (c 2) (a 1) (a 2) (g 0) hg0 hc2 ht hrel)
    · -- B5c
      have h3 : a 3 = -a 0 - a 1 := by linear_combination ha013
      rw [hc0, hc1, hc2, hc3, ha2, ha4, ha5, h3, hg2']
      exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring) (by ring) (by ring)
        (s02_node_B5c_0 (a 0) (a 1) (g 0) hg0)
  · -- B6i: `g 2 = i g 0` with `i ^ 2 = -1`
    obtain ⟨i, hi⟩ : ∃ i, g 2 = g 0 * i := ⟨g 2 / g 0, by field_simp⟩
    have hrel : 1 + i ^ 2 = 0 :=
      mul_left_cancel₀ (pow_ne_zero 2 hg0) (by rw [hi] at hgg; linear_combination hgg)
    have hi0 : i ≠ 0 := by
      rintro rfl; exact one_ne_zero (by linear_combination hrel)
    have h0' : c 0 = c 1 * i := mul_left_cancel₀ hg0 (by rw [hi] at hc01; linear_combination hc01)
    have hc1 : c 1 = 0 := by linear_combination hc - hc02 - hc3
    have hc0 : c 0 = 0 := by rw [h0', hc1, zero_mul]
    have hc2 : c 2 = 0 := by linear_combination hc02 - hc0
    have h1 : a 1 = a 0 * i := mul_left_cancel₀ hg0 (by rw [hi] at ha10; linear_combination ha10)
    have h5' : a 5 = a 2 * i := mul_left_cancel₀ hg0 (by rw [hi] at ha52; linear_combination ha52)
    have h3 : a 3 = -a 0 := by linear_combination ha03
    rw [hc0, hc1, hc2, hc3, h1, h3, ha4, h5', hi]
    exact S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring)
      (s02_node_B6i_0 i (a 0) (a 2) (g 0) hg0 hi0 hrel)

/-- **The gradient of the Sing cell `{0,2}` lies in the exceptional locus.** For `SingData Q` with
`W₃` support `{0,2}`, at every nondegenerate `x` the normalized gradient lies in `F1 ∪ … ∪ F7`. -/
theorem singData_two02_exc [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 2})
    (x : Fin 4 → K) (hx : NondegOnW3 Q {0, 2} x) :
    S02ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hloc := singData_two02_cert h hT x hx
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hev (q : Fin 4) := eval_clearedGradX Q (lagW3 q) x hαx
  have hgz (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
    have hev' := hev q
    rw [hq, map_zero] at hev'
    have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev'.symm).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hp0]
  have hgn (q : Fin 4) (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
    rw [hev q] at hq
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx
  have hg1 : normG Q x 1 = 0 :=
    hgz 1 (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
  have hg3 : normG Q x 3 = 0 :=
    hgz 3 (by by_contra hne; exact absurd ((hT 3).mp hne) (by decide))
  have hg0 : normG Q x 0 ≠ 0 := hgn 0 (hgx 0 (by decide))
  have hg2 : normG Q x 2 ≠ 0 := hgn 2 (hgx 2 (by decide))
  have hsum : normC Q x 0 + normC Q x 1 + normC Q x 2 + normC Q x 3 = 0 :=
    sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx
  rcases s02_good_of_locus hloc hg0 hg2 hsum with hexc | ⟨S, hkill⟩
  · exact hexc
  · exfalso
    have hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
        tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)
    rw [cagVec_eq_s02Nu _ _ _ hg1 hg3] at hG
    have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
      rwa [show ![x 1, x 2, x 3] = midTriple x from by funext i; fin_cases i <;> rfl]
    have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
      rwa [show ![x 0, x 1, x 2, x 3] = x from by funext i; fin_cases i <;> rfl]
    exact false_of_singKill h.hS2Z hα' hN' hG hkill

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
