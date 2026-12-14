/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b1nl
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02TreeB4b1nlg

/-!
# Sing cell `{0,2}`: the open chart `B4b1nl`

On chart `B4b1` (`g0 = g2`, `c = (c0, c1, c0, -2 c0 - c1)`, `a = (s c0, s c1, a5, s c0, a4, a5)`) the
root certificate has the nonlinear factor
`f = a4 c1 s c0 ^ 2 - a4 a5 c1 ^ 2 - 2 a4 a5 c0 c1 - a5 s c0 ^ 3 - a5 c1 s c0 ^ 2`.
Off `c1 = 0` and off `c0 ^ 2 s = a5 (2 c0 + c1)` (charts `B4b1c1s`, `B4b1cc`), `f = 0` solves for
`a4 = a5 c0 ^ 2 s (c0 + c1) / D`, `D = c1 (c0 ^ 2 s - a5 (2 c0 + c1))`. The chart `B4b1nl`
(`scripts/cas/o1-sing02-res/model02x.py`) is the vector `D ν`, which is polynomial; its certificate tree
has one nonlinear node with factor `2 a5 c0 + a5 c1 + c0 c1 s`, whose zero set is chart `B4b1nlg`
(`s = -a5 (2 c0 + c1) / (c0 c1)`, rescaled). Both transfers use `s02GoodP_of_smul`: a kill of `t ν`
with `t ≠ 0` is a kill of `ν`.

* `S02ChartB4b1nl`: the statement used by `s02_B4b1_nl`.
* `s02_chartB4b1nl`: its proof from the trees of `B4b1nl` and `B4b1nlg`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable (K : Type*) [Field K]

/-- **The open chart `B4b1nl`**: the points of chart `B4b1` on the zero set of the nonlinear factor,
with `c1 (c0 ^ 2 s - a5 (2 c0 + c1)) ≠ 0` and `c0 (2 c0 + c1) a5 ≠ 0`, lie in `F1 ∪ … ∪ F7` or have a
kill. -/
def S02ChartB4b1nl : Prop :=
  ∀ g0 c0 c1 s a4 a5 : K, g0 ≠ 0 → c0 ≠ 0 → c1 + 2 * c0 ≠ 0 → a5 ≠ 0 → c1 ≠ 0 →
    c0 ^ 2 * s - a5 * (2 * c0 + c1) ≠ 0 →
    c1 * (c0 ^ 2 * s - a5 * (2 * c0 + c1)) * a4 = a5 * c0 ^ 2 * s * (c0 + c1) →
    S02GoodP c0 c1 c0 (-c1 - 2 * c0) (c0 * s) (c1 * s) a5 (c0 * s) a4 a5 g0 g0

variable {K} [CharZero K]

/-- The nonlinear node of chart `B4b1nl`: on `2 a5 c0 + a5 c1 + c0 c1 s = 0` the scaled vector is a
nonzero multiple of the vector of chart `B4b1nlg` at `(c0 / g0, c1 / g0, a5 / g0)`. -/
theorem s02_B4b1nl_nonlin (g0 c0 c1 s a5 : K) (hg0 : g0 ≠ 0) (hD : c0 ^ 2 * s - a5 * (2 * c0 + c1) ≠ 0) :
    c0 ≠ 0 → a5 ≠ 0 → (c1 + (2 * c0)) ≠ 0 → ((a5 * c1) + (2 * a5 * c0) + (c0 * c1 * s)) = 0 → c1 ≠ 0 →
      S02GoodP (((c1 * s * (c0 ^ 3)) + ((-1) * a5 * c0 * (c1 ^ 2)) + ((-2) * a5 * c1 * (c0 ^ 2)))) ((((-1) * a5 * (c1 ^ 3)) + (s * (c0 ^ 2) * (c1 ^ 2)) + ((-2) * a5 * c0 * (c1 ^ 2)))) (((c1 * s * (c0 ^ 3)) + ((-1) * a5 * c0 * (c1 ^ 2)) + ((-2) * a5 * c1 * (c0 ^ 2)))) (((a5 * (c1 ^ 3)) + ((-1) * s * (c0 ^ 2) * (c1 ^ 2)) + ((-2) * c1 * s * (c0 ^ 3)) + (4 * a5 * c0 * (c1 ^ 2)) + (4 * a5 * c1 * (c0 ^ 2)))) (((c1 * (c0 ^ 3) * (s ^ 2)) + ((-1) * a5 * c0 * s * (c1 ^ 2)) + ((-2) * a5 * c1 * s * (c0 ^ 2)))) ((((c0 ^ 2) * (c1 ^ 2) * (s ^ 2)) + ((-1) * a5 * s * (c1 ^ 3)) + ((-2) * a5 * c0 * s * (c1 ^ 2)))) ((((-1) * (a5 ^ 2) * (c1 ^ 2)) + ((-2) * c0 * c1 * (a5 ^ 2)) + (a5 * c1 * s * (c0 ^ 2)))) (((c1 * (c0 ^ 3) * (s ^ 2)) + ((-1) * a5 * c0 * s * (c1 ^ 2)) + ((-2) * a5 * c1 * s * (c0 ^ 2)))) (((a5 * s * (c0 ^ 3)) + (a5 * c1 * s * (c0 ^ 2)))) ((((-1) * (a5 ^ 2) * (c1 ^ 2)) + ((-2) * c0 * c1 * (a5 ^ 2)) + (a5 * c1 * s * (c0 ^ 2)))) ((((-1) * a5 * g0 * (c1 ^ 2)) + (c1 * g0 * s * (c0 ^ 2)) + ((-2) * a5 * c0 * c1 * g0))) ((((-1) * a5 * g0 * (c1 ^ 2)) + (c1 * g0 * s * (c0 ^ 2)) + ((-2) * a5 * c0 * c1 * g0))) := by
  intro hc0 ha5 h2 hf hc1
  have h01 : c0 + c1 ≠ 0 := by
    intro h
    apply hD
    have hc1' : c1 = -c0 := by linear_combination h
    subst hc1'
    linear_combination -hf
  have hs : s = -(a5 * (c1 + 2 * c0)) / (c0 * c1) := by
    rw [eq_div_iff (mul_ne_zero hc0 hc1)]
    linear_combination hf
  subst hs
  have key := s02_node_B4b1nlg_0 (c0 / g0) (c1 / g0) (a5 / g0) (div_ne_zero hc0 hg0)
    (div_ne_zero hc1 hg0) (div_ne_zero ha5 hg0)
    (by rw [show c0 / g0 + c1 / g0 = (c0 + c1) / g0 by ring]; exact div_ne_zero h01 hg0)
    (by rw [show c1 / g0 + 2 * (c0 / g0) = (c1 + 2 * c0) / g0 by ring]; exact div_ne_zero h2 hg0)
  have hd : a5 * g0 ^ 3 * (c0 + c1) * (c1 + 2 * c0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha5 (pow_ne_zero 3 hg0)) h01) h2
  have hl : c0 * c1 / (a5 * g0 ^ 3 * (c0 + c1) * (c1 + 2 * c0)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hc0 hc1) hd
  refine s02GoodP_of_smul hl (S02GoodP_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ key) <;>
    (rw [div_mul_eq_mul_div, div_eq_iff hd]; field_simp; try ring)

/-- **The open chart `B4b1nl` is covered** by the certificate trees of `B4b1nl` and `B4b1nlg`. -/
theorem s02_chartB4b1nl : S02ChartB4b1nl K := by
  intro g0 c0 c1 s a4 a5 hg0 hc0 h2 ha5 hc1 hD hrel
  have hDt : c1 * (c0 ^ 2 * s - a5 * (2 * c0 + c1)) ≠ 0 := mul_ne_zero hc1 hD
  refine s02GoodP_of_smul hDt (S02GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by linear_combination hrel) (by ring) (by ring) (by ring)
    (s02_node_B4b1nl_0 g0 c0 c1 s a5 hg0 hc1 (fun h ↦ hD (by linear_combination h))
      (fun hc0' ha5' h2' hf ↦ s02_B4b1nl_nonlin g0 c0 c1 s a5 hg0 hD hc0' ha5' h2' hf hc1)))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
