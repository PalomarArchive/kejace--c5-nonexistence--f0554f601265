/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Dual

/-!
# Sing cell `{0,3}`: the gradient vector `s03Nu`, the exceptional sets and `S03GoodP`

* `s03Nu c0 .. g3`: the gradient `(0, c, a, g0, 0, 0, g3)` as a vector `Fin 15 → K` (the `cagVec` of
  a point with `g 1 = g 2 = 0`, `cagVec_eq_s03Nu`).
* `S03E1 … S03E7`, `S03ExcP`: the seven exceptional sets `E1 … E7` of
  `docs/conjectures/o1-sing03-close.md`, section 5, as equations on the twelve scalars.
* `S03GoodP c0 .. g3`: the point is exceptional, or some set of onto faces has a full closure (in the
  dual form of `World2S2ZSing03Dual`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- The gradient vector `(0, c0..c3, a0..a5, g0, 0, 0, g3)`. -/
def s03Nu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 : K) : Fin 15 → K :=
  ![0, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5, g0, 0, 0, g3]

section Apply

variable (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 : K)

theorem s03Nu_0 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 0 = 0 := rfl
theorem s03Nu_1 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 1 = c0 := rfl
theorem s03Nu_2 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 2 = c1 := rfl
theorem s03Nu_3 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 3 = c2 := rfl
theorem s03Nu_4 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 4 = c3 := rfl
theorem s03Nu_5 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 5 = a0 := rfl
theorem s03Nu_6 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 6 = a1 := rfl
theorem s03Nu_7 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 7 = a2 := rfl
theorem s03Nu_8 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 8 = a3 := rfl
theorem s03Nu_9 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 9 = a4 := rfl
theorem s03Nu_10 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 10 = a5 := rfl
theorem s03Nu_11 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 11 = g0 := rfl
theorem s03Nu_12 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 12 = 0 := rfl
theorem s03Nu_13 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 13 = 0 := rfl
theorem s03Nu_14 : s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 14 = g3 := rfl

end Apply

/-- The fifteen values of `s03Nu`. -/
theorem s03Nu_apply (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 : K) :
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 0 = 0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 1 = c0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 2 = c1 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 3 = c2 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 4 = c3 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 5 = a0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 6 = a1 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 7 = a2 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 8 = a3 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 9 = a4 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 10 = a5 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 11 = g0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 12 = 0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 13 = 0 ∧
    s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 14 = g3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A covector with fifteen zero entries is zero. -/
theorem s03_eq_zero_of (U : Fin 15 → K)
    (h0 : U 0 = 0) (h1 : U 1 = 0) (h2 : U 2 = 0) (h3 : U 3 = 0) (h4 : U 4 = 0) (h5 : U 5 = 0)
    (h6 : U 6 = 0) (h7 : U 7 = 0) (h8 : U 8 = 0) (h9 : U 9 = 0) (h10 : U 10 = 0)
    (h11 : U 11 = 0) (h12 : U 12 = 0) (h13 : U 13 = 0) (h14 : U 14 = 0) : U = 0 := by
  funext r
  fin_cases r <;> assumption

/-- `cagVec` of a point with `g 1 = g 2 = 0`. -/
theorem cagVec_eq_s03Nu (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (hg2 : g 2 = 0) :
    cagVec c a g =
      s03Nu (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 3) := by
  funext r
  fin_cases r <;> simp [cagVec, s03Nu, hg1, hg2]

/-! ### The exceptional sets -/

section Exc

variable (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 : K)

/-- `E1`: `c = (0, c1, -c1, 0)`, `a = a2 e_{w12}`. -/
def S03E1 : Prop :=
  c0 = 0 ∧ c3 = 0 ∧ c1 + c2 = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `E2`: `g0 = g3`, `c = 0`, `a = (0, a1, a2, -a1, a1, 0)`. -/
def S03E2 : Prop :=
  g0 - g3 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a5 = 0 ∧ a4 - a1 = 0 ∧ a3 + a1 = 0

/-- `E3`: `c = (c0, 0, 0, -c0)`, `a = a3 e_{w03}`. -/
def S03E3 : Prop :=
  c1 = 0 ∧ c2 = 0 ∧ c0 + c3 = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `E4`: `g0 = g3`, `c = 0`, `a = (0, a1, 0, 0, -a1, 0)`. -/
def S03E4 : Prop :=
  g0 - g3 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a5 = 0 ∧
    a4 + a1 = 0

/-- `E5`: `c = 0`, `a = (0, a1, 0, -a1, a1, 0)`. -/
def S03E5 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a5 = 0 ∧ a4 - a1 = 0 ∧ a3 + a1 = 0

/-- `E6`: `c = 0`, `a = (0, a1, 0, 0, a1, 0)`. -/
def S03E6 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a5 = 0 ∧ a4 - a1 = 0

/-- `E7`: `g0 = -g3`, `c = 0`, `a = (0, a1, 0, 0, -a1, 0)`. -/
def S03E7 : Prop :=
  g0 + g3 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a5 = 0 ∧
    a4 + a1 = 0

/-- The exceptional locus `E = E1 ∪ … ∪ E7` (with `g1 = g2 = 0`). -/
def S03ExcP : Prop :=
  S03E1 c0 c1 c2 c3 a0 a1 a3 a4 a5 ∨ S03E2 c0 c1 c2 c3 a0 a1 a3 a4 a5 g0 g3 ∨
    S03E3 c0 c1 c2 c3 a0 a1 a2 a4 a5 ∨ S03E4 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 ∨
    S03E5 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 ∨ S03E6 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 ∨
    S03E7 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3

/-- The point is exceptional, or some set of onto faces has a full closure. -/
def S03GoodP : Prop :=
  S03ExcP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 ∨
    ∃ S : Finset (Fin 5),
      (∀ i ∈ S, S03Onto (s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3) i) ∧
        S03NoInv S (s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3)

end Exc

theorem S03GoodP_congr {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3 c0' c1' c2' c3' a0' a1' a2' a3' a4'
    a5' g0' g3' : K}
    (h1 : c0' = c0) (h2 : c1' = c1) (h3 : c2' = c2) (h4 : c3' = c3) (h5 : a0' = a0)
    (h6 : a1' = a1) (h7 : a2' = a2) (h8 : a3' = a3) (h9 : a4' = a4) (h10 : a5' = a5)
    (h11 : g0' = g0) (h12 : g3' = g3)
    (h : S03GoodP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g3) :
    S03GoodP c0' c1' c2' c3' a0' a1' a2' a3' a4' a5' g0' g3' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h

theorem s03_onto3 {ν : Fin 15 → K} {m : Fin 5} (h0 : S03Onto ν 0) (hm : S03Onto ν m)
    (h4 : S03Onto ν 4) : ∀ i ∈ ({0, m, 4} : Finset (Fin 5)), S03Onto ν i := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

theorem s03_onto2 {ν : Fin 15 → K} (h0 : S03Onto ν 0) (h4 : S03Onto ν 4) :
    ∀ i ∈ ({0, 4} : Finset (Fin 5)), S03Onto ν i := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> assumption

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
