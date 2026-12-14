/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Dual

/-!
# Sing cell `{0,1}`: the gradient vector `s01Nu`, the eleven exceptional leaves and `S01GoodP`

* `s01Nu c0 .. a5 g0 g1`: the gradient `(0, c, a, g0, g1, 0, 0)` as a vector `Fin 15 → K` (the
  `cagVec` of a point with `g 2 = g 3 = 0`, `cagVec_eq_s01Nu`).
* `S01Z11 … S01Z344`, `S01ExcP`: the eleven maximal leaves `ZB1.1 … ZB1.4, ZB1.6, ZB1.7, ZB1.8,
  ZB3.2, ZB3.5, ZB3.1.1, ZB3.4.4` of the exceptional locus `E01` of
  `docs/conjectures/o1-sing01-close.md`, section 2, as equations on the twelve scalars (all linear
  except `a3 g0 - a1 g1 = 0` on `ZB3.4.4`).
* `S01GoodP c0 .. g1`: the point lies on one of the eleven leaves, or some set of onto faces has a
  kill (`SingKill`: K1 or K3 in dual form, `World2S2ZSing02Dual`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- The gradient vector `(0, c0..c3, a0..a5, g0, g1, 0, 0)`. -/
def s01Nu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K) : Fin 15 → K :=
  ![0, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5, g0, g1, 0, 0]

/-- The fifteen values of `s01Nu`. -/
theorem s01Nu_apply (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K) :
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 0 = 0 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 1 = c0 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 2 = c1 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 3 = c2 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 4 = c3 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 5 = a0 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 6 = a1 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 7 = a2 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 8 = a3 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 9 = a4 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 10 = a5 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 11 = g0 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 12 = g1 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 13 = 0 ∧
    s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 14 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cagVec` of a point with `g 2 = g 3 = 0`. -/
theorem cagVec_eq_s01Nu (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg2 : g 2 = 0)
    (hg3 : g 3 = 0) :
    cagVec c a g =
      s01Nu (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 1) := by
  funext r
  fin_cases r <;> simp [cagVec, s01Nu, hg2, hg3]

/-- Scaling the twelve scalars scales the vector. -/
theorem s01Nu_smul (t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K) :
    s01Nu (t * c0) (t * c1) (t * c2) (t * c3) (t * a0) (t * a1) (t * a2) (t * a3) (t * a4)
      (t * a5) (t * g0) (t * g1) = t • s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 := by
  funext r
  fin_cases r <;> simp [s01Nu]

/-! ### The exceptional leaves -/

section Exc

variable (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K)

/-- `Z11` (leaf `ZB1.1` of `E01`): `a1 = 0`, `a2 = 0`, `a3 = 0`, `a4 = 0`, `a5 = 0`, `c3 = 0`, `c0 + c1 + c2 = 0`. -/
def S01Z11 : Prop :=
  a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ c3 = 0 ∧ c0 + c1 + c2 = 0

/-- `Z12` (leaf `ZB1.2` of `E01`): `c0 = 0`, `c1 + c2 = 0`, `c3 = 0`, `a1 = 0`, `a3 = 0`, `a4 = 0`, `a5 = 0`. -/
def S01Z12 : Prop :=
  c0 = 0 ∧ c1 + c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `Z13` (leaf `ZB1.3` of `E01`): `c0 + c1 = 0`, `c2 = 0`, `c3 = 0`, `a1 = 0`, `a2 + a4 = 0`, `a3 = 0`, `a5 = 0`. -/
def S01Z13 : Prop :=
  c0 + c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 + a4 = 0 ∧ a3 = 0 ∧ a5 = 0

/-- `Z14` (leaf `ZB1.4` of `E01`): `c0 + c2 = 0`, `c1 = 0`, `c3 = 0`, `a1 = 0`, `a2 = 0`, `a3 = 0`, `a5 = 0`. -/
def S01Z14 : Prop :=
  c0 + c2 = 0 ∧ c1 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a5 = 0

/-- `Z16` (leaf `ZB1.6` of `E01`): `c0 = 0`, `c1 + c2 = 0`, `c3 = 0`, `a1 = 0`, `a2 = 0`, `a3 = 0`, `a4 + a5 = 0`. -/
def S01Z16 : Prop :=
  c0 = 0 ∧ c1 + c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 + a5 = 0

/-- `Z17` (leaf `ZB1.7` of `E01`): `c0 = 0`, `c1 = 0`, `c2 = 0`, `c3 = 0`, `a1 = 0`, `a2 - a5 = 0`, `a3 = 0`, `a4 + a5 = 0`. -/
def S01Z17 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 - a5 = 0 ∧ a3 = 0 ∧ a4 + a5 = 0

/-- `Z18` (leaf `ZB1.8` of `E01`): `c0 + c1 = 0`, `c2 = 0`, `c3 = 0`, `a1 = 0`, `a2 = 0`, `a3 = 0`, `a4 = 0`. -/
def S01Z18 : Prop :=
  c0 + c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0

/-- `Z32` (leaf `ZB3.2` of `E01`): `g0 + g1 = 0`, `c0 + c1 = 0`, `c2 = 0`, `c3 = 0`, `a1 + a3 = 0`, `a2 + a4 = 0`, `a5 = 0`. -/
def S01Z32 : Prop :=
  g0 + g1 = 0 ∧ c0 + c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 + a3 = 0 ∧ a2 + a4 = 0 ∧ a5 = 0

/-- `Z35` (leaf `ZB3.5` of `E01`): `g0 + g1 = 0`, `c0 = 0`, `c1 = 0`, `c2 = 0`, `c3 = 0`, `a1 + a3 = 0`, `a2 - a5 = 0`, `a4 + a5 = 0`. -/
def S01Z35 : Prop :=
  g0 + g1 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 + a3 = 0 ∧ a2 - a5 = 0 ∧ a4 + a5 = 0

/-- `Z311` (leaf `ZB3.1.1` of `E01`): `c0 = 0`, `c1 = 0`, `c2 + c3 = 0`, `a1 = 0`, `a2 = 0`, `a3 = 0`, `a4 = 0`, `a5 = 0`. -/
def S01Z311 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 + c3 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `Z344` (leaf `ZB3.4.4` of `E01`): `c0 = 0`, `c1 = 0`, `c2 = 0`, `c3 = 0`, `a2 = 0`, `a4 = 0`, `a5 = 0`, `a3 * g0 - a1 * g1 = 0`. -/
def S01Z344 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a2 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a3 * g0 - a1 * g1 = 0

/-- The exceptional locus `E01`: the union of the eleven maximal leaves (with `g2 = g3 = 0`). -/
def S01ExcP : Prop :=
  S01Z11 c0 c1 c2 c3 a1 a2 a3 a4 a5 ∨
    S01Z12 c0 c1 c2 c3 a1 a3 a4 a5 ∨
    S01Z13 c0 c1 c2 c3 a1 a2 a3 a4 a5 ∨
    S01Z14 c0 c1 c2 c3 a1 a2 a3 a5 ∨
    S01Z16 c0 c1 c2 c3 a1 a2 a3 a4 a5 ∨
    S01Z17 c0 c1 c2 c3 a1 a2 a3 a4 a5 ∨
    S01Z18 c0 c1 c2 c3 a1 a2 a3 a4 ∨
    S01Z32 c0 c1 c2 c3 a1 a2 a3 a4 a5 g0 g1 ∨
    S01Z35 c0 c1 c2 c3 a1 a2 a3 a4 a5 g0 g1 ∨
    S01Z311 c0 c1 c2 c3 a1 a2 a3 a4 a5 ∨
    S01Z344 c0 c1 c2 c3 a1 a2 a3 a4 a5 g0 g1

/-- The point is on a leaf of `E01`, or some set of onto faces has a kill (K1 or K3). -/
def S01GoodP : Prop :=
  S01ExcP c0 c1 c2 c3 a1 a2 a3 a4 a5 g0 g1 ∨
    ∃ S : Finset (Fin 5), SingKill S (s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1)

end Exc

theorem S01GoodP_congr {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 c0' c1' c2' c3' a0' a1' a2' a3' a4'
    a5' g0' g1' : K}
    (h1 : c0' = c0) (h2 : c1' = c1) (h3 : c2' = c2) (h4 : c3' = c3) (h5 : a0' = a0)
    (h6 : a1' = a1) (h7 : a2' = a2) (h8 : a3' = a3) (h9 : a4' = a4) (h10 : a5' = a5)
    (h11 : g0' = g0) (h12 : g1' = g1)
    (h : S01GoodP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) :
    S01GoodP c0' c1' c2' c3' a0' a1' a2' a3' a4' a5' g0' g1' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
