/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Dual

/-!
# Sing cell `{0,2}`: the gradient vector `s02Nu`, the exceptional sets and `S02GoodP`

* `s02Nu c0 .. a5 g0 g2`: the gradient `(0, c, a, g0, 0, g2, 0)` as a vector `Fin 15 → K` (the
  `cagVec` of a point with `g 1 = g 3 = 0`, `cagVec_eq_s02Nu`).
* `S02F1 … S02F7`, `S02ExcP`: the seven components `F1 … F7` of the exceptional locus `E02` of
  `docs/conjectures/o1-sing02-close.md`, section 4, as linear equations on the twelve scalars.
* `S02GoodP c0 .. g2`: the point lies in `F1 ∪ … ∪ F7`, or some set of onto faces has a kill
  (`SingKill`: K1 or K3 in dual form, `World2S2ZSing02Dual`).
* `s02GoodP_of_smul`: `S02GoodP` at `D • p` with `D ≠ 0` gives `S02GoodP` at `p`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- The gradient vector `(0, c0..c3, a0..a5, g0, 0, g2, 0)`. -/
def s02Nu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K) : Fin 15 → K :=
  ![0, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5, g0, 0, g2, 0]

/-- The fifteen values of `s02Nu`. -/
theorem s02Nu_apply (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K) :
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 0 = 0 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 1 = c0 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 2 = c1 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 3 = c2 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 4 = c3 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 5 = a0 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 6 = a1 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 7 = a2 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 8 = a3 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 9 = a4 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 10 = a5 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 11 = g0 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 12 = 0 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 13 = g2 ∧
    s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 14 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cagVec` of a point with `g 1 = g 3 = 0`. -/
theorem cagVec_eq_s02Nu (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (hg3 : g 3 = 0) :
    cagVec c a g =
      s02Nu (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 2) := by
  funext r
  fin_cases r <;> simp [cagVec, s02Nu, hg1, hg3]

/-- Scaling the twelve scalars scales the vector. -/
theorem s02Nu_smul (t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K) :
    s02Nu (t * c0) (t * c1) (t * c2) (t * c3) (t * a0) (t * a1) (t * a2) (t * a3) (t * a4)
      (t * a5) (t * g0) (t * g2) = t • s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 := by
  funext r
  fin_cases r <;> simp [s02Nu]

/-! ### The exceptional sets -/

section Exc

variable (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K)

/-- `F1` (`ZB2.1`): `c = 0`, `a = a0 e_{w23} + a1 e_{w13}`. -/
def S02F1 : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `F2` (`ZB1.1.1`): `c = c1 (e_{s1} - e_{s3})`, `a = a1 e_{w13}`. -/
def S02F2 : Prop :=
  c0 = 0 ∧ c2 = 0 ∧ c1 + c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- `F3` (`ZB5c.1.2`): `g2 = -g0`, `c = 0`, `a = a1 (e_{w13} - e_{w03})`. -/
def S02F3 : Prop :=
  g0 + g2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a2 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧
    a1 + a3 = 0

/-- `F4` (`ZB5a.1.2.1`): `g2 = -g0`, `c = c2 (e_{s2} - e_{s3})`, `a = a1 (e_{w13} - e_{w12})`. -/
def S02F4 : Prop :=
  g0 + g2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 + c3 = 0 ∧ a0 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧
    a1 + a2 = 0

/-- `F5` (`ZB5a.2.2.1`): `g2 = -g0`, `c = c0 (e_{s0} - e_{s1})`, `a = 0`. -/
def S02F5 : Prop :=
  g0 + g2 = 0 ∧ c0 + c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧
    a5 = 0

/-- `F6` (`ZB4a.1.3.2.2`): `g2 = g0`, `c = c2 (e_{s2} - e_{s3})`, `a = 0`. -/
def S02F6 : Prop :=
  g0 - g2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 + c3 = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧
    a5 = 0

/-- `F7` (`ZB5a.1.3.2.1`): `g2 = -g0`, `c = c0 (e_{s0} + e_{s1} - 2 e_{s2})`, `a = 0`. -/
def S02F7 : Prop :=
  g0 + g2 = 0 ∧ 2 * c0 + c2 = 0 ∧ 2 * c1 + c2 = 0 ∧ c3 = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧
    a3 = 0 ∧ a4 = 0 ∧ a5 = 0

/-- The exceptional locus `E02 = F1 ∪ … ∪ F7` (with `g1 = g3 = 0`). -/
def S02ExcP : Prop :=
  S02F1 c0 c1 c2 c3 a2 a3 a4 a5 ∨ S02F2 c0 c1 c2 c3 a0 a2 a3 a4 a5 ∨
    S02F3 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 ∨ S02F4 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 ∨
    S02F5 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 ∨ S02F6 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 ∨
    S02F7 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2

/-- The point is exceptional, or some set of onto faces has a kill (K1 or K3). -/
def S02GoodP : Prop :=
  S02ExcP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 ∨
    ∃ S : Finset (Fin 5), SingKill S (s02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2)

end Exc

theorem S02GoodP_congr {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 c0' c1' c2' c3' a0' a1' a2' a3' a4'
    a5' g0' g2' : K}
    (h1 : c0' = c0) (h2 : c1' = c1) (h3 : c2' = c2) (h4 : c3' = c3) (h5 : a0' = a0)
    (h6 : a1' = a1) (h7 : a2' = a2) (h8 : a3' = a3) (h9 : a4' = a4) (h10 : a5' = a5)
    (h11 : g0' = g0) (h12 : g2' = g2)
    (h : S02GoodP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) :
    S02GoodP c0' c1' c2' c3' a0' a1' a2' a3' a4' a5' g0' g2' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h

theorem s02_onto_of {ν : Fin 15 → K} {S : Finset (Fin 5)} (h : ∀ i, i ∈ S → S03Onto ν i) :
    ∀ i ∈ S, S03Onto ν i := h

/-- Membership in the exceptional locus is invariant under scaling by `t ≠ 0`. -/
theorem s02ExcP_of_smul {t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K} (ht : t ≠ 0)
    (h : S02ExcP (t * c0) (t * c1) (t * c2) (t * c3) (t * a0) (t * a1) (t * a2) (t * a3)
      (t * a4) (t * a5) (t * g0) (t * g2)) :
    S02ExcP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 := by
  have z : ∀ {x : K}, t * x = 0 → x = 0 := fun hx ↦ (mul_eq_zero.mp hx).resolve_left ht
  have z2 : ∀ {x y : K}, t * x + t * y = 0 → x + y = 0 := fun hx ↦ z (by linear_combination hx)
  have zs : ∀ {x y : K}, t * x - t * y = 0 → x - y = 0 := fun hx ↦ z (by linear_combination hx)
  have z22 : ∀ {x y : K}, 2 * (t * x) + t * y = 0 → 2 * x + y = 0 := fun hx ↦
    z (by linear_combination hx)
  unfold S02ExcP S02F1 S02F2 S02F3 S02F4 S02F5 S02F6 S02F7 at h ⊢
  rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ | ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ |
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ | ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ |
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ | ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ |
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
  · exact Or.inl ⟨z e1, z e2, z e3, z e4, z e5, z e6, z e7, z e8⟩
  · exact Or.inr <| Or.inl ⟨z e1, z e2, z2 e3, z e4, z e5, z e6, z e7, z e8⟩
  · exact Or.inr <| Or.inr <| Or.inl
      ⟨z2 e1, z e2, z e3, z e4, z e5, z e6, z e7, z e8, z e9, z2 e10⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨z2 e1, z e2, z e3, z2 e4, z e5, z e6, z e7, z e8, z2 e9⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨z2 e1, z2 e2, z e3, z e4, z e5, z e6, z e7, z e8, z e9, z e10⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨zs e1, z e2, z e3, z2 e4, z e5, z e6, z e7, z e8, z e9, z e10⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨z2 e1, z22 e2, z22 e3, z e4, z e5, z e6, z e7, z e8, z e9, z e10⟩

/-- **Scaling transfer**: `S02GoodP` at `t • p` with `t ≠ 0` gives `S02GoodP` at `p`. -/
theorem s02GoodP_of_smul {t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K} (ht : t ≠ 0)
    (h : S02GoodP (t * c0) (t * c1) (t * c2) (t * c3) (t * a0) (t * a1) (t * a2) (t * a3)
      (t * a4) (t * a5) (t * g0) (t * g2)) :
    S02GoodP c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 := by
  rcases h with he | ⟨S, hk⟩
  · exact Or.inl (s02ExcP_of_smul ht he)
  · refine Or.inr ⟨S, ?_⟩
    rw [s02Nu_smul] at hk
    have := singKill_smul (inv_ne_zero ht) hk
    rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
