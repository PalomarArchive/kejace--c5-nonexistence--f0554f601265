/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2Cascade

/-!
# The DPV cell `{0,3}`, `a = 0`: the pole path excludes the `λ₁` shapes (note, section 7)

Section 7 of `docs/conjectures/o1-dpv-cell03-inf04.md` in Lean, for every `r ≥ 2`.

For a DPV polynomial `Q` of the cell (`W3SuppEq Q {0,3}`, zero `W₂` gradients of
`R = complementPoly Q`, `r = globalMinOrderBT ≥ 2`) and generic `x`, let `H` and `L` be the leading
forms at the degenerate upper point `U = oneStepProfY R x 0` of `topAt c R = B + c A` and of
`∂_top R = A`. With `λ₁ = g0 X_{l0} + g3 X_{l3} - g0 g3 X_{w12}` (`cell03Lam g0 g3`, `g0`, `g3` the
off-pole gradients of `R` at `lagW3 0`, `lagW3 3`), neither `H = κ λ₁ L` nor `κ L = λ₁ H` is
possible (`dpv_cell03A0_lam1_impossible`).

Proof. `dpv_polePath_04_residue` gives, for generic `η` and every pole value `c₀`, the vanishing of
the signed sum of `D_r(z_m)` over the lower faces `m` with pole `β_m(η) = c₀`, with coefficients
`(-g0, g0, 0, -g3, g3)`. The poles are linear forms `β_m` whose single-index coefficients are the
`W₁` coefficients `h_q` of the pole form, with `∑ h_q ≠ 0` (from `wronskian2 Q ≠ 0`). If `D_r ≠ 0`,
every face in `{0,1,3,4}` shares its pole with another one, and the coefficient comparison leaves
only `β_0 = β_1`, `β_3 = β_4` (`pole04_degreeOf_eq_zero`). Then `D_r(z_0) = D_r(z_1)` and
`D_r(z_3) = D_r(z_4)`, so `D_r` is free of every slot containing the coordinate `0` or `3`
(`degreeOf_eq_zero_of_lowEta_castSucc_eq_succ`): it is a form in `X_{s1}, X_{s2}, X_{w12}`. The
layer rule kills `X_{w12}`, and pure-`W₁` forms of the discriminant vanish at every order. So
`D_r = 0` at generic `x`, against `globalMinOrderBT = r`.

Also here: `tauUp = loJ` in the cell (`tauUp_eq_loJ_cell03A0`), the surjectivity of `loJ g0 g3 0`
and `loJ g0 g3 4` on the non-top slots, `λ₁ ∘ J_0 = λ₁ ∘ J_4` (`eval_loJ_cell03Lam`), the vanishing
of `A` and `B + c A` at `U`, and `g0 + g3 ≠ 0` at generic `x`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. `λ₁` and the maps `loJ` -/

/-- The invariant linear form `λ₁ = g0 X_{l0} + g3 X_{l3} - g0 g3 X_{w12}` (`w12 = w2V 2`). -/
def cell03Lam (g0 g3 : K) : MvPolynomial (Vertex 4) K :=
  C g0 * X (lagW3 0) + C g3 * X (lagW3 3) - C (g0 * g3) * X (w2V 2)

theorem eval_cell03Lam (g0 g3 : K) (w : Vertex 4 → K) :
    eval w (cell03Lam g0 g3) = g0 * w (lagW3 0) + g3 * w (lagW3 3) - g0 * g3 * w (w2V 2) := by
  simp [cell03Lam]

theorem cell03Lam_isHomogeneous (g0 g3 : K) : (cell03Lam g0 g3).IsHomogeneous 1 := by
  unfold cell03Lam
  have h (c : K) (v : Vertex 4) : (C c * X v : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Vertex 4) c).mul (isHomogeneous_X K v)
  exact ((h _ _).add (h _ _)).sub (h _ _)

theorem cell03Lam_degreeOf_top (g0 g3 : K) : (cell03Lam g0 g3).degreeOf top4V = 0 := by
  unfold cell03Lam
  have h (c : K) (v : Vertex 4) (hv : v ≠ top4V) :
      (C c * X v : MvPolynomial (Vertex 4) K).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le top4V _ _).trans (by
      rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm hv)]))
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le
    ((degreeOf_add_le top4V _ _).trans (max_le ?_ ?_)) ?_))
  · exact (h g0 _ (by decide)).le
  · exact (h g3 _ (by decide)).le
  · exact (h _ _ (by decide)).le

theorem pderiv_lagW3_cell03Lam (g0 g3 : K) (q : Fin 4) :
    pderiv (lagW3 q) (cell03Lam g0 g3) = C ((![g0, 0, 0, g3] : Fin 4 → K) q) := by
  unfold cell03Lam
  have hX (u v : Vertex 4) (c : K) :
      pderiv u (C c * X v : MvPolynomial (Vertex 4) K) = C (if v = u then c else 0) := by
    rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_zero, add_zero, smul_eq_mul]
    by_cases h : v = u
    · subst h; rw [Pi.single_eq_same, mul_one, ite_eq_left rfl]
    · rw [ite_eq_right h, Pi.single_eq_of_ne h, mul_zero, map_zero]
  have key : ∀ q : Fin 4, (lagW3 0 = lagW3 q ↔ q = 0) ∧ (lagW3 3 = lagW3 q ↔ q = 3) ∧
      w2V 2 ≠ lagW3 q := by decide
  obtain ⟨k0, k3, k2⟩ := key q
  rw [map_sub, map_add, hX, hX, hX, ite_eq_right k2, map_zero, sub_zero, ← map_add]
  congr 1
  simp only [k0, k3]
  fin_cases q <;> simp

private theorem pk_weight_lagW3 (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide

private theorem pk_lagW3Idx (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide

/-- `loJ` at a slot of weight below three. -/
theorem loJ_of_weight_lt (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K) {v : Vertex 4}
    (hv : Cube.weight v < 3) : loJ g0 g3 i η v = η (Fin.insertNth i true v) := by
  unfold loJ; rw [ite_eq_left hv]

/-- `loJ` at the slot `lagW3 q`. -/
theorem loJ_lagW3 (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K) (q : Fin 4) :
    loJ g0 g3 i η (lagW3 q) =
      g0 * η (Fin.insertNth (i.succAbove q) false (lagW3 0)) +
        g3 * η (Fin.insertNth (i.succAbove q) false (lagW3 3)) := by
  unfold loJ
  rw [ite_eq_right (by rw [pk_weight_lagW3]; omega), ite_eq_left (pk_weight_lagW3 q),
    pk_lagW3Idx]

theorem loJ_top (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K) : loJ g0 g3 i η top4V = 0 := by
  unfold loJ
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **`λ₁ ∘ J_0 = λ₁ ∘ J_4`**: both are `g0² η_234 + g0 g3 η_123 + g3² η_012`. -/
theorem eval_loJ_cell03Lam (g0 g3 : K) (η : Vertex 5 → K) {i : Fin 5} (hi : i = 0 ∨ i = 4) :
    eval (loJ g0 g3 i η) (cell03Lam g0 g3) =
      g0 ^ 2 * η (Fin.insertNth 0 false (lagW3 0)) + g0 * g3 * η (Fin.insertNth 0 false (lagW3 3)) +
        g3 ^ 2 * η (Fin.insertNth 4 false (lagW3 3)) := by
  have hw : Cube.weight (w2V 2) < 3 := by decide
  rw [eval_cell03Lam, loJ_lagW3, loJ_lagW3, loJ_of_weight_lt _ _ _ _ hw]
  rcases hi with rfl | rfl
  · have s0 : (0 : Fin 5).succAbove (0 : Fin 4) = 1 := by decide
    have s3 : (0 : Fin 5).succAbove (3 : Fin 4) = 4 := by decide
    have e1 : (Fin.insertNth 1 false (lagW3 0) : Vertex 5) = Fin.insertNth 0 false (lagW3 0) := by
      decide
    have e2 : (Fin.insertNth 1 false (lagW3 3) : Vertex 5) = Fin.insertNth 0 true (w2V 2) := by
      decide
    have e3 : (Fin.insertNth 4 false (lagW3 0) : Vertex 5) = Fin.insertNth 0 false (lagW3 3) := by
      decide
    rw [s0, s3, e1, e2, e3]; ring
  · have s0 : (4 : Fin 5).succAbove (0 : Fin 4) = 0 := by decide
    have s3 : (4 : Fin 5).succAbove (3 : Fin 4) = 3 := by decide
    have e4 : (Fin.insertNth 3 false (lagW3 0) : Vertex 5) = Fin.insertNth 4 true (w2V 2) := by
      decide
    have e5 : (Fin.insertNth 3 false (lagW3 3) : Vertex 5) = Fin.insertNth 4 false (lagW3 3) := by
      decide
    rw [s0, s3, e4, e5]; ring

private theorem pk_weight_cases (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight v < 3 ∨ ∃ q : Fin 4, v = lagW3 q := by
  revert v; decide

/-- The pair slot paired with `lagW3 q` in face `0`: `(w12, w02, w01, w01)`. -/
private def pkC0 : Fin 4 → Vertex 4 := ![w2V 2, w2V 4, w2V 5, w2V 5]

/-- The pair slot paired with `lagW3 q` in face `4`: `(w23, w23, w13, w12)`. -/
private def pkC4 : Fin 4 → Vertex 4 := ![w2V 0, w2V 0, w2V 1, w2V 2]

private theorem pk_ins0_l0 : ∀ q : Fin 4,
    (Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 0) : Vertex 5) =
      Fin.insertNth 0 false (lagW3 q) := by decide

private theorem pk_ins0_l3 : ∀ q : Fin 4,
    (Fin.insertNth ((0 : Fin 5).succAbove q) false (lagW3 3) : Vertex 5) =
      Fin.insertNth 0 true (pkC0 q) := by decide

private theorem pk_ins4_l0 : ∀ q : Fin 4,
    (Fin.insertNth ((4 : Fin 5).succAbove q) false (lagW3 0) : Vertex 5) =
      Fin.insertNth 4 true (pkC4 q) := by decide

private theorem pk_ins4_l3 : ∀ q : Fin 4,
    (Fin.insertNth ((4 : Fin 5).succAbove q) false (lagW3 3) : Vertex 5) =
      Fin.insertNth 4 false (lagW3 q) := by decide

private theorem pk_weight_pkC0 : ∀ q : Fin 4, Cube.weight (pkC0 q) < 3 := by decide

private theorem pk_weight_pkC4 : ∀ q : Fin 4, Cube.weight (pkC4 q) < 3 := by decide

/-- **`J_0` is onto the non-top slots** (`g0 ≠ 0`). -/
theorem loJ_zero_surj {g0 : K} (g3 : K) (hg0 : g0 ≠ 0) (w : Vertex 4 → K) :
    ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → loJ g0 g3 0 η v = w v := by
  refine ⟨fun S ↦ if S 0 = true then w (Fin.removeNth 0 S)
    else (w (Fin.removeNth 0 S) - g3 * w (pkC0 (lagW3Idx (Fin.removeNth 0 S)))) / g0, fun v hv ↦ ?_⟩
  rcases pk_weight_cases v hv with h | ⟨q, rfl⟩
  · rw [loJ_of_weight_lt _ _ _ _ h]
    simp only [Fin.insertNth_apply_same, ite_true, Fin.removeNth_insertNth]
  · rw [loJ_lagW3, pk_ins0_l0, pk_ins0_l3]
    simp only [Fin.insertNth_apply_same, ite_true, Fin.removeNth_insertNth, Bool.false_eq_true,
      ite_false, pk_lagW3Idx]
    field_simp
    ring

/-- **`J_4` is onto the non-top slots** (`g3 ≠ 0`). -/
theorem loJ_four_surj (g0 : K) {g3 : K} (hg3 : g3 ≠ 0) (w : Vertex 4 → K) :
    ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → loJ g0 g3 4 η v = w v := by
  refine ⟨fun S ↦ if S 4 = true then w (Fin.removeNth 4 S)
    else (w (Fin.removeNth 4 S) - g0 * w (pkC4 (lagW3Idx (Fin.removeNth 4 S)))) / g3, fun v hv ↦ ?_⟩
  rcases pk_weight_cases v hv with h | ⟨q, rfl⟩
  · rw [loJ_of_weight_lt _ _ _ _ h]
    simp only [Fin.insertNth_apply_same, ite_true, Fin.removeNth_insertNth]
  · rw [loJ_lagW3, pk_ins4_l0, pk_ins4_l3]
    simp only [Fin.insertNth_apply_same, ite_true, Fin.removeNth_insertNth, Bool.false_eq_true,
      ite_false, pk_lagW3Idx]
    field_simp
    ring

/-- The value of a polynomial free of the top variable depends on the non-top slots only. -/
theorem eval_congr_of_degreeOf_top_eq_zero {F : MvPolynomial (Vertex 4) K}
    (hF : F.degreeOf top4V = 0) {y z : Vertex 4 → K} (hyz : ∀ v, v ≠ top4V → y v = z v) :
    eval y F = eval z F := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v = top4V
  · subst hv
    have h0 : s top4V = 0 :=
      Nat.eq_zero_of_le_zero (hF ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
    rw [h0, pow_zero, pow_zero]
  · rw [hyz v hv]

/-! ### 2. The pole classes for the faces `0` and `4` -/

section PoleClasses

variable (hp : Vertex 4 → K)

/-- The pole of lower face `m` as a linear form in `η`, with coefficient vector `hp`. -/
def poleLin (m : Fin 5) (η : Vertex 5 → K) : K :=
  ∑ v ∈ Finset.univ.erase bot4V, hp v * lowEta η m v

/-- `poleLin` as a polynomial in `η`. -/
def poleLinPoly (m : Fin 5) : MvPolynomial (Vertex 5) K :=
  ∑ v ∈ Finset.univ.erase bot4V, C (hp v) * lowEtaPoly_s14 m v

theorem eval_poleLinPoly (m : Fin 5) (η : Vertex 5 → K) :
    eval η (poleLinPoly hp m) = poleLin hp m η := by
  unfold poleLinPoly poleLin
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [map_mul, eval_C, eval_lowEtaPoly_s14]

/-- The indicator direction of the single-index vertex `{j}` of the 5-cube. -/
def indS (j : Fin 5) : Vertex 5 → K := fun S ↦ if S = singV5 j then 1 else 0

private theorem pk_ins_singV : ∀ (m : Fin 5) (q : Fin 4),
    (Fin.insertNth m false (singV q) : Vertex 5) = singV5 (m.succAbove q) := by decide

private theorem pk_ins_ne_singV : ∀ (m : Fin 5) (q : Fin 4) (v : Vertex 4), v ≠ singV q →
    (Fin.insertNth m false v : Vertex 5) ≠ singV5 (m.succAbove q) := by decide

private theorem pk_ins_ne_self : ∀ (m : Fin 5) (v : Vertex 4),
    (Fin.insertNth m false v : Vertex 5) ≠ singV5 m := by decide

private theorem pk_singV_ne : ∀ q : Fin 4, singV q ≠ bot4V ∧ singV q ≠ top4V := by decide

/-- The coefficient of `η_{{m.succAbove q}}` in the pole of lower face `m` is `hp (singV q)`. -/
theorem poleLin_indS_succAbove (m : Fin 5) (q : Fin 4) :
    poleLin hp m (indS (m.succAbove q)) = hp (singV q) := by
  unfold poleLin
  rw [Finset.sum_eq_single (singV q)]
  · unfold lowEta indS
    rw [ite_eq_right (pk_singV_ne q).2, ite_eq_left (pk_ins_singV m q), mul_one]
  · intro v _ hv
    unfold lowEta indS
    by_cases hvt : v = top4V
    · rw [ite_eq_left hvt, mul_zero]
    · rw [ite_eq_right hvt, ite_eq_right (pk_ins_ne_singV m q v hv), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨(pk_singV_ne q).1, Finset.mem_univ _⟩) hnot

/-- The coefficient of `η_{{m}}` in the pole of lower face `m` is zero. -/
theorem poleLin_indS_self (m : Fin 5) : poleLin hp m (indS m) = 0 := by
  unfold poleLin
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  unfold lowEta indS
  by_cases hvt : v = top4V
  · rw [ite_eq_left hvt, mul_zero]
  · rw [ite_eq_right hvt, ite_eq_right (pk_ins_ne_self m v), mul_zero]

end PoleClasses

/-- `D(z_m)` as a polynomial in `η`. -/
def lowFacePoly (m : Fin 5) (D : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
  aeval (lowEtaPoly_s14 m) D

theorem eval_lowFacePoly (m : Fin 5) (D : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) :
    eval η (lowFacePoly m D) = eval (lowEta η m) D := by
  unfold lowFacePoly
  rw [eval_aeval_s14]
  exact congrArg (fun f ↦ eval f D) (funext fun v ↦ eval_lowEtaPoly_s14 η m v)

/-- A polynomial free of the top variable that vanishes on every lower face direction is zero. -/
theorem eq_zero_of_lowFacePoly_eq_zero [Infinite K] (m : Fin 5) {D : MvPolynomial (Vertex 4) K}
    (hD : D.degreeOf top4V = 0) (h0 : lowFacePoly m D = 0) : D = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  have h := congrArg (MvPolynomial.eval fun S : Vertex 5 ↦ w (Fin.removeNth m S)) h0
  rw [map_zero, eval_lowFacePoly] at h
  rw [← h]
  refine eval_congr_of_degreeOf_top_eq_zero hD fun v hv ↦ ?_
  unfold lowEta
  rw [ite_eq_right hv]
  beta_reduce
  rw [Fin.removeNth_insertNth]

/-- **The pole classes of section 7.** Let `D` be free of the top variable, `hp` a pole coefficient
vector with nonzero `W₁` sum, `g0, g3 ≠ 0`, and suppose that for every `η` off a proper closed set
(`N(η) ≠ 0`) and every pole value `c₀` the signed sum
`∑_{m : β_m(η) = c₀} pole04Coef (g0, 0, 0, g3) m · D(z_m)` vanishes. Then `D` is free of every slot
that contains the coordinate `0` or the coordinate `3`. -/
theorem pole04_degreeOf_eq_zero [Infinite K] [DecidableEq K] (hp : Vertex 4 → K)
    {D : MvPolynomial (Vertex 4) K} (hDtop : D.degreeOf top4V = 0) {g0 g3 : K} (hg0 : g0 ≠ 0)
    (hg3 : g3 ≠ 0) (hsum : ∑ q : Fin 4, hp (singV q) ≠ 0)
    {N : MvPolynomial (Vertex 5) K} (hN : N ≠ 0)
    (hres : ∀ η : Vertex 5 → K, eval η N ≠ 0 → ∀ c₀ : K,
      ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀),
        pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) D = 0)
    {v : Vertex 4} (hv : v 0 = true ∨ v 3 = true) : D.degreeOf v = 0 := by
  classical
  by_cases hD0 : D = 0
  · rw [hD0, degreeOf_zero]
  -- the coefficient tables
  have c0 : pole04Coef ![g0, 0, 0, g3] 0 = -g0 := rfl
  have c1 : pole04Coef ![g0, 0, 0, g3] 1 = g0 := rfl
  have c2 : pole04Coef ![g0, 0, 0, g3] 2 = 0 := rfl
  have c3 : pole04Coef ![g0, 0, 0, g3] 3 = -g3 := rfl
  have c4 : pole04Coef ![g0, 0, 0, g3] 4 = g3 := rfl
  have hDP (m : Fin 5) : lowFacePoly m D ≠ 0 := fun h0 ↦
    hD0 (eq_zero_of_lowFacePoly_eq_zero m hDtop h0)
  -- `B m m'`: the poles of the faces `m`, `m'` agree identically
  let B (m m' : Fin 5) : Prop := ∀ η : Vertex 5 → K, poleLin hp m η = poleLin hp m' η
  have hBsymm {m m' : Fin 5} (h : B m m') : B m' m := fun η ↦ (h η).symm
  have hpoly_ne {m m' : Fin 5} (h : ¬ B m m') : poleLinPoly hp m' - poleLinPoly hp m ≠ 0 := by
    intro h0
    refine h fun η ↦ ?_
    have := congrArg (MvPolynomial.eval η) h0
    rw [map_sub, eval_poleLinPoly, eval_poleLinPoly, map_zero] at this
    exact (sub_eq_zero.mp this).symm
  -- Step 1: every face with a nonzero coefficient has a partner
  have hpartner (m : Fin 5) (hm : pole04Coef ![g0, 0, 0, g3] m ≠ 0) :
      ∃ m' : Fin 5, m' ≠ m ∧ pole04Coef ![g0, 0, 0, g3] m' ≠ 0 ∧ B m m' := by
    by_contra hno
    push Not at hno
    let Δ (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
      if m' ≠ m ∧ pole04Coef ![g0, 0, 0, g3] m' ≠ 0 then poleLinPoly hp m' - poleLinPoly hp m
      else 1
    have hΔ (m' : Fin 5) : Δ m' ≠ 0 := by
      dsimp only [Δ]
      split_ifs with h
      · exact hpoly_ne (hno m' h.1 h.2)
      · exact one_ne_zero
    have hNtot : N * (∏ m' : Fin 5, Δ m') * lowFacePoly m D ≠ 0 :=
      mul_ne_zero (mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr fun m' _ ↦ hΔ m')) (hDP m)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_prod] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have hηΔ : ∀ m' : Fin 5, eval η (Δ m') ≠ 0 := fun m' ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hη)) m'
        (Finset.mem_univ _)
    have hηD : eval (lowEta η m) D ≠ 0 := by
      rw [← eval_lowFacePoly]; exact right_ne_zero_of_mul hη
    have hz := eq_zero_of_classSums (fun m' ↦ poleLin hp m' η)
      (fun m' ↦ pole04Coef ![g0, 0, 0, g3] m' * eval (lowEta η m') D) (hres η hηN) m
      (fun m' hne ↦ by
        by_cases hc : pole04Coef ![g0, 0, 0, g3] m' = 0
        · left; rw [hc, zero_mul]
        · right
          have h := hηΔ m'
          dsimp only [Δ] at h
          rw [if_pos ⟨hne, hc⟩, map_sub, eval_poleLinPoly, eval_poleLinPoly] at h
          exact fun heq ↦ h (sub_eq_zero.mpr heq))
    exact hηD ((mul_eq_zero.mp hz).resolve_left hm)
  -- Step 2: the coefficient tables of the poles
  have hsum' : hp (singV 0) + hp (singV 1) + hp (singV 2) + hp (singV 3) ≠ 0 := by
    rw [Fin.sum_univ_four] at hsum; exact hsum
  have T (m : Fin 5) (q : Fin 4) (j : Fin 5) (hj : m.succAbove q = j) :
      poleLin hp m (indS j) = hp (singV q) := hj ▸ poleLin_indS_succAbove hp m q
  have Z (m : Fin 5) : poleLin hp m (indS m) = 0 := poleLin_indS_self hp m
  have hB01 (h : B 0 1) : hp (singV 0) = 0 := by
    have e := h (indS 0)
    rw [Z 0, T 1 0 0 (by decide)] at e
    exact e.symm
  have hB34 (h : B 3 4) : hp (singV 3) = 0 := by
    have e := h (indS 3)
    rw [Z 3, T 4 3 3 (by decide)] at e
    exact e.symm
  have hB04 (h : B 0 4) :
      hp (singV 0) = 0 ∧ hp (singV 1) = 0 ∧ hp (singV 2) = 0 ∧ hp (singV 3) = 0 := by
    have e0 := h (indS 0)
    have e1 := h (indS 1)
    have e2 := h (indS 2)
    have e3 := h (indS 3)
    rw [Z 0, T 4 0 0 (by decide)] at e0
    rw [T 0 0 1 (by decide), T 4 1 1 (by decide)] at e1
    rw [T 0 1 2 (by decide), T 4 2 2 (by decide)] at e2
    rw [T 0 2 3 (by decide), T 4 3 3 (by decide)] at e3
    refine ⟨e0.symm, ?_, ?_, ?_⟩
    · linear_combination -e0 - e1
    · linear_combination -e0 - e1 - e2
    · linear_combination -e0 - e1 - e2 - e3
  have hB03 (h : B 0 3) : hp (singV 0) = 0 ∧ hp (singV 1) = 0 ∧ hp (singV 2) = 0 := by
    have e0 := h (indS 0)
    have e1 := h (indS 1)
    have e2 := h (indS 2)
    rw [Z 0, T 3 0 0 (by decide)] at e0
    rw [T 0 0 1 (by decide), T 3 1 1 (by decide)] at e1
    rw [T 0 1 2 (by decide), T 3 2 2 (by decide)] at e2
    refine ⟨e0.symm, ?_, ?_⟩
    · linear_combination -e0 - e1
    · linear_combination -e0 - e1 - e2
  have hB14 (h : B 1 4) : hp (singV 1) = 0 ∧ hp (singV 2) = 0 ∧ hp (singV 3) = 0 := by
    have e1 := h (indS 1)
    have e2 := h (indS 2)
    have e3 := h (indS 3)
    rw [Z 1, T 4 1 1 (by decide)] at e1
    rw [T 1 1 2 (by decide), T 4 2 2 (by decide)] at e2
    rw [T 1 2 3 (by decide), T 4 3 3 (by decide)] at e3
    refine ⟨e1.symm, ?_, ?_⟩
    · linear_combination -e1 - e2
    · linear_combination -e1 - e2 - e3
  have hB13 (h : B 1 3) : hp (singV 1) = 0 ∧ hp (singV 2) = 0 := by
    have e1 := h (indS 1)
    have e2 := h (indS 2)
    rw [Z 1, T 3 1 1 (by decide)] at e1
    rw [T 1 1 2 (by decide), T 3 2 2 (by decide)] at e2
    exact ⟨e1.symm, by linear_combination -e1 - e2⟩
  -- Step 3: the only possible classes are `{0,1}` and `{3,4}`
  have hcls : B 0 1 ∧ B 3 4 := by
    obtain ⟨m0, hm0, hc0, hBm0⟩ := hpartner 0 (by rw [c0]; exact neg_ne_zero.mpr hg0)
    obtain ⟨m4, hm4, hc4, hBm4⟩ := hpartner 4 (by rw [c4]; exact hg3)
    have key0 : B 0 1 ∧ hp (singV 0) = 0 := by
      fin_cases m0
      · exact absurd rfl hm0
      · exact ⟨hBm0, hB01 hBm0⟩
      · exact absurd c2 hc0
      · exfalso
        obtain ⟨z0, z1, z2⟩ := hB03 hBm0
        fin_cases m4
        · obtain ⟨_, _, _, z3⟩ := hB04 (hBsymm hBm4)
          exact hsum' (by rw [z0, z1, z2, z3]; ring)
        · obtain ⟨_, _, z3⟩ := hB14 (hBsymm hBm4)
          exact hsum' (by rw [z0, z1, z2, z3]; ring)
        · exact absurd c2 hc4
        · have z3 := hB34 (hBsymm hBm4)
          exact hsum' (by rw [z0, z1, z2, z3]; ring)
        · exact absurd rfl hm4
      · exfalso
        obtain ⟨z0, z1, z2, z3⟩ := hB04 hBm0
        exact hsum' (by rw [z0, z1, z2, z3]; ring)
    refine ⟨key0.1, ?_⟩
    fin_cases m4
    · exfalso
      obtain ⟨z0, z1, z2, z3⟩ := hB04 (hBsymm hBm4)
      exact hsum' (by rw [z0, z1, z2, z3]; ring)
    · exfalso
      obtain ⟨z1, z2, z3⟩ := hB14 (hBsymm hBm4)
      exact hsum' (by rw [key0.2, z1, z2, z3]; ring)
    · exact absurd c2 hc4
    · exact hBsymm hBm4
    · exact absurd rfl hm4
  obtain ⟨hB01', hB34'⟩ := hcls
  have hnB03 : ¬ B 0 3 := fun h ↦ by
    obtain ⟨z0, z1, z2⟩ := hB03 h
    exact hsum' (by rw [z0, z1, z2, hB34 hB34']; ring)
  -- Step 4: `D(z_0) = D(z_1)` and `D(z_3) = D(z_4)`
  have hsumfilter (η : Vertex 5 → K) (c₀ : K) (f : Fin 5 → K) :
      ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀), f m =
        (if poleLin hp 0 η = c₀ then f 0 else 0) + (if poleLin hp 1 η = c₀ then f 1 else 0) +
          (if poleLin hp 2 η = c₀ then f 2 else 0) + (if poleLin hp 3 η = c₀ then f 3 else 0) +
          (if poleLin hp 4 η = c₀ then f 4 else 0) := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
  have hD01 : lowFacePoly 0 D = lowFacePoly 1 D := by
    by_contra hne
    have hNtot : N * (poleLinPoly hp 3 - poleLinPoly hp 0) * (lowFacePoly 0 D - lowFacePoly 1 D) ≠
        0 := mul_ne_zero (mul_ne_zero hN (hpoly_ne hnB03)) (sub_ne_zero.mpr hne)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_sub, map_sub, eval_poleLinPoly, eval_poleLinPoly, eval_lowFacePoly,
      eval_lowFacePoly] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have h30 : poleLin hp 3 η ≠ poleLin hp 0 η := fun h ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul hη) (sub_eq_zero.mpr h)
    have h10 : poleLin hp 1 η = poleLin hp 0 η := (hB01' η).symm
    have h40 : poleLin hp 4 η ≠ poleLin hp 0 η := by rw [← hB34' η]; exact h30
    have hs := hres η hηN (poleLin hp 0 η)
    rw [hsumfilter, if_pos rfl, if_pos h10, if_neg h30, if_neg h40, c0, c1, c2, zero_mul,
      ite_self] at hs
    refine right_ne_zero_of_mul hη ?_
    have : g0 * (eval (lowEta η 0) D - eval (lowEta η 1) D) = 0 := by linear_combination -hs
    exact (mul_eq_zero.mp this).resolve_left hg0
  have hD34 : lowFacePoly 3 D = lowFacePoly 4 D := by
    by_contra hne
    have hNtot : N * (poleLinPoly hp 3 - poleLinPoly hp 0) * (lowFacePoly 3 D - lowFacePoly 4 D) ≠
        0 := mul_ne_zero (mul_ne_zero hN (hpoly_ne hnB03)) (sub_ne_zero.mpr hne)
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hNtot
    rw [map_mul, map_mul, map_sub, map_sub, eval_poleLinPoly, eval_poleLinPoly, eval_lowFacePoly,
      eval_lowFacePoly] at hη
    have hηN : eval η N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hη)
    have h30 : poleLin hp 3 η ≠ poleLin hp 0 η := fun h ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul hη) (sub_eq_zero.mpr h)
    have h03 : poleLin hp 0 η ≠ poleLin hp 3 η := fun h ↦ h30 h.symm
    have h13 : poleLin hp 1 η ≠ poleLin hp 3 η := by rw [← hB01' η]; exact h03
    have h43 : poleLin hp 4 η = poleLin hp 3 η := (hB34' η).symm
    have hs := hres η hηN (poleLin hp 3 η)
    rw [hsumfilter, if_neg h03, if_neg h13, if_pos rfl, if_pos h43, c3, c4, c2, zero_mul,
      ite_self] at hs
    refine right_ne_zero_of_mul hη ?_
    have : g3 * (eval (lowEta η 3) D - eval (lowEta η 4) D) = 0 := by linear_combination -hs
    exact (mul_eq_zero.mp this).resolve_left hg3
  -- Step 5: the coordinate kills
  rcases hv with hv | hv
  · refine degreeOf_eq_zero_of_lowEta_castSucc_eq_succ hDtop (q := 0) (fun η ↦ ?_) hv
    have := congrArg (MvPolynomial.eval η) hD01
    rwa [eval_lowFacePoly, eval_lowFacePoly] at this
  · refine degreeOf_eq_zero_of_lowEta_castSucc_eq_succ hDtop (q := 3) (fun η ↦ ?_) hv
    have := congrArg (MvPolynomial.eval η) hD34
    rwa [eval_lowFacePoly, eval_lowFacePoly] at this

/-! ### 3. The cell `{0,3}`, `a = 0` -/

private theorem pk_lagW3_ne (q : Fin 4) : lagW3 q ≠ bot4V ∧ lagW3 q ≠ top4V := by
  revert q; decide

private theorem pk_filter_w3 :
    (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 2)) =
      Finset.univ.image lagW3 := by
  decide

/-- **`tauUp = loJ` in the cell.** In the cell `{0,3}` with zero `W₂` gradients and `r ≥ 2`, at
`x` with `α(x) ≠ 0`, `A(x) ≠ 0`, the first-order displacement `tauUp` of the upper faces at the
layered point is `loJ g0 g3` with `g0`, `g3` the off-pole gradients at `lagW3 0`, `lagW3 3`. -/
theorem tauUp_eq_loJ_cell03A0 [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hA : eval x (allDegA (complementPoly Q)) ≠ 0) (η : Vertex 5 → K) (i : Fin 5) :
    tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η i =
      loJ (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0))
        (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3)) i η := by
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _
  have hsupp := offPoleGrad_supp_cell03A0 h hT hr ha hα hA
  have hgrad (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
      -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) = offPoleGrad R (midTriple x) v :=
    (offPoleGrad_eq_neg_div_allDegA hMAR hΔR hα hA hV hvb hvt).symm
  funext v
  by_cases hvt : v = top4V
  · subst hvt
    rw [loJ_top]
    unfold tauUp
    rw [ite_eq_right ((by decide : ∀ i : Fin 5,
        ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) < 4) i),
      ite_eq_right ((by decide : ∀ i : Fin 5,
        ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 4) i)]
  rcases pk_weight_cases v hvt with hw | ⟨q, rfl⟩
  · rw [loJ_of_weight_lt _ _ _ _ hw]
    unfold tauUp
    rw [ite_eq_left ((by decide : ∀ (i : Fin 5) (v : Vertex 4), Cube.weight v < 3 →
      Cube.weight (Fin.insertNth i true v : Vertex 5) < 4) i v hw)]
  · have hW := tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hα hA η i q
    dsimp only at hW
    rw [loJ_lagW3, hW, Finset.sum_eq_zero, zero_add, Fin.sum_univ_four,
      hgrad _ (pk_lagW3_ne 0).1 (pk_lagW3_ne 0).2, hgrad _ (pk_lagW3_ne 1).1 (pk_lagW3_ne 1).2,
      hgrad _ (pk_lagW3_ne 2).1 (pk_lagW3_ne 2).2, hgrad _ (pk_lagW3_ne 3).1 (pk_lagW3_ne 3).2,
      hsupp (lagW3 1) (by decide) (by decide), hsupp (lagW3 2) (by decide) (by decide)]
    · ring
    · intro k _
      rw [hgrad _ ((by decide : ∀ k : Fin 6, w2V k ≠ bot4V) k)
        ((by decide : ∀ k : Fin 6, w2V k ≠ top4V) k),
        hsupp (w2V k) ((by decide : ∀ k : Fin 6, w2V k ≠ lagW3 0) k)
          ((by decide : ∀ k : Fin 6, w2V k ≠ lagW3 3) k), zero_mul]

set_option maxHeartbeats 800000 in
/-- **Section 7 of the note in Lean: the `λ₁` shapes are impossible, every `r ≥ 2`.** For a DPV
polynomial `Q` of the cell `{0,3}`, `a = 0`, with `r ≥ 2`, there is a nonzero `F` such that at
every `x` with `F(x) ≠ 0`: `α(x) ≠ 0`, `A(x) ≠ 0`, the off-pole gradients `g0`, `g3` of
`R = complementPoly Q` at `lagW3 0`, `lagW3 3` are nonzero with `g0 + g3 ≠ 0`, and for every top
shift `c` the leading forms `H` (of `topAt c R`, order `k`) and `L` (of `∂_top R`, order `a`) at
`U = oneStepProfY R x 0` satisfy neither `H = κ λ₁ L` nor `κ L = λ₁ H`
(`λ₁ = cell03Lam g0 g3`). -/
theorem dpv_cell03A0_lam1_impossible [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0 ∧
      eval x (allDegA (complementPoly Q)) ≠ 0 ∧
      offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0) ≠ 0 ∧
      offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3) ≠ 0 ∧
      offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0) +
        offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3) ≠ 0 ∧
      ∀ (c : K) (k a : ℕ),
        IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0) (topAt c (complementPoly Q)) k →
        IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        ∀ κ : K,
          homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
              (topAt c (complementPoly Q))) ≠
            C κ * cell03Lam (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0))
                (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3)) *
              homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
                (pderiv top4V (complementPoly Q))) ∧
          C κ * homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
              (pderiv top4V (complementPoly Q))) ≠
            cell03Lam (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0))
                (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3)) *
              homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
                (topAt c (complementPoly Q))) := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set R := complementPoly Q with hRdef
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate R := dpvCandR h
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  obtain ⟨-, -, -, -, hA1R, hB1R, F₁, hF₁, hF₁x⟩ := dpv_polePath_hyps_generic h hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := dpv_polePath_04_residue h hr
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename Fin.succ F ≠ 0 := fun h0 ↦
    hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2Q_rev_ne : rename Fin.rev (wronskian2 Q) ≠ 0 := fun h0 ↦
    h.hW2Q (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hG0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hG3 : clearedGradX R (lagW3 3) ≠ 0 := (hT 3).mpr (by decide)
  refine ⟨F₁ * F₂ * rename Fin.succ Dp * rename Fin.succ (rename Fin.rev (wronskian2 Q)) *
      rename Fin.succ (wronskian2 R) * clearedGradX R (lagW3 0) * clearedGradX R (lagW3 3),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF₁ hF₂)
      (hren_ne hDp_ne)) (hren_ne hW2Q_rev_ne)) (hren_ne h.hW2R)) hG0) hG3, fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨hx1, hx2⟩, hDp_m⟩, hW2Q_m⟩, hW2R_m⟩, hgx0⟩, hgx3⟩ := hx
  obtain ⟨hαx, hAx, -, -, -⟩ := hF₁x x hx1
  set g0 := offPoleGrad R (midTriple x) (lagW3 0) with hg0def
  set g3 := offPoleGrad R (midTriple x) (lagW3 3) with hg3def
  have hg0x : g0 ≠ 0 := offPoleGrad_lagW3_ne_zero_cell03 h hr hαx hgx0
  have hg3x : g3 ≠ 0 := offPoleGrad_lagW3_ne_zero_cell03 h hr hαx hgx3
  have hsupp := offPoleGrad_supp_cell03A0 h hT hr ha hαx hAx
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hCR (by omega) _
  -- `g0 + g3 ≠ 0` from `wronskian2 R ≠ 0`
  have hsum03 : g0 + g3 ≠ 0 := by
    have hW := sum_layer_pderiv_splitProfX_eq_wronskian hMAR hΔR 2 hαx
    rw [pk_filter_w3, Finset.sum_image (fun a _ b _ hab ↦ lagW3_injective hab),
      Fin.sum_univ_four] at hW
    have e (q : Fin 4) : offPoleGrad R (midTriple x) (lagW3 q) =
        -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R) :=
      offPoleGrad_eq_neg_div_allDegA hMAR hΔR hαx hAx hV (pk_lagW3_ne q).1 (pk_lagW3_ne q).2
    have hz (q : Fin 4) (hq : offPoleGrad R (midTriple x) (lagW3 q) = 0) :
        eval (splitProfX R x) (pderiv (lagW3 q) R) = 0 := by
      rw [e q, div_eq_zero_iff] at hq
      exact neg_eq_zero.mp (hq.resolve_right hAx)
    have hS1 := hz 1 (hsupp (lagW3 1) (by decide) (by decide))
    have hS2 := hz 2 (hsupp (lagW3 2) (by decide) (by decide))
    intro h0
    rw [hg0def, hg3def, e 0, e 3, ← add_div, div_eq_zero_iff] at h0
    have hS := h0.resolve_right hAx
    have hprod : eval x (allDegA R) * eval (midTriple x) (wronskian2 R) = 0 := by
      unfold wronskian2
      rw [← hW, hS1, hS2]
      linear_combination -(eval (midTriple x) (allDegAlpha R)) ^ 2 * hS
    exact hW2R_m ((mul_eq_zero.mp hprod).resolve_left hAx)
  -- `A` and `B + c A` vanish at `U`
  set U := oneStepProfY R x 0 with hUdef
  have hA0 : eval U (pderiv top4V R) = 0 := by
    rw [hUdef, eval_pderiv_top4V_oneStepProfY hMAR]
    have h1 := eval_clearedA1 R x hαx
    rw [hA1R, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  have hB0 (c : K) : eval U (topAt c R) = 0 := by
    have h1 := eval_clearedB1 R x hαx
    rw [hB1R, map_zero] at h1
    have hBs := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    unfold topAt
    rw [map_add, map_mul, eval_C, hA0, mul_zero, add_zero, eval_killVarBT, hUdef,
      oneStepProfY_update_top, eval_oneStepProfY_eq hMAR, hBs, mul_zero, add_zero]
  refine ⟨hαx, hAx, hg0x, hg3x, hsum03, fun c k a hk ha' κ ↦ ?_⟩
  set H := homogPartBT k (shiftPolyBT U (topAt c R)) with hHdef
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V R)) with hLdef
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    exact hk.1 (hk0 ▸ homogPart_zero_shift_eq_zero _ U (hB0 c))
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    exact ha'.1 (ha0 ▸ homogPart_zero_shift_eq_zero _ U hA0)
  have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U (isMultiAffine_topAt hMAR c v))
  have hH_top : H.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_topAt_top4V hMAR c)))
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a v _).trans
      (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
  -- the order-`r` part of the discriminant
  set Dr := homogPartBT (globalMinOrderBT hCR)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) with hDrdef
  have hDr_ne : Dr ≠ 0 := hDp_spec (midTriple x) hDp_m
  have hDr_bt (v : Vertex 4) (hv : (botTopDisc R).degreeOf v = 0) : Dr.degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ v _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ hv))
  have hDr_top : Dr.degreeOf top4V = 0 := hDr_bt _ (botTopDisc_deg_bot_top hMAR).2
  have hDr_bot : Dr.degreeOf bot4V = 0 := hDr_bt _ (botTopDisc_deg_bot_top hMAR).1
  -- the pole coefficients
  set b := layB (x 0) (x 1) (x 2) (x 3) with hbdef
  let hp : Vertex 4 → K := fun v ↦ eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))
  have hsumW1 : ∑ q : Fin 4, hp (singV q) ≠ 0 := by
    intro hsum0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    rw [hsum0, mul_zero, eval_rename] at heq
    exact hW2Q_m heq
  have htau (η : Vertex 5 → K) (i : Fin 5) : tauUp R b η i = loJ g0 g3 i η :=
    tauUp_eq_loJ_cell03A0 h hT hr ha hαx hAx η i
  have hevN (G : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) (i : Fin 5) :
      eval η (aeval (tauUpPoly R b i) G) = eval (tauUp R b η i) G := by
    rw [eval_aeval_s14]
    exact congrArg (fun f ↦ eval f G) (funext fun v ↦ eval_tauUpPoly R b η i v)
  -- the kill: a residue identity with a nonzero top-free `G` gives `False`
  have hkill (G : MvPolynomial (Vertex 4) K) (hG0' : G ≠ 0) (hGtop : G.degreeOf top4V = 0)
      (hres : ∀ η : Vertex 5 → K, eval (tauUp R b η 0) G ≠ 0 → eval (tauUp R b η 4) G ≠ 0 →
        ∀ c₀ : K, ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀),
          pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) Dr = 0) : False := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG0'
    have hN0 : aeval (tauUpPoly R b 0) G ≠ 0 := by
      obtain ⟨η, hη⟩ := loJ_zero_surj g3 hg0x w
      intro h0
      apply hw
      have h1 := congrArg (MvPolynomial.eval η) h0
      rw [map_zero, hevN, htau] at h1
      rw [← h1]
      exact (eval_congr_of_degreeOf_top_eq_zero hGtop hη).symm
    have hN4 : aeval (tauUpPoly R b 4) G ≠ 0 := by
      obtain ⟨η, hη⟩ := loJ_four_surj g0 hg3x w
      intro h0
      apply hw
      have h1 := congrArg (MvPolynomial.eval η) h0
      rw [map_zero, hevN, htau] at h1
      rw [← h1]
      exact (eval_congr_of_degreeOf_top_eq_zero hGtop hη).symm
    have hdeg (v : Vertex 4) (hv : v 0 = true ∨ v 3 = true) : Dr.degreeOf v = 0 :=
      pole04_degreeOf_eq_zero hp hDr_top hg0x hg3x hsumW1 (mul_ne_zero hN0 hN4)
        (fun η hη c₀ ↦ by
          rw [map_mul, hevN, hevN] at hη
          exact hres η (left_ne_zero_of_mul hη) (right_ne_zero_of_mul hη) c₀) hv
    -- the layer rule on `W₂` kills `X_{w12}`
    have hlayer := homogPartBT_globalMinOrder_layer_deriv_zero hCR hαR hΔR 1 (midTriple x)
    have hw12 : pderiv (w2V 2) Dr = 0 := by
      rw [Finset.sum_eq_single (w2V 2)] at hlayer
      · exact hlayer
      · intro v hv hne
        exact pderiv_eq_zero_of_degreeOf_eq_zero (hdeg v ((by decide : ∀ v : Vertex 4,
          Cube.weight v = (1 : Fin 3).val + 1 → v ≠ w2V 2 → v 0 = true ∨ v 3 = true) v
          (Finset.mem_filter.mp hv).2 hne))
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
    have hdeg12 : Dr.degreeOf (w2V 2) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hw12
    have hall (v : Vertex 4) (hv1 : Cube.weight v ≠ 1) : Dr.degreeOf v = 0 := by
      rcases (by decide : ∀ v : Vertex 4, Cube.weight v ≠ 1 →
        v = bot4V ∨ v = w2V 2 ∨ v 0 = true ∨ v 3 = true) v hv1 with rfl | rfl | h' | h'
      · exact hDr_bot
      · exact hdeg12
      · exact hdeg v (Or.inl h')
      · exact hdeg v (Or.inr h')
    have hrestr : layerRestrict 1 Dr = Dr := by
      ext m
      rw [coeff_layerRestrict]
      split_ifs with hm
      · rfl
      · push Not at hm
        obtain ⟨v, hv, hv1⟩ := hm
        by_contra hne
        have hmem : m ∈ Dr.support := MvPolynomial.mem_support_iff.mpr fun h0 ↦ hne h0.symm
        have hle := MvPolynomial.monomial_le_degreeOf v hmem
        rw [hall v hv1] at hle
        exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
    have hpure := pureW1_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x)
      (globalMinOrderBT hCR)
    exact hDr_ne (hrestr.symm.trans hpure)
  have hΛ04 (η' : Vertex 5 → K) :
      eval (tauUp R b η' 0) (cell03Lam g0 g3) = eval (tauUp R b η' 4) (cell03Lam g0 g3) := by
    rw [htau, htau, eval_loJ_cell03Lam _ _ _ (Or.inl rfl), eval_loJ_cell03Lam _ _ _ (Or.inr rfl)]
  constructor
  · intro hHL
    have hκ : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_mul] at hHL
      exact hk.1 hHL
    refine hkill L ha'.1 hL_top fun η hG0' hG4' c₀ ↦ ?_
    exact hF₂x x hx2 c k a L (cell03Lam g0 g3) κ 1 ![g0, 0, 0, g3] hk1 ha1 hk.2 ha'.2 hκ
      one_ne_zero hL_MA hL_top (cell03Lam_isHomogeneous _ _) (cell03Lam_degreeOf_top _ _)
      (pderiv_lagW3_cell03Lam g0 g3) rfl rfl
      (Or.inr ⟨by rw [← hHdef, hHL]; ring, by rw [map_one, mul_one]⟩) hΛ04 η hG0' hG4' c₀
  · intro hHL
    have hκ : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hHL
      rcases mul_eq_zero.mp hHL.symm with h0 | h0
      · have h1 := pderiv_lagW3_cell03Lam g0 g3 0
        rw [h0, map_zero] at h1
        exact hg0x (C_injective (Vertex 4) K (h1.symm.trans (map_zero _).symm))
      · exact hk.1 h0
    have hLeq : L = H * (C κ⁻¹ * cell03Lam g0 g3) := by
      calc L = C κ⁻¹ * (C κ * L) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
        _ = H * (C κ⁻¹ * cell03Lam g0 g3) := by rw [hHL]; ring
    refine hkill H hk.1 hH_top fun η hG0' hG4' c₀ ↦ ?_
    exact hF₂x x hx2 c k a H (cell03Lam g0 g3) 1 κ⁻¹ ![g0, 0, 0, g3] hk1 ha1 hk.2 ha'.2
      one_ne_zero (inv_ne_zero hκ) hH_MA hH_top (cell03Lam_isHomogeneous _ _)
      (cell03Lam_degreeOf_top _ _) (pderiv_lagW3_cell03Lam g0 g3) rfl rfl
      (Or.inl ⟨by rw [map_one, mul_one], hLeq⟩) hΛ04 η hG0' hG4' c₀

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
