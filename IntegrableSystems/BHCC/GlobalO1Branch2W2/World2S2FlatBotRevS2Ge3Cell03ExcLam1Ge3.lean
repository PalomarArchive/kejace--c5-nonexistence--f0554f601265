/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcGe3

/-!
# The DPV cell `{0,3}`, `a = 0`, exceptional `ρ`, `r ≥ 3`: the case `H = c λ₁ L`

The `λ₁` case of `Cell03ExcGe3Alg K` in characteristic zero: if `H = c λ₁ L` with
`λ₁ = lam1V g0 g3 = g0 l0 + g3 l3 - g0 g3 w12` and `c ≠ 0`, the class relations for the faces `0`
and `4` force the form `D` to vanish.

* `eq_zero_of_lowEta_eq` (the endgame): a form `D` free of the bottom and top variables, with
  vanishing `W₂` sum of derivatives and zero pure-`W₁` part, and with `D(z₀) = D(z₁)`,
  `D(z₃) = D(z₄)` for all `η`, is zero. The two identities make `D` free of every slot containing
  the coordinate `0` or `3`, so `D` lives on `s1, s2, w12`; the `W₂` rule removes `w12`, and then
  `D` equals its pure-`W₁` part.
* `false_of_lam1_ge3`: for `H = c λ₁ L` the Wronskian coefficients are
  `c L(J₀) L(J₄) (-g0, g0, 0, -g3, g3)` (since `λ₁(J₀ η) = λ₁(J₄ η)`), the poles satisfy
  `β₀ = β₁`, `β₃ = β₄` and `β₀ ≠ β₃` generically, so the two classes give `D(z₀) = D(z₁)` and
  `D(z₃) = D(z₄)`; with the endgame, `D = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial Function IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1LevelIdeal (lagW3Idx)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect (lowEta)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z (w2V loJ lo04W cell03CCoef poleLin poleLinPoly
  eval_poleLinPoly indS poleLin_indS_succAbove poleLin_indS_self layerRestrict eval_layerRestrict)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04 (lam1V)

variable {K : Type*} [Field K]

/-! ### 1. The endgame -/

/-- The lower face map `v ↦ d_m(v)` of the 4-cube into the 5-cube. -/
def lowInsV (m : Fin 5) (v : Vertex 4) : Vertex 5 := Fin.insertNth m false v

/-- `d_m` is injective. -/
theorem lowInsV_injective (m : Fin 5) : Injective (lowInsV m) :=
  Fin.insertNth_right_injective (α := fun _ ↦ Bool) false

/-- For a top-free `D`, `D(z_m η)` is the value at `η` of `D` renamed along `d_m`. -/
theorem eval_lowEta_eq_rename {D : MvPolynomial (Vertex 4) K} (hDtop : D.degreeOf top4V = 0)
    (η : Vertex 5 → K) (m : Fin 5) :
    eval (lowEta η m) D = eval η (rename (lowInsV m) D) := by
  rw [eval_rename]
  exact eval_eq_of_top D hDtop _ _ fun v hv ↦ by simp [lowEta, hv, lowInsV]

/-- If `D` renamed along `d_a` and along `d_b` agree, `D` is free of every slot `v` whose image
under `d_a` is not in the image of `d_b`. -/
theorem degreeOf_eq_zero_of_rename_eq {D : MvPolynomial (Vertex 4) K} {a b : Fin 5}
    (h : rename (lowInsV a) D = rename (lowInsV b) D) {v : Vertex 4}
    (hv : ∀ w : Vertex 4, lowInsV b w ≠ lowInsV a v) : D.degreeOf v = 0 := by
  classical
  rw [← degreeOf_rename_of_injective (lowInsV_injective a) v, h]
  by_contra hne
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hne))
  exact hv w hw

/-- In characteristic zero, a polynomial killed by `∂_p` has degree `0` in `X_p` (a copy of the
private `degreeOf_eq_zero_of_pderiv_lo04b`). -/
private theorem degreeOf_eq_zero_of_pderiv_lam1 {σ : Type*} [CharZero K]
    {g : MvPolynomial σ K} {p : σ} (hg : pderiv p g = 0) : g.degreeOf p = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmp⟩ : ∃ m ∈ g.support, m p ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ (hc m hm).le)
  have hc := coeff_pderiv (i := p) g (m - Finsupp.single p 1)
  have hm' : m - Finsupp.single p 1 + Finsupp.single p 1 = m := by
    ext b
    by_cases hb : b = p
    · subst hb; simp; omega
    · simp [Ne.symm hb]
  rw [hm', hg] at hc
  have hne' : (((m - Finsupp.single p 1 : σ →₀ ℕ) p : ℕ) : K) + 1 ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  apply mem_support_iff.mp hm
  refine (mul_eq_zero.mp ?_).resolve_right hne'
  rw [← hc]
  simp

/-- **Endgame**: `D ∘ z₀ = D ∘ z₁` and `D ∘ z₃ = D ∘ z₄` force `D = 0`. -/
theorem eq_zero_of_lowEta_eq [CharZero K] {D : MvPolynomial (Vertex 4) K}
    (hDbot : D.degreeOf bot4V = 0) (hDtop : D.degreeOf top4V = 0)
    (hW2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v D = 0)
    (hW1 : layerRestrict 1 D = 0)
    (h01 : ∀ η : Vertex 5 → K, eval (lowEta η 0) D = eval (lowEta η 1) D)
    (h34 : ∀ η : Vertex 5 → K, eval (lowEta η 3) D = eval (lowEta η 4) D) : D = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hren (a b : Fin 5) (hab : ∀ η : Vertex 5 → K, eval (lowEta η a) D = eval (lowEta η b) D) :
      rename (lowInsV a) D = rename (lowInsV b) D :=
    MvPolynomial.funext fun η ↦ by
      rw [← eval_lowEta_eq_rename hDtop, ← eval_lowEta_eq_rename hDtop, hab]
  have h01' := hren 0 1 h01
  have h34' := hren 3 4 h34
  have hfree (v : Vertex 4) (h1 : v ≠ singV 1) (h2 : v ≠ singV 2) (h12 : v ≠ w2V 2) :
      D.degreeOf v = 0 := by
    by_cases hv0 : v 0 = true
    · exact degreeOf_eq_zero_of_rename_eq h01' fun w ↦
        (by decide : ∀ v w : Vertex 4, v 0 = true → lowInsV 1 w ≠ lowInsV 0 v) v w hv0
    by_cases hv3 : v 3 = true
    · exact degreeOf_eq_zero_of_rename_eq h34' fun w ↦
        (by decide : ∀ v w : Vertex 4, v 3 = true → lowInsV 4 w ≠ lowInsV 3 v) v w hv3
    by_cases hb : v = bot4V
    · rw [hb]; exact hDbot
    exfalso
    rcases (by decide : ∀ v : Vertex 4, v 0 = false → v 3 = false → v ≠ bot4V →
        v = singV 1 ∨ v = singV 2 ∨ v = w2V 2) v (by simpa using hv0) (by simpa using hv3) hb
      with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h12 h
  have hw12 : D.degreeOf (w2V 2) = 0 := by
    refine degreeOf_eq_zero_of_pderiv_lam1 ?_
    rw [← hW2, Finset.sum_eq_single (w2V 2)]
    · intro v hv hne
      have hw := (Finset.mem_filter.mp hv).2
      refine pderiv_eq_zero_of_notMem_vars fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm ?_
      exact hfree v ((by decide : ∀ v : Vertex 4, Cube.weight v = 2 → v ≠ singV 1) v hw)
        ((by decide : ∀ v : Vertex 4, Cube.weight v = 2 → v ≠ singV 2) v hw) hne
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) h
  have hvars (v : Vertex 4) (hv : v ∈ D.vars) : Cube.weight v = 1 := by
    have hne := mem_vars_iff_degreeOf_ne_zero.mp hv
    by_cases h1 : v = singV 1
    · rw [h1]; decide
    by_cases h2 : v = singV 2
    · rw [h2]; decide
    by_cases h12 : v = w2V 2
    · rw [h12] at hne; exact absurd hw12 hne
    exact absurd (hfree v h1 h2 h12) hne
  apply MvPolynomial.funext
  intro u
  have hcong : eval u D = eval (fun v ↦ if Cube.weight v = 1 then u v else 0) D :=
    hom_congr_vars (by ext; simp) (fun v hv _ ↦ by simp [hvars v hv]) rfl
  rw [hcong, ← eval_layerRestrict, hW1, map_zero]

/-! ### 2. The Wronskian coefficients for `H = c λ₁ L` -/

/-- The derivatives of `λ₁` in the directions `lagW3 q`. -/
def lamD (g0 g3 : K) : Fin 4 → K := ![g0, 0, 0, g3]

/-- `∂_{l_q} λ₁` is the constant `(g0, 0, 0, g3)_q`. -/
theorem pderiv_lam1V (g0 g3 : K) (q : Fin 4) :
    pderiv (lagW3 q) (lam1V g0 g3) = C (lamD g0 g3 q) := by
  have e : ∀ q q' : Fin 4, lagW3 q = lagW3 q' ↔ q = q' := by decide
  have e2 : ∀ q : Fin 4, w2V 2 ≠ lagW3 q := by decide
  fin_cases q <;> simp [lam1V, lamD, pderiv_X, e, e2]

/-- For `H = c λ₁ L` and `λ₁(τi) = λ₁(τj)`, the cleared Wronskian is `c L(τi) L(τj) ∂_q λ₁`. -/
theorem lo04W_lam1 {c g0 g3 : K} {H L : MvPolynomial (Vertex 4) K}
    (hH : H = C c * lam1V g0 g3 * L) {τi τj : Vertex 4 → K}
    (hl : eval τi (lam1V g0 g3) = eval τj (lam1V g0 g3)) (q : Fin 4) :
    lo04W H L τi τj q = c * eval τi L * eval τj L * lamD g0 g3 q := by
  subst hH
  unfold lo04W
  simp only [Derivation.leibniz, pderiv_lam1V, pderiv_C, smul_eq_mul, map_add, map_mul, eval_C,
    mul_zero, add_zero]
  linear_combination (c * eval τj L * eval τi (pderiv (lagW3 q) L)) * hl

/-- `λ₁(J₀ η) = λ₁(J₄ η)`: both are `g0² η{2,3,4} + g0 g3 η{1,2,3} + g3² η{0,1,2}`. -/
theorem eval_lam1V_loJ_eq (g0 g3 : K) (η : Vertex 5 → K) :
    eval (loJ g0 g3 0 η) (lam1V g0 g3) = eval (loJ g0 g3 4 η) (lam1V g0 g3) := by
  simp only [lam1V, map_sub, map_add, map_mul, eval_C, eval_X]
  unfold loJ
  have w0 : Cube.weight (lagW3 0) = 3 := by decide
  have w3 : Cube.weight (lagW3 3) = 3 := by decide
  have w12 : Cube.weight (w2V 2) = 2 := by decide
  have i0 : lagW3Idx (lagW3 0) = 0 := by decide
  have i3 : lagW3Idx (lagW3 3) = 3 := by decide
  have s1 : (Fin.succAbove 0 (0 : Fin 4) : Fin 5) = 1 := by decide
  have s2 : (Fin.succAbove 0 (3 : Fin 4) : Fin 5) = 4 := by decide
  have s3 : (Fin.succAbove 4 (0 : Fin 4) : Fin 5) = 0 := by decide
  have s4 : (Fin.succAbove 4 (3 : Fin 4) : Fin 5) = 3 := by decide
  have v1 : (Fin.insertNth 0 true (w2V 2) : Vertex 5) = Fin.insertNth 1 false (lagW3 3) := by
    decide
  have v2 : (Fin.insertNth 0 false (lagW3 3) : Vertex 5) = Fin.insertNth 4 false (lagW3 0) := by
    decide
  have v3 : (Fin.insertNth 0 false (lagW3 0) : Vertex 5) = Fin.insertNth 1 false (lagW3 0) := by
    decide
  have v4 : (Fin.insertNth 3 false (lagW3 3) : Vertex 5) = Fin.insertNth 4 false (lagW3 3) := by
    decide
  have v5 : (Fin.insertNth 4 true (w2V 2) : Vertex 5) = Fin.insertNth 3 false (lagW3 0) := by
    decide
  simp only [w0, w3, w12, i0, i3, lt_self_iff_false, show (2 : ℕ) < 3 by decide, ite_true,
    ite_false, s1, s2, s3, s4, v1, v2, v3, v4, v5]
  ring

/-! ### 3. The pole classes -/

/-- With the pole vector supported on `s1, s2, w12`, two lower faces that agree on those slots
have the same pole. -/
private theorem poleLin_eq_aux {hp : Vertex 4 → K}
    (hsupp : ∀ v : Vertex 4, v ≠ bot4V → v 0 = true ∨ v 3 = true → hp v = 0) {a b : Fin 5}
    (hab : ∀ v : Vertex 4, ¬ (v 0 = true ∨ v 3 = true) →
      (Fin.insertNth a false v : Vertex 5) = Fin.insertNth b false v)
    (η : Vertex 5 → K) : poleLin hp a η = poleLin hp b η := by
  unfold poleLin
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  by_cases h : v 0 = true ∨ v 3 = true
  · rw [hsupp v (Finset.mem_erase.mp hv).1 h, zero_mul, zero_mul]
  · unfold lowEta
    rw [hab v h]

/-! ### 4. The `λ₁` case -/

/-- **The `λ₁` case of `Cell03ExcGe3Alg`.** If `H = c λ₁ L` with `c ≠ 0`, the class relations for
the faces `0` and `4` give `D(z₀) = D(z₁)` and `D(z₃) = D(z₄)`, so `D = 0`. -/
theorem false_of_lam1_ge3 [CharZero K] {g0 g3 c : K} {hp : Vertex 4 → K}
    {D H L : MvPolynomial (Vertex 4) K}
    (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0) (hc : c ≠ 0)
    (hsupp : ∀ v : Vertex 4, v ≠ bot4V → v 0 = true ∨ v 3 = true → hp v = 0)
    (hp12 : hp (singV 1) + hp (singV 2) ≠ 0)
    (hD0 : D ≠ 0) (hDbot : D.degreeOf bot4V = 0) (hDtop : D.degreeOf top4V = 0)
    (hW2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v D = 0)
    (hW1 : layerRestrict 1 D = 0)
    (hL0 : L ≠ 0) (hLtop : L.degreeOf top4V = 0)
    (hH : H = C c * Cell03LO04.lam1V g0 g3 * L)
    (hcls : ∀ (η : Vertex 5 → K) (c₀ : K) (S : Finset (Fin 5)),
      (∀ m, m ∈ S ↔ poleLin hp m η = c₀) →
      ∑ m ∈ S, cell03CCoef H L (loJ g0 g3 0 η) (loJ g0 g3 4 η) m * eval (lowEta η m) D = 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  -- the poles
  have hβ01 (η : Vertex 5 → K) : poleLin hp 1 η = poleLin hp 0 η :=
    poleLin_eq_aux hsupp (by decide) η
  have hβ43 (η : Vertex 5 → K) : poleLin hp 4 η = poleLin hp 3 η :=
    poleLin_eq_aux hsupp (by decide) η
  have hP : poleLinPoly hp 0 - poleLinPoly hp 3 ≠ 0 := by
    intro h0
    have e1 := congrArg (MvPolynomial.eval (indS 1)) h0
    have e3 := congrArg (MvPolynomial.eval (indS 3)) h0
    simp only [map_sub, map_zero, eval_poleLinPoly, sub_eq_zero] at e1 e3
    have a01 := poleLin_indS_succAbove hp 0 0
    have a31 := poleLin_indS_succAbove hp 3 1
    have a02 := poleLin_indS_succAbove hp 0 2
    have a33 := poleLin_indS_self hp 3
    rw [show (0 : Fin 5).succAbove 0 = 1 by decide] at a01
    rw [show (3 : Fin 5).succAbove 1 = 1 by decide] at a31
    rw [show (0 : Fin 5).succAbove 2 = 3 by decide] at a02
    have z0 : hp (singV 0) = 0 := hsupp _ (by decide) (Or.inl (by decide))
    rw [a01, a31, z0] at e1
    rw [a02, a33] at e3
    exact hp12 (by rw [← e1, e3, add_zero])
  -- the Wronskian coefficients
  have hl := eval_lam1V_loJ_eq g0 g3
  have hW04 (η : Vertex 5 → K) (q : Fin 4) := lo04W_lam1 hH (hl η) q
  have hW40 (η : Vertex 5 → K) (q : Fin 4) := lo04W_lam1 hH (hl η).symm q
  -- the two classes
  have hcls0 (η : Vertex 5 → K) (hne : poleLin hp 0 η ≠ poleLin hp 3 η) :
      eval (loJ g0 g3 0 η) L * eval (loJ g0 g3 4 η) L *
        (eval (lowEta η 1) D - eval (lowEta η 0) D) = 0 := by
    classical
    have h := hcls η (poleLin hp 0 η)
      (Finset.univ.filter fun m ↦ poleLin hp m η = poleLin hp 0 η) (fun m ↦ by simp)
    rw [Finset.sum_filter, Fin.sum_univ_five, hβ01, hβ43] at h
    simp [cell03CCoef, hW04, hW40, lamD, hne.symm] at h
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hc hg0)
    linear_combination h
  have hcls3 (η : Vertex 5 → K) (hne : poleLin hp 0 η ≠ poleLin hp 3 η) :
      eval (loJ g0 g3 0 η) L * eval (loJ g0 g3 4 η) L *
        (eval (lowEta η 4) D - eval (lowEta η 3) D) = 0 := by
    classical
    have h := hcls η (poleLin hp 3 η)
      (Finset.univ.filter fun m ↦ poleLin hp m η = poleLin hp 3 η) (fun m ↦ by simp)
    rw [Finset.sum_filter, Fin.sum_univ_five, hβ01, hβ43] at h
    simp [cell03CCoef, hW04, hW40, lamD, hne] at h
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hc hg3)
    linear_combination h
  -- from generic `η` to every `η`
  have hA : aeval (pJ g0 g3 0) L ≠ 0 := fun h ↦ hL0 (eq_zero_of_pJ0 g3 hg0 hLtop h)
  have hB : aeval (pJ g0 g3 4) L ≠ 0 := fun h ↦ hL0 (eq_zero_of_pJ4 g0 hg3 hLtop h)
  have key (a b : Fin 5) (hcl : ∀ η : Vertex 5 → K, poleLin hp 0 η ≠ poleLin hp 3 η →
      eval (loJ g0 g3 0 η) L * eval (loJ g0 g3 4 η) L *
        (eval (lowEta η b) D - eval (lowEta η a) D) = 0) :
      ∀ η : Vertex 5 → K, eval (lowEta η a) D = eval (lowEta η b) D := by
    have hprod : (poleLinPoly hp 0 - poleLinPoly hp 3) * (aeval (pJ g0 g3 0) L *
        aeval (pJ g0 g3 4) L * (rename (lowInsV b) D - rename (lowInsV a) D)) = 0 := by
      apply MvPolynomial.funext
      intro η
      simp only [map_mul, map_sub, map_zero, eval_poleLinPoly, ← eval_loJ_eq,
        ← eval_lowEta_eq_rename hDtop]
      by_cases hη : poleLin hp 0 η = poleLin hp 3 η
      · rw [hη, sub_self, zero_mul]
      · rw [hcl η hη, mul_zero]
    have h3 := (mul_eq_zero.mp hprod).resolve_left hP
    have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hA hB)
    intro η
    rw [eval_lowEta_eq_rename hDtop, eval_lowEta_eq_rename hDtop, sub_eq_zero.mp h4]
  exact hD0 (eq_zero_of_lowEta_eq hDbot hDtop hW2 hW1 (key 0 1 hcls0) (key 3 4 hcls3))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
