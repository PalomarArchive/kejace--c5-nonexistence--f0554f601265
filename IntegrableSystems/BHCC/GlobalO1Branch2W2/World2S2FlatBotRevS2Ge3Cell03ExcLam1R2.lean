/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcR2

/-!
# The DPV cell `{0,3}`, `a = 0`, `r = 2`, exceptional `ρ`: the case `H = c λ₁ L`

In the setting of `Cell03ExcR2Alg`, suppose `H = c λ₁ L` (`λ₁ = lam1V g0 g3`). Then the exact
`r = 2` pole-path identity for the faces `0` and `4` forces `D(z_0) = D(z_1)` and
`D(z_3) = D(z_4)` for every `η`.

* `eval_cell03R2Vt_lam1V_sub`: since `λ₁ ∘ J_0 = λ₁ ∘ J_4`, the difference `λ₁(v_t 0) - λ₁(v_t 4)`
  on the pole path is the signed sum `∑_m pole04Coef (g0, 0, 0, g3) m · D(z_m) / (α t + β_m)`,
  up to the factor `-α`.
* `exists_finset_eval_cell03R2Vt_ne_zero`: if `L(J_i η) ≠ 0`, then `L(v_t i) ≠ 0` for all good `t`
  off a finite set (the cleared profile is a polynomial in `1 / t` with value `α⁵ J_i η` at `0`).
* `lowEta_eq_of_lam1_r2`: the partial-fraction residues give the pole-class relations of
  `pole04_degreeOf_eq_zero`, so `D` is free of every slot containing the coordinate `0` or `3`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial Function IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1LevelIdeal (lagW3Idx)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect (lowEta)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04 (lam1V)

variable {K : Type*} [Field K]

private theorem eval_mul_of_isHomogeneous' {ι : Type*} [Fintype ι] {Ψ : MvPolynomial ι K} {n : ℕ}
    (h : Ψ.IsHomogeneous n) (c : K) (z : ι → K) :
    eval (fun v ↦ c * z v) Ψ = c ^ n * eval z Ψ := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hs : ∑ i, d i = n := by
    rw [h.degree_eq_sum_deg_support hd, ← Finsupp.degree_eq_sum]
    rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

/-! ### 1. `λ₁` on the pole path -/

theorem eval_cell03R2Vt_lam1V_sub {g0 g3 α : K} (hα : α ≠ 0) (hp : Vertex 4 → K)
    (D : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) (t : K) :
    ∑ m : Fin 5, pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) D / (α * t + poleLin hp m η) =
      -α * (eval (cell03R2Vt g0 g3 α hp D η t 0) (lam1V g0 g3) -
        eval (cell03R2Vt g0 g3 α hp D η t 4) (lam1V g0 g3)) := by
  have hw3 : ∀ q : Fin 4, Cube.weight (lagW3 q) = 3 := by decide
  have hw2 : Cube.weight (w2V 2) ≠ 3 := by decide
  have m00 : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0)) = 1 := by decide
  have m03 : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 := by decide
  have m40 : missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 0)) = 0 := by decide
  have m43 : missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 3)) = 3 := by decide
  have e0 := eval_loJ_cell03Lam g0 g3 η (i := 0) (Or.inl rfl)
  have e4 := eval_loJ_cell03Lam g0 g3 η (i := 4) (Or.inr rfl)
  rw [eval_cell03Lam] at e0 e4
  have hl : ∀ w : Vertex 4 → K, eval w (lam1V g0 g3) =
      g0 * w (lagW3 0) + g3 * w (lagW3 3) - g0 * g3 * w (w2V 2) := fun w ↦ eval_cell03Lam g0 g3 w
  rw [hl, hl]
  simp only [cell03R2Vt, hw3, hw2, ↓reduceIte, add_zero, m00, m03, m40, m43]
  have p0 : pole04Coef ![g0, 0, 0, g3] 0 = -g0 := rfl
  have p1 : pole04Coef ![g0, 0, 0, g3] 1 = g0 := rfl
  have p2 : pole04Coef ![g0, 0, 0, g3] 2 = 0 := rfl
  have p3 : pole04Coef ![g0, 0, 0, g3] 3 = -g3 := rfl
  have p4 : pole04Coef ![g0, 0, 0, g3] 4 = g3 := rfl
  rw [Fin.sum_univ_five, p0, p1, p2, p3, p4]
  have hq : ∀ x y : K, x / (α * y) = x / y * α⁻¹ := fun x y ↦ by
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv]
  simp only [hq]
  have hαi : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
  linear_combination α * (e0 - e4) -
    (g0 * (eval (lowEta η 1) D / (α * t + poleLin hp 1 η)) +
      g3 * (eval (lowEta η 4) D / (α * t + poleLin hp 4 η)) -
      g0 * (eval (lowEta η 0) D / (α * t + poleLin hp 0 η)) -
      g3 * (eval (lowEta η 3) D / (α * t + poleLin hp 3 η))) * hαi

/-! ### 2. `L` does not vanish on the pole path for cofinitely many `t` -/

/-- If `L(J_i η) ≠ 0` and `L` is homogeneous, then `L(v_t i) ≠ 0` for every good `t` off a finite
set: `t^{-5 a} ∏_m (α t + β_m)^a L(v_t i)` is a polynomial in `1 / t` with value
`α^{5 a} L(J_i η) ≠ 0` at `0`. -/
theorem exists_finset_eval_cell03R2Vt_ne_zero {g0 g3 α : K} (hα : α ≠ 0) (hp : Vertex 4 → K)
    (D : MvPolynomial (Vertex 4) K) {L : MvPolynomial (Vertex 4) K} {a : ℕ}
    (hLhom : L.IsHomogeneous a) (i : Fin 5) (η : Vertex 5 → K)
    (hJ : eval (loJ g0 g3 i η) L ≠ 0) :
    ∃ B : Finset K, ∀ t : K, t ∉ B → (∀ m : Fin 5, α * t + poleLin hp m η ≠ 0) →
      eval (cell03R2Vt g0 g3 α hp D η t i) L ≠ 0 := by
  classical
  let β : Fin 5 → K := fun m ↦ poleLin hp m η
  let lin : Fin 5 → Polynomial K := fun m ↦ Polynomial.C α + Polynomial.C (β m) * Polynomial.X
  let vt : Vertex 4 → Polynomial K := fun v ↦
    Polynomial.C (loJ g0 g3 i η v) * ∏ m : Fin 5, lin m -
      if Cube.weight v = 3 then
        Polynomial.C (eval (lowEta η (missCoord (Fin.insertNth i true v))) D / α) *
          Polynomial.X * ∏ m ∈ Finset.univ.erase (missCoord (Fin.insertNth i true v)), lin m
      else 0
  let Lp : Polynomial K := MvPolynomial.aeval vt L
  have hev (s : K) : Lp.eval s = eval (fun v ↦ (vt v).eval s) L := by
    have h := congrArg (fun φ ↦ φ L) (MvPolynomial.comp_aeval (R := K) vt (Polynomial.aeval s))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h
    rw [h]; rfl
  have hlin (s : K) (m : Fin 5) : (lin m).eval s = α + β m * s := by
    simp [lin]
  have h0 : Lp.eval 0 ≠ 0 := by
    rw [hev]
    have hfun : (fun v ↦ (vt v).eval 0) = fun v ↦ α ^ 5 * loJ g0 g3 i η v := by
      funext v
      simp only [vt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, hlin, mul_zero, add_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
        zero_mul, sub_zero, Polynomial.eval_zero] <;> ring
    rw [hfun, eval_mul_of_isHomogeneous' hLhom]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hα)) hJ
  have hLp : Lp ≠ 0 := fun h ↦ h0 (by rw [h, Polynomial.eval_zero])
  refine ⟨insert 0 (Lp.roots.toFinset.image (·⁻¹)), fun t ht hgood hz ↦ ht ?_⟩
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self _ _)
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t⁻¹, ?_, inv_inv t⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hLp, Polynomial.IsRoot.def, hev]
  have hfun : (fun v ↦ (vt v).eval t⁻¹) =
      fun v ↦ (∏ m : Fin 5, (α + β m * t⁻¹)) * cell03R2Vt g0 g3 α hp D η t i v := by
    funext v
    simp only [vt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, hlin]
    unfold cell03R2Vt
    split_ifs with hw
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
        hlin]
      set m := missCoord (Fin.insertNth i true v)
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ α + β m * t⁻¹) (Finset.mem_univ m)]
      set P := ∏ x ∈ Finset.univ.erase m, (α + β x * t⁻¹)
      have hm : α * t + poleLin hp m η ≠ 0 := hgood m
      have he : α + β m * t⁻¹ = (α * t + poleLin hp m η) * t⁻¹ := by
        simp only [β]; field_simp
      rw [he]
      field_simp
      ring
    · simp [mul_comm]
  rw [hfun, eval_mul_of_isHomogeneous' hLhom, hz, mul_zero]

/-! ### 3. The case `H = c λ₁ L` -/

private theorem ins0_eq_ins1 :
    ∀ v : Vertex 4, v 0 = false → (Fin.insertNth 0 false v : Vertex 5) = Fin.insertNth 1 false v := by
  decide

private theorem ins3_eq_ins4 :
    ∀ v : Vertex 4, v 3 = false → (Fin.insertNth 3 false v : Vertex 5) = Fin.insertNth 4 false v := by
  decide

/-- A polynomial free of every slot containing the coordinate `j ∈ {0, 3}` takes the same value
at the lower faces `j` and `j + 1`. -/
private theorem eval_lowEta_eq_of_degreeOf {D : MvPolynomial (Vertex 4) K} {m m' : Fin 5}
    {j : Fin 4}
    (hins : ∀ v : Vertex 4, v j = false →
      (Fin.insertNth m false v : Vertex 5) = Fin.insertNth m' false v)
    (hdeg : ∀ v : Vertex 4, v j = true → D.degreeOf v = 0) (η : Vertex 5 → K) :
    eval (lowEta η m) D = eval (lowEta η m') D := by
  refine hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl
  have hvj : v j = false := by
    by_contra h
    exact (mem_vars_iff_degreeOf_ne_zero.mp hv) (hdeg v (by simpa using h))
  rw [eval_X, eval_X]
  unfold lowEta
  split_ifs
  · rfl
  · rw [hins v hvj]

/-- **The case `H = c λ₁ L` at `r = 2`.** In the setting of `Cell03ExcR2Alg`, if `H = c λ₁ L`,
the exact pole-path identity of the faces `0` and `4` gives `D(z_0) = D(z_1)` and
`D(z_3) = D(z_4)` for every `η`. -/
theorem lowEta_eq_of_lam1_r2 [CharZero K] {g0 g3 α c : K} {hp : Vertex 4 → K}
    {D H L : MvPolynomial (Vertex 4) K} {a : ℕ}
    (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0) (hα : α ≠ 0) (hc : c ≠ 0)
    (hpW3 : ∀ q : Fin 4, hp (lagW3 q) = 0) (hptop : hp top4V = 0)
    (hpsum : ∑ q : Fin 4, hp (singV q) ≠ 0)
    (hD0 : D ≠ 0) (hDtop : D.degreeOf top4V = 0)
    (hLhom : L.IsHomogeneous a) (hL0 : L ≠ 0) (hLtop : L.degreeOf top4V = 0)
    (hH : H = C c * Cell03LO04.lam1V g0 g3 * L)
    (hid : ∀ (η : Vertex 5 → K) (t : K), (∀ m : Fin 5, α * t + poleLin hp m η ≠ 0) →
      eval (cell03R2Vt g0 g3 α hp D η t 0) H * eval (cell03R2Vt g0 g3 α hp D η t 4) L =
        eval (cell03R2Vt g0 g3 α hp D η t 4) H * eval (cell03R2Vt g0 g3 α hp D η t 0) L) :
    (∀ η : Vertex 5 → K, eval (lowEta η 0) D = eval (lowEta η 1) D) ∧
      (∀ η : Vertex 5 → K, eval (lowEta η 3) D = eval (lowEta η 4) D) := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hN0 : aeval (pJ g0 g3 0) L ≠ 0 := fun h ↦ hL0 (eq_zero_of_pJ0 g3 hg0 hLtop h)
  have hN4 : aeval (pJ g0 g3 4) L ≠ 0 := fun h ↦ hL0 (eq_zero_of_pJ4 g0 hg3 hLtop h)
  have hres : ∀ η : Vertex 5 → K, eval η (aeval (pJ g0 g3 0) L * aeval (pJ g0 g3 4) L) ≠ 0 →
      ∀ c₀ : K, ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin hp m η = c₀),
        pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) D = 0 := by
    intro η hη c₀
    rw [map_mul, ← eval_loJ_eq, ← eval_loJ_eq] at hη
    obtain ⟨B0, hB0⟩ :=
      exists_finset_eval_cell03R2Vt_ne_zero hα hp D hLhom 0 η (left_ne_zero_of_mul hη)
    obtain ⟨B4, hB4⟩ :=
      exists_finset_eval_cell03R2Vt_ne_zero hα hp D hLhom 4 η (right_ne_zero_of_mul hη)
    refine partialFrac_sum_res_eq_zero hα (S := Finset.univ) (K_c := 0) (B := B0 ∪ B4)
      (res := fun m ↦ pole04Coef ![g0, 0, 0, g3] m * eval (lowEta η m) D)
      (c_val := fun m ↦ poleLin hp m η) (fun t ht hgood ↦ ?_) c₀
    have hgood' : ∀ m : Fin 5, α * t + poleLin hp m η ≠ 0 := fun m ↦ hgood m (Finset.mem_univ m)
    have hl0 := hB0 t (fun h ↦ ht (Finset.mem_union_left _ h)) hgood'
    have hl4 := hB4 t (fun h ↦ ht (Finset.mem_union_right _ h)) hgood'
    have hi := hid η t hgood'
    rw [hH] at hi
    simp only [map_mul, eval_C] at hi
    have hprod : c * eval (cell03R2Vt g0 g3 α hp D η t 0) L * eval (cell03R2Vt g0 g3 α hp D η t 4) L *
        (eval (cell03R2Vt g0 g3 α hp D η t 0) (lam1V g0 g3) -
          eval (cell03R2Vt g0 g3 α hp D η t 4) (lam1V g0 g3)) = 0 := by
      linear_combination hi
    have hlam := sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hc hl0) hl4))
    rw [zero_add, eval_cell03R2Vt_lam1V_sub hα hp D η t, hlam, sub_self, mul_zero]
  have hdeg := fun (v : Vertex 4) (hv : v 0 = true ∨ v 3 = true) ↦
    pole04_degreeOf_eq_zero hp hDtop hg0 hg3 hpsum (mul_ne_zero hN0 hN4) hres hv
  exact ⟨eval_lowEta_eq_of_degreeOf (j := 0) ins0_eq_ins1 (fun v hv ↦ hdeg v (Or.inl hv)),
    eval_lowEta_eq_of_degreeOf (j := 3) ins3_eq_ins4 (fun v hv ↦ hdeg v (Or.inr hv))⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
