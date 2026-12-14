/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcFin10
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcLam1Ge3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcLam1R2

/-!
# The DPV cell `{0,3}`, `a = 0`: the two statements of polynomial algebra in characteristic zero

`Cell03ExcGe3Alg K` and `Cell03ExcR2Alg K` (modules `…Cell03ExcGe3`, `…Cell03ExcR2`) are stated for
an arbitrary field and are false in characteristic two (round `20261207-O1-cell03-exc-alg`).

* `Cell03ExcGe3AlgCZ K`, `Cell03ExcR2AlgCZ K`: the same statements for a field `K` of
  characteristic zero.
* `cell03ExcGe3AlgCZ`, `cell03ExcR2AlgCZ`: both hold for every field of characteristic zero.

Proof (draft 2 of the round, with the middle face `3` only).
1. `exc_vertex4` with `excFin10`: from (LO) for the pairs of faces `(0, 4)` and `(0, 3)`,
   `H = c L`, `H = c λ₁ L` or `c L = λ₁ H` (`λ₁ = lam1V g0 g3`). This step needs only
   `g0, g3, g0 + g3 ≠ 0`; the hypothesis `excForm g3 g0 = 0` is not used.
2. `r ≥ 3`: `false_of_lam1_ge3` excludes the two cases with `λ₁` through the class relations, the
   `W₂` layer rule and `layerRestrict 1 D = 0`.
3. `r = 2`: `lowEta_eq_of_lam1_r2` (the exact pole-path identity for the faces `0`, `4` and partial
   fractions) and `eq_zero_of_lowEta_eq` exclude them.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04 (lam1V)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

variable {K : Type*} [Field K]

/-- **`Cell03ExcGe3Alg` over a field of characteristic zero**: the residual statement of
polynomial algebra of the cell `{0,3}`, `a = 0`, at `r ≥ 3` and exceptional `ρ`. -/
def Cell03ExcGe3AlgCZ (K : Type*) [Field K] [CharZero K] : Prop := Cell03ExcGe3Alg K

/-- **`Cell03ExcR2Alg` over a field of characteristic zero**: the residual statement of polynomial
algebra of the cell `{0,3}`, `a = 0`, at `r = 2` and exceptional `ρ`. -/
def Cell03ExcR2AlgCZ (K : Type*) [Field K] [CharZero K] : Prop := Cell03ExcR2Alg K

theorem lam1V_ne_zero {g0 : K} (g3 : K) (hg0 : g0 ≠ 0) : lam1V g0 g3 ≠ 0 := by
  intro h
  have h1 := congrArg (eval (fun v : Vertex 4 ↦ if v = lagW3 0 then (1 : K) else 0)) h
  have e1 : lagW3 3 ≠ lagW3 0 := by decide
  have e2 : w2V 2 ≠ lagW3 0 := by decide
  simp [lam1V, e1, e2] at h1
  exact hg0 h1

/-- The vector `c` of the class relations changes sign when `H` and `L` are exchanged. -/
theorem cell03CCoef_swap (H L : MvPolynomial (Vertex 4) K) (τ0 τ4 : Vertex 4 → K) (m : Fin 5) :
    cell03CCoef L H τ0 τ4 m = -cell03CCoef H L τ0 τ4 m := by
  fin_cases m <;> simp [cell03CCoef, lo04W] <;> ring

/-- The quotient form of `c L = λ₁ H`. -/
theorem eq_lam1V_mul_of_C_mul {g0 g3 c : K} (hg0 : g0 ≠ 0) {H L : MvPolynomial (Vertex 4) K}
    (hH0 : H ≠ 0) (h : C c * L = lam1V g0 g3 * H) : c⁻¹ ≠ 0 ∧ L = C c⁻¹ * lam1V g0 g3 * H := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at h
    exact (mul_ne_zero (lam1V_ne_zero g3 hg0) hH0) h.symm
  refine ⟨inv_ne_zero hc, ?_⟩
  have e : (C c⁻¹ : MvPolynomial (Vertex 4) K) * C c = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  linear_combination (-L) * e + C c⁻¹ * h

/-- **`Cell03ExcGe3Alg` holds in characteristic zero.** -/
theorem cell03ExcGe3AlgCZ [CharZero K] : Cell03ExcGe3AlgCZ K := by
  intro g0 g3 hp r D H L k a hg0 hg3 hg03 _ hsupp hp12 _ _ hD0 hDbot hDtop _ hlayer hW1 _
    hH hL hH0 hL0 _ _ hHMA hLMA hHtop hLtop hLO hcls
  have hρ0 : g3 / g0 ≠ 0 := div_ne_zero hg3 hg0
  have hρm1 : g3 / g0 ≠ -1 := by
    intro h
    apply hg03
    field_simp at h
    linear_combination h
  have hW2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v D = 0 :=
    hlayer 1
  rcases exc_vertex4 hg0 hg3 (excFin10 hρ0 hρm1) hH hL hH0 hL0 hHMA hLMA hHtop hLtop
    (fun η ↦ hLO 0 4 η) (fun η ↦ hLO 0 3 η) with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨c, hc⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      rw [C_0, zero_mul, zero_mul] at hc
      exact hH0 hc
    exact (false_of_lam1_ge3 hg0 hg3 hc0 hsupp hp12 hD0 hDbot hDtop hW2 hW1 hL0 hLtop hc hcls).elim
  · obtain ⟨hc0, hc'⟩ := eq_lam1V_mul_of_C_mul hg0 hH0 hc
    refine (false_of_lam1_ge3 hg0 hg3 hc0 hsupp hp12 hD0 hDbot hDtop hW2 hW1 hH0 hHtop hc'
      fun η c₀ S hS ↦ ?_).elim
    have h := hcls η c₀ S hS
    simp only [cell03CCoef_swap H L, neg_mul, Finset.sum_neg_distrib, h, neg_zero]

/-- **`Cell03ExcR2Alg` holds in characteristic zero.** -/
theorem cell03ExcR2AlgCZ [CharZero K] : Cell03ExcR2AlgCZ K := by
  intro g0 g3 α hp D H L k a hg0 hg3 hg03 _ hα hpW3 hptop hpsum _ hD0 hDbot hDtop hlayer hW1 _
    hH hL hH0 hL0 _ _ hHMA hLMA hHtop hLtop hLO hid
  have hρ0 : g3 / g0 ≠ 0 := div_ne_zero hg3 hg0
  have hρm1 : g3 / g0 ≠ -1 := by
    intro h
    apply hg03
    field_simp at h
    linear_combination h
  have hW2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v D = 0 :=
    hlayer 1
  rcases exc_vertex4 hg0 hg3 (excFin10 hρ0 hρm1) hH hL hH0 hL0 hHMA hLMA hHtop hLtop
    (fun η ↦ hLO 0 4 η) (fun η ↦ hLO 0 3 η) with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨c, hc⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      rw [C_0, zero_mul, zero_mul] at hc
      exact hH0 hc
    obtain ⟨h01, h34⟩ := lowEta_eq_of_lam1_r2 hg0 hg3 hα hc0 hpW3 hptop hpsum hD0 hDtop hL hL0
      hLtop hc (fun η t hgood ↦ hid 0 4 η t hgood)
    exact (hD0 (eq_zero_of_lowEta_eq hDbot hDtop hW2 hW1 h01 h34)).elim
  · obtain ⟨hc0, hc'⟩ := eq_lam1V_mul_of_C_mul hg0 hH0 hc
    obtain ⟨h01, h34⟩ := lowEta_eq_of_lam1_r2 hg0 hg3 hα hc0 hpW3 hptop hpsum hD0 hDtop hH hH0
      hHtop hc' (fun η t hgood ↦ by linear_combination -(hid 0 4 η t hgood))
    exact (hD0 (eq_zero_of_lowEta_eq hDbot hDtop hW2 hW1 h01 h34)).elim

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
