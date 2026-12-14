/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinks
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLinear
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLayer

/-!
# The checked part of the `{1,2}` geometric bridge, anchored at face 2

This file specializes the existing arbitrary-order transfer to the correct
anchor. Its two helper hypotheses give precisely LINK(01) and LINK(34).
`AnchorTwoData` leaves U(a), clearing, and the helper nonvanishing explicit.
There is no constructor from `SingData` here and no unconditional core exclusion.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.RegCascade
open UnitLinks
variable {K : Type*} [Field K]

section Transfer
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- U(b) at anchor 2, with no upper bound on the vanishing order. -/
theorem normalized_transfer_at_two (F : Fin 5 → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0)
    (M : Fin 5 → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    (G μ : Fin 5 → Ser τ K) (γ : Fin 5 → K) (m0 : K) (hm0 : m0 ≠ 0)
    (hG0 : ∀ i, PowerSeries.constantCoeff (G i) = C (γ i))
    (hμ0 : ∀ i, PowerSeries.constantCoeff (μ i) = C m0) (hγ : γ 2 ≠ 0)
    {P : MvPolynomial σ K} {r : ℕ} (hP : P ∈ idealOfVars σ K ^ r) (d : Fin 5)
    (hcr : μ d * aeval (F d) P * G 2 = μ 2 * aeval (F 2) P * G d) :
    RegCascade.pull (M d) (homogeneousComponent r P) =
      C (γ d / γ 2) * RegCascade.pull (M 2) (homogeneousComponent r P) := by
  have hc := transfer_of_series_cross F hF0 M hF1 G μ γ m0 hm0 hG0 hμ0 hP 2 d hcr
  apply mul_left_cancel₀ (show (C (γ 2) : MvPolynomial τ K) ≠ 0 from C_ne_zero.mpr hγ)
  calc
    _ = C (γ d) * RegCascade.pull (M 2) (homogeneousComponent r P) := hc
    _ = C (γ 2) * (C (γ d / γ 2) *
        RegCascade.pull (M 2) (homogeneousComponent r P)) := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      field_simp [hγ]

end Transfer

/-- The explicit input from U(a), the local chart, and the two L3 helpers. -/
structure AnchorTwoData (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) where
  N : InitRing K
  D : InitRing K
  G : Fin 5 → InitRing K
  μ : Fin 5 → Ser (Vertex 5) K
  m0 : K
  denominator_ne_zero : D ≠ 0
  reduced : IsRelPrime N D
  factorA : ∀ i, hatA Q i = G i * D
  factorB : ∀ i, hatB Q i = -G i * N
  scale_ne_zero : m0 ≠ 0
  scale_zero : ∀ i, PowerSeries.constantCoeff (μ i) = C m0
  anchor_unit : eval (baseInit x) (G 2) ≠ 0
  clearA : ∀ i, taylor (baseInit x) (hatA Q i) =
    μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerA Q x)
  clearB : ∀ i, taylor (baseInit x) (hatB Q i) =
    μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerB Q x)
  helper01 : ∃ d, deltaMap 0 (hatA Q d) ≠ 0 ∨ deltaMap 0 (hatB Q d) ≠ 0
  helper34 : ∃ d, deltaMap 3 (hatA Q d) ≠ 0 ∨ deltaMap 3 (hatB Q d) ≠ 0

/-- The two permitted helper links, without requiring the two VAN pairs to be LINKs. -/
theorem anchor_two_links {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : AnchorTwoData Q x) :
    eval (baseInit x) (data.G 0) = eval (baseInit x) (data.G 1) ∧
      eval (baseInit x) (data.G 3) = eval (baseInit x) (data.G 4) :=
  ⟨gamma_link data.factorA data.factorB x 0 data.helper01,
    gamma_link data.factorA data.factorB x 3 data.helper34⟩

/-- Every pencil member has the same transfer character, at every order. -/
theorem pencil_transfer_at_two {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : AnchorTwoData Q x)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i v) = 0)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i v) =
      linForm (regM Q (baseInit x) i v))
    (a b : K) {r : ℕ}
    (hP : C a * centerA Q x + C b * centerB Q x ∈ idealOfVars (Fin 15) K ^ r)
    (d : Fin 5) :
    RegCascade.pull (regM Q (baseInit x) d)
        (homogeneousComponent r (C a * centerA Q x + C b * centerB Q x)) =
      C (eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)) *
        RegCascade.pull (regM Q (baseInit x) 2)
          (homogeneousComponent r (C a * centerA Q x + C b * centerB Q x)) := by
  let H : Fin 5 → InitRing K := fun i ↦ C a * hatA Q i + C b * hatB Q i
  have hfactor : H d * data.G 2 = H 2 * data.G d := by
    simp only [H, data.factorA, data.factorB]
    ring
  have hclear (i : Fin 5) : taylor (baseInit x) (H i) =
      data.μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i)
        (C a * centerA Q x + C b * centerB Q x) := by
    simp only [H, map_add, map_mul, data.clearA, data.clearB, aeval_C]
    simp [taylor]
    <;> ring
  have hc := congrArg (taylor (baseInit x)) hfactor
  rw [map_mul, map_mul, hclear d, hclear 2] at hc
  exact normalized_transfer_at_two _ hF0 _ hF1
    (fun i ↦ taylor (baseInit x) (data.G i)) data.μ
    (fun i ↦ eval (baseInit x) (data.G i)) data.m0 data.scale_ne_zero
    (fun i ↦ constantCoeff_taylor _ _) data.scale_zero data.anchor_unit hP d hc

#print axioms normalized_transfer_at_two
#print axioms anchor_two_links
#print axioms pencil_transfer_at_two
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
