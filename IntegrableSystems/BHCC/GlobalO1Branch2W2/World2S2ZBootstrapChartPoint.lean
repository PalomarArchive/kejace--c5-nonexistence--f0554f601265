/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapChartInverse

/-!
# The regular layered point of the alternative N12 chart

The actual lower slopes and private discriminants are nonzero at the layered point
when `c1*g1` is nonzero. The backward denominators have values `-c1*A` and `-g1*A`.
The final finite table identifies the fourteen retained coordinates of lower face zero;
its independence over a component still requires the component/product-ring argument.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal UnitLinks
variable {K : Type*} [Field K] [Infinite K]

/-- Encode an actual initial tuple in the fixed 26-column enumeration. -/
def n12SourceValues (y : InitialData 4 K) : Fin 26 → K := fun j ↦ y (initialColumn j)

/-- The encoded lower profiles are precisely the project's lower faces. -/
theorem n12_lower_source (y : InitialData 4 K) (m : Fin 5) :
    n12Lower (n12SourceValues y) m = lower4 y m := by
  funext v
  unfold n12Lower lower4 ext0
  by_cases hv : weight (Fin.insertNth m false v) < 4
  · rw [dif_pos hv]
    obtain ⟨j, hj⟩ := v5Init_of_wt_lt4 _ hv
    have hi : v5InitIdx (Fin.insertNth m false v) = some j := by
      rw [← hj, v5InitIdx_v5Init]
    rw [hi]
    exact congrArg y (Subtype.ext hj)
  · rw [dif_neg hv, v5InitIdx_of_wt_ge4 _ (by omega)]
    rfl

/-- Low-slot row numbers corresponding to the four private solve variables. -/
def n12PrivateRow : Fin 4 → Fin 15 := ![2, 12, 12, 12]

theorem n12_private_row_slot : ∀ q : Fin 4, v4Low (n12PrivateRow q) = n12PrivateSlot q :=
  by decide

/-- The normalized gradient in the four pivots is `c1,g1,g1,g1`. -/
theorem n12_layered_pivot {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (q : Fin 4) :
    lowGrad Q (baseInit x) (n12Companion q) (n12PrivateRow q) =
      if q = 0 then normC Q x 1 else normG Q x 1 := by
  rw [lowGrad_layB_eq hMA hΔ hα hA]
  rw [n12_private_row_slot]
  by_cases hq : q = 0 <;> simp [n12PrivateSlot, hq, normC, normG]

/-- The actual private discriminants are `-c1*A²` and `-g1*A²`, at every companion. -/
theorem n12_layered_discriminant {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (q : Fin 4) :
    eval (n12Lower (n12SourceValues (baseInit x)) (n12Companion q))
        (privateDisc Q (n12PrivateSlot q) top4V) =
      -(if q = 0 then normC Q x 1 else normG Q x 1) * eval x (allDegA Q) ^ 2 := by
  rw [n12_lower_source]
  have hs : eval (lower4 (baseInit x) (n12Companion q)) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x _).1]
    exact hA
  have he := eval_privateDisc_lowGrad hMA (baseInit x) (n12Companion q)
    (n12PrivateRow q) hs
  rw [n12_private_row_slot, n12_layered_pivot hMA hΔ hα hA,
    (eval_layB_A_B hMA x _).1] at he
  exact he

/-- The alternative chart's regular source domain contains the layered point.
Only `c1` and `g1` are inverted, so `g0` may vanish. -/
theorem n12_layered_source_regular {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    N12SourceRegular Q (n12Retained (n12SourceValues (baseInit x)))
      (fun q ↦ n12SourceValues (baseInit x) (n12PrivateColumn q)) := by
  apply (n12_source_regular_iff hMA _ _).mpr
  intro q
  rw [n12_fill_retained]
  constructor
  · rw [n12_lower_source, (eval_layB_A_B hMA x _).1]
    exact hA
  · rw [n12_layered_discriminant hMA hΔ hα hA]
    apply mul_ne_zero _ (pow_ne_zero 2 hA)
    apply neg_ne_zero.mpr
    split_ifs <;> assumption

/-- The backward denominators at the actual forward layered point have exact values. -/
theorem n12_layered_inverse_den {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (q : Fin 4) :
    let y := n12SourceValues (baseInit x)
    let w := n12Retained y
    let u := fun q ↦ y (n12PrivateColumn q)
    (n12Pencil Q w (u 0) q).inverseDen (n12Lag Q w u q) =
      -(if q = 0 then normC Q x 1 else normG Q x 1) * eval x (allDegA Q) := by
  dsimp only
  let y := n12SourceValues (baseInit x)
  let w := n12Retained y
  let u := fun q ↦ y (n12PrivateColumn q)
  have hs : (n12Pencil Q w (u 0) q).slope (u q) = eval x (allDegA Q) := by
    dsimp only [N12Pencil.slope]
    rw [← n12_lower_slope hMA, n12_fill_retained, n12_lower_source,
      (eval_layB_A_B hMA x _).1]
  have hd : (n12Pencil Q w (u 0) q).disc =
      -(if q = 0 then normC Q x 1 else normG Q x 1) * eval x (allDegA Q) ^ 2 := by
    dsimp only [N12Pencil.disc]
    rw [← n12_lower_discriminant hMA, n12_fill_retained,
      n12_layered_discriminant hMA hΔ hα hA]
  have he := (n12Pencil Q w (u 0) q).forward_den (u q) (hs ▸ hA)
  rw [hs, hd] at he
  apply mul_right_cancel₀ hA
  change (n12Pencil Q w (u 0) q).inverseDen
    ((n12Pencil Q w (u 0) q).forward (u q)) * _ = _
  linear_combination he

/-- The first seven projection rows come from the direct target coordinates;
the last seven come from the retained fibre coordinates. -/
def n12ProjectionRow : Fin 14 → Fin 15 := ![1, 10, 9, 8, 14, 13, 12, 0, 3, 4, 7, 6, 5, 11]

/-- The retained-coordinate labels of all lower-face-zero slots except `s1=y2`. -/
def n12ProjectionIndex : Fin 14 → (Fin 11 ⊕ Fin 11) := ![
  .inl 0, .inl 2, .inl 3, .inl 4, .inl 7, .inl 6, .inl 5,
  .inr 0, .inr 2, .inr 3, .inr 7, .inr 8, .inr 9, .inr 10]

theorem n12_projection_rows_injective : Function.Injective n12ProjectionRow := by decide

theorem n12_projection_indices_injective : Function.Injective n12ProjectionIndex := by decide

/-- Exact coordinate form of the `7+7` lower projection. -/
theorem n12_lower_projection (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (r : Fin 14) :
    n12Lower (n12Fill w u) 0 (v4Low (n12ProjectionRow r)) = w (n12ProjectionIndex r) := by
  fin_cases r <;> rfl

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
