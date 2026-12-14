module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectOffdiag
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectSignCorners
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCubicNormalized

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.AllMinusAllDeg

variable {K : Type*} [Field K] [CharZero K]

theorem pair_ge4_injective {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} (hd : 4 ≤ d) {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart d F = F) (hG : homogSqPart d G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) : F = 0 ∧ G = 0 := by
  let r' : Fin 4 → K := fun i ↦ (r 3)⁻¹ * r i
  have hr' : ∀ i, r' i ≠ 0 := fun i ↦ mul_ne_zero (inv_ne_zero (hr 3)) (hr i)
  have hr3' : r' 3 = 1 := inv_mul_cancel₀ (hr 3)
  obtain ⟨hF', hG', hdef', hbackF, hbackG⟩ :=
    pairConsecDefect_scale (c := (r 3)⁻¹) (inv_ne_zero (hr 3)) (by omega : 1 ≤ d) hF hG hdef
  have hN := normalizedPairKernel_of_pairConsecDefect hr' (by omega : 1 ≤ d) hF' hG' hdef'
  let A := diagScale (fun v ↦ ((r 3)⁻¹)⁻¹ ^ weight v) F
  let B := C (((r 3)⁻¹)⁻¹ ^ (d - 1)) * diagScale (fun v ↦ ((r 3)⁻¹)⁻¹ ^ weight v) G
  change NormalizedPairKernel r' d (normalize r' A) (normalize r' B) at hN
  have hz : normalize r' A = 0 ∧ normalize r' B = 0 := by
    by_cases hne : ¬ (r' 0 = 1 ∧ r' 1 = 1 ∧ r' 2 = 1)
    · exact offdiag_normalized_ge4 hr' hr3' hne hd hN
    · obtain ⟨h0, h1, h2⟩ := not_not.mp hne
      have heqr : r' = (fun _ ↦ 1) := by
        funext i
        fin_cases i <;> assumption
      rw [heqr] at hN ⊢
      have hi : ∀ A B, NormalizedPairKernel (fun _ : Fin 4 ↦ (1 : K)⁻¹) 3 A B →
          ∃ a b : K, A = C a * esymm CubeVertex K 3 + C b * majCubic 5 := by
        simpa only [inv_one] using (GlobalO1DiagCorner.diagonal_normalized_cubic_span (K := K))
      exact LayeredDerivatives.pair_deg_ge_four_zero (fun _ ↦ one_ne_zero)
        GlobalO1DiagCorner.diagonal_normalized_cubic_span hi hd hN
  exact ⟨hbackF ((normalize_eq_zero_iff hr' _).mp hz.1),
    hbackG ((normalize_eq_zero_iff hr' _).mp hz.2)⟩

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
