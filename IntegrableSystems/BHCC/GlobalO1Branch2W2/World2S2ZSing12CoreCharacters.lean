module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CorePencil

/-! Simultaneous collapse of the four non-anchor characters, at all orders. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
variable {K : Type*} [Field K] [CharZero K]

/-- The common pencil transfer and the Lemma 6 product restriction force all four
 non-anchor characters to vanish. This is the complete normalized algebraic collapse;
 its hypotheses are still to be constructed from the geometric VAN assumptions. -/
theorem core_characters_vanish {rho : K} (hr : rho ≠ 0)
    {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : Fin 15 → K) A = 0) (hB0 : eval (0 : Fin 15 → K) B = 0)
    (hAma : ∀ v, A.degreeOf v ≤ 1) (hBma : ∀ v, B.degreeOf v ≤ 1)
    (e : Fin 5 → K) (h01 : e 0 = e 1) (h34 : e 3 = e 4)
    (ht : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ d x, eval (J rho d *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        e d * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)))
    (hd : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (C s * A + C t * B) ≠ 0 →
      sigmaOuter0 (1 + rho) * sigmaOuter3 (1 + rho) ∣
        rename sigma12Slot (homogeneousComponent n (C s * A + C t * B))) :
    e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0 ∧ e 4 = 0 := by
  have h0 : e 0 = 0 := pencil_character012_zero hr hcop hA0 hB0 hAma hBma (1 + rho)
    (fun s t n hm ↦ ht s t n hm 0)
    (fun s t n hm x ↦ by simpa only [← h01] using ht s t n hm 1 x) hd
  have h3 : e 3 = 0 := pencil_character234_zero hr hcop hA0 hB0 hAma hBma (1 + rho)
    (fun s t n hm ↦ ht s t n hm 3)
    (fun s t n hm x ↦ by simpa only [← h34] using ht s t n hm 4 x) hd
  exact ⟨h0, h01.symm.trans h0, h3, h34.symm.trans h3⟩

#print axioms core_characters_vanish
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
