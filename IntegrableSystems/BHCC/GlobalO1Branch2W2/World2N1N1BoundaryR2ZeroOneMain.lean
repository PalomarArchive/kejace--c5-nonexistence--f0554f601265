module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2ZeroOneSig

/-!
# World II, stratum `(1,1)`: `HypN11PiFacetDegAt K 0 1` (lane N11H)

**`hypN11PiFacetDegAt_zero_one`** (kernel-checked): the second-order residual of Theorem 15.5 of
`docs/conjectures/o1-branch2-world2.md` at the boundary pair `(0,1)`. At the generic pole points
of `layeredGradA_R1_shape_of_degHyp` the data `R2Point` hold with `s = singV 1`,
`v₁ = pairV 1 2`, `v₂ = pairV 1 3`; the three slot statements of Lemma 15.7 hold there
(`slot{1,2,3}_zeroOne_tau` if `DA v₁ ≠ 0`, `slot{1,2,3}_zeroOne_sig` if `DA v₁ = 0`); density over
the generic pole family and over the triples, and `crossΞ_zero_of_slots`, give the Π-facet.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2ZeroOneMain

variable {K : Type*} [Field K]

private theorem pair01_cases : ∀ u : Vertex 4, Cube.weight u = 2 → u 0 = false → u 1 = true →
    u = pairV 1 2 ∨ u = pairV 1 3 := by decide

omit [Field K] in
private theorem upd_vec_z (a b c d e : K) :
    update (![a, b, c, d] : Fin 4 → K) 1 e = ![a, e, c, d] ∧
      update (![a, b, c, d] : Fin 4 → K) 2 e = ![a, b, e, d] ∧
      update (![a, b, c, d] : Fin 4 → K) 3 e = ![a, b, c, e] := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp [Function.update])

omit [Field K] in
private theorem const_vec_z (φ : K) : (![φ, φ, φ, φ] : Fin 4 → K) = fun _ ↦ φ := by
  funext i; fin_cases i <;> rfl

/-- **Kernel-checked: `HypN11PiFacetDegAt K 0 1`.** -/
theorem hypN11PiFacetDegAt_zero_one [IsAlgClosed K] [CharZero K] : HypN11PiFacetDegAt K 0 1 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' hdeg
  obtain ⟨v, hv, hv0, hv1, hGv⟩ := hdeg
  obtain ⟨b', c, M, hbv, hb2, hb0, hb1, -, hc, hM, hpt⟩ :=
    layeredGradA_R1_shape_of_degHyp hQ hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' hv hv0 hv1 hGv
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA := hcand.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hcand.consistent
  -- the pair `{v, b'} = {pairV 1 2, pairV 1 3}`
  have hvb : (v = pairV 1 2 ∧ b' = pairV 1 3) ∨ (v = pairV 1 3 ∧ b' = pairV 1 2) := by
    rcases pair01_cases v hv hv0 hv1 with rfl | rfl <;>
      rcases pair01_cases b' hb2 hb0 hb1 with rfl | rfl
    · exact absurd rfl hbv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hbv
  -- the data at a generic pole point
  have hdata : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      R2Point Q x₀ x₁ x₂ x₃ (MvPolynomial.eval ![x₁, x₂, x₃] c) (singV 1) (pairV 1 2) (pairV 1 3) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    obtain ⟨hA0, hB0, hDA, hG, hcx, -, hsh, hsum⟩ := hpt x₀ x₁ x₂ x₃ hg hMx
    refine ⟨hMA, hcross, hA0, hB0, hG, hDA, hcx, ?_, ?_, ?_, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    · rw [hc]
      rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ring
    · intro w h1 h2 h3 h4
      rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsh w h1 h2 h3 h4
      · exact hsh w h1 h2 h4 h3
    · rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsum
      · linear_combination hsum
  have hWx : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt Q x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c' : K,
        eval (update y 2 c') (topB Q x₁ x₂ x₃) * eval y (topA Q x₁ x₂ x₃) =
          eval y (topB Q x₁ x₂ x₃) * eval (update y 2 c') (topA Q x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c' : K,
        eval (update y 3 c') (topB Q x₁ x₂ x₃) * eval y (topA Q x₁ x₂ x₃) =
          eval y (topB Q x₁ x₂ x₃) * eval (update y 3 c') (topA Q x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    have hd := hdata x₀ x₁ x₂ x₃ hg hMx
    by_cases hβ : layeredGradA Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
    · exact ⟨slot1_zeroOne_sig hd hβ, slot2_zeroOne_sig hd hβ, slot3_zeroOne_sig hd hβ⟩
    · exact ⟨slot1_zeroOne_tau hd hβ, slot2_zeroOne_tau hd hβ, slot3_zeroOne_tau hd hβ⟩
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  have S1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_all_of_genericPole 1 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S2 (y : Fin 4 → K) (hy : y 0 = y 1) (c' p q r : K) :=
    cross_all_of_genericPole M (update y 2 c') y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c') hgz hMz p q r
  have S3 (y : Fin 4 → K) (hy : y 0 = y 1) (c' p q r : K) :=
    cross_all_of_genericPole M (update y 3 c') y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hWx x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c') hgz hMz p q r
  intro b x₁ x₂ u u' h0
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_slots (A := topA Q b x₁ x₂) (B := topB Q b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 1) (isMultiAffine_topB hMA _ _ _ 1) (φ := φ)
    (by rw [const_vec_z]; exact hA)
    (fun τ c' a b' ↦ by
      have h := S1 b x₁ x₂ ![τ, τ, a, b'] c'
      rw [(upd_vec_z τ τ a b' c').1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S3 ![τ, τ, a, φ] rfl b' b x₁ x₂
      rw [(upd_vec_z τ τ a φ b').2.2] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a ↦ by
      have h := S2 ![τ, τ, φ, φ] rfl a b x₁ x₂
      rw [(upd_vec_z τ τ φ φ a).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h0
  unfold crossΞ at key
  exact sub_eq_zero.mp key

end R2ZeroOneMain

end IntegrableSystems.BHCC.GlobalO1Branch2W2
