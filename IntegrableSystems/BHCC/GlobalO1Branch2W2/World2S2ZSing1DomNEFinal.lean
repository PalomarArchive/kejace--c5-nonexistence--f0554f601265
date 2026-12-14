/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1DomNEThm41
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1DomNECerts
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1HZero
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFinalGeo

/-!
# Complete `Dom ≠ ∅` Closure for `O1SingCell1` (`World2S2ZSing1DomNEFinal`)

Assembles the 6-case decision tree closing 100% of `Dom ≠ ∅` for `O1SingCell1` (`Sing {1}`)
and lifts pointwise vanishing on `NondegOnW3 Q {1}` to the four exact `Dom = ∅` strata
(`Sing1DomEmptyCore`, `Sing1DomEmptyW02`, `Sing1DomEmptyW01`, `Sing1DomEmptyCancel`) of
`World2S2ZSing1HZero.lean`.

Main exported theorem:
```lean
theorem sing1_domEmpty_of_sing1 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1})
    (hcert : ∀ x : Fin 4 → K, NondegOnW3 Q {1} x →
      CertOne1Locus (normC Q x) (normA Q x) (normG Q x)) :
    Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q ∨ Sing1DomEmptyW01 Q ∨ Sing1DomEmptyCancel Q
```
-/

@[expose] public section

set_option maxHeartbeats 2400000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

open MvPolynomial Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

variable {K : Type*} [Field K]

private theorem normG_eq_zero_of_cleared {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    {q : Fin 4} (hq0 : clearedGradX Q (lagW3 q) = 0) :
    normG Q x q = 0 := by
  have hev := eval_clearedGradX Q (lagW3 q) x hαx
  rw [hq0, map_zero] at hev
  have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
  simp [normG, hp0]

private theorem normG_ne_zero_of_eval_cleared {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {q : Fin 4} (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) :
    normG Q x q ≠ 0 := by
  rw [eval_clearedGradX Q (lagW3 q) x hαx] at hq
  exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx

private theorem allDegA_ne_zero_of_alpha {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegA P ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA P) = rename Fin.succ (allDegAlpha P) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
    (h1.symm.trans (map_zero _).symm))

private theorem poly_eq_zero_of_vanish_on_nondegW3 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0)
    {T : Finset (Fin 4)} (hT : ∀ q ∈ T, clearedGradX Q (lagW3 q) ≠ 0)
    {F : MvPolynomial (Fin 4) K}
    (hvan : ∀ x : Fin 4 → K, NondegOnW3 Q T x → eval x F = 0) :
    F = 0 := by
  have hα4_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_of_alpha hα
  have hprod_ne : (∏ q ∈ T, clearedGradX Q (lagW3 q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha Q) * allDegA Q * ∏ q ∈ T, clearedGradX Q (lagW3 q)
  have hP_ne : P_nz ≠ 0 := mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hprod_ne
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hP_ne fun x hx ↦ ?_
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, map_prod, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hprodx⟩ := hx
  exact hvan x ⟨hαx, hAx, fun q hq ↦ Finset.prod_ne_zero_iff.mp hprodx q hq⟩

/-- **Pointwise 6-case `Dom ≠ ∅` exclusion on `Sing {1}`**: at every nondegenerate point
`x ∈ NondegOnW3 Q {1}`, `CertOne1Locus` forces `c = 0`, `a₀ = a₁ = a₂ = a₃ = 0`, and
`a₄ * a₅ * (a₄ + a₅) = 0`. -/
theorem sing1_domEmpty_pointwise [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1})
    {x : Fin 4 → K} (hnd : NondegOnW3 Q {1} x)
    (hcert : CertOne1Locus (normC Q x) (normA Q x) (normG Q x)) :
    (∀ p : Fin 4, normC Q x p = 0) ∧
    (normA Q x 0 = 0 ∧ normA Q x 1 = 0 ∧ normA Q x 2 = 0 ∧ normA Q x 3 = 0) ∧
    normA Q x 4 * normA Q x 5 * (normA Q x 4 + normA Q x 5) = 0 := by
  have hα := hnd.1
  have hA := hnd.2.1
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  have hI := hCQ.irreducible
  have hg0 : normG Q x 0 = 0 := normG_eq_zero_of_cleared hα (by
    by_contra hne; exact (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))) ((hT 0).mp hne))
  have hg2 : normG Q x 2 = 0 := normG_eq_zero_of_cleared hα (by
    by_contra hne; exact (by decide : (2 : Fin 4) ∉ ({1} : Finset (Fin 4))) ((hT 2).mp hne))
  have hg3 : normG Q x 3 = 0 := normG_eq_zero_of_cleared hα (by
    by_contra hne; exact (by decide : (3 : Fin 4) ∉ ({1} : Finset (Fin 4))) ((hT 3).mp hne))
  have hg1 : normG Q x 1 ≠ 0 := normG_ne_zero_of_eval_cleared hα hA (hnd.2.2 1 (by decide))
  set g1 := normG Q x 1
  set ν := cagVec (normC Q x) (normA Q x) (normG Q x)
  have hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hα hA)
  set c0 := normC Q x 0 / g1
  set c1 := normC Q x 1 / g1
  set c2 := normC Q x 2 / g1
  set c3 := normC Q x 3 / g1
  set a0 := normA Q x 0 / g1
  set a1 := normA Q x 1 / g1
  set a2 := normA Q x 2 / g1
  set a3 := normA Q x 3 / g1
  set a4 := normA Q x 4 / g1
  set a5 := normA Q x 5 / g1
  have hν_eq : normNu g1 ν = sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 :=
    normNu_cagVec_sing1 hg0 hg1 hg2 hg3
  have hcsum_raw : normC Q x 0 + normC Q x 1 + normC Q x 2 + normC Q x 3 = 0 :=
    sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hα
  have hcsum : c0 + c1 + c2 + c3 = 0 := by
    change normC Q x 0 / g1 + normC Q x 1 / g1 + normC Q x 2 / g1 + normC Q x 3 / g1 = 0
    rw [← add_div, ← add_div, ← add_div, hcsum_raw, zero_div]
  have hc0_eq : c0 = -c1 - c2 - c3 := by linear_combination hcsum
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]; exact one_ne_zero
  obtain ⟨N, D, G, -, -, hfacA, hfacB⟩ :=
    cleared_reduced hMA hCQ.consistent (hatA_ne_zero hMA hI ht 0)
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (G i)
  -- Unconditional `LINK(34)` (`γ 3 = γ 4`) on every `Sing {1}` point
  have h34 : γ 3 = γ 4 :=
    gamma_link hfacA hfacB x 3 ⟨2, Or.inl (delta34_hatA2_ne_zero h hα hA hg1)⟩
  -- Helper: `S03Onto (sing1Nu ...)` gives `γ d ≠ 0`
  have hunit (d : Fin 5) (honto : S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) d) : γ d ≠ 0 :=
    anchor_unit_of_onto_ul h hα hA hG hfacA hfacB
      (s03Onto_of_lagRowSc hg1 (hν_eq.symm ▸ honto))
  -- Helper: L3 link `23` on helper face `1` whenever `c3 ≠ 0 ∨ c1 + c2 ≠ 0 ∨ a0 + a1 ≠ 0 ∨ a2 ≠ 0`
  have hL3_23 (hne : c3 ≠ 0 ∨ c1 + c2 ≠ 0 ∨ a0 + a1 ≠ 0 ∨ a2 ≠ 0) : γ 2 = γ 3 := by
    have hex : ∃ lift : (Fin 11 → K) → Fin 26 → K,
        (∀ w, DeltaDirection 2 (lift w)) ∧
        (∀ w r, (tauMat (fun _ ↦ normNu g1 ν) 1 *ᵥ lift w) (sigmaRows (localSwap 2 1) r) = w r) := by
      rw [hν_eq]
      rcases hne with hc3 | hc12 | ha01 | ha2
      · exact l3_case1_23_d1_c3 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 hc3
      · exact l3_case1_23_d1_c12 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 hc12
      · exact l3_case1_23_d1_a01 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 ha01
      · exact l3_case1_23_d1_a2 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 ha2
    obtain ⟨lift, hld, hli⟩ := hex
    exact gamma_link hfacA hfacB x 2
      ⟨1, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 2 1 (by decide) (by decide)
        (fun η ↦ hG η 1) lift hld hli)⟩
  -- Helper: Case 1A Theorem R kill whenever `(c1 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) ∧ γ 2 ≠ 0 ∧ γ 3 ≠ 0`
  have hcase1A (hne : c1 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) (hγ2 : γ 2 ≠ 0) (hγ3 : γ 3 ≠ 0) : False := by
    have honto1 : S03Onto (normNu g1 ν) 1 := by
      rw [hν_eq]
      exact onto_face1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 (by
        rcases hne with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
    have hγ1 : γ 1 ≠ 0 := anchor_unit_of_onto_ul h hα hA hG hfacA hfacB (s03Onto_of_lagRowSc hg1 honto1)
    have hγ4 : γ 4 ≠ 0 := h34 ▸ hγ3
    have hSrc : ∀ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
      intro j hj; fin_cases j <;> simp at hj
      · exact hγ1
      · exact hγ2
      · exact hγ3
      · exact hγ4
    refine sing1_reg_false_of_dualSpan_scaled h hα hA hg1 hG hfacA hfacB
      1 {1, 2, 3, 4} (by decide) honto1 hSrc e11Vec fun W hW U hU ↦ ?_
    rw [hν_eq, hc0_eq] at hW
    by_cases hc1 : c1 ≠ 0
    · exact case1A_dualSpan_c1 c1 c2 c3 a0 a1 a2 a3 a4 a5 hc1 W hW U hU
    · push Not at hc1
      rw [hc1, neg_zero, zero_sub] at hW
      by_cases ha1 : a1 ≠ 0
      · exact case1A_dualSpan_a1 c2 c3 a0 a1 a2 a3 a4 a5 ha1 W (by simpa [sub_eq_add_neg] using hW) U hU
      · push Not at ha1
        have ha2 : a2 ≠ 0 := by rcases hne with h1 | h2 | h3 <;> [exact (h1 hc1).elim; exact (h2 ha1).elim; exact h3]
        rw [ha1] at hW
        exact case1A_dualSpan_a2 c2 c3 a0 a2 a3 a4 a5 ha2 W (by simpa [sub_eq_add_neg] using hW) U hU
  -- Helper: `thm41` links in normalized variables
  have hT41_01 (hne : c2 ≠ 0 ∨ c3 ≠ 0 ∨ a0 ≠ 0) : γ 0 = γ 1 :=
    gamma_link hfacA hfacB x 0 ⟨0, thm41_link01 h hα hA (by
      rcases hne with h1 | h2 | h3
      · exact Or.inl (fun hz ↦ h1 (by simp [c2, hz]))
      · exact Or.inr (Or.inl (fun hz ↦ h2 (by simp [c3, hz])))
      · exact Or.inr (Or.inr (fun hz ↦ h3 (by simp [a0, hz]))))⟩
  have hT41_12 (hne : c3 ≠ 0 ∨ a3 ≠ 0) : γ 1 = γ 2 :=
    gamma_link hfacA hfacB x 1 ⟨1, thm41_link12 h hα hA (by
      rcases hne with h1 | h2
      · exact Or.inl (fun hz ↦ h1 (by simp [c3, hz]))
      · exact Or.inr (fun hz ↦ h2 (by simp [a3, hz])))⟩
  have hT41_23 (ha3 : a3 ≠ 0) : γ 2 = γ 3 :=
    gamma_link hfacA hfacB x 2 ⟨2, thm41_link23 h hα hA (fun hz ↦ ha3 (by simp [a3, hz]))⟩
  -- Helper: L3 link `12` on helper face `0` when `a1 = 0 ∧ a0 ≠ 0`
  have hL3_12 (ha1 : a1 = 0) (ha0 : a0 ≠ 0) : γ 1 = γ 2 := by
    obtain ⟨lift, hld, hli⟩ := l3_case1_12_d0 c0 c1 c2 c3 a0 a2 a3 a4 a5 ha0
    have hli' : ∀ w r, (tauMat (fun _ ↦ normNu g1 ν) 0 *ᵥ lift w)
        (sigmaRows (localSwap 1 0) r) = w r := by
      rw [hν_eq, ha1]; exact hli
    exact gamma_link hfacA hfacB x 1
      ⟨0, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 1 0 (by decide) (by decide)
        (fun η ↦ hG η 0) lift hld hli')⟩
  -- Helper: L1 link `12` on face `1` when `c1 = c3 = a0 = a1 = a3 = 0 ∧ c2 ≠ 0`
  have hL1_12 (hc1 : c1 = 0) (hc3 : c3 = 0) (ha0 : a0 = 0) (ha1 : a1 = 0) (ha3 : a3 = 0)
      (hc2 : c2 ≠ 0) : γ 1 = γ 2 := by
    have hc0' : c0 = -c2 := by linear_combination hcsum - hc1 - hc3
    obtain ⟨lift, hld, hli⟩ := l1_case1_12_d1 c2 a2 a4 a5 hc2
    have hli' : ∀ w i, (tauMat (fun _ ↦ normNu g1 ν) 1 *ᵥ lift w)
        ((8 : Fin 15).succAbove i) = w i := by
      rw [hν_eq, hc0', hc1, hc3, ha0, ha1, ha3]; exact hli
    exact gamma_link hfacA hfacB x 1
      ⟨1, sing1_link12_of_rank14_scaled h hα hA hg1 hG 1 8 lift hld hli'⟩
  -- =========================================================================
  -- CASE 1: `c1 ≠ 0`
  -- =========================================================================
  by_cases hc1 : c1 ≠ 0
  · exfalso
    have honto1 : S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 :=
      onto_face1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 (Or.inl hc1)
    have hγ1 : γ 1 ≠ 0 := hunit 1 honto1
    by_cases hγ2 : γ 2 = 0
    · -- `G 2 = 0` ⇒ `LINK(12)` fails and Face 2 is not onto
      have hne12 : γ 1 ≠ γ 2 := by rw [hγ2]; exact hγ1
      have hc3 : c3 = 0 := by by_contra h0; exact hne12 (hT41_12 (Or.inl h0))
      have ha3 : a3 = 0 := by by_contra h0; exact hne12 (hT41_12 (Or.inr h0))
      have hc0 : c0 = 0 := by
        by_contra hc0ne
        have hnc0 : normC Q x 0 ≠ 0 := fun hz ↦ hc0ne (by simp [c0, hz])
        have hnc1 : normC Q x 1 ≠ 0 := fun hz ↦ hc1 (by simp [c1, hz])
        have hmin : normC Q x 1 * normG Q x 1 - normC Q x 0 * normG Q x 0 ≠ 0 := by
          rw [hg0, mul_zero, sub_zero]; exact mul_ne_zero hnc1 hg1
        exact hne12 (gamma_link hfacA hfacB x 1 ⟨1, n12_link12_nonzero h hα hA hnc0 hnc1 hg1 hmin⟩)
      have hc2_eq : c2 = -c1 := by linear_combination hcsum - hc0 - hc3
      have hc2 : c2 ≠ 0 := by rw [hc2_eq]; exact neg_ne_zero.mpr hc1
      have ha1 : a1 = 0 := by
        by_contra h0; exact hunit 2 (onto_face2_of_a1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 h0) hγ2
      have ha0 : a0 = 0 := by by_contra h0; exact hne12 (hL3_12 ha1 h0)
      have hγ0 : γ 0 ≠ 0 := by rw [hT41_01 (Or.inl hc2)]; exact hγ1
      have hSrc01 : ∀ j ∈ ({0, 1} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
        intro j hj; fin_cases j <;> simp at hj
        · exact hγ0
        · exact hγ1
      have hν_sub : normNu g1 ν = sing1Nu 0 c1 (-c1) 0 0 0 a2 0 a4 a5 := by
        rw [hν_eq, hc0, hc2_eq, hc3, ha0, ha1, ha3]
      by_cases ha2 : a2 = 0
      · have hν_c01 : normNu g1 ν = sing1Nu 0 c1 (-c1) 0 0 0 0 0 a4 a5 := by rw [hν_sub, ha2]
        by_cases hγ3 : γ 3 = 0
        · -- Detail C-01: `CLOSED-MA` inside `W(1, {0,1})` with `b₁ = 2, b₂ = 3`
          refine sing1_false_of_van_ma_scaled h hα hA hg1 hG hfacA 1 {0, 1}
            (hν_eq.symm ▸ honto1) hγ1 hSrc01
            hγ2 hγ3 (detailB01Basis a4 a5)
            (fun W hW U hU ↦ detailB01_dualSpan_c1 c1 0 a4 a5 hc1 W (hν_c01 ▸ hW) U hU)
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1]
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1]
            (fun y hy ↦ by rw [hν_c01]; exact detailC01_ma_j2 c1 a4 a5 hc1 y hy)
            (fun y hy ↦ by rw [hν_c01]; exact detailC01_ma_j3 c1 a4 a5 hc1 y hy)
            13 8 (by simp) (by simp) (by norm_num)
        · -- `G 3 ≠ 0` ⇒ `U = {0, 1, 3, 4}` ⇒ Theorem R via `case1_0134_dualSpan`
          have hγ4 : γ 4 ≠ 0 := h34 ▸ hγ3
          have hSrc0134 : ∀ j ∈ ({0, 1, 3, 4} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
            intro j hj; fin_cases j <;> simp at hj
            · exact hγ0
            · exact hγ1
            · exact hγ3
            · exact hγ4
          exact sing1_reg_false_of_dualSpan_scaled h hα hA hg1 hG hfacA hfacB
            1 {0, 1, 3, 4} (by decide) (hν_eq.symm ▸ honto1)
            hSrc0134 (e11Span0134 a4 a5)
            (fun W hW U hU ↦ case1_0134_dualSpan c1 a4 a5 hc1 W (hν_c01 ▸ hW) U hU)
      · -- `a2 ≠ 0` ⇒ `G 3 = G 2 = 0` ⇒ Detail B-01 VAN-surj on `b = 3`
        have hγ3 : γ 3 = 0 := by rw [← hL3_23 (Or.inr (Or.inr (Or.inr ha2))), hγ2]
        exact sing1_false_of_van_surj_scaled h hα hA hg1 hG hfacA 1 {0, 1}
          (hν_eq.symm ▸ honto1) hγ1 hSrc01
          hγ3 (detailB01Basis a4 a5)
          (fun W hW U hU ↦ detailB01_dualSpan_c1 c1 a2 a4 a5 hc1 W (hν_sub ▸ hW) U hU)
          (fun y ↦ by rw [hν_sub]; exact detailB01_surj_a2 c1 a2 a4 a5 ha2 y)
    · -- `G 2 ≠ 0`
      by_cases hγ3 : γ 3 = 0
      · -- `LINK(23)` fails ⇒ Detail A (`c1 ≠ 0`) VAN-surj on `b = 3`
        have hne23 : γ 2 ≠ γ 3 := by rw [hγ3]; exact hγ2
        have hc3 : c3 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inl h0))
        have hc12 : c1 + c2 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inl h0)))
        have ha01 : a0 + a1 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inr (Or.inl h0))))
        have ha2 : a2 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inr (Or.inr h0))))
        have ha3 : a3 = 0 := by by_contra h0; exact hne23 (hT41_23 h0)
        have hc0 : c0 = 0 := by linear_combination hcsum - hc12 - hc3
        have hc2_eq : c2 = -c1 := by linear_combination hc12
        have ha0_eq : a0 = -a1 := by linear_combination ha01
        have hν_dA : normNu g1 ν = sing1Nu 0 c1 (-c1) 0 (-a1) a1 0 0 a4 a5 := by
          rw [hν_eq, hc0, hc2_eq, hc3, ha0_eq, ha2, ha3]
        have hSrc12 : ∀ j ∈ ({1, 2} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
          intro j hj; fin_cases j <;> simp at hj
          · exact hγ1
          · exact hγ2
        exact sing1_false_of_van_surj_scaled h hα hA hg1 hG hfacA 1 {1, 2}
          (hν_eq.symm ▸ honto1) hγ1 hSrc12
          hγ3 (detailABasis c1 a1 a5)
          (fun W hW U hU ↦ detailA_dualSpan_c1 c1 a1 a4 a5 hc1 W (hν_dA ▸ hW) U hU)
          (fun y ↦ by rw [hν_dA]; exact detailA_surj_c1 c1 a1 a4 a5 hc1 y)
      · exact hcase1A (Or.inl hc1) hγ2 hγ3
  push Not at hc1
  -- =========================================================================
  -- CASE 2: `c1 = 0 ∧ a1 ≠ 0`
  -- =========================================================================
  by_cases ha1 : a1 ≠ 0
  · exfalso
    have honto1 : S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 :=
      onto_face1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha1)))))
    have hγ1 : γ 1 ≠ 0 := hunit 1 honto1
    have hγ2 : γ 2 ≠ 0 := hunit 2 (onto_face2_of_a1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 ha1)
    by_cases hγ3 : γ 3 = 0
    · have hne23 : γ 2 ≠ γ 3 := by rw [hγ3]; exact hγ2
      have hc3 : c3 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inl h0))
      have hc2 : c2 = 0 := by
        by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inl (by rw [hc1, zero_add]; exact h0))))
      have hc0 : c0 = 0 := by linear_combination hcsum - hc1 - hc2 - hc3
      have ha01 : a0 + a1 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inr (Or.inl h0))))
      have ha0_eq : a0 = -a1 := by linear_combination ha01
      have ha2 : a2 = 0 := by by_contra h0; exact hne23 (hL3_23 (Or.inr (Or.inr (Or.inr h0))))
      have ha3 : a3 = 0 := by by_contra h0; exact hne23 (hT41_23 h0)
      have hν_dA : normNu g1 ν = sing1Nu 0 0 0 0 (-a1) a1 0 0 a4 a5 := by
        rw [hν_eq, hc0, hc1, hc2, hc3, ha0_eq, ha2, ha3]
      have hSrc12 : ∀ j ∈ ({1, 2} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
        intro j hj; fin_cases j <;> simp at hj
        · exact hγ1
        · exact hγ2
      exact sing1_false_of_van_surj_scaled h hα hA hg1 hG hfacA 1 {1, 2}
        (hν_eq.symm ▸ honto1) hγ1 hSrc12
        hγ3 (detailABasis 0 a1 a5)
        (fun W hW U hU ↦ detailA_dualSpan_a1 a1 a4 a5 ha1 W (hν_dA ▸ hW) U hU)
        (fun y ↦ by rw [hν_dA]; exact detailA_surj_a1 a1 a4 a5 ha1 y)
    · exact hcase1A (Or.inr (Or.inl ha1)) hγ2 hγ3
  push Not at ha1
  -- =========================================================================
  -- CASE 3: `c1 = 0 ∧ a1 = 0 ∧ a2 ≠ 0`
  -- =========================================================================
  by_cases ha2 : a2 ≠ 0
  · exfalso
    have honto1 : S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 :=
      onto_face1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha2)))))
    have hγ1 : γ 1 ≠ 0 := hunit 1 honto1
    have h23 : γ 2 = γ 3 := hL3_23 (Or.inr (Or.inr (Or.inr ha2)))
    by_cases hγ2 : γ 2 = 0
    · have hγ3 : γ 3 = 0 := by rw [← h23, hγ2]
      have hγ4 : γ 4 = 0 := by rw [← h34, hγ3]
      have hne12 : γ 1 ≠ γ 2 := by rw [hγ2]; exact hγ1
      have hc3 : c3 = 0 := by by_contra h0; exact hne12 (hT41_12 (Or.inl h0))
      have ha3 : a3 = 0 := by by_contra h0; exact hne12 (hT41_12 (Or.inr h0))
      have ha0 : a0 = 0 := by by_contra h0; exact hne12 (hL3_12 ha1 h0)
      have hc2 : c2 = 0 := by by_contra h0; exact hne12 (hL1_12 hc1 hc3 ha0 ha1 ha3 h0)
      have hc0 : c0 = 0 := by linear_combination hcsum - hc1 - hc2 - hc3
      have hν_dB : normNu g1 ν = sing1Nu 0 0 0 0 0 0 a2 0 a4 a5 := by
        rw [hν_eq, hc0, hc1, hc2, hc3, ha0, ha1, ha3]
      by_cases hγ0 : γ 0 = 0
      · -- Detail B: `CertOne1Locus` pins `(a4, a5) ∈ {(0, 0), (-a2, 0), (-a2, a2)}`
        have hna2 : normA Q x 2 ≠ 0 := fun hz ↦ ha2 (by simp [a2, hz])
        have hpts := detailB_points_of_certOne1 hna2 hg1 hcert
        have hclos15 : ∀ W : Set (Fin 15 → K), DualClosed 1 (∅ : Finset (Fin 5)) (normNu g1 ν) W →
            ∀ U ∈ W, ∃ c : Fin 15 → K, U = ∑ i : Fin 15, c i • (Pi.single i (1 : K) : Fin 15 → K) := by
          intro W _ U _
          refine ⟨U, ?_⟩
          funext r
          simp [Finset.sum_apply, Pi.single_apply]
        rcases hpts with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
        · have ha4 : a4 = 0 := by simp [a4, h4]
          have ha5 : a5 = 0 := by simp [a5, h5]
          have hν_pt : normNu g1 ν = sing1Nu 0 0 0 0 0 0 a2 0 0 0 := by rw [hν_dB, ha4, ha5]
          exact sing1_false_of_van_ma_scaled h hα hA hg1 hG hfacA 1 ∅
            (hν_eq.symm ▸ honto1) hγ1 (fun j hj ↦ by simp at hj)
            hγ0 hγ4 (fun i : Fin 15 ↦ Pi.single i (1 : K)) hclos15
            ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1]
            ![0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 1, 0, 0]
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j0 a2 0 0 ha2 y hy)
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j4_00 a2 ha2 y hy)
            6 7 (by simp) (by simp) (by norm_num)
        · have ha4 : a4 = -a2 := by simp [a4, a2, h4, neg_div]
          have ha5 : a5 = 0 := by simp [a5, h5]
          have hν_pt : normNu g1 ν = sing1Nu 0 0 0 0 0 0 a2 0 (-a2) 0 := by rw [hν_dB, ha4, ha5]
          exact sing1_false_of_van_ma_scaled h hα hA hg1 hG hfacA 1 ∅
            (hν_eq.symm ▸ honto1) hγ1 (fun j hj ↦ by simp at hj)
            hγ0 hγ4 (fun i : Fin 15 ↦ Pi.single i (1 : K)) hclos15
            ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1]
            ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 1, 0]
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j0 a2 (-a2) 0 ha2 y hy)
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j4_m0 a2 ha2 y hy)
            6 7 (by simp) (by simp) (by norm_num)
        · have ha4 : a4 = -a2 := by simp [a4, a2, h4, neg_div]
          have ha5 : a5 = a2 := by simp [a5, a2, h5]
          have hν_pt : normNu g1 ν = sing1Nu 0 0 0 0 0 0 a2 0 (-a2) a2 := by rw [hν_dB, ha4, ha5]
          exact sing1_false_of_van_ma_scaled h hα hA hg1 hG hfacA 1 ∅
            (hν_eq.symm ▸ honto1) hγ1 (fun j hj ↦ by simp at hj)
            hγ0 hγ4 (fun i : Fin 15 ↦ Pi.single i (1 : K)) hclos15
            ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1]
            ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, -1, 1]
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j0 a2 (-a2) a2 ha2 y hy)
            (fun y hy ↦ by rw [hν_pt]; exact detailB_ma_j4_mp a2 ha2 y hy)
            6 7 (by simp) (by simp) (by norm_num)
      · -- `G 0 ≠ 0` ⇒ Detail B-01 (`c1 = 0, a2 ≠ 0`) VAN-surj on `b = 3`
        have hSrc01 : ∀ j ∈ ({0, 1} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
          intro j hj; fin_cases j <;> simp at hj
          · exact hγ0
          · exact hγ1
        exact sing1_false_of_van_surj_scaled h hα hA hg1 hG hfacA 1 {0, 1}
          (hν_eq.symm ▸ honto1) hγ1 hSrc01
          hγ3 (detailB01Basis a4 a5)
          (fun W hW U hU ↦ detailB01_dualSpan_a2 a2 a4 a5 ha2 W (hν_dB ▸ hW) U hU)
          (fun y ↦ by rw [hν_dB]; simpa only [neg_zero] using detailB01_surj_a2 0 a2 a4 a5 ha2 y)
    · exact hcase1A (Or.inr (Or.inr ha2)) hγ2 (h23 ▸ hγ2)
  push Not at ha2
  -- =========================================================================
  -- CASE 4: `c1 = a1 = a2 = 0 ∧ (a0 ≠ 0 ∨ c3 ≠ 0 ∨ c2 ≠ 0)`
  -- =========================================================================
  by_cases hcase4 : a0 ≠ 0 ∨ c3 ≠ 0 ∨ c2 ≠ 0
  · exfalso
    have honto1 : S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 :=
      onto_face1 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 (by
        rcases hcase4 with ha0 | hc3 | hc2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha0)))
        · exact Or.inr (Or.inr (Or.inl hc3))
        · exact Or.inr (Or.inl hc2))
    have hγ1 : γ 1 ≠ 0 := hunit 1 honto1
    have h01 : γ 0 = γ 1 := hT41_01 (by
      rcases hcase4 with ha0 | hc3 | hc2
      · exact Or.inr (Or.inr ha0)
      · exact Or.inr (Or.inl hc3)
      · exact Or.inl hc2)
    have h23 : γ 2 = γ 3 := hL3_23 (by
      rcases hcase4 with ha0 | hc3 | hc2
      · exact Or.inr (Or.inr (Or.inl (by rw [ha1, add_zero]; exact ha0)))
      · exact Or.inl hc3
      · exact Or.inr (Or.inl (by rw [hc1, zero_add]; exact hc2)))
    have h12 : γ 1 = γ 2 := by
      by_cases ha0 : a0 ≠ 0
      · exact hL3_12 ha1 ha0
      · push Not at ha0
        by_cases hc3 : c3 ≠ 0
        · exact hT41_12 (Or.inl hc3)
        · push Not at hc3
          have hc2 : c2 ≠ 0 := by rcases hcase4 with h1 | h2 | h3 <;> [exact (h1 ha0).elim; exact (h2 hc3).elim; exact h3]
          by_cases ha3 : a3 ≠ 0
          · exact hT41_12 (Or.inr ha3)
          · push Not at ha3
            exact hL1_12 hc1 hc3 ha0 ha1 ha3 hc2
    have hSrc : ∀ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
      intro j _; fin_cases j
      · change γ 0 ≠ 0; rw [h01]; exact hγ1
      · exact hγ1
      · change γ 2 ≠ 0; rw [← h12]; exact hγ1
      · change γ 3 ≠ 0; rw [← h23, ← h12]; exact hγ1
      · change γ 4 ≠ 0; rw [← h34, ← h23, ← h12]; exact hγ1
    refine sing1_reg_false_of_dualSpan_scaled h hα hA hg1 hG hfacA hfacB
      1 {0, 1, 2, 3, 4} (by decide) (hν_eq.symm ▸ honto1) hSrc (e12MinusA5 a5) fun W hW U hU ↦ ?_
    have hc0' : c0 = -c2 - c3 := by linear_combination hcsum - hc1
    rw [hν_eq, hc0', hc1, ha1, ha2] at hW
    by_cases ha0 : a0 ≠ 0
    · exact case1B_dualSpan_a0 c2 c3 a0 a3 a4 a5 ha0 W hW U hU
    · push Not at ha0
      rw [ha0] at hW
      by_cases hc3 : c3 ≠ 0
      · exact case1B_dualSpan_c3 c2 c3 a3 a4 a5 hc3 W hW U hU
      · push Not at hc3
        have hc2 : c2 ≠ 0 := by rcases hcase4 with h1 | h2 | h3 <;> [exact (h1 ha0).elim; exact (h2 hc3).elim; exact h3]
        rw [hc3, sub_zero] at hW
        exact case1B_dualSpan_c2 c2 a3 a4 a5 hc2 W hW U hU
  push Not at hcase4
  obtain ⟨ha0, hc3, hc2⟩ := hcase4
  have hc0 : c0 = 0 := by linear_combination hcsum - hc1 - hc2 - hc3
  -- =========================================================================
  -- CASE 5: `c = a0 = a1 = a2 = 0 ∧ a3 ≠ 0`
  -- =========================================================================
  by_cases ha3 : a3 ≠ 0
  · exfalso
    have hν_c5 : normNu g1 ν = sing1Nu 0 0 0 0 0 0 0 a3 a4 a5 := by
      rw [hν_eq, hc0, hc1, hc2, hc3, ha0, ha1, ha2]
    have honto2 : S03Onto (normNu g1 ν) 2 := hν_c5.symm ▸ onto_face2_of_a3 a3 a4 a5 ha3
    have hγ2 : γ 2 ≠ 0 := anchor_unit_of_onto_ul h hα hA hG hfacA hfacB (s03Onto_of_lagRowSc hg1 honto2)
    have h01 : γ 0 = γ 1 := by
      obtain ⟨lift, hld, hli⟩ := l3_case5_01_d2 a3 a4 a5 ha3
      exact gamma_link hfacA hfacB x 0
        ⟨2, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 0 2 (by decide) (by decide)
          (fun η ↦ hG η 2) lift hld (hν_c5.symm ▸ hli))⟩
    have h12 : γ 1 = γ 2 := hT41_12 (Or.inr ha3)
    have h23 : γ 2 = γ 3 := hT41_23 ha3
    have hSrc : ∀ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
      intro j _; fin_cases j
      · change γ 0 ≠ 0; rw [h01, h12]; exact hγ2
      · change γ 1 ≠ 0; rw [h12]; exact hγ2
      · exact hγ2
      · change γ 3 ≠ 0; rw [← h23]; exact hγ2
      · change γ 4 ≠ 0; rw [← h34, ← h23]; exact hγ2
    exact sing1_reg_false_of_dualSpan_scaled h hα hA hg1 hG hfacA hfacB
      2 {0, 1, 2, 3, 4} (by decide) honto2 hSrc (e12MinusA5 a5)
      (fun W hW U hU ↦ case5_dualSpan a3 a4 a5 ha3 W (hν_c5 ▸ hW) U hU)
  push Not at ha3
  -- =========================================================================
  -- CASE 6: `c = a0 = a1 = a2 = a3 = 0 ∧ a4 * a5 * (a4 + a5) ≠ 0`
  -- =========================================================================
  by_cases ha45 : a4 ≠ 0 ∧ a5 ≠ 0 ∧ a4 + a5 ≠ 0
  · exfalso
    obtain ⟨ha4, ha5, ha45'⟩ := ha45
    have hν_c6 : normNu g1 ν = sing1Nu 0 0 0 0 0 0 0 0 a4 a5 := by
      rw [hν_eq, hc0, hc1, hc2, hc3, ha0, ha1, ha2, ha3]
    have honto4 : S03Onto (normNu g1 ν) 4 := hν_c6.symm ▸ onto_face4_of_a45 a4 a5 ha4 ha5 ha45'
    have hγ4 : γ 4 ≠ 0 := anchor_unit_of_onto_ul h hα hA hG hfacA hfacB (s03Onto_of_lagRowSc hg1 honto4)
    have h01 : γ 0 = γ 1 := by
      obtain ⟨lift, hld, hli⟩ := l3_case6_01_d4 a4 a5 ha4 ha5 ha45'
      exact gamma_link hfacA hfacB x 0
        ⟨4, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 0 4 (by decide) (by decide)
          (fun η ↦ hG η 4) lift hld (hν_c6.symm ▸ hli))⟩
    have h12 : γ 1 = γ 2 := by
      obtain ⟨lift, hld, hli⟩ := l3_case6_12_d4 a4 a5 ha4 ha5 ha45'
      exact gamma_link hfacA hfacB x 1
        ⟨4, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 1 4 (by decide) (by decide)
          (fun η ↦ hG η 4) lift hld (hν_c6.symm ▸ hli))⟩
    have h23 : γ 2 = γ 3 := by
      obtain ⟨lift, hld, hli⟩ := l3_case6_23_d4 a4 a5 ha4 ha5 ha45'
      exact gamma_link hfacA hfacB x 2
        ⟨4, Or.inl (sing1_link_of_l3_scaled hMA h.hΔ hα hA hg1 2 4 (by decide) (by decide)
          (fun η ↦ hG η 4) lift hld (hν_c6.symm ▸ hli))⟩
    have hSrc : ∀ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), eval (baseInit x) (G j) ≠ 0 := by
      intro j _; fin_cases j
      · change γ 0 ≠ 0; rw [h01, h12, h23, h34]; exact hγ4
      · change γ 1 ≠ 0; rw [h12, h23, h34]; exact hγ4
      · change γ 2 ≠ 0; rw [h23, h34]; exact hγ4
      · change γ 3 ≠ 0; rw [h34]; exact hγ4
      · exact hγ4
    exact sing1_reg_false_of_dualSpan_scaled h hα hA hg1 hG hfacA hfacB
      4 {0, 1, 2, 3, 4} (by decide) honto4 hSrc 0
      (fun W hW U hU ↦ case6_dualSpan a4 a5 ha4 ha5 ha45' W (hν_c6 ▸ hW) U hU)
  -- =========================================================================
  -- RESIDUAL: `Dom = ∅`!
  -- =========================================================================
  refine ⟨fun p ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · fin_cases p
    · exact (div_eq_zero_iff.mp hc0).resolve_right hg1
    · exact (div_eq_zero_iff.mp hc1).resolve_right hg1
    · exact (div_eq_zero_iff.mp hc2).resolve_right hg1
    · exact (div_eq_zero_iff.mp hc3).resolve_right hg1
  · exact (div_eq_zero_iff.mp ha0).resolve_right hg1
  · exact (div_eq_zero_iff.mp ha1).resolve_right hg1
  · exact (div_eq_zero_iff.mp ha2).resolve_right hg1
  · exact (div_eq_zero_iff.mp ha3).resolve_right hg1
  · have hprod0 : a4 * a5 * (a4 + a5) = 0 := by
      by_contra hne
      apply ha45
      refine ⟨fun h4 ↦ hne (by simp [h4]), fun h5 ↦ hne (by simp [h5]), fun h45 ↦ hne (by simp [h45])⟩
    have hscaled : normA Q x 4 * normA Q x 5 * (normA Q x 4 + normA Q x 5) / g1 ^ 3 = 0 := by
      have heq : normA Q x 4 * normA Q x 5 * (normA Q x 4 + normA Q x 5) / g1 ^ 3 =
          a4 * a5 * (a4 + a5) := by
        simp only [a4, a5]; field_simp [hg1]
      rw [heq, hprod0]
    exact (div_eq_zero_iff.mp hscaled).resolve_right (pow_ne_zero 3 hg1)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

variable {K : Type*} [Field K]

/-- **Unconditional `O1SingCell1` `Dom ≠ ∅` Closure**: every `SingData Q` with `W₃`-support `{1}`
satisfying `CertOne1Locus` lies in one of the four `Dom = ∅` strata
`{Sing1DomEmptyCore, Sing1DomEmptyW02, Sing1DomEmptyW01, Sing1DomEmptyCancel}`. -/
theorem sing1_domEmpty_of_sing1 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1})
    (hcert : ∀ x : Fin 4 → K, NondegOnW3 Q {1} x →
      CertOne1Locus (normC Q x) (normA Q x) (normG Q x)) :
    Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q ∨ Sing1DomEmptyW01 Q ∨ Sing1DomEmptyCancel Q := by
  have hT_nz : ∀ q ∈ ({1} : Finset (Fin 4)), clearedGradX Q (lagW3 q) ≠ 0 :=
    fun q hq ↦ (hT q).mpr hq
  have hW1 : ∀ p : Fin 4, clearedGradX Q (singV p) = 0 := fun p ↦
    poly_eq_zero_of_vanish_on_nondegW3 h.hα hT_nz fun x hnd ↦ by
      have hp := (sing1_domEmpty_pointwise h hT hnd (hcert x hnd)).1 p
      have hp0 : eval (splitProfX Q x) (pderiv (singV p) Q) = 0 := by
        unfold normC at hp
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp hp).resolve_right hnd.2.1)
      rw [eval_clearedGradX Q (singV p) x hnd.1, hp0, mul_zero]
  have hW2_low : ∀ r : Fin 6, r ≠ 4 → r ≠ 5 → clearedGradX Q (w2V r) = 0 := fun r hr4 hr5 ↦
    poly_eq_zero_of_vanish_on_nondegW3 h.hα hT_nz fun x hnd ↦ by
      have ha := (sing1_domEmpty_pointwise h hT hnd (hcert x hnd)).2.1
      have har : normA Q x r = 0 := by
        fin_cases r
        · exact ha.1
        · exact ha.2.1
        · exact ha.2.2.1
        · exact ha.2.2.2
        · exact (hr4 rfl).elim
        · exact (hr5 rfl).elim
      have hp0 : eval (splitProfX Q x) (pderiv (w2V r) Q) = 0 := by
        unfold normA at har
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp har).resolve_right hnd.2.1)
      rw [eval_clearedGradX Q (w2V r) x hnd.1, hp0, mul_zero]
  set d4 := (allDegLayerGrad Q (w2V 4)).totalDegree
  set d5 := (allDegLayerGrad Q (w2V 5)).totalDegree
  set α4 : MvPolynomial (Fin 4) K := rename Fin.succ (allDegAlpha Q)
  let P_sum : MvPolynomial (Fin 4) K :=
    α4 ^ d5 * clearedGradX Q (w2V 4) + α4 ^ d4 * clearedGradX Q (w2V 5)
  have hmid_eval (x : Fin 4 → K) : eval x α4 = eval (midTriple x) (allDegAlpha Q) := by
    have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    simp only [α4, eval_rename, hmid]
  have hprod : clearedGradX Q (w2V 4) * clearedGradX Q (w2V 5) * P_sum = 0 :=
    poly_eq_zero_of_vanish_on_nondegW3 h.hα hT_nz fun x hnd ↦ by
      have h45 := (sing1_domEmpty_pointwise h hT hnd (hcert x hnd)).2.2
      have hp45 : eval (splitProfX Q x) (pderiv (w2V 4) Q) *
          eval (splitProfX Q x) (pderiv (w2V 5) Q) *
          (eval (splitProfX Q x) (pderiv (w2V 4) Q) + eval (splitProfX Q x) (pderiv (w2V 5) Q)) = 0 := by
        unfold normA at h45
        have hA := hnd.2.1
        have hrew : -eval (splitProfX Q x) (pderiv (w2V 4) Q) / eval x (allDegA Q) *
            (-eval (splitProfX Q x) (pderiv (w2V 5) Q) / eval x (allDegA Q)) *
            (-eval (splitProfX Q x) (pderiv (w2V 4) Q) / eval x (allDegA Q) +
              -eval (splitProfX Q x) (pderiv (w2V 5) Q) / eval x (allDegA Q)) =
            -(eval (splitProfX Q x) (pderiv (w2V 4) Q) *
              eval (splitProfX Q x) (pderiv (w2V 5) Q) *
              (eval (splitProfX Q x) (pderiv (w2V 4) Q) +
                eval (splitProfX Q x) (pderiv (w2V 5) Q))) / eval x (allDegA Q) ^ 3 := by
          field_simp [hA]; ring
        rw [hrew] at h45
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp h45).resolve_right (pow_ne_zero 3 hA))
      simp only [P_sum, map_mul, map_add, map_pow, hmid_eval,
        eval_clearedGradX Q (w2V 4) x hnd.1, eval_clearedGradX Q (w2V 5) x hnd.1]
      change eval (midTriple x) (allDegAlpha Q) ^ d4 * eval (splitProfX Q x) (pderiv (w2V 4) Q) *
          (eval (midTriple x) (allDegAlpha Q) ^ d5 * eval (splitProfX Q x) (pderiv (w2V 5) Q)) *
          (eval (midTriple x) (allDegAlpha Q) ^ d5 *
              (eval (midTriple x) (allDegAlpha Q) ^ d4 * eval (splitProfX Q x) (pderiv (w2V 4) Q)) +
            eval (midTriple x) (allDegAlpha Q) ^ d4 *
              (eval (midTriple x) (allDegAlpha Q) ^ d5 * eval (splitProfX Q x) (pderiv (w2V 5) Q))) = 0
      linear_combination (eval (midTriple x) (allDegAlpha Q) ^ d4 *
        eval (midTriple x) (allDegAlpha Q) ^ d5) ^ 2 * hp45
  by_cases h4 : clearedGradX Q (w2V 4) = 0
  · by_cases h5 : clearedGradX Q (w2V 5) = 0
    · left
      refine ⟨hT, hW1, fun r ↦ ?_⟩
      by_cases hr4 : r = 4
      · exact hr4 ▸ h4
      · by_cases hr5 : r = 5
        · exact hr5 ▸ h5
        · exact hW2_low r hr4 hr5
    · exact Or.inr (Or.inr (Or.inl ⟨hT, hW1, h5, fun r hr5 ↦ by
        by_cases hr4 : r = 4
        · exact hr4 ▸ h4
        · exact hW2_low r hr4 hr5⟩))
  · by_cases h5 : clearedGradX Q (w2V 5) = 0
    · exact Or.inr (Or.inl ⟨hT, hW1, h4, fun r hr4 ↦ by
        by_cases hr5 : r = 5
        · exact hr5 ▸ h5
        · exact hW2_low r hr4 hr5⟩)
    · have hsum0 : P_sum = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h4 h5)
      refine Or.inr (Or.inr (Or.inr ⟨hT, hW1, h4, h5, hW2_low, fun x hαx ↦ ?_⟩))
      have he := congrArg (eval x) hsum0
      simp only [P_sum, map_add, map_mul, map_pow, map_zero, hmid_eval,
        eval_clearedGradX Q (w2V 4) x hαx, eval_clearedGradX Q (w2V 5) x hαx] at he
      have hfac : (eval (midTriple x) (allDegAlpha Q) ^ d4 *
          eval (midTriple x) (allDegAlpha Q) ^ d5) *
          (eval (splitProfX Q x) (pderiv (w2V 4) Q) +
            eval (splitProfX Q x) (pderiv (w2V 5) Q)) = 0 := by
        linear_combination he
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (pow_ne_zero d4 hαx) (pow_ne_zero d5 hαx))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
