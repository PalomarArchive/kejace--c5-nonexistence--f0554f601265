module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.IndetElim

/-!
# Pointwise indeterminacy elimination (`S1NVIndet`, O1 lane L11)

`indet_elim_of_collapse` and `wronskian_upperSubst_eq_zero_of_collapse` (module `IndetElim`) assume
that lower face `j₀` lies on a coordinate-collapse locus on which `A` and `B` vanish identically.
Their proofs only use that `B + c₀ A` vanishes at the lower data. This module states the pointwise
forms:

* `indet_elim_pointwise`: if `B_{j₀}(a) + c₀ A_{j₀}(a) = 0`, then the substituted cross polynomial
  `crossSubst4 (polyFn P) j₀ c₀ i` vanishes at `a`.
* `wronskian_upperSubst_eq_zero_of_lowerAB_zero`: if `A_{j₀}(a) = B_{j₀}(a) = 0` (lower `j₀` is
  degenerate at the single point `a`), all lower slopes `j ≠ j₀, i` are nonzero and upper `j₀` is
  nondegenerate at `a`, then the Wronskian of upper `i` at the slot of `Z_{j₀}` vanishes at the
  profile of upper `i`.

So the `c₀` lemma applies at any point of `V(A, B)`, for example on the graph
`{y = -a₀/a₁}` inside a locus where `W_y ≡ 0`, which is not a coordinate collapse.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section S1NVIndet

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-- **Pointwise indeterminacy elimination.** If `B_{j₀}(a) + c₀ A_{j₀}(a) = 0`, the substituted
cross polynomial `crossSubst4 (polyFn P) j₀ c₀ i` vanishes at `a`. -/
theorem indet_elim_pointwise [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    {j₀ i : Fin 5} (hij : j₀ ≠ i) (c₀ : K) (a : InitialData 4 K)
    (ha : eval a (lowerB4 (polyFn P) j₀) + c₀ * eval a (lowerA4 (polyFn P) j₀) = 0) :
    eval a (crossSubst4 (polyFn P) j₀ c₀ i) = 0 := by
  classical
  have hcross : crossPoly4 (polyFn P) i j₀ = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j₀
  obtain ⟨hHne, hHma, hHcop⟩ := coprime_Hc_topASub h.irreducible h.fullSupport h.multiAffine c₀
  set H : MvPolynomial NonTop4 K := topBSub P + C c₀ * topASub P
  set x : NonTop4 → K := fun v ↦ lower4 a j₀ v.1
  have hHx : eval x H = 0 := by
    have hA := eval_rename_lowerInitSub j₀ (topASub P) a
    have hB := eval_rename_lowerInitSub j₀ (topBSub P) a
    rw [← lowerA4_eq_rename_topASub h.multiAffine j₀] at hA
    rw [← lowerB4_eq_rename_topBSub h.multiAffine j₀] at hB
    simp only [H, map_add, map_mul, eval_C]
    rw [← hA, ← hB]; exact ha
  obtain ⟨q, hq_irr, hqH, hqx⟩ := exists_irred_factor_map_eq_zero (MvPolynomial.eval x) hHne hHx
  have hq_not_A : ¬ q ∣ topASub P := fun hqA ↦ hq_irr.not_isUnit (hHcop q hqH hqA)
  have hq_ma (v : NonTop4) : q.degreeOf v ≤ 1 := by
    obtain ⟨u, hu⟩ := hqH
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hHne)
    have hmd := degreeOf_mul_eq hq_irr.ne_zero hu_ne (n := v)
    have hle := hHma v
    rw [hu, hmd] at hle; omega
  have hex_v0 : ∃ v₀ : NonTop4, q.degreeOf v₀ = 1 := by
    by_contra hall; push Not at hall
    have hdeg0 : ∀ v : NonTop4, q.degreeOf v = 0 := fun v ↦ by
      have h1 := hq_ma v; have h2 := hall v; omega
    have htot0 : q.totalDegree = 0 := by
      rw [totalDegree]
      refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Nat.zero_le _)
      rw [Finsupp.sum]
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) ?_
      have hz : ∀ v : NonTop4, m v = 0 := fun v ↦ by
        have := (monomial_le_degreeOf v hm).trans (le_of_eq (hdeg0 v)); omega
      simp [hz]
    have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot0
    have hcne : q.coeff 0 ≠ 0 := fun h0 ↦ hq_irr.ne_zero (by rw [hqC, h0, map_zero])
    exact hq_irr.not_isUnit (by rw [hqC]; exact (IsUnit.mk0 (q.coeff 0) hcne).map C)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  let q₀ : 𝓡 := rename (lowerInitSub j₀) q
  have hq₀_irr : Irreducible q₀ := irreducible_rename_of_injective (lowerInitSub_injective j₀) hq_irr
  have hq₀_deg : q₀.degreeOf (lowerInitSub j₀ v₀) = 1 := by
    rw [degreeOf_rename_of_injective (lowerInitSub_injective j₀), hv₀]
  have hq₀_not_A : ¬ q₀ ∣ lowerA4 (polyFn P) j₀ := by
    rw [lowerA4_eq_rename_topASub h.multiAffine j₀]
    exact not_dvd_rename_of_not_dvd (lowerInitSub_injective j₀)
      (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1 hq_not_A
  have hvan : ∀ b : InitialData 4 K, eval b q₀ = 0 →
      eval b (lowerA4 (polyFn P) j₀ * crossSubst4 (polyFn P) j₀ c₀ i) = 0 := by
    intro b hbq
    have hrel : eval b (lowerB4 (polyFn P) j₀) + c₀ * eval b (lowerA4 (polyFn P) j₀) = 0 := by
      rw [lowerA4_eq_rename_topASub h.multiAffine j₀, lowerB4_eq_rename_topBSub h.multiAffine j₀]
      obtain ⟨u, hu⟩ := hqH
      have hrenH : rename (lowerInitSub j₀) H = q₀ * rename (lowerInitSub j₀) u := by
        rw [hu, map_mul]
      have hev := congrArg (MvPolynomial.eval b) hrenH
      simp only [H, map_add, map_mul, rename_C, eval_C, hbq, zero_mul] at hev
      exact hev
    have hB_sc := eval_upperB4_eq_mul_subst (polyFn P) hij c₀ b hrel
    have hA_sc := eval_upperA4_eq_mul_subst (polyFn P) hij c₀ b hrel
    have hc0 : eval b (crossPoly4 (polyFn P) i j₀) = 0 := by rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hB_sc, hA_sc] at hc0
    simp only [crossSubst4, map_mul, map_sub]
    linear_combination hc0
  have hdvd_prod : q₀ ∣ lowerA4 (polyFn P) j₀ * crossSubst4 (polyFn P) j₀ c₀ i :=
    dvd_of_irred_degreeOf_eq_one_of_eval_zero hq₀_irr hq₀_deg hvan
  have hprime : Prime q₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hq₀_dvd : q₀ ∣ crossSubst4 (polyFn P) j₀ c₀ i :=
    (hprime.dvd_or_dvd hdvd_prod).resolve_left hq₀_not_A
  obtain ⟨R, hR⟩ := hq₀_dvd
  rw [hR, map_mul]
  have hq₀_a : eval a q₀ = 0 := by
    rw [show eval a q₀ = eval x q from eval_rename_lowerInitSub j₀ q a]
    exact hqx
  rw [hq₀_a, zero_mul]

/-- Local copy of the private `IndetElim.missCoord_insertNth_true_eq_iff`. -/
private theorem missCoord_insertNth_true_eq_iff' {i j₀ : Fin 5} (hij : j₀ ≠ i) (v : Vertex 4) :
    (Cube.weight (Fin.insertNth i true v) = 4 ∧ missCoord (Fin.insertNth i true v) = j₀) ↔
      v = lagW3 (dIdx i j₀) := by
  revert i j₀ hij v; decide

/-- **Pointwise `c₀` lemma.** If lower `j₀` is degenerate at the single point `a`
(`A_{j₀}(a) = B_{j₀}(a) = 0`), all lower slopes `j ≠ j₀, i` are nonzero and upper `j₀` is
nondegenerate at `a`, then the Wronskian of upper `i` at the slot of `Z_{j₀}` vanishes at the
upper-`i` profile `f` (slot of `Z_{j₀}` set to `0`). -/
theorem wronskian_upperSubst_eq_zero_of_lowerAB_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {j₀ i : Fin 5} (hij : j₀ ≠ i) (a : InitialData 4 K)
    (hA0 : eval a (lowerA4 (polyFn P) j₀) = 0) (hB0 : eval a (lowerB4 (polyFn P) j₀) = 0)
    (hlowA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval a (lowerA4 (polyFn P) j) ≠ 0)
    (hup0 : eval a (upperA4 (polyFn P) j₀) ≠ 0 ∨ eval a (upperB4 (polyFn P) j₀) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then 0
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    eval f (wronskianSub P ⟨lagW3 (dIdx i j₀), lagW3_ne_top4V _⟩) = 0 := by
  dsimp only
  let w₀ : NonTop4 := ⟨lagW3 (dIdx i j₀), lagW3_ne_top4V _⟩
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
    else if missCoord (Fin.insertNth i true v.1) = j₀ then 0
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
  have hf_upd (c₀ : K) :
      (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
        else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) =
      update f w₀ c₀ := by
    funext v
    by_cases hv : v = w₀
    · subst hv
      have h4 := ((missCoord_insertNth_true_eq_iff' hij (lagW3 (dIdx i j₀))).mpr rfl)
      have hnotlt : ¬ Cube.weight (Fin.insertNth i true w₀.1) < 4 := by
        change ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4; omega
      have hmc : missCoord (Fin.insertNth i true w₀.1) = j₀ := h4.2
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, if_pos hmc, update_self]
    · rw [update_of_ne hv]
      dsimp only [f]
      by_cases hlt : Cube.weight (Fin.insertNth i true v.1) < 4
      · simp [hlt]
      · have hw4 : Cube.weight (Fin.insertNth i true v.1) = 4 := by
          rcases weight_cases (Fin.insertNth i true v.1) with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact h2
          · exact absurd ((insertNth_eq_top5_iff i true v.1).mp h3).2 v.2
        have hne : missCoord (Fin.insertNth i true v.1) ≠ j₀ := fun hm ↦
          hv (Subtype.ext ((missCoord_insertNth_true_eq_iff' hij v.1).mp ⟨hw4, hm⟩))
        simp [hlt, hne]
  have hprod_ne : (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have h1 := Finset.mem_erase.mp hj
      have h2 := Finset.mem_erase.mp h1.2
      exact hlowA j h1.1 h2.1
  have hrel (c₀ : K) :
      eval (update f w₀ c₀) (topBSub P) * eval a (upperA4 (polyFn P) j₀) =
      eval a (upperB4 (polyFn P) j₀) * eval (update f w₀ c₀) (topASub P) := by
    have hc := indet_elim_pointwise h hij c₀ a (by rw [hA0, hB0, mul_zero, add_zero])
    rw [crossSubst4, map_sub, map_mul, map_mul,
      eval_upperB4Subst_of_lowerA4_ne_zero h.multiAffine a hij c₀ hlowA,
      eval_upperA4Subst_of_lowerA4_ne_zero h.multiAffine a hij c₀ hlowA,
      hf_upd c₀] at hc
    have hfac : (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) *
        (eval (update f w₀ c₀) (topBSub P) * eval a (upperA4 (polyFn P) j₀) -
         eval a (upperB4 (polyFn P) j₀) * eval (update f w₀ c₀) (topASub P)) = 0 := by
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hprod_ne)
  have hfw0 : f w₀ = 0 := by
    have h4 := ((missCoord_insertNth_true_eq_iff' hij (lagW3 (dIdx i j₀))).mpr rfl)
    have hnotlt : ¬ Cube.weight (Fin.insertNth i true w₀.1) < 4 := by
      change ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4; omega
    have hmc : missCoord (Fin.insertNth i true w₀.1) = j₀ := h4.2
    dsimp only [f]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, if_pos hmc]
  have hf0 : update f w₀ 0 = f := by rw [← hfw0, update_eq_self]
  have hA1 : (topASub P).degreeOf w₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) w₀
  have hB1 : (topBSub P).degreeOf w₀ ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine w₀
  have hlinA := eval_update_of_degreeOf_le_one hA1 f 1
  have hlinB := eval_update_of_degreeOf_le_one hB1 f 1
  rw [hf0] at hlinA hlinB
  have hr0 := hrel 0
  have hr1 := hrel 1
  rw [hf0] at hr0
  rw [hlinA, hlinB] at hr1
  have hderiv : eval f (pderiv w₀ (topBSub P)) * eval a (upperA4 (polyFn P) j₀) =
      eval a (upperB4 (polyFn P) j₀) * eval f (pderiv w₀ (topASub P)) := by
    linear_combination hr1 - hr0
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rcases hup0 with hA_ne | hB_ne
  · have hmul0 : eval a (upperA4 (polyFn P) j₀) *
        (eval f (pderiv w₀ (topASub P)) * eval f (topBSub P) -
         eval f (topASub P) * eval f (pderiv w₀ (topBSub P))) = 0 := by
      linear_combination eval f (pderiv w₀ (topASub P)) * hr0 - eval f (topASub P) * hderiv
    exact (mul_eq_zero.mp hmul0).resolve_left hA_ne
  · have hmul0 : eval a (upperB4 (polyFn P) j₀) *
        (eval f (pderiv w₀ (topASub P)) * eval f (topBSub P) -
         eval f (topASub P) * eval f (pderiv w₀ (topBSub P))) = 0 := by
      linear_combination eval f (pderiv w₀ (topBSub P)) * hr0 - eval f (topBSub P) * hderiv
    exact (mul_eq_zero.mp hmul0).resolve_left hB_ne


end S1NVIndet

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
