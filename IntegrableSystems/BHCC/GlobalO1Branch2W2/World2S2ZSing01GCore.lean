/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01Tab
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagRegDefs
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSheet
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRLMultiSplit

/-!
# Sing cell `{0,1}`: the sheet theorem at a nondegenerate point, certificate form (`World2S2ZSing01GCore`)

Class T of `docs/conjectures/o1-sing01-close.md`, section 12.6: a triple `(i0, i1, i3)` of faces with
* `i0`, `i1` onto;
* shared slots `Σ` (exactly shared by the full series, `hSig`) and a form `λ` with
  `λ ∘ J_{i1} = λ ∘ J_{i0}` column by column (`hlam`), so `J_{i1} η - J_{i0} η ∈ N = ker e*_Σ ∩ ker λ`;
* `N ⊆ J_{i1} (ker J_{i0})`, given on the basis `λ_p e_v - λ_v e_p` (`v ∉ Σ`, `v ≠ p`) of `N` up to
  nonzero scalars (`hker`);
* a covering face `i3`: a covector that kills `im J_{i3}` and vanishes on that basis is zero (`hc3`);
* Theorem R for targets `{i0, i1}` and sources `{i0, i1, i3}` (`hclosR3`).
Then the point does not exist (`RegCascade.sheet_split_false`).

* `s01_hG`: the first-order maps at a nondegenerate point of the cell `{0,1}` are `tauMat` of `s01Nu`.
* `sheetG_false`: the sheet theorem with Theorem R at a nondegenerate Sing point, from the data above.
* `S01Sw23`: the stratum `c = 0`, `a = a0 e_{w23}` (`S_w23` of section 12.3).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function IntegrableSystems.Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade (Ser linForm sigLamSub)

variable {K : Type*} [Field K]

private theorem normG_zero_of_gradient_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    {q : Fin 4} (hq0 : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
  have hev := eval_clearedGradX Q (lagW3 q) x hαx
  rw [hq0, map_zero] at hev
  have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
  simp [normG, hp0]

private theorem normG_ne_zero_of_eval_gradient_ne_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {q : Fin 4}
    (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
  rw [eval_clearedGradX Q (lagW3 q) x hαx] at hq
  exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx

private theorem col_eq_dot_single {ν : Fin 15 → K} (U : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    s03Col U ν i col = ∑ r : Fin 15, U r * (tauMat (fun _ ↦ ν) i *ᵥ Pi.single col 1) r := by
  rw [← s03Pair_eq_dot]
  simp [s03Pair, Pi.single_apply]

/-- The stratum `S_w23`: `c = 0` and `a = a0 e_{w23}`. -/
def S01Sw23 (c0 c1 c2 c3 a1 a2 a3 a4 a5 : K) : Prop :=
  c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0

private theorem dot_single_l' (k : Fin 15) (w : Fin 15 → K) :
    ∑ r : Fin 15, (Pi.single k 1 : Fin 15 → K) r * w r = w k := by
  simp [Pi.single_apply]

private theorem vec_of_pair' {ν : Fin 15 → K} {i : Fin 5} {x : Fin 26 → K} {y : Fin 15 → K}
    (h : ∀ U : Fin 15 → K, s03Pair U ν i x = ∑ r, U r * y r) : tauMat (fun _ ↦ ν) i *ᵥ x = y := by
  funext r
  have h1 := h (Pi.single r 1)
  rwa [s03Pair_eq_dot, dot_single_l', dot_single_l'] at h1

/-- The basis vector `λ_p e_v - λ_v e_p` of `N`. -/
def sheetB (lam : Fin 15 → K) (p v : Fin 15) : Fin 15 → K :=
  lam p • Pi.single v 1 - lam v • Pi.single p 1

theorem sheetB_dot (lam U : Fin 15 → K) (p v : Fin 15) :
    ∑ r, U r * sheetB lam p v r = lam p * U v - lam v * U p := by
  simp only [sheetB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp [Pi.single_apply, mul_comm]

/-- Every element of `N = ker e*_Σ ∩ ker λ` is a combination of the vectors `sheetB lam p v`. -/
theorem sheetB_span {Sig : Finset (Fin 15)} {lam : Fin 15 → K} {p : Fin 15} (hp : lam p ≠ 0)
    {e : Fin 15 → K} (he : e ∈ sigLamSub Sig lam) :
    e = ∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ p), (e v / lam p) • sheetB lam p v := by
  classical
  rw [RegCascade.mem_sigLamSub] at he
  obtain ⟨hS, hl⟩ := he
  funext r
  rw [Finset.sum_apply]
  simp only [sheetB, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  by_cases hrp : r = p
  · subst hrp
    have h1 : ∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ r),
        e v / lam r * (lam r * (Pi.single v 1 : Fin 15 → K) r) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have : v ≠ r := (Finset.mem_filter.mp hv).2.2
      simp [Pi.single_apply, Ne.symm this]
    have h2 : ∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ r),
        e v / lam r * (lam v * (Pi.single r 1 : Fin 15 → K) r) =
          (∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ r), lam v * e v) / lam r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Pi.single_eq_same]
      ring
    have h3 : ∑ v, lam v * e v = lam r * e r +
        ∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ r), lam v * e v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∉ Sig ∧ v ≠ r)]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single r]
      · intro v hv hvr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv
        by_cases hvS : v ∈ Sig
        · rw [hS v hvS, mul_zero]
        · exact absurd (hv hvS) hvr
      · intro h; simp at h
    rw [h1, h2, zero_sub]
    field_simp
    linear_combination h3.symm.trans hl
  · rw [Finset.sum_eq_single r]
    · by_cases hrS : r ∈ Sig
      · rw [Finset.sum_eq_zero]
        · simp [hS r hrS, Pi.single_apply, hrp]
        · intro v hv
          have : v ≠ r := fun h ↦ (Finset.mem_filter.mp hv).2.1 (h ▸ hrS)
          simp [Pi.single_apply, Ne.symm this, hrp]
      · rw [Finset.sum_eq_zero]
        · simp only [Pi.single_eq_same, sub_zero]
          field_simp
        · intro v _
          simp [Pi.single_apply, Ne.symm hrp]
    · intro v _ hvr
      simp [Pi.single_apply, Ne.symm hvr]
    · intro hr
      by_cases hrS : r ∈ Sig
      · simp [hS r hrS]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrS, hrp⟩) hr

/-- **The first-order maps of the cell `{0,1}`** at a nondegenerate point. -/
theorem s01_hG [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 1}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 1} x) :
    (∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s01Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
        (normG Q x 0) (normG Q x 1)) i *ᵥ restrictV5 η) ∧ normG Q x 0 ≠ 0 ∧ normG Q x 1 ≠ 0 := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg2 : normG Q x 2 = 0 := normG_zero_of_gradient_zero hαx
    (by by_contra hne; exact absurd ((hT 2).mp hne) (by decide))
  have hg3 : normG Q x 3 = 0 := normG_zero_of_gradient_zero hαx
    (by by_contra hne; exact absurd ((hT 3).mp hne) (by decide))
  refine ⟨fun η i ↦ ?_, normG_ne_zero_of_eval_gradient_ne_zero hαx hAx (hgx 0 (by decide)),
    normG_ne_zero_of_eval_gradient_ne_zero hαx hAx (hgx 1 (by decide))⟩
  rw [← cagVec_eq_s01Nu _ _ _ hg2 hg3]
  exact tauUp_eq_tauMat_of_hW123 (c := normC Q x) (a := normA Q x) (g := normG Q x)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx) η i

/-- `im J_{i3} + N` is everything when no nonzero covector kills `im J_{i3}` and the basis of `N`. -/
theorem sheet_cover_all {ν : Fin 15 → K} {i3 : Fin 5} {Sig : Finset (Fin 15)} {lam : Fin 15 → K}
    {p : Fin 15}
    (hc3 : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν i3 col = 0) →
      (∀ v, v ∉ Sig → v ≠ p → lam p * U v - lam v * U p = 0) → U = 0)
    (hpS : p ∉ Sig) (y : Fin 15 → K) :
    ∃ z : Fin 26 → K, y - tauMat (fun _ ↦ ν) i3 *ᵥ z ∈ sigLamSub Sig lam := by
  classical
  set N := sigLamSub Sig lam with hN
  let E : Submodule K (Fin 15 → K) :=
    { carrier := {w | ∃ z : Fin 26 → K, w - tauMat (fun _ ↦ ν) i3 *ᵥ z ∈ N}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {w w'} ⟨z, hz⟩ ⟨z', hz'⟩ ↦ ⟨z + z', by
        rw [Matrix.mulVec_add, add_sub_add_comm]
        exact N.add_mem hz hz'⟩
      smul_mem' := fun c w ⟨z, hz⟩ ↦ ⟨c • z, by
        rw [Matrix.mulVec_smul, ← smul_sub]
        exact N.smul_mem c hz⟩ }
  have hNE : ∀ e ∈ N, e ∈ E := fun e he ↦ ⟨0, by simpa using he⟩
  have hy : y ∈ E := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    apply hUy
    have hU0 : U = 0 := by
      refine hc3 U (fun col ↦ ?_) (fun v hv hvp ↦ ?_)
      · rw [col_eq_dot_single]
        exact hU _ ⟨Pi.single col 1, by simp⟩
      · have hmem : sheetB lam p v ∈ N := by
          rw [hN, RegCascade.mem_sigLamSub]
          refine ⟨fun u hu ↦ ?_, ?_⟩
          · have h1 : u ≠ v := fun h ↦ hv (h ▸ hu)
            have h2 : u ≠ p := fun h ↦ hpS (h ▸ hu)
            simp [sheetB, Pi.single_apply, h1, h2]
          · have := sheetB_dot lam lam p v
            rw [this]; ring
        have h1 := hU _ (hNE _ hmem)
        rwa [sheetB_dot] at h1
    simp [hU0]
  exact hy

variable [CharZero K] [IsAlgClosed K]

/-- **The sheet theorem with Theorem R at a nondegenerate Sing point, certificate form.** -/
theorem sheetG_false {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (i0 i1 i3 : Fin 5) (hon0 : S03Onto ν i0) (hon1 : S03Onto ν i1) (lamR3 : Fin 15 → K)
    (hclosR3 : ∀ W : Set (Fin 15 → K), RLDualInv {i0, i1} {i0, i1, i3} ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lamR3)
    (Sig : Finset (Fin 15))
    (hSig : ∀ u ∈ Sig, regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) i1 u =
      regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) i0 u)
    (s : Fin 15) (hs : s ∈ Sig) (lam : Fin 15 → K)
    (hlam : ∀ col : Fin 26, s03Col lam ν i1 col = s03Col lam ν i0 col)
    (p : Fin 15) (hpS : p ∉ Sig) (hp : lam p ≠ 0)
    (hker : ∀ v, v ∉ Sig → v ≠ p → ∃ (y : Fin 26 → K) (d : K), d ≠ 0 ∧ ∀ U : Fin 15 → K,
      s03Pair U ν i0 y = 0 ∧ s03Pair U ν i1 y = d * (lam p * U v - lam v * U p))
    (hc3 : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν i3 col = 0) →
      (∀ v, v ∉ Sig → v ≠ p → lam p * U v - lam v * U p = 0) → U = 0) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have hkerv : ∀ v, v ∉ Sig → v ≠ p → ∃ y : Fin 26 → K, tauMat (fun _ ↦ ν) i0 *ᵥ y = 0 ∧
      tauMat (fun _ ↦ ν) i1 *ᵥ y = sheetB lam p v := by
    intro v hv hvp
    obtain ⟨y, d, hd, hy⟩ := hker v hv hvp
    refine ⟨d⁻¹ • y, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, vec_of_pair' (y := 0) fun U ↦ by rw [(hy U).1]; simp, smul_zero]
    · rw [Matrix.mulVec_smul, vec_of_pair' (y := d • sheetB lam p v) fun U ↦ by
        rw [(hy U).2]
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ d, ← Finset.mul_sum, sheetB_dot],
        smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine RegCascade.sheet_split_false (regF Q (layB (x 0) (x 1) (x 2) (x 3))
      (layU Q (x 0) (x 1) (x 2) (x 3))) hF0 (regM Q (layB (x 0) (x 1) (x 2) (x 3))) hF1 hcop hA0 hB0
    hcr i0 i1 i3 (regM_onto hG hon0) (regM_onto hG hon1) lamR3 ?_ (sigLamSub Sig lam) ?_ ?_ s
    (fun e he ↦ ((RegCascade.mem_sigLamSub).mp he).1 s hs) ?_
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {i0, i1} {i0, i1, i3} T fun i hi j hj n hn ↦
      hT i (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp) j (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp) n hn
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t, rfl⟩ := hclosR3 W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  · intro n
    rw [RegCascade.mem_sigLamSub]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, sub_eq_zero]
      exact RegCascade.act_eq_of_share (hF1 i1) (hF1 i0) (hSig u hu) n
    · rw [act_regM, act_regM, hG, hG]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← s03Pair_eq_dot, ← s03Pair_eq_dot, sub_eq_zero]
      simp only [s03Pair, hlam]
  · intro e he
    have hsum := sheetB_span hp he
    have hex : ∀ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ p), ∃ y : Fin 26 → K,
        tauMat (fun _ ↦ ν) i0 *ᵥ y = 0 ∧ tauMat (fun _ ↦ ν) i1 *ᵥ y = sheetB lam p v :=
      fun v hv ↦ hkerv v (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
    choose! Y hY0 hY1 using hex
    refine ⟨embedV5 (∑ v ∈ (Finset.univ.filter fun v ↦ v ∉ Sig ∧ v ≠ p), (e v / lam p) • Y v),
      ?_, ?_⟩
    · rw [regM_embedV5 hG, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Matrix.mulVec_smul, hY0 v hv, smul_zero]
    · rw [regM_embedV5 hG, Matrix.mulVec_sum]
      refine (Finset.sum_congr rfl fun v hv ↦ ?_).trans hsum.symm
      rw [Matrix.mulVec_smul, hY1 v hv]
  · intro y
    obtain ⟨z, hz⟩ := sheet_cover_all hc3 hpS y
    exact ⟨embedV5 z, by rwa [regM_embedV5 hG]⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
