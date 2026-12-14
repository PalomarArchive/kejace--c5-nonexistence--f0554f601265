/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRLClose

/-!
# Sing cell `{0,2}`: Theorem RL at a nondegenerate point (`World2S2ZSing02RLMain`)

The bridge from `RegCascade.rl_split_false` (`World2S2ZRegRLClose`) to the Sing data
(`docs/conjectures/o1-sing02-close.md`, sections 11-15, objectives 3 and 4).

* `regF_share14`: the slot `l3` (index `14`) is shared exactly by the upper faces `0, 1, 2, 3`: the
  upper vertex `insertNth i true l3` is the same vertex for `i < 4`.
* `rl02_hG`: at a nondegenerate point with `W₃` support `{0,2}` the first-order maps are
  `tauMat (fun _ ↦ rl02Nu …)` and `g0, g2 ≠ 0`.
* `rl_c1_of_dual`, `rl_c2_of_dual`, `rl_c3_of_dual`: the tests CII, CI (a), CI (b) from their dual
  certificates (a column, a nonzero `2 × 2` minor, the annihilator of `im J_b` off `Sp`).
* `sing_false_of_rl_split` (**Theorem RL with Lemma P for the Sing cell**): onto target faces
  `Dom ⊆ {0,1,2,3}` and the face `4`; if `4` is usable the closure with sources `Dom ∪ {4}` is a
  hyperplane (Theorem R), and if it is not, the closure with sources `Dom` is `ker e*_l3 ∩ ker λ`
  and the tests CII and CI hold on face `4`: `False`.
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
open IntegrableSystems.BHCC.RegCascade (Ser linForm slotLamSub)

variable {K : Type*} [Field K]

/-! ### The shared slot `l3` -/

private theorem insertNth_l3 :
    ∀ i : Fin 5, i.val < 4 → (Fin.insertNth i true (v4Low 14) : Vertex 5) =
      Fin.insertNth 0 true (v4Low 14) := by decide

theorem regUpSer_share14 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) {i : Fin 5}
    (hi : i.val < 4) : regUpSer Q b i (v4Low 14) = regUpSer Q b 0 (v4Low 14) := by
  simp only [regUpSer, insertNth_l3 i hi]

theorem regF_share14 (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (U : Vertex 4 → K)
    {i j : Fin 5} (hi : i.val < 4) (hj : j.val < 4) : regF Q b U i 14 = regF Q b U j 14 := by
  rw [regF, regF, regUpSer_share14 Q b hi, regUpSer_share14 Q b hj]

/-! ### The tests from their dual certificates -/

section Tests

variable {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}

theorem s03Col_eq_dot_single [DecidableEq (Fin 26)] (U : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    s03Col U ν i col = ∑ r : Fin 15, U r * (tauMat (fun _ ↦ ν) i *ᵥ Pi.single col 1) r := by
  rw [← s03Pair_eq_dot]
  simp [s03Pair, Pi.single_apply]

private theorem dot_single14 (w : Fin 15 → K) :
    ∑ r : Fin 15, (Pi.single 14 1 : Fin 15 → K) r * w r = w 14 := by
  simp [Pi.single_apply]

/-- Test CII from a column: the row `l3` of `J_b` is nonzero. -/
theorem rl_c1_of_dual
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} {col : Fin 26} (h : s03Col (Pi.single 14 1 : Fin 15 → K) ν i col ≠ 0) :
    ∃ n : Vertex 5 → K, RegCascade.act (regM Q b i) n 14 ≠ 0 := by
  classical
  refine ⟨embedV5 (Pi.single col 1), ?_⟩
  rw [regM_embedV5 hG]
  rwa [s03Col_eq_dot_single, dot_single14] at h

/-- Test CI (a) from a nonzero `2 × 2` minor: `ker e*_l3 ∩ ker λ + im J_b` is everything. -/
theorem rl_c2_of_dual
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} (lam : Fin 15 → K) (X1 X2 : Fin 26 → K)
    (h : s03Pair (Pi.single 14 1 : Fin 15 → K) ν i X1 * s03Pair lam ν i X2 -
      s03Pair (Pi.single 14 1 : Fin 15 → K) ν i X2 * s03Pair lam ν i X1 ≠ 0) :
    ∀ y : Fin 15 → K, ∃ n : Vertex 5 → K,
      y - RegCascade.act (regM Q b i) n ∈ slotLamSub (14 : Fin 15) lam := by
  intro y
  set p1 := tauMat (fun _ ↦ ν) i *ᵥ X1 with hp1
  set p2 := tauMat (fun _ ↦ ν) i *ᵥ X2 with hp2
  have e1 : s03Pair (Pi.single 14 1 : Fin 15 → K) ν i X1 = p1 14 := by
    rw [s03Pair_eq_dot, dot_single14]
  have e2 : s03Pair (Pi.single 14 1 : Fin 15 → K) ν i X2 = p2 14 := by
    rw [s03Pair_eq_dot, dot_single14]
  set L : (Fin 15 → K) → K := fun w ↦ ∑ r : Fin 15, lam r * w r with hL
  have f1 : s03Pair lam ν i X1 = L p1 := s03Pair_eq_dot _ _ _ _
  have f2 : s03Pair lam ν i X2 = L p2 := s03Pair_eq_dot _ _ _ _
  rw [e1, e2, f1, f2] at h
  set d := p1 14 * L p2 - p2 14 * L p1 with hd
  set α := (y 14 * L p2 - p2 14 * L y) / d with hα
  set β := (p1 14 * L y - y 14 * L p1) / d with hβ
  refine ⟨embedV5 (α • X1 + β • X2), ?_⟩
  rw [regM_embedV5 hG, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hp1, ← hp2]
  have hLlin : L (y - (α • p1 + β • p2)) = L y - α * L p1 - β * L p2 := by
    simp only [hL, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα, hβ]
    field_simp
    ring
  · change L (y - (α • p1 + β • p2)) = 0
    rw [hLlin, hα, hβ]
    field_simp
    ring

/-- Test CI (b) from the annihilator of `im J_b`: `im J_b + span (e_v : v ∈ Sp)` is everything. -/
theorem rl_c3_of_dual
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} (Sp : Finset (Fin 15))
    (h : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν i col = 0) → (∀ v ∈ Sp, U v = 0) → U = 0) :
    ∀ y : Fin 15 → K, ∃ n : Vertex 5 → K,
      ∀ v, v ∉ Sp → y v = RegCascade.act (regM Q b i) n v := by
  classical
  let E : Submodule K (Fin 15 → K) :=
    { carrier := {w | ∃ x : Fin 26 → K, ∀ v, v ∉ Sp → w v = (tauMat (fun _ ↦ ν) i *ᵥ x) v}
      zero_mem' := ⟨0, fun v _ ↦ by simp⟩
      add_mem' := fun {w w'} ⟨x, hx⟩ ⟨x', hx'⟩ ↦ ⟨x + x', fun v hv ↦ by
        rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hx v hv, hx' v hv]⟩
      smul_mem' := fun c w ⟨x, hx⟩ ↦ ⟨c • x, fun v hv ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, hx v hv]⟩ }
  intro y
  have hy : y ∈ E := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    apply hUy
    have hU0 : U = 0 := h U (fun col ↦ by
        rw [s03Col_eq_dot_single]
        exact hU _ ⟨Pi.single col 1, fun _ _ ↦ rfl⟩)
      (fun v hv ↦ by
        have h1 := hU (Pi.single v 1) ⟨0, fun v' hv' ↦ by
          have : v' ≠ v := fun hvv ↦ hv' (hvv ▸ hv)
          simp [Pi.single_apply, this]⟩
        simpa [Pi.single_apply] using h1)
    simp [hU0]
  obtain ⟨x, hx⟩ := hy
  refine ⟨embedV5 x, fun v hv ↦ ?_⟩
  rw [regM_embedV5 hG]
  exact hx v hv

end Tests

/-! ### Theorem RL with Lemma P for the Sing cell -/

variable [CharZero K] [IsAlgClosed K]

/-! ### The first-order maps on the cell `{0,2}` -/

theorem rl02_hG {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x) :
    (∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ rl02Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
        (normG Q x 0) (normG Q x 2)) i *ᵥ restrictV5 η) ∧ normG Q x 0 ≠ 0 ∧ normG Q x 2 ≠ 0 := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1 : normG Q x 1 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx
    (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
  have hg3 : normG Q x 3 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx
    (by by_contra hne; exact absurd ((hT 3).mp hne) (by decide))
  refine ⟨fun η i ↦ ?_, s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)),
    s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 2 (by decide))⟩
  rw [← cagVec_eq_rl02Nu _ _ _ hg1 hg3]
  exact tauUp_eq_tauMat_of_hW123 (c := normC Q x) (a := normA Q x) (g := normG Q x)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx) η i


/-- **Theorem RL with Lemma P at a nondegenerate Sing point** (objectives 3 and 4 of section 15 of
`docs/conjectures/o1-sing02-close.md`). Onto target faces `Dom ⊆ {0,1,2,3}` share the slot `l3`.
If the closure with sources `Dom ∪ {4}` lies in a hyperplane `λ_R` (Theorem R scenario), the
closure with sources `Dom` is `ker e*_l3 ∩ ker λ` (`λ_l3 = 0`), and face `4` passes the tests CII
(a column `col`), CI (a) (a nonzero minor on `X1, X2`) and CI (b) (the slots `Sp ⊆ supp λ`), then
the point does not exist. -/
theorem sing_false_of_rl_split {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (Dom Src : Finset (Fin 5)) (hDom : ∀ i ∈ Dom, i.val < 4) (honto : ∀ i ∈ Dom, S03Onto ν i)
    (hSrc : ∀ j ∈ Src, j = 4 ∨ j ∈ Dom) (lamR : Fin 15 → K)
    (hclosR : ∀ W : Set (Fin 15 → K), RLDualInv Dom Src ν W → ∀ U ∈ W, ∃ t : K, U = t • lamR)
    (lam : Fin 15 → K) (hlam : lam 14 = 0)
    (hclos : ∀ W : Set (Fin 15 → K), RLDualInv Dom Dom ν W →
      ∀ U ∈ W, ∃ t1 t2 : K, U = t1 • (Pi.single 14 1 : Fin 15 → K) + t2 • lam)
    {col : Fin 26} (hc1 : s03Col (Pi.single 14 1 : Fin 15 → K) ν 4 col ≠ 0)
    (X1 X2 : Fin 26 → K)
    (hc2 : s03Pair (Pi.single 14 1 : Fin 15 → K) ν 4 X1 * s03Pair lam ν 4 X2 -
      s03Pair (Pi.single 14 1 : Fin 15 → K) ν 4 X2 * s03Pair lam ν 4 X1 ≠ 0)
    (Sp : Finset (Fin 15)) (hSp : ∀ v ∈ Sp, lam v ≠ 0)
    (hc3 : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν 4 col = 0) → (∀ v ∈ Sp, U v = 0) →
      U = 0) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, hAma, hBma, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have honto' : ∀ i ∈ ((Dom : Set (Fin 5))),
      Function.Surjective (RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) i)) :=
    fun i hi ↦ regM_onto hG (honto i (Finset.mem_coe.mp hi))
  refine RegCascade.rl_split_false _ hF0 _ hF1 hcop hA0 hB0 hAma hBma hcr (Dom : Set (Fin 5))
    honto' 4 lamR ?_ 14 ?_ lam hlam ?_ (rl_c1_of_dual hG hc1) (rl_c2_of_dual hG lam X1 X2 hc2) Sp
    hSp (rl_c3_of_dual hG Sp hc3)
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Src T fun i hi j hj n hn ↦
      hT i (Finset.mem_coe.mpr hi) j (by
        rcases hSrc j hj with rfl | hj'
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hj')) n hn
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t, rfl⟩ := hclosR W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  · intro i hi j hj
    exact regF_share14 Q _ _ (hDom i hi) (hDom j hj)
  · intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Dom T fun i hi j hj n hn ↦
      hT i (Finset.mem_coe.mpr hi) j (Finset.mem_coe.mpr hj) n hn
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨t1, t2, rfl⟩ := hclos W hW1 U hU
    have h1 := he.1
    have h2 := he.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, h2, mul_zero, add_zero]
    rw [dot_single14, h1, mul_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
