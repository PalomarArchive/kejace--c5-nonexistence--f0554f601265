/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseAllW3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseW1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N0

/-!
# World II, Subcase S2, `Sing`: Kernel-Checked Cover Theorem (`World2S2ZSingCover`)

Exhaustively partitions `HypWorldIIS2FifthSingPerturbed K` (and hence `HypWorldIIS2FifthSing K`)
by the `W₃`-gradient support `T := {q : Fin 4 | clearedGradX Q (lagW3 q) ≠ 0}` modulo exact
`revDirPoly` symmetry, instantiating `hW123` directly from
`World2S2ZSparseBase.tauUp_layB_lagW3_eq_sum_splitProfX` and `wronskian0 Q = 0`.

## Already Discharged by Committed `.olean` Theorems (Kernel-Wired Here)
1. **`|T| = 4` (`T = {0, 1, 2, 3}`, all 768 valid all-`W₃` supports):**
   discharged unconditionally by `World2S2ZSparseAllW3.false_of_allW3_of_sing`.
2. **`|T| = 0`, `W₂ = 0`, full `W₁` support (`∀ p : Fin 4, clearedGradX Q (singV p) ≠ 0`):**
   discharged unconditionally by `World2S2ZSparseW1.false_of_w1Only_of_sing`.

## Exact Remaining Open Strata (Strictly Narrower Support Hypotheses)
- **`|T| = 3` (2 `revDirPoly` orbits):** `SingW3SuppEq Q {0, 2, 3}` and `SingW3SuppEq Q {1, 2, 3}`.
- **`|T| = 2` (4 `revDirPoly` orbits):** `SingW3SuppEq Q {0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`.
- **`|T| = 1` (2 `revDirPoly` orbits):** `SingW3SuppEq Q {0}` and `SingW3SuppEq Q {1}`.
- **`|T| = 0`, `G ≠ 0` residual:** `W₂ ≠ 0` (`∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0`) OR strict
  partial `W₁`-only (`W₂ = 0`, `∃ p₁, clearedGradX Q (singV p₁) ≠ 0`, `∃ p₀, clearedGradX Q (singV p₀) = 0`).
- **`G ≡ 0` (Lane `J_c`):** `∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Internal `SingData` Record & `revDirPoly` Transport -/

/-- Convenience record bundling the exact hypotheses of `HypWorldIIS2FifthSingPerturbed K` for `Q`. -/
structure SingData (Q : MvPolynomial (Vertex 4) K) : Prop where
  hQ : IsBHCCPoly Q
  hα : allDegAlpha Q ≠ 0
  hΔ : allDegDisc Q = 0
  hW0 : wronskian0 Q = 0
  hW0R : wronskian0 (complementPoly Q) = 0
  hα1 : clearedAlpha1 Q = 0
  hA1 : clearedA1 Q = 0
  hB1 : clearedB1 Q = 0
  hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
    layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0
  hS2Z : S2ZClosureBlockedPerturbed Q

/-- Predicate that the `W₃`-gradient support of `Q` equals `T`. -/
def SingW3SuppEq (Q : MvPolynomial (Vertex 4) K) (T : Finset (Fin 4)) : Prop :=
  ∀ q : Fin 4, clearedGradX Q (lagW3 q) ≠ 0 ↔ q ∈ T

private theorem revVertex_bot4V_sc : revVertex bot4V = bot4V := by decide

private theorem weight_revVertex_sc : ∀ v : Vertex 4, Cube.weight (revVertex v) = Cube.weight v := by
  decide

/-- `revDirPoly` preserves every hypothesis of `SingData`. -/
theorem singData_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    SingData (revDirPoly Q) := by
  have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly h.hQ
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, h.hΔ]
  have hA1' : clearedA1 (revDirPoly Q) = 0 := by rw [clearedA1_revDirPoly, h.hA1]
  have hB1' : clearedB1 (revDirPoly Q) = 0 := by rw [clearedB1_revDirPoly, h.hB1]
  exact {
    hQ := hQ'
    hα := by rw [allDegAlpha_revDirPoly]; exact h.hα
    hΔ := hΔ'
    hW0 := by rw [wronskian0_revDirPoly, h.hW0]
    hW0R := by rw [wronskian0_complementPoly_revDirPoly, h.hW0R]
    hα1 := by rw [clearedAlpha1_revDirPoly, h.hα1]
    hA1 := hA1'
    hB1 := hB1'
    hSing := fun x₀ x₁ x₂ x₃ hgen v₂ hv₂ ↦ by
      rw [genericPoleTriple_revDirPoly_iff] at hgen
      rw [layeredGradA_revDirPoly, layeredGradB_revDirPoly,
        layeredGradA_revDirPoly, layeredGradB_revDirPoly, revVertex_bot4V_sc]
      exact h.hSing x₀ x₁ x₂ x₃ hgen (revVertex v₂) ((weight_revVertex_sc v₂).trans hv₂)
    hS2Z := s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hQ').1 hΔ' hA1' hB1'
  }

/-- `revDirPoly` transports `SingW3SuppEq Q T` to `SingW3SuppEq (revDirPoly Q) (T.image Fin.rev)`. -/
theorem singW3SuppEq_revDirPoly {Q : MvPolynomial (Vertex 4) K} {T : Finset (Fin 4)}
    (hT : SingW3SuppEq Q T) : SingW3SuppEq (revDirPoly Q) (T.image Fin.rev) := by
  intro q
  rw [clearedGradX_revDirPoly, revVertex_lagW3, hT q.rev]
  constructor
  · intro hmem
    exact Finset.mem_image.mpr ⟨q.rev, hmem, Fin.rev_rev q⟩
  · intro hmem
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hmem
    rw [← hpq, Fin.rev_rev]
    exact hp

/-! ### 2. `hW123` Instantiation, `wronskian0` Sum & Generic Point Extraction -/

private theorem sum_vertex4_split_sc {M : Type*} [AddCommMonoid M] (f : Vertex 4 → M) :
    ∑ v : Vertex 4, f v =
      f bot4V + (∑ p : Fin 4, f (singV p)) + (∑ r : Fin 6, f (w2V r)) +
        (∑ q : Fin 4, f (lagW3 q)) + f top4V := by
  have huniv : (Finset.univ : Finset (Vertex 4)) =
      {bot4V, singV 0, singV 1, singV 2, singV 3,
       w2V 0, w2V 1, w2V 2, w2V 3, w2V 4, w2V 5,
       lagW3 0, lagW3 1, lagW3 2, lagW3 3, top4V} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_four]
  ac_rfl

private theorem vertex4_cases_sc :
    ∀ v : Vertex 4, v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ r : Fin 6, v = w2V r) ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
  decide

private theorem singV_ne_top4V_sc : ∀ p : Fin 4, singV p ≠ top4V := by decide
private theorem w2V_ne_top4V_sc : ∀ r : Fin 6, w2V r ≠ top4V := by decide
private theorem lagW3_ne_top4V_sc : ∀ q : Fin 4, lagW3 q ≠ top4V := by decide

/-- Direct instantiation of `hW123` from `tauUp_layB_lagW3_eq_sum_splitProfX` and
`eval_pderiv_bot4V_splitProfX_eq_zero`: no `FlatBot` assumption is needed. -/
theorem tauUp_layB_lagW3_eq_w123_of_splitProfX {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p)) +
      ∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r)) +
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hα hA η i q, sum_vertex4_split_sc]
  have hbot : eval (splitProfX Q x) (pderiv bot4V Q) = 0 :=
    eval_pderiv_bot4V_splitProfX_eq_zero hMA hα
  have hbot_term : (if bot4V = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv bot4V Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false bot4V)) = 0 := by
    rw [hbot]; simp
  have htop_term : (if top4V = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv top4V Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false top4V)) = 0 := by
    simp
  rw [hbot_term, htop_term, zero_add, add_zero]
  have h1 : (∑ p : Fin 4, if singV p = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p))) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p)) :=
    Finset.sum_congr rfl fun p _ ↦ if_neg (singV_ne_top4V_sc p)
  have h2 : (∑ r : Fin 6, if w2V r = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r))) =
      ∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r)) :=
    Finset.sum_congr rfl fun r _ ↦ if_neg (w2V_ne_top4V_sc r)
  have h3 : (∑ p : Fin 4, if lagW3 p = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p))) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    Finset.sum_congr rfl fun p _ ↦ if_neg (lagW3_ne_top4V_sc p)
  rw [h1, h2, h3]

/-- From `wronskian0 Q = 0`, the four normalized `W₁` gradient entries sum to `0`. -/
theorem sum_norm_w1_eq_zero_of_wronskian0 {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    let c : Fin 4 → K := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)
    c 0 + c 1 + c 2 + c 3 = 0 := by
  have hw := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα
  rw [hW0, map_zero, mul_zero] at hw
  have hsum0 : ∑ k : Fin 4, eval (splitProfX Q x) (pderiv (singV k) Q) = 0 :=
    (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hα)
  rw [Fin.sum_univ_four] at hsum0
  dsimp only
  have hcomb :
      (-eval (splitProfX Q x) (pderiv (singV 0) Q) / eval x (allDegA Q)) +
      (-eval (splitProfX Q x) (pderiv (singV 1) Q) / eval x (allDegA Q)) +
      (-eval (splitProfX Q x) (pderiv (singV 2) Q) / eval x (allDegA Q)) +
      (-eval (splitProfX Q x) (pderiv (singV 3) Q) / eval x (allDegA Q)) =
      -(eval (splitProfX Q x) (pderiv (singV 0) Q) +
        eval (splitProfX Q x) (pderiv (singV 1) Q) +
        eval (splitProfX Q x) (pderiv (singV 2) Q) +
        eval (splitProfX Q x) (pderiv (singV 3) Q)) / eval x (allDegA Q) := by ring
  rw [hcomb, hsum0, neg_zero, zero_div]

private theorem allDegA_ne_zero_of_alpha_ne_zero_sc {P : MvPolynomial (Vertex 4) K}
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

/-- `clearedGradX Q bot4V = 0` unconditionally whenever `IsMultiAffine Q` and `allDegAlpha Q ≠ 0`
(no `splitRegPoly ≠ 0` needed!). -/
theorem clearedGradX_bot4V_eq_zero_of_alpha [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) :
    clearedGradX Q bot4V = 0 := by
  have hα4_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun x hx ↦ ?_
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hx
  rw [eval_clearedGradX Q bot4V x hx, eval_pderiv_bot4V_splitProfX_eq_zero hMA hx, mul_zero]

/-- Generic point `x : Fin 4 → K` simultaneously satisfying `eval (midTriple x) (allDegAlpha Q) ≠ 0`,
`eval x (allDegA Q) ≠ 0`, `Dr ≠ 0`, nonvanishing of `eval (splitProfX Q x) (pderiv v Q)` on any
finite set `S_nz` of nonzero `clearedGradX Q v`, and vanishing wherever `clearedGradX Q v = 0`. -/
theorem exists_generic_x_of_sing [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (S_nz : Finset (Vertex 4)) (hS_nz : ∀ v ∈ S_nz, clearedGradX Q v ≠ 0) :
    ∃ x : Fin 4 → K,
      eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧
      eval x (allDegA Q) ≠ 0 ∧
      homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0 ∧
      (∀ v ∈ S_nz, eval (splitProfX Q x) (pderiv v Q) ≠ 0) ∧
      (∀ v : Vertex 4, clearedGradX Q v = 0 → eval (splitProfX Q x) (pderiv v Q) = 0) := by
  classical
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hC
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero_sc hα
  have hα4_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hDp4_ne : rename Fin.succ Dp ≠ 0 := fun h0 ↦
    hDp_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hprod_ne : (∏ v ∈ S_nz, clearedGradX Q v) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS_nz
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha Q) * allDegA Q * rename Fin.succ Dp * ∏ v ∈ S_nz, clearedGradX Q v
  have hP_ne : P_nz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hDp4_ne) hprod_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, map_prod, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hαx, hAx⟩, hDpx⟩, hprodx⟩ := hx
  refine ⟨x, hαx, hAx, hDp_spec (midTriple x) hDpx, ?_, ?_⟩
  · intro v hv
    have hvx : eval x (clearedGradX Q v) ≠ 0 := Finset.prod_ne_zero_iff.mp hprodx v hv
    rw [eval_clearedGradX Q v x hαx] at hvx
    exact right_ne_zero_of_mul hvx
  · intro v hv0
    have hev := eval_clearedGradX Q v x hαx
    rw [hv0, map_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)

/-! ### 3. Kernel-Wired Discharges of Committed `.olean` Theorems -/

/-- **Committed `.olean` Discharge #1 (All-`W₃`):**
wires `World2S2ZSparseAllW3.false_of_allW3_of_sing` directly into `SingData Q` whenever
`∀ q : Fin 4, clearedGradX Q (lagW3 q) ≠ 0`. -/
theorem false_of_singData_allW3 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hg : ∀ q : Fin 4, clearedGradX Q (lagW3 q) ≠ 0) :
    False := by
  classical
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  let S_nz : Finset (Vertex 4) := Finset.univ.image lagW3
  have hS_nz : ∀ v ∈ S_nz, clearedGradX Q v ≠ 0 := by
    intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact hg q
  obtain ⟨x, hαx, hAx, hDr_ne, hnz, _⟩ := exists_generic_x_of_sing h.hQ h.hα S_nz hS_nz
  refine false_of_allW3_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1 h.hSing
    hαx hAx hDr_ne
    (c := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q))
    (a := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q))
    (g := fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q))
    (fun q ↦ div_ne_zero (neg_ne_zero.mpr (hnz (lagW3 q) (Finset.mem_image_of_mem lagW3 (Finset.mem_univ q)))) hAx)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **Committed `.olean` Discharge #2 (Full-Support `W₁`-Only):**
wires `World2S2ZSparseW1.false_of_w1Only_of_sing` directly into `SingData Q` whenever
`W₃ = 0`, `W₂ = 0`, and `∀ p : Fin 4, clearedGradX Q (singV p) ≠ 0`. -/
theorem false_of_singData_w1Only_full [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hg0 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (ha0 : ∀ r : Fin 6, clearedGradX Q (w2V r) = 0)
    (hc : ∀ p : Fin 4, clearedGradX Q (singV p) ≠ 0) :
    False := by
  classical
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  let S_nz : Finset (Vertex 4) := Finset.univ.image singV
  have hS_nz : ∀ v ∈ S_nz, clearedGradX Q v ≠ 0 := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact hc p
  obtain ⟨x, hαx, hAx, hDr_ne, hnz, hz⟩ := exists_generic_x_of_sing h.hQ h.hα S_nz hS_nz
  have hW1 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
          η (Fin.insertNth (i.succAbove q) false (singV p)) := by
    intro η i q
    rw [tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx η i q]
    have ha_sum : (∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hz (w2V r) (ha0 r)]; simp
    have hg_sum : (∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p))) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hz (lagW3 p) (hg0 p)]; simp
    rw [ha_sum, hg_sum, add_zero, add_zero]
  refine false_of_w1Only_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1 h.hSing
    hαx hAx hDr_ne
    (g := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q))
    (fun p ↦ div_ne_zero (neg_ne_zero.mpr (hnz (singV p) (Finset.mem_image_of_mem singV (Finset.mem_univ p)))) hAx)
    (sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx)
    hW1

/-! ### 4. Exhaustive `Finset (Fin 4)` Orbit Partition & Main Cover Theorem -/

private theorem fin4_card3_cases_sc :
    ∀ U : Finset (Fin 4), U.card = 3 →
      U = {0, 2, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = {0, 1, 2} := by
  decide

private theorem fin4_card2_cases_sc :
    ∀ U : Finset (Fin 4), U.card = 2 →
      U = {0, 1} ∨ U = {2, 3} ∨ U = {0, 2} ∨ U = {1, 3} ∨ U = {0, 3} ∨ U = {1, 2} := by
  decide

private theorem fin4_card1_cases_sc :
    ∀ U : Finset (Fin 4), U.card = 1 →
      U = {0} ∨ U = {3} ∨ U = {1} ∨ U = {2} := by
  decide

/-- **Kernel-Checked Cover Theorem for `Sing` (`HypWorldIIS2FifthSingPerturbed K`):**
reduces `HypWorldIIS2FifthSingPerturbed K` directly to the exact open support strata
(all-`W₃` `{0,1,2,3}` and full-support `W₁`-only are ALREADY discharged above via committed
`.olean` theorems):
- 2 open `|W₃| = 3` orbits (`{0,2,3}`, `{1,2,3}`),
- 4 open `|W₃| = 2` orbits (`{0,1}`, `{0,2}`, `{0,3}`, `{1,2}`),
- 2 open `|W₃| = 1` orbits (`{0}`, `{1}`),
- 1 open `|W₃| = 0, G ≠ 0` residual (`W₂ ≠ 0` or strict partial `W₁`-only),
- 1 open `G ≡ 0` stratum (Lane `J_c`). -/
theorem hypWorldIIS2FifthSingPerturbed_of_open_orbits [IsAlgClosed K] [CharZero K]
    (h023 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2, 3} → False)
    (h123 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2, 3} → False)
    (h01 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 1} → False)
    (h02 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} → False)
    (h03 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} → False)
    (h12 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} → False)
    (h0 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0} → False)
    (h1 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1} → False)
    (hW3ZeroNonzero : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) →
      ((∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0) ∨
        ((∀ r : Fin 6, clearedGradX Q (w2V r) = 0) ∧
          (∃ p₁ : Fin 4, clearedGradX Q (singV p₁) ≠ 0) ∧
          (∃ p₀ : Fin 4, clearedGradX Q (singV p₀) = 0))) →
      False)
    (hZeroGrad : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) → False) :
    HypWorldIIS2FifthSingPerturbed K := by
  classical
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing hS2Z
  let h : SingData Q := ⟨hQ, hα, hΔ, hW0, hW0R, hα1, hA1, hB1, hSing, hS2Z⟩
  let T : Finset (Fin 4) := Finset.univ.filter fun q : Fin 4 ↦ clearedGradX Q (lagW3 q) ≠ 0
  have hT : SingW3SuppEq Q T := fun q ↦ by simp [T]
  have hle : T.card ≤ 4 := by
    have := Finset.card_le_univ T
    simpa using this
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 by omega) with
    hc0 | hc1 | hc2 | hc3 | hc4
  · -- `|T| = 0`: `W₃ = 0`
    have hg0 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0 := by
      intro q
      by_contra hne
      have hmem : q ∈ T := (hT q).mp hne
      rw [Finset.card_eq_zero.mp hc0] at hmem
      exact Finset.notMem_empty q hmem
    by_cases hG0 : ∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0
    · exact hZeroGrad Q h hG0
    · by_cases ha : ∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0
      · exact hW3ZeroNonzero Q h hg0 (Or.inl ha)
      · push Not at ha
        have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
        have hbot0 : clearedGradX Q bot4V = 0 := clearedGradX_bot4V_eq_zero_of_alpha hMA hα
        have hex_c : ∃ p₁ : Fin 4, clearedGradX Q (singV p₁) ≠ 0 := by
          by_contra hno; push Not at hno
          apply hG0
          intro v hv
          rcases vertex4_cases_sc v with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨q, rfl⟩ | rfl
          · exact hbot0
          · exact hno p
          · exact ha r
          · exact hg0 q
          · exact absurd rfl hv
        by_cases hc_all : ∀ p : Fin 4, clearedGradX Q (singV p) ≠ 0
        · exact false_of_singData_w1Only_full h hg0 ha hc_all
        · push Not at hc_all
          exact hW3ZeroNonzero Q h hg0 (Or.inr ⟨ha, hex_c, hc_all⟩)
  · -- `|T| = 1`: 2 `revDirPoly` orbits `{0}`, `{1}`
    rcases fin4_card1_cases_sc T hc1 with hEq | hEq | hEq | hEq
    · exact h0 Q h (hEq ▸ hT)
    · refine h0 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({3} : Finset (Fin 4)).image Fin.rev = {0} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h1 Q h (hEq ▸ hT)
    · refine h1 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({2} : Finset (Fin 4)).image Fin.rev = {1} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
  · -- `|T| = 2`: 4 `revDirPoly` orbits `{0,1}`, `{0,2}`, `{0,3}`, `{1,2}`
    rcases fin4_card2_cases_sc T hc2 with hEq | hEq | hEq | hEq | hEq | hEq
    · exact h01 Q h (hEq ▸ hT)
    · refine h01 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({2, 3} : Finset (Fin 4)).image Fin.rev = {0, 1} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h02 Q h (hEq ▸ hT)
    · refine h02 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h03 Q h (hEq ▸ hT)
    · exact h12 Q h (hEq ▸ hT)
  · -- `|T| = 3`: 2 `revDirPoly` orbits `{0,2,3}`, `{1,2,3}`
    rcases fin4_card3_cases_sc T hc3 with hEq | hEq | hEq | hEq
    · exact h023 Q h (hEq ▸ hT)
    · refine h023 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({0, 1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2, 3} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h123 Q h (hEq ▸ hT)
    · refine h123 (revDirPoly Q) (singData_revDirPoly h) ?_
      have himg : ({0, 1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2, 3} := by decide
      rw [← himg]; exact singW3SuppEq_revDirPoly (hEq ▸ hT)
  · -- `|T| = 4`: ALL-`W₃` DISCHARGED by `World2S2ZSparseAllW3.false_of_allW3_of_sing`!
    have hTun : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hc4)
    exact false_of_singData_allW3 h fun q ↦ (hT q).mpr (by rw [hTun]; exact Finset.mem_univ q)

/-- Direct corollary closing `HypWorldIIS2FifthSing K` from the same exact open strata. -/
theorem hypWorldIIS2FifthSing_of_open_orbits [IsAlgClosed K] [CharZero K]
    (h023 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2, 3} → False)
    (h123 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2, 3} → False)
    (h01 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 1} → False)
    (h02 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} → False)
    (h03 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} → False)
    (h12 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} → False)
    (h0 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0} → False)
    (h1 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1} → False)
    (hW3ZeroNonzero : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) →
      ((∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0) ∨
        ((∀ r : Fin 6, clearedGradX Q (w2V r) = 0) ∧
          (∃ p₁ : Fin 4, clearedGradX Q (singV p₁) ≠ 0) ∧
          (∃ p₀ : Fin 4, clearedGradX Q (singV p₀) = 0))) →
      False)
    (hZeroGrad : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) → False) :
    HypWorldIIS2FifthSing K :=
  hypWorldIIS2FifthSing_of_perturbed
    (hypWorldIIS2FifthSingPerturbed_of_open_orbits
      h023 h123 h01 h02 h03 h12 h0 h1 hW3ZeroNonzero hZeroGrad)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
