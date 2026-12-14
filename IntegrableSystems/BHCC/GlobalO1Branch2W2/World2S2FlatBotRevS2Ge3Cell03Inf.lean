/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3PairTranscendence
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2Survivors

/-!
# The DPV cell `{0,3}` at infinity: dominance of the faces `0` and `4`, and three closures

For a `DoublePoleVanishData` polynomial `Q` in the cell `W3SuppEq Q {0,3}` (`R = complementPoly Q`)
with `r = globalMinOrderBT ≥ 2`, the bottom-at-infinity profiles `Ψ_0` and `Ψ_4` of `R` are
dominant: the private triples of face `0` (resp. `4`) sit at the slot `lagW3 0` (resp. `lagW3 3`) of
the lower faces (`spaDualIdx 0 k = 0`, `spaDualIdx 4 k = 3`), where the off-pole gradient of `R` is
nonzero. No hypothesis on the `W₂` gradients is used, so everything here applies to the open cell
`O1DPVCell03A0` and also to its closed part `a ≠ 0`.

## Main results

* `infFaceDominant_of_w3SuppEq_03`: `Ψ_0` and `Ψ_4` are dominant (`r ≥ 2`).
* `false_of_dpv_cell03_ttWr_face0`, `false_of_dpv_cell03_ttWr_face4`, `false_of_dpv_cell03_ttWr`:
  the private-bottom closure. If the lower top `-c10/c11` of `R` does not depend on `X_{singV 0}`,
  or does not depend on `X_{singV 3}`, the cell is empty (`r ≥ 2`).
* `false_of_dpv_cell03_pairDerivations`: pair transcendence for the pair `(0, 4)`. A polynomial of
  the cell admits no `PairDerivations (complementPoly Q) 0 4` (`r ≥ 2`).
* `false_of_w3SuppEq_03_r_ge_3_of_bit3`, `false_of_w3SuppEq_03_r_ge_3_of_bit0`,
  `false_of_w3SuppEq_03_r_ge_3_of_bit`: Theorem B (`false_of_spa_of_isolated_face`) in the cell
  `{0,3}` at `r ≥ 3`: if some middle vertex `u` with `u 3 = false` or `u 0 = false` carries a
  nonzero cleared gradient of `Q`, the cell is empty. What remains at `r ≥ 3` is the support
  `{w2V 3, lagW3 1, lagW3 2}` for the middle gradient of `Q`: the six residual patterns
  `T_Q ∈ {{1}, {2}, {1,2}}`, `A_Q ⊆ {3}` of `scripts/cas/o1-r3-dpv/results/residuals.txt`.
* `dpvCell03A0_of_residual`: the open cell `O1DPVCell03A0` follows from its two residual parts
  `r = 2` and `r ≥ 3`, each with every kernel-checked restriction of this file and of the
  `r = 2` files (`gUniv = 0` and not a survivor at Zariski-dense `x`, for `Q` and for
  `revDirPoly Q`) as an extra hypothesis.

The cell is **not** closed here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. Dominance of the faces `0` and `4` -/

theorem spaDualIdx_zero_mem_03 : ∀ k : Fin 4, spaDualIdx 0 k ∈ ({0, 3} : Finset (Fin 4)) := by
  decide

theorem spaDualIdx_four_mem_03 : ∀ k : Fin 4, spaDualIdx 4 k ∈ ({0, 3} : Finset (Fin 4)) := by
  decide

/-- **Dominance in the cell `{0,3}`.** For a DPV polynomial `Q` in the cell `W3SuppEq Q {0,3}`
with `r ≥ 2`, the faces `0` and `4` of `R = complementPoly Q` at infinity are dominant. No
hypothesis on the `W₂` gradients. -/
theorem infFaceDominant_of_w3SuppEq_03 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) {i : Fin 5} (hi : i = 0 ∨ i = 4) :
    InfFaceDominant (polyFn (complementPoly Q)) i := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := by rw [allDegDisc_complementPoly, h.hΔ, map_zero]
  have hren_ne {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_all : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * ∏ q ∈ ({0, 3} : Finset (Fin 4)), clearedGradX R (lagW3 q)
  have hP_all : P_all ≠ 0 :=
    mul_ne_zero (hren_ne hαR) (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q).mpr hq)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_all
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_all, map_mul, map_prod, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hgx⟩ := hx
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _
  refine infFaceDominant_of_offPoleGrad hMAR i hαx fun k ↦ ?_
  have hk : spaDualIdx i k ∈ ({0, 3} : Finset (Fin 4)) := by
    rcases hi with rfl | rfl
    · exact spaDualIdx_zero_mem_03 k
    · exact spaDualIdx_four_mem_03 k
  exact offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero hMAR hΔR hαx hV
    (c123_lagW3_ne_bot _) (c123_lagW3_ne_top _)
    (Finset.prod_ne_zero_iff.mp hgx _ hk)

/-! ### 2. The private-bottom closure -/

/-- **Face 0.** A DPV polynomial in the cell `{0,3}` with `r ≥ 2` whose lower top `-c10/c11` of
`R = complementPoly Q` does not depend on `singV 0` does not exist. -/
theorem false_of_dpv_cell03_ttWr_face0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) (hW : ttWr (complementPoly Q) (singV 0) = 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hMA : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  refine false_of_dpv_infCommonField h
    ⟨{0, 4}, nonTop4 \ {bot4V}, bot4V, c123_top_not_mem, by decide, fun h ↦ h.2 rfl, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inl rfl)
    · rw [Finset.mem_singleton.mp hk]
      exact infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inr rfl)
  · exact infCommonField_of_ttWr_eq_zero hMA (i := 0) (j := 4) (by decide)
      (infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inl rfl))
      fun m hm ↦ by rw [sigW_zero m hm]; exact hW

/-- **Face 4.** The same with `singV 3`. -/
theorem false_of_dpv_cell03_ttWr_face4 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) (hW : ttWr (complementPoly Q) (singV 3) = 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hMA : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  refine false_of_dpv_infCommonField h
    ⟨{4, 0}, nonTop4 \ {bot4V}, bot4V, c123_top_not_mem, by decide, fun h ↦ h.2 rfl, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inr rfl)
    · rw [Finset.mem_singleton.mp hk]
      exact infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inl rfl)
  · exact infCommonField_of_ttWr_eq_zero hMA (i := 4) (j := 0) (by decide)
      (infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inr rfl))
      fun m hm ↦ by rw [sigW_four m hm]; exact hW

/-- **The private-bottom closure of the cell `{0,3}`** (`r ≥ 2`): the lower top of
`R = complementPoly Q` depends on `singV 0` and on `singV 3`. -/
theorem false_of_dpv_cell03_ttWr [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hW : ttWr (complementPoly Q) (singV 0) = 0 ∨ ttWr (complementPoly Q) (singV 3) = 0) :
    False := by
  rcases hW with hW | hW
  · exact false_of_dpv_cell03_ttWr_face0 h hT hr hW
  · exact false_of_dpv_cell03_ttWr_face4 h hT hr hW

/-! ### 3. Pair transcendence for the pair `(0, 4)` -/

/-- **PT in the DPV cell `{0,3}`, pair `(0, 4)`.** For a DPV polynomial `Q` in the cell
`W3SuppEq Q {0,3}` with `r ≥ 2` and `R = complementPoly Q`, the generic bottoms `b_0, b_4` admit no
pair of derivations of `A_g` killing the middle values of the faces `0` and `4` and acting
nonsingularly on them. -/
theorem false_of_dpv_cell03_pairDerivations [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hPD : PairDerivations (complementPoly Q) 0 4) : False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact false_of_pairDerivations_of_dominant (dpvCandR h)
    (infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inl rfl))
    (infFaceDominant_of_w3SuppEq_03 h hT hr (Or.inr rfl)) hPD

/-! ### 4. Theorem B in the cell `{0,3}` at `r ≥ 3` -/

/-- **Cell `{0,3}`, `r ≥ 3`, face `4` isolated.** If some middle vertex `u` with `u 3 = false` has
a nonzero cleared gradient of `Q`, then `False`. -/
theorem false_of_w3SuppEq_03_r_ge_3_of_bit3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {u : Vertex 4} (hub : u ≠ bot4V) (hut : u ≠ top4V) (hu3 : u 3 = false)
    (hgu : clearedGradX Q u ≠ 0) : False := by
  refine false_of_spa_of_isolated_face h hr3 (e := 4) (j := 0) (by decide)
    (fun q ↦ (hT _).mpr (spaDualIdx_four_mem_03 q))
    (fun q ↦ (hT _).mpr (spaDualIdx_zero_mem_03 q))
    (fun _ ↦ vertexComplement u) (fun m hm ↦ ⟨?_, ?_, ?_, ?_⟩)
  · exact fun hc ↦ hut ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) u hc)
  · exact fun hc ↦ hub ((by decide : ∀ w : Vertex 4, vertexComplement w = top4V → w = bot4V) u hc)
  · exact (by decide : ∀ (m : Fin 5) (w : Vertex 4), m ≠ 4 → w 3 = false →
      (Fin.insertNth m false (vertexComplement w) : Vertex 5) 4 = true) m u hm hu3
  · rw [vertexComplement_involutive]; exact hgu

/-- **Cell `{0,3}`, `r ≥ 3`, face `0` isolated.** If some middle vertex `u` with `u 0 = false` has
a nonzero cleared gradient of `Q`, then `False`. -/
theorem false_of_w3SuppEq_03_r_ge_3_of_bit0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {u : Vertex 4} (hub : u ≠ bot4V) (hut : u ≠ top4V) (hu0 : u 0 = false)
    (hgu : clearedGradX Q u ≠ 0) : False := by
  refine false_of_spa_of_isolated_face h hr3 (e := 0) (j := 4) (by decide)
    (fun q ↦ (hT _).mpr (spaDualIdx_zero_mem_03 q))
    (fun q ↦ (hT _).mpr (spaDualIdx_four_mem_03 q))
    (fun _ ↦ vertexComplement u) (fun m hm ↦ ⟨?_, ?_, ?_, ?_⟩)
  · exact fun hc ↦ hut ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) u hc)
  · exact fun hc ↦ hub ((by decide : ∀ w : Vertex 4, vertexComplement w = top4V → w = bot4V) u hc)
  · exact (by decide : ∀ (m : Fin 5) (w : Vertex 4), m ≠ 0 → w 0 = false →
      (Fin.insertNth m false (vertexComplement w) : Vertex 5) 0 = true) m u hm hu0
  · rw [vertexComplement_involutive]; exact hgu

/-- **Cell `{0,3}`, `r ≥ 3`: the support of the middle gradient of `Q`.** Every middle vertex `u`
with `u 0 = false` or `u 3 = false` has zero cleared gradient of `Q`. The remaining middle
vertices are `w2V 3 = 1001`, `lagW3 1 = 1011` and `lagW3 2 = 1101`. -/
theorem clearedGradX_eq_zero_of_w3SuppEq_03_r_ge_3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {u : Vertex 4} (hub : u ≠ bot4V) (hut : u ≠ top4V) (hu : u 0 = false ∨ u 3 = false) :
    clearedGradX Q u = 0 := by
  by_contra hgu
  rcases hu with hu | hu
  · exact false_of_w3SuppEq_03_r_ge_3_of_bit0 h hT hr3 hub hut hu hgu
  · exact false_of_w3SuppEq_03_r_ge_3_of_bit3 h hT hr3 hub hut hu hgu

/-! ### 5. The open cell `O1DPVCell03A0` reduced to its residual -/

/-- **The open cell `{0,3}`, `a = 0` (`O1DPVCell03A0`) reduced to its residual.** The cell follows
from its `r = 2` part and its `r ≥ 3` part, where each part may assume every restriction proved
in the library:
* (both) the lower top `-c10/c11` of `R = complementPoly Q` depends on `singV 0` and on `singV 3`,
  and `PairDerivations R 0 4` fails;
* (`r = 2`) for every nonzero `F` there is `x` off `F = 0` where the tangent-cone data of `R` lie on
  `gUniv = 0` and outside the survivor families, and the same for `revDirPoly Q`;
* (`r ≥ 3`) the cleared gradient of `Q` vanishes at every middle vertex `u` with `u 0 = false` or
  `u 3 = false` (so its support is inside `{w2V 3, lagW3 1, lagW3 2}`). -/
theorem dpvCell03A0_of_residual [IsAlgClosed K] [CharZero K]
    (hr2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → globalMinOrderBT (dpvCandR h) = 2 →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
        ttWr (complementPoly Q) (singV 0) ≠ 0 → ttWr (complementPoly Q) (singV 3) ≠ 0 →
        ¬ PairDerivations (complementPoly Q) 0 4 →
        (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
          (thetaDataOf (complementPoly Q) x).gUniv = 0 ∧
          ¬ (thetaDataOf (complementPoly Q) x).Survivor) →
        (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
          (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv = 0 ∧
          ¬ (thetaDataOf (complementPoly (revDirPoly Q)) x).Survivor) → False)
    (hr3 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
        ttWr (complementPoly Q) (singV 0) ≠ 0 → ttWr (complementPoly Q) (singV 3) ≠ 0 →
        ¬ PairDerivations (complementPoly Q) 0 4 →
        (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 0 = false ∨ u 3 = false →
          clearedGradX Q u = 0) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) → False := by
  intro Q h hT hr ha
  have hW0 : ttWr (complementPoly Q) (singV 0) ≠ 0 := fun hW ↦
    false_of_dpv_cell03_ttWr_face0 h hT hr hW
  have hW3 : ttWr (complementPoly Q) (singV 3) ≠ 0 := fun hW ↦
    false_of_dpv_cell03_ttWr_face4 h hT hr hW
  have hPD : ¬ PairDerivations (complementPoly Q) 0 4 := fun hPD ↦
    false_of_dpv_cell03_pairDerivations h hT hr hPD
  rcases (show globalMinOrderBT (dpvCandR h) = 2 ∨ 3 ≤ globalMinOrderBT (dpvCandR h) by omega)
    with h2 | h3
  · refine hr2 Q h hT h2 ha hW0 hW3 hPD (fun F hF ↦ ?_) (fun F hF ↦ ?_)
    · by_contra hc
      push Not at hc
      refine false_of_dpvR2_cell03A0_gUniv_or_survivor h hT h2 ⟨F, hF, fun x hx ↦ ?_⟩
      by_cases hg : (thetaDataOf (complementPoly Q) x).gUniv = 0
      · exact Or.inr (hc x hx hg)
      · exact Or.inl hg
    · by_contra hc
      push Not at hc
      refine false_of_dpvR2_gUniv_or_survivor_of_three_mem (doublePoleVanishData_revDirPoly h)
        (w3SuppEq_revDirPoly hT) (Finset.mem_image.2 ⟨0, by decide, by decide⟩)
        (globalMinOrderBT_dpvCandR_revDirPoly h h2) ⟨F, hF, fun x hx ↦ ?_⟩
      by_cases hg : (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv = 0
      · exact Or.inr (hc x hx hg)
      · exact Or.inl hg
  · exact hr3 Q h hT h3 ha hW0 hW3 hPD fun u hub hut hu ↦
      clearedGradX_eq_zero_of_w3SuppEq_03_r_ge_3 h hT h3 hub hut hu

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
