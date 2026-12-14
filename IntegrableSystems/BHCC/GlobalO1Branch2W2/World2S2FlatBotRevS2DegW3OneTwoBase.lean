module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Zero
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotN
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2BoundaryGlobal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2

/-!
# World II, Subcase S2, `DoublePoleVanish`: Foundation for `|supp(G_R[W₃])| ∈ {1, 2}` (`World2S2FlatBotRevS2DegW3OneTwoBase`)

Self-contained pure-kernel foundation (`[propext, Classical.choice, Quot.sound]`, zero `sorry`) for
closing the `|supp(G_R[W₃])| ∈ {1, 2}` strata inside `HypWorldIIS2DoublePoleVanish K`:

1. **`revDirPoly` Transport & Exact 6-Orbit Reduction (`Section 1`):**
   - `doublePoleVanish_revDirPoly`: `revDirPoly` preserves every hypothesis of
     `HypWorldIIS2DoublePoleVanish K` (including `S2ZClosureBlockedPerturbed` on both `Q` and
     `complementPoly Q`, recovered via `s2ZClosureBlockedPerturbed_of_S2`).
   - `false_of_doublePoleVanish_w3_card_one_or_two_of_six_orbits`: reduces any `|supp(G_R[W₃])| ∈ {1, 2}`
     instance unconditionally to the 6 canonical `revDirPoly`-orbits `{0}`, `{1}`, `{0, 3}`, `{0, 2}`,
     `{0, 1}`, and `{1, 2}`.
2. **Fifth-Slot Pole-`W₂` Constraints & Unconditional `r ≥ 2` (`Section 2`):**
   - `clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha`: upgrades
     `clearedGradX_lagW3_eq_zero_of_topSlotPropAt` to work in S2 (requiring only `allDegAlpha P ≠ 0`,
     NOT `splitRegPoly P ≠ 0`, which vanishes in S2!).
   - `layeredGradG_w2_eq_zero_of_g12_ne_zero`: proves that `clearedGradX R (lagW3 1) ≠ 0 ∧
     clearedGradX R (lagW3 2) ≠ 0` forces `layeredGradG R x₀ x₁ x₂ x₃ v = 0` for EVERY weight-2
     vertex `v` at EVERY generic pole triple (completely eliminating `a_pole ≠ 0` on `Tg = {1, 2}`!).
   - `two_le_globalMinOrderBT_of_layeredGradG_w2_zero`: whenever `layeredGradG R` vanishes on `W₂`
     at all generic pole triples (in particular on ALL of `Tg = {1, 2}`, and whenever `|Ta| ≤ 1`),
     the minimal vanishing order of `botTopDisc R` along `midProf` is at least `2`.
3. **`S`-Parameterized `W₂ ∪ W₃` `kerImgClosure` Engine (`Section 3`):**
   - Generalizes the `AllW3Sub1a` `A10Mat`/`A10MatInv`/`T10`/`vw2Vec`/`w1Lift` lemmas from
     `Finset.univ` (`∀ q, g q ≠ 0`) to ANY subset `S : Finset (Fin 5)` of faces whose `A10MatInv`
     denominators are nonzero (`FaceInv g i`, e.g. `S = {0, 4}` for `Tg = {0, 3}` and `S = {0, 1}`
     for `Tg = {0, 1}`).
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

/-! ### Section 1: `revDirPoly` Transport & Exact 6-Orbit Reduction -/

private theorem allDegAlpha_rev_ne_d12 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_d12 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem allDegA_ne_zero_of_alpha_ne_zero_d12 {P : MvPolynomial (Vertex 4) K}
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

/-- Package of all hypotheses of `HypWorldIIS2DoublePoleVanish K` for a polynomial `Q`. -/
structure DoublePoleVanishData (Q : MvPolynomial (Vertex 4) K) : Prop where
  hQ : IsBHCCPoly Q
  hα : allDegAlpha Q ≠ 0
  hΔ : allDegDisc Q = 0
  hW0 : wronskian0 Q = 0
  hW0R : wronskian0 (complementPoly Q) = 0
  hα1 : clearedAlpha1 Q = 0
  hA1 : clearedA1 Q = 0
  hB1 : clearedB1 Q = 0
  hα1R : clearedAlpha1 (complementPoly Q) = 0
  hA1R : clearedA1 (complementPoly Q) = 0
  hB1R : clearedB1 (complementPoly Q) = 0
  hW2Q : wronskian2 Q ≠ 0
  hW2R : wronskian2 (complementPoly Q) ≠ 0
  hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0
  hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
    topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0
  hS2ZQ : S2ZClosureBlockedPerturbed Q
  hS2ZR : S2ZClosureBlockedPerturbed (complementPoly Q)

/-- **`revDirPoly` transport of `DoublePoleVanishData`:** reverses all 4 cube axes simultaneously,
mapping `clearedGradX (complementPoly Q) (lagW3 q)` to
`clearedGradX (complementPoly (revDirPoly Q)) (lagW3 q.rev)`. -/
theorem doublePoleVanishData_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    DoublePoleVanishData (revDirPoly Q) := by
  have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly h.hQ
  have hR' : IsBHCCPoly (complementPoly (revDirPoly Q)) := isBHCCPoly_complementPoly_iff.mpr hQ'
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, h.hΔ]
  have hA1' : clearedA1 (revDirPoly Q) = 0 := by rw [clearedA1_revDirPoly, h.hA1]
  have hB1' : clearedB1 (revDirPoly Q) = 0 := by rw [clearedB1_revDirPoly, h.hB1]
  have hA1R' : clearedA1 (complementPoly (revDirPoly Q)) = 0 := by
    rw [complementPoly_revDirPoly, clearedA1_revDirPoly, h.hA1R]
  have hB1R' : clearedB1 (complementPoly (revDirPoly Q)) = 0 := by
    rw [complementPoly_revDirPoly, clearedB1_revDirPoly, h.hB1R]
  exact {
    hQ := hQ'
    hα := by rw [allDegAlpha_revDirPoly]; exact h.hα
    hΔ := hΔ'
    hW0 := by rw [wronskian0_revDirPoly, h.hW0]
    hW0R := by rw [wronskian0_complementPoly_revDirPoly, h.hW0R]
    hα1 := by rw [clearedAlpha1_revDirPoly, h.hα1]
    hA1 := hA1'
    hB1 := hB1'
    hα1R := by rw [complementPoly_revDirPoly, clearedAlpha1_revDirPoly, h.hα1R]
    hA1R := hA1R'
    hB1R := hB1R'
    hW2Q := by rw [wronskian2_revDirPoly]; exact h.hW2Q
    hW2R := by rw [complementPoly_revDirPoly, wronskian2_revDirPoly]; exact h.hW2R
    hvanQ := fun x₀ x₁ x₂ hg ↦ by
      rw [genericPoleTriple_revDirPoly_iff] at hg
      have hv := h.hvanQ x₀ x₁ x₂ hg
      simp only [topA_revDirPoly, topB_revDirPoly, hv.1, hv.2, map_zero, and_self]
    hvanR := fun x₀ x₁ x₂ hg ↦ by
      rw [complementPoly_revDirPoly] at hg ⊢
      rw [genericPoleTriple_revDirPoly_iff] at hg
      have hv := h.hvanR x₀ x₁ x₂ hg
      simp only [topA_revDirPoly, topB_revDirPoly, hv.1, hv.2, map_zero, and_self]
    hS2ZQ := s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hQ').1 hΔ' hA1' hB1'
    hS2ZR := s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hR').1
      (allDegDisc_rev_d12 hΔ') hA1R' hB1R'
  }

/-- Predicate that the support of `q ↦ clearedGradX (complementPoly Q) (lagW3 q)` equals `T`. -/
def W3SuppEq (Q : MvPolynomial (Vertex 4) K) (T : Finset (Fin 4)) : Prop :=
  ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0 ↔ q ∈ T

theorem w3SuppEq_revDirPoly {Q : MvPolynomial (Vertex 4) K} {T : Finset (Fin 4)}
    (hT : W3SuppEq Q T) : W3SuppEq (revDirPoly Q) (T.image Fin.rev) := by
  intro q
  rw [complementPoly_revDirPoly, clearedGradX_revDirPoly, revVertex_lagW3, hT q.rev]
  constructor
  · intro hmem
    exact Finset.mem_image.mpr ⟨q.rev, hmem, Fin.rev_rev q⟩
  · intro hmem
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hmem
    rw [← hpq, Fin.rev_rev]
    exact hp

private theorem fin4_card_one_cases (T : Finset (Fin 4)) (hcard : T.card = 1) :
    T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  fin_cases a <;> simp

private theorem fin4_card_two_cases (T : Finset (Fin 4)) (hcard : T.card = 2) :
    T = {0, 3} ∨ T = {0, 2} ∨ T = {1, 3} ∨ T = {0, 1} ∨ T = {2, 3} ∨ T = {1, 2} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- **Exact 6-orbit reduction for `|supp(G_R[W₃])| ∈ {1, 2}`:** via `revDirPoly`, closing the
six canonical supports `{0}`, `{1}`, `{0, 3}`, `{0, 2}`, `{0, 1}`, `{1, 2}` closes every
`DoublePoleVanishData Q` whose `W₃`-gradient support has cardinality `1` or `2`. -/
theorem false_of_doublePoleVanish_w3SuppEq_card_one_or_two_of_six_orbits
    [IsAlgClosed K] [CharZero K]
    (h0 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0} → False)
    (h1 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {1} → False)
    (h03 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 3} → False)
    (h02 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 2} → False)
    (h01 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 1} → False)
    (h12 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {1, 2} → False)
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    {T : Finset (Fin 4)} (hT : W3SuppEq Q T) (hcard : T.card = 1 ∨ T.card = 2) :
    False := by
  rcases hcard with hc1 | hc2
  · rcases fin4_card_one_cases T hc1 with hEq | hEq | hEq | hEq
    · exact h0 Q h (hEq ▸ hT)
    · exact h1 Q h (hEq ▸ hT)
    · refine h1 (revDirPoly Q) (doublePoleVanishData_revDirPoly h) ?_
      have himg : ({2} : Finset (Fin 4)).image Fin.rev = {1} := by decide
      rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
    · refine h0 (revDirPoly Q) (doublePoleVanishData_revDirPoly h) ?_
      have himg : ({3} : Finset (Fin 4)).image Fin.rev = {0} := by decide
      rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
  · rcases fin4_card_two_cases T hc2 with hEq | hEq | hEq | hEq | hEq | hEq
    · exact h03 Q h (hEq ▸ hT)
    · exact h02 Q h (hEq ▸ hT)
    · refine h02 (revDirPoly Q) (doublePoleVanishData_revDirPoly h) ?_
      have himg : ({1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2} := by decide
      rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h01 Q h (hEq ▸ hT)
    · refine h01 (revDirPoly Q) (doublePoleVanishData_revDirPoly h) ?_
      have himg : ({2, 3} : Finset (Fin 4)).image Fin.rev = {0, 1} := by decide
      rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
    · exact h12 Q h (hEq ▸ hT)

open scoped Classical in
/-- Filter-cardinality wrapper around `false_of_doublePoleVanish_w3SuppEq_card_one_or_two_of_six_orbits`. -/
theorem false_of_doublePoleVanish_w3_card_one_or_two_of_six_orbits
    [IsAlgClosed K] [CharZero K]
    (h0 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0} → False)
    (h1 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {1} → False)
    (h03 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 3} → False)
    (h02 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 2} → False)
    (h01 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {0, 1} → False)
    (h12 : ∀ Q : MvPolynomial (Vertex 4) K, DoublePoleVanishData Q → W3SuppEq Q {1, 2} → False)
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hcard : (Finset.univ.filter fun q : Fin 4 ↦
        clearedGradX (complementPoly Q) (lagW3 q) ≠ 0).card = 1 ∨
      (Finset.univ.filter fun q : Fin 4 ↦
        clearedGradX (complementPoly Q) (lagW3 q) ≠ 0).card = 2) :
    False :=
  false_of_doublePoleVanish_w3SuppEq_card_one_or_two_of_six_orbits h0 h1 h03 h02 h01 h12 h
    (fun q ↦ by simp) hcard

/-! ### Section 2: Fifth-Slot Pole-`W₂` Constraints & Unconditional `r ≥ 2` -/

private theorem lagW3_lagW3Idx_d12 (v : Vertex 4) (hv : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v hv; decide

private theorem topProfile_update_w3_d12 (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (n : Fin 4) (c : K) :
    topProfile x₀ x₁ x₂ (update y n c) z = update (topProfile x₀ x₁ x₂ y z) (lagW3 n) c := by
  funext v
  by_cases hv : v = lagW3 n
  · subst hv
    have hw : Cube.weight (lagW3 n) = 3 := wt_lagW3_eq3_s1a n
    have hidx : lagW3Idx (lagW3 n) = n := by revert n; decide
    simp [topProfile, hw, hidx]
  · rw [update_of_ne hv]
    unfold topProfile
    by_cases hw : Cube.weight v = 3
    · have hne : lagW3Idx v ≠ n := fun h ↦ hv (by rw [← h, lagW3_lagW3Idx_d12 v hw])
      simp [hw, update_of_ne hne]
    · simp [hw]

/-- **S2-compatible slot-independence kill:** unlike `clearedGradX_lagW3_eq_zero_of_topSlotPropAt`
(which requires `splitRegPoly P ≠ 0`, false in S2), this uses ONLY `allDegAlpha P ≠ 0`! -/
theorem clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (m : Fin 4)
    (h : ∀ p q r : K, TopSlotPropAt P p q r m) :
    clearedGradX P (lagW3 m) = 0 := by
  have hA_ne : allDegA P ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero_d12 hα
  have hα4_ne : rename Fin.succ (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  by_contra hcg_ne
  have hP_ne : rename Fin.succ (allDegAlpha P) * allDegA P * clearedGradX P (lagW3 m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hcg_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hcgx⟩ := hx
  set z : K := x4Val P x
  set y₀ : Fin 4 → K := fun _ ↦ x 3
  have hX : splitProfX P x = topProfile (x 0) (x 1) (x 2) y₀ z := by
    rw [splitProfX_eq_weightFin5, topProfile_diag]
  have hzero : z * eval y₀ (topA P (x 0) (x 1) (x 2)) + eval y₀ (topB P (x 0) (x 1) (x 2)) = 0 := by
    rw [← eval_topProfile_eq hMA, ← hX]
    exact eval_splitProfX_eq_zero hMA hΔ hαx
  have hAne : eval y₀ (topA P (x 0) (x 1) (x 2)) ≠ 0 := by
    rw [(eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
    have hx' : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
    rw [hx']; exact hAx
  have hval (c : K) : eval (update (splitProfX P x) (lagW3 m) c) P = 0 := by
    rw [hX, ← topProfile_update_w3_d12, eval_topProfile_eq hMA]
    have hs := h (x 0) (x 1) (x 2) y₀ c
    have hprod : eval y₀ (topA P (x 0) (x 1) (x 2)) *
        (z * eval (update y₀ m c) (topA P (x 0) (x 1) (x 2)) +
          eval (update y₀ m c) (topB P (x 0) (x 1) (x 2))) = 0 := by
      linear_combination hs + eval (update y₀ m c) (topA P (x 0) (x 1) (x 2)) * hzero
    exact (mul_eq_zero.mp hprod).resolve_left hAne
  have h1 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (splitProfX P x) 1
  rw [hval 1, hval 0] at h1
  have hpd0 : eval (splitProfX P x) (pderiv (lagW3 m) P) = 0 := by linear_combination -h1
  rw [eval_clearedGradX P (lagW3 m) x hαx, hpd0, mul_zero] at hcgx
  exact hcgx rfl

/-- **Unconditional `Tg = {1, 2}` pole-`W₂` vanishing:** whenever `clearedGradX R (lagW3 1) ≠ 0`
AND `clearedGradX R (lagW3 2) ≠ 0`, `layeredGradG R` vanishes identically on ALL weight-2 vertices
at EVERY `GenericPoleTriple R`! -/
theorem layeredGradG_w2_eq_zero_of_g12_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) ≠ 0)
    (hg2 : clearedGradX (complementPoly Q) (lagW3 2) ≠ 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0 := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_d12 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_d12 h.hΔ
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    rw [complementPoly_involutive]; exact h.hW0
  rcases gradZero_or_slot_one_or_slot_two hCR.multiAffine hcross hΔR hW0RR with
    hG0 | hT1 | hT2
  · exact hG0
  · exact absurd (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha
      hCR.multiAffine hαR hΔR 1 hT1) hg1
  · exact absurd (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha
      hCR.multiAffine hαR hΔR 2 hT2) hg2

private theorem v4_cases_wt_d12 (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ Cube.weight v = 2 ∨
      (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
  revert v; decide

private theorem eq_single_of_sum_eq_one_d12 {s : Vertex 4 →₀ ℕ}
    (hs1 : s.sum (fun _ e ↦ e) = 1) : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
  classical
  have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs1; simp at hs1
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
  have hvpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hvle : s v ≤ 1 := by
    rw [← hs1, Finsupp.sum]
    exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
  refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
  by_cases hw : w = v
  · subst hw; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
    by_contra hne
    have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv
      · rw [Finset.mem_singleton.mp hy]; exact hws
    have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
    rw [Finset.sum_pair (Ne.symm hw)] at h2
    have hsum : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
    omega

/-- **Unconditional `2 ≤ globalMinOrderBT` from pole-`W₂` vanishing:** inside
`DoublePoleVanishData Q`, whenever `layeredGradG (complementPoly Q)` vanishes on all weight-2
vertices at every `GenericPoleTriple`, all 16 first partials of `botTopDisc (complementPoly Q)`
vanish along `midProf`, forcing `2 ≤ globalMinOrderBT`! -/
theorem two_le_globalMinOrderBT_of_layeredGradG_w2_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hG_w2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_d12 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_d12 h.hΔ
  have hr_pos : 1 ≤ globalMinOrderBT hCR := globalMinOrderBT_pos hCR hαR hΔR
  by_contra hlt2
  have hr1 : globalMinOrderBT hCR = 1 := by omega
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hDp_ne hαR)
  simp only [map_mul, mul_ne_zero_iff] at hm
  have hDne : homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)) ≠ 0 := by
    rw [← hr1]; exact hDp_spec m hm.1
  set x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hm.2, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hm.2]; ring
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanR x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V R) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) R = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  have hG_eq (v : Vertex 4) :
      eval (midProf m) (pderiv v (botTopDisc R)) = layeredGradG R x₀_star (m 0) (m 1) (m 2) v := by
    have h1 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCR.multiAffine
      x₀_star (m 0) (m 1) (m 2) hA0 hB0 v
    rw [hm'] at h1
    exact h1.symm
  let x : Fin 4 → K := ![x₀_star, m 0, m 1, m 2]
  have hmid_x : midTriple x = m := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := by rw [hmid_x]; exact hm.2
  have hpderiv_top_bt : pderiv top4V (botTopDisc R) = 0 := by
    have hpt0 : (pderiv top4V R).degreeOf top4V = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (hCR.multiAffine top4V)
    have hkt0 : (killVarBT top4V R).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V R
    have h11 : pderiv top4V (botTopC11 R) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt bot4V top4V (pderiv top4V R)).trans_eq hpt0))
    have h00 : pderiv top4V (botTopC00 R) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
        ((degreeOf_killVarBT_le bot4V top4V (killVarBT top4V R)).trans_eq hkt0))
    have h10 : pderiv top4V (botTopC10 R) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt bot4V top4V (killVarBT top4V R)).trans_eq hkt0))
    have h01 : pderiv top4V (botTopC01 R) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
        ((degreeOf_killVarBT_le bot4V top4V (pderiv top4V R)).trans_eq hpt0))
    unfold botTopDisc
    simp only [map_sub, pderiv_mul, h11, h00, h10, h01, mul_zero, zero_mul, add_zero, sub_self]
  have hpd_zero (v : Vertex 4) : eval (midProf m) (pderiv v (botTopDisc R)) = 0 := by
    rcases v4_cases_wt_d12 v with rfl | ⟨p, rfl⟩ | hw2 | ⟨q, rfl⟩ | rfl
    · rw [hG_eq]; unfold layeredGradG; ring
    · rw [← hmid_x, ← alpha_mul_pderiv_W0 hCR.multiAffine hΔR hαx (singV p)]
      have hsp := eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish
        hCQ.multiAffine h.hvanQ (x := xShift0 R x 0) (by rwa [midTriple_xShift0]) p
      rw [splitProfX_xShift0, add_zero, update_eq_self] at hsp
      rw [hsp, mul_zero]
    · rw [hG_eq]; exact hG_w2 x₀_star (m 0) (m 1) (m 2) hgen v hw2
    · rw [hG_eq]; unfold layeredGradG
      rw [layeredGradA_lagW3 hCR.multiAffine, layeredGradB_lagW3 hCR.multiAffine, hA0_top, hB0_top]
      simp [diagTaylor1Vec]
    · rw [hpderiv_top_bt, map_zero]
  apply hDne
  ext s
  rw [coeff_homogPartBT]
  change _ = (0 : K)
  split_ifs with hs1
  · obtain ⟨v, rfl⟩ := eq_single_of_sum_eq_one_d12 hs1
    rw [coeff_single_shiftPolyBT, hpd_zero v]
  · rfl

/-- Corollary: `Tg = {1, 2}` has `2 ≤ globalMinOrderBT` unconditionally! -/
theorem two_le_globalMinOrderBT_of_g12_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) ≠ 0)
    (hg2 : clearedGradX (complementPoly Q) (lagW3 2) ≠ 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 :=
  two_le_globalMinOrderBT_of_layeredGradG_w2_zero h (layeredGradG_w2_eq_zero_of_g12_ne_zero h hg1 hg2)

/-! ### Section 3: `S`-Parameterized `W₂ ∪ W₃` `kerImgClosure` Engine -/

/-- Sufficient denominator nonvanishing condition for `A10MatInv g i` to invert `A10Mat g i`:
- face `0`: `g 0 ≠ 0`
- face `1`: `g 0 ≠ 0 ∧ g 1 ≠ 0`
- face `2`: `g 1 ≠ 0 ∧ g 2 ≠ 0`
- face `3`: `g 2 ≠ 0 ∧ g 3 ≠ 0`
- face `4`: `g 3 ≠ 0`. -/
def FaceInv (g : Fin 4 → K) : Fin 5 → Prop
  | 0 => g 0 ≠ 0
  | 1 => g 0 ≠ 0 ∧ g 1 ≠ 0
  | 2 => g 1 ≠ 0 ∧ g 2 ≠ 0
  | 3 => g 2 ≠ 0 ∧ g 3 ≠ 0
  | 4 => g 3 ≠ 0

theorem A10Mat_A10MatInv_of_faceInv {g : Fin 4 → K} {i : Fin 5} (hi : FaceInv g i)
    (w : Fin 10 → K) : A10Mat g i (A10MatInv g i w) = w := by
  fin_cases i
  · have h0 : g 0 ≠ 0 := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h0] <;> ring
  · obtain ⟨h0, h1⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h0, h1] <;> ring
  · obtain ⟨h1, h2⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h1, h2] <;> ring
  · obtain ⟨h2, h3⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h2, h3] <;> ring
  · have h3 : g 3 ≠ 0 := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h3] <;> ring

theorem A10MatInv_A10Mat_of_faceInv {g : Fin 4 → K} {i : Fin 5} (hi : FaceInv g i)
    (x : Fin 10 → K) : A10MatInv g i (A10Mat g i x) = x := by
  fin_cases i
  · have h0 : g 0 ≠ 0 := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h0] <;> ring
  · obtain ⟨h0, h1⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h0, h1] <;> ring
  · obtain ⟨h1, h2⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h1, h2] <;> ring
  · obtain ⟨h2, h3⟩ := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h2, h3] <;> ring
  · have h3 : g 3 ≠ 0 := hi
    funext k; fin_cases k <;> dsimp [A10Mat, A10MatInv] <;> field_simp [h3] <;> ring

private theorem v4_cases_ne_top_d12 (v : Vertex 4) (hv : v ≠ top4V) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
  revert v hv; decide

private theorem tauUp_direct_le2_d12 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    tauUp R b η i v = η (Fin.insertNth i true v) := by
  unfold tauUp
  have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by revert i v hv; decide
  rw [ite_eq_left hlt]

private theorem ins_true_bot_le2_d12 (i : Fin 5) :
    (Fin.insertNth i true bot4V : Vertex 5) i = true ∧
      Cube.weight (Fin.insertNth i true bot4V : Vertex 5) ≤ 2 := by
  revert i; decide

private theorem ins_true_singV_le2_d12 (i : Fin 5) (p : Fin 4) :
    (Fin.insertNth i true (singV p) : Vertex 5) i = true ∧
      Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≤ 2 := by
  revert i p; decide

private theorem wt_singV_le2_d12 (p : Fin 4) : Cube.weight (singV p) ≤ 2 := by
  revert p; decide

private theorem wt_singV_not_w23_d12 (p : Fin 4) :
    Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by
  revert p; decide

private theorem ins_false_w2V_ne_ins_bot_d12 (m i : Fin 5) (r : Fin 6) :
    (Fin.insertNth m false (w2V r) : Vertex 5) ≠ Fin.insertNth i true bot4V := by
  revert m i r; decide

private theorem ins_false_lagW3_ne_ins_bot_d12 (m i : Fin 5) (p : Fin 4) :
    (Fin.insertNth m false (lagW3 p) : Vertex 5) ≠ Fin.insertNth i true bot4V := by
  revert m i p; decide

private theorem ins_true_ne_ins_bot_d12 {i j : Fin 5} (hij : i ≠ j) (v : Vertex 4) :
    (Fin.insertNth j true v : Vertex 5) ≠ Fin.insertNth i true bot4V := by
  revert i j hij v; decide

/-- **Per-face surjectivity:** whenever `FaceInv g i` holds, `tauUp R b · i` is surjective onto
`V4 \ {top4V}` (for arbitrary `a` and arbitrary values of the remaining `g q`). -/
theorem surj_of_faceInv (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i : Fin 5} (hi : FaceInv g i) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η i v = w v := by
  intro w
  let η₁ : Vertex 5 → K := fun u₅ ↦
    if u₅ i = true ∧ Cube.weight u₅ ≤ 2 then w (Fin.removeNth i u₅) else 0
  let w23_rem : Fin 10 → K := fun k ↦ w (w23V k) - tauUp R b η₁ i (w23V k)
  let η : Vertex 5 → K := fun u₅ ↦ η₁ u₅ + embedEdge (A10MatInv g i w23_rem) u₅
  refine ⟨η, fun v hv ↦ ?_⟩
  have hlin : tauUp R b η i v = tauUp R b η₁ i v + tauUp R b (embedEdge (A10MatInv g i w23_rem)) i v := by
    have h := tauUp_lin R b η₁ (embedEdge (A10MatInv g i w23_rem)) 1 i v
    simpa only [one_mul] using h
  rw [hlin, tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv_of_faceInv hi]
  rcases v4_cases_ne_top_d12 v hv with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
  · rw [embed10_apply_of_not_w23 _ (by decide), add_zero, tauUp_direct_le2_d12 R b _ i (by decide)]
    dsimp only [η₁]
    rw [ite_eq_left (ins_true_bot_le2_d12 i), Fin.removeNth_insertNth]
  · rw [embed10_apply_of_not_w23 _ (wt_singV_not_w23_d12 p), add_zero,
      tauUp_direct_le2_d12 R b _ i (wt_singV_le2_d12 p)]
    dsimp only [η₁]
    rw [ite_eq_left (ins_true_singV_le2_d12 i p), Fin.removeNth_insertNth]
  · rw [embed10_apply_w23V]
    dsimp only [w23_rem]; ring

/-- `e_{bot4V} ∈ kerImgClosure S R b` whenever `S` contains ANY two distinct faces `i ≠ j`. -/
theorem bot4V_mem_kerImgClosure_of_pair (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i j : Fin 5} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) :
    (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S R b := by
  let u₅ : Vertex 5 := Fin.insertNth i true bot4V
  let η : Vertex 5 → K := Pi.single u₅ 1
  have h0_j : tauUpLin R b j η = 0 := by
    funext v
    change tauUp R b η j v = 0
    have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
      revert v; decide
    rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
    · rw [tauUp_direct_le2_d12 R b _ j hle]
      exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_true_ne_ins_bot_d12 hij v) 1
    · rw [hW23]
      have h1 : ∀ r : Fin 6, η (Fin.insertNth (j.succAbove q) false (w2V r)) = 0 := fun r ↦
        Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_w2V_ne_ins_bot_d12 _ i r) 1
      have h2 : ∀ p : Fin 4, η (Fin.insertNth (j.succAbove q) false (lagW3 p)) = 0 := fun p ↦
        Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_lagW3_ne_ins_bot_d12 _ i p) 1
      simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
    · exact tauUp_top R b η j
  have h0_i : tauUpLin R b i η = Pi.single bot4V 1 := by
    funext v
    change tauUp R b η i v = _
    by_cases hvb : v = bot4V
    · subst hvb; rw [tauUp_direct_le2_d12 R b _ i (by decide)]; simp [η, u₅]
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hvb]
      have hv_cases : Cube.weight v ≤ 2 ∨ (∃ q : Fin 4, v = lagW3 q) ∨ v = top4V := by
        revert v; decide
      rcases hv_cases with hle | ⟨q, rfl⟩ | rfl
      · rw [tauUp_direct_le2_d12 R b _ i hle]
        have hne : Fin.insertNth i true v ≠ u₅ := fun h ↦
          hvb (by have := congrArg (Fin.removeNth i) h; simpa [u₅] using this)
        exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne 1
      · rw [hW23]
        have h1 : ∀ r : Fin 6, η (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 := fun r ↦
          Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_w2V_ne_ins_bot_d12 _ i r) 1
        have h2 : ∀ p : Fin 4, η (Fin.insertNth (i.succAbove q) false (lagW3 p)) = 0 := fun p ↦
          Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (ins_false_lagW3_ne_ins_bot_d12 _ i p) 1
        simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
      · exact tauUp_top R b η i
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, Pi.single bot4V 1, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjS ?_)
  exact ⟨η, by simp [kerImgStep, h0_j], h0_i⟩

/-- **`S`-parameterized `T10`-invariance:** if `i, j ∈ S`, `FaceInv g j`, and
`embed10 v ∈ kerImgClosure S R b`, then `embed10 (T10 g i j v) ∈ kerImgClosure S R b`. -/
theorem T10_mem_kerImgClosure_of_S (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {i j : Fin 5} (hiS : i ∈ S) (hjS : j ∈ S) (hj : FaceInv g j)
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure S R b) :
    embed10 (T10 g i j v) ∈ kerImgClosure S R b := by
  rw [mem_kerImgClosure_iff] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n + 1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, embed10 (T10 g i j v), ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjS ?_)
  refine ⟨embedEdge (A10MatInv g j v), ?_, ?_⟩
  · change tauUp R b (embedEdge (A10MatInv g j v)) j ∈ kerImgStep S R b n
    rw [tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv_of_faceInv hj]
    exact hn
  · change tauUp R b (embedEdge (A10MatInv g j v)) i = embed10 (T10 g i j v)
    rw [tauUp_embedEdge_eq R b a g hW23]; rfl

/-- **`S`-parameterized `vw2Vec` seed:** for any weight-2 `u₅` with `u₅ j = false` and `u₅ i = false`
where `i, j ∈ S` and `FaceInv g j`, `embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S R b`. -/
theorem vw2Vec_mem_kerImgClosure_of_S (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hiS : i ∈ S) (hjS : j ∈ S) (hjInv : FaceInv g j)
    (hj : u₅ j = false) (hi : u₅ i = false) :
    embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S R b := by
  let η : Vertex 5 → K := Pi.single u₅ 1 - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hsub_lin (m : Fin 5) : tauUp R b η m =
      tauUp R b (Pi.single u₅ 1) m - tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) m := by
    funext v
    have h := tauUp_lin R b (Pi.single u₅ 1) (embedEdge (A10MatInv g j (w3Spill a u₅ j))) (-1) m v
    have hη : (fun S' ↦ (Pi.single u₅ (1 : K) : Vertex 5 → K) S' +
        (-1) * embedEdge (A10MatInv g j (w3Spill a u₅ j)) S') = η := by
      funext S'; simp [η, sub_eq_add_neg]
    rw [hη] at h
    simp only [Pi.sub_apply]
    linear_combination h
  have hker : tauUpLin R b j η = 0 := by
    change tauUp R b η j = 0
    rw [hsub_lin j, tauUp_single_w2_eq R b a g hW23 hu2 j, ite_eq_right (by simp [hj]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv_of_faceInv hjInv, sub_self]
  have himg : tauUpLin R b i η = embed10 (vw2Vec g a u₅ j i) := by
    change tauUp R b η i = _
    rw [hsub_lin i, tauUp_single_w2_eq R b a g hW23 hu2 i, ite_eq_right (by simp [hi]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, ← embed10_sub]
    rfl
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, embed10 (vw2Vec g a u₅ j i), ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjS ?_)
  exact ⟨η, by simp [kerImgStep, hker], himg⟩

/-- **`S`-parameterized `W₁`-lift:** for any weight-2 `u₅` with `u₅ j = false` and `u₅ i = true`
where `i, j ∈ S` and `FaceInv g j`,
`Pi.single (Fin.removeNth i u₅) 1 + embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S R b`. -/
theorem w1Lift_mem_kerImgClosure_of_S (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (S : Finset (Fin 5)) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hiS : i ∈ S) (hjS : j ∈ S) (hjInv : FaceInv g j)
    (hj : u₅ j = false) (hi : u₅ i = true) :
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure S R b := by
  let η : Vertex 5 → K := Pi.single u₅ 1 - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hsub_lin (m : Fin 5) : tauUp R b η m =
      tauUp R b (Pi.single u₅ 1) m - tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) m := by
    funext v
    have h := tauUp_lin R b (Pi.single u₅ 1) (embedEdge (A10MatInv g j (w3Spill a u₅ j))) (-1) m v
    have hη : (fun S' ↦ (Pi.single u₅ (1 : K) : Vertex 5 → K) S' +
        (-1) * embedEdge (A10MatInv g j (w3Spill a u₅ j)) S') = η := by
      funext S'; simp [η, sub_eq_add_neg]
    rw [hη] at h
    simp only [Pi.sub_apply]
    linear_combination h
  have hker : tauUpLin R b j η = 0 := by
    change tauUp R b η j = 0
    rw [hsub_lin j, tauUp_single_w2_eq R b a g hW23 hu2 j, ite_eq_right (by simp [hj]), zero_add,
      tauUp_embedEdge_eq R b a g hW23, A10Mat_A10MatInv_of_faceInv hjInv, sub_self]
  have himg : tauUpLin R b i η =
      (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a u₅ j i) := by
    change tauUp R b η i = _
    rw [hsub_lin i, tauUp_single_w2_eq R b a g hW23 hu2 i, ite_eq_left hi,
      tauUp_embedEdge_eq R b a g hW23]
    unfold vw2Vec T10
    rw [embed10_sub]
    funext v
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [mem_kerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [kerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _,
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a u₅ j i), ?_,
    zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjS ?_)
  exact ⟨η, by simp [kerImgStep, hker], himg⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
