module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotDichotomy
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2Collapse

/-!
# World II, Subcase S2: Universal `REV`-Duality Trichotomy & `|N(REV Q)| = 2` Kill (`World2S2RevDuality`)

This module establishes the universal `REV` (`complementPoly`) classification for every polynomial
`Q` in World II, Subcase S2, and uses it to unconditionally eliminate `|N(REV Q)| = 2` inside
`HypWorldIIS2FifthFlatPropBotPoleVanish`:

1. **`s2_rev_trichotomy`:**
   For any `IsBHCCPoly Q` in Subcase S2 (`allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, `wronskian0 Q = 0`,
   `wronskian0 (complementPoly Q) = 0`, `clearedAlpha1 Q = clearedA1 Q = clearedB1 Q = 0`), let
   `R := complementPoly Q`. Then **one of exactly three** cases holds:
   - **`REV Q ∈ S2`:** `clearedAlpha1 R = 0 ∧ clearedA1 R = 0 ∧ clearedB1 R = 0` (so
     `S2ZClosureBlockedPerturbed R` holds as well!);
   - **`|N(REV Q)| = 1`:** `splitRegPoly R ≠ 0` and there is a unique `n₀ : Fin 4` with
     `clearedGradY R (lagW3 n₀) ≠ 0`;
   - **`|N(REV Q)| = 2`:** `splitRegPoly R ≠ 0` and there is a unique pair `n₀ < n₁` with
     `clearedGradY R (lagW3 n₀) ≠ 0 ∧ clearedGradY R (lagW3 n₁) ≠ 0`.
2. **`not_rev_N2_of_flatPropBotPoleVanish`:**
   If `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` at every `GenericPoleTriple Q x₀ x₁ x₂`, then
   `botTopDisc Q` vanishes identically on `(x₁⁴; x₂⁶; y)` for all `(x₁, x₂, y)`, hence `botTopDisc R`
   vanishes identically on `(y; x₂⁶; x₁⁴)` for all `(x₁, x₂, y)`. Consequently the leading
   homogeneous part `D_r` of `shiftPolyBT (midProf m) (botTopDisc R)` vanishes on every purely
   weight-1 perturbation `w`, directly contradicting `botTopDisc_degreeOf_eq_zero_of_N2` and
   `exists_nonzero_poly_homogPartBT_globalMinOrder` whenever `|N(R)| = 2`.
3. **`HypWorldIIS2FifthFlatPropBotPoleVanishRevS2` & `HypWorldIIS2FifthFlatPropBotPoleVanishRevN1`:**
   Exact reduction of `HypWorldIIS2FifthFlatPropBotPoleVanish` to ONLY the two surviving `REV`
   strata (`REV Q ∈ S2` and `|N(REV Q)| = 1`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### 1. Universal S2 `REV`-Trichotomy -/

private theorem allDegAlpha_complementPoly_ne_zero_s2r {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_s2r {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- **Universal S2 `REV`-Trichotomy:** for every `IsBHCCPoly Q` in World II Subcase S2,
`R := complementPoly Q` either lies in Subcase S2 (hence also satisfies
`S2ZClosureBlockedPerturbed R`) or is split-regular with `|N(R)| ∈ {1, 2}`. -/
theorem s2_rev_trichotomy [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0) :
    let R := complementPoly Q
    (clearedAlpha1 R = 0 ∧ clearedA1 R = 0 ∧ clearedB1 R = 0 ∧ S2ZClosureBlockedPerturbed R) ∨
    (splitRegPoly R ≠ 0 ∧ ∃ n₀ : Fin 4,
      clearedGradY R (lagW3 n₀) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → clearedGradY R (lagW3 n) = 0) ∨
    (splitRegPoly R ≠ 0 ∧ ∃ n₀ n₁ : Fin 4, n₀ < n₁ ∧
      clearedGradY R (lagW3 n₀) ≠ 0 ∧ clearedGradY R (lagW3 n₁) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY R (lagW3 n) = 0) := by
  intro R
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero_s2r hα
  have hΔR : allDegDisc R = 0 := allDegDisc_complementPoly_eq_zero_s2r hΔ
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    show wronskian0 (complementPoly (complementPoly Q)) = 0
    rw [complementPoly_involutive]; exact hW0
  rcases allDeg_splitLayer_trichotomy hCR hαR hΔR with hα1R | ⟨hα1R, hA1R⟩ | ⟨hregR, _⟩
  · obtain ⟨hA1R, hB1R⟩ :=
      clearedA1_clearedB1_eq_zero_of_clearedAlpha1_eq_zero hαR hΔR hW0RR hα1R
    have hS2ZR : S2ZClosureBlockedPerturbed R :=
      s2ZClosureBlockedPerturbed_of_S2 hCR hΔR hA1R hB1R
    exact Or.inl ⟨hα1R, hA1R, hB1R, hS2ZR⟩
  · exact absurd hW0R
      (wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hαR hα1R hA1R)
  · obtain ⟨m₀, m₁, hne, hfac0, hfac1⟩ := exists_two_facet_collapse_of_splitReg hCR hΔR hregR
    rcases card_N_trichotomy_of_two_facet_collapse hne hfac0 hfac1 with hN0 | hN1 | hN2
    · exact (not_worldII_N0_of_isBHCCPoly hR hΔR hregR hN0).elim
    · exact Or.inr (Or.inl ⟨hregR, hN1⟩)
    · exact Or.inr (Or.inr ⟨hregR, hN2⟩)

/-! ### 2. `botTopDisc` Vanishing Along `(x₁⁴; x₂⁶; y)` and `|N(REV Q)| = 2` Kill -/

private theorem lagW3_lagW3Idx_of_weight_three (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem weight_vertexComplement_s2r (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem eval_shiftPolyBT_s2r {σ : Type*} [DecidableEq σ]
    (base : σ → K) (F : MvPolynomial σ K) (w : σ → K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem eval_eq_of_degreeOf_zero_outside_s2r {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {P : σ → Prop}
    (hdeg : ∀ v, ¬ P v → F.degreeOf v = 0) {f g : σ → K}
    (hfg : ∀ v, P v → f v = g v) :
    eval f F = eval g F := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases hPv : P v
  · rw [hfg v hPv]
  · exfalso
    have hle := monomial_le_degreeOf v hs
    rw [hdeg v hPv] at hle
    exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)

private theorem eval_homogPartBT_eq_zero_of_eval_smul_eq_zero [Infinite K]
    {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {w : σ → K}
    (hsmul : ∀ t : K, eval (fun v ↦ t * w v) F = 0) (d : ℕ) :
    eval w (homogPartBT d F) = 0 := by
  classical
  let p : Polynomial K := aeval (fun v ↦ Polynomial.C (w v) * Polynomial.X) F
  have hp_eval (t : K) : p.eval t = eval (fun v ↦ t * w v) F := by
    dsimp only [p]
    clear hsmul p
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
    | mul_X f v ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_X, ih]
      ring
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by rw [hp_eval, hsmul t, Polynomial.eval_zero]
  have hcoeff : p.coeff d = eval w (homogPartBT d F) := by
    dsimp only [p]
    conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
    unfold homogPartBT
    rw [map_sum]
    have hterm (s : σ →₀ ℕ) :
        (aeval (fun v ↦ Polynomial.C (w v) * Polynomial.X) (monomial s (F.coeff s))).coeff d =
          if s.sum (fun _ e ↦ e) = d then eval w (monomial s (F.coeff s)) else 0 := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, eval_monomial, Finsupp.prod, Finsupp.prod]
      have hprod : (∏ x ∈ s.support, (Polynomial.C (w x) * Polynomial.X) ^ s x) =
          Polynomial.C (∏ x ∈ s.support, w x ^ s x) * Polynomial.X ^ s.sum (fun _ e ↦ e) := by
        simp_rw [mul_pow, ← map_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s.sum (fun _ e ↦ e) = d
      · rw [ite_eq_left hsd, ite_eq_left hsd.symm]
      · rw [ite_eq_right hsd, ite_eq_right (Ne.symm hsd)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← hcoeff, hp0, Polynomial.coeff_zero]

/-- If `topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0` at every `GenericPoleTriple Q x₀ x₁ x₂`, then
`botTopDisc Q` vanishes identically on `(x₁⁴; x₂⁶; y)` for ALL `(x₁, x₂, y)`. -/
theorem eval_topProfile_botTopDisc_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (x₁ x₂ : K) (y : Fin 4 → K) :
    eval (topProfile 0 x₁ x₂ y 0) (botTopDisc Q) = 0 := by
  let poly3 : MvPolynomial (Fin 3) K :=
    aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then (0 : MvPolynomial (Fin 3) K)
      else if Cube.weight v = 1 then X 0
      else if Cube.weight v = 2 then X 1
      else if Cube.weight v = 3 then C (y (lagW3Idx v))
      else 0) (botTopDisc Q)
  have hpoly_eval (u : Fin 3 → K) :
      eval u poly3 = eval (topProfile 0 (u 0) (u 1) y 0) (botTopDisc Q) := by
    dsimp only [poly3]
    rw [eval_aeval_eq]
    congr 2; funext v
    unfold topProfile
    split_ifs <;> simp
  have hpoly0 : poly3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    rw [hpoly_eval]
    have hu' : eval ![u 0, u 1, u 2] (allDegAlpha Q) ≠ 0 := by
      have heq : (![u 0, u 1, u 2] : Fin 3 → K) = u := by funext i; fin_cases i <;> rfl
      rwa [heq]
    set x₀ : K := -(eval ![u 0, u 1, u 2] (allDegGamma Q)) / eval ![u 0, u 1, u 2] (allDegAlpha Q)
    have hgen : GenericPoleTriple Q x₀ (u 0) (u 1) := by
      refine ⟨u 2, hu', ?_⟩
      dsimp only [x₀]
      rw [div_mul_cancel₀ _ hu']
      ring
    obtain ⟨hA0, hB0⟩ := hvan x₀ (u 0) (u 1) hgen
    have hgid := congrArg (MvPolynomial.eval (topProfile x₀ (u 0) (u 1) y 0))
      (botTop_grand_identity hMA)
    simp only [map_mul, map_add] at hgid
    have hQ0 : eval (topProfile x₀ (u 0) (u 1) y 0) Q = 0 := by
      rw [← eval_topB, hB0, map_zero]
    have hQA0 : eval (topProfile x₀ (u 0) (u 1) y 0) (pderiv top4V Q) = 0 := by
      rw [← eval_topA, hA0, map_zero]
    rw [hQ0, hQA0, mul_zero, zero_mul, zero_add] at hgid
    have hdisc_x0 : eval (topProfile x₀ (u 0) (u 1) y 0) (botTopDisc Q) = 0 := hgid.symm
    have hdeg := (botTopDisc_deg_bot_top hMA).1
    have hagree : eval (topProfile 0 (u 0) (u 1) y 0) (botTopDisc Q) =
        eval (topProfile x₀ (u 0) (u 1) y 0) (botTopDisc Q) := by
      refine eval_eq_of_degreeOf_zero_outside_s2r (P := fun v ↦ v ≠ bot4V) ?_ ?_
      · intro v hv
        rw [not_not] at hv
        subst hv; exact hdeg
      · intro v hv
        have hw0 : Cube.weight v ≠ 0 := fun h0 ↦ hv (by revert v h0; decide)
        unfold topProfile
        rw [if_neg hw0, if_neg hw0]
    rw [hagree, hdisc_x0]
  have hev := congrArg (MvPolynomial.eval ![x₁, x₂, 0]) hpoly0
  rw [hpoly_eval, map_zero] at hev
  simpa using hev

/-- Under `REV` (`R := complementPoly Q`), `eval_topProfile_botTopDisc_eq_zero` forces every
homogeneous part `homogPartBT d (shiftPolyBT (midProf m) (botTopDisc R))` to vanish on every
purely weight-1 perturbation `w`. -/
theorem eval_wt1_homogPartBT_botTopDisc_rev_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (m : Fin 3 → K) (w : Vertex 4 → K) (hw : ∀ v : Vertex 4, Cube.weight v ≠ 1 → w v = 0)
    (d : ℕ) :
    eval w (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) = 0 := by
  refine eval_homogPartBT_eq_zero_of_eval_smul_eq_zero (fun t ↦ ?_) d
  rw [eval_shiftPolyBT_s2r, botTopDisc_complementPoly, eval_rename]
  let y : Fin 4 → K := fun n ↦ t * w (vertexComplement (lagW3 n)) + m 0
  have hprof : (fun v ↦ t * w v + midProf m v) ∘ vertexComplement =
      topProfile 0 (m 2) (m 1) y 0 := by
    funext v
    simp only [Function.comp_apply]
    have hwc := weight_vertexComplement_s2r v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · have hwc4 : Cube.weight (vertexComplement v) = 4 := by omega
      rw [hw (vertexComplement v) (by omega), mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 4 := Fin.ext hwc4
      simp [midProf, hwf, topProfile, h0]
    · have hwc3 : Cube.weight (vertexComplement v) = 3 := by omega
      rw [hw (vertexComplement v) (by omega), mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 3 := Fin.ext hwc3
      simp [midProf, hwf, topProfile, h1]
    · have hwc2 : Cube.weight (vertexComplement v) = 2 := by omega
      rw [hw (vertexComplement v) (by omega), mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 2 := Fin.ext hwc2
      simp [midProf, hwf, topProfile, h2]
    · have hwc1 : Cube.weight (vertexComplement v) = 1 := by omega
      have hwf : weightFin5 (vertexComplement v) = 1 := Fin.ext hwc1
      have hmid : midProf m (vertexComplement v) = m 0 := by simp [midProf, hwf]
      rw [hmid]
      simp only [topProfile, h3, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
        show ¬ (3 = 2) by omega, ↓reduceIte, y, lagW3_lagW3Idx_of_weight_three v h3]
    · have hwc0 : Cube.weight (vertexComplement v) = 0 := by omega
      rw [hw (vertexComplement v) (by omega), mul_zero, zero_add]
      have hwf : weightFin5 (vertexComplement v) = 0 := Fin.ext hwc0
      simp [midProf, hwf, topProfile, h4]
  rw [hprof]
  exact eval_topProfile_botTopDisc_eq_zero hMA hα hvan (m 2) (m 1) y

/-- **Instant `|N(REV Q)| = 2` Kill inside `FlatPropBotPoleVanish`:**
no `IsBHCCPoly Q` with `topA = topB = 0` on `GenericPoleTriple Q` can have `REV Q`
split-regular with `|N(REV Q)| = 2`. -/
theorem not_rev_N2_of_flatPropBotPoleVanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hn₁ : clearedGradY (complementPoly Q) (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY (complementPoly Q) (lagW3 n) = 0) :
    False := by
  let R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero_s2r hα
  have hΔR : allDegDisc R = 0 := allDegDisc_complementPoly_eq_zero_s2r hΔ
  obtain ⟨DBT, hDBT_ne, hDBT_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hDBT4_ne : rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 := fun h0 ↦
    hDBT_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hprod_ne : splitRegPoly R * clearedGradY R (lagW3 n₀) * clearedGradY R (lagW3 n₁) *
      rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregR hn₀) hn₁) hDBT4_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  have hsr : IsSplitRegular R x := (eval_splitRegPoly_ne_zero_iff R x).mp hx.1.1.1
  have hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.1.2
    rw [eval_clearedGradY R (lagW3 n₀) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hgn1 : eval (splitProfY R x) (pderiv (lagW3 n₁) R) ≠ 0 := by
    have h1 := hx.1.2
    rw [eval_clearedGradY R (lagW3 n₁) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hDr_ne :
      homogPartBT (globalMinOrderBT hCR) (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) ≠ 0 :=
    hDBT_spec (midTriple x) hx.2
  have hDr_deg :=
    botTopDisc_degreeOf_eq_zero_of_N2 hCR hαR hΔR hregR hlt hother hsr hgn0 hgn1
  apply hDr_ne
  refine MvPolynomial.funext fun f ↦ ?_
  rw [map_zero]
  let w : Vertex 4 → K := fun v ↦ if Cube.weight v = 1 then f v else 0
  have heq :
      eval f (homogPartBT (globalMinOrderBT hCR) (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) =
      eval w (homogPartBT (globalMinOrderBT hCR) (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) :=
    eval_eq_of_degreeOf_zero_outside_s2r (P := fun v ↦ Cube.weight v = 1)
      (fun v hv ↦ hDr_deg v hv) (fun v hv ↦ by simp [w, hv])
  rw [heq]
  exact eval_wt1_homogPartBT_botTopDisc_rev_eq_zero hCQ.multiAffine hα hvan (midTriple x) w
    (fun v hv ↦ by simp [w, hv]) (globalMinOrderBT hCR)

/-! ### 3. Narrowed Split of `HypWorldIIS2FifthFlatPropBotPoleVanish` (`|N(REV Q)| = 2` Eliminated) -/

/-- Branch 2a of `FlatPropBotPoleVanish`: `REV Q` is ALSO in Subcase S2 (so BOTH `Q` and `REV Q`
satisfy `S2ZClosureBlockedPerturbed`). -/
def HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    clearedAlpha1 (complementPoly Q) = 0 → clearedA1 (complementPoly Q) = 0 →
    clearedB1 (complementPoly Q) = 0 →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    S2ZClosureBlockedPerturbed (complementPoly Q) →
    False

/-- Branch 2b of `FlatPropBotPoleVanish`: `REV Q` is split-regular with `|N(REV Q)| = 1`. -/
def HypWorldIIS2FifthFlatPropBotPoleVanishRevN1 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    splitRegPoly (complementPoly Q) ≠ 0 →
    (∃ n₀ : Fin 4, clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    False

/-- `HypWorldIIS2FifthFlatPropBotPoleVanish` reduces unconditionally to ONLY `RevS2` and `RevN1`
(`|N(REV Q)| = 2` is eliminated by `not_rev_N2_of_flatPropBotPoleVanish`). -/
theorem hypWorldIIS2FifthFlatPropBotPoleVanish_of_revSplit [IsAlgClosed K] [CharZero K]
    (hRevS2 : HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K)
    (hRevN1 : HypWorldIIS2FifthFlatPropBotPoleVanishRevN1 K) :
    HypWorldIIS2FifthFlatPropBotPoleVanish K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hvan hS2Z
  rcases s2_rev_trichotomy hQ hα hΔ hW0 hW0R with
    ⟨hα1R, hA1R, hB1R, hS2ZR⟩ | ⟨hregR, hN1⟩ | ⟨hregR, n₀, n₁, hlt, hn₀, hn₁, hother⟩
  · exact hRevS2 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hvan hS2Z hS2ZR
  · exact hRevN1 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hregR hN1 hvan hS2Z
  · exact not_rev_N2_of_flatPropBotPoleVanish hQ hα hΔ hvan hregR hlt hn₀ hn₁ hother

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
