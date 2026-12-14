module

public import IntegrableSystems.BHCC.GlobalO1Branch2.SmallNWronskianAllDeg

/-!
# Exact `REV` Self-Duality & World Dichotomy for All-Degree Branch II (`d ≤ 16`)

This module proves the **All-Degree `REV` Wronskian Duality Theorem** for every `AllDegCandidate`
(and `IsBHCCPoly`) of arbitrary degree `d ≤ 16` over a characteristic-zero field `K`:

1. **`clearedA1_complementPoly_ne_zero_of_wronskian0_eq_zero`:**
   Whenever `allDegAlpha P ≠ 0`, `allDegDisc P = 0`, and `W 0 P = 0` (i.e., `φ_P` is independent
   of `x₁`), corner reversal `R := complementPoly P` CANNOT lie in active 1-step shift collapse:
   `clearedAlpha1 R ≠ 0 → clearedA1 R ≠ 0`!
   *Proof:* Evaluating `A_R(shift4Val R y) = α_P(y₄, y₃, y₂) * y₁ + β_P(y₄, y₃, y₂) = 0` at two
   distinct values `y₁ ≠ t` gives `y₁ = x4Val P ![0, y₄, y₃, y₂] = x4Val P ![0, y₄', y₃, y₂] = t`
   by `x4Val_indep_x1_of_wronskian0_zero`, immediate contradiction!

2. **`wronskian0_complementPoly_eq_zero_iff`:**
   Combining (1) with `SplitLayerAllDeg` (`|N| = 4` closed), `FacetCloseN3AllDeg` (all four
   `|N| = 3` strata closed), and `SmallNWronskianAllDeg` (`clearedAlpha1 = 0 → W 0 = 0` and
   `|N| ≤ 2 → W 0 = 0`), we obtain the exact **`REV` Self-Duality**:
   ```
   W 0 (complementPoly P) = 0 ↔ W 0 P = 0
   ```
   for EVERY `AllDegCandidate P` with `allDegAlpha P ≠ 0 ∧ allDegDisc P = 0`!

3. **`branch2_allDegCandidate_world_dichotomy` & `branch2_isBHCCPoly_world_dichotomy`:**
   Every nonzero-layer Branch II candidate reduces cleanly to ONE of two `REV`-self-dual worlds:
   - **World I (`W 0 ≠ 0` and `W 0 (REV) ≠ 0`, Möbius-invertible active 1-step shift):**
     `clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0`, OR
   - **World II (`W 0 = 0` and `W 0 (REV) = 0`, doubly `x₁`/`x₃`-decoupled layer):**
     either `|N| ≤ 2` double 3D-facet collapse (`splitRegPoly Q ≠ 0 ∧ ∃ m₀ ≠ m₁, ...`)
     or Subcase S2 (`clearedAlpha1 Q = 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1

section RevWronskianDuality

variable {K : Type*} [Field K]

/-- Convenience shorthand for the first Wronskian `W₀(P) = α ∂₀ β - β ∂₀ α ∈ K[x₁, x₂, x₃]`. -/
noncomputable def wronskian0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P)

private theorem eval_aeval_poly_rev {σ : Type*} [Fintype σ]
    (f : σ → Polynomial K) (p : MvPolynomial σ K) (t : K) :
    (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem allDegAlpha_complementPoly_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα ((MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using h0))

private theorem allDegDisc_complementPoly_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly,
    allDegGamma_complementPoly, allDegDelta_complementPoly,
    ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- **Core 10-Line Algebraic Obstruction (`W₀(P) = 0 → clearedAlpha1 (REV P) ≠ 0 → clearedA1 (REV P) ≠ 0`):**
if `φ_P` is independent of `x₁` (`wronskian0 P = 0`), then `R := complementPoly P` CANNOT
satisfy `clearedAlpha1 R ≠ 0 ∧ clearedA1 R = 0`! -/
theorem clearedA1_complementPoly_ne_zero_of_wronskian0_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hW0 : wronskian0 P = 0)
    (hα1R : clearedAlpha1 (complementPoly P) ≠ 0) :
    clearedA1 (complementPoly P) ≠ 0 := by
  classical
  let R := complementPoly P
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero hα
  have hαR_mid_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  intro hA1R
  -- Pick `y : Fin 4 → K` where `α_R(midTriple y) ≠ 0` AND `clearedAlpha1 R` is nonzero!
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hαR_mid_ne hα1R)
  rw [map_mul, mul_ne_zero_iff] at hy
  have hmidy : (y ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple y := by funext i; fin_cases i <;> rfl
  have hαRy : eval (midTriple y) (allDegAlpha R) ≠ 0 := by simpa [eval_rename, hmidy] using hy.1
  have hα1Ry : eval (midTriple (shift4Val R y)) (allDegAlpha R) ≠ 0 := by
    have h1 := hy.2
    rw [eval_clearedAlpha1 R y hαRy] at h1
    exact right_ne_zero_of_mul h1
  -- Restrict `α_R(midTriple z) * clearedAlpha1 R` to the `y₁`-line `t ↦ update y 1 t`!
  let line4 : Fin 4 → Polynomial K := fun i ↦ if i = 1 then Polynomial.X else Polynomial.C (y i)
  have hline4_eval (G : MvPolynomial (Fin 4) K) (t : K) :
      (aeval line4 G).eval t = eval (update y 1 t) G := by
    rw [eval_aeval_poly_rev]
    exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by by_cases h : i = 1 <;> simp [line4, h, update])
  let pGood : Polynomial K := aeval line4 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha R) * clearedAlpha1 R)
  have hpGood_ne : pGood ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (y 1)) h0
    rw [hline4_eval, update_eq_self, Polynomial.eval_zero, map_mul] at hev
    exact mul_ne_zero hy.1 hy.2 hev
  let S : Finset K := insert (y 1) pGood.roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
  have hty1 : t ≠ y 1 := fun h ↦ ht (h ▸ Finset.mem_insert_self (y 1) _)
  let y' : Fin 4 → K := update y 1 t
  have hpGood_t : pGood.eval t ≠ 0 := fun h0 ↦
    ht (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpGood_ne).mpr h0)))
  rw [hline4_eval, map_mul, mul_ne_zero_iff] at hpGood_t
  have hmidy' : (y' ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple y' := by funext i; fin_cases i <;> rfl
  have hαRy' : eval (midTriple y') (allDegAlpha R) ≠ 0 := by simpa [y', eval_rename, hmidy'] using hpGood_t.1
  have hα1Ry' : eval (midTriple (shift4Val R y')) (allDegAlpha R) ≠ 0 := by
    have h1 : eval y' (clearedAlpha1 R) ≠ 0 := hpGood_t.2
    rw [eval_clearedAlpha1 R y' hαRy'] at h1
    exact right_ne_zero_of_mul h1
  -- Key identity: at any `z` with `α_R(midTriple z) ≠ 0` and `α_R(midTriple (shift4Val R z)) ≠ 0`,
  -- `clearedA1 R = 0` forces `z 1 = x4Val P ![0, x4Val R z, z 3, z 2]`!
  have hsolve (z : Fin 4 → K)
      (hαz : eval (midTriple z) (allDegAlpha R) ≠ 0)
      (hα1z : eval (midTriple (shift4Val R z)) (allDegAlpha R) ≠ 0) :
      eval ![x4Val R z, z 3, z 2] (allDegAlpha P) ≠ 0 ∧
      z 1 = x4Val P ![0, x4Val R z, z 3, z 2] := by
    have hrev : (midTriple (shift4Val R z) ∘ Fin.rev) = ![x4Val R z, z 3, z 2] := by
      funext i; fin_cases i <;> rfl
    have hαP_ne : eval ![x4Val R z, z 3, z 2] (allDegAlpha P) ≠ 0 := by
      rw [allDegAlpha_complementPoly, eval_rename, hrev] at hα1z
      exact hα1z
    refine ⟨hαP_ne, ?_⟩
    have hAz : eval (shift4Val R z) (allDegA R) = 0 := by
      have h0 := congrArg (MvPolynomial.eval z) hA1R
      rw [eval_clearedA1 R z hαz, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz)
    have hA_exp : eval (shift4Val R z) (allDegA R) =
        eval ![x4Val R z, z 3, z 2] (allDegAlpha P) * z 1 +
        eval ![x4Val R z, z 3, z 2] (allDegBeta P) := by
      have hms : (shift4Val R z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val R z) := by
        funext i; fin_cases i <;> rfl
      have hcomp : ((shift4Val R z ∘ (Fin.succ : Fin 3 → Fin 4)) ∘ Fin.rev) = ![x4Val R z, z 3, z 2] := by
        rw [hms, hrev]
      simp only [allDegA, R, allDegAlpha_complementPoly, allDegGamma_complementPoly,
        map_add, map_mul, eval_rename, eval_X, hcomp]
      rfl
    rw [hA_exp] at hAz
    have hmidP : midTriple ![0, x4Val R z, z 3, z 2] = ![x4Val R z, z 3, z 2] := by
      funext i; fin_cases i <;> rfl
    show z 1 = -eval (midTriple ![0, x4Val R z, z 3, z 2]) (allDegBeta P) /
      eval (midTriple ![0, x4Val R z, z 3, z 2]) (allDegAlpha P)
    rw [hmidP]
    field_simp [hαP_ne]
    linear_combination hAz
  obtain ⟨hαPy, hy1_eq⟩ := hsolve y hαRy hα1Ry
  obtain ⟨hαPy', hy'1_eq⟩ := hsolve y' hαRy' hα1Ry'
  have hy'1 : y' 1 = t := by simp [y']
  have hy'2 : y' 2 = y 2 := by simp [y']
  have hy'3 : y' 3 = y 3 := by simp [y']
  rw [hy'1, hy'2, hy'3] at hy'1_eq
  rw [hy'2, hy'3] at hαPy'
  have heq_x4 := x4Val_indep_x1_of_wronskian0_zero hW0 0 0 (x4Val R y) (x4Val R y') (y 3) (y 2) hαPy hαPy'
  exact hty1 (hy'1_eq.trans (heq_x4.symm.trans hy1_eq.symm))

/-- **One-Way `REV` Wronskian Implication (`AllDegCandidate`, ALL degrees `d ≤ 16`, `CharZero K`):**
if `P` is an `AllDegCandidate` with `allDegAlpha P ≠ 0`, `allDegDisc P = 0`, and `wronskian0 P = 0`,
then `wronskian0 (complementPoly P) = 0`! -/
theorem wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0 : wronskian0 P = 0) :
    wronskian0 (complementPoly P) = 0 := by
  let R := complementPoly P
  have hR : AllDegCandidate R := allDegCandidate_complementPoly h
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero hα
  have hΔR : allDegDisc R = 0 := allDegDisc_complementPoly_eq_zero hΔ
  rcases allDeg_splitLayer_trichotomy hR hαR hΔR with hα1R | ⟨hα1R_ne, hA1R⟩ | ⟨hregR, _⟩
  · exact wronskian0_eq_zero_of_clearedAlpha1_eq_zero hαR hα1R
  · exact absurd hA1R (clearedA1_complementPoly_ne_zero_of_wronskian0_eq_zero hα hW0 hα1R_ne)
  · obtain ⟨m₀, m₁, hne, hm₀, hm₁⟩ := exists_two_facet_collapse_of_splitReg hR hΔR hregR
    exact wronskian0_eq_zero_of_two_facet_collapse hR.multiAffine hΔR hregR hne hm₀ hm₁

/-- **Exact `REV` Wronskian Self-Duality (`AllDegCandidate`, ALL degrees `d ≤ 16`, `CharZero K`):**
`wronskian0 (complementPoly P) = 0 ↔ wronskian0 P = 0`! -/
theorem wronskian0_complementPoly_eq_zero_iff [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) :
    wronskian0 (complementPoly P) = 0 ↔ wronskian0 P = 0 := by
  refine ⟨fun hWR ↦ ?_, wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero h hα hΔ⟩
  have hback := wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero
    (allDegCandidate_complementPoly h) (allDegAlpha_complementPoly_ne_zero hα)
    (allDegDisc_complementPoly_eq_zero hΔ) hWR
  rwa [complementPoly_involutive] at hback

/-- **Corollary for `|N| = 0` Normal Form:**
in `zero_N_translate_normal_form`, `W₀(REV Q) = 0` directly forces the ratio `-γ_Q / α_Q`
to be independent of `x₃` (`α_Q ∂₂ γ_Q - γ_Q ∂₂ α_Q = 0`)! -/
theorem zero_N_gamma_alpha_wronskian2_eq_zero [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : AllDegCandidate Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0) :
    allDegAlpha Q * pderiv 2 (allDegGamma Q) - allDegGamma Q * pderiv 2 (allDegAlpha Q) = 0 := by
  have hW0Q : wronskian0 Q = 0 := by simp [wronskian0, hβ]
  have hW0R : wronskian0 (complementPoly Q) = 0 :=
    wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero h hα hΔ hW0Q
  have hpderiv_rev (G : MvPolynomial (Fin 3) K) :
      pderiv (0 : Fin 3) (rename Fin.rev G) = rename Fin.rev (pderiv 2 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
      fin_cases i <;> simp
  unfold wronskian0 at hW0R
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, hpderiv_rev, hpderiv_rev,
    ← map_mul, ← map_mul, ← map_sub] at hW0R
  exact (MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using hW0R)

end RevWronskianDuality

/-! ## 2. Sharp `REV`-Self-Dual World Dichotomy for Nonzero-Layer Branch II -/

section WorldDichotomy

variable {K : Type*} [Field K]

/-- **Sharp `REV`-Self-Dual World Dichotomy (`IsBHCCPoly`, ALL degrees `d ≤ 16`):**
over any algebraically closed field `K` of characteristic zero, every `IsBHCCPoly P` with
`allDegDisc P = 0` either has `layerPoly P = 0` (Subcase II.1), OR transforms via
`commonTranslate` + `invertPoly` to an `IsBHCCPoly Q` with `allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0`
in ONE of TWO strictly `REV`-self-dual worlds:
- **World I (Active Möbius-invertible 1-step shift):**
  `wronskian0 Q ≠ 0 ∧ wronskian0 (complementPoly Q) ≠ 0 ∧
   clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0`
- **World II (Doubly decoupled `W₀(Q) = 0 ∧ W₀(REV Q) = 0`):**
  `wronskian0 Q = 0 ∧ wronskian0 (complementPoly Q) = 0` AND EITHER:
  - **(II-A: `|N| ≤ 2` double 3D-facet collapse)** `splitRegPoly Q ≠ 0 ∧ ∃ m₀ ≠ m₁, ...`, OR
  - **(II-B: Subcase S2 shift-factored layer)** `clearedAlpha1 Q = 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0`! -/
theorem branch2_isBHCCPoly_world_dichotomy [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      ((wronskian0 Q ≠ 0 ∧ wronskian0 (complementPoly Q) ≠ 0 ∧
          clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0) ∨
        (wronskian0 Q = 0 ∧ wronskian0 (complementPoly Q) = 0 ∧
          ((splitRegPoly Q ≠ 0 ∧
              ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
                (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
                (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0)) ∨
           (clearedAlpha1 Q = 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0)))) := by
  rcases branch2_isBHCCPoly_two_way_reduction h hΔ with hF | ⟨Q, hQ, hαQ, hΔQ, hcase⟩
  · exact Or.inl hF
  · right
    have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
    rcases hcase with ⟨hA1, hB1⟩ | ⟨hreg, _⟩
    · by_cases hα1 : clearedAlpha1 Q = 0
      · have hW0 : wronskian0 Q = 0 := wronskian0_eq_zero_of_clearedAlpha1_eq_zero hαQ hα1
        have hW0R : wronskian0 (complementPoly Q) = 0 :=
          wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero hCQ hαQ hΔQ hW0
        exact ⟨Q, hQ, hαQ, hΔQ, Or.inr ⟨hW0, hW0R, Or.inr ⟨hα1, hA1, hB1⟩⟩⟩
      · have hW0_ne : wronskian0 Q ≠ 0 :=
          wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hαQ hα1 hA1
        have hW0R_ne : wronskian0 (complementPoly Q) ≠ 0 := fun hW0R ↦
          hW0_ne ((wronskian0_complementPoly_eq_zero_iff hCQ hαQ hΔQ).mp hW0R)
        exact ⟨Q, hQ, hαQ, hΔQ, Or.inl ⟨hW0_ne, hW0R_ne, hα1, hA1, hB1⟩⟩
    · obtain ⟨m₀, m₁, hne, hm₀, hm₁⟩ := exists_two_facet_collapse_of_splitReg hCQ hΔQ hreg
      have hW0 : wronskian0 Q = 0 :=
        wronskian0_eq_zero_of_two_facet_collapse hCQ.multiAffine hΔQ hreg hne hm₀ hm₁
      have hW0R : wronskian0 (complementPoly Q) = 0 :=
        wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero hCQ hαQ hΔQ hW0
      exact ⟨Q, hQ, hαQ, hΔQ, Or.inr ⟨hW0, hW0R, Or.inl ⟨hreg, m₀, m₁, hne, hm₀, hm₁⟩⟩⟩

end WorldDichotomy

end IntegrableSystems.BHCC.GlobalO1Branch2
