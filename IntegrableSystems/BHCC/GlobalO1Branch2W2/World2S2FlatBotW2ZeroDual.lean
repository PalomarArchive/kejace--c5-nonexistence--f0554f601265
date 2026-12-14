module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroRevS2Grad
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPoleLineClose
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Dual Package & `w2MidPolyQ` (`World2S2FlatBotW2ZeroDual`)

Combines:
- **`topAB_eq_zero_of_flatPropBotW2Zero`** (`World2S2FlatBotW2ZeroRevS2Grad`),
- **`hypWorldIIS2FifthFlatPropBotPoleVanishRevN1`** (`World2S2FlatBotRevN1Close`), and
- **`hypWorldIIS2FifthTop_of_sing_direct`** (`World2S2VPoleLineClose`),

under the single acyclic hypothesis **`hSing : HypWorldIIS2FifthSing K`** to package:
1. **`W2ZeroDualData Q`** (symmetric S2 + double pole-vanishing + `wronskian2 Q = 0` +
   nonzero weight-2 `layeredGradG` on both `Q` and `R := complementPoly Q`).
2. **`w2ZeroDualData_of_flatPropBotW2Zero`** and **`w2ZeroDualData_revDirPoly`**.
3. **`w2MidPolyQ`**, **`eval_w2MidPolyQ`**, **`eval_w2MidPolyQ_eq_layeredGradG`**, and
   **`exists_w2MidPolyQ_ne_zero`**, consumed directly by `World2S2FlatBotW2ZeroClose`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function (update update_self update_of_ne update_eq_self update_apply)
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 1: `W2ZeroDualData` & `revDirPoly` Transport -/

/-- Package of all dual S2 / double-pole-vanishing / non-singular data extracted from a
hypothetical polynomial `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` under `HypWorldIIS2FifthSing K`. -/
structure W2ZeroDualData (Q : MvPolynomial (Vertex 4) K) : Prop where
  hQ : IsBHCCPoly Q
  hα : allDegAlpha Q ≠ 0
  hΔ : allDegDisc Q = 0
  hW0 : wronskian0 Q = 0
  hW0R : wronskian0 (complementPoly Q) = 0
  hW2Q : wronskian2 Q = 0
  hα1 : clearedAlpha1 Q = 0
  hA1 : clearedA1 Q = 0
  hB1 : clearedB1 Q = 0
  hα1R : clearedAlpha1 (complementPoly Q) = 0
  hA1R : clearedA1 (complementPoly Q) = 0
  hB1R : clearedB1 (complementPoly Q) = 0
  hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0
  hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
    topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0
  hG2Q_ne : ¬ (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 → layeredGradG Q x₀ x₁ x₂ x₃ v₂ = 0)
  hG2R_ne : ¬ (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
    ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 → layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v₂ = 0)
  hS2ZQ : S2ZClosureBlockedPerturbed Q
  hS2ZR : S2ZClosureBlockedPerturbed (complementPoly Q)

private theorem allDegAlpha_rev_ne_w2d {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_w2d {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem weight_revVertex_w2d (v : Vertex 4) :
    Cube.weight (revVertex v) = Cube.weight v := by
  revert v; decide

private theorem weight_eq2_iff_exists_w2V_w2d (v : Vertex 4) :
    Cube.weight v = 2 ↔ ∃ r : Fin 6, v = w2V r := by
  revert v; decide

theorem layeredGradG_revDirPoly (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
    layeredGradG (revDirPoly P) x₀ x₁ x₂ x₃ v = layeredGradG P x₀ x₁ x₂ x₃ (revVertex v) := by
  simp only [layeredGradG, layeredGradA_revDirPoly, layeredGradB_revDirPoly,
    show revVertex bot4V = bot4V by decide]

private theorem eval_aeval_w2d {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (P : MvPolynomial σ K) :
    eval x (aeval f P) = eval (fun s ↦ eval x (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- **Extraction of `W2ZeroDualData Q` from `HypWorldIIS2FifthFlatPropBotW2Zero` + `hSing`:**
uses `topAB_eq_zero_of_flatPropBotW2Zero` on `Q`, `s2_rev_trichotomy` +
`hypWorldIIS2FifthFlatPropBotPoleVanishRevN1` to push `R := complementPoly Q` into S2, and
`fifth_split_global` + `hypWorldIIS2FifthTop_of_sing_direct hSing` + `hSing` +
`topAB_eq_zero_of_flatPropBotW2Zero` on `R`. -/
theorem w2ZeroDualData_of_flatPropBotW2Zero [IsAlgClosed K] [CharZero K]
    (hSing : HypWorldIIS2FifthSing K)
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hprop : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂))
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hS2ZQ : S2ZClosureBlockedPerturbed Q) :
    W2ZeroDualData Q := by
  have hTop : HypWorldIIS2FifthTop K := S2T.hypWorldIIS2FifthTop_of_sing_direct hSing
  have hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0 :=
    topAB_eq_zero_of_flatPropBotW2Zero hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hprop hbot
  have hRevS2 :
      clearedAlpha1 (complementPoly Q) = 0 ∧ clearedA1 (complementPoly Q) = 0 ∧
      clearedB1 (complementPoly Q) = 0 ∧ S2ZClosureBlockedPerturbed (complementPoly Q) := by
    rcases s2_rev_trichotomy hQ hα hΔ hW0 hW0R with
      ⟨hα1R, hA1R, hB1R, hS2ZR⟩ | ⟨hregR, hN1⟩ | ⟨hregR, n₀, n₁, hlt, hn₀, hn₁, hother⟩
    · exact ⟨hα1R, hA1R, hB1R, hS2ZR⟩
    · exact False.elim (hypWorldIIS2FifthFlatPropBotPoleVanishRevN1
        Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hregR hN1 hvanQ hS2ZQ)
    · exact False.elim (not_rev_N2_of_flatPropBotPoleVanish
        hQ hα hΔ hvanQ hregR hlt hn₀ hn₁ hother)
  obtain ⟨hα1R, hA1R, hB1R, hS2ZR⟩ := hRevS2
  set R := complementPoly Q
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_w2d hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_w2d hΔ
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    dsimp only [R]; rw [complementPoly_involutive]; exact hW0
  have hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ →
      topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0 := by
    have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
    rcases fifth_split_global hCR.multiAffine hcrossR hΔR hW0RR with hTR | hGR | hAR
    · exact False.elim (hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTR
        (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTR))
    · exact False.elim (hSing R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hGR)
    · by_cases hpropR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
          eval y (topB R x₀ x₁ x₂) * eval w (topA R x₀ x₁ x₂) =
            eval w (topB R x₀ x₁ x₂) * eval y (topA R x₀ x₁ x₂)
      · by_cases hbotR : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ → ∀ y : Fin 4 → K,
            eval ![x₁, x₂, x₃] (allDegBeta R) * eval y (topA R x₀ x₁ x₂) =
              eval ![x₁, x₂, x₃] (allDegAlpha R) * eval y (topB R x₀ x₁ x₂)
        · rcases flatPropBot_wronskian2_or_topAB_zero hαR hbotR with hW2R | hvanR
          · exact topAB_eq_zero_of_flatPropBotW2Zero hQR hαR hΔR hW0R hW0RR hW2R
              hα1R hA1R hB1R hAR hpropR hbotR
          · exact hvanR
        · push Not at hbotR
          obtain ⟨x₀, x₁, x₂, x₃, hgen, y, hy⟩ := hbotR
          have hTopR := topPropAt_all_of_flatProp_of_not_bot hCR.multiAffine
            (fun i ↦ hcrossR i 0) hΔR hW0RR hAR hpropR hgen y hy
          exact False.elim (hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTopR
            (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTopR))
      · have hTopR := topPropAt_all_of_flat_of_not_prop hCR.multiAffine
          (fun i ↦ hcrossR i 0) hΔR hW0RR hAR hpropR
        exact False.elim (hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTopR
          (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTopR))
  exact {
    hQ := hQ, hα := hα, hΔ := hΔ, hW0 := hW0, hW0R := hW0R, hW2Q := hW2
    hα1 := hα1, hA1 := hA1, hB1 := hB1, hα1R := hα1R, hA1R := hA1R, hB1R := hB1R
    hvanQ := hvanQ, hvanR := hvanR
    hG2Q_ne := fun hGQ ↦ hSing Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hGQ
    hG2R_ne := fun hGR ↦ hSing R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hGR
    hS2ZQ := hS2ZQ, hS2ZR := hS2ZR
  }

/-- `revDirPoly` preserves `W2ZeroDualData Q`. -/
theorem w2ZeroDualData_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : W2ZeroDualData Q) :
    W2ZeroDualData (revDirPoly Q) := by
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
    hW2Q := by rw [wronskian2_revDirPoly, h.hW2Q]
    hα1 := by rw [clearedAlpha1_revDirPoly, h.hα1]
    hA1 := hA1', hB1 := hB1'
    hα1R := by rw [complementPoly_revDirPoly, clearedAlpha1_revDirPoly, h.hα1R]
    hA1R := hA1R', hB1R := hB1R'
    hvanQ := fun x₀ x₁ x₂ hg ↦ by
      rw [genericPoleTriple_revDirPoly_iff] at hg
      have hv := h.hvanQ x₀ x₁ x₂ hg
      simp only [topA_revDirPoly, topB_revDirPoly, hv.1, hv.2, map_zero, and_self]
    hvanR := fun x₀ x₁ x₂ hg ↦ by
      rw [complementPoly_revDirPoly] at hg ⊢
      rw [genericPoleTriple_revDirPoly_iff] at hg
      have hv := h.hvanR x₀ x₁ x₂ hg
      simp only [topA_revDirPoly, topB_revDirPoly, hv.1, hv.2, map_zero, and_self]
    hG2Q_ne := fun hG0 ↦ h.hG2Q_ne fun x₀ x₁ x₂ x₃ hg v₂ hv2 ↦ by
      have h1 := hG0 x₀ x₁ x₂ x₃ ((genericPoleTriple_revDirPoly_iff Q x₀ x₁ x₂).mpr hg) (revVertex v₂)
        (by rw [weight_revVertex_w2d]; exact hv2)
      rw [layeredGradG_revDirPoly] at h1
      have hrev : revVertex (revVertex v₂) = v₂ := by funext j; simp [revVertex]
      rwa [hrev] at h1
    hG2R_ne := fun hG0 ↦ h.hG2R_ne fun x₀ x₁ x₂ x₃ hg v₂ hv2 ↦ by
      have h1 := hG0 x₀ x₁ x₂ x₃
        (by rw [complementPoly_revDirPoly]; exact (genericPoleTriple_revDirPoly_iff (complementPoly Q) x₀ x₁ x₂).mpr hg)
        (revVertex v₂) (by rw [weight_revVertex_w2d]; exact hv2)
      rw [complementPoly_revDirPoly, layeredGradG_revDirPoly] at h1
      have hrev : revVertex (revVertex v₂) = v₂ := by funext j; simp [revVertex]
      rwa [hrev] at h1
    hS2ZQ := s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hQ').1 hΔ' hA1' hB1'
    hS2ZR := s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hR').1
      (allDegDisc_rev_w2d hΔ') hA1R' hB1R'
  }

/-! ### Section 2: `w2MidPolyQ` & Bridge to `layeredGradG` -/

/-- Polynomial `m ↦ eval (midProf m) (pderiv (w2V r) (botTopDisc Q))` on `Fin 3 → K`. -/
def w2MidPolyQ (Q : MvPolynomial (Vertex 4) K) (r : Fin 6) : MvPolynomial (Fin 3) K :=
  aeval (fun v : Vertex 4 ↦ (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
    (pderiv (w2V r) (botTopDisc Q))

theorem eval_w2MidPolyQ (Q : MvPolynomial (Vertex 4) K) (r : Fin 6) (m : Fin 3 → K) :
    eval m (w2MidPolyQ Q r) = eval (midProf m) (pderiv (w2V r) (botTopDisc Q)) := by
  unfold w2MidPolyQ
  rw [eval_aeval_w2d]
  refine congrArg (fun f ↦ eval f (pderiv (w2V r) (botTopDisc Q))) (funext fun v ↦ ?_)
  dsimp only [midProf]
  generalize weightFin5 v = k
  fin_cases k <;> simp

theorem eval_w2MidPolyQ_eq_layeredGradG [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : W2ZeroDualData Q)
    (m : Fin 3 → K) (hα : eval m (allDegAlpha Q) ≠ 0) (r : Fin 6) :
    let x₀_star := -eval m (allDegGamma Q) / eval m (allDegAlpha Q)
    eval m (w2MidPolyQ Q r) = layeredGradG Q x₀_star (m 0) (m 1) (m 2) (w2V r) := by
  intro x₀_star
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple Q x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hα, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hα]; ring
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V Q) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) Q = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [eval_w2MidPolyQ]
  have h1 := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCQ.multiAffine
    x₀_star (m 0) (m 1) (m 2) hA0 hB0 (w2V r)
  rw [hm'] at h1
  exact h1.symm

/-- From `h.hG2Q_ne`, at least one of the 6 polynomials `w2MidPolyQ Q r` is nonzero! -/
theorem exists_w2MidPolyQ_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : W2ZeroDualData Q) :
    ∃ r : Fin 6, w2MidPolyQ Q r ≠ 0 := by
  by_contra hno; push Not at hno
  apply h.hG2Q_ne
  intro x₀ x₁ x₂ x₃ hgen v₂ hv2
  obtain ⟨r, rfl⟩ := (weight_eq2_iff_exists_w2V_w2d v₂).mp hv2
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀ x₁ x₂ hgen
  have hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) Q = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCQ.multiAffine x₀ x₁ x₂ x₃ hA0 hB0 (w2V r),
    ← eval_w2MidPolyQ Q r ![x₁, x₂, x₃], hno r, map_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
