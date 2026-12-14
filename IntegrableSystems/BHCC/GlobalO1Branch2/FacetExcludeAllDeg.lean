module

public import IntegrableSystems.BHCC.GlobalO1Branch2.PoleEscapeAllDeg
public import IntegrableSystems.BHCC.Quadric.OneStepSetup

/-!
# All-degree Facet-Collapse Structural & Obstruction Theorems (`d ≤ 16`)

This module builds the core arbitrary-degree (`d ≤ 16`) structural machinery for the strict
3D-facet collapse stratum `hFacet` (`splitRegPoly P ≠ 0 ∧ ∃ m₀, ∀ v, v m₀ = false → clearedGradY P v = 0`):

1. **All-degree Direction-Order Reversal (`revDirPoly`) Transport:**
   - `allDegCandidate_revDirPoly`, `e1Edge_revDirPoly_iff`, `isBHCCPoly_revDirPoly`;
   - `allDegAlpha_revDirPoly`, ..., `allDegDisc_revDirPoly`, `allDegA_revDirPoly`, `allDegB_revDirPoly`,
     `splitRegPoly_revDirPoly`, `clearedGradX_revDirPoly`, `clearedGradY_revDirPoly`;
   - `facet_collapse_revDirPoly`: reduces `m₀ = 3` cleanly to `m₀ = 0` and `m₀ = 2` cleanly to `m₀ = 1`!

2. **All-degree UFD Off-Facet Factorization Obstruction (`not_solve_indep_of_off_facet`):**
   - For ANY irreducible, full-support, multiaffine `P` of arbitrary degree `d ≤ 16` and ANY
     direction `m₀ : Fin 4`, the top-vertex solve cannot be independent of the opposite 3D facet
     `{v : v m₀ = false}`!

3. **All-degree Layer Chain Rule & Shift Dominance (`pderiv_midToFin5_layerPoly`,
   `eq_zero_of_eval_shift_eq_zero_of_wronskian0_ne_zero`)**

4. **All-degree `N = ∅` Constant-`φ` Theorem (`const_phi_of_zero_N`):**
   - Over any characteristic-zero field `K`, if `splitRegPoly P ≠ 0` and all four weight-3 shifted
     derivatives vanish (`∀ n, clearedGradY P (lagW3 n) = 0`), then `φ = -β/α` is identically a
     constant `c₀ : K` (`allDegBeta P = -(C c₀) * allDegAlpha P` and
     `allDegDelta P = -(C c₀) * allDegGamma P`)!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. All-degree `revDirPoly` invariance & layer transport -/

section RevDirTransport

variable {K : Type*} [Field K]

theorem allDegCandidate_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : AllDegCandidate (revDirPoly P) where
  irreducible := irreducible_revDirPoly h.irreducible
  fullSupport := fullSupport_revDirPoly h.fullSupport
  multiAffine := isMultiAffine_revDirPoly h.multiAffine
  consistent := consistent5_revDirPoly h.consistent

private theorem revVertex_insertNth4 (d : Fin 4) (b : Bool) (w : Vertex 3) :
    revVertex (Fin.insertNth d b w : Vertex 4) = (Fin.insertNth d.rev b (revVertex w) : Vertex 4) := by
  revert d b w; decide

private theorem edgeCoeffs_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) :
    edgeCoeffs d w (revDirPoly P) f =
      edgeCoeffs d.rev (revVertex w) P (fun v ↦ f (revVertex v)) := by
  have hQMA := isMultiAffine_revDirPoly hMA
  have hbil (x y : K) :
      bil (edgeCoeffs d w (revDirPoly P) f) x y =
        bil (edgeCoeffs d.rev (revVertex w) P (fun v ↦ f (revVertex v))) x y := by
    have h1 := (edgeBilinear_eval d w (revDirPoly P) (hQMA _) (hQMA _)).1 f ![x, y]
    have h2 := (edgeBilinear_eval d.rev (revVertex w) P (hMA _) (hMA _)).1
      (fun v ↦ f (revVertex v)) ![x, y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rw [← h1, ← h2]
    change eval (replaceEdge d w f ![x, y]) (revDirPoly P) =
      eval (replaceEdge d.rev (revVertex w) (fun v ↦ f (revVertex v)) ![x, y]) P
    rw [eval_revDirPoly]
    congr 2
    funext v
    by_cases h0 : v = Fin.insertNth d.rev false (revVertex w)
    · subst h0
      have hr : revVertex (Fin.insertNth d.rev false (revVertex w) : Vertex 4) =
          Fin.insertNth d false w := by
        rw [revVertex_insertNth4]; simp
      have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := fun h ↦ by
        simpa using congrFun h d
      have hne' : (Fin.insertNth d.rev false (revVertex w) : Vertex 4) ≠
          Fin.insertNth d.rev true (revVertex w) := fun h ↦ by
        simpa using congrFun h d.rev
      simp [hr, replaceEdge, hne, hne']
    · by_cases h1 : v = Fin.insertNth d.rev true (revVertex w)
      · subst h1
        have hr : revVertex (Fin.insertNth d.rev true (revVertex w) : Vertex 4) =
            Fin.insertNth d true w := by
          rw [revVertex_insertNth4]; simp
        simp [hr, replaceEdge]
      · have hr0 : revVertex v ≠ Fin.insertNth d false w := fun h ↦ h0 <| by
          have := congrArg revVertex h
          rw [revVertex_involutive, revVertex_insertNth4] at this
          exact this
        have hr1 : revVertex v ≠ Fin.insertNth d true w := fun h ↦ h1 <| by
          have := congrArg revVertex h
          rw [revVertex_involutive, revVertex_insertNth4] at this
          exact this
        simp [replaceEdge, h0, h1, hr0, hr1]
  have h00 := hbil 0 0
  have h10 := hbil 1 0
  have h01 := hbil 0 1
  have h11 := hbil 1 1
  simp only [bil, mul_zero, mul_one, add_zero, zero_add] at h00 h10 h01 h11
  funext k
  fin_cases k
  · change edgeCoeffs d w (revDirPoly P) f 0 = edgeCoeffs d.rev (revVertex w) P (fun v ↦ f (revVertex v)) 0
    linear_combination h11 - h10 - h01 + h00
  · change edgeCoeffs d w (revDirPoly P) f 1 = edgeCoeffs d.rev (revVertex w) P (fun v ↦ f (revVertex v)) 1
    linear_combination h10 - h00
  · change edgeCoeffs d w (revDirPoly P) f 2 = edgeCoeffs d.rev (revVertex w) P (fun v ↦ f (revVertex v)) 2
    linear_combination h01 - h00
  · exact h00

theorem edgeSectionMinorsZero_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : Fin 4) (w : Vertex 3)
    (hm : EdgeSectionMinorsZero P d.rev (revVertex w)) :
    EdgeSectionMinorsZero (revDirPoly P) d w := by
  intro f
  have hc : (fun i ↦ edgeCoeffs d w (revDirPoly P) (f i)) =
      (fun i ↦ edgeCoeffs d.rev (revVertex w) P (fun v ↦ f i (revVertex v))) :=
    funext fun i ↦ edgeCoeffs_revDirPoly hMA d w (f i)
  simpa only [hc] using hm (fun i v ↦ f i (revVertex v))

theorem e1Edge_revDirPoly_iff [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) :
    E1Edge (polyFn (revDirPoly P)) ↔ E1Edge (polyFn P) := by
  have hQMA := isMultiAffine_revDirPoly hMA
  have hQIrr := irreducible_revDirPoly hIrr
  have hQFS := fullSupport_revDirPoly hFS
  rw [e1Edge_iff_sectionMinors hQIrr hQMA hQFS, e1Edge_iff_sectionMinors hIrr hMA hFS]
  constructor
  · intro h d
    obtain ⟨w, hw⟩ := h d.rev
    refine ⟨revVertex w, fun hm ↦ hw ?_⟩
    exact edgeSectionMinorsZero_revDirPoly hMA d.rev w (by simpa using hm)
  · intro h d
    obtain ⟨w, hw⟩ := h d.rev
    refine ⟨revVertex w, fun hm ↦ hw ?_⟩
    have hm' := edgeSectionMinorsZero_revDirPoly hQMA d.rev w (by simpa using hm)
    rwa [revDirPoly_involutive] at hm'

theorem isBHCCPoly_revDirPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    IsBHCCPoly (revDirPoly P) := by
  obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
  exact isBHCCPoly_of_allDegCandidate (allDegCandidate_revDirPoly hC)
    ((e1Edge_revDirPoly_iff hC.irreducible hC.multiAffine hC.fullSupport).mpr hE)

theorem allDegDelta_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegDelta (revDirPoly P) = allDegDelta P := by
  unfold allDegDelta; rw [layerPoly_revDirPoly]

theorem allDegAlpha_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegAlpha (revDirPoly P) = allDegAlpha P := by
  unfold allDegAlpha; rw [layerPoly_revDirPoly, allDegDelta_revDirPoly]

theorem allDegBeta_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegBeta (revDirPoly P) = allDegBeta P := by
  unfold allDegBeta; rw [layerPoly_revDirPoly, allDegDelta_revDirPoly]

theorem allDegGamma_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegGamma (revDirPoly P) = allDegGamma P := by
  unfold allDegGamma; rw [layerPoly_revDirPoly, allDegDelta_revDirPoly]

theorem allDegDisc_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegDisc (revDirPoly P) = allDegDisc P := by
  simp [allDegDisc, allDegAlpha_revDirPoly, allDegBeta_revDirPoly,
    allDegGamma_revDirPoly, allDegDelta_revDirPoly]

theorem allDegA_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegA (revDirPoly P) = allDegA P := by
  simp [allDegA, allDegAlpha_revDirPoly, allDegGamma_revDirPoly]

theorem allDegB_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    allDegB (revDirPoly P) = allDegB P := by
  simp [allDegB, allDegBeta_revDirPoly, allDegDelta_revDirPoly]

theorem splitRegPoly_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    splitRegPoly (revDirPoly P) = splitRegPoly P := by
  simp [splitRegPoly, clearedAlpha1, clearedA1, allDegAlpha_revDirPoly,
    allDegBeta_revDirPoly, allDegA_revDirPoly]

theorem allDegLayerGrad_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    allDegLayerGrad (revDirPoly P) v = allDegLayerGrad P (revVertex v) := by
  unfold allDegLayerGrad
  rw [pderiv_revDirPoly]
  change rename weightFin5 (rename revVertex (pderiv (revVertex v) P)) = _
  rw [rename_rename]
  have hcomp : weightFin5 ∘ revVertex = weightFin5 := funext weightFin5_revVertex
  rw [hcomp]; rfl

theorem clearedGradX_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    clearedGradX (revDirPoly P) v = clearedGradX P (revVertex v) := by
  simp [clearedGradX, allDegAlpha_revDirPoly, allDegBeta_revDirPoly, allDegLayerGrad_revDirPoly]

theorem clearedGradY_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    clearedGradY (revDirPoly P) v = clearedGradY P (revVertex v) := by
  simp [clearedGradY, allDegAlpha_revDirPoly, allDegBeta_revDirPoly, clearedGradX_revDirPoly]

/-- Applying `revDirPoly` transports strict 3D-facet collapse from direction `m₀` to `m₀.rev`
(so `m₀ = 3` reduces to `m₀ = 0`, and `m₀ = 2` reduces to `m₀ = 1`!). -/
theorem facet_collapse_revDirPoly {P : MvPolynomial (Vertex 4) K} {m₀ : Fin 4}
    (hfac : ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0) :
    ∀ v : Vertex 4, v m₀.rev = false → clearedGradY (revDirPoly P) v = 0 := by
  intro v hv
  rw [clearedGradY_revDirPoly]
  exact hfac (revVertex v) (by simpa [revVertex] using hv)

end RevDirTransport

/-! ## 2. All-degree UFD Off-Facet Factorization Obstruction (`d ≤ 16`) -/

section UFDFacetObstruction

variable {K : Type*} [Field K]

private theorem degreeOf_eq_zero_of_forall_support {σ : Type*} [DecidableEq σ]
    {Q : MvPolynomial σ K} {v : σ} (h : ∀ m ∈ Q.support, m v = 0) :
    Q.degreeOf v = 0 := by
  rw [degreeOf_def]
  exact Multiset.count_eq_zero.mpr fun hv ↦ by
    obtain ⟨m, hm, hmv⟩ := mem_degrees.mp hv
    exact (Finsupp.mem_support_iff.mp hmv) (h m (mem_support_iff.mpr hm))

private theorem degreeOf_aeval_off_eq_zero (m₀ : Fin 4) (u₀ : Vertex 4 → K)
    (Q : MvPolynomial (Vertex 4) K) {v : Vertex 4} (hv : v m₀ = false) :
    (aeval (fun w : Vertex 4 ↦ if w m₀ = true then X w else C (u₀ w)) Q).degreeOf v = 0 := by
  classical
  apply degreeOf_eq_zero_of_forall_support
  intro m hm
  induction Q using MvPolynomial.induction_on generalizing m with
  | C a =>
    simp only [aeval_C, algebraMap_eq] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have hc0 : (C a : MvPolynomial (Vertex 4) K).coeff m = 0 := by
        rw [coeff_C, ite_eq_right (Ne.symm hne)]
      exact (mem_support_iff.mp hm) hc0
    subst hm0; simp
  | add p q hp hq =>
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with hmp | hmq
    · exact hp m hmp
    · exact hq m hmq
  | mul_X p w ih =>
    rw [map_mul, aeval_X] at hm
    by_cases hw : w m₀ = true
    · rw [ite_eq_left hw] at hm
      rcases Finset.mem_add.mp (support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm₂' : m₂ = Finsupp.single w 1 := by
        rw [support_X] at hm₂; exact Finset.mem_singleton.mp hm₂
      subst hm₂'
      have hne : v ≠ w := fun h ↦ by rw [h, hw] at hv; exact Bool.noConfusion hv
      simp [ih m₁ hm₁, Finsupp.single_eq_of_ne hne]
    · rw [ite_eq_right hw] at hm
      rcases Finset.mem_add.mp (support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm₂' : m₂ = 0 := by
        by_contra hne
        have hc0 : (C (u₀ w) : MvPolynomial (Vertex 4) K).coeff m₂ = 0 := by
          rw [coeff_C, ite_eq_right (Ne.symm hne)]
        exact (mem_support_iff.mp hm₂) hc0
      subst hm₂'
      simpa using ih m₁ hm₁

private theorem pderiv_top4V_aeval_on (m₀ : Fin 4) (u₀ : Vertex 4 → K)
    (Q : MvPolynomial (Vertex 4) K) :
    pderiv top4V (aeval (fun w : Vertex 4 ↦ if w m₀ = true then X w else C (u₀ w)) Q) =
      aeval (fun w : Vertex 4 ↦ if w m₀ = true then X w else C (u₀ w)) (pderiv top4V Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    by_cases hw : w = top4V
    · subst hw
      have htop : (top4V : Vertex 4) m₀ = true := rfl
      simp [htop]
    · by_cases hwm : w m₀ = true
      · simp [hw, hwm]
      · simp [hw, hwm]

/-- **All-degree UFD Off-Facet Factorization Obstruction (`d ≤ 16`)**:
for ANY irreducible, full-support, multiaffine polynomial `P : MvPolynomial (Vertex 4) K` over an
infinite field `K` and ANY direction `m₀ : Fin 4`, the top-vertex rational solve of `P` CANNOT be
independent of the opposite 3D facet `{v : v m₀ = false}`! -/
theorem not_solve_indep_of_off_facet [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) (m₀ : Fin 4)
    (hindep : ∀ f u₀ : Vertex 4 → K, (∀ v : Vertex 4, v m₀ = true → u₀ v = f v) →
      eval f (pderiv top4V P) * eval u₀ P = eval u₀ (pderiv top4V P) * eval f P) :
    False := by
  classical
  have hA_ne : pderiv top4V P ≠ 0 := by
    intro h0
    have hdeg := mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V)
    have hle1 := hMA top4V
    have hex : ∃ m ∈ P.support, m top4V ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdeg (degreeOf_eq_zero_of_forall_support hall)
    obtain ⟨m, hmP, hm_nz⟩ := hex
    have hm_le : m top4V ≤ 1 := (monomial_le_degreeOf top4V hmP).trans hle1
    have hm1 : m top4V = 1 := by omega
    have hc : (pderiv top4V P).coeff (m - Finsupp.single top4V 1) = 0 := by rw [h0]; rfl
    rw [coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v
      by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd] at hc
    have hsub0 : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by simp [hm1]
    rw [hsub0, Nat.cast_zero, zero_add, mul_one] at hc
    exact (mem_support_iff.mp hmP) hc
  obtain ⟨u₀, hu₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_ne
  let subOn : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun w : Vertex 4 ↦ if w m₀ = true then X w else C (u₀ w))
  let A_on : MvPolynomial (Vertex 4) K := subOn (pderiv top4V P)
  let P_on : MvPolynomial (Vertex 4) K := subOn P
  have heval_sub (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
      eval f (subOn Q) = eval (fun w ↦ if w m₀ = true then f w else u₀ w) Q := by
    rw [aeval_def, eval_eval₂]
    have hid : (MvPolynomial.eval f).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
      ext z; simp
    rw [hid]
    change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
    congr 1; funext w
    by_cases hw : w m₀ = true <;> simp [hw]
  have hAon_ne : A_on ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval u₀) h0
    rw [heval_sub, map_zero] at hev
    have hfun : (fun w ↦ if w m₀ = true then u₀ w else u₀ w) = u₀ := by
      funext w; split_ifs <;> rfl
    rw [hfun] at hev
    exact hu₀ hev
  have hPon_ne : P_on ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv top4V) h0
    rw [map_zero] at hpd
    exact hAon_ne (by simpa only [P_on, A_on, subOn, pderiv_top4V_aeval_on] using hpd)
  have hpoly_eq : pderiv top4V P * P_on = A_on * P := by
    refine MvPolynomial.funext fun f ↦ ?_
    simp only [map_mul]
    rw [heval_sub P f, heval_sub (pderiv top4V P) f]
    exact hindep f (fun w ↦ if w m₀ = true then f w else u₀ w) (fun v hv ↦ by simp [hv])
  have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hdvd : P ∣ pderiv top4V P * P_on := ⟨A_on, by rw [hpoly_eq, mul_comm]⟩
  rcases hprime.dvd_or_dvd hdvd with ⟨R, hR⟩ | ⟨R, hR⟩
  · have hR_ne : R ≠ 0 := fun h0 ↦ hA_ne (by rw [hR, h0, mul_zero])
    have hdeg_A : (pderiv top4V P).degreeOf top4V = 0 := by
      apply degreeOf_eq_zero_of_forall_support
      intro m hm
      have hmP : m + Finsupp.single top4V 1 ∈ P.support := by
        rw [mem_support_iff] at hm ⊢
        rw [coeff_pderiv] at hm
        exact left_ne_zero_of_mul hm
      have hle := (monomial_le_degreeOf top4V hmP).trans (hMA top4V)
      simp at hle
      omega
    have hdeg_mul : (P * R).degreeOf top4V = P.degreeOf top4V + R.degreeOf top4V :=
      degreeOf_mul_eq hIrr.ne_zero hR_ne
    have hdeg_P := mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V)
    rw [← hR, hdeg_A] at hdeg_mul
    omega
  · have hR_ne : R ≠ 0 := fun h0 ↦ hPon_ne (by rw [hR, h0, mul_zero])
    have hdeg_Pon : P_on.degreeOf bot4V = 0 :=
      degreeOf_aeval_off_eq_zero m₀ u₀ P rfl
    have hdeg_mul : (P * R).degreeOf bot4V = P.degreeOf bot4V + R.degreeOf bot4V :=
      degreeOf_mul_eq hIrr.ne_zero hR_ne
    have hdeg_P := mem_vars_iff_degreeOf_ne_zero.mp (hFS bot4V)
    rw [← hR, hdeg_Pon] at hdeg_mul
    omega

end UFDFacetObstruction

/-! ## 3. Univariate specialization & Wronskian helpers -/

section UnivariateHelpers

variable {K : Type*} [Field K]

private theorem eval_aeval_poly {σ : Type*} (G : MvPolynomial σ K)
    (v : σ → Polynomial K) (t : K) :
    (aeval v G).eval t = eval (fun i ↦ (v i).eval t) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem deriv_aeval_poly_line {σ : Type*} [DecidableEq σ] (k : σ) (u : σ → K)
    (G : MvPolynomial σ K) :
    (aeval (fun i ↦ if i = k then Polynomial.X else Polynomial.C (u i)) G).derivative =
      aeval (fun i ↦ if i = k then Polynomial.X else Polynomial.C (u i)) (pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
      smul_eq_mul, ih]
    by_cases hi : i = k
    · subst hi; simp; ring
    · simp [hi]; ring

/-- Over a characteristic-zero field, if `pα ≠ 0` and `pα * q' = q * pα'` in `Polynomial K`,
then `q` is a constant multiple of `pα`! -/
private theorem poly_wronskian_prop [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial K), q.natDegree ≤ n →
      pα * q.derivative = q * pα.derivative →
      ∃ c : K, q = Polynomial.C c * pα := by
  intro n
  have hcast_sub (m : ℕ) (hm : 1 ≤ m) : (((m - 1 : ℕ) : K) + 1) = (m : K) := by
    exact_mod_cast Nat.sub_add_cancel hm
  induction n with
  | zero =>
    intro q hqn hq
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hqn
    rw [hqC, Polynomial.derivative_C, mul_zero] at hq
    by_cases hc0 : q.coeff 0 = 0
    · exact ⟨0, by rw [hqC, hc0, map_zero, zero_mul]⟩
    · have hpα'0 : pα.derivative = 0 :=
        (mul_eq_zero.mp hq.symm).resolve_left (by simp [hc0])
      have hpα_deg : pα.natDegree = 0 := by
        by_contra hd
        have h0' := congrArg (fun r ↦ r.coeff (pα.natDegree - 1)) hpα'0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), hcast_sub _ (Nat.pos_of_ne_zero hd)] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr hd) h0'
      have hpαC : pα = Polynomial.C (pα.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hpα_deg)
      have hα0ne : pα.coeff 0 ≠ 0 := fun h0 ↦ hpα (by rw [hpαC, h0, map_zero])
      refine ⟨q.coeff 0 / pα.coeff 0, ?_⟩
      conv_lhs => rw [hqC]
      conv_rhs => arg 2; rw [hpαC]
      rw [← map_mul, div_mul_cancel₀ _ hα0ne]
  | succ n ih =>
    intro q hqn hq
    by_cases hle : q.natDegree ≤ n
    · exact ih q hle hq
    · have hqdeg : q.natDegree = n + 1 := by omega
      have hqne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqdeg; omega
      have hqd_ne : q.derivative ≠ 0 := by
        intro h0
        have h0' := congrArg (fun r ↦ r.coeff n) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0'
        have hlc : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
        have hcast : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; rfl
        rw [hlc, hcast] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0'
      have hpα'ne : pα.derivative ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hq
        exact mul_ne_zero hpα hqd_ne hq
      have hpα_pos : 1 ≤ pα.natDegree := by
        by_contra h0
        have hpC := Polynomial.eq_C_of_natDegree_le_zero (by omega : pα.natDegree ≤ 0)
        exact hpα'ne (by rw [hpC, Polynomial.derivative_C])
      have hqd_deg : q.derivative.natDegree = q.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le q)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (by omega : q.natDegree ≠ 0))
      have hpd_deg : pα.derivative.natDegree = pα.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le pα)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr (by omega : pα.natDegree ≠ 0))
      have hlc_qd : q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hqd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        rfl
      have hlc_pd : pα.derivative.leadingCoeff = pα.leadingCoeff * (pα.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hpd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        rfl
      have hsame_deg : pα.natDegree = q.natDegree := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_qd, hlc_pd] at hlc
        have hsub : pα.leadingCoeff * q.leadingCoeff * ((q.natDegree : K) - (pα.natDegree : K)) = 0 := by
          linear_combination hlc
        have hlc_ne := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        exact (Nat.cast_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlc_ne))).symm
      let c₁ : K := q.leadingCoeff / pα.leadingCoeff
      let q₁ : Polynomial K := q - Polynomial.C c₁ * pα
      have hq₁_wr : pα * q₁.derivative = q₁ * pα.derivative := by
        simp only [q₁, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hq
      have hq₁_deg : q₁.natDegree ≤ n := by
        have hle_max : q₁.natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (le_of_eq hqdeg) ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
        by_contra hgt
        have hq₁_eq : q₁.natDegree = n + 1 := by omega
        have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq₁_eq; omega
        have hlc0 : q₁.coeff (n + 1) = 0 := by
          simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c₁]
          have h1 : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
          have h2 : pα.coeff (n + 1) = pα.leadingCoeff := by rw [← hqdeg, ← hsame_deg]; rfl
          rw [h1, h2, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hpα), sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
          (by rw [Polynomial.leadingCoeff, hq₁_eq]; exact hlc0)
      obtain ⟨c₂, hc₂⟩ := ih q₁ hq₁_deg hq₁_wr
      exact ⟨c₁ + c₂, by rw [map_add, add_mul]; linear_combination hc₂⟩

/-- Along any single coordinate line `k : Fin 3`, vanishing Wronskian `α * ∂_k β = β * ∂_k α`
implies `α(u) * β(v) = β(u) * α(v)` for any `u, v` differing only in coordinate `k`. -/
private theorem line_cross_eq_of_wronskian_zero [CharZero K]
    {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (hWk : α * pderiv k β - β * pderiv k α = 0)
    (u v : Fin 3 → K) (huv : ∀ i, i ≠ k → u i = v i) :
    eval u α * eval v β = eval u β * eval v α := by
  let line : Fin 3 → Polynomial K := fun i ↦ if i = k then Polynomial.X else Polynomial.C (u i)
  have hline (t : K) : (fun i ↦ (line i).eval t) = update u k t := by
    funext i; by_cases hi : i = k <;> simp [line, hi]
  let pα := aeval line α
  let pβ := aeval line β
  have hwr : pα * pβ.derivative = pβ * pα.derivative := by
    apply Polynomial.funext; intro t
    have hline_eval : (fun i : Fin 3 ↦ Polynomial.eval t (if i = k then Polynomial.X else Polynomial.C (u i))) =
        update u k t := by funext i; by_cases hi : i = k <;> simp [hi]
    simp only [Polynomial.eval_mul, pα, pβ, line, deriv_aeval_poly_line, eval_aeval_poly, hline_eval]
    have h0 := congrArg (MvPolynomial.eval (update u k t)) hWk
    simp only [map_sub, map_mul, map_zero] at h0
    exact sub_eq_zero.mp h0
  have hu_eq : update u k (u k) = u := by simp
  have hv_eq : update u k (v k) = v := by
    funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [hi, huv i hi]
  by_cases hpα : pα = 0
  · have ha0 : eval u α = 0 := by
      have h := congrArg (Polynomial.eval (u k)) hpα
      simpa [pα, eval_aeval_poly, hline, hu_eq] using h
    have hb0 : eval v α = 0 := by
      have h := congrArg (Polynomial.eval (v k)) hpα
      simpa [pα, eval_aeval_poly, hline, hv_eq] using h
    rw [ha0, hb0]; ring
  · obtain ⟨c, hc⟩ := poly_wronskian_prop hpα pβ.natDegree pβ (le_refl _) hwr
    have ha := congrArg (Polynomial.eval (u k)) hc
    have hb := congrArg (Polynomial.eval (v k)) hc
    simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, eval_aeval_poly, hline,
      hu_eq, hv_eq] at ha hb
    rw [ha, hb]; ring

end UnivariateHelpers

/-! ## 4. Layer Chain Rule, Shift Dominance, and `N = ∅` Constant-`φ` Theorem (`d ≤ 16`) -/

section ZeroNConstantPhi

variable {K : Type*} [Field K]

/-- **Layer chain rule on `Fin 3` (`∂_{x_k} F` as sum of weight-`(k+1)` derivatives)**:
`pderiv (midToFin5 k) (layerPoly P)` equals the sum of `allDegLayerGrad P v` over all vertices
`v : Vertex 4` of weight `k.val + 1`. -/
theorem pderiv_midToFin5_layerPoly {P : MvPolynomial (Vertex 4) K} (k : Fin 3) :
    pderiv (midToFin5 k) (layerPoly P) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
        allDegLayerGrad P v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [layerPoly, allDegLayerGrad]
  | add p q hp hq =>
    simp only [layerPoly, allDegLayerGrad, map_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
  | mul_X p w ih =>
    simp only [layerPoly, allDegLayerGrad, map_mul, rename_X, Derivation.leibniz, pderiv_X,
      smul_eq_mul] at ih ⊢
    rw [ih, Finset.mul_sum]
    have hsingle : (rename weightFin5 p) *
          (Pi.single (M := fun _ : Fin 5 ↦ MvPolynomial (Fin 5) K) (midToFin5 k) 1 (weightFin5 w)) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
          (rename weightFin5 p) *
            (rename weightFin5 (Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) v 1 w)) := by
      by_cases hw : weightFin5 w = midToFin5 k
      · rw [hw, Pi.single_eq_same, mul_one]
        rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hvw
          simp [Pi.single_eq_of_ne (Ne.symm hvw)]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hnot
      · rw [Pi.single_eq_of_ne hw, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        have hvw : w ≠ v := fun h ↦ hw (h ▸ (Finset.mem_filter.mp hv).2)
        simp [Pi.single_eq_of_ne hvw]
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by simp [map_add, map_mul, rename_X]

/-- **Wronskian vanishing at `shift4Val` under `N = ∅`**:
if `splitRegPoly P ≠ 0` and all 15 non-top shifted derivatives vanish (`∀ v ≠ top4V, clearedGradY P v = 0`),
then for every `k : Fin 3` and every split-regular `x : Fin 4 → K`,
`(α * ∂_k β - β * ∂_k α)(midTriple (shift4Val P x)) = 0`! -/
private theorem wronskian_shift_eq_zero_of_all_nontop_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (hreg : splitRegPoly P ≠ 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY P v = 0)
    (k : Fin 3) {x : Fin 4 → K} (hsr : IsSplitRegular P x) :
    eval (midTriple (shift4Val P x))
      (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) = 0 := by
  let y : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, x5Val P x]
  have hy_mid : (y ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  have hpdF0 : eval y (pderiv (midToFin5 k) (layerPoly P)) = 0 := by
    rw [pderiv_midToFin5_layerPoly, map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    have hvne : v ≠ top4V := by
      intro htop; subst htop
      have h4 : weightFin5 (top4V : Vertex 4) = 4 := by decide
      have hm := (Finset.mem_filter.mp hv).2
      rw [h4] at hm
      fin_cases k <;> simp [midToFin5] at hm
    rw [eval_allDegLayerGrad, ← splitProfY_eq_weightFin5]
    exact (clearedGradY_eq_zero_iff_eval_split hreg v).mp (hnt v hvne) x hsr
  have hpd_ren (G : MvPolynomial (Fin 3) K) :
      pderiv (midToFin5 k) (rename midToFin5 G) = rename midToFin5 (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hinj : Function.Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : midToFin5 j ≠ midToFin5 k := fun h ↦ hjk (hinj h)
        simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]
  have hne0 : (0 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hne4 : (4 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hpd_exp :
      eval y (pderiv (midToFin5 k) (layerPoly P)) =
        eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P)) * x 1 * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P)) * x 1 +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P)) * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegDelta P)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    simp only [map_add, Derivation.leibniz, hpd_ren, pderiv_X, Pi.single_eq_of_ne hne0,
      Pi.single_eq_of_ne hne4, smul_eq_mul, mul_zero, zero_add, map_mul, eval_rename,
      eval_X, hy_mid]
    have hy0 : y 0 = x 1 := rfl
    have hy4 : y 4 = x5Val P x := rfl
    rw [hy0, hy4]; ring
  have hdisc_d :
      eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P)) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) +
        eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (pderiv k (allDegDelta P)) -
        (eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P)) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) +
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P))) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x)) ∘ pderiv k) hΔ
    simp only [Function.comp_apply, allDegDisc, map_sub, Derivation.leibniz, smul_eq_mul,
      map_add, map_mul, map_zero] at h0
    linear_combination h0
  have hdisc1 :
      eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) -
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
    simpa [allDegDisc] using h0
  rw [hpd_exp] at hpdF0
  have hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := hsr.2.1
  have hA1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x 1 +
      eval (midTriple (shift4Val P x)) (allDegGamma P) ≠ 0 := by
    have h1 := hsr.2.2.2
    have hmid_sh : (shift4Val P x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P x) := by
      funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid_sh] at h1
    exact h1
  have hx5 : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x5Val P x +
      eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 := by
    unfold x5Val x4Val
    field_simp [hα1]; ring
  let α1 := eval (midTriple (shift4Val P x)) (allDegAlpha P)
  let β1 := eval (midTriple (shift4Val P x)) (allDegBeta P)
  let γ1 := eval (midTriple (shift4Val P x)) (allDegGamma P)
  let dα1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P))
  let dβ1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P))
  let dγ1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P))
  have hcomb : (α1 * x 1 + γ1) * (α1 * dβ1 - β1 * dα1) = 0 := by
    linear_combination
      α1 ^ 2 * hpdF0 - α1 * hdisc_d -
      (α1 * (dα1 * x 1 + dγ1)) * hx5 + dα1 * hdisc1
  have hw0 := (mul_eq_zero.mp hcomb).resolve_left hA1
  simpa [map_sub, map_mul] using hw0

/-- **Univariate finite-root Wronskian contradiction**:
if along a coordinate line `j : Fin 3` (at a fixed `x : Fin 4 → K` where `splitRegPoly P ≠ 0`),
there is a nonzero univariate polynomial `pR : Polynomial K` that vanishes at `x4Val P (update x j.succ t)`
for every `t` with `splitRegPoly P (update x j.succ t) ≠ 0`, then the `j`-Wronskian
`(α * ∂_j β - β * ∂_j α)(midTriple x)` vanishes! -/
private theorem wronskian_eval_eq_zero_of_finite_roots [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (j : Fin 3) (x : Fin 4 → K)
    (hregx : eval x (splitRegPoly P) ≠ 0)
    (pR : Polynomial K) (hpR_ne : pR ≠ 0)
    (hroots : ∀ t : K, IsSplitRegular P (update x j.succ t) →
      pR.eval (x4Val P (update x j.succ t)) = 0) :
    eval (midTriple x)
      (allDegAlpha P * pderiv j (allDegBeta P) - allDegBeta P * pderiv j (allDegAlpha P)) = 0 := by
  classical
  let line3 : Fin 3 → Polynomial K :=
    fun i ↦ if i = j then Polynomial.X else Polynomial.C (midTriple x i)
  let line4 : Fin 4 → Polynomial K :=
    fun i ↦ if i = j.succ then Polynomial.X else Polynomial.C (x i)
  have hline3 (t : K) : (fun i ↦ (line3 i).eval t) = update (midTriple x) j t := by
    funext i; by_cases hi : i = j <;> simp [line3, hi]
  have hline4 (t : K) : (fun i ↦ (line4 i).eval t) = update x j.succ t := by
    funext i; by_cases hi : i = j.succ <;> simp [line4, hi]
  have hmid_upd (t : K) : midTriple (update x j.succ t) = update (midTriple x) j t := by
    funext i
    by_cases hi : i = j
    · subst hi; fin_cases i <;> simp [midTriple]
    · have hne : i.succ ≠ j.succ := fun h ↦ hi (Fin.succ_injective 3 h)
      have hmi : midTriple x i = x i.succ := by fin_cases i <;> rfl
      have hmu : midTriple (update x j.succ t) i = update x j.succ t i.succ := by fin_cases i <;> rfl
      rw [hmu, update_of_ne hne, update_of_ne hi, hmi]
  let pReg : Polynomial K := aeval line4 (splitRegPoly P)
  have hpReg_ne : pReg ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x j.succ)) h0
    rw [eval_aeval_poly, hline4, update_eq_self, Polynomial.eval_zero] at hev
    exact hregx hev
  let pα : Polynomial K := aeval line3 (allDegAlpha P)
  let pβ : Polynomial K := aeval line3 (allDegBeta P)
  have hprod_zero (t : K) :
      (pReg * ∏ s ∈ pR.roots.toFinset, (pβ + Polynomial.C s * pα)).eval t = 0 := by
    rw [Polynomial.eval_mul]
    by_cases ht : pReg.eval t = 0
    · rw [ht, zero_mul]
    · have hsr_t : IsSplitRegular P (update x j.succ t) := by
        refine (eval_splitRegPoly_ne_zero_iff P _).mp ?_
        simpa [pReg, eval_aeval_poly, hline4] using ht
      have hRt : pR.eval (x4Val P (update x j.succ t)) = 0 := hroots t hsr_t
      have hmem : x4Val P (update x j.succ t) ∈ pR.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR_ne).mpr hRt)
      rw [Polynomial.eval_prod]
      have hfac0 : (pβ + Polynomial.C (x4Val P (update x j.succ t)) * pα).eval t = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, pα, pβ,
          eval_aeval_poly, hline3, ← hmid_upd]
        have hαt := hsr_t.1
        unfold x4Val
        field_simp [hαt]; ring
      rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
  have hpoly0 : pReg * ∏ s ∈ pR.roots.toFinset, (pβ + Polynomial.C s * pα) = 0 :=
    Polynomial.funext fun t ↦ by rw [hprod_zero t, Polynomial.eval_zero]
  have hfin0 : ∏ s ∈ pR.roots.toFinset, (pβ + Polynomial.C s * pα) = 0 :=
    (mul_eq_zero.mp hpoly0).resolve_left hpReg_ne
  obtain ⟨s₀, _, hs₀⟩ := Finset.prod_eq_zero_iff.mp hfin0
  have hd0 := congrArg Polynomial.derivative hs₀
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_zero, pα, pβ, line3, deriv_aeval_poly_line] at hd0
  have hline3_at :
      (fun i : Fin 3 ↦ Polynomial.eval (midTriple x j) (if i = j then Polynomial.X else Polynomial.C (midTriple x i))) =
        midTriple x := by
    funext i; by_cases hi : i = j <;> simp [hi]
  have hev0 := congrArg (Polynomial.eval (midTriple x j)) hs₀
  have hevd := congrArg (Polynomial.eval (midTriple x j)) hd0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
    pα, pβ, eval_aeval_poly, hline3, update_eq_self, hline3_at] at hev0 hevd
  simp only [map_sub, map_mul]
  linear_combination eval (midTriple x) (allDegAlpha P) * hevd -
    eval (midTriple x) (pderiv j (allDegAlpha P)) * hev0

/-- **Polynomial dominance on `Fin 3` along `shift4Val`**:
if a polynomial `R : MvPolynomial (Fin 3) K` vanishes at `midTriple (shift4Val P x)` for all
split-regular `x`, and `α * ∂_0 β - β * ∂_0 α ≠ 0`, then `R = 0`! -/
theorem eq_zero_of_eval_shift_eq_zero_of_wronskian0_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hreg : splitRegPoly P ≠ 0)
    (hw0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) ≠ 0)
    {R : MvPolynomial (Fin 3) K}
    (hR : ∀ x : Fin 4 → K, IsSplitRegular P x → eval (midTriple (shift4Val P x)) R = 0) :
    R = 0 := by
  by_contra hRne
  let emb : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 0
  have hemb : Function.Injective emb := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
  let R4 : MvPolynomial (Fin 4) K := rename emb R
  let W0_4 : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P))
  have hW0_4_ne : W0_4 ≠ 0 := fun h0 ↦
    hw0 ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa [W0_4] using h0))
  have hR4_ne : R4 ≠ 0 := fun h0 ↦
    hRne ((MvPolynomial.rename_injective emb hemb) (by simpa [R4] using h0))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hreg hW0_4_ne) hR4_ne)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hx
  obtain ⟨⟨hregx, hW0x⟩, hRx⟩ := hx
  let pR : Polynomial K := aeval ![Polynomial.C (x 2), Polynomial.C (x 3), Polynomial.X] R
  have hpR_eval (s : K) : pR.eval s = eval ![x 2, x 3, s] R := by
    rw [eval_aeval_poly]
    exact congrArg (fun f ↦ eval f R) (funext fun i ↦ by fin_cases i <;> simp)
  have hpR_ne : pR ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x 0)) h0
    rw [hpR_eval, Polynomial.eval_zero] at hev
    apply hRx
    have hc : (x ∘ emb) = ![x 2, x 3, x 0] := by funext i; fin_cases i <;> rfl
    simpa [R4, eval_rename, hc] using hev
  have hW_zero := wronskian_eval_eq_zero_of_finite_roots (0 : Fin 3) x hregx pR hpR_ne fun t hsr_t ↦ by
    rw [hpR_eval]
    have hmt : midTriple (shift4Val P (update x (0 : Fin 3).succ t)) =
        ![x 2, x 3, x4Val P (update x (0 : Fin 3).succ t)] := by
      funext i; fin_cases i <;> rfl
    rw [← hmt]
    exact hR (update x (0 : Fin 3).succ t) hsr_t
  apply hW0x
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simpa [W0_4, eval_rename, hmid] using hW_zero

/-- Helper: differentiate `α(u[k↦t]) * β(v[k↦t]) = β(u[k↦t]) * α(v[k↦t])` at `t = u k = v k`
to obtain `α(u)² * W_k(v) = α(v)² * W_k(u)`. -/
private theorem wronskian_scale_of_cross_eq [Infinite K] {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (u v : Fin 3 → K) (huk : u k = v k)
    (hcross : ∀ t : K,
      eval (update u k t) α * eval (update v k t) β =
        eval (update u k t) β * eval (update v k t) α) :
    eval u α ^ 2 * eval v (α * pderiv k β - β * pderiv k α) =
      eval v α ^ 2 * eval u (α * pderiv k β - β * pderiv k α) := by
  let lu : Fin 3 → Polynomial K := fun i ↦ if i = k then Polynomial.X else Polynomial.C (u i)
  let lv : Fin 3 → Polynomial K := fun i ↦ if i = k then Polynomial.X else Polynomial.C (v i)
  have hlu (t : K) : (fun i ↦ (lu i).eval t) = update u k t := by
    funext i; by_cases hi : i = k <;> simp [lu, hi]
  have hlv (t : K) : (fun i ↦ (lv i).eval t) = update v k t := by
    funext i; by_cases hi : i = k <;> simp [lv, hi]
  have hpoly : aeval lu α * aeval lv β = aeval lu β * aeval lv α :=
    Polynomial.funext fun t ↦ by simp [eval_aeval_poly, hlu, hlv, hcross t]
  have hd := congrArg Polynomial.derivative hpoly
  simp only [Polynomial.derivative_mul, lu, lv, deriv_aeval_poly_line] at hd
  have hlu_at : (fun i : Fin 3 ↦ Polynomial.eval (u k) (if i = k then Polynomial.X else Polynomial.C (u i))) = u := by
    funext i; by_cases hi : i = k <;> simp [hi]
  have hlv_at : (fun i : Fin 3 ↦ Polynomial.eval (u k) (if i = k then Polynomial.X else Polynomial.C (v i))) = v := by
    funext i; by_cases hi : i = k
    · subst hi; simp [huk]
    · simp [hi]
  have hv_upd : update v k (u k) = v := by rw [huk, update_eq_self]
  have h0 := congrArg (Polynomial.eval (u k)) hpoly
  have h1 := congrArg (Polynomial.eval (u k)) hd
  simp only [Polynomial.eval_mul, Polynomial.eval_add, eval_aeval_poly, hlu, hlv,
    update_eq_self, hv_upd, hlu_at, hlv_at] at h0 h1
  simp only [map_sub, map_mul]
  linear_combination
    eval u α * eval v α * h1 -
    (eval u α * eval v (pderiv k α) + eval v α * eval u (pderiv k α)) * h0

/-- **All-degree `N = ∅` Constant-`φ` Theorem (`d ≤ 16`)**:
over any characteristic-zero field `K`, if `IsMultiAffine P`, `Consistent5 (polyFn P)`,
`allDegDisc P = 0`, `splitRegPoly P ≠ 0`, and all four weight-3 shifted derivatives vanish
(`∀ n : Fin 4, clearedGradY P (lagW3 n) = 0`), then `φ = -β/α` is identically a constant `c₀ : K`
(`allDegBeta P = -(C c₀) * allDegAlpha P ∧ allDegDelta P = -(C c₀) * allDegGamma P`)! -/
theorem const_phi_of_zero_N [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hN0 : ∀ n : Fin 4, clearedGradY P (lagW3 n) = 0) :
    ∃ c₀ : K, allDegBeta P = -(C c₀) * allDegAlpha P ∧
      allDegDelta P = -(C c₀) * allDegGamma P := by
  have hnt := allDeg_splitLayer_all_nontop_zero_of_zero_N hMA hc hΔ hreg hN0
  let W (k : Fin 3) : MvPolynomial (Fin 3) K :=
    allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)
  have hW_sh (k : Fin 3) (x : Fin 4 → K) (hsr : IsSplitRegular P x) :
      eval (midTriple (shift4Val P x)) (W k) = 0 :=
    wronskian_shift_eq_zero_of_all_nontop_zero hMA hΔ hreg hnt k hsr
  have hα_ne : allDegAlpha P ≠ 0 := by intro h0; apply hreg; simp [splitRegPoly, h0]
  -- Step 1: `W 0 = 0`!
  have hW0 : W 0 = 0 := by
    by_contra hne
    exact hne (eq_zero_of_eval_shift_eq_zero_of_wronskian0_ne_zero hreg hne (hW_sh 0))
  -- Step 2: `W 1 = 0`!
  have hW1 : W 1 = 0 := by
    by_contra hne
    have hW1_indep (a b y z : K) :
        eval ![a, y, z] (allDegAlpha P) ^ 2 * eval ![b, y, z] (W 1) =
          eval ![b, y, z] (allDegAlpha P) ^ 2 * eval ![a, y, z] (W 1) :=
      wronskian_scale_of_cross_eq (1 : Fin 3) ![a, y, z] ![b, y, z] rfl fun t ↦ by
        have h1 : update ![a, y, z] (1 : Fin 3) t = ![a, t, z] := by funext i; fin_cases i <;> rfl
        have h2 : update ![b, y, z] (1 : Fin 3) t = ![b, t, z] := by funext i; fin_cases i <;> rfl
        rw [h1, h2]
        exact line_cross_eq_of_wronskian_zero (0 : Fin 3) hW0 ![a, t, z] ![b, t, z]
          (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    let emb : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 0
    have hemb : Function.Injective emb := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
    let R4 : MvPolynomial (Fin 4) K := rename emb (W 1)
    let W1_4 : MvPolynomial (Fin 4) K := rename Fin.succ (W 1)
    have hW1_4_ne : W1_4 ≠ 0 := fun h0 ↦
      hne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa [W1_4] using h0))
    have hR4_ne : R4 ≠ 0 := fun h0 ↦
      hne ((MvPolynomial.rename_injective emb hemb) (by simpa [R4] using h0))
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hreg hW1_4_ne) hR4_ne)
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hx
    obtain ⟨⟨hregx, hW1x⟩, hRx⟩ := hx
    let pR : Polynomial K := aeval ![Polynomial.C (x 1), Polynomial.C (x 3), Polynomial.X] (W 1)
    have hpR_eval (s : K) : pR.eval s = eval ![x 1, x 3, s] (W 1) := by
      rw [eval_aeval_poly]
      exact congrArg (fun f ↦ eval f (W 1)) (funext fun i ↦ by fin_cases i <;> simp)
    have hpR_ne : pR ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (x 0)) h0
      rw [hpR_eval, Polynomial.eval_zero] at hev
      apply hRx
      have hc : (x ∘ emb) = ![x 1, x 3, x 0] := by funext i; fin_cases i <;> rfl
      simpa [R4, eval_rename, hc] using hev
    have hW_zero := wronskian_eval_eq_zero_of_finite_roots (1 : Fin 3) x hregx pR hpR_ne fun t hsr_t ↦ by
      rw [hpR_eval]
      have hmt : midTriple (shift4Val P (update x (1 : Fin 3).succ t)) =
          ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] := by
        funext i; fin_cases i <;> rfl
      have hW1_t : eval ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] (W 1) = 0 := by
        rw [← hmt]; exact hW_sh 1 (update x (1 : Fin 3).succ t) hsr_t
      have hα1_t : eval ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] (allDegAlpha P) ≠ 0 := by
        rw [← hmt]; exact hsr_t.2.1
      have hind := hW1_indep t (x 1) (x 3) (x4Val P (update x (1 : Fin 3).succ t))
      rw [hW1_t, mul_zero] at hind
      exact (mul_eq_zero.mp hind).resolve_left (pow_ne_zero 2 hα1_t)
    apply hW1x
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simpa [W1_4, W, eval_rename, hmid] using hW_zero
  -- Step 3: `W 2 = 0`!
  have hW2 : W 2 = 0 := by
    by_contra hne
    have hind01 (a b a' b' z : K) :
        eval ![a, b, z] (allDegAlpha P) * eval ![a', b', z] (allDegBeta P) =
          eval ![a, b, z] (allDegBeta P) * eval ![a', b', z] (allDegAlpha P) := by
      let e1 : Fin 3 → Fin 5 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 4
      let e2 : Fin 3 → Fin 5 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 4
      let em : Fin 3 → Fin 5 := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 4
      have hem : Function.Injective em := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [em] at h ⊢
      let poly : MvPolynomial (Fin 5) K :=
        rename e1 (allDegAlpha P) * rename e2 (allDegBeta P) -
        rename e1 (allDegBeta P) * rename e2 (allDegAlpha P)
      let midα : MvPolynomial (Fin 5) K := rename em (allDegAlpha P)
      have hmid_ne : midα ≠ 0 := fun h0 ↦
        hα_ne ((MvPolynomial.rename_injective em hem) (by simpa [midα] using h0))
      have hpoly0 : poly = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hmid_ne fun g hg ↦ ?_
        have h1 := line_cross_eq_of_wronskian_zero (0 : Fin 3) hW0 ![g 0, g 1, g 4] ![g 2, g 1, g 4]
          (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
        have h2 := line_cross_eq_of_wronskian_zero (1 : Fin 3) hW1 ![g 2, g 1, g 4] ![g 2, g 3, g 4]
          (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
        have hcm : (g ∘ em) = ![g 2, g 1, g 4] := by funext i; fin_cases i <;> rfl
        have hc1 : (g ∘ e1) = ![g 0, g 1, g 4] := by funext i; fin_cases i <;> rfl
        have hc2 : (g ∘ e2) = ![g 2, g 3, g 4] := by funext i; fin_cases i <;> rfl
        have hmne : eval ![g 2, g 1, g 4] (allDegAlpha P) ≠ 0 := by
          simpa [midα, eval_rename, hcm] using hg
        have hmul : eval ![g 2, g 1, g 4] (allDegAlpha P) * eval g poly = 0 := by
          simp only [poly, map_sub, map_mul, eval_rename, hc1, hc2]
          linear_combination eval ![g 0, g 1, g 4] (allDegAlpha P) * h2 +
            eval ![g 2, g 3, g 4] (allDegAlpha P) * h1
        exact (mul_eq_zero.mp hmul).resolve_left hmne
      have hev := congrArg (MvPolynomial.eval ![a, b, a', b', z]) hpoly0
      have hc1 : ((![a, b, a', b', z] : Fin 5 → K) ∘ e1) = ![a, b, z] := by funext i; fin_cases i <;> rfl
      have hc2 : ((![a, b, a', b', z] : Fin 5 → K) ∘ e2) = ![a', b', z] := by funext i; fin_cases i <;> rfl
      simp only [poly, map_sub, map_mul, eval_rename, hc1, hc2, map_zero] at hev
      exact sub_eq_zero.mp hev
    have hW2_indep (a b a' b' z : K) :
        eval ![a, b, z] (allDegAlpha P) ^ 2 * eval ![a', b', z] (W 2) =
          eval ![a', b', z] (allDegAlpha P) ^ 2 * eval ![a, b, z] (W 2) :=
      wronskian_scale_of_cross_eq (2 : Fin 3) ![a, b, z] ![a', b', z] rfl fun t ↦ by
        have h1 : update ![a, b, z] (2 : Fin 3) t = ![a, b, t] := by funext i; fin_cases i <;> rfl
        have h2 : update ![a', b', z] (2 : Fin 3) t = ![a', b', t] := by funext i; fin_cases i <;> rfl
        rw [h1, h2]; exact hind01 a b a' b' t
    let W2_4 : MvPolynomial (Fin 4) K := rename Fin.succ (W 2)
    have hW2_4_ne : W2_4 ≠ 0 := fun h0 ↦
      hne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa [W2_4] using h0))
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hreg hW2_4_ne)
    rw [map_mul, mul_ne_zero_iff] at hx
    obtain ⟨hregx, hW2x⟩ := hx
    let pR : Polynomial K := aeval ![Polynomial.C (x 1), Polynomial.C (x 2), Polynomial.X] (W 2)
    have hpR_eval (s : K) : pR.eval s = eval ![x 1, x 2, s] (W 2) := by
      rw [eval_aeval_poly]
      exact congrArg (fun f ↦ eval f (W 2)) (funext fun i ↦ by fin_cases i <;> simp)
    have hpR_ne : pR ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (x 3)) h0
      rw [hpR_eval, Polynomial.eval_zero] at hev
      apply hW2x
      have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      simpa [W2_4, eval_rename, hmid] using hev
    have hW_zero := wronskian_eval_eq_zero_of_finite_roots (2 : Fin 3) x hregx pR hpR_ne fun t hsr_t ↦ by
      rw [hpR_eval]
      have hmt : midTriple (shift4Val P (update x (2 : Fin 3).succ t)) =
          ![x 2, t, x4Val P (update x (2 : Fin 3).succ t)] := by
        funext i; fin_cases i <;> rfl
      have hW2_t : eval ![x 2, t, x4Val P (update x (2 : Fin 3).succ t)] (W 2) = 0 := by
        rw [← hmt]; exact hW_sh 2 (update x (2 : Fin 3).succ t) hsr_t
      have hα1_t : eval ![x 2, t, x4Val P (update x (2 : Fin 3).succ t)] (allDegAlpha P) ≠ 0 := by
        rw [← hmt]; exact hsr_t.2.1
      have hind := hW2_indep (x 2) t (x 1) (x 2) (x4Val P (update x (2 : Fin 3).succ t))
      rw [hW2_t, mul_zero] at hind
      exact (mul_eq_zero.mp hind).resolve_left (pow_ne_zero 2 hα1_t)
    apply hW2x
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simpa [W2_4, W, eval_rename, hmid] using hW_zero
  -- Step 4: Now `W 0 = W 1 = W 2 = 0`! Pick `m₀` with `α(m₀) ≠ 0`, walk 3 coordinate steps to any generic `m`!
  obtain ⟨m₀, hm₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα_ne
  let c₀ : K := -(eval m₀ (allDegBeta P)) / eval m₀ (allDegAlpha P)
  have hβ_eq : allDegBeta P = -(C c₀) * allDegAlpha P := by
    let Q := allDegBeta P + C c₀ * allDegAlpha P
    have hQ_wr (k : Fin 3) : allDegAlpha P * pderiv k Q - Q * pderiv k (allDegAlpha P) = 0 := by
      have hWk : W k = 0 := by fin_cases k <;> assumption
      simp only [Q, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
      linear_combination hWk
    have hstep (k : Fin 3) (u v : Fin 3 → K) (huv : ∀ i, i ≠ k → u i = v i)
        (huα : eval u (allDegAlpha P) ≠ 0) (huQ : eval u Q = 0) :
        eval v Q = 0 := by
      have hcross := line_cross_eq_of_wronskian_zero k (hQ_wr k) u v huv
      rw [huQ, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left huα
    have hm₀Q : eval m₀ Q = 0 := by
      simp only [Q, map_add, map_mul, eval_C, c₀]
      field_simp [hm₀]; ring
    let g1 : MvPolynomial (Fin 3) K := aeval ![X 0, C (m₀ 1), C (m₀ 2)] (allDegAlpha P)
    let g2 : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, C (m₀ 2)] (allDegAlpha P)
    have hsub1 (m : Fin 3 → K) : eval m g1 = eval ![m 0, m₀ 1, m₀ 2] (allDegAlpha P) := by
      dsimp only [g1]; rw [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval m).comp (algebraMap K (MvPolynomial (Fin 3) K)) = RingHom.id K := by
        ext z; simp
      rw [hid]
      change eval₂ (RingHom.id K) _ (allDegAlpha P) = eval₂ (RingHom.id K) _ (allDegAlpha P)
      congr 1; funext i; fin_cases i <;> simp
    have hsub2 (m : Fin 3 → K) : eval m g2 = eval ![m 0, m 1, m₀ 2] (allDegAlpha P) := by
      dsimp only [g2]; rw [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval m).comp (algebraMap K (MvPolynomial (Fin 3) K)) = RingHom.id K := by
        ext z; simp
      rw [hid]
      change eval₂ (RingHom.id K) _ (allDegAlpha P) = eval₂ (RingHom.id K) _ (allDegAlpha P)
      congr 1; funext i; fin_cases i <;> simp
    have hm₀_eq : (![m₀ 0, m₀ 1, m₀ 2] : Fin 3 → K) = m₀ := by funext i; fin_cases i <;> rfl
    have hg1_ne : g1 ≠ 0 := fun h0 ↦ hm₀ (by have := congrArg (MvPolynomial.eval m₀) h0; rwa [hsub1, hm₀_eq, map_zero] at this)
    have hg2_ne : g2 ≠ 0 := fun h0 ↦ hm₀ (by have := congrArg (MvPolynomial.eval m₀) h0; rwa [hsub2, hm₀_eq, map_zero] at this)
    have hQ0 : Q = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hg1_ne hg2_ne) fun m hm ↦ ?_
      rw [map_mul, mul_ne_zero_iff, hsub1, hsub2] at hm
      have hQ1 : eval ![m 0, m₀ 1, m₀ 2] Q = 0 :=
        hstep 0 m₀ ![m 0, m₀ 1, m₀ 2] (fun i hi ↦ by fin_cases i <;> simp at hi ⊢) hm₀ hm₀Q
      have hQ2 : eval ![m 0, m 1, m₀ 2] Q = 0 :=
        hstep 1 ![m 0, m₀ 1, m₀ 2] ![m 0, m 1, m₀ 2] (fun i hi ↦ by fin_cases i <;> simp at hi ⊢) hm.1 hQ1
      have hQ3 : eval ![m 0, m 1, m 2] Q = 0 :=
        hstep 2 ![m 0, m 1, m₀ 2] ![m 0, m 1, m 2] (fun i hi ↦ by fin_cases i <;> simp at hi ⊢) hm.2 hQ2
      have hm_eq : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
      rwa [hm_eq] at hQ3
    linear_combination hQ0
  refine ⟨c₀, hβ_eq, ?_⟩
  have hmul : allDegAlpha P * (allDegDelta P + C c₀ * allDegGamma P) = 0 := by
    have h1 := hΔ
    rw [allDegDisc, hβ_eq] at h1
    linear_combination h1
  linear_combination (mul_eq_zero.mp hmul).resolve_left hα_ne

end ZeroNConstantPhi

end IntegrableSystems.BHCC.GlobalO1Branch2
