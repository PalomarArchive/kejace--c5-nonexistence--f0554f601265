module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs

/-!
# Three-step reduction and two-form alternative for split quadratic layers

This module formalizes the ordinary (CAS-free) reduction of the zero-discriminant
branch (`layerAlpha P = 1`, `layerDisc P = 0`) of the quadratic O1 classification over
any infinite field `K`:

1. `mixed_first_jet_split`: universal mixed first-jet polynomial identity
   `A0 * G_v(Y) = G_{T \ {n}}(Y) * G_{v ∪ {n}}(X)` (`v n = false`) when `A1 ≠ 0`,
   derived directly from `LayeredBackground.exists_jet_tower` without localization.
2. `first_image_proportional`: when `A1 ≠ 0`, the first-image layer gradient is a
   constant scalar multiple of `A1` in every slot (`G_v(Y) = c_v * A1`).
3. `hasRegularPropGradPair_of_A1_A2_ne_zero`: when both `A1 ≠ 0` and `A2 ≠ 0`,
   shifting the first-image identity once more yields a `K`-valued regular
   proportional-gradient layered pair (`HasRegularPropGradPair P`).
4. `split_layer_alternative`: if neither `P` nor `complementPoly P` admits a regular
   proportional-gradient layered pair, then `P` or `complementPoly P` has either the
   normalized one-step (`r = 1`) or two-step (`r = 2`) shifted-product layer form.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section PolyHelpers

variable {K : Type*} [Field K]

private theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

private theorem eq_zero_of_eval_eq_zero_on_ne_zero [Infinite K] {σ : Type*}
    {p q : MvPolynomial σ K} (hq : q ≠ 0)
    (h : ∀ x : σ → K, eval x q ≠ 0 → eval x p = 0) : p = 0 := by
  have hpq : p * q = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul, map_zero]
    by_cases hqx : eval x q = 0
    · rw [hqx, mul_zero]
    · rw [h x hqx, zero_mul]
  exact (mul_eq_zero.mp hpq).resolve_right hq

private theorem eq_affine_of_totalDegree_le_one {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ K} (h : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C]
  have hsum_coeff :
      (∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i).coeff d =
        ∑ i : σ, p.coeff (Finsupp.single i 1) * (if Finsupp.single i 1 = d then 1 else 0) := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
  rw [hsum_coeff]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [ite_true]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    have hne : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne]
  · simp only [Ne.symm hd0, ite_false, zero_add]
    by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
    · obtain ⟨v, hv⟩ : ∃ v : σ, d = Finsupp.single v 1 := by
        obtain ⟨v, hvm⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hvpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
        have hvle : d v ≤ d.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) hvm
        have hveq : d v = 1 := by omega
        refine ⟨v, ?_⟩
        ext w
        by_cases hwv : w = v
        · subst hwv; simp [hveq]
        · rw [Finsupp.single_eq_of_ne hwv]
          by_contra hwnz
          have hwm : w ∈ d.support := Finsupp.mem_support_iff.mpr hwnz
          have hpair : d v + d w ≤ d.sum (fun _ e ↦ e) :=
            Finset.add_le_sum (s := d.support) (f := fun u ↦ d u)
              (fun _ _ ↦ Nat.zero_le _) hvm hwm (Ne.symm hwv)
          have hwpos : 0 < d w := Nat.pos_of_ne_zero hwnz
          omega
      subst hv
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv
        have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun heq ↦ by
          have h1 := congrArg (fun f : σ →₀ ℕ ↦ f v) heq
          rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at h1
          exact zero_ne_one h1
        simp [hne]
      · intro hv'; exact absurd (Finset.mem_univ v) hv'
    · have hzero : p.coeff d = 0 := by
        by_contra hne
        exact hle ((le_totalDegree (mem_support_iff.mpr hne)).trans h)
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne : Finsupp.single i (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
      simp [hne]

private theorem pderiv_zero_rename_succ (q : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 4) (rename Fin.succ q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp [Derivation.leibniz, ih, pderiv_X]

private theorem pderiv_layerPoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    pderiv i (layerPoly P) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
        rename weightFin5 (pderiv v P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [layerPoly]
  | add p q hp hq =>
    simp only [layerPoly, map_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p w ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul] at ih ⊢
    rw [ih]
    have hsum1 :
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
          rename weightFin5 (p * Pi.single (M := fun _ ↦ MvPolynomial (Vertex 4) K) v 1 w +
            X w * pderiv v p) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
          rename weightFin5 p *
            rename weightFin5 (Pi.single (M := fun _ ↦ MvPolynomial (Vertex 4) K) v 1 w) +
        X (weightFin5 w) *
          (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
            rename weightFin5 (pderiv v p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [map_add, map_mul]
    rw [hsum1]
    congr 1
    by_cases hw : weightFin5 w = i
    · rw [hw, Pi.single_eq_same, mul_one]
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        simp [Pi.single_eq_of_ne hvw.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hnot
    · rw [Pi.single_eq_of_ne hw, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have hvw : v ≠ w := by
        intro hEq; subst hEq
        exact hw (Finset.mem_filter.mp hv).2
      simp [Pi.single_eq_of_ne hvw.symm]

private theorem jetPrefix_one_eq_C {σ : Type*} (y : σ → PowerSeries K) (w : σ) :
    PolynomialJetTower.jetPrefix 1 y w = PowerSeries.C (PowerSeries.constantCoeff (y w)) := by
  ext k
  rw [PolynomialJetTower.coeff_prefix]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k => simp

private theorem eval₂_C_comp_C {σ : Type*} (P : MvPolynomial σ K) (c : σ → K) :
    eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (c w)) P = PowerSeries.C (eval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih => simp [ih]

private theorem faceJetForcing_one_eq_zero (P : MvPolynomial (Vertex 4) K)
    (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) :
    faceJetForcing P 1 x i b = 0 := by
  unfold faceJetForcing
  have hpref : PolynomialJetTower.jetPrefix 1 (fun v ↦ x (Fin.insertNth i b v)) =
      fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (x (Fin.insertNth i b v))) :=
    funext fun v ↦ jetPrefix_one_eq_C _ v
  rw [hpref, eval₂_C_comp_C]
  simp

end PolyHelpers

section SplitSetup

variable {K : Type*} [Field K]

/-! ### Split-layer coefficients, affine recurrence polynomials, and shift endomorphism -/

private def splitB (P : MvPolynomial (Vertex 4) K) : K := (layerBeta P).coeff 0
private def splitBeta1 (P : MvPolynomial (Vertex 4) K) : K := (layerBeta P).coeff (Finsupp.single 0 1)
private def splitBeta2 (P : MvPolynomial (Vertex 4) K) : K := (layerBeta P).coeff (Finsupp.single 1 1)
private def splitBeta3 (P : MvPolynomial (Vertex 4) K) : K := (layerBeta P).coeff (Finsupp.single 2 1)

private def splitG0 (P : MvPolynomial (Vertex 4) K) : K := (layerGamma P).coeff 0
private def splitG1 (P : MvPolynomial (Vertex 4) K) : K := (layerGamma P).coeff (Finsupp.single 0 1)
private def splitG2 (P : MvPolynomial (Vertex 4) K) : K := (layerGamma P).coeff (Finsupp.single 1 1)
private def splitG3 (P : MvPolynomial (Vertex 4) K) : K := (layerGamma P).coeff (Finsupp.single 2 1)

private theorem layerBeta_eq_affine {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerBeta P =
      C (splitB P) + C (splitBeta1 P) * X 0 + C (splitBeta2 P) * X 1 + C (splitBeta3 P) * X 2 := by
  have h1 := eq_affine_of_totalDegree_le_one (totalDegree_layerBeta_le h)
  rw [Fin.sum_univ_three] at h1
  simpa [splitB, splitBeta1, splitBeta2, splitBeta3, add_assoc] using h1

private theorem layerGamma_eq_affine {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerGamma P =
      C (splitG0 P) + C (splitG1 P) * X 0 + C (splitG2 P) * X 1 + C (splitG3 P) * X 2 := by
  have h1 := eq_affine_of_totalDegree_le_one (totalDegree_layerGamma_le h)
  rw [Fin.sum_univ_three] at h1
  simpa [splitG0, splitG1, splitG2, splitG3, add_assoc] using h1

private def layerU5 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 5) K :=
  X 0 + rename midToFin5 (layerGamma P)

private def layerD5 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 5) K :=
  X 4 + rename midToFin5 (layerBeta P)

private theorem layerPoly_eq_U5_mul_D5 {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    layerPoly P = layerU5 P * layerD5 P := by
  have hδ : layerDelta P = layerBeta P * layerGamma P := by
    have h0 := hΔ
    rw [layerDisc, hα, map_one, one_mul, sub_eq_zero] at h0
    exact h0
  rw [layerPoly_eq_decomp h, hα, hδ, map_one, one_mul, map_mul]
  simp only [layerU5, layerD5]
  ring

/-- The fourth layer polynomial `x4 = -β(x₁, x₂, x₃)` in `K[x₀, x₁, x₂, x₃]`. -/
private def x4Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  -(rename Fin.succ (layerBeta P))

/-- The affine shift endomorphism `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃, x₄)`. -/
private def shiftHom (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval ![X 1, X 2, X 3, x4Poly P]

private def x5Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  shiftHom P (x4Poly P)

private def x6Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  shiftHom P (x5Poly P)

private def A0Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  layerA P

private def A1Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  shiftHom P (A0Poly P)

private def A2Poly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  shiftHom P (A1Poly P)

private def profX (P : MvPolynomial (Vertex 4) K) : Fin 5 → MvPolynomial (Fin 4) K :=
  ![X 0, X 1, X 2, X 3, x4Poly P]

private def profY (P : MvPolynomial (Vertex 4) K) : Fin 5 → MvPolynomial (Fin 4) K :=
  ![X 1, X 2, X 3, x4Poly P, x5Poly P]

private def profZ (P : MvPolynomial (Vertex 4) K) : Fin 5 → MvPolynomial (Fin 4) K :=
  ![X 2, X 3, x4Poly P, x5Poly P, x6Poly P]

private def gradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval (fun w ↦ profX P (weightFin5 w)) (pderiv v P)

private def gradY (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval (fun w ↦ profY P (weightFin5 w)) (pderiv v P)

private def gradZ (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval (fun w ↦ profZ P (weightFin5 w)) (pderiv v P)

private theorem shiftHom_profX (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    shiftHom P (profX P i) = profY P i := by
  fin_cases i <;> simp [shiftHom, profX, profY, x5Poly]

private theorem shiftHom_profY (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    shiftHom P (profY P i) = profZ P i := by
  fin_cases i <;> simp [shiftHom, profY, profZ, x5Poly, x6Poly]

private theorem shiftHom_gradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    shiftHom P (gradX P v) = gradY P v := by
  unfold gradX gradY
  rw [← AlgHom.comp_apply]
  have hcomp :
      (shiftHom P).comp (aeval (fun w ↦ profX P (weightFin5 w))) =
        aeval (fun w ↦ profY P (weightFin5 w)) := by
    apply algHom_ext
    intro w
    simp [shiftHom_profX]
  rw [hcomp]

private theorem shiftHom_gradY (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    shiftHom P (gradY P v) = gradZ P v := by
  unfold gradY gradZ
  rw [← AlgHom.comp_apply]
  have hcomp :
      (shiftHom P).comp (aeval (fun w ↦ profY P (weightFin5 w))) =
        aeval (fun w ↦ profZ P (weightFin5 w)) := by
    apply algHom_ext
    intro w
    simp [shiftHom_profY]
  rw [hcomp]

private theorem eval_gradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 4 → K) :
    eval x (gradX P v) = eval (fun w ↦ eval x (profX P (weightFin5 w))) (pderiv v P) := by
  unfold gradX
  change (aeval x) (aeval (fun w ↦ profX P (weightFin5 w)) (pderiv v P)) =
    (aeval (fun w ↦ eval x (profX P (weightFin5 w)))) (pderiv v P)
  rw [← AlgHom.comp_apply]
  congr 1
  apply algHom_ext
  intro w
  simp

private theorem eval_gradY (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 4 → K) :
    eval x (gradY P v) = eval (fun w ↦ eval x (profY P (weightFin5 w))) (pderiv v P) := by
  unfold gradY
  change (aeval x) (aeval (fun w ↦ profY P (weightFin5 w)) (pderiv v P)) =
    (aeval (fun w ↦ eval x (profY P (weightFin5 w)))) (pderiv v P)
  rw [← AlgHom.comp_apply]
  congr 1
  apply algHom_ext
  intro w
  simp

private theorem eval_gradZ (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 4 → K) :
    eval x (gradZ P v) = eval (fun w ↦ eval x (profZ P (weightFin5 w))) (pderiv v P) := by
  unfold gradZ
  change (aeval x) (aeval (fun w ↦ profZ P (weightFin5 w)) (pderiv v P)) =
    (aeval (fun w ↦ eval x (profZ P (weightFin5 w)))) (pderiv v P)
  rw [← AlgHom.comp_apply]
  congr 1
  apply algHom_ext
  intro w
  simp

private theorem aeval_profX_rename_midToFin5 (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    aeval (profX P) (rename midToFin5 q) = rename Fin.succ q := by
  change ((aeval (profX P)).comp (rename midToFin5)) q = rename Fin.succ q
  congr 1
  apply algHom_ext
  intro i
  fin_cases i <;> simp [profX, midToFin5]

private theorem aeval_profX_layerU5 {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    aeval (profX P) (layerU5 P) = A0Poly P := by
  unfold layerU5
  rw [map_add, aeval_X, aeval_profX_rename_midToFin5]
  simp [profX, A0Poly, layerA, hα]

private theorem aeval_profX_layerD5 (P : MvPolynomial (Vertex 4) K) :
    aeval (profX P) (layerD5 P) = 0 := by
  unfold layerD5
  rw [map_add, aeval_X, aeval_profX_rename_midToFin5]
  simp [profX, x4Poly]

private theorem aeval_profY_layerU5 {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    aeval (profY P) (layerU5 P) = A1Poly P := by
  have hcomp :
      (shiftHom P).comp (aeval (profX P)) = aeval (profY P) := by
    apply algHom_ext
    intro i
    simp [shiftHom_profX]
  rw [← hcomp, AlgHom.comp_apply, aeval_profX_layerU5 hα]
  rfl

private theorem aeval_profY_layerD5 (P : MvPolynomial (Vertex 4) K) :
    aeval (profY P) (layerD5 P) = 0 := by
  have hcomp :
      (shiftHom P).comp (aeval (profX P)) = aeval (profY P) := by
    apply algHom_ext
    intro i
    simp [shiftHom_profX]
  rw [← hcomp, AlgHom.comp_apply, aeval_profX_layerD5, map_zero]

private theorem aeval_profZ_layerD5 (P : MvPolynomial (Vertex 4) K) :
    aeval (profZ P) (layerD5 P) = 0 := by
  have hcomp :
      (shiftHom P).comp (aeval (profY P)) = aeval (profZ P) := by
    apply algHom_ext
    intro i
    simp [shiftHom_profY]
  rw [← hcomp, AlgHom.comp_apply, aeval_profY_layerD5, map_zero]

private theorem aeval_profX_layerPoly {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    aeval (profX P) (layerPoly P) = 0 := by
  rw [layerPoly_eq_U5_mul_D5 h hα hΔ, map_mul, aeval_profX_layerD5, mul_zero]

private theorem aeval_profY_layerPoly {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    aeval (profY P) (layerPoly P) = 0 := by
  rw [layerPoly_eq_U5_mul_D5 h hα hΔ, map_mul, aeval_profY_layerD5, mul_zero]

private theorem aeval_profZ_layerPoly {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    aeval (profZ P) (layerPoly P) = 0 := by
  rw [layerPoly_eq_U5_mul_D5 h hα hΔ, map_mul, aeval_profZ_layerD5, mul_zero]

private theorem eval_profX_P {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) (x : Fin 4 → K) :
    eval (fun w ↦ eval x (profX P (weightFin5 w))) P = 0 := by
  rw [← eval_layerPoly (x := fun i ↦ eval x (profX P i))]
  have h1 : eval (fun i ↦ eval x (profX P i)) (layerPoly P) =
      eval x (aeval (profX P) (layerPoly P)) := by
    change (aeval (fun i ↦ eval x (profX P i))) (layerPoly P) =
      ((aeval x).comp (aeval (profX P))) (layerPoly P)
    congr 1
    apply algHom_ext
    intro i; simp
  rw [h1, aeval_profX_layerPoly h hα hΔ, map_zero]

private theorem eval_profY_P {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) (x : Fin 4 → K) :
    eval (fun w ↦ eval x (profY P (weightFin5 w))) P = 0 := by
  rw [← eval_layerPoly (x := fun i ↦ eval x (profY P i))]
  have h1 : eval (fun i ↦ eval x (profY P i)) (layerPoly P) =
      eval x (aeval (profY P) (layerPoly P)) := by
    change (aeval (fun i ↦ eval x (profY P i))) (layerPoly P) =
      ((aeval x).comp (aeval (profY P))) (layerPoly P)
    congr 1
    apply algHom_ext
    intro i; simp
  rw [h1, aeval_profY_layerPoly h hα hΔ, map_zero]

private theorem eval_profZ_P {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) (x : Fin 4 → K) :
    eval (fun w ↦ eval x (profZ P (weightFin5 w))) P = 0 := by
  rw [← eval_layerPoly (x := fun i ↦ eval x (profZ P i))]
  have h1 : eval (fun i ↦ eval x (profZ P i)) (layerPoly P) =
      eval x (aeval (profZ P) (layerPoly P)) := by
    change (aeval (fun i ↦ eval x (profZ P i))) (layerPoly P) =
      ((aeval x).comp (aeval (profZ P))) (layerPoly P)
    congr 1
    apply algHom_ext
    intro i; simp
  rw [h1, aeval_profZ_layerPoly h hα hΔ, map_zero]

private theorem A0Poly_eq_X0_add {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    A0Poly P = X 0 + rename Fin.succ (layerGamma P) := by
  simp [A0Poly, layerA, hα]

private theorem A0Poly_ne_zero {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    A0Poly P ≠ 0 := by
  intro h0
  have hpd := congrArg (pderiv (0 : Fin 4)) h0
  rw [A0Poly_eq_X0_add hα, map_add, pderiv_X_self, pderiv_zero_rename_succ, add_zero, map_zero] at hpd
  exact one_ne_zero hpd

private theorem gradX_top4V [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    gradX P top4V = A0Poly P := by
  apply MvPolynomial.funext
  intro x
  rw [eval_gradX, eval_pderiv_top4V_layer h (fun i ↦ eval x (profX P i))]
  congr 2
  funext i
  fin_cases i <;> simp [profX]

private theorem gradY_top4V [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    gradY P top4V = A1Poly P := by
  rw [← shiftHom_gradX, gradX_top4V h]
  rfl

private theorem gradZ_top4V [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    gradZ P top4V = A2Poly P := by
  rw [← shiftHom_gradY, gradY_top4V h]
  rfl

/-- Every coordinate of `profY` is independent of `X 0` (lies in the image of `rename Fin.succ`). -/
private def profY3 (P : MvPolynomial (Vertex 4) K) : Fin 5 → MvPolynomial (Fin 3) K :=
  ![X 0, X 1, X 2, -layerBeta P, aeval ![X 1, X 2, -layerBeta P] (-layerBeta P)]

private theorem rename_succ_profY3 (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    rename Fin.succ (profY3 P i) = profY P i := by
  fin_cases i
  · simp [profY3, profY]
  · simp [profY3, profY]
  · simp [profY3, profY]
  · simp [profY3, profY, x4Poly]
  · change rename Fin.succ (aeval ![X 1, X 2, -layerBeta P] (-layerBeta P)) =
      shiftHom P (-(rename Fin.succ (layerBeta P)))
    simp only [map_neg]
    congr 1
    change ((rename Fin.succ).comp (aeval ![X 1, X 2, -layerBeta P])) (layerBeta P) =
      ((shiftHom P).comp (rename Fin.succ)) (layerBeta P)
    congr 1
    apply algHom_ext
    intro j
    fin_cases j <;> simp [shiftHom, x4Poly]

private theorem gradY_eq_rename_succ (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    ∃ q : MvPolynomial (Fin 3) K, gradY P v = rename Fin.succ q := by
  refine ⟨aeval (fun w ↦ profY3 P (weightFin5 w)) (pderiv v P), ?_⟩
  unfold gradY
  symm
  change ((rename Fin.succ).comp (aeval (fun w ↦ profY3 P (weightFin5 w)))) (pderiv v P) =
    aeval (fun w ↦ profY P (weightFin5 w)) (pderiv v P)
  congr 1
  apply algHom_ext
  intro w
  simp [rename_succ_profY3]

private theorem profX_eq_rename_succ_of_ne_bot (P : MvPolynomial (Vertex 4) K)
    {w : Vertex 4} (hw : w ≠ bot4V) :
    ∃ q : MvPolynomial (Fin 3) K, profX P (weightFin5 w) = rename Fin.succ q := by
  have hne0 : weightFin5 w ≠ 0 := fun h0 ↦ hw ((weightFin5_eq_zero_iff w).mp h0)
  generalize weightFin5 w = k at hne0
  fin_cases k
  · exact absurd rfl hne0
  · exact ⟨X 0, by simp [profX]⟩
  · exact ⟨X 1, by simp [profX]⟩
  · exact ⟨X 2, by simp [profX]⟩
  · exact ⟨-layerBeta P, by simp [profX, x4Poly]⟩

private theorem gradX_decomp_X0 {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (S : Vertex 4) :
    ∃ rest : MvPolynomial (Fin 3) K,
      gradX P S = C (quadCoeff P S bot4V) * X 0 + rename Fin.succ rest := by
  classical
  have hpd := pderiv_eq_of_isQuadric h S
  have hterm : ∀ w ∈ (Finset.univ.erase bot4V : Finset (Vertex 4)),
      ∃ q : MvPolynomial (Fin 3) K,
        C (quadCoeff P S w) * profX P (weightFin5 w) = rename Fin.succ q := by
    intro w hw
    obtain ⟨q, hq⟩ := profX_eq_rename_succ_of_ne_bot P (Finset.ne_of_mem_erase hw)
    exact ⟨C (quadCoeff P S w) * q, by simp [hq]⟩
  choose qf hqf using hterm
  refine ⟨C (linCoeff P S) + ∑ w ∈ (Finset.univ.erase bot4V).attach, qf w.1 w.2, ?_⟩
  unfold gradX
  rw [hpd, map_add, aeval_C, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
  simp only [map_mul, aeval_C, aeval_X, map_add, rename_C, map_sum, algebraMap_eq]
  have hsum :
      ∑ w ∈ Finset.univ.erase bot4V, C (quadCoeff P S w) * profX P (weightFin5 w) =
        ∑ w ∈ (Finset.univ.erase bot4V).attach, rename Fin.succ (qf w.1 w.2) := by
    rw [← Finset.sum_attach (Finset.univ.erase bot4V)]
    refine Finset.sum_congr rfl fun w _ ↦ hqf w.1 w.2
  rw [hsum, weightFin5_bot4V]
  simp only [profX, Matrix.cons_val_zero]
  ring

private theorem sum_gradY_lagW3 {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    ∑ k : Fin 4, gradY P (lagW3 k) = C (splitBeta3 P) * A1Poly P := by
  have hfilter :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
        Finset.univ.image lagW3 := by
    decide
  have hinj : Function.Injective lagW3 := by
    intro a b hab
    revert a b hab
    decide
  have hpd3 : pderiv (3 : Fin 5) (layerPoly P) =
      ∑ k : Fin 4, rename weightFin5 (pderiv (lagW3 k) P) := by
    rw [pderiv_layerPoly, hfilter, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  have hpd3_fac : pderiv (3 : Fin 5) (layerPoly P) =
      C (splitG3 P) * layerD5 P + layerU5 P * C (splitBeta3 P) := by
    rw [layerPoly_eq_U5_mul_D5 h hα hΔ, Derivation.leibniz]
    have hU3 : pderiv (3 : Fin 5) (layerU5 P) = C (splitG3 P) := by
      unfold layerU5
      rw [layerGamma_eq_affine h]
      simp [midToFin5, pderiv_X]
    have hD3 : pderiv (3 : Fin 5) (layerD5 P) = C (splitBeta3 P) := by
      unfold layerD5
      rw [layerBeta_eq_affine h]
      simp [midToFin5, pderiv_X]
    rw [hU3, hD3]
    simp only [smul_eq_mul]
    ring
  have hEq := congrArg (aeval (profY P)) (hpd3.symm.trans hpd3_fac)
  rw [map_sum, map_add, map_mul, map_mul, aeval_C, aeval_C,
    aeval_profY_layerD5, aeval_profY_layerU5 hα, mul_zero, zero_add] at hEq
  have hlhs :
      ∑ k : Fin 4, aeval (profY P) (rename weightFin5 (pderiv (lagW3 k) P)) =
        ∑ k : Fin 4, gradY P (lagW3 k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold gradY
    change ((aeval (profY P)).comp (rename weightFin5)) (pderiv (lagW3 k) P) =
      aeval (fun w ↦ profY P (weightFin5 w)) (pderiv (lagW3 k) P)
    congr 1
    apply algHom_ext
    intro w; simp
  rw [hlhs, algebraMap_eq] at hEq
  rw [hEq, mul_comm]

end SplitSetup

section MixedFirstJet

variable {K : Type*} [Field K]

/-! ### Combinatorial face lemmas on the 4-cube and 5-cube -/

private theorem weight_insertNth_castSucc_lt (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    weight (Fin.insertNth n.castSucc true v : Vertex 5) < 4 := by
  revert n v; decide

private theorem insertNth_succ_false_eq (n : Fin 4) (v w : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth n.succ false w : Vertex 5) = Fin.insertNth n.castSucc true v ↔
      w = update v n true := by
  revert n v w; decide

private theorem insertNth_castSucc_false_ne (n : Fin 4) (v w : Vertex 4) :
    (Fin.insertNth n.castSucc false w : Vertex 5) ≠ Fin.insertNth n.castSucc true v := by
  revert n v w; decide

private theorem insertNth_succ_true_ne (n : Fin 4) (v w : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth n.succ true w : Vertex 5) ≠ Fin.insertNth n.castSucc true v := by
  revert n v w; decide

private theorem insertNth_castSucc_true_eq_iff (n : Fin 4) (v w : Vertex 4) :
    (Fin.insertNth n.castSucc true w : Vertex 5) = Fin.insertNth n.castSucc true v ↔ w = v := by
  revert n v w; decide

private theorem update_true_ne_top4V (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    update v n true ≠ top4V := by
  revert n v; decide

private theorem lagW3_castSucc_eq (n : Fin 4) :
    (Fin.insertNth n.castSucc true (lagW3 n) : Vertex 5) = Fin.insertNth n.succ false top4V := by
  revert n; decide

private theorem lagW3_succ_eq (n : Fin 4) :
    (Fin.insertNth n.succ true (lagW3 n) : Vertex 5) = Fin.insertNth n.castSucc false top4V := by
  revert n; decide

private theorem insertNth_eq_of_weight_three_ne_lagW3 (n : Fin 4) (w : Vertex 4)
    (hw : weight w = 3) (hne : w ≠ lagW3 n) :
    (Fin.insertNth n.castSucc true w : Vertex 5) = Fin.insertNth n.succ true w := by
  revert n w; decide

private theorem ne_lagW3_of_weight_le_two (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    v ≠ lagW3 n := by
  revert n v; decide

private theorem top4V_ne_lagW3 (n : Fin 4) : top4V ≠ lagW3 n := by
  revert n; decide

private theorem eq_lagW3_of_not_le_two (n : Fin 4) (v : Vertex 4)
    (hvn : v n = false) (hv : ¬ weight v ≤ 2) :
    v = lagW3 n ∧ update v n true = top4V := by
  revert n v; decide

/-! ### Universal mixed first-jet identity on the split branch -/

private theorem slope4_eq_eval_pderiv_top4V {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (f : Vertex 4 → K) :
    slope4 (polyFn P) f = eval f (pderiv top4V P) := by
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (h.1 top4V) f 1
  linear_combination h1

private theorem mixed_first_jet_split [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) (hA1 : A1Poly P ≠ 0)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    A0Poly P * gradY P v = gradY P (lagW3 n) * gradX P (update v n true) := by
  by_cases hv : weight v ≤ 2
  swap
  · obtain ⟨rfl, hupd⟩ := eq_lagW3_of_not_le_two n v hvn hv
    rw [hupd, gradX_top4V h, mul_comm]
  have hprod_ne : A0Poly P * A1Poly P ≠ 0 := mul_ne_zero (A0Poly_ne_zero hα) hA1
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_on_ne_zero hprod_ne fun x hx ↦ ?_
  rw [map_mul, mul_ne_zero_iff] at hx
  rcases hx with ⟨hA0x, hA1x⟩
  rw [map_sub, map_mul, map_mul, sub_eq_zero]
  let u : ℕ → K := fun k ↦
    match k with
    | 0 => x 0
    | 1 => x 1
    | 2 => x 2
    | 3 => x 3
    | 4 => eval x (x4Poly P)
    | _ => eval x (x5Poly P)
  have hupd_low (y : K) :
      update (LayeredBackground.lowerProfile u) top4V y =
        fun w ↦ ![x 0, x 1, x 2, x 3, y] (weightFin5 w) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp
    · rw [update_of_ne hw]
      have hlt : weight w < 4 := Cube.CountingCompletion.weight_lt_of_ne_top w hw
      simp only [LayeredBackground.lowerProfile, hlt, ite_true]
      have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
      have hval : (weightFin5 w).val = weight w := rfl
      generalize hk : weightFin5 w = k at hne4 hval
      rw [← hval]
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hne4
  have hl_eq : slope4 (polyFn P) (LayeredBackground.lowerProfile u) = eval x (A0Poly P) := by
    have h0 : slope4 (polyFn P) (LayeredBackground.lowerProfile u) =
        eval (update (LayeredBackground.lowerProfile u) top4V 0) (pderiv top4V P) := by
      have hs := slope4_eq_eval_pderiv_top4V h (update (LayeredBackground.lowerProfile u) top4V 0)
      simpa [slope4] using hs
    rw [h0, hupd_low 0, eval_pderiv_top4V_layer h]
    congr 2
    funext i; fin_cases i <;> rfl
  have hl : slope4 (polyFn P) (LayeredBackground.lowerProfile u) ≠ 0 := by
    rw [hl_eq]; exact hA0x
  have hsolve_low : solve4 (polyFn P) (LayeredBackground.lowerProfile u) = eval x (x4Poly P) := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn h.1) (LayeredBackground.lowerProfile u) hl]
    change eval (update (LayeredBackground.lowerProfile u) top4V (eval x (x4Poly P))) P = 0
    rw [hupd_low (eval x (x4Poly P))]
    have hprof : (fun w ↦ ![x 0, x 1, x 2, x 3, eval x (x4Poly P)] (weightFin5 w)) =
        fun w ↦ eval x (profX P (weightFin5 w)) := by
      funext w
      generalize weightFin5 w = k
      fin_cases k <;> simp [profX]
    rw [hprof]
    exact eval_profX_P h hα hΔ x
  have hupd_up (y : K) :
      update (LayeredBackground.upperProfile (polyFn P) u) top4V y =
        fun w ↦ ![x 1, x 2, x 3, eval x (x4Poly P), y] (weightFin5 w) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp
    · rw [update_of_ne hw]
      have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
      have hval : (weightFin5 w).val = weight w := rfl
      simp only [LayeredBackground.upperProfile, hsolve_low]
      generalize hk : weightFin5 w = k at hne4 hval
      rw [← hval]
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hne4
  have hu_eq :
      slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) = eval x (A1Poly P) := by
    have h0 : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
        eval (update (LayeredBackground.upperProfile (polyFn P) u) top4V 0) (pderiv top4V P) := by
      have hs := slope4_eq_eval_pderiv_top4V h
        (update (LayeredBackground.upperProfile (polyFn P) u) top4V 0)
      simpa [slope4] using hs
    rw [h0, hupd_up 0, eval_pderiv_top4V_layer h]
    have hvec :
        (![![x 1, x 2, x 3, eval x (x4Poly P), 0] 0, ![x 1, x 2, x 3, eval x (x4Poly P), 0] 1,
          ![x 1, x 2, x 3, eval x (x4Poly P), 0] 2, ![x 1, x 2, x 3, eval x (x4Poly P), 0] 3] :
            Fin 4 → K) =
          fun i ↦ eval x (![X 1, X 2, X 3, x4Poly P] i) := by
      funext i; fin_cases i <;> simp
    rw [hvec]
    change (aeval (fun i ↦ eval x (![X 1, X 2, X 3, x4Poly P] i))) (A0Poly P) =
      ((aeval x).comp (shiftHom P)) (A0Poly P)
    congr 1
    apply algHom_ext
    intro i; fin_cases i <;> simp [shiftHom]
  have hu : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) ≠ 0 := by
    rw [hu_eq]; exact hA1x
  have hsolve_up :
      solve4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) = eval x (x5Poly P) := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn h.1) (LayeredBackground.upperProfile (polyFn P) u) hu]
    change eval (update (LayeredBackground.upperProfile (polyFn P) u) top4V (eval x (x5Poly P))) P = 0
    rw [hupd_up (eval x (x5Poly P))]
    have hprof :
        (fun w ↦ ![x 1, x 2, x 3, eval x (x4Poly P), eval x (x5Poly P)] (weightFin5 w)) =
          fun w ↦ eval x (profY P (weightFin5 w)) := by
      funext w
      generalize weightFin5 w = k
      fin_cases k <;> simp [profY]
    rw [hprof]
    exact eval_profY_P h hα hΔ x
  -- Identify the background `fill4` on every lower and upper face
  let bg : Vertex 5 → K := fill4 (polyFn P) (LayeredBackground.initial u)
  have hbg_low (j : Fin 5) :
      (fun w ↦ bg (Fin.insertNth j false w)) = fun w ↦ eval x (profX P (weightFin5 w)) := by
    have hface := lowerFace_eq (a := LayeredBackground.initial u)
      (fill4_extends (polyFn P) (LayeredBackground.initial u)) j
    have htop_val :
        fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth j false top4V) =
          eval x (x4Poly P) := by
      have hne : (Fin.insertNth j false top4V : Vertex 5) ≠ top5V :=
        fun h5 ↦ by have := (insertNth_eq_top5_iff j false top4V).mp h5; exact Bool.noConfusion this.1
      simp only [fill4, update_of_ne hne, ext1_lowerTop, lowerVal4,
        LayeredBackground.lower4_initial, hsolve_low]
    change (fun w ↦ fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth j false w)) = _
    rw [hface, LayeredBackground.lower4_initial, htop_val, hupd_low (eval x (x4Poly P))]
    funext w
    generalize weightFin5 w = k
    fin_cases k <;> simp [profX]
  have hbg_up (i : Fin 5) :
      (fun w ↦ bg (Fin.insertNth i true w)) = fun w ↦ eval x (profY P (weightFin5 w)) := by
    have hface := upperFace_eq (f := fill4 (polyFn P) (LayeredBackground.initial u))
      (Q := polyFn P) (a := LayeredBackground.initial u)
      (fun z hz ↦ by simp only [fill4, update_of_ne hz]) i
    have htop_val : fill4 (polyFn P) (LayeredBackground.initial u) top5V = eval x (x5Poly P) := by
      simp only [fill4, update_self, top4, LayeredBackground.upper4_initial, hsolve_up]
    change (fun w ↦ fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth i true w)) = _
    rw [hface, LayeredBackground.upper4_initial, htop_val, hupd_up (eval x (x5Poly P))]
    funext w
    generalize weightFin5 w = k
    fin_cases k <;> simp [profY]
  -- Perturb initial vertex `M = insertNth n.castSucc true v` at first order
  let M : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth n.castSucc true v, weight_insertNth_castSucc_lt n v hv⟩
  let a : Cube.InitialData 4 (PowerSeries K) :=
    fun w ↦ PowerSeries.C (u (weight w.val)) + if w = M then PowerSeries.X else 0
  have ha : ∀ w : Cube.InitialVertex 4, PowerSeries.constantCoeff (a w) = u (weight w.val) := by
    intro w
    by_cases hw : w = M <;> simp [a, hw]
  obtain ⟨x_ser, hx_init, _, hx_jet⟩ :=
    LayeredBackground.exists_jet_tower h.1 hc u hl hu a ha
  let w_tan : Vertex 5 → K := fun z ↦ PowerSeries.coeff 1 (x_ser z)
  have hw_init (z : Vertex 5) (hz : weight z < 4) :
      w_tan z = if z = M.val then 1 else 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) (hx_init ⟨z, hz⟩)
    change w_tan z = PowerSeries.coeff 1 (a ⟨z, hz⟩) at h1
    rw [h1]
    by_cases hzm : z = M.val
    · have heq : (⟨z, hz⟩ : Cube.InitialVertex 4) = M := Subtype.ext hzm
      simp [a, hzm, PowerSeries.coeff_X]
    · have hne : (⟨z, hz⟩ : Cube.InitialVertex 4) ≠ M := fun heq ↦ hzm (congrArg Subtype.val heq)
      simp [a, hne, hzm]
  have hjet_low (j : Fin 5) :
      ∑ w : Vertex 4, eval x (gradX P w) * w_tan (Fin.insertNth j false w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one j false
    rw [faceJetForcing_one_eq_zero, zero_add] at h1
    simpa only [bg, hbg_low j, eval_gradX] using h1
  have hjet_up (i : Fin 5) :
      ∑ w : Vertex 4, eval x (gradY P w) * w_tan (Fin.insertNth i true w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one i true
    rw [faceJetForcing_one_eq_zero, zero_add] at h1
    simpa only [bg, hbg_up i, eval_gradY] using h1
  -- Lower face `n.castSucc`: `w_tan (insertNth n.castSucc false top4V) = 0`
  have hw_low_castSucc : w_tan (Fin.insertNth n.castSucc false top4V) = 0 := by
    have h1 := hjet_low n.castSucc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), gradX_top4V h] at h1
    have hrest :
        ∑ w ∈ Finset.univ.erase top4V,
          eval x (gradX P w) * w_tan (Fin.insertNth n.castSucc false w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have hlt := lower4_of_ne_top n.castSucc (Finset.ne_of_mem_erase hw)
      rw [hw_init _ hlt, ite_eq_right (insertNth_castSucc_false_ne n v w), mul_zero]
    rw [hrest, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA0x
  -- Lower face `n.succ`: `A0(x) * w_tan (insertNth n.succ false top4V) + G_{update v n true}(X(x)) = 0`
  have hw_low_succ :
      eval x (A0Poly P) * w_tan (Fin.insertNth n.succ false top4V) +
        eval x (gradX P (update v n true)) = 0 := by
    have h1 := hjet_low n.succ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), gradX_top4V h] at h1
    have hrest :
        ∑ w ∈ Finset.univ.erase top4V,
          eval x (gradX P w) * w_tan (Fin.insertNth n.succ false w) =
        eval x (gradX P (update v n true)) := by
      rw [Finset.sum_eq_single (update v n true)]
      · have hlt := lower4_of_ne_top n.succ (update_true_ne_top4V n v hv)
        rw [hw_init _ hlt, ite_eq_left ((insertNth_succ_false_eq n v (update v n true) hvn).mpr rfl),
          mul_one]
      · intro w hw hne
        have hlt := lower4_of_ne_top n.succ (Finset.ne_of_mem_erase hw)
        rw [hw_init _ hlt, ite_eq_right (mt (insertNth_succ_false_eq n v w hvn).mp hne), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨update_true_ne_top4V n v hv, Finset.mem_univ _⟩) hnot
    rw [hrest] at h1
    exact h1
  -- Subtract upper face `n.succ` from upper face `n.castSucc`
  have hdiff_sum :
      ∑ w : Vertex 4,
        eval x (gradY P w) *
          (w_tan (Fin.insertNth n.castSucc true w) - w_tan (Fin.insertNth n.succ true w)) = 0 := by
    have hsub := sub_eq_zero.mpr ((hjet_up n.castSucc).trans (hjet_up n.succ).symm)
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [mul_sub] using hsub
  have hpt (w : Vertex 4) :
      w_tan (Fin.insertNth n.castSucc true w) - w_tan (Fin.insertNth n.succ true w) =
        (if w = v then 1 else 0) +
          (if w = lagW3 n then w_tan (Fin.insertNth n.succ false top4V) else 0) := by
    by_cases hw_top : w = top4V
    · subst hw_top
      have h1 : (Fin.insertNth n.castSucc true top4V : Vertex 5) = top5V :=
        (insertNth_eq_top5_iff n.castSucc true top4V).mpr ⟨rfl, rfl⟩
      have h2 : (Fin.insertNth n.succ true top4V : Vertex 5) = top5V :=
        (insertNth_eq_top5_iff n.succ true top4V).mpr ⟨rfl, rfl⟩
      have hv_ne : top4V ≠ v := by
        intro hEq; rw [← hEq] at hv
        have : weight top4V = 4 := by decide
        omega
      rw [h1, h2, sub_self, ite_eq_right hv_ne, ite_eq_right (top4V_ne_lagW3 n), add_zero]
    · by_cases hw_lag : w = lagW3 n
      · subst hw_lag
        have hne_v : lagW3 n ≠ v := (ne_lagW3_of_weight_le_two n v hv).symm
        rw [lagW3_castSucc_eq, lagW3_succ_eq, hw_low_castSucc, sub_zero,
          ite_eq_right hne_v, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hw_lag, add_zero]
        by_cases hw3 : weight w = 3
        · have hne_v : w ≠ v := fun hEq ↦ by rw [hEq] at hw3; omega
          rw [insertNth_eq_of_weight_three_ne_lagW3 n w hw3 hw_lag, sub_self, ite_eq_right hne_v]
        · have hw_le2 : weight w ≤ 2 := by
            have hlt4 := Cube.CountingCompletion.weight_lt_of_ne_top w hw_top
            omega
          have hlt1 : weight (Fin.insertNth n.castSucc true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          have hlt2 : weight (Fin.insertNth n.succ true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          rw [hw_init _ hlt1, hw_init _ hlt2,
            ite_eq_right (insertNth_succ_true_ne n v w hvn), sub_zero]
          exact if_congr (insertNth_castSucc_true_eq_iff n v w) rfl rfl
  simp only [hpt, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdiff_sum
  linear_combination eval x (A0Poly P) * hdiff_sum - eval x (gradY P (lagW3 n)) * hw_low_succ

end MixedFirstJet

section FirstImageAndThreeStep

variable {K : Type*} [Field K]

/-- Equating `X 0` coefficients in `(X 0 + u0) * g = r * (c * X 0 + rest)` when `u0, g, r, rest`
are independent of `X 0` and `r ≠ 0` gives both `g = c * r` and `c * X 0 + rest = c * (X 0 + u0)`. -/
private theorem linear_X0_cancel {u0 g r rest : MvPolynomial (Fin 3) K} {c : K}
    (hr : rename Fin.succ r ≠ 0)
    (heq : (X 0 + rename Fin.succ u0) * rename Fin.succ g =
      rename Fin.succ r * (C c * X 0 + rename Fin.succ rest)) :
    rename Fin.succ g = C c * rename Fin.succ r ∧
      C c * X 0 + rename Fin.succ rest = C c * (X 0 + rename Fin.succ u0) := by
  have hpd := congrArg (pderiv (0 : Fin 4)) heq
  simp only [Derivation.leibniz, map_add, pderiv_X_self, pderiv_zero_rename_succ, pderiv_C,
    smul_eq_mul, add_zero, mul_zero, zero_add, mul_one] at hpd
  have hg : rename Fin.succ g = C c * rename Fin.succ r := by
    rw [hpd, mul_comm]
  refine ⟨hg, ?_⟩
  rw [hg] at heq
  have hdiff : rename Fin.succ r *
      (C c * X 0 + rename Fin.succ rest - C c * (X 0 + rename Fin.succ u0)) = 0 := by
    linear_combination -heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hr)

/-- **First-image lemma**: if `A1 ≠ 0`, then `G_v(Y) = c_v * A1` for some constants `c_v : K`. -/
private theorem first_image_proportional [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) (hA1 : A1Poly P ≠ 0) :
    ∃ c : Vertex 4 → K, ∀ v : Vertex 4, gradY P v = C (c v) * A1Poly P := by
  classical
  by_cases hall : ∀ n : Fin 4, gradY P (lagW3 n) = 0
  · refine ⟨fun v ↦ if v = top4V then 1 else 0, fun v ↦ ?_⟩
    by_cases hv : v = top4V
    · subst hv
      simp [gradY_top4V h]
    · simp only [hv, ite_false, map_zero, zero_mul]
      have hex : ∃ n : Fin 4, v n = false := by
        by_contra hnone
        push Not at hnone
        apply hv
        funext i
        cases hvi : v i
        · exact absurd hvi (hnone i)
        · rfl
      obtain ⟨n, hvn⟩ := hex
      have hmix := mixed_first_jet_split h hc hα hΔ hA1 v n hvn
      rw [hall n, zero_mul] at hmix
      exact (mul_eq_zero.mp hmix).resolve_left (A0Poly_ne_zero hα)
  · push Not at hall
    obtain ⟨n, hRn⟩ := hall
    obtain ⟨rn3, hrn3⟩ := gradY_eq_rename_succ P (lagW3 n)
    have hRn3 : rename Fin.succ rn3 ≠ 0 := hrn3 ▸ hRn
    -- For every `S` with `S n = true`, derive `gradY P (update S n false) = C c_S * Rn`
    -- and `gradX P S = C c_S * A0`, hence `gradY P S = C c_S * A1`.
    have hS_true (S : Vertex 4) (hSn : S n = true) :
        gradY P (update S n false) = C (quadCoeff P S bot4V) * gradY P (lagW3 n) ∧
          gradY P S = C (quadCoeff P S bot4V) * A1Poly P := by
      have hvn : (update S n false) n = false := by simp
      have hupd : update (update S n false) n true = S := by
        funext i
        by_cases hi : i = n
        · subst hi; simp [hSn]
        · simp [hi]
      have hmix := mixed_first_jet_split h hc hα hΔ hA1 (update S n false) n hvn
      rw [hupd, A0Poly_eq_X0_add hα] at hmix
      obtain ⟨g3, hg3⟩ := gradY_eq_rename_succ P (update S n false)
      obtain ⟨rest3, hrest3⟩ := gradX_decomp_X0 h S
      rw [hg3, hrn3, hrest3] at hmix
      obtain ⟨hg_eq, hX_eq⟩ := linear_X0_cancel hRn3 hmix
      rw [← hg3, ← hrn3] at hg_eq
      rw [← hrest3, ← A0Poly_eq_X0_add hα] at hX_eq
      refine ⟨hg_eq, ?_⟩
      have hshift := congrArg (shiftHom P) hX_eq
      rw [shiftHom_gradX, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at hshift
      exact hshift
    -- Layer chain rule at `Y` determines `gradY P (lagW3 n)` as a scalar multiple of `A1`
    have hRn_eq :
        gradY P (lagW3 n) =
          C (splitBeta3 P - ∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V) *
            A1Poly P := by
      have hsum := sum_gradY_lagW3 h hα hΔ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at hsum
      have hother :
          ∑ k ∈ Finset.univ.erase n, gradY P (lagW3 k) =
            C (∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V) * A1Poly P := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : (lagW3 k) n = true := by
          simp [lagW3, update_of_ne (Finset.ne_of_mem_erase hk).symm]
        exact (hS_true (lagW3 k) hkn).2
      rw [hother] at hsum
      rw [map_sub, sub_mul]
      linear_combination hsum
    let rScalar : K := splitBeta3 P - ∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V
    refine ⟨fun v ↦ if v n then quadCoeff P v bot4V else quadCoeff P (update v n true) bot4V * rScalar,
      fun v ↦ ?_⟩
    by_cases hvn : v n = true
    · simp only [hvn, ite_true]
      exact (hS_true v hvn).2
    · have hvnf : v n = false := by cases h' : v n <;> simp_all
      simp only [hvnf, Bool.false_eq_true, ite_false]
      have hSn : (update v n true) n = true := by simp
      have hback : update (update v n true) n false = v := by
        funext i
        by_cases hi : i = n
        · subst hi; simp [hvnf]
        · simp [hi]
      have h1 := (hS_true (update v n true) hSn).1
      rw [hback, hRn_eq] at h1
      rw [h1, map_mul, mul_assoc]

/-- **Three-step theorem**: if both `A1 ≠ 0` and `A2 ≠ 0`, then `P` admits a regular
proportional-gradient layered pair (`HasRegularPropGradPair P`). -/
private theorem hasRegularPropGradPair_of_A1_A2_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0)
    (hA1 : A1Poly P ≠ 0) (hA2 : A2Poly P ≠ 0) :
    HasRegularPropGradPair P := by
  obtain ⟨c, hcY⟩ := first_image_proportional h hc hα hΔ hA1
  have hcZ (v : Vertex 4) : gradZ P v = C (c v) * A2Poly P := by
    have h1 := congrArg (shiftHom P) (hcY v)
    rw [shiftHom_gradY, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at h1
    exact h1
  obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hA1 hA2)
  rw [map_mul, mul_ne_zero_iff] at hx
  rcases hx with ⟨hA1x, hA2x⟩
  let y : Fin 6 → K := ![x 1, x 2, x 3, eval x (x4Poly P), eval x (x5Poly P), eval x (x6Poly P)]
  have hlow_k (k : Fin 5) :
      y ⟨k.val, Nat.lt_trans k.isLt (by omega)⟩ = eval x (profY P k) := by
    fin_cases k <;> simp [y, profY]
  have hup_k (k : Fin 5) :
      y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = eval x (profZ P k) := by
    fin_cases k <;> simp [y, profZ]
  have hlow : layerProfileLower y = fun w ↦ eval x (profY P (weightFin5 w)) :=
    funext fun w ↦ hlow_k (weightFin5 w)
  have hup : layerProfileUpper y = fun w ↦ eval x (profZ P (weightFin5 w)) :=
    funext fun w ↦ hup_k (weightFin5 w)
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow]; exact eval_profY_P h hα hΔ x
  · rw [hup]; exact eval_profZ_P h hα hΔ x
  · rw [hlow, ← eval_gradY, gradY_top4V h]; exact hA1x
  · rw [hup, ← eval_gradZ, gradZ_top4V h]; exact hA2x
  · intro v
    rw [hlow, hup, ← eval_gradY, ← eval_gradY, ← eval_gradZ, ← eval_gradZ,
      gradY_top4V h, gradZ_top4V h, hcY v, hcZ v]
    simp only [map_mul, eval_C]
    ring

end FirstImageAndThreeStep

section TwoFormAlternative

variable {K : Type*} [Field K]

/-! ### Explicit scalar evaluations of `A1 = 0` and `A2 = 0` -/

private theorem eval_x4Poly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (x : Fin 4 → K) :
    eval x (x4Poly P) =
      -(splitB P + splitBeta1 P * x 1 + splitBeta2 P * x 2 + splitBeta3 P * x 3) := by
  unfold x4Poly
  rw [layerBeta_eq_affine h]
  simp

private theorem eval_x5Poly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (x : Fin 4 → K) :
    eval x (x5Poly P) =
      -(splitB P + splitBeta1 P * x 2 + splitBeta2 P * x 3 +
          splitBeta3 P * eval x (x4Poly P)) := by
  have hx5 : x5Poly P =
      -(C (splitB P) + C (splitBeta1 P) * X 2 + C (splitBeta2 P) * X 3 +
          C (splitBeta3 P) * x4Poly P) := by
    change shiftHom P (-(rename Fin.succ (layerBeta P))) = _
    rw [layerBeta_eq_affine h]
    simp [shiftHom]
  rw [hx5]
  simp

private theorem eval_A1Poly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hα : layerAlpha P = 1) (x : Fin 4 → K) :
    eval x (A1Poly P) =
      x 1 + splitG0 P + splitG1 P * x 2 + splitG2 P * x 3 +
        splitG3 P * eval x (x4Poly P) := by
  have hA1 : A1Poly P =
      X 1 + C (splitG0 P) + C (splitG1 P) * X 2 + C (splitG2 P) * X 3 +
        C (splitG3 P) * x4Poly P := by
    unfold A1Poly
    rw [A0Poly_eq_X0_add hα, layerGamma_eq_affine h]
    simp [shiftHom, add_assoc]
  rw [hA1]
  simp

private theorem eval_A2Poly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hα : layerAlpha P = 1) (x : Fin 4 → K) :
    eval x (A2Poly P) =
      x 2 + splitG0 P + splitG1 P * x 3 + splitG2 P * eval x (x4Poly P) +
        splitG3 P * eval x (x5Poly P) := by
  have hA2 : A2Poly P =
      X 2 + C (splitG0 P) + C (splitG1 P) * X 3 + C (splitG2 P) * x4Poly P +
        C (splitG3 P) * x5Poly P := by
    have hA1 : A1Poly P =
        X 1 + C (splitG0 P) + C (splitG1 P) * X 2 + C (splitG2 P) * X 3 +
          C (splitG3 P) * x4Poly P := by
      unfold A1Poly
      rw [A0Poly_eq_X0_add hα, layerGamma_eq_affine h]
      simp [shiftHom, add_assoc]
    unfold A2Poly
    rw [hA1]
    simp [shiftHom, x5Poly, add_assoc]
  rw [hA2]
  simp

private theorem isOneStepLayerForm_of_relations {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0)
    (hβ1 : splitBeta1 P ≠ 0)
    (hg3 : splitG3 P * splitBeta1 P = 1)
    (hg2 : splitG2 P = splitG3 P * splitBeta3 P)
    (hg1 : splitG1 P = splitG3 P * splitBeta2 P)
    (hg0 : splitG0 P = splitG3 P * splitB P) :
    IsOneStepLayerForm P (splitBeta1 P) (splitB P) (splitBeta2 P) (splitBeta3 P) := by
  have hg3_eq : splitG3 P = (splitBeta1 P)⁻¹ := by
    have h1 := congrArg (· * (splitBeta1 P)⁻¹) hg3
    simpa [mul_assoc, mul_inv_cancel₀ hβ1] using h1
  have hm0 : midToFin5 0 = 1 := rfl
  have hm1 : midToFin5 1 = 2 := rfl
  have hm2 : midToFin5 2 = 3 := rfl
  refine ⟨hβ1, ?_⟩
  rw [layerPoly_eq_U5_mul_D5 h hα hΔ]
  unfold layerU5 layerD5
  rw [layerGamma_eq_affine h, layerBeta_eq_affine h]
  simp only [map_add, map_mul, rename_C, rename_X, hm0, hm1, hm2, hg0, hg1, hg2, hg3_eq]
  have hinv : C (splitBeta1 P)⁻¹ * C (splitBeta1 P) = (1 : MvPolynomial (Fin 5) K) := by
    rw [← map_mul, inv_mul_cancel₀ hβ1, map_one]
  calc
    (X (0 : Fin 5) + (C (splitBeta1 P)⁻¹ * C (splitB P) +
        C (splitBeta1 P)⁻¹ * C (splitBeta2 P) * X 1 +
        C (splitBeta1 P)⁻¹ * C (splitBeta3 P) * X 2 +
        C (splitBeta1 P)⁻¹ * X 3)) *
      (X 4 + (C (splitB P) + C (splitBeta1 P) * X 1 +
        C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3))
      = (C (splitBeta1 P)⁻¹ * C (splitBeta1 P) * X 0 +
          C (splitBeta1 P)⁻¹ * C (splitB P) +
          C (splitBeta1 P)⁻¹ * C (splitBeta2 P) * X 1 +
          C (splitBeta1 P)⁻¹ * C (splitBeta3 P) * X 2 +
          C (splitBeta1 P)⁻¹ * X 3) *
        (X 4 + (C (splitB P) + C (splitBeta1 P) * X 1 +
          C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3)) := by rw [hinv, one_mul]; ring
    _ = C (splitBeta1 P)⁻¹ *
          (C (splitBeta1 P) * X 0 + C (splitBeta2 P) * X 1 + C (splitBeta3 P) * X 2 +
            X 3 + C (splitB P)) *
          (C (splitBeta1 P) * X 1 + C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3 +
            X 4 + C (splitB P)) := by ring

private theorem isOneStepLayerForm_of_A1_eq_zero {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0)
    (hA1 : A1Poly P = 0) :
    IsOneStepLayerForm P (splitBeta1 P) (splitB P) (splitBeta2 P) (splitBeta3 P) := by
  have hev (x : Fin 4 → K) : eval x (A1Poly P) = 0 := by rw [hA1, map_zero]
  have e0 := hev ![0, 0, 0, 0]
  have e1 := hev ![0, 1, 0, 0]
  have e2 := hev ![0, 0, 1, 0]
  have e3 := hev ![0, 0, 0, 1]
  simp only [eval_A1Poly h hα, eval_x4Poly h, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2 e3
  have hg0 : splitG0 P = splitG3 P * splitB P := by linear_combination e0
  have hg3 : splitG3 P * splitBeta1 P = 1 := by linear_combination e0 - e1
  have hg1 : splitG1 P = splitG3 P * splitBeta2 P := by linear_combination e2 - e0
  have hg2 : splitG2 P = splitG3 P * splitBeta3 P := by linear_combination e3 - e0
  have hβ1 : splitBeta1 P ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg3; exact zero_ne_one hg3
  exact isOneStepLayerForm_of_relations h hα hΔ hβ1 hg3 hg2 hg1 hg0

private theorem A2_eq_zero_scalar_eqs {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hα : layerAlpha P = 1) (hA2 : A2Poly P = 0) :
    splitBeta1 P * (splitG3 P * splitBeta3 P - splitG2 P) = 0 ∧
    1 - splitG2 P * splitBeta2 P + splitG3 P * (splitBeta3 P * splitBeta2 P - splitBeta1 P) = 0 ∧
    splitG1 P - splitG2 P * splitBeta3 P +
      splitG3 P * (splitBeta3 P ^ 2 - splitBeta2 P) = 0 ∧
    splitG0 P - splitG2 P * splitB P + splitG3 P * (splitBeta3 P * splitB P - splitB P) = 0 := by
  have hev (x : Fin 4 → K) : eval x (A2Poly P) = 0 := by rw [hA2, map_zero]
  have e0 := hev ![0, 0, 0, 0]
  have e1 := hev ![0, 1, 0, 0]
  have e2 := hev ![0, 0, 1, 0]
  have e3 := hev ![0, 0, 0, 1]
  simp only [eval_A2Poly h hα, eval_x5Poly h, eval_x4Poly h, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2 e3
  exact ⟨by linear_combination e1 - e0, by linear_combination e2 - e0,
    by linear_combination e3 - e0, by linear_combination e0⟩

private theorem split_coeffs_complementPoly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    splitBeta1 (complementPoly P) = splitG3 P ∧
    splitBeta3 (complementPoly P) = splitG1 P ∧
    splitG2 (complementPoly P) = splitBeta2 P ∧
    splitG3 (complementPoly P) = splitBeta1 P := by
  have hβ : layerBeta (complementPoly P) =
      C (splitG0 P) + C (splitG3 P) * X 0 + C (splitG2 P) * X 1 + C (splitG1 P) * X 2 := by
    rw [layerBeta_complementPoly, layerGamma_eq_affine h]
    simp only [map_add, map_mul, rename_C, rename_X]
    change C (splitG0 P) + C (splitG1 P) * X 2 + C (splitG2 P) * X 1 + C (splitG3 P) * X 0 = _
    ring
  have hγ : layerGamma (complementPoly P) =
      C (splitB P) + C (splitBeta3 P) * X 0 + C (splitBeta2 P) * X 1 + C (splitBeta1 P) * X 2 := by
    rw [layerGamma_complementPoly, layerBeta_eq_affine h]
    simp only [map_add, map_mul, rename_C, rename_X]
    change C (splitB P) + C (splitBeta1 P) * X 2 + C (splitBeta2 P) * X 1 + C (splitBeta3 P) * X 0 = _
    ring
  have h0ne (i : Fin 3) : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hsne {i j : Fin 3} (hij : i ≠ j) : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
    intro heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) heq
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h1
    exact one_ne_zero h1
  have hcoeff (a b c d : K) (i : Fin 3) :
      (C a + C b * X 0 + C c * X 1 + C d * X 2 : MvPolynomial (Fin 3) K).coeff (Finsupp.single i 1) =
        match i with | 0 => b | 1 => c | 2 => d := by
    fin_cases i
    · simp [coeff_C, coeff_C_mul, coeff_X, h0ne, hsne (by decide : (1 : Fin 3) ≠ 0),
        hsne (by decide : (2 : Fin 3) ≠ 0)]
    · simp [coeff_C, coeff_C_mul, coeff_X, h0ne, hsne (by decide : (0 : Fin 3) ≠ 1),
        hsne (by decide : (2 : Fin 3) ≠ 1)]
    · simp [coeff_C, coeff_C_mul, coeff_X, h0ne, hsne (by decide : (0 : Fin 3) ≠ 2),
        hsne (by decide : (1 : Fin 3) ≠ 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold splitBeta1; rw [hβ, hcoeff]
  · unfold splitBeta3; rw [hβ, hcoeff]
  · unfold splitG2; rw [hγ, hcoeff]
  · unfold splitG3; rw [hγ, hcoeff]

/-- **Two-form alternative for split quadratic layers**: over any infinite field, a consistent
multiaffine quadric `P` with consistent reversal `complementPoly P`, endpoint coupling `1`, and
vanishing layer discriminant admits a regular proportional-gradient layered pair (in `P` or
`complementPoly P`), or one of `P`, `complementPoly P` has the normalized one-step or two-step
shifted-product layer form. -/
theorem split_layer_alternative {K : Type*} [Field K] [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P)
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P = 0) :
    HasRegularPropGradPair P ∨ HasRegularPropGradPair (complementPoly P) ∨
      (∃ a b c d, IsOneStepLayerForm P a b c d ∨ IsOneStepLayerForm (complementPoly P) a b c d) ∨
      (∃ a b c, IsTwoStepLayerForm P a b c ∨ IsTwoStepLayerForm (complementPoly P) a b c) := by
  by_cases hp : HasRegularPropGradPair P
  · exact Or.inl hp
  by_cases hp' : HasRegularPropGradPair (complementPoly P)
  · exact Or.inr (Or.inl hp')
  have hQ : IsQuadric P := h.isQuadric
  have hQ' : IsQuadric (complementPoly P) := isQuadric_complementPoly hQ
  have hα' : layerAlpha (complementPoly P) = 1 := by
    rw [layerAlpha_complementPoly, hα]
  have hΔ' : layerDisc (complementPoly P) = 0 := by
    rw [layerDisc_complementPoly, hΔ, map_zero]
  have hA_or : A1Poly P = 0 ∨ A2Poly P = 0 := by
    by_contra hne
    push Not at hne
    exact hp (hasRegularPropGradPair_of_A1_A2_ne_zero hQ h.consistent hα hΔ hne.1 hne.2)
  have hA'_or : A1Poly (complementPoly P) = 0 ∨ A2Poly (complementPoly P) = 0 := by
    by_contra hne
    push Not at hne
    exact hp' (hasRegularPropGradPair_of_A1_A2_ne_zero hQ' hcRev hα' hΔ' hne.1 hne.2)
  rcases hA_or with hA1 | hA2
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, Or.inl (isOneStepLayerForm_of_A1_eq_zero hQ hα hΔ hA1)⟩))
  rcases hA'_or with hA1' | hA2'
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, Or.inr (isOneStepLayerForm_of_A1_eq_zero hQ' hα' hΔ' hA1')⟩))
  -- Both `A2 = 0` and `A2' = 0`
  obtain ⟨eq1, eq2, eq3, eq0⟩ := A2_eq_zero_scalar_eqs hQ hα hA2
  obtain ⟨eq1', -, -, -⟩ := A2_eq_zero_scalar_eqs hQ' hα' hA2'
  by_cases hβ1 : splitBeta1 P ≠ 0
  · have hg2 : splitG2 P = splitG3 P * splitBeta3 P := by
      have hsub := (mul_eq_zero.mp eq1).resolve_left hβ1
      linear_combination -hsub
    have hg3 : splitG3 P * splitBeta1 P = 1 := by
      rw [hg2] at eq2; linear_combination -eq2
    have hg1 : splitG1 P = splitG3 P * splitBeta2 P := by
      rw [hg2] at eq3; linear_combination eq3
    have hg0 : splitG0 P = splitG3 P * splitB P := by
      rw [hg2] at eq0; linear_combination eq0
    exact Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, Or.inl (isOneStepLayerForm_of_relations hQ hα hΔ hβ1 hg3 hg2 hg1 hg0)⟩))
  · push Not at hβ1
    obtain ⟨hβ1', hβ3', hg2', hg3'⟩ := split_coeffs_complementPoly hQ
    rw [hβ1', hβ3', hg2', hg3', hβ1] at eq1'
    rw [hβ1] at eq2
    have hβ2 : splitBeta2 P ≠ 0 := by
      intro h0
      rw [h0] at eq2
      ring_nf at eq2
      exact one_ne_zero eq2
    have hg3 : splitG3 P = 0 := by
      have hmul : splitG3 P * splitBeta2 P = 0 := by linear_combination -eq1'
      exact (mul_eq_zero.mp hmul).resolve_right hβ2
    rw [hg3] at eq2 eq3 eq0
    have hg2_mul : splitG2 P * splitBeta2 P = 1 := by linear_combination -eq2
    have hg2 : splitG2 P = (splitBeta2 P)⁻¹ := by
      have h1 := congrArg (· * (splitBeta2 P)⁻¹) hg2_mul
      simpa [mul_assoc, mul_inv_cancel₀ hβ2] using h1
    have hg1 : splitG1 P = (splitBeta2 P)⁻¹ * splitBeta3 P := by
      rw [hg2] at eq3; linear_combination eq3
    have hg0 : splitG0 P = (splitBeta2 P)⁻¹ * splitB P := by
      rw [hg2] at eq0; linear_combination eq0
    have hm0 : midToFin5 0 = 1 := rfl
    have hm1 : midToFin5 1 = 2 := rfl
    have hm2 : midToFin5 2 = 3 := rfl
    refine Or.inr (Or.inr (Or.inr ⟨splitBeta2 P, splitB P, splitBeta3 P, Or.inl ⟨hβ2, ?_⟩⟩))
    rw [layerPoly_eq_U5_mul_D5 hQ hα hΔ]
    unfold layerU5 layerD5
    rw [layerGamma_eq_affine hQ, layerBeta_eq_affine hQ]
    simp only [map_add, map_mul, rename_C, rename_X, hm0, hm1, hm2, hβ1, hg3, hg2, hg1, hg0,
      map_zero, zero_mul, add_zero]
    have hinv : C (splitBeta2 P)⁻¹ * C (splitBeta2 P) = (1 : MvPolynomial (Fin 5) K) := by
      rw [← map_mul, inv_mul_cancel₀ hβ2, map_one]
    calc
      (X (0 : Fin 5) + (C (splitBeta2 P)⁻¹ * C (splitB P) +
          C (splitBeta2 P)⁻¹ * C (splitBeta3 P) * X 1 +
          C (splitBeta2 P)⁻¹ * X 2)) *
        (X 4 + (C (splitB P) + C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3))
        = (C (splitBeta2 P)⁻¹ * C (splitBeta2 P) * X 0 +
            C (splitBeta2 P)⁻¹ * C (splitB P) +
            C (splitBeta2 P)⁻¹ * C (splitBeta3 P) * X 1 +
            C (splitBeta2 P)⁻¹ * X 2) *
          (X 4 + (C (splitB P) + C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3)) := by
          rw [hinv, one_mul]; ring
      _ = C (splitBeta2 P)⁻¹ *
            (C (splitBeta2 P) * X 0 + C (splitBeta3 P) * X 1 + X 2 + C (splitB P)) *
            (C (splitBeta2 P) * X 2 + C (splitBeta3 P) * X 3 + X 4 + C (splitB P)) := by ring

end TwoFormAlternative

end IntegrableSystems.BHCC.Quadric
