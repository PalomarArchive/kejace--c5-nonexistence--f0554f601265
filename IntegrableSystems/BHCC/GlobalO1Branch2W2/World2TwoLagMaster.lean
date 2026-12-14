module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagProjection
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
import Mathlib.Tactic

/-!
# Fifteen-variable bridges for the two-lag projection

The matrix conventions in this file are those of `S2Z.tauMat`. Covectors are
coordinate vectors, so a pullback is multiplication by the transpose matrix.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagMaster

open MvPolynomial TwoLagProjection

set_option maxHeartbeats 1600000

variable {K : Type*} [Field K]

theorem basis_single {ι : Type*} [DecidableEq ι] (i : ι) :
    (fun j ↦ if i = j then (1 : K) else 0) = Pi.single i 1 := by
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

/-- The formal gradient evaluated at a point. -/
def gradientValue {σ : Type*} (P : MvPolynomial σ K) (z : σ → K) : σ → K :=
  fun r ↦ eval z (pderiv r P)

/-- Scalar linear functionals commute with the coefficient and evaluation vectors. -/
theorem scalar_polynomial {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial σ K) (φ : (ι → K) →ₗ[K] K) :
    (∀ m, (∑ r, C (φ (Pi.single r 1)) * p r).coeff m = φ (fun r ↦ (p r).coeff m)) ∧
    (∀ z, eval z (∑ r, C (φ (Pi.single r 1)) * p r) =
      φ (fun r ↦ eval z (p r))) := by
  classical
  constructor
  · intro m
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [coeff_sum, coeff_C_mul, smul_eq_mul, basis_single]
    apply Finset.sum_congr rfl
    intro r _
    exact mul_comm _ _
  · intro z
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
    simp [basis_single, smul_eq_mul, mul_comm]

/-- Over an infinite field the coefficient vectors and value vectors span the same space. -/
theorem coefficient_span_eq_value_span [Infinite K] {σ ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ K) :
    Submodule.span K (Set.range (fun m ↦ fun r ↦ (p r).coeff m)) =
      Submodule.span K (Set.range (fun z ↦ fun r ↦ eval z (p r))) := by
  classical
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨m, rfl⟩
    by_contra hn
    obtain ⟨φ, hφ, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hz (z : σ → K) : φ (fun r ↦ eval z (p r)) = 0 := by
      have hm := Submodule.mem_map_of_mem (f := φ)
        (Submodule.subset_span (s := Set.range (fun z ↦ fun r ↦ eval z (p r))) ⟨z, rfl⟩)
      rwa [hzero, Submodule.mem_bot] at hm
    have hp : (∑ r, C (φ (Pi.single r 1)) * p r) = 0 :=
      MvPolynomial.funext fun z ↦ by rw [(scalar_polynomial p φ).2 z, hz z, map_zero]
    exact hφ (by rw [← (scalar_polynomial p φ).1 m, hp]; rfl)
  · rintro _ ⟨z, rfl⟩
    by_contra hn
    obtain ⟨φ, hφ, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hz (m : σ →₀ ℕ) : φ (fun r ↦ (p r).coeff m) = 0 := by
      have hm := Submodule.mem_map_of_mem (f := φ)
        (Submodule.subset_span (s := Set.range (fun m ↦ fun r ↦ (p r).coeff m)) ⟨m, rfl⟩)
      rwa [hzero, Submodule.mem_bot] at hm
    have hp : (∑ r, C (φ (Pi.single r 1)) * p r) = 0 := by
      ext m
      rw [(scalar_polynomial p φ).1 m, hz m]; rfl
    exact hφ (by rw [← (scalar_polynomial p φ).2 z, hp, map_zero])

theorem covectorSpan_eq_gradientValue [Infinite K] {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) :
    covectorSpan P = Submodule.span K (Set.range (gradientValue P)) :=
  coefficient_span_eq_value_span (fun r ↦ pderiv r P)

/-- The coordinate dual of a linear map. -/
def coordinateDual {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) : (σ → K) →ₗ[K] (ι → K) where
  toFun U c := ∑ r, J (Pi.single c 1) r * U r
  map_add' U V := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a U := by ext c; simp [Finset.mul_sum, mul_left_comm]

/-- Polynomial substitution by a linear map. -/
def linearPull {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) : MvPolynomial σ K →ₐ[K] MvPolynomial ι K :=
  aeval (fun r ↦ ∑ c, C (J (Pi.single c 1) r) * X c)

theorem eval_linearPull {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) (P : MvPolynomial σ K) (x : ι → K) :
    eval x (linearPull J P) = eval (J x) P := by
  have hj (r : σ) : (∑ c, J (Pi.single c 1) r * x c) = J x r := by
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
    simp [Finset.sum_apply, basis_single, smul_eq_mul, mul_comm]
  induction P using MvPolynomial.induction_on with
  | C a => simp [linearPull]
  | add P Q hp hq => simp_all
  | mul_X P r hp =>
    rw [map_mul, map_mul, hp]
    simp [linearPull, hj]

/-- Formal chain rule, with coordinate covectors rather than abstract duals. -/
theorem pderiv_linearPull {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) (P : MvPolynomial σ K) (c : ι) :
    pderiv c (linearPull J P) =
      ∑ r, C (J (Pi.single c 1) r) * linearPull J (pderiv r P) := by
  classical
  have hx (r : σ) : pderiv c (linearPull J (X r)) = C (J (Pi.single c 1) r) := by
    simp [linearPull, pderiv_X, Pi.single_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp [linearPull]
  | add P Q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X P r hp =>
    simp only [map_mul, pderiv_mul, hp, hx, map_add]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [Finset.sum_mul, mul_assoc]
    · simp [pderiv_X, Pi.single_apply, linearPull, mul_comm]

/-- Differentiating a pullback identity gives an identity of pulled-back gradients. -/
theorem gradient_pullback_identity [Infinite K] {σ ι : Type*}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial σ K) (J H : (ι → K) →ₗ[K] (σ → K)) (e : K)
    (heq : ∀ x, eval (J x) P = e * eval (H x) P) (x : ι → K) :
    coordinateDual J (gradientValue P (J x)) =
      e • coordinateDual H (gradientValue P (H x)) := by
  have hp : linearPull J P = C e * linearPull H P :=
    MvPolynomial.funext fun x ↦ by simpa [eval_linearPull] using heq x
  ext c
  have hd := congrArg (fun Q ↦ eval x (pderiv c Q)) hp
  simpa [pderiv_C_mul, pderiv_linearPull, eval_linearPull,
    coordinateDual, gradientValue, Finset.mul_sum] using hd

/-- The defining adjoint identity for coordinate duals. -/
theorem coordinateDual_pairing {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) (U : σ → K) (x : ι → K) :
    (∑ c, x c * coordinateDual J U c) = ∑ r, J x r * U r := by
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [coordinateDual, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, basis_single, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Surjectivity of the primal map is injectivity of the coordinate dual. -/
theorem coordinateDual_injective {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (J : (ι → K) →ₗ[K] (σ → K)) (hJ : Function.Surjective J) :
    Function.Injective (coordinateDual J) := by
  classical
  intro U V he
  ext r
  obtain ⟨x, hx⟩ := hJ (Pi.single r 1)
  have hpair := congrArg (fun w : ι → K ↦ ∑ c, x c * w c) he
  simpa [coordinateDual_pairing, hx, Pi.single_apply] using hpair

/-- The chain-rule bridge from (12). No surjectivity is required of `J`. -/
theorem covectorSpan_pullback_eq [Infinite K] {σ ι : Type*}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial σ K) (J H : (ι → K) →ₗ[K] (σ → K))
    (hH : Function.Surjective H) (e : K) (he : e ≠ 0)
    (heq : ∀ x, eval (J x) P = e * eval (H x) P) :
    (covectorSpan P).map (coordinateDual J) =
      (covectorSpan P).map (coordinateDual H) := by
  classical
  have hle : (covectorSpan P).map (coordinateDual H) ≤
      (covectorSpan P).map (coordinateDual J) := by
    rw [covectorSpan_eq_gradientValue, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hH z
    have hm : coordinateDual J (gradientValue P (J x)) ∈
        (covectorSpan P).map (coordinateDual J) :=
      Submodule.mem_map_of_mem (by rw [covectorSpan_eq_gradientValue]; exact Submodule.subset_span ⟨J x, rfl⟩)
    rw [gradient_pullback_identity P J H e heq] at hm
    rw [covectorSpan_eq_gradientValue] at hm
    exact (Submodule.smul_mem_iff _ he).mp hm
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.equivMapOfInjective _ (coordinateDual_injective H hH) _).finrank_eq.le

/-- Pullback equality for the joint covectors of two forms, with common multipliers. -/
theorem joint_covectorSpan_pullback_eq [Infinite K] {σ ι : Type*}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (A B : MvPolynomial σ K) (J H : (ι → K) →ₗ[K] (σ → K))
    (hH : Function.Surjective H) (e : K) (he : e ≠ 0)
    (hA : ∀ x, eval (J x) A = e * eval (H x) A)
    (hB : ∀ x, eval (J x) B = e * eval (H x) B) :
    (covectorSpan A ⊔ covectorSpan B).map (coordinateDual J) =
      (covectorSpan A ⊔ covectorSpan B).map (coordinateDual H) := by
  rw [Submodule.map_sup, Submodule.map_sup,
    covectorSpan_pullback_eq A J H hH e he hA,
    covectorSpan_pullback_eq B J H hH e he hB]

/-- Retained output variables: six weight-two entries, followed by four lags. -/
def outputSlot (r : Fin 10) : Fin 15 := ⟨r.val + 5, by omega⟩

/-- Retained input triples in increasing missing-pair order. -/
def tripleSlot (c : Fin 10) : Fin 26 := ⟨25 - c.val, by omega⟩

theorem outputSlot_injective : Function.Injective outputSlot := by
  intro r s he
  exact Fin.ext (by have := congrArg Fin.val he; dsimp [outputSlot] at this; omega)

/-- The output covector projection. -/
def outputProjection : (Fin 15 → K) →ₗ[K] (Fin 10 → K) where
  toFun U := U ∘ outputSlot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The input covector projection onto triples. -/
def tripleProjection : (Fin 26 → K) →ₗ[K] (Fin 10 → K) where
  toFun U := U ∘ tripleSlot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual coordinate dual of the Method E2 Jacobian. -/
def tauDual (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (i : Fin 5) :
    (Fin 15 → K) →ₗ[K] (Fin 26 → K) :=
  Matrix.mulVecLin (S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i).transpose

/-- Finite wiring table for direct triple columns. -/
theorem tauLowCol_triple : ∀ (i : Fin 5) (r : Fin 11) (c : Fin 10),
    S2Z.tauLowCol i r = tripleSlot c ↔
      i ≠ (missingPair c).1 ∧ i ≠ (missingPair c).2 ∧
        r.val = 5 + (localIndex (faceIndex i (missingPair c).1)
          (faceIndex i (missingPair c).2)).val := by decide

/-- Finite wiring table for the two lag contributions. -/
theorem tauW3Src_triple : ∀ (m : Fin 5) (c : Fin 10),
    S2Z.tauW3Src m (tripleSlot c) =
      if m = (missingPair c).1 then some ⟨11 + (rightLag c).val, by omega⟩
      else if m = (missingPair c).2 then some ⟨11 + (leftLag c).val, by omega⟩
      else none := by decide

/-- The triple-column formula is exactly (13), including its direct-column lag terms. -/
theorem tauDual_triples (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (i : Fin 5) (U : Fin 15 → K) :
    tripleProjection (tauDual c a g i U) = dualMap g i (outputProjection U) := by
  ext r
  change (∑ s : Fin 15, S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i s (tripleSlot r) * U s) = _
  rw [Fin.sum_univ_add (a := 11) (b := 4)]
  have hlo (s : Fin 11) :
      S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i (s.castAdd 4) (tripleSlot r) =
        if S2Z.tauLowCol i s = tripleSlot r then 1 else 0 := by
    simp [S2Z.tauMat, s.isLt, eq_comm]
  have hhi (s : Fin 4) :
      S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i (Fin.natAdd 11 s) (tripleSlot r) =
        (S2Z.tauW3Src (i.succAbove s) (tripleSlot r)).elim 0 (S2Z.cagVec c a g) := by
    simp [S2Z.tauMat]
  simp_rw [hlo, tauLowCol_triple, hhi, tauW3Src_triple]
  fin_cases i <;> fin_cases r <;>
    simp [Fin.sum_univ_succ, Fin.succAbove, S2Z.cagVec, dualMap, dual, missingPair,
      localIndex, faceIndex, leftLag, rightLag, lagSlot, outputProjection, outputSlot] <;> ring

/-- The commuting square required by `no_lost_dimensions`. -/
theorem tauDual_comm (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (i : Fin 5) :
    tripleProjection.comp (tauDual c a g i) = (dualMap g i).comp outputProjection :=
  LinearMap.ext (tauDual_triples c a g i)

/-- Direct bottom and singleton columns on a face. -/
def lowColumn (i : Fin 5) (k : Fin 26) : Prop :=
  ∃ r : Fin 5, S2Z.tauLowCol i ⟨r.val, by omega⟩ = k

/-- No initial vertex belongs to the direct low columns of every face. -/
theorem lowColumn_empty : ∀ k : Fin 26, ∃ i : Fin 5, ¬ lowColumn i k := by
  unfold lowColumn
  decide

/-- With zero high covectors, only the five direct low columns remain. -/
theorem tauDual_low (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (i : Fin 5) (U : Fin 15 → K) (hz : outputProjection U = 0) (k : Fin 26) :
    tauDual c a g i U k =
      ∑ r : Fin 5, (if k = S2Z.tauLowCol i ⟨r.val, by omega⟩ then 1 else 0) *
        U ⟨r.val, by omega⟩ := by
  have hhigh (r : Fin 10) : U (outputSlot r) = 0 := congrFun hz r
  change (∑ r : Fin 15, S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i r k * U r) = _
  rw [Fin.sum_univ_add (a := 5) (b := 10)]
  have htail : (∑ r : Fin 10,
      S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i (Fin.natAdd 5 r) k *
        U (Fin.natAdd 5 r)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have he : Fin.natAdd 5 r = outputSlot r := Fin.ext (by simp [outputSlot]; omega)
    rw [he, hhigh r, mul_zero]
  rw [htail, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val < 11 := by omega
  simp only [S2Z.tauMat, Matrix.of_apply, Fin.val_castAdd, dite_eq_left hr]
  split_ifs <;> rfl

/-- The support implication required by `no_lost_dimensions`. -/
theorem tauDual_low_support (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (i : Fin 5) (U : Fin 15 → K) (hz : outputProjection U = 0)
    (k : Fin 26) (hk : ¬ lowColumn i k) : tauDual c a g i U k = 0 := by
  rw [tauDual_low c a g i U hz k]
  apply Finset.sum_eq_zero
  intro r _
  have hn : k ≠ S2Z.tauLowCol i ⟨r.val, by omega⟩ := fun he ↦ hk ⟨r, he.symm⟩
  simp [hn]

/-- The remaining five covectors are recovered from their distinct direct pivots. -/
theorem tauDual_low_pivot (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (i : Fin 5) (U : Fin 15 → K) (hz : outputProjection U = 0) (r : Fin 5) :
    tauDual c a g i U (S2Z.tauLowCol i ⟨r.val, by omega⟩) = U ⟨r.val, by omega⟩ := by
  rw [tauDual_low c a g i U hz]
  have he (s : Fin 5) :
      (S2Z.tauLowCol i ⟨r.val, by omega⟩ = S2Z.tauLowCol i ⟨s.val, by omega⟩) ↔ r = s := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun x : Fin 11 ↦ x.val) (S2Z.tauLowCol_injective i h))
    · rintro rfl; rfl
  simp [he]

/-- Eleven direct pivots and the four private triple pivots give rank fifteen. -/
theorem tauDual_anchor_injective (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (h : Fin 5) (ha : Anchor g h) : Function.Injective (tauDual c a g h) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro U hz
  have hp : outputProjection U = 0 := by
    apply dual_anchor_injective g h ha
    rw [← tauDual_triples, hz, map_zero, map_zero]
  have hlow (r : Fin 5) : U ⟨r.val, by omega⟩ = 0 := by
    rw [← tauDual_low_pivot c a g h U hp r, hz]
    rfl
  ext r
  by_cases hr : r.val < 5
  · exact hlow ⟨r.val, hr⟩
  · have he : r = outputSlot ⟨r.val - 5, by omega⟩ := Fin.ext (by simp [outputSlot]; omega)
    rw [he]
    exact congrFun hp _

/-- Exact specialization of the projection engine to `S2Z.tauMat`. -/
theorem tauDual_no_lost_dimensions (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (h : Fin 5) (ha : Anchor g h) (W : Submodule K (Fin 15 → K))
    (hc : ∀ i, W.map (tauDual c a g i) = W.map (tauDual c a g h)) :
    Set.InjOn (outputProjection (K := K)) (W : Set (Fin 15 → K)) :=
  no_lost_dimensions g h ha (tauDual c a g) outputProjection tripleProjection
    (tauDual_comm c a g) (tauDual_anchor_injective c a g h ha)
    lowColumn lowColumn_empty (tauDual_low_support c a g) W hc

/-- Primal version of the exact Method E2 matrix. -/
def tauPrimal (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (i : Fin 5) :
    (Fin 26 → K) →ₗ[K] (Fin 15 → K) :=
  Matrix.mulVecLin (S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i)

/-- The coordinate dual really is the transpose of `tauMat`. -/
theorem coordinateDual_tauPrimal (c : Fin 4 → K) (a : Fin 6 → K)
    (g : Fin 4 → K) (i : Fin 5) :
    coordinateDual (tauPrimal c a g i) = tauDual c a g i := by
  ext U k
  simp [coordinateDual, tauPrimal, tauDual, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Private pivots make the actual fifteen-variable anchor onto. -/
theorem tauPrimal_anchor_surjective (c : Fin 4 → K) (a : Fin 6 → K)
    (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h) :
    Function.Surjective (tauPrimal c a g h) := by
  have hi := tauDual_anchor_injective c a g h ha
  have hl := Matrix.mulVec_injective_iff.mp hi
  have hr : LinearIndependent K (S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) h).row := by
    simpa using hl
  exact hr.mulVec_surjective

/-- Equivalent rank-fifteen statement for the primal anchor matrix. -/
theorem tauMat_anchor_rank (c : Fin 4 → K) (a : Fin 6 → K)
    (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h) :
    (S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) h).rank = 15 := by
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp
    (tauPrimal_anchor_surjective c a g h ha)

/-- (12) gives equal covector pullbacks for the actual face matrices. -/
theorem tau_covectorSpan_pullback_eq [Infinite K]
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (h : Fin 5) (ha : Anchor g h) (P : MvPolynomial (Fin 15) K)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ i x, eval (tauPrimal c a g i x) P = e i * eval (tauPrimal c a g h x) P) :
    ∀ i, (covectorSpan P).map (tauDual c a g i) =
      (covectorSpan P).map (tauDual c a g h) := by
  intro i
  simpa only [coordinateDual_tauPrimal] using
    covectorSpan_pullback_eq P (tauPrimal c a g i) (tauPrimal c a g h)
      (tauPrimal_anchor_surjective c a g h ha) (e i) (he i) (hp i)

/-- The complete chain-rule and no-lost-dimensions bridge for a single form. -/
theorem tau_covectorSpan_injective [Infinite K]
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (h : Fin 5) (ha : Anchor g h) (P : MvPolynomial (Fin 15) K)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ i x, eval (tauPrimal c a g i x) P = e i * eval (tauPrimal c a g h x) P) :
    Set.InjOn (outputProjection (K := K)) (covectorSpan P : Set (Fin 15 → K)) :=
  tauDual_no_lost_dimensions c a g h ha (covectorSpan P)
    (tau_covectorSpan_pullback_eq c a g h ha P e he hp)

/-- The nonconsecutive lowest-form theorem, now with the exact fifteen-variable Jacobian. -/
theorem nonconsec_tau_degree_one [CharZero K]
    (c : Fin 4 → K) (a : Fin 6 → K) (α β : K) (hα : α ≠ 0)
    (k : Fin 4) (hk : k = 2 ∨ k = 3)
    (P : MvPolynomial (Fin 15) K) (d : ℕ) (hd : 1 ≤ d) (hn : P ≠ 0)
    (hh : P.IsHomogeneous d) (hma : ∀ r, P.degreeOf r ≤ 1)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ i x,
      eval (tauPrimal c a (fun p ↦ if p = 0 then α else if p = k then β else 0) i x) P =
        e i * eval (tauPrimal c a (fun p ↦ if p = 0 then α else if p = k then β else 0) 0 x) P) :
    d = 1 := by
  let g : Fin 4 → K := fun p ↦ if p = 0 then α else if p = k then β else 0
  have ha : Anchor g 0 := by
    constructor
    · intro p hp; omega
    · intro p hp
      have h0 : p = 0 := Fin.ext hp
      simpa [g, h0] using hα
  have hc := tau_covectorSpan_pullback_eq c a g 0 ha P e he hp
  exact nonconsec_degree_one α β hα k hk P d hd hn hh hma outputProjection
    (tauDual_no_lost_dimensions c a g 0 ha _ hc)
    (projected_commonImage g (tauDual c a g) outputProjection tripleProjection
      (tauDual_comm c a g) _ 0 hc)

/-- A degree-one monomial is one coordinate. -/
theorem exponent_degree_one {σ : Type*} (m : σ →₀ ℕ) (hd : m.degree = 1) :
    ∃ r, m = Finsupp.single r 1 := by
  classical
  have hn : m ≠ 0 := by intro he; simp [he] at hd
  obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hpos : 1 ≤ m r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
  let t := m - Finsupp.single r 1
  have ht : t + Finsupp.single r 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
  have hz : t = 0 := (Finsupp.degree_eq_zero_iff t).mp (by
    have hh := congrArg Finsupp.degree ht
    simp only [map_add, Finsupp.degree_single, hd] at hh
    omega)
  exact ⟨r, by simpa [hz] using ht.symm⟩

/-- A homogeneous linear form is determined by its constant gradient. -/
theorem homogeneous_one_ext {σ : Type*} (P Q : MvPolynomial σ K)
    (hP : P.IsHomogeneous 1) (hQ : Q.IsHomogeneous 1)
    (he : gradientCoeff P 0 = gradientCoeff Q 0) : P = Q := by
  classical
  ext m
  by_cases hd : m.degree = 1
  · obtain ⟨r, rfl⟩ := exponent_degree_one m hd
    simpa [gradientCoeff, coeff_pderiv] using congrFun he r
  · rw [hP.coeff_eq_zero hd, hQ.coeff_eq_zero hd]

/-- Two linear forms in a common covector space of dimension at most one are proportional. -/
theorem homogeneous_one_proportional {σ : Type*} [Fintype σ]
    (P L : MvPolynomial σ K) (hP : P.IsHomogeneous 1) (hL : L.IsHomogeneous 1)
    (hn : L ≠ 0) (W : Submodule K (σ → K))
    (hp : covectorSpan P ≤ W) (hl : covectorSpan L ≤ W)
    (hdim : Module.finrank K W ≤ 1) : ∃ u, P = C u * L := by
  classical
  have hv : gradientCoeff L 0 ∈ W := hl (Submodule.subset_span ⟨0, rfl⟩)
  have hu : gradientCoeff P 0 ∈ W := hp (Submodule.subset_span ⟨0, rfl⟩)
  have hvn : gradientCoeff L 0 ≠ 0 := by
    intro he
    exact hn (homogeneous_one_ext L 0 hL (by intro m hm; simp at hm)
      (by ext r; simpa [gradientCoeff] using congrFun he r))
  have hd1 : Module.finrank K W = 1 := by
    have hpos := Submodule.one_le_finrank_iff.mpr (W.ne_bot_iff.mpr ⟨_, hv, hvn⟩)
    omega
  obtain ⟨u, he⟩ := exists_smul_eq_of_finrank_eq_one hd1
    (x := (⟨gradientCoeff L 0, hv⟩ : W))
    (by intro he; exact hvn (congrArg Subtype.val he)) (⟨gradientCoeff P 0, hu⟩ : W)
  refine ⟨u, homogeneous_one_ext P (C u * L) hP (hL.C_mul u) ?_⟩
  have hh := congrArg Subtype.val he
  ext r
  simpa [gradientCoeff, pderiv_C_mul] using (congrFun hh r).symm

/-- Constant multiples do not enlarge the coefficient covector space. -/
theorem covectorSpan_C_mul_le {σ : Type*} (P : MvPolynomial σ K) (u : K) :
    covectorSpan (C u * P) ≤ covectorSpan P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  have he : gradientCoeff (C u * P) m = u • gradientCoeff P m := by
    ext r
    simp [gradientCoeff]
  rw [he]
  exact Submodule.smul_mem _ u (Submodule.subset_span ⟨m, rfl⟩)

/-- Multiaffinity of a member of a two-generator pencil. -/
theorem pencil_multiaffine {σ : Type*} (A B : MvPolynomial σ K)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1) (s t : K) :
    ∀ r, (C s * A + C t * B).degreeOf r ≤ 1 := by
  intro r
  exact (degreeOf_add_le r _ _).trans (max_le
    ((degreeOf_C_mul_le A r s).trans (hA r)) ((degreeOf_C_mul_le B r t).trans (hB r)))

/-- Vanishing constant coefficient makes the lowest nonzero degree positive. -/
theorem lowest_positive {σ : Type*} (P : MvPolynomial σ K) (d : ℕ)
    (h0 : P.coeff 0 = 0) (hl : Lowest P d) : 1 ≤ d := by
  by_contra h
  have hz : d = 0 := by omega
  exact hl.1 (by rw [hz, homogeneousComponent_zero, h0, map_zero])

/-- The full fifteen-variable pencil obstruction for either nonconsecutive support. -/
theorem nonconsec_tau_pencil_false [CharZero K]
    (c : Fin 4 → K) (a : Fin 6 → K) (α β : K) (hα : α ≠ 0)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (A B : MvPolynomial (Fin 15) K)
    (hind : ∀ s t : K, C s * A + C t * B = 0 → s = 0 ∧ t = 0)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1)
    (h0 : A.coeff 0 = 0 ∧ B.coeff 0 = 0)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ s t d, Lowest (C s * A + C t * B) d → ∀ i x,
      eval (tauPrimal c a (fun p ↦ if p = 0 then α else if p = k then β else 0) i x)
          (homogeneousComponent d (C s * A + C t * B)) =
        e i * eval (tauPrimal c a (fun p ↦ if p = 0 then α else if p = k then β else 0) 0 x)
          (homogeneousComponent d (C s * A + C t * B))) : False := by
  let g : Fin 4 → K := fun p ↦ if p = 0 then α else if p = k then β else 0
  have ha : Anchor g 0 := by
    constructor
    · intro p hp; omega
    · intro p hp
      have h0 : p = 0 := Fin.ext hp
      simpa [g, h0] using hα
  have hdeg (s t : K) (d : ℕ) (hl : Lowest (C s * A + C t * B) d) : d = 1 :=
    nonconsec_tau_degree_one c a α β hα k hk _ d
      (lowest_positive _ d (by simp [h0.1, h0.2]) hl) hl.1
      (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_multiaffine _ (pencil_multiaffine A B hA hB s t) d) e he (hp s t d hl)
  have hnA : A ≠ 0 := by
    intro hz
    exact one_ne_zero (hind 1 0 (by simp [hz])).1
  obtain ⟨dA, hLA⟩ := exists_lowest A hnA
  have hdA : dA = 1 := hdeg 1 0 dA (by simpa using hLA)
  subst dA
  let L := homogeneousComponent 1 A
  have hLc : ∀ i, (covectorSpan L).map (tauDual c a g i) =
      (covectorSpan L).map (tauDual c a g 0) :=
    tau_covectorSpan_pullback_eq c a g 0 ha L e he
      (by simpa [L] using hp 1 0 1 (by simpa using hLA))
  apply pencil_common_line_false A B L hind
  intro s t d hl
  have hd := hdeg s t d hl
  subst d
  refine ⟨rfl, ?_⟩
  let P := homogeneousComponent 1 (C s * A + C t * B)
  let W := covectorSpan P ⊔ covectorSpan L
  have hPc := tau_covectorSpan_pullback_eq c a g 0 ha P e he (hp s t 1 hl)
  have hc (i : Fin 5) : W.map (tauDual c a g i) = W.map (tauDual c a g 0) := by
    simp only [W, Submodule.map_sup, hPc i, hLc i]
  have hi := tauDual_no_lost_dimensions c a g 0 ha W hc
  have hproj := projected_commonImage g (tauDual c a g) outputProjection tripleProjection
    (tauDual_comm c a g) W 0 hc
  have hdim : Module.finrank K W ≤ 1 :=
    (finrank_le_projection outputProjection W hi).trans
      (nonconsec_finrank α β hα k hk _ (fun U hU i ↦
        commonImage_supported_all (by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [g, hp.1, hp.2]) hproj i hU))
  exact homogeneous_one_proportional P L (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) hLA.1 W le_sup_left le_sup_right hdim

/-- Extension by zero along a coordinate inclusion. -/
def coordinateEmbed {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (f : σ → τ) (z : σ → K) : τ → K :=
  ∑ r, z r • Pi.single (f r) 1

/-- Restriction of a polynomial evaluates on the corresponding coordinate subspace. -/
theorem eval_coordinateEmbed {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (f : σ → τ) (hf : Function.Injective f) (P : MvPolynomial τ K) (z : σ → K) :
    eval (coordinateEmbed f z) P = eval z (P.killCompl hf) := by
  classical
  have hsame (r : σ) : coordinateEmbed f z (f r) = z r := by
    simp [coordinateEmbed, Pi.single_apply, hf.eq_iff]
  have hother (r : τ) (hr : r ∉ Set.range f) : coordinateEmbed f z r = 0 := by
    simp only [coordinateEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro s _
    rw [Pi.single_eq_of_ne (fun he ↦ hr ⟨s, he.symm⟩), mul_zero]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hp hq => simp [hp, hq]
  | mul_X P r hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases hr : r ∈ Set.range f
    · obtain ⟨s, rfl⟩ := hr
      simp [killCompl, Equiv.ofInjective_symm_apply, hsame]
    · have hn : ¬ ∃ s, f s = r := hr
      simp [killCompl, hn, hother r hr]

/-- The three consecutive output slots in the original fifteen-variable ordering. -/
def triangleSlot (j : Fin 2) : Fin 3 → Fin 15 :=
  if j = 0 then ![5,11,12] else ![8,12,13]

theorem triangleSlot_injective (j : Fin 2) : Function.Injective (triangleSlot j) := by
  fin_cases j <;> decide

/-- The three input edges in the projection's missing-pair ordering. -/
def triangleEdge (j : Fin 2) : Fin 3 → Fin 10 :=
  if j = 0 then ![0,1,4] else ![4,5,7]

/-- The three-variable substitutions in (14). -/
def triangleTuple (α β x y z : K) (s : Fin 3) : Fin 3 → K :=
  if s = 0 then ![z,α*x+β*z,α*y+β*z]
  else if s = 1 then ![y,α*x+β*y,α*y+β*z]
  else ![x,α*x+β*y,α*x+β*z]

/-- Entrywise form of the verified triple-column identity. -/
theorem tauMat_triple_entry (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (i : Fin 5) (s : Fin 15) (r : Fin 10) :
    S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i s (tripleSlot r) =
      dualMap g i (outputProjection (Pi.single s 1)) r := by
  have hh := congrFun (tauDual_triples c a g i (Pi.single s 1)) r
  simpa [tripleProjection, tauDual, Matrix.mulVec, dotProduct, Pi.single_apply] using hh

/-- Matrix multiplication on a coordinate subspace. -/
theorem tauPrimal_coordinateEmbed {σ : Type*} [Fintype σ]
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (i : Fin 5)
    (f : σ → Fin 26) (z : σ → K) (r : Fin 15) :
    tauPrimal c a g i (coordinateEmbed f z) r =
      ∑ s, z s * S2Z.tauMat (fun _ ↦ S2Z.cagVec c a g) i r (f s) := by
  simp only [coordinateEmbed, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp [tauPrimal, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Formula (14) inside the actual fifteen-variable face matrices. -/
theorem tauPrimal_triangle (c : Fin 4 → K) (a : Fin 6 → K)
    (α β x y z : K) (j : Fin 2) (s : Fin 3) :
    tauPrimal c a (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0)
      ⟨j.val+s.val, by omega⟩
      (coordinateEmbed (tripleSlot ∘ triangleEdge j) ![x,y,z]) =
        coordinateEmbed (triangleSlot j) (triangleTuple α β x y z s) := by
  ext r
  rw [tauPrimal_coordinateEmbed]
  simp only [Function.comp_apply, tauMat_triple_entry]
  fin_cases j <;> fin_cases s <;> fin_cases r <;>
    simp [coordinateEmbed, triangleSlot, triangleEdge, triangleTuple,
      Fin.sum_univ_succ, dualMap, dual, missingPair, localIndex, faceIndex,
      leftLag, rightLag, lagSlot, outputProjection, outputSlot, Pi.single_apply] <;> ring

/-- The middle consecutive face has all four private pivots. -/
theorem consec_anchor (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) (j : Fin 2) :
    Anchor (fun p : Fin 4 ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0)
      ⟨j.val+1, by omega⟩ := by
  fin_cases j <;> constructor <;> intro p hp <;> fin_cases p <;> simp_all

/-- Faithfulness of the three consecutive coordinates on any common-image covector space. -/
theorem consec_triangle_injective (c : Fin 4 → K) (a : Fin 6 → K)
    (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) (j : Fin 2)
    (W : Submodule K (Fin 15 → K))
    (hc : ∀ i, W.map (tauDual c a
        (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0) i) =
      W.map (tauDual c a
        (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0)
        ⟨j.val+1, by omega⟩)) :
    Set.InjOn (fun U : Fin 15 → K ↦ U ∘ triangleSlot j) (W : Set (Fin 15 → K)) := by
  let g : Fin 4 → K := fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0
  have ha : Anchor g ⟨j.val+1, by omega⟩ := consec_anchor α β hα hβ j
  have hzero : ∀ p : Fin 4,
      p ∉ ({⟨j.val, by omega⟩, ⟨j.val+1, by omega⟩} : Finset (Fin 4)) → g p = 0 := by
    intro p hp
    fin_cases j <;> fin_cases p <;> simp_all [g]
  have hi := tauDual_no_lost_dimensions c a g _ ha W hc
  have hproj := projected_commonImage g (tauDual c a g) outputProjection tripleProjection
    (tauDual_comm c a g) W ⟨j.val+1, by omega⟩ hc
  intro U hU V hV he
  let D := U - V
  have hD : D ∈ W := W.sub_mem hU hV
  have hs := consec_output_support α β hα hβ j (outputProjection D)
    (fun i ↦ commonImage_supported_all hzero hproj i (Submodule.mem_map_of_mem hD))
  have hz3 : D ∘ triangleSlot j = 0 := by
    ext r
    exact sub_eq_zero.mpr (congrFun he r)
  have hz10 : outputProjection D = 0 := by
    ext r
    fin_cases j <;> fin_cases r
    all_goals first
      | exact congrFun hz3 0
      | exact congrFun hz3 1
      | exact congrFun hz3 2
      | exact hs _ (by decide) (by decide) (by decide)
  exact hi hU hV (sub_eq_zero.mp (by simpa only [D, map_sub] using hz10))

/-- The consecutive classification lifted to homogeneous forms in fifteen variables. -/
theorem consec_tau_form_classification [CharZero K]
    (c : Fin 4 → K) (a : Fin 6 → K) (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (j : Fin 2) (P : MvPolynomial (Fin 15) K) (d : ℕ) (hd : 1 ≤ d)
    (hn : P ≠ 0) (hh : P.IsHomogeneous d) (hma : ∀ r, P.degreeOf r ≤ 1)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ i x,
      eval (tauPrimal c a (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0) i x) P =
        e i * eval (tauPrimal c a
          (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0)
          ⟨j.val+1, by omega⟩ x) P) :
    d = 1 ∧ ∃ u, P.killCompl (triangleSlot_injective j) = C u * consecutiveLine α β := by
  let g : Fin 4 → K := fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0
  have ha : Anchor g ⟨j.val+1, by omega⟩ := consec_anchor α β hα hβ j
  have hc := tau_covectorSpan_pullback_eq c a g _ ha P e he hp
  have hi := consec_triangle_injective c a α β hα hβ j (covectorSpan P) hc
  apply consecutive_form_classification α β (e ⟨j.val, by omega⟩) (e ⟨j.val+2, by omega⟩)
    hα hβ (he _) (P.killCompl (triangleSlot_injective j)) d hd
    (restriction_ne_zero _ _ P hn hi) (restriction_homogeneous _ _ P d hh)
    (restriction_multiaffine _ _ P hma)
  · intro x y z
    have h := hp ⟨j.val, by omega⟩ (coordinateEmbed (tripleSlot ∘ triangleEdge j) ![x,y,z])
    change eval (tauPrimal c a g ⟨j.val+0, by omega⟩ _) P =
      e ⟨j.val, by omega⟩ * eval (tauPrimal c a g ⟨j.val+1, by omega⟩ _) P at h
    have ht0 := tauPrimal_triangle c a α β x y z j ⟨0, by decide⟩
    have ht1 := tauPrimal_triangle c a α β x y z j ⟨1, by decide⟩
    dsimp only [g] at h
    rw [ht0, ht1,
      eval_coordinateEmbed _ (triangleSlot_injective j),
      eval_coordinateEmbed _ (triangleSlot_injective j)] at h
    simpa [triangleTuple] using h
  · intro x y z
    have h := hp ⟨j.val+2, by omega⟩ (coordinateEmbed (tripleSlot ∘ triangleEdge j) ![x,y,z])
    have ht2 := tauPrimal_triangle c a α β x y z j ⟨2, by decide⟩
    have ht1 := tauPrimal_triangle c a α β x y z j ⟨1, by decide⟩
    rw [ht2, ht1,
      eval_coordinateEmbed _ (triangleSlot_injective j),
      eval_coordinateEmbed _ (triangleSlot_injective j)] at h
    simpa [triangleTuple] using h

/-- Cancellation of the common consecutive line in the original fifteen-variable pencil. -/
theorem consec_tau_pencil_false [CharZero K]
    (c : Fin 4 → K) (a : Fin 6 → K) (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (j : Fin 2) (A B : MvPolynomial (Fin 15) K)
    (hind : ∀ s t : K, C s * A + C t * B = 0 → s = 0 ∧ t = 0)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1)
    (h0 : A.coeff 0 = 0 ∧ B.coeff 0 = 0)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ s t d, Lowest (C s * A + C t * B) d → ∀ i x,
      eval (tauPrimal c a (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0) i x)
          (homogeneousComponent d (C s * A + C t * B)) =
        e i * eval (tauPrimal c a (fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0)
          ⟨j.val+1, by omega⟩ x) (homogeneousComponent d (C s * A + C t * B))) : False := by
  let g : Fin 4 → K := fun p ↦ if p.val = j.val then α else if p.val = j.val+1 then β else 0
  have ha : Anchor g ⟨j.val+1, by omega⟩ := consec_anchor α β hα hβ j
  have hclass (s t : K) (d : ℕ) (hl : Lowest (C s * A + C t * B) d) :
      d = 1 ∧ ∃ u, (homogeneousComponent d (C s * A + C t * B)).killCompl
        (triangleSlot_injective j) = C u * consecutiveLine α β :=
    consec_tau_form_classification c a α β hα hβ j _ d
      (lowest_positive _ d (by simp [h0.1, h0.2]) hl) hl.1
      (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_multiaffine _ (pencil_multiaffine A B hA hB s t) d) e he (hp s t d hl)
  have hnA : A ≠ 0 := by
    intro hz
    exact one_ne_zero (hind 1 0 (by simp [hz])).1
  obtain ⟨dA, hLA⟩ := exists_lowest A hnA
  obtain ⟨hdA, v, hv⟩ := hclass 1 0 dA (by simpa using hLA)
  subst dA
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hv
  let L := homogeneousComponent 1 A
  have hLc := tau_covectorSpan_pullback_eq c a g _ ha L e he
    (by simpa [L] using hp 1 0 1 (by simpa using hLA))
  have hLn : L.killCompl (triangleSlot_injective j) ≠ 0 :=
    restriction_ne_zero _ _ L hLA.1
      (consec_triangle_injective c a α β hα hβ j (covectorSpan L) hLc)
  have hvn : v ≠ 0 := by
    intro hz
    exact hLn (by simpa [L, hz] using hv)
  apply pencil_common_line_false A B L hind
  intro s t d hl
  obtain ⟨hd, u, hu⟩ := hclass s t d hl
  subst d
  refine ⟨rfl, u / v, ?_⟩
  let P := homogeneousComponent 1 (C s * A + C t * B)
  let W := covectorSpan P ⊔ covectorSpan L
  have hPc := tau_covectorSpan_pullback_eq c a g _ ha P e he (hp s t 1 hl)
  have hc (i : Fin 5) : W.map (tauDual c a g i) = W.map (tauDual c a g ⟨j.val+1, by omega⟩) := by
    simp only [W, Submodule.map_sup, hPc i, hLc i]
  apply restriction_injective (triangleSlot j) (triangleSlot_injective j) W
    (consec_triangle_injective c a α β hα hβ j W hc) P (C (u/v) * L)
    le_sup_left ((covectorSpan_C_mul_le L (u/v)).trans le_sup_right)
  rw [hu, map_mul, killCompl_C, hv, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hvn]

/-- Canonical onto anchor for the four two-lag support representatives. -/
def twoLagAnchor (T : Finset (Fin 4)) : Fin 5 :=
  if T = {0,1} then 1 else if T = {1,2} then 2 else 0

/-- Master obstruction for all four two-lag supports, using the actual Method E2 matrices.
The pullback hypothesis is (12) for every nonzero member's lowest homogeneous form;
`hind` is the coordinate statement of linear independence of the two generators. -/
theorem twoLag_canonical_allUsable_false [CharZero K]
    (T : Finset (Fin 4)) (hT : T = {0,1} ∨ T = {0,2} ∨ T = {0,3} ∨ T = {1,2})
    (g : Fin 4 → K) (hgnz : ∀ p ∈ T, g p ≠ 0) (hgz : ∀ p ∉ T, g p = 0)
    (c : Fin 4 → K) (a : Fin 6 → K) (A B : MvPolynomial (Fin 15) K)
    (hind : ∀ s t : K, C s * A + C t * B = 0 → s = 0 ∧ t = 0)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1)
    (h0 : A.coeff 0 = 0 ∧ B.coeff 0 = 0)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0)
    (hp : ∀ s t d, Lowest (C s * A + C t * B) d → ∀ i x,
      eval (tauPrimal c a g i x) (homogeneousComponent d (C s * A + C t * B)) =
        e i * eval (tauPrimal c a g (twoLagAnchor T) x)
          (homogeneousComponent d (C s * A + C t * B))) : False := by
  rcases hT with rfl | rfl | rfl | rfl
  · have hz2 := hgz 2 (by decide)
    have hz3 := hgz 3 (by decide)
    have hg : g = fun p ↦ if p.val = 0 then g 0
        else if p.val = 0+1 then g 1 else 0 := by
      ext p
      fin_cases p <;> simp [hz2, hz3]
    apply consec_tau_pencil_false c a (g 0) (g 1) (hgnz 0 (by decide))
      (hgnz 1 (by decide)) ⟨0, by decide⟩ A B hind hA hB h0 e he
    rw [← hg]
    simpa only [show twoLagAnchor {0,1} = 1 from by decide,
      show (⟨0+1, by decide⟩ : Fin 5) = 1 from by decide] using hp
  · have hz1 := hgz 1 (by decide)
    have hz3 := hgz 3 (by decide)
    have hg : g = fun p ↦ if p = 0 then g 0 else if p = 2 then g 2 else 0 := by
      ext p
      fin_cases p <;> simp [hz1, hz3]
    apply nonconsec_tau_pencil_false c a (g 0) (g 2) (hgnz 0 (by decide))
      2 (Or.inl rfl) A B hind hA hB h0 e he
    rw [← hg]
    simpa only [show twoLagAnchor {0,2} = 0 from by decide] using hp
  · have hz1 := hgz 1 (by decide)
    have hz2 := hgz 2 (by decide)
    have hg : g = fun p ↦ if p = 0 then g 0 else if p = 3 then g 3 else 0 := by
      ext p
      fin_cases p <;> simp [hz1, hz2]
    apply nonconsec_tau_pencil_false c a (g 0) (g 3) (hgnz 0 (by decide))
      3 (Or.inr rfl) A B hind hA hB h0 e he
    rw [← hg]
    simpa only [show twoLagAnchor {0,3} = 0 from by decide] using hp
  · have hz0 := hgz 0 (by decide)
    have hz3 := hgz 3 (by decide)
    have hg : g = fun p ↦ if p.val = 1 then g 1
        else if p.val = 1+1 then g 2 else 0 := by
      ext p
      fin_cases p <;> simp [hz0, hz3]
    apply consec_tau_pencil_false c a (g 1) (g 2) (hgnz 1 (by decide))
      (hgnz 2 (by decide)) ⟨1, by decide⟩ A B hind hA hB h0 e he
    rw [← hg]
    simpa only [show twoLagAnchor {1,2} = 2 from by decide,
      show (⟨1+1, by decide⟩ : Fin 5) = 2 from by decide] using hp

/-- The four-support obstruction with any reference face in (12).
Nonzero common multipliers permit rebasing to the canonical onto anchor. -/
theorem twoLag_allUsable_false [CharZero K]
    (T : Finset (Fin 4)) (hT : T = {0,1} ∨ T = {0,2} ∨ T = {0,3} ∨ T = {1,2})
    (g : Fin 4 → K) (hgnz : ∀ p ∈ T, g p ≠ 0) (hgz : ∀ p ∉ T, g p = 0)
    (c : Fin 4 → K) (a : Fin 6 → K) (A B : MvPolynomial (Fin 15) K)
    (hind : ∀ s t : K, C s * A + C t * B = 0 → s = 0 ∧ t = 0)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1)
    (h0 : A.coeff 0 = 0 ∧ B.coeff 0 = 0)
    (e : Fin 5 → K) (he : ∀ i, e i ≠ 0) (h : Fin 5)
    (hp : ∀ s t d, Lowest (C s * A + C t * B) d → ∀ i x,
      eval (tauPrimal c a g i x) (homogeneousComponent d (C s * A + C t * B)) =
        e i * eval (tauPrimal c a g h x)
          (homogeneousComponent d (C s * A + C t * B))) : False := by
  apply twoLag_canonical_allUsable_false T hT g hgnz hgz c a A B hind hA hB h0
    (fun i ↦ e i / e (twoLagAnchor T)) (fun i ↦ div_ne_zero (he i) (he _))
  intro s t d hl i x
  rw [hp s t d hl i x, hp s t d hl (twoLagAnchor T) x,
    ← mul_assoc, div_mul_cancel₀ _ (he _)]

-- Kernel-dependency audits for the public bridges and master obstruction.
#print axioms covectorSpan_pullback_eq
#print axioms joint_covectorSpan_pullback_eq
#print axioms tauDual_no_lost_dimensions
#print axioms twoLag_allUsable_false

end IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagMaster

end
