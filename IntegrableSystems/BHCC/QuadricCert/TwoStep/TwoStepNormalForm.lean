module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.QuadricCert.Defs

/-!
# Ordinary first-jet normal form for two-step split quadratic layers

Formalizes §§2–3 of `docs/conjectures/o1-two-step-split-exclusion.md` over any infinite field `K`:

Given a multiaffine quadric `P` satisfying `Consistent5 (polyFn P)` and
`IsTwoStepLayerForm P a b c`:
1. The Hamming-layer realization identity `a * ∑_{|v|=2} H_{v, 15} = 1` holds.
2. Either `P` admits a regular proportional-gradient layered pair (`HasRegularPropGradPair P`),
   or there exist one of the six ordered two-zero masks `m : TwoStepMask` and nonzero
   `p, q, k : K` with `p * q = a`, `p + q = c`, such that for every `t : K` with `t ≠ 0`,
   there is a layered background `u : ℕ → K` solving `P = 0` on both windows with exact
   actual gradients `C_v + k * t * V_v` (lower) and `t * C_v` (upper).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.TwoStep

open Cube MvPolynomial Function IntegrableSystems.BHCC.Quadric

/-! ## 1. The six ordered two-zero masks -/

/-- The six ordered two-zero direction masks `3, 5, 6, 9, 10, 12` on `Fin 4`. -/
inductive TwoStepMask where
  | m03
  | m05
  | m06
  | m09
  | m10
  | m12
  deriving DecidableEq, Repr

namespace TwoStepMask

/-- Smaller zero direction `i` (`i < j`). -/
def zero0 : TwoStepMask → Fin 4
  | .m03 => 0
  | .m05 => 0
  | .m06 => 1
  | .m09 => 0
  | .m10 => 1
  | .m12 => 2

/-- Larger zero direction `j` (`i < j`). -/
def zero1 : TwoStepMask → Fin 4
  | .m03 => 1
  | .m05 => 2
  | .m06 => 2
  | .m09 => 3
  | .m10 => 3
  | .m12 => 3

/-- Smaller active direction `a0 < a1`. -/
def act0 : TwoStepMask → Fin 4
  | .m03 => 2
  | .m05 => 1
  | .m06 => 0
  | .m09 => 1
  | .m10 => 0
  | .m12 => 0

/-- Larger active direction `a0 < a1`. -/
def act1 : TwoStepMask → Fin 4
  | .m03 => 3
  | .m05 => 3
  | .m06 => 3
  | .m09 => 2
  | .m10 => 2
  | .m12 => 1

/-- Bit-index of singleton `{zero0 m}`. -/
def transBit0 : TwoStepMask → Fin 16
  | .m03 => 1
  | .m05 => 1
  | .m06 => 2
  | .m09 => 1
  | .m10 => 2
  | .m12 => 4

/-- Bit-index of singleton `{zero1 m}`. -/
def transBit1 : TwoStepMask → Fin 16
  | .m03 => 2
  | .m05 => 4
  | .m06 => 4
  | .m09 => 8
  | .m10 => 8
  | .m12 => 8

/-- Segre parameter vector `r : Fin 4 → K` with `p, q` on the active directions and `0` on the zero directions. -/
def segreParams {K : Type*} [Zero K] (m : TwoStepMask) (p q : K) (i : Fin 4) : K :=
  if i = m.act0 then p else if i = m.act1 then q else 0

/-- Opposite singleton transient vector `V = e_{{i}} - e_{{j}}`. -/
def transVec {K : Type*} [Ring K] (m : TwoStepMask) (v : Fin 16) : K :=
  if v = m.transBit0 then 1 else if v = m.transBit1 then -1 else 0

theorem transBit0_ne_transBit1 (m : TwoStepMask) : m.transBit0 ≠ m.transBit1 := by
  cases m <;> decide

theorem transBit0_ne_top (m : TwoStepMask) : m.transBit0 ≠ 15 := by
  cases m <;> decide

theorem transBit1_ne_top (m : TwoStepMask) : m.transBit1 ≠ 15 := by
  cases m <;> decide

@[simp] theorem transVec_top {K : Type*} [Ring K] (m : TwoStepMask) :
    m.transVec (15 : Fin 16) = (0 : K) := by
  simp [transVec, m.transBit0_ne_top.symm, m.transBit1_ne_top.symm]

theorem vtx_transBit0_eq (m : TwoStepMask) (i : Fin 4) :
    vtx m.transBit0 i = decide (i = m.zero0) := by
  cases m <;> fin_cases i <;> decide

theorem vtx_transBit1_eq (m : TwoStepMask) (i : Fin 4) :
    vtx m.transBit1 i = decide (i = m.zero1) := by
  cases m <;> fin_cases i <;> decide

theorem act0_ne_act1 (m : TwoStepMask) : m.act0 ≠ m.act1 := by
  cases m <;> decide

theorem zero0_ne_act0 (m : TwoStepMask) : m.zero0 ≠ m.act0 := by
  cases m <;> decide

theorem zero0_ne_act1 (m : TwoStepMask) : m.zero0 ≠ m.act1 := by
  cases m <;> decide

theorem zero1_ne_act0 (m : TwoStepMask) : m.zero1 ≠ m.act0 := by
  cases m <;> decide

theorem zero1_ne_act1 (m : TwoStepMask) : m.zero1 ≠ m.act1 := by
  cases m <;> decide

end TwoStepMask

/-! ## 2. Realization identity `a * (H 53 + H 74 + H 83 + H 104 + H 109 + H 116) = 1` -/

section RealizationIdentity

variable {K : Type*} [Field K]

/-- Layer chain rule: `∂_i (layerPoly P) = ∑_{weight v = i} rename weightFin5 (∂_v P)`. -/
theorem pderiv_layerPoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    pderiv i (layerPoly P) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
        rename weightFin5 (pderiv v P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [layerPoly]
  | add p q hp hq =>
    simp only [layerPoly, map_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p w ih =>
    simp only [layerPoly, map_mul, rename_X, pderiv_mul, pderiv_X] at ih ⊢
    rw [ih]
    have hsum1 :
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
          rename weightFin5 (pderiv v p * X w + p * Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) v 1 w) =
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
          rename weightFin5 (pderiv v p)) * X (weightFin5 w) +
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i),
          rename weightFin5 p *
            rename weightFin5 (Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) v 1 w) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [map_add, map_mul]
    rw [hsum1]
    congr 1
    by_cases hw : weightFin5 w = i
    · rw [hw, Pi.single_eq_same, mul_one]
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Pi.single_eq_of_ne (Ne.symm hvw)]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hnot
    · rw [Pi.single_eq_of_ne hw, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have hvw : v ≠ w := by
        intro hEq; subst hEq
        exact hw (Finset.mem_filter.mp hv).2
      simp [Pi.single_eq_of_ne (Ne.symm hvw)]

/-- The six weight-2/top pair indices in `Fin 120`: `(3,15), (5,15), (6,15), (9,15), (10,15), (12,15)`. -/
def layerW2List : List (Fin 120) := [53, 74, 83, 104, 109, 116]

private theorem pairOf_layerW2 :
    pairOf 53 = (3, 15) ∧ pairOf 74 = (5, 15) ∧ pairOf 83 = (6, 15) ∧
    pairOf 104 = (9, 15) ∧ pairOf 109 = (10, 15) ∧ pairOf 116 = (12, 15) := by
  decide +kernel

private theorem filter_weightFin5_eq_two :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
      {vtx 3, vtx 5, vtx 6, vtx 9, vtx 10, vtx 12} := by
  decide

private theorem filter_weightFin5_eq_four :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
  decide

/-- The Hessian of `P` indexed by `Fin 120`. -/
noncomputable def quadHessian (P : MvPolynomial (Vertex 4) K) (k : Fin 120) : K :=
  quadCoeff P (vtx (pairOf k).1) (vtx (pairOf k).2)

/-- **Layer-Hessian realization identity**: `IsTwoStepLayerForm P a b c` forces
`a * (H 53 + H 74 + H 83 + H 104 + H 109 + H 116) = 1`. -/
theorem twoStep_realization_identity {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (h : IsQuadric P) (htwo : IsTwoStepLayerForm P a b c) :
    a * (quadHessian P 53 + quadHessian P 74 + quadHessian P 83 +
         quadHessian P 104 + quadHessian P 109 + quadHessian P 116) = 1 := by
  obtain ⟨ha, hF⟩ := htwo
  have hpd4 : pderiv (4 : Fin 5) (layerPoly P) = rename weightFin5 (pderiv top4V P) := by
    rw [pderiv_layerPoly, filter_weightFin5_eq_four, Finset.sum_singleton]
  have hpd24_lhs : pderiv (2 : Fin 5) (pderiv (4 : Fin 5) (layerPoly P)) =
      C (quadHessian P 53 + quadHessian P 74 + quadHessian P 83 +
         quadHessian P 104 + quadHessian P 109 + quadHessian P 116) := by
    rw [hpd4, pderiv_eq_of_isQuadric h top4V]
    simp only [map_add, rename_C, map_sum, map_mul, rename_X, pderiv_C, zero_add,
      pderiv_C_mul, pderiv_X]
    have hfilt :
        ∑ w : Vertex 4, C (quadCoeff P top4V w) *
            (Pi.single (M := fun _ : Fin 5 ↦ MvPolynomial (Fin 5) K) 2 1 (weightFin5 w)) =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2),
          C (quadCoeff P top4V w) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Vertex 4 ↦ weightFin5 w = 2)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ ¬ weightFin5 w = 2),
          C (quadCoeff P top4V w) *
            (Pi.single (M := fun _ : Fin 5 ↦ MvPolynomial (Fin 5) K) 2 1 (weightFin5 w)) = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        have hne : weightFin5 w ≠ 2 := (Finset.mem_filter.mp hw).2
        simp [Pi.single_eq_of_ne hne]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have heq : weightFin5 w = 2 := (Finset.mem_filter.mp hw).2
      rw [heq, Pi.single_eq_same, mul_one]
    rw [hfilt, filter_weightFin5_eq_two]
    have hdisj : vtx 3 ≠ vtx 5 ∧ vtx 3 ≠ vtx 6 ∧ vtx 3 ≠ vtx 9 ∧ vtx 3 ≠ vtx 10 ∧ vtx 3 ≠ vtx 12 ∧
        vtx 5 ≠ vtx 6 ∧ vtx 5 ≠ vtx 9 ∧ vtx 5 ≠ vtx 10 ∧ vtx 5 ≠ vtx 12 ∧
        vtx 6 ≠ vtx 9 ∧ vtx 6 ≠ vtx 10 ∧ vtx 6 ≠ vtx 12 ∧
        vtx 9 ≠ vtx 10 ∧ vtx 9 ≠ vtx 12 ∧ vtx 10 ≠ vtx 12 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hdisj,
      or_self, not_false_eq_true, Finset.sum_singleton, ← map_add]
    congr 1
    obtain ⟨p53, p74, p83, p104, p109, p116⟩ := pairOf_layerW2
    simp only [quadHessian, p53, p74, p83, p104, p109, p116, vtx_top, quadCoeff_symm P top4V]
    ring
  have hpd24_rhs : pderiv (2 : Fin 5) (pderiv (4 : Fin 5) (layerPoly P)) = C a⁻¹ := by
    rw [hF]
    simp [pderiv_X]
  have hC := hpd24_lhs.symm.trans hpd24_rhs
  have hsum : quadHessian P 53 + quadHessian P 74 + quadHessian P 83 +
      quadHessian P 104 + quadHessian P 109 + quadHessian P 116 = a⁻¹ :=
    C_injective _ _ hC
  rw [hsum, mul_inv_cancel₀ ha]

end RealizationIdentity

/-! ## 3. Polynomial two-step setup, mixed first-jet, and first-image proportionality -/

section OrdinaryReduction

variable {K : Type*} [Field K]

private noncomputable def tsU5 (a b c : K) : MvPolynomial (Fin 5) K :=
  X 0 + C (c * a⁻¹) * X 1 + C a⁻¹ * X 2 + C (b * a⁻¹)

private noncomputable def tsD5 (a b c : K) : MvPolynomial (Fin 5) K :=
  X 4 + C a * X 2 + C c * X 3 + C b

private theorem layerPoly_eq_tsU5_mul_tsD5 {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) :
    layerPoly P = tsU5 a b c * tsD5 a b c := by
  obtain ⟨ha, hF⟩ := htwo
  rw [hF, tsU5, tsD5]
  have hinv : C a⁻¹ * C a = (1 : MvPolynomial (Fin 5) K) := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  simp only [map_mul]
  calc
    (C a⁻¹ * (C a * X 0 + C c * X 1 + X 2 + C b) * (C a * X 2 + C c * X 3 + X 4 + C b) :
        MvPolynomial (Fin 5) K)
      = (C a⁻¹ * C a * X 0 + C c * C a⁻¹ * X 1 + C a⁻¹ * X 2 + C b * C a⁻¹) *
          (X 4 + C a * X 2 + C c * X 3 + C b) := by ring
    _ = (X 0 + C c * C a⁻¹ * X 1 + C a⁻¹ * X 2 + C b * C a⁻¹) *
          (X 4 + C a * X 2 + C c * X 3 + C b) := by rw [hinv, one_mul]

private noncomputable def tsX4 (a b c : K) : MvPolynomial (Fin 4) K :=
  -(C b + C a * X 2 + C c * X 3)

private noncomputable def tsShift (a b c : K) :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval ![X 1, X 2, X 3, tsX4 a b c]

private noncomputable def tsX5 (a b c : K) : MvPolynomial (Fin 4) K :=
  tsShift a b c (tsX4 a b c)

private noncomputable def tsA0 (a b c : K) : MvPolynomial (Fin 4) K :=
  X 0 + C (c * a⁻¹) * X 1 + C a⁻¹ * X 2 + C (b * a⁻¹)

private noncomputable def tsA1 (a b c : K) : MvPolynomial (Fin 4) K :=
  X 1 + C (c * a⁻¹) * X 2 + C a⁻¹ * X 3 + C (b * a⁻¹)

private noncomputable def tsProfX (a b c : K) : Fin 5 → MvPolynomial (Fin 4) K :=
  ![X 0, X 1, X 2, X 3, tsX4 a b c]

private noncomputable def tsProfY (a b c : K) : Fin 5 → MvPolynomial (Fin 4) K :=
  ![X 1, X 2, X 3, tsX4 a b c, tsX5 a b c]

private noncomputable def tsGradX (P : MvPolynomial (Vertex 4) K) (a b c : K)
    (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval (fun w ↦ tsProfX a b c (weightFin5 w)) (pderiv v P)

private noncomputable def tsGradY (P : MvPolynomial (Vertex 4) K) (a b c : K)
    (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  aeval (fun w ↦ tsProfY a b c (weightFin5 w)) (pderiv v P)

private theorem tsShift_profX (a b c : K) (i : Fin 5) :
    tsShift a b c (tsProfX a b c i) = tsProfY a b c i := by
  fin_cases i <;> simp [tsShift, tsProfX, tsProfY, tsX5]

private theorem tsShift_gradX (P : MvPolynomial (Vertex 4) K) (a b c : K) (v : Vertex 4) :
    tsShift a b c (tsGradX P a b c v) = tsGradY P a b c v := by
  unfold tsGradX tsGradY
  rw [← AlgHom.comp_apply]
  have hcomp : (tsShift a b c).comp (aeval (fun w ↦ tsProfX a b c (weightFin5 w))) =
      aeval (fun w ↦ tsProfY a b c (weightFin5 w)) := by
    apply algHom_ext; intro w; simp [tsShift_profX]
  rw [hcomp]

private theorem tsShift_C (a b c x : K) : tsShift a b c (C x) = C x := by
  simp [tsShift]

private theorem tsShift_A0 (a b c : K) : tsShift a b c (tsA0 a b c) = tsA1 a b c := by
  simp [tsShift, tsA0, tsA1]

private theorem tsA0_ne_zero (a b c : K) : tsA0 a b c ≠ 0 := by
  intro h0
  have hpd := congrArg (pderiv (0 : Fin 4)) h0
  simp [tsA0, pderiv_X] at hpd

private theorem tsA1_ne_zero (a b c : K) : tsA1 a b c ≠ 0 := by
  intro h0
  have hpd := congrArg (pderiv (1 : Fin 4)) h0
  simp [tsA1, pderiv_X] at hpd

private theorem eval_tsGradX (P : MvPolynomial (Vertex 4) K) (a b c : K) (v : Vertex 4)
    (x : Fin 4 → K) :
    eval x (tsGradX P a b c v) =
      eval (fun w ↦ eval x (tsProfX a b c (weightFin5 w))) (pderiv v P) := by
  unfold tsGradX
  change (aeval x) (aeval (fun w ↦ tsProfX a b c (weightFin5 w)) (pderiv v P)) =
    (aeval (fun w ↦ eval x (tsProfX a b c (weightFin5 w)))) (pderiv v P)
  rw [← AlgHom.comp_apply]
  congr 1; apply algHom_ext; intro w; simp

private theorem eval_tsGradY (P : MvPolynomial (Vertex 4) K) (a b c : K) (v : Vertex 4)
    (x : Fin 4 → K) :
    eval x (tsGradY P a b c v) =
      eval (fun w ↦ eval x (tsProfY a b c (weightFin5 w))) (pderiv v P) := by
  unfold tsGradY
  change (aeval x) (aeval (fun w ↦ tsProfY a b c (weightFin5 w)) (pderiv v P)) =
    (aeval (fun w ↦ eval x (tsProfY a b c (weightFin5 w)))) (pderiv v P)
  rw [← AlgHom.comp_apply]
  congr 1; apply algHom_ext; intro w; simp

private theorem aeval_profX_D5 (a b c : K) : aeval (tsProfX a b c) (tsD5 a b c) = 0 := by
  simp [tsProfX, tsD5, tsX4]; ring

private theorem aeval_profX_U5 (a b c : K) : aeval (tsProfX a b c) (tsU5 a b c) = tsA0 a b c := by
  simp [tsProfX, tsU5, tsA0]

private theorem aeval_profY_D5 (a b c : K) : aeval (tsProfY a b c) (tsD5 a b c) = 0 := by
  have hcomp : (tsShift a b c).comp (aeval (tsProfX a b c)) = aeval (tsProfY a b c) := by
    apply algHom_ext; intro i; simp [tsShift_profX]
  rw [← hcomp, AlgHom.comp_apply, aeval_profX_D5, map_zero]

private theorem aeval_profY_U5 (a b c : K) : aeval (tsProfY a b c) (tsU5 a b c) = tsA1 a b c := by
  have hcomp : (tsShift a b c).comp (aeval (tsProfX a b c)) = aeval (tsProfY a b c) := by
    apply algHom_ext; intro i; simp [tsShift_profX]
  rw [← hcomp, AlgHom.comp_apply, aeval_profX_U5, tsShift_A0]

private theorem eval_profX_P {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) (x : Fin 4 → K) :
    eval (fun w ↦ eval x (tsProfX a b c (weightFin5 w))) P = 0 := by
  rw [← eval_layerPoly (x := fun i ↦ eval x (tsProfX a b c i))]
  have h1 : eval (fun i ↦ eval x (tsProfX a b c i)) (layerPoly P) =
      eval x (aeval (tsProfX a b c) (layerPoly P)) := by
    change (aeval (fun i ↦ eval x (tsProfX a b c i))) (layerPoly P) =
      ((aeval x).comp (aeval (tsProfX a b c))) (layerPoly P)
    congr 1; apply algHom_ext; intro i; simp
  rw [h1, layerPoly_eq_tsU5_mul_tsD5 htwo, map_mul, aeval_profX_D5, mul_zero, map_zero]

private theorem eval_profY_P {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) (x : Fin 4 → K) :
    eval (fun w ↦ eval x (tsProfY a b c (weightFin5 w))) P = 0 := by
  rw [← eval_layerPoly (x := fun i ↦ eval x (tsProfY a b c i))]
  have h1 : eval (fun i ↦ eval x (tsProfY a b c i)) (layerPoly P) =
      eval x (aeval (tsProfY a b c) (layerPoly P)) := by
    change (aeval (fun i ↦ eval x (tsProfY a b c i))) (layerPoly P) =
      ((aeval x).comp (aeval (tsProfY a b c))) (layerPoly P)
    congr 1; apply algHom_ext; intro i; simp
  rw [h1, layerPoly_eq_tsU5_mul_tsD5 htwo, map_mul, aeval_profY_D5, mul_zero, map_zero]

private theorem tsGradX_top4V {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) :
    tsGradX P a b c top4V = tsA0 a b c := by
  have hpd4 : pderiv (4 : Fin 5) (layerPoly P) = rename weightFin5 (pderiv top4V P) := by
    rw [pderiv_layerPoly, filter_weightFin5_eq_four, Finset.sum_singleton]
  have hpd4' : pderiv (4 : Fin 5) (layerPoly P) = tsU5 a b c := by
    rw [layerPoly_eq_tsU5_mul_tsD5 htwo]
    simp [tsU5, tsD5, pderiv_X]
  have hEq := congrArg (aeval (tsProfX a b c)) (hpd4.symm.trans hpd4')
  rw [aeval_profX_U5] at hEq
  have hlhs : aeval (tsProfX a b c) (rename weightFin5 (pderiv top4V P)) =
      tsGradX P a b c top4V := by
    unfold tsGradX
    change ((aeval (tsProfX a b c)).comp (rename weightFin5)) (pderiv top4V P) = _
    congr 1; apply algHom_ext; intro w; simp
  rwa [hlhs] at hEq

private theorem tsGradY_top4V {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) :
    tsGradY P a b c top4V = tsA1 a b c := by
  rw [← tsShift_gradX, tsGradX_top4V htwo, tsShift_A0]

private theorem tsLayerChainX {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) (i : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), tsGradX P a b c v =
      tsA0 a b c * aeval (tsProfX a b c) (pderiv i (tsD5 a b c)) := by
  have hpd := pderiv_layerPoly P i
  rw [layerPoly_eq_tsU5_mul_tsD5 htwo, pderiv_mul] at hpd
  have hEq := congrArg (aeval (tsProfX a b c)) hpd.symm
  rw [map_sum, map_add, map_mul, map_mul, aeval_profX_D5, aeval_profX_U5, mul_zero, zero_add] at hEq
  rw [← hEq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold tsGradX
  change _ = ((aeval (tsProfX a b c)).comp (rename weightFin5)) (pderiv v P)
  congr 1; apply algHom_ext; intro w; simp

private theorem tsLayerChainY {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (htwo : IsTwoStepLayerForm P a b c) (i : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), tsGradY P a b c v =
      tsA1 a b c * aeval (tsProfY a b c) (pderiv i (tsD5 a b c)) := by
  have hpd := pderiv_layerPoly P i
  rw [layerPoly_eq_tsU5_mul_tsD5 htwo, pderiv_mul] at hpd
  have hEq := congrArg (aeval (tsProfY a b c)) hpd.symm
  rw [map_sum, map_add, map_mul, map_mul, aeval_profY_D5, aeval_profY_U5, mul_zero, zero_add] at hEq
  rw [← hEq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold tsGradY
  change _ = ((aeval (tsProfY a b c)).comp (rename weightFin5)) (pderiv v P)
  congr 1; apply algHom_ext; intro w; simp

private theorem pderiv_tsD5 (a b c : K) (i : Fin 5) :
    pderiv i (tsD5 a b c) =
      match i with | 0 => 0 | 1 => 0 | 2 => C a | 3 => C c | 4 => 1 := by
  fin_cases i <;> simp [tsD5, pderiv_X]

/-- Independence of `X 0` for `tsGradY`. -/
private noncomputable def tsProfY3 (a b c : K) : Fin 5 → MvPolynomial (Fin 3) K :=
  ![X 0, X 1, X 2, -(C b + C a * X 1 + C c * X 2),
    -(C b + C a * X 2 + C c * -(C b + C a * X 1 + C c * X 2))]

private theorem rename_succ_tsProfY3 (a b c : K) (i : Fin 5) :
    rename Fin.succ (tsProfY3 a b c i) = tsProfY a b c i := by
  fin_cases i <;> simp [tsProfY3, tsProfY, tsX5, tsX4, tsShift]

private theorem tsGradY_eq_rename_succ (P : MvPolynomial (Vertex 4) K) (a b c : K) (v : Vertex 4) :
    ∃ q : MvPolynomial (Fin 3) K, tsGradY P a b c v = rename Fin.succ q := by
  refine ⟨aeval (fun w ↦ tsProfY3 a b c (weightFin5 w)) (pderiv v P), ?_⟩
  unfold tsGradY
  symm
  change ((rename Fin.succ).comp (aeval (fun w ↦ tsProfY3 a b c (weightFin5 w)))) (pderiv v P) = _
  congr 1; apply algHom_ext; intro w; simp [rename_succ_tsProfY3]

private theorem tsGradX_decomp_X0 {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (a b c : K) (S : Vertex 4) :
    ∃ rest : MvPolynomial (Fin 3) K,
      tsGradX P a b c S = C (quadCoeff P S bot4V) * X 0 + rename Fin.succ rest := by
  classical
  have hpd := pderiv_eq_of_isQuadric h S
  have hprof : ∀ w : Vertex 4, w ≠ bot4V →
      ∃ q : MvPolynomial (Fin 3) K, tsProfX a b c (weightFin5 w) = rename Fin.succ q := by
    intro w hw
    have hne0 : weightFin5 w ≠ 0 := fun h0 ↦ hw ((weightFin5_eq_zero_iff w).mp h0)
    generalize weightFin5 w = k at hne0
    fin_cases k
    · exact absurd rfl hne0
    · exact ⟨X 0, by simp [tsProfX]⟩
    · exact ⟨X 1, by simp [tsProfX]⟩
    · exact ⟨X 2, by simp [tsProfX]⟩
    · exact ⟨-(C b + C a * X 1 + C c * X 2), by simp [tsProfX, tsX4]⟩
  have hterm : ∀ w ∈ (Finset.univ.erase bot4V : Finset (Vertex 4)),
      ∃ q : MvPolynomial (Fin 3) K,
        C (quadCoeff P S w) * tsProfX a b c (weightFin5 w) = rename Fin.succ q := by
    intro w hw
    obtain ⟨q, hq⟩ := hprof w (Finset.ne_of_mem_erase hw)
    exact ⟨C (quadCoeff P S w) * q, by simp [hq]⟩
  choose qf hqf using hterm
  refine ⟨C (linCoeff P S) + ∑ w ∈ (Finset.univ.erase bot4V).attach, qf w.1 w.2, ?_⟩
  unfold tsGradX
  rw [hpd, map_add, aeval_C, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
  simp only [map_mul, aeval_C, aeval_X, weightFin5_bot4V, map_add, rename_C, map_sum, algebraMap_eq]
  have hbot0 : tsProfX a b c 0 = X 0 := rfl
  rw [hbot0]
  have hsum :
      ∑ w ∈ Finset.univ.erase bot4V, C (quadCoeff P S w) * tsProfX a b c (weightFin5 w) =
        ∑ w ∈ (Finset.univ.erase bot4V).attach, rename Fin.succ (qf w.1 w.2) := by
    rw [← Finset.sum_attach (Finset.univ.erase bot4V)]
    refine Finset.sum_congr rfl fun w _ ↦ hqf w.1 w.2
  rw [hsum]; ring

private theorem pderiv_zero_rename_succ (q : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 4) (rename Fin.succ q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp [map_mul, rename_X, ih, pderiv_X]

private theorem linear_X0_cancel {u0 g r rest : MvPolynomial (Fin 3) K} {d : K}
    (hr : rename Fin.succ r ≠ 0)
    (heq : (X 0 + rename Fin.succ u0) * rename Fin.succ g =
      rename Fin.succ r * (C d * X 0 + rename Fin.succ rest)) :
    rename Fin.succ g = C d * rename Fin.succ r ∧
      C d * X 0 + rename Fin.succ rest = C d * (X 0 + rename Fin.succ u0) := by
  have hpd := congrArg (pderiv (0 : Fin 4)) heq
  simp only [pderiv_mul, map_add, pderiv_X_self, pderiv_zero_rename_succ, pderiv_C, add_zero,
    one_mul, mul_zero, zero_mul, zero_add, mul_one] at hpd
  have hg : rename Fin.succ g = C d * rename Fin.succ r := by rw [hpd, mul_comm]
  refine ⟨hg, ?_⟩
  rw [hg] at heq
  have hdiff : rename Fin.succ r *
      (C d * X 0 + rename Fin.succ rest - C d * (X 0 + rename Fin.succ u0)) = 0 := by
    linear_combination -heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hr)

private theorem eq_zero_of_eval_eq_zero_on_ne_zero [Infinite K] {σ : Type*}
    {p q : MvPolynomial σ K} (hq : q ≠ 0)
    (h : ∀ x : σ → K, eval x q ≠ 0 → eval x p = 0) : p = 0 := by
  have hpq : p * q = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul, map_zero]
    by_cases hqx : eval x q = 0
    · rw [hqx, mul_zero]
    · rw [h x hqx, zero_mul]
  exact (mul_eq_zero.mp hpq).resolve_right hq

private theorem jetPrefix_one_eq_C {σ : Type*} (y : σ → PowerSeries K) (w : σ) :
    PolynomialJetTower.jetPrefix 1 y w = PowerSeries.C (PowerSeries.constantCoeff (y w)) := by
  ext k; rw [PolynomialJetTower.coeff_prefix]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k => simp

private theorem eval₂_C_comp_C {σ : Type*} (P : MvPolynomial σ K) (c : σ → K) :
    eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (c w)) P = PowerSeries.C (eval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih => simp [ih]

theorem faceJetForcing_one_eq_zero (P : MvPolynomial (Vertex 4) K)
    (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) :
    faceJetForcing P 1 x i b = 0 := by
  unfold faceJetForcing
  have hpref : PolynomialJetTower.jetPrefix 1 (fun v ↦ x (Fin.insertNth i b v)) =
      fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (x (Fin.insertNth i b v))) :=
    funext fun v ↦ jetPrefix_one_eq_C _ v
  rw [hpref, eval₂_C_comp_C, PowerSeries.coeff_C]
  simp

theorem slope4_eq_eval_pderiv_top4V {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (f : Vertex 4 → K) :
    slope4 (polyFn P) f = eval f (pderiv top4V P) := by
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (h.1 top4V) f 1
  linear_combination h1

/-- Combinatorial face lemmas for mixed first-jet extraction. -/
private theorem weight_insertNth_castSucc_lt (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    weight (Fin.insertNth n.castSucc true v : Vertex 5) < 4 := by revert n v; decide

private theorem insertNth_succ_false_eq (n : Fin 4) (v w : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth n.succ false w : Vertex 5) = Fin.insertNth n.castSucc true v ↔
      w = update v n true := by revert n v w; decide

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
    update v n true ≠ top4V := by revert n v; decide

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
    v ≠ lagW3 n := by revert n v; decide

private theorem eq_lagW3_of_not_le_two (n : Fin 4) (v : Vertex 4)
    (hvn : v n = false) (hv : ¬ weight v ≤ 2) :
    v = lagW3 n ∧ update v n true = top4V := by revert n v; decide

private theorem top4V_ne_lagW3 (n : Fin 4) : top4V ≠ lagW3 n := by revert n; decide

private theorem weight_top4V : weight top4V = 4 := by decide

/-- Uncancelled mixed first-jet identity on the two-step branch. -/
private theorem ts_mixed_first_jet [Infinite K] {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P)) (htwo : IsTwoStepLayerForm P a b c)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    tsA0 a b c * tsGradY P a b c v =
      tsGradY P a b c (lagW3 n) * tsGradX P a b c (update v n true) := by
  by_cases hv : weight v ≤ 2
  swap
  · obtain ⟨rfl, hupd⟩ := eq_lagW3_of_not_le_two n v hvn hv
    rw [hupd, tsGradX_top4V htwo, mul_comm]
  have hprod_ne : tsA0 a b c * tsA1 a b c ≠ 0 := mul_ne_zero (tsA0_ne_zero a b c) (tsA1_ne_zero a b c)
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
    | 4 => eval x (tsX4 a b c)
    | _ => eval x (tsX5 a b c)
  let bg : Vertex 5 → K := fun z ↦ u (weight z)
  have hbg_low (j : Fin 5) :
      (fun w ↦ bg (Fin.insertNth j false w)) = fun w ↦ eval x (tsProfX a b c (weightFin5 w)) := by
    funext w
    simp only [bg, Cube.CountingCompletion.weight_insertNth, Bool.false_eq_true, ite_false, zero_add]
    have hval : (weightFin5 w).val = weight w := rfl
    rw [← hval]
    generalize weightFin5 w = k
    fin_cases k <;> simp [u, tsProfX]
  have hbg_up (i : Fin 5) :
      (fun w ↦ bg (Fin.insertNth i true w)) = fun w ↦ eval x (tsProfY a b c (weightFin5 w)) := by
    funext w
    simp only [bg, Cube.CountingCompletion.weight_insertNth, ite_true]
    have hval : (weightFin5 w).val = weight w := rfl
    rw [← hval]
    generalize weightFin5 w = k
    fin_cases k <;> simp [u, tsProfY]
  have hl_eq : slope4 (polyFn P) (LayeredBackground.lowerProfile u) = eval x (tsA0 a b c) := by
    have hupd : update (LayeredBackground.lowerProfile u) top4V (eval x (tsX4 a b c)) =
        fun w ↦ eval x (tsProfX a b c (weightFin5 w)) := by
      funext w
      by_cases hw : w = top4V
      · subst hw; simp [tsProfX]
      · rw [update_of_ne hw]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top w hw
        simp only [LayeredBackground.lowerProfile, hlt, ite_true]
        have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
        have hval : (weightFin5 w).val = weight w := rfl
        rw [← hval]
        generalize weightFin5 w = k at hne4 ⊢
        fin_cases k
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · exact absurd rfl hne4
    have hs : slope4 (polyFn P) (LayeredBackground.lowerProfile u) =
        slope4 (polyFn P) (update (LayeredBackground.lowerProfile u) top4V (eval x (tsX4 a b c))) := by
      simp [slope4]
    rw [hs, slope4_eq_eval_pderiv_top4V h, hupd, ← eval_tsGradX, tsGradX_top4V htwo]
  have hl : slope4 (polyFn P) (LayeredBackground.lowerProfile u) ≠ 0 := hl_eq ▸ hA0x
  have hsolve_low : solve4 (polyFn P) (LayeredBackground.lowerProfile u) = eval x (tsX4 a b c) := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn h.1) (LayeredBackground.lowerProfile u) hl]
    change eval (update (LayeredBackground.lowerProfile u) top4V (eval x (tsX4 a b c))) P = 0
    have hupd : update (LayeredBackground.lowerProfile u) top4V (eval x (tsX4 a b c)) =
        fun w ↦ eval x (tsProfX a b c (weightFin5 w)) := by
      funext w
      by_cases hw : w = top4V
      · subst hw; simp [tsProfX]
      · rw [update_of_ne hw]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top w hw
        simp only [LayeredBackground.lowerProfile, hlt, ite_true]
        have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
        have hval : (weightFin5 w).val = weight w := rfl
        rw [← hval]
        generalize weightFin5 w = k at hne4 ⊢
        fin_cases k
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · simp [u, tsProfX]
        · exact absurd rfl hne4
    rw [hupd]; exact eval_profX_P htwo x
  have hu_eq : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) = eval x (tsA1 a b c) := by
    have hupd : update (LayeredBackground.upperProfile (polyFn P) u) top4V (eval x (tsX5 a b c)) =
        fun w ↦ eval x (tsProfY a b c (weightFin5 w)) := by
      funext w
      by_cases hw : w = top4V
      · subst hw; simp [tsProfY]
      · rw [update_of_ne hw]
        have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
        have hval : (weightFin5 w).val = weight w := rfl
        simp only [LayeredBackground.upperProfile, hsolve_low, ← hval]
        generalize weightFin5 w = k at hne4 ⊢
        fin_cases k
        · simp [u, tsProfY]
        · simp [u, tsProfY]
        · simp [u, tsProfY]
        · simp [u, tsProfY]
        · exact absurd rfl hne4
    have hs : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
        slope4 (polyFn P) (update (LayeredBackground.upperProfile (polyFn P) u) top4V (eval x (tsX5 a b c))) := by
      simp [slope4]
    rw [hs, slope4_eq_eval_pderiv_top4V h, hupd, ← eval_tsGradY, tsGradY_top4V htwo]
  have hu : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) ≠ 0 := hu_eq ▸ hA1x
  have hhr : ForwardRegular4 (polyFn P) (fun z : InitialVertex 4 ↦ bg z.val) :=
    (LayeredBackground.forwardRegular4_initial_iff (polyFn P) u).mpr ⟨hl, hu⟩
  let M : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth n.castSucc true v, weight_insertNth_castSucc_lt n v hv⟩
  let aInit : Cube.InitialData 4 (PowerSeries K) :=
    fun w ↦ PowerSeries.C (bg w.val) + if w = M then PowerSeries.X else 0
  have haInit : ∀ w : Cube.InitialVertex 4, PowerSeries.constantCoeff (aInit w) = bg w.val := by
    intro w; by_cases hw : w = M <;> simp [aInit, hw]
  obtain ⟨x_ser, hx_init, _, hx_jet⟩ :=
    exists_jet_tower_at h.1 hc bg hhr
      (fun j ↦ by show eval _ P = 0; rw [hbg_low j]; exact eval_profX_P htwo x)
      (by show eval _ P = 0; rw [hbg_up 0]; exact eval_profY_P htwo x)
      aInit haInit
  let w_tan : Vertex 5 → K := fun z ↦ PowerSeries.coeff 1 (x_ser z)
  have hw_init (z : Vertex 5) (hz : weight z < 4) :
      w_tan z = if z = M.val then 1 else 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) (hx_init ⟨z, hz⟩)
    change w_tan z = PowerSeries.coeff 1 (aInit ⟨z, hz⟩) at h1
    rw [h1]
    by_cases hzm : z = M.val
    · simp [aInit, hzm, PowerSeries.coeff_X]
    · have hne : (⟨z, hz⟩ : Cube.InitialVertex 4) ≠ M := fun heq ↦ hzm (congrArg Subtype.val heq)
      simp [aInit, hne, hzm]
  have hjet_low (j : Fin 5) :
      ∑ w : Vertex 4, eval x (tsGradX P a b c w) * w_tan (Fin.insertNth j false w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one j false
    rw [faceJetForcing_one_eq_zero, zero_add] at h1
    simpa only [hbg_low j, eval_tsGradX] using h1
  have hjet_up (i : Fin 5) :
      ∑ w : Vertex 4, eval x (tsGradY P a b c w) * w_tan (Fin.insertNth i true w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one i true
    rw [faceJetForcing_one_eq_zero, zero_add] at h1
    simpa only [hbg_up i, eval_tsGradY] using h1
  have hw_low_castSucc : w_tan (Fin.insertNth n.castSucc false top4V) = 0 := by
    have h1 := hjet_low n.castSucc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), tsGradX_top4V htwo] at h1
    have hrest : ∑ w ∈ Finset.univ.erase top4V,
        eval x (tsGradX P a b c w) * w_tan (Fin.insertNth n.castSucc false w) = 0 := by
      apply Finset.sum_eq_zero; intro w hw
      have hlt := lower4_of_ne_top n.castSucc (Finset.ne_of_mem_erase hw)
      rw [hw_init _ hlt, ite_eq_right (insertNth_castSucc_false_ne n v w), mul_zero]
    rw [hrest, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA0x
  have hw_low_succ :
      eval x (tsA0 a b c) * w_tan (Fin.insertNth n.succ false top4V) +
        eval x (tsGradX P a b c (update v n true)) = 0 := by
    have h1 := hjet_low n.succ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), tsGradX_top4V htwo] at h1
    have hrest : ∑ w ∈ Finset.univ.erase top4V,
        eval x (tsGradX P a b c w) * w_tan (Fin.insertNth n.succ false w) =
      eval x (tsGradX P a b c (update v n true)) := by
      rw [Finset.sum_eq_single (update v n true)]
      · have hlt := lower4_of_ne_top n.succ (update_true_ne_top4V n v hv)
        rw [hw_init _ hlt, ite_eq_left ((insertNth_succ_false_eq n v (update v n true) hvn).mpr rfl),
          mul_one]
      · intro w hw hne
        have hlt := lower4_of_ne_top n.succ (Finset.ne_of_mem_erase hw)
        rw [hw_init _ hlt, ite_eq_right (mt (insertNth_succ_false_eq n v w hvn).mp hne), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨update_true_ne_top4V n v hv, Finset.mem_univ _⟩) hnot
    rw [hrest] at h1; exact h1
  have hdiff_sum :
      ∑ w : Vertex 4, eval x (tsGradY P a b c w) *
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
        intro hEq; rw [← hEq, weight_top4V] at hv; omega
      rw [h1, h2, sub_self, ite_eq_right hv_ne, ite_eq_right (top4V_ne_lagW3 n), add_zero]
    · by_cases hw_lag : w = lagW3 n
      · subst hw_lag
        have hne_v : lagW3 n ≠ v := (ne_lagW3_of_weight_le_two n v hv).symm
        rw [lagW3_castSucc_eq, lagW3_succ_eq, hw_low_castSucc, sub_zero,
          ite_eq_right hne_v, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hw_lag, add_zero]
        by_cases hw3 : weight w = 3
        · have hne_v : w ≠ v := fun hEq ↦ by subst hEq; omega
          rw [insertNth_eq_of_weight_three_ne_lagW3 n w hw3 hw_lag, sub_self, ite_eq_right hne_v]
        · have hw_le2 : weight w ≤ 2 := by
            have hlt4 := Cube.CountingCompletion.weight_lt_of_ne_top w hw_top; omega
          have hlt1 : weight (Fin.insertNth n.castSucc true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          have hlt2 : weight (Fin.insertNth n.succ true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          rw [hw_init _ hlt1, hw_init _ hlt2,
            ite_eq_right (insertNth_succ_true_ne n v w hvn), sub_zero]
          exact if_congr (insertNth_castSucc_true_eq_iff n v w) rfl rfl
  simp only [hpt, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdiff_sum
  linear_combination eval x (tsA0 a b c) * hdiff_sum - eval x (tsGradY P a b c (lagW3 n)) * hw_low_succ

/-- First-image proportionality `tsGradY P a b c v = C (C_v) * tsA1 a b c`. -/
private theorem ts_first_image_prop [Infinite K] {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P)) (htwo : IsTwoStepLayerForm P a b c) :
    ∃ C_v : Vertex 4 → K, ∀ v : Vertex 4, tsGradY P a b c v = C (C_v v) * tsA1 a b c := by
  classical
  have hA0_eq : tsA0 a b c = X 0 + rename Fin.succ (C (c * a⁻¹) * X 0 + C a⁻¹ * X 1 + C (b * a⁻¹)) := by
    simp [tsA0]; ring
  by_cases hall : ∀ n : Fin 4, tsGradY P a b c (lagW3 n) = 0
  · refine ⟨fun v ↦ if v = top4V then 1 else 0, fun v ↦ ?_⟩
    by_cases hv : v = top4V
    · subst hv; simp [tsGradY_top4V htwo]
    · simp only [hv, ite_false, map_zero, zero_mul]
      have hex : ∃ n : Fin 4, v n = false := by
        by_contra hnone; push Not at hnone; apply hv; funext i
        cases hvi : v i <;> simp_all
      obtain ⟨n, hvn⟩ := hex
      have hmix := ts_mixed_first_jet h hc htwo v n hvn
      rw [hall n, zero_mul] at hmix
      exact (mul_eq_zero.mp hmix).resolve_left (tsA0_ne_zero a b c)
  · push Not at hall
    obtain ⟨n, hRn⟩ := hall
    obtain ⟨rn3, hrn3⟩ := tsGradY_eq_rename_succ P a b c (lagW3 n)
    have hRn3 : rename Fin.succ rn3 ≠ 0 := hrn3 ▸ hRn
    have hS_true (S : Vertex 4) (hSn : S n = true) :
        tsGradY P a b c (update S n false) = C (quadCoeff P S bot4V) * tsGradY P a b c (lagW3 n) ∧
          tsGradY P a b c S = C (quadCoeff P S bot4V) * tsA1 a b c := by
      have hvn : (update S n false) n = false := by simp
      have hupd : update (update S n false) n true = S := by
        funext i; by_cases hi : i = n
        · subst hi; simp [hSn]
        · simp [hi]
      have hmix := ts_mixed_first_jet h hc htwo (update S n false) n hvn
      rw [hupd, hA0_eq] at hmix
      obtain ⟨g3, hg3⟩ := tsGradY_eq_rename_succ P a b c (update S n false)
      obtain ⟨rest3, hrest3⟩ := tsGradX_decomp_X0 h a b c S
      rw [hg3, hrn3, hrest3] at hmix
      obtain ⟨hg_eq, hX_eq⟩ := linear_X0_cancel hRn3 hmix
      rw [← hg3, ← hrn3] at hg_eq
      rw [← hrest3, ← hA0_eq] at hX_eq
      refine ⟨hg_eq, ?_⟩
      have hshift := congrArg (tsShift a b c) hX_eq
      rw [tsShift_gradX, map_mul, tsShift_C, tsShift_A0] at hshift
      exact hshift
    have hsum3 : ∑ k : Fin 4, tsGradY P a b c (lagW3 k) = C c * tsA1 a b c := by
      have hch := tsLayerChainY htwo 3
      rw [pderiv_tsD5, aeval_C, algebraMap_eq, mul_comm] at hch
      have hfilter : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
          Finset.univ.image lagW3 := by decide
      have hinj : Function.Injective lagW3 := by intro x y hxy; revert x y hxy; decide
      rw [hfilter, Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)] at hch
      exact hch
    have hRn_eq : tsGradY P a b c (lagW3 n) =
        C (c - ∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V) * tsA1 a b c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at hsum3
      have hother : ∑ k ∈ Finset.univ.erase n, tsGradY P a b c (lagW3 k) =
          C (∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V) * tsA1 a b c := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : (lagW3 k) n = true := by
          simp [lagW3, top4V, (Finset.ne_of_mem_erase hk).symm]
        exact (hS_true (lagW3 k) hkn).2
      rw [hother] at hsum3
      rw [map_sub, sub_mul]
      linear_combination hsum3
    let rScalar : K := c - ∑ k ∈ Finset.univ.erase n, quadCoeff P (lagW3 k) bot4V
    refine ⟨fun v ↦ if v n then quadCoeff P v bot4V else quadCoeff P (update v n true) bot4V * rScalar,
      fun v ↦ ?_⟩
    by_cases hvn : v n = true
    · simp only [hvn, ite_true]; exact (hS_true v hvn).2
    · have hvnf : v n = false := by cases h' : v n <;> simp_all
      simp only [hvnf, Bool.false_eq_true, ite_false]
      have hback : update (update v n true) n false = v := by
        funext i; by_cases hi : i = n
        · subst hi; simp [hvnf]
        · simp [hi]
      have h1 := (hS_true (update v n true) (by simp)).1
      rw [hback, hRn_eq] at h1
      rw [h1, map_mul, mul_assoc]

/-! ## 4. Segre factorization, two-zero pattern classification, and transient gradient normal form -/

private theorem eq_affine_fin4 {p : MvPolynomial (Fin 4) K} (h : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1 + C (p.coeff (Finsupp.single 2 1)) * X 2 +
      C (p.coeff (Finsupp.single 3 1)) * X 3 := by
  classical
  have h1 : p = C (p.coeff 0) + ∑ i : Fin 4, C (p.coeff (Finsupp.single i 1)) * X i := by
    ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C]
    have hsum : (∑ i : Fin 4, C (p.coeff (Finsupp.single i 1)) * X i).coeff d =
        ∑ i : Fin 4, p.coeff (Finsupp.single i 1) * (if Finsupp.single i 1 = d then 1 else 0) := by
      rw [coeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul, coeff_X]
    rw [hsum]
    by_cases hd0 : d = 0
    · subst hd0; simp only [ite_true]
      rw [Finset.sum_eq_zero, add_zero]
      intro i _; simp [Finsupp.single_ne_zero.mpr one_ne_zero]
    · simp only [Ne.symm hd0, ite_false, zero_add]
      by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
      · obtain ⟨v, hv⟩ : ∃ v : Fin 4, d = Finsupp.single v 1 := by
          obtain ⟨v, hvm⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hvpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
          have hvle : d v ≤ d.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) hvm
          have hveq : d v = 1 := by omega
          refine ⟨v, ?_⟩; ext w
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
            have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f v) heq
            rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at h1
            exact zero_ne_one h1
          simp [hne]
        · intro hv'; exact absurd (Finset.mem_univ v) hv'
      · have hzero : p.coeff d = 0 := by
          by_contra hne; exact hle ((le_totalDegree (mem_support_iff.mpr hne)).trans h)
        rw [hzero]; symm; apply Finset.sum_eq_zero; intro i _
        have hne : Finsupp.single i (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
        simp [hne]
  conv_lhs => rw [h1, Fin.sum_univ_four]
  ring

private theorem totalDegree_tsProfX_le_one (a b c : K) (i : Fin 5) :
    (tsProfX a b c i).totalDegree ≤ 1 := by
  have hX (j : Fin 4) : (X j : MvPolynomial (Fin 4) K).totalDegree ≤ 1 := by simp
  have hC (x : K) : (C x : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
    (totalDegree_C x).le.trans (Nat.zero_le 1)
  have hCX (x : K) (j : Fin 4) : (C x * X j : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le x _).trans (hX j)
  fin_cases i
  · exact hX 0
  · exact hX 1
  · exact hX 2
  · exact hX 3
  · change (tsX4 a b c).totalDegree ≤ 1
    unfold tsX4; rw [totalDegree_neg]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (hC b) (hCX a 2))) (hCX c 3))

private theorem totalDegree_tsGradX_le_one {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (a b c : K) (v : Vertex 4) :
    (tsGradX P a b c v).totalDegree ≤ 1 := by
  unfold tsGradX
  rw [pderiv_eq_of_isQuadric h v, map_add, aeval_C, map_sum, algebraMap_eq]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_C _).le.trans (Nat.zero_le 1)) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ ↦ ?_)
  rw [map_mul, aeval_C, aeval_X, algebraMap_eq]
  exact (totalDegree_C_mul_le _ _).trans (totalDegree_tsProfX_le_one a b c _)

private theorem totalDegree_tsA0_le_one (a b c : K) : (tsA0 a b c).totalDegree ≤ 1 := by
  have hX (j : Fin 4) : (X j : MvPolynomial (Fin 4) K).totalDegree ≤ 1 := by simp
  have hCX (x : K) (j : Fin 4) : (C x * X j : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le x _).trans (hX j)
  unfold tsA0
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le (hX 0) (hCX _ 1))) (hCX _ 2)))
    ((totalDegree_C _).le.trans (Nat.zero_le 1)))

/-- Kernel of `tsShift` on affine forms in `K[x0, x1, x2, x3]` is `K · tsA1`. -/
private theorem kernel_tsShift_affine {a b c : K} (ha : a ≠ 0) {B : MvPolynomial (Fin 4) K}
    (hdeg : B.totalDegree ≤ 1) (hsh : tsShift a b c B = 0) :
    ∃ d : K, B = C d * tsA1 a b c := by
  let l0 := B.coeff 0
  let l1 := B.coeff (Finsupp.single 0 1)
  let l2 := B.coeff (Finsupp.single 1 1)
  let l3 := B.coeff (Finsupp.single 2 1)
  let l4 := B.coeff (Finsupp.single 3 1)
  have hB : B = C l0 + C l1 * X 0 + C l2 * X 1 + C l3 * X 2 + C l4 * X 3 := eq_affine_fin4 hdeg
  have hev (x : Fin 4 → K) : eval x (tsShift a b c B) = 0 := by rw [hsh, map_zero]
  have hsh_eq : tsShift a b c B =
      C l0 + C l1 * X 1 + C l2 * X 2 + C l3 * X 3 + C l4 * tsX4 a b c := by
    conv_lhs => rw [hB]
    simp [tsShift]
  let b4 (j : Fin 4) : Fin 4 → K := fun i ↦ if i = j then 1 else 0
  have e0 := hev (fun _ ↦ 0)
  have e1 := hev (b4 1)
  have e2 := hev (b4 2)
  have e3 := hev (b4 3)
  simp only [hsh_eq, tsX4, b4, map_add, map_mul, map_neg, eval_C, eval_X, Fin.reduceEq,
    ite_false, ite_true] at e0 e1 e2 e3
  have hl0 : l0 = b * l4 := by linear_combination e0
  have hl1 : l1 = 0 := by linear_combination e1 - e0
  have hl2 : l2 = a * l4 := by linear_combination e2 - e0
  have hl3 : l3 = c * l4 := by linear_combination e3 - e0
  refine ⟨a * l4, ?_⟩
  rw [hB, hl0, hl1, hl2, hl3, tsA1]
  have hca : a * l4 * (c * a⁻¹) = c * l4 := by field_simp [ha]
  have h1a : a * l4 * a⁻¹ = l4 := by field_simp [ha]
  have hba : a * l4 * (b * a⁻¹) = b * l4 := by field_simp [ha]
  simp only [mul_add, ← mul_assoc, ← map_mul, hca, h1a, hba, map_zero, zero_mul, add_zero]
  ring

/-- Four elements `r : Fin 4 → K` with `e4 = 0, e3 = 0, e2 = a ≠ 0, e1 = c` match one of the
six two-zero masks `m : TwoStepMask` with active values `p, q` satisfying `p * q = a`, `p + q = c`. -/
private theorem classify_two_zero_segre {r : Fin 4 → K} {a c : K} (ha : a ≠ 0)
    (he4 : r 0 * r 1 * r 2 * r 3 = 0)
    (he3 : r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 + r 0 * r 1 * r 2 = 0)
    (he2 : r 2 * r 3 + r 1 * r 3 + r 1 * r 2 + r 0 * r 3 + r 0 * r 2 + r 0 * r 1 = a)
    (he1 : r 0 + r 1 + r 2 + r 3 = c) :
    ∃ (m : TwoStepMask) (p q : K),
      r = m.segreParams p q ∧ p * q = a ∧ p + q = c ∧ p ≠ 0 ∧ q ≠ 0 := by
  by_cases h0 : r 0 = 0
  · rw [h0] at he3 he2 he1
    simp only [zero_mul, add_zero, zero_add] at he3 he2 he1
    by_cases h1 : r 1 = 0
    · rw [h1] at he2 he1; simp only [zero_mul, add_zero, zero_add] at he2 he1
      refine ⟨.m03, r 2, r 3, ?_, he2, he1, ?_, ?_⟩
      · funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h0, h1]
      · intro h2; rw [h2, zero_mul] at he2; exact ha he2.symm
      · intro h3; rw [h3, mul_zero] at he2; exact ha he2.symm
    · by_cases h2 : r 2 = 0
      · rw [h2] at he2 he1; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2 he1
        refine ⟨.m05, r 1, r 3, ?_, he2, he1, h1, ?_⟩
        · funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h0, h2]
        · intro h3; rw [h3, mul_zero] at he2; exact ha he2.symm
      · have h3 : r 3 = 0 := (mul_eq_zero.mp he3).resolve_left (mul_ne_zero h1 h2)
        rw [h3] at he2 he1; simp only [mul_zero, zero_add, add_zero] at he2 he1
        refine ⟨.m09, r 1, r 2, ?_, he2, he1, h1, h2⟩
        funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h0, h3]
  · by_cases h1 : r 1 = 0
    · rw [h1] at he3 he2 he1
      simp only [zero_mul, mul_zero, add_zero, zero_add] at he3 he2 he1
      by_cases h2 : r 2 = 0
      · rw [h2] at he2 he1; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2 he1
        refine ⟨.m06, r 0, r 3, ?_, he2, he1, h0, ?_⟩
        · funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h1, h2]
        · intro h3; rw [h3, mul_zero] at he2; exact ha he2.symm
      · have h3 : r 3 = 0 := (mul_eq_zero.mp he3).resolve_left (mul_ne_zero h0 h2)
        rw [h3] at he2 he1; simp only [mul_zero, zero_add, add_zero] at he2 he1
        refine ⟨.m10, r 0, r 2, ?_, he2, he1, h0, h2⟩
        funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h1, h3]
    · by_cases h2 : r 2 = 0
      · rw [h2] at he3 he2 he1
        simp only [zero_mul, mul_zero, add_zero, zero_add] at he3 he2 he1
        have h3 : r 3 = 0 := (mul_eq_zero.mp he3).resolve_left (mul_ne_zero h0 h1)
        rw [h3] at he2 he1; simp only [mul_zero, zero_add, add_zero] at he2 he1
        refine ⟨.m12, r 0, r 1, ?_, he2, he1, h0, h1⟩
        funext i; fin_cases i <;> simp [TwoStepMask.segreParams, TwoStepMask.act0, TwoStepMask.act1, h2, h3]
      · exfalso
        have h3 : r 3 = 0 := (mul_eq_zero.mp he4).resolve_left (mul_ne_zero (mul_ne_zero h0 h1) h2)
        rw [h3] at he3
        simp only [mul_zero, add_zero, zero_add] at he3
        exact mul_ne_zero (mul_ne_zero h0 h1) h2 he3

/-- **Main Ordinary Normal Form Theorem (Sections 2–3)**:
Either `P` admits a regular proportional-gradient layered pair (`HasRegularPropGradPair P`),
or there exist a mask `m : TwoStepMask` and nonzero `p, q, k : K` with `p * q = a`, `p + q = c`,
such that for every `t : K` with `t ≠ 0` there is a layered background `u : ℕ → K` solving `P = 0`
on both windows with exact gradients `C_v + k * t * V_v` (lower) and `t * C_v` (upper). -/
theorem twoStep_normal_form [Infinite K] {P : MvPolynomial (Vertex 4) K} {a b c : K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P)) (htwo : IsTwoStepLayerForm P a b c) :
    HasRegularPropGradPair P ∨
      ∃ (m : TwoStepMask) (p q k : K),
        p * q = a ∧ p + q = c ∧ p ≠ 0 ∧ q ≠ 0 ∧ k ≠ 0 ∧
        ∀ t : K, t ≠ 0 →
          ∃ u : ℕ → K,
            eval (fun w : Vertex 4 ↦ u (weight w)) P = 0 ∧
            eval (fun w : Vertex 4 ↦ u (weight w + 1)) P = 0 ∧
            (∀ v : Fin 16,
              eval (fun w : Vertex 4 ↦ u (weight w)) (pderiv (vtx v) P) =
                segreGrad (m.segreParams p q) v + k * t * m.transVec v) ∧
            (∀ v : Fin 16,
              eval (fun w : Vertex 4 ↦ u (weight w + 1)) (pderiv (vtx v) P) =
                t * segreGrad (m.segreParams p q) v) := by
  have ha : a ≠ 0 := htwo.1
  obtain ⟨Cv, hCv⟩ := ts_first_image_prop h hc htwo
  have hCv_top : Cv top4V = 1 := by
    have h1 := hCv top4V
    rw [tsGradY_top4V htwo] at h1
    have hsub : (C (Cv top4V) - 1) * tsA1 a b c = 0 := by linear_combination -h1
    have hc1 := (mul_eq_zero.mp hsub).resolve_right (tsA1_ne_zero a b c)
    rw [sub_eq_zero, ← map_one (C (R := K))] at hc1
    exact C_injective _ _ hc1
  -- (3) `tsA0 * C (Cv v) = C (Cv (lagW3 n)) * tsGradX (update v n true)`
  have hEq3 (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      tsA0 a b c * C (Cv v) = C (Cv (lagW3 n)) * tsGradX P a b c (update v n true) := by
    have hmix := ts_mixed_first_jet h hc htwo v n hvn
    rw [hCv v, hCv (lagW3 n)] at hmix
    have hsub : (tsA0 a b c * C (Cv v) - C (Cv (lagW3 n)) * tsGradX P a b c (update v n true)) *
        tsA1 a b c = 0 := by linear_combination hmix
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (tsA1_ne_zero a b c))
  -- (4) `Cv v = r n * Cv (update v n true)`
  let r : Fin 4 → K := fun n ↦ Cv (lagW3 n)
  have hEq4 (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      Cv v = r n * Cv (update v n true) := by
    have hsh := congrArg (tsShift a b c) (hEq3 v n hvn)
    simp only [map_mul, tsShift_A0, tsShift_C, tsShift_gradX, hCv] at hsh
    have hsub : (C (Cv v) - C (r n * Cv (update v n true))) * tsA1 a b c = 0 := by
      rw [map_mul]; linear_combination hsh
    have hc0 := (mul_eq_zero.mp hsub).resolve_right (tsA1_ne_zero a b c)
    rw [sub_eq_zero] at hc0
    exact C_injective _ _ hc0
  -- (5) `Cv (vtx v) = segreGrad r v`
  have hCv_segre : ∀ v : Vertex 4, Cv v = ∏ n : Fin 4, if v n then 1 else r n := by
    have hind : ∀ (d : ℕ) (v : Vertex 4), 4 - weight v = d →
        Cv v = ∏ n : Fin 4, if v n then 1 else r n := by
      intro d
      induction d with
      | zero =>
        intro v hv
        have hw4 : weight v = 4 := by
          have := Cube.CountingCompletion.weight_le v; omega
        have htop : v = top4V := (Cube.CountingCompletion.weight_eq_dimension v).mp hw4
        subst htop; simp [hCv_top, top4V]
      | succ d ih =>
        intro v hv
        have hlt : weight v < 4 := by omega
        have hex : ∃ n : Fin 4, v n = false := by
          by_contra hnone; push Not at hnone
          have htop : v = top4V := by
            funext i; cases hvi : v i <;> simp_all [top4V]
          subst htop; rw [weight_top4V] at hlt; omega
        obtain ⟨n, hvn⟩ := hex
        have hw_upd : weight (update v n true) = weight v + 1 := by
          have hsub : (Finset.univ.filter fun j : Fin 4 ↦ update v n true j = true) =
              insert n (Finset.univ.filter fun j : Fin 4 ↦ v j = true) := by
            ext j; by_cases hj : j = n
            · subst hj; simp
            · simp [hj]
          have hnot : n ∉ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by simp [hvn]
          unfold weight; rw [hsub, Finset.card_insert_of_notMem hnot]
        have hih := ih (update v n true) (by omega)
        rw [hEq4 v n hvn, hih]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]
        simp only [update_self, ite_true, one_mul, hvn, Bool.false_eq_true, ite_false]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    intro v; exact hind (4 - weight v) v rfl
  -- (6) Elementary symmetric functions from layer chain rule at Y
  have hsumY (i : Fin 5) :
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v =
        match i with | 0 => 0 | 1 => 0 | 2 => a | 3 => c | 4 => 1 := by
    have hch := tsLayerChainY htwo i
    rw [pderiv_tsD5] at hch
    have hlhs : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), tsGradY P a b c v =
        C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v) * tsA1 a b c := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ hCv v
    rw [hlhs] at hch
    have hcancel : ∀ s : K, C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v) *
        tsA1 a b c = tsA1 a b c * C s →
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v = s := by
      intro s heq
      have hsub : (C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v) - C s) *
          tsA1 a b c = 0 := by linear_combination heq
      have hc0 := (mul_eq_zero.mp hsub).resolve_right (tsA1_ne_zero a b c)
      exact C_injective _ _ (sub_eq_zero.mp hc0)
    fin_cases i
    · exact hcancel 0 (by simpa using hch)
    · exact hcancel 0 (by simpa using hch)
    · exact hcancel a (by simpa using hch)
    · exact hcancel c (by simpa using hch)
    · exact hcancel 1 (by simpa using hch)
  -- Explicit evaluation of `hsumY` for i = 0, 1, 2, 3
  have hF0 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {vtx 0} := by decide
  have hF1 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
      {vtx 1, vtx 2, vtx 4, vtx 8} := by decide
  have hF2 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
      {vtx 3, vtx 5, vtx 6, vtx 9, vtx 10, vtx 12} := by decide
  have hF3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
      {vtx 7, vtx 11, vtx 13, vtx 14} := by decide
  have hCv_vtx (n : Fin 16) : Cv (vtx n) = segreGrad r n := hCv_segre (vtx n)
  have he4 : r 0 * r 1 * r 2 * r 3 = 0 := by
    have h0 := hsumY 0
    rw [hF0, Finset.sum_singleton, hCv_vtx, segreGrad_bot] at h0
    exact h0
  have he3 : r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 + r 0 * r 1 * r 2 = 0 := by
    have h1 := hsumY 1
    rw [hF1] at h1
    have hd : vtx 1 ≠ vtx 2 ∧ vtx 1 ≠ vtx 4 ∧ vtx 1 ≠ vtx 8 ∧
        vtx 2 ≠ vtx 4 ∧ vtx 2 ≠ vtx 8 ∧ vtx 4 ≠ vtx 8 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hd, or_self,
      not_false_eq_true, Finset.sum_singleton, hCv_vtx] at h1
    have v1 : vtx 1 = ![true, false, false, false] := by decide
    have v2 : vtx 2 = ![false, true, false, false] := by decide
    have v4 : vtx 4 = ![false, false, true, false] := by decide
    have v8 : vtx 8 = ![false, false, false, true] := by decide
    have s1 : segreGrad r 1 = r 1 * r 2 * r 3 := by simp [segreGrad, v1, Fin.prod_univ_four]
    have s2 : segreGrad r 2 = r 0 * r 2 * r 3 := by simp [segreGrad, v2, Fin.prod_univ_four]
    have s4 : segreGrad r 4 = r 0 * r 1 * r 3 := by simp [segreGrad, v4, Fin.prod_univ_four]
    have s8 : segreGrad r 8 = r 0 * r 1 * r 2 := by simp [segreGrad, v8, Fin.prod_univ_four]
    rw [s1, s2, s4, s8] at h1; linear_combination h1
  have he2 : r 2 * r 3 + r 1 * r 3 + r 1 * r 2 + r 0 * r 3 + r 0 * r 2 + r 0 * r 1 = a := by
    have h2 := hsumY 2
    rw [hF2] at h2
    have hd : vtx 3 ≠ vtx 5 ∧ vtx 3 ≠ vtx 6 ∧ vtx 3 ≠ vtx 9 ∧ vtx 3 ≠ vtx 10 ∧ vtx 3 ≠ vtx 12 ∧
        vtx 5 ≠ vtx 6 ∧ vtx 5 ≠ vtx 9 ∧ vtx 5 ≠ vtx 10 ∧ vtx 5 ≠ vtx 12 ∧
        vtx 6 ≠ vtx 9 ∧ vtx 6 ≠ vtx 10 ∧ vtx 6 ≠ vtx 12 ∧
        vtx 9 ≠ vtx 10 ∧ vtx 9 ≠ vtx 12 ∧ vtx 10 ≠ vtx 12 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hd, or_self,
      not_false_eq_true, Finset.sum_singleton, hCv_vtx] at h2
    have v3 : vtx 3 = ![true, true, false, false] := by decide
    have v5 : vtx 5 = ![true, false, true, false] := by decide
    have v6 : vtx 6 = ![false, true, true, false] := by decide
    have v9 : vtx 9 = ![true, false, false, true] := by decide
    have v10 : vtx 10 = ![false, true, false, true] := by decide
    have v12 : vtx 12 = ![false, false, true, true] := by decide
    have s3 : segreGrad r 3 = r 2 * r 3 := by simp [segreGrad, v3, Fin.prod_univ_four]
    have s5 : segreGrad r 5 = r 1 * r 3 := by simp [segreGrad, v5, Fin.prod_univ_four]
    have s6 : segreGrad r 6 = r 0 * r 3 := by simp [segreGrad, v6, Fin.prod_univ_four]
    have s9 : segreGrad r 9 = r 1 * r 2 := by simp [segreGrad, v9, Fin.prod_univ_four]
    have s10 : segreGrad r 10 = r 0 * r 2 := by simp [segreGrad, v10, Fin.prod_univ_four]
    have s12 : segreGrad r 12 = r 0 * r 1 := by simp [segreGrad, v12, Fin.prod_univ_four]
    rw [s3, s5, s6, s9, s10, s12] at h2; linear_combination h2
  have he1 : r 0 + r 1 + r 2 + r 3 = c := by
    have h3 := hsumY 3
    rw [hF3] at h3
    have hd : vtx 7 ≠ vtx 11 ∧ vtx 7 ≠ vtx 13 ∧ vtx 7 ≠ vtx 14 ∧
        vtx 11 ≠ vtx 13 ∧ vtx 11 ≠ vtx 14 ∧ vtx 13 ≠ vtx 14 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hd, or_self,
      not_false_eq_true, Finset.sum_singleton, hCv_vtx] at h3
    have v7 : vtx 7 = ![true, true, true, false] := by decide
    have v11 : vtx 11 = ![true, true, false, true] := by decide
    have v13 : vtx 13 = ![true, false, true, true] := by decide
    have v14 : vtx 14 = ![false, true, true, true] := by decide
    have s7 : segreGrad r 7 = r 3 := by simp [segreGrad, v7, Fin.prod_univ_four]
    have s11 : segreGrad r 11 = r 2 := by simp [segreGrad, v11, Fin.prod_univ_four]
    have s13 : segreGrad r 13 = r 1 := by simp [segreGrad, v13, Fin.prod_univ_four]
    have s14 : segreGrad r 14 = r 0 := by simp [segreGrad, v14, Fin.prod_univ_four]
    rw [s7, s11, s13, s14] at h3; linear_combination h3
  obtain ⟨m, p, q, hr_eq, hpq, hpqc, hp, hq⟩ := classify_two_zero_segre ha he4 he3 he2 he1
  -- Section 3: transient gradient `tsGradX S = C (Cv S) * tsA0 + C (kS S) * tsA1`
  have hk_ex : ∀ S : Vertex 4, ∃ d : K, tsGradX P a b c S = C (Cv S) * tsA0 a b c + C d * tsA1 a b c := by
    intro S
    let B := tsGradX P a b c S - C (Cv S) * tsA0 a b c
    have hdegB : B.totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans (max_le (totalDegree_tsGradX_le_one h a b c S) ?_)
      exact (totalDegree_C_mul_le _ _).trans (totalDegree_tsA0_le_one a b c)
    have hshB : tsShift a b c B = 0 := by
      simp only [B, map_sub, map_mul, tsShift_gradX, tsShift_C, tsShift_A0, hCv S, sub_self]
    obtain ⟨d, hd⟩ := kernel_tsShift_affine ha hdegB hshB
    exact ⟨d, by linear_combination hd⟩
  choose kS hkS using hk_ex
  -- (7) If `S n = true` with `r n ≠ 0`, then `kS S = 0`
  have hkS_active (S : Vertex 4) (n : Fin 4) (hSn : S n = true) (hrn : r n ≠ 0) : kS S = 0 := by
    have hvn : (update S n false) n = false := by simp
    have hupd : update (update S n false) n true = S := by
      funext i; by_cases hi : i = n
      · subst hi; simp [hSn]
      · simp [hi]
    have h3 := hEq3 (update S n false) n hvn
    have h4 := hEq4 (update S n false) n hvn
    rw [hupd] at h3 h4
    rw [h4, map_mul] at h3
    have hsub : C (r n) * (tsGradX P a b c S - C (Cv S) * tsA0 a b c) = 0 := by
      linear_combination -h3
    have hCne : (C (r n) : MvPolynomial (Fin 4) K) ≠ 0 := by simp [hrn]
    have hgx := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hCne)
    rw [hkS S] at hgx
    have hka : C (kS S) * tsA1 a b c = 0 := by linear_combination hgx
    have hk0 := (mul_eq_zero.mp hka).resolve_right (tsA1_ne_zero a b c)
    rw [← map_zero (C (R := K))] at hk0
    exact C_injective _ _ hk0
  have hr_act0 : r m.act0 ≠ 0 := by rw [hr_eq]; simp [TwoStepMask.segreParams, hp]
  have hr_act1 : r m.act1 ≠ 0 := by rw [hr_eq]; simp [TwoStepMask.segreParams, m.act0_ne_act1.symm, hq]
  have hkS_of_act (v : Fin 16) (hv : vtx v m.act0 = true ∨ vtx v m.act1 = true) : kS (vtx v) = 0 := by
    rcases hv with h0 | h1
    · exact hkS_active (vtx v) m.act0 h0 hr_act0
    · exact hkS_active (vtx v) m.act1 h1 hr_act1
  -- Weight 0: `kS (vtx 0) = 0`
  have hkS_bot : kS (vtx 0) = 0 := by
    have hch := tsLayerChainX htwo 0
    rw [pderiv_tsD5, hF0, Finset.sum_singleton, map_zero, mul_zero, hkS (vtx 0), hCv_vtx,
      segreGrad_bot, he4, map_zero, zero_mul, zero_add] at hch
    have hk0 := (mul_eq_zero.mp hch).resolve_right (tsA1_ne_zero a b c)
    rw [← map_zero (C (R := K))] at hk0
    exact C_injective _ _ hk0
  -- Weight 1 & 2 sums of `kS` vanish
  have hsum_kS (i : Fin 5) :
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), kS v = 0 := by
    have hch := tsLayerChainX htwo i
    have hch_k : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), tsGradX P a b c v =
        C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), Cv v) * tsA0 a b c +
        C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), kS v) * tsA1 a b c := by
      simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ hkS v
    rw [hch_k, hsumY i, pderiv_tsD5] at hch
    have hzero : C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = i), kS v) *
        tsA1 a b c = 0 := by
      fin_cases i
      · simp only [map_zero, zero_mul, zero_add, mul_zero] at hch; exact hch
      · simp only [map_zero, zero_mul, zero_add, mul_zero] at hch; exact hch
      · simp only [aeval_C, algebraMap_eq] at hch; linear_combination hch
      · simp only [aeval_C, algebraMap_eq] at hch; linear_combination hch
      · simp only [map_one, one_mul, mul_one] at hch; linear_combination hch
    have hk0 := (mul_eq_zero.mp hzero).resolve_right (tsA1_ne_zero a b c)
    rw [← map_zero (C (R := K))] at hk0
    exact C_injective _ _ hk0
  -- Classify `kS (vtx v)` for all `v : Fin 16`!
  let k : K := kS (vtx m.transBit0)
  have hkS_eq (v : Fin 16) : kS (vtx v) = k * m.transVec v := by
    have h1 := hsum_kS 1
    have h2 := hsum_kS 2
    rw [hF1] at h1; rw [hF2] at h2
    have hd1 : vtx 1 ≠ vtx 2 ∧ vtx 1 ≠ vtx 4 ∧ vtx 1 ≠ vtx 8 ∧
        vtx 2 ≠ vtx 4 ∧ vtx 2 ≠ vtx 8 ∧ vtx 4 ≠ vtx 8 := by decide
    have hd2 : vtx 3 ≠ vtx 5 ∧ vtx 3 ≠ vtx 6 ∧ vtx 3 ≠ vtx 9 ∧ vtx 3 ≠ vtx 10 ∧ vtx 3 ≠ vtx 12 ∧
        vtx 5 ≠ vtx 6 ∧ vtx 5 ≠ vtx 9 ∧ vtx 5 ≠ vtx 10 ∧ vtx 5 ≠ vtx 12 ∧
        vtx 6 ≠ vtx 9 ∧ vtx 6 ≠ vtx 10 ∧ vtx 6 ≠ vtx 12 ∧
        vtx 9 ≠ vtx 10 ∧ vtx 9 ≠ vtx 12 ∧ vtx 10 ≠ vtx 12 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hd1, hd2, or_self,
      not_false_eq_true, Finset.sum_singleton] at h1 h2
    have hzero_other : ∀ w : Fin 16,
        w ≠ 0 → w ≠ m.transBit0 → w ≠ m.transBit1 →
        (vtx w m.act0 = true ∨ vtx w m.act1 = true) ∨
        (weightFin5 (vtx w) = 2 ∧
          ∀ u : Fin 16, weightFin5 (vtx u) = 2 → u ≠ w → vtx u m.act0 = true ∨ vtx u m.act1 = true) := by
      cases m <;> decide
    by_cases hv0 : v = 0
    · subst hv0; rw [hkS_bot]
      have hne0 : (0 : Fin 16) ≠ m.transBit0 := by cases m <;> decide
      have hne1 : (0 : Fin 16) ≠ m.transBit1 := by cases m <;> decide
      simp [TwoStepMask.transVec, hne0, hne1]
    by_cases hvt0 : v = m.transBit0
    · subst hvt0; simp [k, TwoStepMask.transVec]
    by_cases hvt1 : v = m.transBit1
    · subst hvt1
      simp only [TwoStepMask.transVec, m.transBit0_ne_transBit1.symm, ite_false, ite_true, mul_neg, mul_one]
      -- From `h1`, the two non-transBit singletons have `kS = 0` by `hkS_of_act`
      cases m with
      | m03 =>
        have k4 := hkS_of_act 4 (by decide); have k8 := hkS_of_act 8 (by decide)
        rw [k4, k8] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
      | m05 =>
        have k2 := hkS_of_act 2 (by decide); have k8 := hkS_of_act 8 (by decide)
        rw [k2, k8] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
      | m06 =>
        have k1 := hkS_of_act 1 (by decide); have k8 := hkS_of_act 8 (by decide)
        rw [k1, k8] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
      | m09 =>
        have k2 := hkS_of_act 2 (by decide); have k4 := hkS_of_act 4 (by decide)
        rw [k2, k4] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
      | m10 =>
        have k1 := hkS_of_act 1 (by decide); have k4 := hkS_of_act 4 (by decide)
        rw [k1, k4] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
      | m12 =>
        have k1 := hkS_of_act 1 (by decide); have k2 := hkS_of_act 2 (by decide)
        rw [k1, k2] at h1; simp only [TwoStepMask.transBit0, TwoStepMask.transBit1, k] at *; linear_combination h1
    simp only [TwoStepMask.transVec, hvt0, hvt1, ite_false, mul_zero]
    rcases hzero_other v hv0 hvt0 hvt1 with hact | ⟨hw2, hall_other⟩
    · exact hkS_of_act v hact
    · -- `v` is the unique weight-2 vertex `{zero0, zero1}`, all other 5 weight-2 vertices have `kS = 0`
      cases m with
      | m03 =>
        have hv3 : v = 3 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv3
        have k5 := hkS_of_act 5 (by decide); have k6 := hkS_of_act 6 (by decide)
        have k9 := hkS_of_act 9 (by decide); have k10 := hkS_of_act 10 (by decide)
        have k12 := hkS_of_act 12 (by decide)
        rw [k5, k6, k9, k10, k12] at h2; linear_combination h2
      | m05 =>
        have hv5 : v = 5 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv5
        have k3 := hkS_of_act 3 (by decide); have k6 := hkS_of_act 6 (by decide)
        have k9 := hkS_of_act 9 (by decide); have k10 := hkS_of_act 10 (by decide)
        have k12 := hkS_of_act 12 (by decide)
        rw [k3, k6, k9, k10, k12] at h2; linear_combination h2
      | m06 =>
        have hv6 : v = 6 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv6
        have k3 := hkS_of_act 3 (by decide); have k5 := hkS_of_act 5 (by decide)
        have k9 := hkS_of_act 9 (by decide); have k10 := hkS_of_act 10 (by decide)
        have k12 := hkS_of_act 12 (by decide)
        rw [k3, k5, k9, k10, k12] at h2; linear_combination h2
      | m09 =>
        have hv9 : v = 9 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv9
        have k3 := hkS_of_act 3 (by decide); have k5 := hkS_of_act 5 (by decide)
        have k6 := hkS_of_act 6 (by decide); have k10 := hkS_of_act 10 (by decide)
        have k12 := hkS_of_act 12 (by decide)
        rw [k3, k5, k6, k10, k12] at h2; linear_combination h2
      | m10 =>
        have hv10 : v = 10 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv10
        have k3 := hkS_of_act 3 (by decide); have k5 := hkS_of_act 5 (by decide)
        have k6 := hkS_of_act 6 (by decide); have k9 := hkS_of_act 9 (by decide)
        have k12 := hkS_of_act 12 (by decide)
        rw [k3, k5, k6, k9, k12] at h2; linear_combination h2
      | m12 =>
        have hv12 : v = 12 := by revert v hv0 hvt0 hvt1 hw2; decide
        subst hv12
        have k3 := hkS_of_act 3 (by decide); have k5 := hkS_of_act 5 (by decide)
        have k6 := hkS_of_act 6 (by decide); have k9 := hkS_of_act 9 (by decide)
        have k10 := hkS_of_act 10 (by decide)
        rw [k3, k5, k6, k9, k10] at h2; linear_combination h2
  -- Helper: evaluate at `(x0, x1, 0, 0)` giving `A0 = 1` and `A1 = t`!
  have hpoint (t : K) :
      ∃ u : ℕ → K,
        eval (fun w : Vertex 4 ↦ u (weight w)) P = 0 ∧
        eval (fun w : Vertex 4 ↦ u (weight w + 1)) P = 0 ∧
        (∀ v : Fin 16,
          eval (fun w : Vertex 4 ↦ u (weight w)) (pderiv (vtx v) P) =
            segreGrad (m.segreParams p q) v + k * t * m.transVec v) ∧
        (∀ v : Fin 16,
          eval (fun w : Vertex 4 ↦ u (weight w + 1)) (pderiv (vtx v) P) =
            t * segreGrad (m.segreParams p q) v) := by
    let x1 : K := t - b * a⁻¹
    let x0 : K := 1 - c * a⁻¹ * x1 - b * a⁻¹
    let x : Fin 4 → K := ![x0, x1, 0, 0]
    have hA0_val : eval x (tsA0 a b c) = 1 := by
      simp [tsA0, x, x0]; ring
    have hA1_val : eval x (tsA1 a b c) = t := by
      simp [tsA1, x, x1]
    let u : ℕ → K := fun n ↦
      match n with
      | 0 => x 0
      | 1 => x 1
      | 2 => x 2
      | 3 => x 3
      | 4 => eval x (tsX4 a b c)
      | _ => eval x (tsX5 a b c)
    have hu_low : (fun w : Vertex 4 ↦ u (weight w)) =
        fun w ↦ eval x (tsProfX a b c (weightFin5 w)) := by
      funext w
      have hval : (weightFin5 w).val = weight w := rfl
      rw [← hval]; generalize weightFin5 w = idx
      fin_cases idx <;> simp [u, tsProfX]
    have hu_up : (fun w : Vertex 4 ↦ u (weight w + 1)) =
        fun w ↦ eval x (tsProfY a b c (weightFin5 w)) := by
      funext w
      have hval : (weightFin5 w).val = weight w := rfl
      rw [← hval]; generalize weightFin5 w = idx
      fin_cases idx <;> simp [u, tsProfY]
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · rw [hu_low]; exact eval_profX_P htwo x
    · rw [hu_up]; exact eval_profY_P htwo x
    · intro v
      rw [hu_low, ← eval_tsGradX, hkS (vtx v), hkS_eq v, hCv_vtx, hr_eq]
      simp only [map_add, map_mul, eval_C, hA0_val, hA1_val]
      ring
    · intro v
      rw [hu_up, ← eval_tsGradY, hCv (vtx v), hCv_vtx, hr_eq]
      simp only [map_mul, eval_C, hA1_val]
      ring
  by_cases hk0 : k = 0
  · left
    obtain ⟨u, hu0, hu1, hg0, hg1⟩ := hpoint 1
    let y : Fin 6 → K := fun i ↦ u i.val
    have hlow : layerProfileLower y = fun w : Vertex 4 ↦ u (weight w) := rfl
    have hup : layerProfileUpper y = fun w : Vertex 4 ↦ u (weight w + 1) := rfl
    refine ⟨y, hu0, hu1, ?_, ?_, ?_⟩
    · rw [hlow, ← vtx_top, hg0 15, segreGrad_top, hk0]; norm_num
    · rw [hup, ← vtx_top, hg1 15, segreGrad_top]; norm_num
    · intro v
      rw [hlow, hup, ← vtx_vtxBit v, ← vtx_top, hg0 (vtxBit v), hg1 (vtxBit v), hg0 15, hg1 15,
        segreGrad_top, hk0]
      ring
  · right
    exact ⟨m, p, q, k, hpq, hpqc, hp, hq, hk0, fun t _ ↦ hpoint t⟩

end OrdinaryReduction

end IntegrableSystems.BHCC.QuadricCert.TwoStep
