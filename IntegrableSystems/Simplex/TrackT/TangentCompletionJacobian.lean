module

public import IntegrableSystems.Simplex.TrackT.DualNumberConsistency
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sharp tangent completion on a specified Jacobian pivot chart

An invertible minor on the unprescribed variables determines a unique candidate variation.
The original finite tangent-completion obligation holds exactly when the remaining Jacobian
rows annihilate that candidate for every initial variation. The criterion is the vanishing
of an explicit residual matrix. No nonlinear existence or implicit-function theorem is used.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.TangentCompletionJacobian

open Matrix DualNumberConsistency
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- Columns of a matrix indexed by the prescribed variables. -/
def initialBlock (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n)) :
    Matrix (Fin m) I K := fun j i ↦ J j i

/-- Columns of a matrix indexed by the unprescribed variables. -/
def unknownBlock (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n)) :
    Matrix (Fin m) {i // i ∉ I} K := fun j i ↦ J j i

/-- The square Jacobian block on the chosen rows and unprescribed columns. -/
def pivotBlock (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) : Matrix {i // i ∉ I} {i // i ∉ I} K :=
  fun j i ↦ J (r j) i

/-- The prescribed columns on the same chosen rows. -/
def pivotInitial (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) : Matrix {i // i ∉ I} I K := fun j i ↦ J (r j) i

/-- The residual of all equations after eliminating the unprescribed variables. -/
def residual (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) : Matrix (Fin m) I K :=
  initialBlock J I - unknownBlock J I * (pivotBlock J I r)⁻¹ * pivotInitial J I r

/-- Assemble prescribed and unprescribed coordinates without choosing an ordering. -/
def assemble (I : Set (Fin n)) (a : I → K) (u : {i // i ∉ I} → K) : Fin n → K :=
  fun i ↦ if h : i ∈ I then a ⟨i, h⟩ else u ⟨i, h⟩

/-- The unique candidate obtained by solving the chosen Jacobian rows. -/
def completion (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) : Fin n → K :=
  assemble I a (-(((pivotBlock J I r)⁻¹ * pivotInitial J I r) *ᵥ a))

omit [Field K] in
@[simp] theorem assemble_initial (I : Set (Fin n)) (a : I → K)
    (u : {i // i ∉ I} → K) (i : I) : assemble I a u i = a i := by
  simp [assemble, i.property]

omit [Field K] in
@[simp] theorem assemble_unknown (I : Set (Fin n)) (a : I → K)
    (u : {i // i ∉ I} → K) (i : {i // i ∉ I}) : assemble I a u i = u i := by
  simp [assemble, i.property]

/-- Splitting the finite Jacobian sum into prescribed and unprescribed columns. -/
theorem mulVec_split (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n)) (v : Fin n → K) :
    J *ᵥ v = initialBlock J I *ᵥ (fun i ↦ v i) +
      unknownBlock J I *ᵥ (fun i ↦ v i) := by
  funext j
  exact (Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ I)
    (fun i ↦ J j i * v i)).symm

/-- Every solution of the chosen rows has the explicitly solved unknown coordinates. -/
theorem unknown_eq_of_pivot (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock J I r).det ≠ 0)
    (a : I → K) (v : Fin n → K) (hi : ∀ i : I, v i = a i)
    (hv : ∀ j, (J *ᵥ v) (r j) = 0) :
    (fun i : {i // i ∉ I} ↦ v i) =
      -(((pivotBlock J I r)⁻¹ * pivotInitial J I r) *ᵥ a) := by
  have he : pivotBlock J I r *ᵥ (fun i ↦ v i) = -(pivotInitial J I r *ᵥ a) := by
    funext j
    apply eq_neg_of_add_eq_zero_right
    have hs := congrFun (mulVec_split J I v) (r j)
    rw [show (fun i : I ↦ v i) = a from funext hi] at hs
    exact hs.symm.trans (hv j)
  have he' := congrArg (fun u ↦ (pivotBlock J I r)⁻¹ *ᵥ u) he
  simpa only [mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    one_mulVec] using he'

/-- The prescribed coordinates of the candidate are unchanged. -/
@[simp] theorem completion_initial (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) (i : I) : completion J I r a i = a i := by
  simp [completion]

/-- The pivot equations alone force any completion to equal the stated candidate. -/
theorem eq_completion_of_pivot (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock J I r).det ≠ 0)
    (a : I → K) (v : Fin n → K) (hi : ∀ i : I, v i = a i)
    (hv : ∀ j, (J *ᵥ v) (r j) = 0) : v = completion J I r a := by
  have hu := unknown_eq_of_pivot J I r hB a v hi hv
  funext i
  by_cases h : i ∈ I
  · simpa [completion, assemble, h] using hi ⟨i, h⟩
  · simpa [completion, assemble, h] using congrFun hu ⟨i, h⟩

/-- All linearized equations on the candidate are exactly its residual matrix applied to
the prescribed variation. This identity itself needs no invertibility assumption. -/
theorem mulVec_completion (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) :
    J *ᵥ completion J I r a = residual J I r *ᵥ a := by
  rw [mulVec_split J I]
  simp only [completion, assemble_initial, assemble_unknown]
  change initialBlock J I *ᵥ a +
    unknownBlock J I *ᵥ (-(((pivotBlock J I r)⁻¹ * pivotInitial J I r) *ᵥ a)) = _
  rw [mulVec_neg, mulVec_mulVec]
  rw [residual, sub_mulVec]
  simp only [sub_eq_add_neg, Matrix.mul_assoc]

/-- Sharp linear-system criterion on the specified nonsingular pivot chart. Every initial
variation has a unique completion exactly when the whole residual matrix vanishes. -/
theorem linear_completion_iff (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock J I r).det ≠ 0) :
    (∀ a : I → K, ∃! v : Fin n → K, (∀ i : I, v i = a i) ∧ J *ᵥ v = 0) ↔
      residual J I r = 0 := by
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨v, hv, _⟩ := h (Pi.single i 1)
    have he := eq_completion_of_pivot J I r hB _ v hv.1
      (fun j ↦ congrFun hv.2 (r j))
    rw [he, mulVec_completion] at hv
    simpa only [zero_mulVec] using hv.2
  · intro h a
    refine ⟨completion J I r a, ⟨completion_initial J I r a, ?_⟩, ?_⟩
    · rw [mulVec_completion, h, zero_mulVec]
    · intro v hv
      exact eq_completion_of_pivot J I r hB a v hv.1 (fun j ↦ congrFun hv.2 (r j))

/-- The actual formal Jacobian of the stated face polynomials at the stated background. -/
def jacobian (faces : Fin m → MvPolynomial (Fin n) K) (background : Fin n → K) :
    Matrix (Fin m) (Fin n) K :=
  fun j i ↦ MvPolynomial.eval background (MvPolynomial.pderiv i (faces j))

/-- The original formal face linearizations are exactly the kernel of this Jacobian. -/
theorem linearized_iff_mulVec_zero (faces : Fin m → MvPolynomial (Fin n) K)
    (background v : Fin n → K) :
    (∀ j, LinearizedRelation (faces j) background v) ↔ jacobian faces background *ᵥ v = 0 :=
  ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- Literal translation of the existing obligation, including its quantifier over all
prescribed data. Values prescribed outside the initial set impose no condition. -/
theorem obligation_iff_linearCompletion (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (background : Fin n → K) :
    PotentialTangentCompletionObligation faces I background ↔
      ∀ a : I → K, ∃! v : Fin n → K,
        (∀ i : I, v i = a i) ∧ jacobian faces background *ᵥ v = 0 := by
  constructor
  · intro h a
    obtain ⟨v, hv, hu⟩ := h (assemble I a 0)
    refine ⟨v, ⟨?_, (linearized_iff_mulVec_zero faces background v).mp hv.2⟩, ?_⟩
    · intro i
      simpa using hv.1 i i.property
    · intro w hw
      apply hu w
      refine ⟨?_, (linearized_iff_mulVec_zero faces background w).mpr hw.2⟩
      intro i hi
      simpa [assemble, hi] using hw.1 ⟨i, hi⟩
  · intro h prescribed
    obtain ⟨v, hv, hu⟩ := h (fun i ↦ prescribed i)
    refine ⟨v, ⟨fun i hi ↦ hv.1 ⟨i, hi⟩,
      (linearized_iff_mulVec_zero faces background v).mpr hv.2⟩, ?_⟩
    intro w hw
    exact hu w ⟨fun i ↦ hw.1 i i.property,
      (linearized_iff_mulVec_zero faces background w).mp hw.2⟩

/-- Sharp criterion for the original finite tangent-completion obligation on a specified
Jacobian pivot chart. Empty initial and unknown sets are included. No nonlinear background
equation or analytic hypothesis is implicit in this linear statement. -/
theorem tangentCompletion_iff (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (background : Fin n → K) (r : {i // i ∉ I} → Fin m)
    (hB : (pivotBlock (jacobian faces background) I r).det ≠ 0) :
    PotentialTangentCompletionObligation faces I background ↔
      residual (jacobian faces background) I r = 0 := by
  rw [obligation_iff_linearCompletion, linear_completion_iff _ I r hB]

/-- The explicit pivot solution satisfies all original formal face equations exactly when
the residual annihilates its prescribed initial variation. -/
theorem completion_linearized_iff (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (background : Fin n → K) (r : {i // i ∉ I} → Fin m) (a : I → K) :
    (∀ j, LinearizedRelation (faces j) background
      (completion (jacobian faces background) I r a)) ↔
      residual (jacobian faces background) I r *ᵥ a = 0 := by
  rw [linearized_iff_mulVec_zero, mulVec_completion]

open MvPolynomial
/-- The first coordinate is prescribed in the finite nonlinear controls. -/
def firstInitial (k : ℕ) : Set (Fin (k + 1)) := {0}


/-- An overdetermined nonlinear control: the third equation follows from the first two. -/
def chainFaces : Fin 3 → MvPolynomial (Fin 3) K :=
  ![X 1 - X 0 ^ 2, X 2 - X 1 ^ 2, X 2 - X 0 ^ 4]

def _p_TrackT_TangentCompletionJacobian_nonzeroFinEquiv (k : ℕ) :
    Fin k ≃ {i : Fin (k + 1) // i ∉ firstInitial k} := finSuccAboveEquiv 0

private theorem nonzeroFinEquiv_apply (k : ℕ) (i : Fin k) :
    ((_p_TrackT_TangentCompletionJacobian_nonzeroFinEquiv k) i : Fin (k + 1)) = i.succ := rfl

/-- The two pivot rows for the chain control are the first two equations. -/
def chainPivot (i : {i : Fin 3 // i ∉ firstInitial 2}) : Fin 3 :=
  ((_p_TrackT_TangentCompletionJacobian_nonzeroFinEquiv 2).symm i).castSucc

/-- The chain background satisfies all three original nonlinear equations. -/
theorem chain_background (t : K) : ∀ j, eval ![t, t ^ 2, t ^ 4] (chainFaces j) = 0 := by
  intro j
  fin_cases j <;> simp [chainFaces]
  ring

private theorem chain_jacobian (t : K) :
    jacobian chainFaces ![t, t ^ 2, t ^ 4] =
      !![-2 * t, 1, 0; 0, -2 * t ^ 2, 1; -4 * t ^ 3, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, chainFaces, pderiv_pow, Pi.single_apply]

/-- This chain has a nonsingular chosen pivot at every scalar background, in every field. -/
theorem chain_pivot_det (t : K) :
    (pivotBlock (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2) chainPivot).det = 1 := by
  have hd := det_submatrix_equiv_self (_p_TrackT_TangentCompletionJacobian_nonzeroFinEquiv 2)
    (pivotBlock (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2) chainPivot)
  apply hd.symm.trans
  rw [det_fin_two]
  simp only [submatrix_apply, pivotBlock, chainPivot, Equiv.symm_apply_apply]
  simp [chain_jacobian, nonzeroFinEquiv_apply]

private theorem chain_variation (t η : K) :
    (∀ i : firstInitial 2, (![η, 2 * t * η, 4 * t ^ 3 * η] : Fin 3 → K) i = η) ∧
      jacobian chainFaces ![t, t ^ 2, t ^ 4] *ᵥ ![η, 2 * t * η, 4 * t ^ 3 * η] = 0 := by
  constructor
  · intro i
    have hi : (i : Fin 3) = 0 := i.property
    simp [hi]
  · ext j
    fin_cases j <;> simp [chain_jacobian, mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-- The abstract pivot formula recovers the literal derivative of the nonlinear chain. -/
theorem chain_completion_formula (t η : K) :
    completion (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2) chainPivot (fun _ ↦ η) =
      ![η, 2 * t * η, 4 * t ^ 3 * η] := by
  exact (eq_completion_of_pivot (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2) chainPivot
    ((chain_pivot_det t).trans_ne one_ne_zero) (fun _ ↦ η) ![η, 2 * t * η, 4 * t ^ 3 * η]
    (chain_variation t η).1 (fun j ↦ congrFun (chain_variation t η).2 (chainPivot j))).symm

/-- The redundant third chain equation imposes no extra tangent constraint. -/
theorem chain_residual_zero (t : K) :
    residual (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2) chainPivot = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have ha : Pi.single i (1 : K) = (fun _ : firstInitial 2 ↦ (1 : K)) := by
    funext j
    have hji : j = i := Subtype.ext (j.property.trans i.property.symm)
    simp [hji]
  rw [ha, zero_mulVec]
  calc
    _ = jacobian chainFaces ![t, t ^ 2, t ^ 4] *ᵥ
        completion (jacobian chainFaces ![t, t ^ 2, t ^ 4])
          (firstInitial 2) chainPivot (fun _ ↦ 1) :=
      (mulVec_completion (jacobian chainFaces ![t, t ^ 2, t ^ 4]) (firstInitial 2)
        chainPivot (fun _ ↦ 1)).symm
    _ = 0 := by rw [chain_completion_formula]; exact (chain_variation t 1).2

/-- Nonvacuity on an overdetermined nonlinear system, with all three original linearizations. -/
theorem chain_tangentCompletion (t : K) :
    PotentialTangentCompletionObligation chainFaces (firstInitial 2) ![t, t ^ 2, t ^ 4] := by
  exact (tangentCompletion_iff chainFaces (firstInitial 2) ![t, t ^ 2, t ^ 4] chainPivot
    ((chain_pivot_det t).trans_ne one_ne_zero)).mpr (chain_residual_zero t)

/-- An invertible first pivot can coexist with an incompatible additional equation. -/
def incompatibleFaces : Fin 2 → MvPolynomial (Fin 2) K := ![X 1 - X 0 ^ 2, X 1 - X 0]

/-- The first equation supplies the sole unknown-variable pivot in the negative control. -/
def incompatiblePivot (_ : {i : Fin 2 // i ∉ firstInitial 1}) : Fin 2 := 0

private theorem incompatible_jacobian :
    jacobian (incompatibleFaces (K := K)) 0 = !![0, 1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, incompatibleFaces, pderiv_pow, Pi.single_apply]

private theorem incompatible_pivot_det :
    (pivotBlock (jacobian (incompatibleFaces (K := K)) 0)
      (firstInitial 1) incompatiblePivot).det = 1 := by
  have hd := det_submatrix_equiv_self (_p_TrackT_TangentCompletionJacobian_nonzeroFinEquiv 1)
    (pivotBlock (jacobian (incompatibleFaces (K := K)) 0)
      (firstInitial 1) incompatiblePivot)
  apply hd.symm.trans
  rw [det_fin_one]
  simp [submatrix_apply, pivotBlock, incompatiblePivot, incompatible_jacobian,
    nonzeroFinEquiv_apply]

private theorem incompatible_no_completion :
    ¬ PotentialTangentCompletionObligation (incompatibleFaces (K := K)) (firstInitial 1) 0 := by
  intro h
  obtain ⟨v, hv, _⟩ := h ![1, 0]
  have hi : v 0 = 1 := hv.1 0 (by simp [firstInitial])
  have he := (linearized_iff_mulVec_zero incompatibleFaces 0 v).mp hv.2
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [incompatible_jacobian, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1
  simp [hi, h0] at h1

/-- All nonlinear equations hold at zero and the chosen pivot determinant is one, but the
nonzero residual forbids the original tangent-completion obligation. Invertibility of the
pivot alone is therefore insufficient, even at an actual nonlinear solution. -/
theorem incompatible_control :
    (∀ j, eval (0 : Fin 2 → K) (incompatibleFaces j) = 0) ∧
      (pivotBlock (jacobian (incompatibleFaces (K := K)) 0)
        (firstInitial 1) incompatiblePivot).det = 1 ∧
      residual (jacobian (incompatibleFaces (K := K)) 0)
        (firstInitial 1) incompatiblePivot ≠ 0 ∧
      ¬ PotentialTangentCompletionObligation (incompatibleFaces (K := K)) (firstInitial 1) 0 := by
  refine ⟨?_, incompatible_pivot_det, ?_, incompatible_no_completion⟩
  · intro j
    fin_cases j <;> simp [incompatibleFaces]
  · intro hr
    exact incompatible_no_completion
      ((tangentCompletion_iff incompatibleFaces (firstInitial 1) 0 incompatiblePivot
        (incompatible_pivot_det.trans_ne one_ne_zero)).mpr hr)

end IntegrableSystems.Simplex.TrackT.TangentCompletionJacobian
