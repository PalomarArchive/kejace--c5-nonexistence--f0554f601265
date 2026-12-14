module

public import IntegrableSystems.BHCC.ConstantGradient
public import IntegrableSystems.BHCC.LayeredBackground
public import IntegrableSystems.BHCC.AffineExclusion
public import IntegrableSystems.BHCC.GenericUniqueSolvability

/-!
# Shared definitions and interfaces for the quadratic O1 classification

This module defines the shared vocabulary for the symmetry-free classification of
irreducible, full-support, multiaffine quadrics on the ordered four-cube satisfying
original `Consistent5`, together with the two explicit certificate-backed `Prop`
interfaces:

* `QuadricRegConstRootHyp K` (`RQ`): every irreducible, full-support, consistent
  multiaffine quadric with a regular constant root is affine (`totalDegree ≤ 1`).
* `QuadricTwoStepHyp K` (`TWO`): every consistent multiaffine quadric whose
  Hamming-layer polynomial has the normalized two-step shifted-product form admits a
  regular proportional-gradient layered pair.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section BasicDefs

variable {K : Type*} [Field K]

/-- Every one of the sixteen four-cube variables appears with degree at most one. -/
def IsMultiAffine (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ v : Vertex 4, P.degreeOf v ≤ 1

/-- Every one of the sixteen four-cube variables appears in `P`. -/
def FullSupport (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ v : Vertex 4, v ∈ P.vars

/-- A multiaffine polynomial of total degree at most two on the four-cube. -/
def IsQuadric (P : MvPolynomial (Vertex 4) K) : Prop :=
  IsMultiAffine P ∧ P.totalDegree ≤ 2

/-- An affine polynomial on the four-cube (total degree at most one). -/
def IsAffine (P : MvPolynomial (Vertex 4) K) : Prop :=
  P.totalDegree ≤ 1

/-- The bundled hypotheses of the symmetry-free quadratic O1 classification. -/
structure QuadricCandidate (P : MvPolynomial (Vertex 4) K) : Prop where
  irreducible : Irreducible P
  fullSupport : FullSupport P
  multiAffine : IsMultiAffine P
  degLeTwo : P.totalDegree ≤ 2
  consistent : Consistent5 (polyFn P)

theorem QuadricCandidate.isQuadric {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) : IsQuadric P :=
  ⟨h.multiAffine, h.degLeTwo⟩

/-- The all-false (bottom) corner of the four-cube. -/
def bot4V : Vertex 4 := fun _ ↦ false

/-- Bitwise complement of a cube vertex (`v ↦ T \ v`). -/
def vertexComplement {n : ℕ} (v : Vertex n) : Vertex n := fun i ↦ !v i

@[simp] theorem vertexComplement_involutive {n : ℕ} (v : Vertex n) :
    vertexComplement (vertexComplement v) = v := by
  funext i; simp [vertexComplement]

/-- Bitwise complementation as an involution equivalence on `Vertex n`. -/
def complementEquiv (n : ℕ) : Vertex n ≃ Vertex n where
  toFun := vertexComplement
  invFun := vertexComplement
  left_inv := vertexComplement_involutive
  right_inv := vertexComplement_involutive

@[simp] theorem vertexComplement_bot4V : vertexComplement bot4V = top4V := by
  funext i; rfl

@[simp] theorem vertexComplement_top4V : vertexComplement top4V = bot4V := by
  funext i; rfl

theorem weight_vertexComplement {n : ℕ} (v : Vertex n) :
    weight (vertexComplement v) + weight v = n := by
  simp only [weight, vertexComplement, Bool.not_eq_true']
  have h1 : (Finset.univ.filter fun i : Fin n ↦ v i = false) =
      (Finset.univ.filter fun i : Fin n ↦ v i = true)ᶜ := by
    ext i; simp
  rw [h1, Finset.card_compl, Fintype.card_fin]
  exact Nat.sub_add_cancel (Cube.CountingCompletion.weight_le v)

/-- The corner-reversed polynomial `P^ρ(u) = P(u_{T \ v})`. -/
noncomputable def complementPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  rename vertexComplement P

@[simp] theorem complementPoly_involutive (P : MvPolynomial (Vertex 4) K) :
    complementPoly (complementPoly P) = P := by
  rw [complementPoly, complementPoly, rename_rename]
  have hid : (vertexComplement (n := 4)) ∘ vertexComplement = id := by
    funext v; exact vertexComplement_involutive v
  rw [hid, rename_id]
  rfl

theorem eval_complementPoly (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (complementPoly P) = eval (fun v ↦ f (vertexComplement v)) P := by
  rw [complementPoly, eval_rename]; rfl

theorem polyFn_complementPoly (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    polyFn (complementPoly P) f = polyFn P (fun v ↦ f (vertexComplement v)) :=
  eval_complementPoly P f

theorem pderiv_complementPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (complementPoly P) = complementPoly (pderiv (vertexComplement v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [complementPoly]
  | add p q hp hq =>
    simp only [complementPoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p w ih =>
    simp only [complementPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X] at ih ⊢
    rw [ih]
    have hiff : v = vertexComplement w ↔ vertexComplement v = w :=
      ⟨fun h ↦ by rw [h, vertexComplement_involutive],
       fun h ↦ by rw [← h, vertexComplement_involutive]⟩
    by_cases hw : v = vertexComplement w
    · simp [hw]
    · simp [hw, mt hiff.mpr hw]

theorem degreeOf_complementPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (complementPoly P).degreeOf v = P.degreeOf (vertexComplement v) := by
  have h := degreeOf_rename_of_injective (p := P) (complementEquiv 4).injective (vertexComplement v)
  change (complementPoly P).degreeOf (vertexComplement (vertexComplement v)) =
    P.degreeOf (vertexComplement v) at h
  rwa [vertexComplement_involutive] at h

theorem isMultiAffine_complementPoly {P : MvPolynomial (Vertex 4) K} (h : IsMultiAffine P) :
    IsMultiAffine (complementPoly P) := fun v ↦ by
  rw [degreeOf_complementPoly]; exact h _

theorem totalDegree_complementPoly (P : MvPolynomial (Vertex 4) K) :
    (complementPoly P).totalDegree = P.totalDegree := by
  apply le_antisymm
  · exact totalDegree_rename_le vertexComplement P
  · have h := totalDegree_rename_le vertexComplement (complementPoly P)
    change (complementPoly (complementPoly P)).totalDegree ≤ (complementPoly P).totalDegree at h
    rwa [complementPoly_involutive] at h

theorem isQuadric_complementPoly {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    IsQuadric (complementPoly P) :=
  ⟨isMultiAffine_complementPoly h.1, by rw [totalDegree_complementPoly]; exact h.2⟩

theorem isAffine_complementPoly_iff (P : MvPolynomial (Vertex 4) K) :
    IsAffine (complementPoly P) ↔ IsAffine P := by
  simp [IsAffine, totalDegree_complementPoly]

theorem irreducible_complementPoly {P : MvPolynomial (Vertex 4) K} (h : Irreducible P) :
    Irreducible (complementPoly P) :=
  h.map (renameEquiv K (complementEquiv 4)).toMulEquiv

theorem fullSupport_complementPoly {P : MvPolynomial (Vertex 4) K} (h : FullSupport P) :
    FullSupport (complementPoly P) := fun v ↦ by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_complementPoly]
  exact mem_vars_iff_degreeOf_ne_zero.mp (h (vertexComplement v))

/-! ### Affine polynomial bridge and nonzero scalar rescaling -/

/-- Constant, linear, and off-diagonal quadratic coefficients of a four-cube polynomial. -/
noncomputable def constCoeff (P : MvPolynomial (Vertex 4) K) : K :=
  P.coeff 0

noncomputable def linCoeff (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : K :=
  P.coeff (Finsupp.single v 1)

noncomputable def quadCoeff (P : MvPolynomial (Vertex 4) K) (u v : Vertex 4) : K :=
  if u = v then 0 else P.coeff (Finsupp.single u 1 + Finsupp.single v 1)

/-- The four top/triple quadratic couplings `r_n = q_{T, T \ {n}}`. -/
noncomputable def rCoeff (P : MvPolynomial (Vertex 4) K) (n : Fin 4) : K :=
  quadCoeff P top4V (lagW3 n)

theorem quadCoeff_symm (P : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff P u v = quadCoeff P v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp [quadCoeff, h, h', add_comm]

theorem quadCoeff_self (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    quadCoeff P v v = 0 := by
  simp [quadCoeff]

private theorem single_one_ne_zero {σ : Type*} (v : σ) :
    (Finsupp.single v (1 : ℕ)) ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

private theorem coeff_finset_sum {ι σ : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial σ K) (d : σ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- Any polynomial of total degree at most one is literally an `affinePoly4`. -/
theorem eq_affinePoly4_of_isAffine {P : MvPolynomial (Vertex 4) K} (h : IsAffine P) :
    P = affinePoly4 (constCoeff P) (linCoeff P) := by
  classical
  ext (d : Vertex 4 →₀ ℕ)
  have hcoeff_aff : (affinePoly4 (constCoeff P) (linCoeff P)).coeff d =
      (if 0 = d then constCoeff P else 0) +
        ∑ w : Vertex 4, linCoeff P w * (if Finsupp.single w 1 = d then 1 else 0) := by
    rw [affinePoly4, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
  rw [hcoeff_aff]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [ite_true]
    rw [Finset.sum_eq_zero, add_zero]
    · rfl
    · intro w _
      have hne : Finsupp.single w (1 : ℕ) ≠ 0 := single_one_ne_zero w
      simp [hne]
  · have hsum : d.sum (fun _ e ↦ e) ≤ 1 → ∃ v, d = Finsupp.single v 1 := by
      intro hle
      obtain ⟨v, hv⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
      have hv_pos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hv_le : d v ≤ d.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) hv
      have hv_eq : d v = 1 := by omega
      have hother : ∀ w ≠ v, d w = 0 := by
        intro w hw
        by_contra hwnz
        have hwmem : w ∈ d.support := Finsupp.mem_support_iff.mpr hwnz
        have hpair : d v + d w ≤ d.sum (fun _ e ↦ e) :=
          Finset.add_le_sum (s := d.support) (f := fun u ↦ d u)
            (fun _ _ ↦ Nat.zero_le _) hv hwmem hw.symm
        omega
      refine ⟨v, ?_⟩
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [hv_eq]
      · simp [hwv, hother w hwv]
    have h0ne : (0 : Vertex 4 →₀ ℕ) ≠ d := Ne.symm hd0
    simp only [h0ne, ite_false, zero_add]
    by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
    · obtain ⟨v, rfl⟩ := hsum hle
      rw [Finset.sum_eq_single v]
      · simp [linCoeff]
      · intro w _ hwv
        have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun heq ↦ by
          have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) heq
          rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at h1
          exact zero_ne_one h1
        simp [hne]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · have hdP : P.coeff d = 0 := by
        by_contra hne
        have hmem : d ∈ P.support := mem_support_iff.mpr hne
        have hle' : d.sum (fun _ e ↦ e) ≤ P.totalDegree := le_totalDegree hmem
        exact hle (hle'.trans h)
      rw [hdP]
      symm
      apply Finset.sum_eq_zero
      intro w _
      have hne : Finsupp.single w (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
      simp [hne]

theorem exists_affinePoly4_of_isAffine {P : MvPolynomial (Vertex 4) K} (h : IsAffine P) :
    ∃ (c : K) (l : Vertex 4 → K), ∀ f, polyFn P f = c + ∑ v, l v * f v := by
  refine ⟨constCoeff P, linCoeff P, fun f ↦ ?_⟩
  have hP := eq_affinePoly4_of_isAffine h
  rw [← polyFn_affinePoly4, ← hP]

/-- For any multiaffine quadric, its partial derivative is explicit in terms of
`linCoeff` and `quadCoeff`. -/
theorem pderiv_eq_of_isQuadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (v : Vertex 4) :
    pderiv v P = C (linCoeff P v) + ∑ w : Vertex 4, C (quadCoeff P v w) * X w := by
  classical
  ext (d : Vertex 4 →₀ ℕ)
  rw [coeff_pderiv]
  have hcoeff_rhs : (C (linCoeff P v) + ∑ w : Vertex 4, C (quadCoeff P v w) * X w).coeff d =
      (if 0 = d then linCoeff P v else 0) +
        ∑ w : Vertex 4, quadCoeff P v w * (if Finsupp.single w 1 = d then 1 else 0) := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
  rw [hcoeff_rhs]
  have h1 : P.coeff (d + Finsupp.single v 1) ≠ 0 →
      (d v = 0 ∧ d.sum (fun _ e ↦ e) ≤ 1) := by
    intro hne
    have hmem : d + Finsupp.single v 1 ∈ P.support := mem_support_iff.mpr hne
    have hdv : (d + Finsupp.single v 1 : Vertex 4 →₀ ℕ) v ≤ 1 :=
      (monomial_le_degreeOf v hmem).trans (h.1 v)
    have hdv0 : d v = 0 := by
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hdv
      omega
    have htot : (d + Finsupp.single v 1).sum (fun _ e ↦ e) ≤ 2 :=
      (le_totalDegree hmem).trans h.2
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl] at htot
    exact ⟨hdv0, by omega⟩
  by_cases hd0 : d = 0
  · subst hd0
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
      mul_one, ite_true]
    rw [Finset.sum_eq_zero, add_zero]
    · rfl
    · intro w _
      have hne : Finsupp.single w (1 : ℕ) ≠ 0 := single_one_ne_zero w
      simp [hne]
  · have h0ne : (0 : Vertex 4 →₀ ℕ) ≠ d := Ne.symm hd0
    simp only [h0ne, ite_false, zero_add]
    by_cases hle : d v = 0 ∧ d.sum (fun _ e ↦ e) ≤ 1
    · obtain ⟨w, hw⟩ : ∃ w, d = Finsupp.single w 1 := by
        obtain ⟨w, hwm⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
        have hwpos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
        have hwle : d w ≤ d.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hwm
        have hweq : d w = 1 := by omega
        refine ⟨w, ?_⟩
        ext u
        by_cases huw : u = w
        · subst u; rw [hweq, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne huw]
          by_contra hunz
          have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
          have hpair : d w + d u ≤ d.sum (fun _ e ↦ e) :=
            Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
              (fun _ _ ↦ Nat.zero_le _) hwm hum (Ne.symm huw)
          have hupos : 0 < d u := Nat.pos_of_ne_zero hunz
          omega
      subst hw
      have hwv : v ≠ w := by
        intro hEq; subst hEq
        have := hle.1; simp at this
      have hdv0 : (Finsupp.single w (1 : ℕ)) v = 0 := Finsupp.single_eq_of_ne hwv
      rw [hdv0]
      simp only [Nat.cast_zero, zero_add, mul_one]
      rw [Finset.sum_eq_single w]
      · simp [quadCoeff, hwv, add_comm]
      · intro u _ huw
        have hne : Finsupp.single u (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦ by
          have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) heq
          rw [Finsupp.single_eq_of_ne (Ne.symm huw), Finsupp.single_eq_same] at h1
          exact zero_ne_one h1
        simp [hne]
      · intro hw'; exact absurd (Finset.mem_univ w) hw'
    · have hzero : P.coeff (d + Finsupp.single v 1) = 0 := by
        by_contra hne
        exact hle (h1 hne)
      rw [hzero, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro w _
      by_cases hdw : Finsupp.single w 1 = d
      · subst hdw
        have hvw : v = w := by
          by_contra hne
          apply hle
          exact ⟨Finsupp.single_eq_of_ne hne, by simp⟩
        subst hvw
        simp [quadCoeff]
      · simp [hdw]

/-- Nonzero scalar rescaling preserves `Consistent5`. -/
theorem consistent5_C_mul {P : MvPolynomial (Vertex 4) K} {s : K} (hs : s ≠ 0)
    (hc : Consistent5 (polyFn P)) : Consistent5 (polyFn (C s * P)) := by
  obtain ⟨h, hne, hcons⟩ := hc
  refine ⟨h, hne, fun p a ha ↦ ?_⟩
  have heq : equation (polyFn (C s * P)) = equation (polyFn P) := by
    funext _ f
    simp [equation, polyFn, hs]
  rw [heq]
  exact hcons p a ha

theorem isMultiAffine_C_mul {P : MvPolynomial (Vertex 4) K} (s : K) (h : IsMultiAffine P) :
    IsMultiAffine (C s * P) := fun v ↦
  (degreeOf_mul_le v (C s) P).trans (by simpa [degreeOf_C] using h v)

theorem totalDegree_C_mul_le {σ : Type*} (s : K) (P : MvPolynomial σ K) :
    (C s * P).totalDegree ≤ P.totalDegree :=
  (totalDegree_mul (C s) P).trans (by simp)

theorem totalDegree_C_mul {σ : Type*} {s : K} (hs : s ≠ 0) (P : MvPolynomial σ K) :
    (C s * P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_C_mul_le s P)
  have h1 := totalDegree_C_mul_le s⁻¹ (C s * P)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at h1

theorem isAffine_C_mul_iff {s : K} (hs : s ≠ 0) (P : MvPolynomial (Vertex 4) K) :
    IsAffine (C s * P) ↔ IsAffine P := by
  simp [IsAffine, totalDegree_C_mul hs]

theorem quadricCandidate_C_mul {P : MvPolynomial (Vertex 4) K} {s : K} (hs : s ≠ 0)
    (h : QuadricCandidate P) : QuadricCandidate (C s * P) where
  irreducible := by
    have hu : Associated (C s * P) P := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 s⁻¹ (inv_ne_zero hs)), ?_⟩
      show (C s * P) * C s⁻¹ = P
      rw [mul_comm (C s) P, mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
    exact hu.irreducible_iff.mpr h.irreducible
  fullSupport := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hdeg : (C s * P).degreeOf v = P.degreeOf v := by
      have hne : C s ≠ (0 : MvPolynomial (Vertex 4) K) := by simp [hs]
      have hPne : P ≠ 0 := h.irreducible.ne_zero
      rw [degreeOf_mul_eq hne hPne, degreeOf_C, zero_add]
    rw [hdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport v)
  multiAffine := isMultiAffine_C_mul s h.multiAffine
  degLeTwo := (totalDegree_C_mul_le s P).trans h.degLeTwo
  consistent := consistent5_C_mul hs h.consistent

/-! ### Hamming-layer polynomial `F(x₀, x₁, x₂, x₃, y)` and `α, β, γ, δ, A, B, Δ` -/

/-- Map each four-cube vertex to its Hamming weight in `Fin 5`. -/
def weightFin5 (v : Vertex 4) : Fin 5 :=
  ⟨weight v, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)⟩

@[simp] theorem weightFin5_bot4V : weightFin5 bot4V = 0 := by
  ext; simp [weightFin5, bot4V, weight]

@[simp] theorem weightFin5_top4V : weightFin5 top4V = 4 := by
  ext; simp [weightFin5, top4V, weight]

theorem weightFin5_vertexComplement (v : Vertex 4) :
    weightFin5 (vertexComplement v) = (weightFin5 v).rev := by
  ext
  have h := weight_vertexComplement v
  simp only [weightFin5, Fin.val_rev]
  omega

/-- The Hamming-layer restriction `F(x₀, x₁, x₂, x₃, x₄) = P(X_v = x_{|v|})`. -/
noncomputable def layerPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 5) K :=
  rename weightFin5 P

theorem eval_layerPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 5 → K) :
    eval x (layerPoly P) = eval (fun v ↦ x (weightFin5 v)) P := by
  rw [layerPoly, eval_rename]; rfl

theorem layerPoly_C_mul (s : K) (P : MvPolynomial (Vertex 4) K) :
    layerPoly (C s * P) = C s * layerPoly P := by
  simp [layerPoly]

theorem layerPoly_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerPoly (complementPoly P) = rename Fin.rev (layerPoly P) := by
  simp only [layerPoly, complementPoly, rename_rename]
  congr 2
  funext v
  exact weightFin5_vertexComplement v

/-- Embed the three middle variables `(x₁, x₂, x₃)` into `Fin 5` as `(1, 2, 3)`. -/
def midToFin5 (i : Fin 3) : Fin 5 := i.succ.castSucc

/-- Specialization map sending `0 ↦ x0`, `4 ↦ x4`, and middle indices `1, 2, 3` to `X 0, X 1, X 2`. -/
noncomputable def embedMid (x0 x4 : K) : Fin 5 → MvPolynomial (Fin 3) K
  | ⟨0, _⟩ => C x0
  | ⟨1, _⟩ => X 0
  | ⟨2, _⟩ => X 1
  | ⟨3, _⟩ => X 2
  | ⟨4, _⟩ => C x4

/-- The scalar endpoint coupling `α = q_{∅, T}` in `F = α x₀ y + β x₀ + γ y + δ`. -/
noncomputable def layerAlpha (P : MvPolynomial (Vertex 4) K) : K :=
  quadCoeff P bot4V top4V

/-- The polynomial `δ(x₁, x₂, x₃) = F(0, x₁, x₂, x₃, 0)`. -/
noncomputable def layerDelta (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 0 0) (layerPoly P)

/-- The polynomial `β(x₁, x₂, x₃) = F(1, x₁, x₂, x₃, 0) - δ`. -/
noncomputable def layerBeta (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 1 0) (layerPoly P) - layerDelta P

/-- The polynomial `γ(x₁, x₂, x₃) = F(0, x₁, x₂, x₃, 1) - δ`. -/
noncomputable def layerGamma (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 0 1) (layerPoly P) - layerDelta P

/-- The top solving slope `A(x₀, x₁, x₂, x₃) = α x₀ + γ(x₁, x₂, x₃)` on layers. -/
noncomputable def layerA (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  C (layerAlpha P) * X 0 + rename Fin.succ (layerGamma P)

/-- The top constant term `B(x₀, x₁, x₂, x₃) = β(x₁, x₂, x₃) x₀ + δ(x₁, x₂, x₃)` on layers. -/
noncomputable def layerB (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (layerBeta P) * X 0 + rename Fin.succ (layerDelta P)

/-- The layer discriminant `Δ(x₁, x₂, x₃) = α δ - β γ`. -/
noncomputable def layerDisc (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  C (layerAlpha P) * layerDelta P - layerBeta P * layerGamma P

theorem eval_layerDelta (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (layerDelta P) = eval ![0, m 0, m 1, m 2, 0] (layerPoly P) := by
  rw [layerDelta, eval_eval₂]
  have hid : (MvPolynomial.eval m).comp C = RingHom.id K := by ext x; simp
  change eval₂ ((MvPolynomial.eval m).comp C) _ (layerPoly P) = eval₂ (RingHom.id K) _ (layerPoly P)
  rw [hid]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid]

theorem eval_layerBeta (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (layerBeta P) =
      eval ![1, m 0, m 1, m 2, 0] (layerPoly P) - eval ![0, m 0, m 1, m 2, 0] (layerPoly P) := by
  rw [layerBeta, map_sub, eval_layerDelta, eval_eval₂]
  congr 1
  have hid : (MvPolynomial.eval m).comp C = RingHom.id K := by ext x; simp
  change eval₂ ((MvPolynomial.eval m).comp C) _ (layerPoly P) = eval₂ (RingHom.id K) _ (layerPoly P)
  rw [hid]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid]

theorem eval_layerGamma (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (layerGamma P) =
      eval ![0, m 0, m 1, m 2, 1] (layerPoly P) - eval ![0, m 0, m 1, m 2, 0] (layerPoly P) := by
  rw [layerGamma, map_sub, eval_layerDelta, eval_eval₂]
  congr 1
  have hid : (MvPolynomial.eval m).comp C = RingHom.id K := by ext x; simp
  change eval₂ ((MvPolynomial.eval m).comp C) _ (layerPoly P) = eval₂ (RingHom.id K) _ (layerPoly P)
  rw [hid]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid]

theorem layerAlpha_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerAlpha (complementPoly P) = layerAlpha P := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  simp only [layerAlpha, quadCoeff, hne, ite_false]
  rw [complementPoly]
  have h1 : (rename vertexComplement P).coeff (Finsupp.single bot4V 1 + Finsupp.single top4V 1) =
      P.coeff (Finsupp.single top4V 1 + Finsupp.single bot4V 1) := by
    have hmap : Finsupp.mapDomain vertexComplement
        (Finsupp.single top4V 1 + Finsupp.single bot4V 1) =
        Finsupp.single bot4V 1 + Finsupp.single top4V 1 := by
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [← hmap, coeff_rename_mapDomain vertexComplement (complementEquiv 4).injective]
  rw [h1, add_comm]

theorem layerDelta_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerDelta (complementPoly P) = rename Fin.rev (layerDelta P) := by
  rw [layerDelta, layerDelta, layerPoly_complementPoly, eval₂_rename]
  have hr : rename (Fin.rev : Fin 3 → Fin 3) (eval₂ C (embedMid 0 0) (layerPoly P)) =
      eval₂ ((rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C)
        (rename (Fin.rev : Fin 3 → Fin 3) ∘ embedMid 0 0) (layerPoly P) :=
    hom_eval₂ (layerPoly P) C (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom (embedMid 0 0)
  rw [hr]
  have hc : (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C = C := by ext x; simp
  rw [hc]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid, Fin.rev]

theorem layerBeta_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerBeta (complementPoly P) = rename Fin.rev (layerGamma P) := by
  simp only [layerBeta, layerGamma, layerDelta_complementPoly, map_sub]
  congr 1
  rw [layerPoly_complementPoly, eval₂_rename]
  have hr : rename (Fin.rev : Fin 3 → Fin 3) (eval₂ C (embedMid 0 1) (layerPoly P)) =
      eval₂ ((rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C)
        (rename (Fin.rev : Fin 3 → Fin 3) ∘ embedMid 0 1) (layerPoly P) :=
    hom_eval₂ (layerPoly P) C (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom (embedMid 0 1)
  rw [hr]
  have hc : (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C = C := by ext x; simp
  rw [hc]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid, Fin.rev]

theorem layerGamma_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerGamma (complementPoly P) = rename Fin.rev (layerBeta P) := by
  have h := congrArg (rename Fin.rev) (layerBeta_complementPoly (complementPoly P)).symm
  rw [complementPoly_involutive, rename_rename] at h
  have hid : (Fin.rev : Fin 3 → Fin 3) ∘ Fin.rev = id := by funext i; exact Fin.rev_rev i
  rw [hid, rename_id] at h
  exact h

theorem layerDisc_complementPoly (P : MvPolynomial (Vertex 4) K) :
    layerDisc (complementPoly P) = rename Fin.rev (layerDisc P) := by
  simp only [layerDisc, layerAlpha_complementPoly, layerDelta_complementPoly,
    layerBeta_complementPoly, layerGamma_complementPoly, map_sub, map_mul, rename_C, mul_comm]

theorem weightFin5_eq_zero_iff (v : Vertex 4) : weightFin5 v = 0 ↔ v = bot4V := by
  constructor
  · intro h
    have hw : weight v = 0 := congrArg Fin.val h
    funext i
    by_contra hi
    have htrue : v i = true := by cases hvi : v i <;> simp_all [bot4V]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by simp [htrue]
    have hpos : 0 < weight v := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · rintro rfl; exact weightFin5_bot4V

theorem weightFin5_eq_four_iff (v : Vertex 4) : weightFin5 v = 4 ↔ v = top4V := by
  constructor
  · intro h
    have hw : weight v = 4 := congrArg Fin.val h
    exact (Cube.CountingCompletion.weight_eq_dimension v).mp hw
  · rintro rfl; exact weightFin5_top4V

theorem mem_support_of_isQuadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    {m : Vertex 4 →₀ ℕ} (hm : m ∈ P.support) :
    m = 0 ∨ (∃ v, m = Finsupp.single v 1) ∨
      ∃ u v, u ≠ v ∧ m = Finsupp.single u 1 + Finsupp.single v 1 := by
  classical
  have hdeg : ∀ v, m v ≤ 1 := fun v ↦ (monomial_le_degreeOf v hm).trans (h.1 v)
  have htot : m.sum (fun _ e ↦ e) ≤ 2 := (le_totalDegree hm).trans h.2
  have hcard : m.support.card = m.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := hdeg v
    omega
  have hcard_le : m.support.card ≤ 2 := hcard ▸ htot
  rcases Nat.le_succ_iff.mp hcard_le with hle1 | hcard2
  · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
    · left
      have h0 : m.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      exact Finsupp.support_eq_empty.mp h0
    · right; left
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨v, ?_⟩
      ext w
      by_cases hw : w = v
      · subst w
        have hmem : v ∈ m.support := by rw [hv]; exact Finset.mem_singleton_self v
        have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hle := hdeg v
        simp [show m v = 1 by omega]
      · have hnot : w ∉ m.support := by rw [hv]; simp [hw]
        simp [hw, Finsupp.notMem_support_iff.mp hnot]
  · right; right
    obtain ⟨u, v, huv, hsup⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨u, v, huv, ?_⟩
    ext w
    by_cases hwu : w = u
    · subst w
      have hmem : u ∈ m.support := by rw [hsup]; simp
      have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have hle := hdeg u
      simp [huv, show m u = 1 by omega]
    · by_cases hwv : w = v
      · subst w
        have hmem : v ∈ m.support := by rw [hsup]; simp
        have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hle := hdeg v
        simp [Ne.symm huv, show m v = 1 by omega]
      · have hnot : w ∉ m.support := by rw [hsup]; simp [hwu, hwv]
        simp [hwu, hwv, Finsupp.notMem_support_iff.mp hnot]

/-- Helper induction principle for `IsQuadric P`: a `K`-linearly closed property (closed under
`0`, `+`, and `C c * ·`) holds for `P` once it holds on `1`, `X v`, and `X u * X v` (`u ≠ v`). -/
theorem quadric_linear_ind {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (Φ : MvPolynomial (Vertex 4) K → Prop)
    (h0 : Φ 0) (hadd : ∀ p q, Φ p → Φ q → Φ (p + q))
    (hsmul : ∀ (c : K) p, Φ p → Φ (C c * p))
    (h1 : Φ 1) (hX : ∀ v, Φ (X v)) (hXX : ∀ u v, u ≠ v → Φ (X u * X v)) :
    Φ P := by
  classical
  rw [P.as_sum]
  refine Finset.sum_induction _ Φ hadd h0 fun m hm ↦ ?_
  rcases mem_support_of_isQuadric h hm with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simpa [monomial_zero'] using hsmul (P.coeff 0) 1 h1
  · simpa [← C_mul_X_eq_monomial] using
      hsmul (P.coeff (Finsupp.single v 1)) (X v) (hX v)
  · have hmon : monomial (Finsupp.single u 1 + Finsupp.single v 1)
        (P.coeff (Finsupp.single u 1 + Finsupp.single v 1)) =
        C (P.coeff (Finsupp.single u 1 + Finsupp.single v 1)) * (X u * X v) := by
      rw [← mul_assoc, C_mul_X_eq_monomial, X, monomial_mul_monomial, mul_one]
    rw [hmon]
    exact hsmul _ _ (hXX u v huv)

/-! ### Linearity and exact decomposition of `layerAlpha, layerBeta, layerGamma, layerDelta` -/

theorem layerAlpha_zero : layerAlpha (0 : MvPolynomial (Vertex 4) K) = 0 := by
  simp [layerAlpha, quadCoeff]

theorem layerAlpha_add (P Q : MvPolynomial (Vertex 4) K) :
    layerAlpha (P + Q) = layerAlpha P + layerAlpha Q := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  simp [layerAlpha, quadCoeff, hne]

theorem layerAlpha_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerAlpha (C c * P) = c * layerAlpha P := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  simp [layerAlpha, quadCoeff, hne]

theorem layerDelta_zero : layerDelta (0 : MvPolynomial (Vertex 4) K) = 0 := by
  simp [layerDelta, layerPoly]

theorem layerDelta_add (P Q : MvPolynomial (Vertex 4) K) :
    layerDelta (P + Q) = layerDelta P + layerDelta Q := by
  simp [layerDelta, layerPoly]

theorem layerDelta_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerDelta (C c * P) = C c * layerDelta P := by
  simp [layerDelta, layerPoly]

theorem layerBeta_zero : layerBeta (0 : MvPolynomial (Vertex 4) K) = 0 := by
  simp [layerBeta, layerDelta, layerPoly]

theorem layerBeta_add (P Q : MvPolynomial (Vertex 4) K) :
    layerBeta (P + Q) = layerBeta P + layerBeta Q := by
  simp only [layerBeta, layerDelta_add, layerPoly, map_add, eval₂_add]; ring

theorem layerBeta_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerBeta (C c * P) = C c * layerBeta P := by
  simp only [layerBeta, layerDelta_C_mul, layerPoly, map_mul, rename_C, eval₂_mul, eval₂_C]; ring

theorem layerGamma_zero : layerGamma (0 : MvPolynomial (Vertex 4) K) = 0 := by
  simp [layerGamma, layerDelta, layerPoly]

theorem layerGamma_add (P Q : MvPolynomial (Vertex 4) K) :
    layerGamma (P + Q) = layerGamma P + layerGamma Q := by
  simp only [layerGamma, layerDelta_add, layerPoly, map_add, eval₂_add]; ring

theorem layerGamma_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerGamma (C c * P) = C c * layerGamma P := by
  simp only [layerGamma, layerDelta_C_mul, layerPoly, map_mul, rename_C, eval₂_mul, eval₂_C]; ring

theorem layerA_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerA (C c * P) = C c * layerA P := by
  simp only [layerA, layerAlpha_C_mul, layerGamma_C_mul, map_mul, rename_C]; ring

theorem layerB_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerB (C c * P) = C c * layerB P := by
  simp only [layerB, layerBeta_C_mul, layerDelta_C_mul, map_mul, rename_C]; ring

theorem layerDisc_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) :
    layerDisc (C c * P) = C (c * c) * layerDisc P := by
  simp only [layerDisc, layerAlpha_C_mul, layerDelta_C_mul, layerBeta_C_mul, layerGamma_C_mul,
    map_mul]
  ring

private theorem layerAlpha_one : layerAlpha (1 : MvPolynomial (Vertex 4) K) = 0 := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  have h0 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single bot4V 1 + Finsupp.single top4V 1 := by
    intro h; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f bot4V) h; simp [hne] at this
  simp [layerAlpha, quadCoeff, hne, coeff_one, h0]

private theorem layerAlpha_X (v : Vertex 4) : layerAlpha (X v : MvPolynomial (Vertex 4) K) = 0 := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  have hneq : Finsupp.single v 1 ≠ Finsupp.single bot4V 1 + Finsupp.single top4V 1 := by
    intro h
    have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
    rw [Finsupp.sum_single_index rfl,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
    omega
  simp [layerAlpha, quadCoeff, hne, coeff_X, hneq]

private theorem layerAlpha_X_mul_X {u v : Vertex 4} (huv : u ≠ v) :
    layerAlpha (X u * X v : MvPolynomial (Vertex 4) K) =
      if (u = bot4V ∧ v = top4V) ∨ (u = top4V ∧ v = bot4V) then 1 else 0 := by
  have hne : (bot4V : Vertex 4) ≠ top4V := by
    intro h; have := congrFun h 0; simp [bot4V, top4V] at this
  have hmon : (X u * X v : MvPolynomial (Vertex 4) K) =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  simp only [layerAlpha, quadCoeff, hne, ite_false, hmon, coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro heq
    have hbot := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f bot4V) heq
    have htop := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f top4V) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hne, Ne.symm hne,
      ite_false, add_zero, zero_add] at hbot htop
    by_cases hub : u = bot4V
    · subst hub
      have hvt : v = top4V := by
        by_contra hvt; simp [hne, hvt] at htop
      left; exact ⟨rfl, hvt⟩
    · have hvb : v = bot4V := by
        by_contra hvb; simp [hub, hvb] at hbot
      subst hvb
      have hut : u = top4V := by
        by_contra hut; simp [hut] at htop; exact hne htop
      right; exact ⟨hut, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private theorem layerDecomp_pair_aux (a b : Fin 5)
    (h00 : ¬(a = 0 ∧ b = 0)) (h44 : ¬(a = 4 ∧ b = 4)) :
    (X a * X b : MvPolynomial (Fin 5) K) =
      C (if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then (1 : K) else 0) * X 0 * X 4 +
      rename midToFin5 (embedMid 1 0 a * embedMid 1 0 b - embedMid 0 0 a * embedMid 0 0 b) * X 0 +
      rename midToFin5 (embedMid 0 1 a * embedMid 0 1 b - embedMid 0 0 a * embedMid 0 0 b) * X 4 +
      rename midToFin5 (embedMid 0 0 a * embedMid 0 0 b) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd ⟨rfl, rfl⟩ h00
    | exact absurd ⟨rfl, rfl⟩ h44
    | simp [embedMid, midToFin5, mul_comm]

/-- Exact decomposition `F = α x₀ x₄ + β x₀ + γ x₄ + δ` for any multiaffine quadric `P`. -/
theorem layerPoly_eq_decomp {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerPoly P =
      C (layerAlpha P) * X 0 * X 4 +
      rename midToFin5 (layerBeta P) * X 0 +
      rename midToFin5 (layerGamma P) * X 4 +
      rename midToFin5 (layerDelta P) := by
  refine quadric_linear_ind h (fun Q ↦
      layerPoly Q =
        C (layerAlpha Q) * X 0 * X 4 +
        rename midToFin5 (layerBeta Q) * X 0 +
        rename midToFin5 (layerGamma Q) * X 4 +
        rename midToFin5 (layerDelta Q)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [layerPoly, layerAlpha_zero, layerBeta_zero, layerGamma_zero, layerDelta_zero]
  · intro p q hp hq
    simp only [layerPoly, map_add, layerAlpha_add, layerBeta_add, layerGamma_add,
      layerDelta_add] at hp hq ⊢
    rw [hp, hq]; ring
  · intro c p hp
    simp only [layerPoly_C_mul, layerAlpha_C_mul, layerBeta_C_mul, layerGamma_C_mul,
      layerDelta_C_mul, map_mul, rename_C] at hp ⊢
    rw [hp]; ring
  · simp [layerPoly, layerAlpha_one, layerBeta, layerGamma, layerDelta]
  · intro v
    simp only [layerPoly, rename_X, layerAlpha_X, map_zero, zero_mul, zero_add,
      layerBeta, layerGamma, layerDelta, eval₂_X]
    generalize weightFin5 v = k
    fin_cases k <;> simp [embedMid, midToFin5]
  · intro u v huv
    rw [layerAlpha_X_mul_X (K := K) huv]
    have hcond : ((u = bot4V ∧ v = top4V) ∨ (u = top4V ∧ v = bot4V)) ↔
        ((weightFin5 u = 0 ∧ weightFin5 v = 4) ∨ (weightFin5 u = 4 ∧ weightFin5 v = 0)) := by
      simp only [weightFin5_eq_zero_iff, weightFin5_eq_four_iff]
    have h00 : ¬(weightFin5 u = 0 ∧ weightFin5 v = 0) := by
      rintro ⟨hu, hv⟩
      exact huv (((weightFin5_eq_zero_iff u).mp hu).trans ((weightFin5_eq_zero_iff v).mp hv).symm)
    have h44 : ¬(weightFin5 u = 4 ∧ weightFin5 v = 4) := by
      rintro ⟨hu, hv⟩
      exact huv (((weightFin5_eq_four_iff u).mp hu).trans ((weightFin5_eq_four_iff v).mp hv).symm)
    simp only [hcond, layerPoly, map_mul, rename_X, layerBeta, layerGamma, layerDelta,
      eval₂_mul, eval₂_X]
    rw [← map_mul (rename midToFin5)]
    exact layerDecomp_pair_aux (K := K) (weightFin5 u) (weightFin5 v) h00 h44

/-- Equivalent decomposition `F = A(x₀,x₁,x₂,x₃) * x₄ + B(x₀,x₁,x₂,x₃)`. -/
theorem layerPoly_eq_A_B {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerPoly P = rename Fin.castSucc (layerA P) * X 4 + rename Fin.castSucc (layerB P) := by
  rw [layerPoly_eq_decomp h]
  have hcomp : (Fin.castSucc : Fin 4 → Fin 5) ∘ (Fin.succ : Fin 3 → Fin 4) = midToFin5 := rfl
  simp only [layerA, layerB, map_add, map_mul, rename_C, rename_X, rename_rename, hcomp]
  have h0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
  rw [h0]
  ring

theorem totalDegree_layerBeta_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (layerBeta P).totalDegree ≤ 1 := by
  refine quadric_linear_ind h (fun Q ↦ (layerBeta Q).totalDegree ≤ 1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [layerBeta_zero]
  · intro p q hp hq
    rw [layerBeta_add]
    exact (totalDegree_add _ _).trans (max_le hp hq)
  · intro c p hp
    rw [layerBeta_C_mul]
    exact (totalDegree_C_mul_le c _).trans hp
  · simp [layerBeta, layerDelta, layerPoly]
  · intro v
    simp only [layerBeta, layerDelta, layerPoly, rename_X, eval₂_X]
    generalize weightFin5 v = k
    fin_cases k <;> simp [embedMid]
  · intro u v _
    simp only [layerBeta, layerDelta, layerPoly, map_mul, rename_X, eval₂_mul, eval₂_X]
    generalize weightFin5 u = a
    generalize weightFin5 v = b
    fin_cases a <;> fin_cases b <;> simp [embedMid]

theorem totalDegree_layerGamma_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (layerGamma P).totalDegree ≤ 1 := by
  have hcomp := layerBeta_complementPoly (P := P)
  have hdeg : (layerBeta (complementPoly P)).totalDegree ≤ 1 :=
    totalDegree_layerBeta_le (isQuadric_complementPoly h)
  rw [hcomp] at hdeg
  have hrev : (layerGamma P).totalDegree ≤ (rename Fin.rev (layerGamma P)).totalDegree := by
    have h1 := totalDegree_rename_le Fin.rev (rename Fin.rev (layerGamma P))
    rw [rename_rename] at h1
    have hid : (Fin.rev : Fin 3 → Fin 3) ∘ Fin.rev = id := by funext i; exact Fin.rev_rev i
    rw [hid, rename_id] at h1
    exact h1
  exact hrev.trans hdeg

theorem totalDegree_layerDelta_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (layerDelta P).totalDegree ≤ 2 := by
  refine quadric_linear_ind h (fun Q ↦ (layerDelta Q).totalDegree ≤ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [layerDelta_zero]
  · intro p q hp hq
    rw [layerDelta_add]
    exact (totalDegree_add _ _).trans (max_le hp hq)
  · intro c p hp
    rw [layerDelta_C_mul]
    exact (totalDegree_C_mul_le c _).trans hp
  · simp [layerDelta, layerPoly]
  · intro v
    simp only [layerDelta, layerPoly, rename_X, eval₂_X]
    generalize weightFin5 v = k
    fin_cases k <;> simp [embedMid]
  · intro u v _
    simp only [layerDelta, layerPoly, map_mul, rename_X, eval₂_mul, eval₂_X]
    generalize weightFin5 u = a
    generalize weightFin5 v = b
    fin_cases a <;> fin_cases b <;>
      (simp only [embedMid]
       first
       | simp
       | exact (totalDegree_mul _ _).trans (by simp [totalDegree_X]))

theorem totalDegree_layerDisc_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (layerDisc P).totalDegree ≤ 2 := by
  rw [layerDisc]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_layerDelta_le h)
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_layerBeta_le h) (totalDegree_layerGamma_le h))

theorem totalDegree_layerA_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (layerA P).totalDegree ≤ 1 := by
  rw [layerA]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (by simp)
  · exact (totalDegree_rename_le _ _).trans (totalDegree_layerGamma_le h)

/-- Evaluating `pderiv top4V P` at a layered profile `x : Fin 5 → K` equals
`eval ![x 0, x 1, x 2, x 3] (layerA P)`. -/
theorem eval_pderiv_top4V_layer {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (x : Fin 5 → K) :
    eval (fun v ↦ x (weightFin5 v)) (pderiv top4V P) = eval ![x 0, x 1, x 2, x 3] (layerA P) := by
  have h1 := eval_update_of_degreeOf_le_one (h.1 top4V) (fun v ↦ x (weightFin5 v)) 1
  have hdiff : eval (fun v ↦ x (weightFin5 v)) (pderiv top4V P) =
      eval (update (fun v ↦ x (weightFin5 v)) top4V 1) P -
      eval (update (fun v ↦ x (weightFin5 v)) top4V 0) P := by
    linear_combination -h1
  rw [hdiff]
  have hupd (y : K) : update (fun v ↦ x (weightFin5 v)) top4V y =
      fun v ↦ ![x 0, x 1, x 2, x 3, y] (weightFin5 v) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rfl
    · have hne : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
      rw [update_of_ne hv]
      generalize weightFin5 v = k at hne ⊢
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hne
  rw [hupd 1, hupd 0, ← eval_layerPoly, ← eval_layerPoly, layerPoly_eq_A_B h]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have hfin : ∀ y : K,
      (![x 0, x 1, x 2, x 3, y] ∘ (Fin.castSucc : Fin 4 → Fin 5)) = ![x 0, x 1, x 2, x 3] := by
    intro y; funext i; fin_cases i <;> rfl
  have hval (y : K) : (![x 0, x 1, x 2, x 3, y] : Fin 5 → K) 4 = y := rfl
  rw [hfin 1, hfin 0, hval 1, hval 0]
  ring

/-! ### Regular constant roots, proportional-gradient pairs, and shifted-product forms -/

/-- `P` has a regular constant root `t ∈ K`: `P(t,…,t) = 0` and `(∂_T P)(t,…,t) ≠ 0`. -/
def HasRegularConstantRoot (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∃ t : K, polyFn P (fun _ ↦ t) = 0 ∧ eval (fun _ ↦ t) (pderiv top4V P) ≠ 0

theorem hasRegularConstantRoot_iff_slope4 {P : MvPolynomial (Vertex 4) K}
    (h : IsMultiAffine P) :
    HasRegularConstantRoot P ↔
      ∃ t : K, polyFn P (fun _ ↦ t) = 0 ∧ slope4 (polyFn P) (fun _ ↦ t) ≠ 0 := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [ConstantGradient.slope_eq_gradient (h top4V) t]
  rfl

/-- Lower layered profile `X_v = x_{|v|}` from six layer values `x : Fin 6 → K`. -/
def layerProfileLower (x : Fin 6 → K) (v : Vertex 4) : K :=
  x ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩

/-- Upper layered profile `Y_v = x_{|v|+1}` from six layer values `x : Fin 6 → K`. -/
def layerProfileUpper (x : Fin 6 → K) (v : Vertex 4) : K :=
  x ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩

/-- `P` admits a regular consecutive layered pair `(X, Y)` with proportional gradients
(zero non-top gradient entries allowed): `P(X) = P(Y) = 0`, `A = P_T(X) ≠ 0`, `B = P_T(Y) ≠ 0`,
and `B * P_v(X) = A * P_v(Y)` for every vertex `v`. -/
def HasRegularPropGradPair (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∃ x : Fin 6 → K,
    eval (layerProfileLower x) P = 0 ∧
    eval (layerProfileUpper x) P = 0 ∧
    eval (layerProfileLower x) (pderiv top4V P) ≠ 0 ∧
    eval (layerProfileUpper x) (pderiv top4V P) ≠ 0 ∧
    ∀ v : Vertex 4,
      eval (layerProfileUpper x) (pderiv top4V P) * eval (layerProfileLower x) (pderiv v P) =
        eval (layerProfileLower x) (pderiv top4V P) * eval (layerProfileUpper x) (pderiv v P)

theorem hasRegularPropGradPair_C_mul_iff {P : MvPolynomial (Vertex 4) K} {s : K} (hs : s ≠ 0) :
    HasRegularPropGradPair (C s * P) ↔ HasRegularPropGradPair P := by
  refine exists_congr fun x ↦ ?_
  have hp (v : Vertex 4) (f : Vertex 4 → K) :
      eval f (pderiv v (C s * P)) = s * eval f (pderiv v P) := by
    simp
  simp only [map_mul, eval_C, hp, mul_eq_zero, hs, false_or, ne_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hmul : s * eval (layerProfileUpper x) (pderiv top4V P) *
      (s * eval (layerProfileLower x) (pderiv v P)) =
      (s * s) * (eval (layerProfileUpper x) (pderiv top4V P) *
        eval (layerProfileLower x) (pderiv v P)) := by ring
  have hmul' : s * eval (layerProfileLower x) (pderiv top4V P) *
      (s * eval (layerProfileUpper x) (pderiv v P)) =
      (s * s) * (eval (layerProfileLower x) (pderiv top4V P) *
        eval (layerProfileUpper x) (pderiv v P)) := by ring
  rw [hmul, hmul', mul_right_inj' (mul_ne_zero hs hs)]

/-- Normalized one-step shifted-product layer form (`r = 1`):
`F(x₀,x₁,x₂,x₃,x₄) = a⁻¹ (a x₀ + c x₁ + d x₂ + x₃ + b) (a x₁ + c x₂ + d x₃ + x₄ + b)`, `a ≠ 0`. -/
def IsOneStepLayerForm (P : MvPolynomial (Vertex 4) K) (a b c d : K) : Prop :=
  a ≠ 0 ∧
    layerPoly P =
      C a⁻¹ *
        (C a * X 0 + C c * X 1 + C d * X 2 + X 3 + C b) *
        (C a * X 1 + C c * X 2 + C d * X 3 + X 4 + C b)

/-- Normalized two-step shifted-product layer form (`r = 2`):
`F(x₀,x₁,x₂,x₃,x₄) = a⁻¹ (a x₀ + c x₁ + x₂ + b) (a x₂ + c x₃ + x₄ + b)`, `a ≠ 0`. -/
def IsTwoStepLayerForm (P : MvPolynomial (Vertex 4) K) (a b c : K) : Prop :=
  a ≠ 0 ∧
    layerPoly P =
      C a⁻¹ *
        (C a * X 0 + C c * X 1 + X 2 + C b) *
        (C a * X 2 + C c * X 3 + X 4 + C b)

/-! ### Exact certificate-backed interfaces (`RQ` and `TWO`) -/

/-- Exact certificate-backed interface `RQ` (regular constant root quadric classification):
every irreducible, full-support, consistent multiaffine quadric over an algebraically closed
characteristic-zero field with a regular constant root is affine (`totalDegree ≤ 1`). -/
def QuadricRegConstRootHyp (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K,
    QuadricCandidate P → HasRegularConstantRoot P → IsAffine P

/-- Exact certificate-backed interface `TWO` (two-step shifted-product reduction):
every consistent multiaffine quadric over a characteristic-zero field whose Hamming-layer
polynomial has the normalized two-step shifted-product form admits a regular
proportional-gradient layered pair. -/
def QuadricTwoStepHyp (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ (P : MvPolynomial (Vertex 4) K) (a b c : K),
    IsQuadric P → Consistent5 (polyFn P) → IsTwoStepLayerForm P a b c →
      HasRegularPropGradPair P

end BasicDefs

end IntegrableSystems.BHCC.Quadric
