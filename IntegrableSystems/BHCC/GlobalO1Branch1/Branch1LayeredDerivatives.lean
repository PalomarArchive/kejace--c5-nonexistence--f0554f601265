module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moment completion and squarefree replacement tensors

Algebraic infrastructure for Astra 6.3, §4.1–4.6. Coordinates in this module
are normalized coordinates, so the tangent hyperplane is the kernel of the
coordinate sum. No certificate module is imported.

The classification assembly is unfinished. In particular, the bridge from
`pairConsecDefect` to `NormalizedPairEquation`, the quadratic classification
to the commuted layered equations, and the residual quadratic elimination
(Steps A–C) are not supplied here. Consequently this module does not yet
export `offdiag_cubic_eq_e3` or `pair_deg_ge_four_zero`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

open Finset

variable {K : Type*} [Field K]

/-- The fourteen nonendpoint vertices of the four-cube. -/
abbrev Middle := {s : Finset (Fin 4) // s.Nonempty ∧ s.card ≤ 3}

/-- A singleton middle vertex. -/
def single (i : Fin 4) : Middle := ⟨{i}, by simp⟩

/-- A vertex with at most two occupied directions. -/
def pair (i j : Fin 4) : Middle :=
  ⟨{i, j}, by
    by_cases h : i = j
    · simp [h]
    · simp [Finset.card_pair h]⟩

@[simp] theorem single_val (i : Fin 4) : (single i).val = {i} := rfl
@[simp] theorem pair_val (i j : Fin 4) : (pair i j).val = {i, j} := rfl

/-- The hypotheses used by Step D after fixing all but three tensor slots.
The weights may be arbitrary units: their explicit moment formula is unnecessary here. -/
structure ReplacementTensor (weight : Fin 4 → Fin 4 → Middle → K)
    (d : Fin 4 → K) where
  value : Middle → Middle → Middle → K
  swap12 : ∀ a b c, value a b c = value b a c
  swap23 : ∀ a b c, value a b c = value a c b
  repeated : ∀ a b, value a a b = 0
  replace : ∀ a b c k, k ∈ b.val → k ∉ a.val →
    value a b c = ∑ j ∈ a.val, weight k j a * value (single j) b c
  contract : ∀ a b, ∑ i, d i * value (single i) a b = 0

namespace ReplacementTensor

variable {weight : Fin 4 → Fin 4 → Middle → K} {d : Fin 4 → K}
variable (T : ReplacementTensor weight d)

theorem repeated23 (a b : Middle) : T.value a b b = 0 := by
  rw [T.swap12, T.swap23, T.repeated]

theorem repeated13 (a b : Middle) : T.value a b a = 0 := by
  rw [T.swap23, T.repeated]

theorem replace_third (a b c : Middle) (k : Fin 4)
    (hk : k ∈ c.val) (ha : k ∉ a.val) :
    T.value a b c = ∑ j ∈ a.val, weight k j a * T.value (single j) b c := by
  rw [T.swap23, T.replace a c b k hk ha]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (weight k j a * ·) (T.swap23 (single j) c b)

theorem expand_pair (i j : Fin 4) (hij : i ≠ j) (b c : Middle)
    (k : Fin 4) (hk : k ∈ c.val) (hki : k ≠ i) (hkj : k ≠ j) :
    T.value (pair i j) b c =
      weight k i (pair i j) * T.value (single i) b c +
      weight k j (pair i j) * T.value (single j) b c := by
  simpa [pair, Finset.sum_pair hij, hki, hkj] using
    T.replace_third (pair i j) b c k hk (by simp [hki, hkj])

/-- Two equal pair slots eliminate every entry with a third separating bit.
Only nonvanishing of the two replacement multipliers is used. -/
theorem separating_pair_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (i j : Fin 4) (hij : i ≠ j) (v : Middle)
    (k : Fin 4) (hk : k ∈ v.val) (hki : k ≠ i) (hkj : k ≠ j) :
    T.value (single i) (single j) v = 0 := by
  have hi := T.expand_pair i j hij (single i) v k hk hki hkj
  have hj := T.expand_pair i j hij (single j) v k hk hki hkj
  have hh := T.expand_pair i j hij (pair i j) v k hk hki hkj
  have wi := hweight k i (pair i j) (by simp) (by simp [hki, hkj])
  have wj := hweight k j (pair i j) (by simp) (by simp [hki, hkj])
  rw [T.swap12 (pair i j) (single i), T.repeated,
    T.swap12 (single j) (single i)] at hi
  rw [T.swap12 (pair i j) (single j), T.repeated] at hj
  rw [T.repeated, hi, hj] at hh
  have he : (2 * weight k i (pair i j) * weight k j (pair i j)) *
      T.value (single i) (single j) v = 0 := by
    linear_combination -hh
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) wi) wj)

theorem singleton_triple_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (i j k : Fin 4) : T.value (single i) (single j) (single k) = 0 := by
  by_cases hij : i = j
  · subst j; exact T.repeated _ _
  by_cases hik : i = k
  · subst k; exact T.repeated13 _ _
  by_cases hjk : j = k
  · subst k; exact T.repeated23 _ _
  exact T.separating_pair_zero hweight i j hij (single k) k (by simp)
    (Ne.symm hik) (Ne.symm hjk)

theorem outside_singleton_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (i j : Fin 4) (v : Middle) (hi : i ∉ v.val) :
    T.value (single i) (single j) v = 0 := by
  rw [T.swap23, T.swap12 (single i) v,
    T.replace v (single i) (single j) i (by simp) hi]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [T.singleton_triple_zero hweight, mul_zero]

/-- The weighted singleton contraction kills the only two-singleton entry
that has no separating bit. -/
theorem incident_pair_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (i j : Fin 4) :
    T.value (single i) (single j) (pair i j) = 0 := by
  have hsum := T.contract (single i) (pair i j)
  have hs : (∑ k, d k * T.value (single k) (single i) (pair i j)) =
      d j * T.value (single j) (single i) (pair i j) := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      by_cases hki : k = i
      · subst k; rw [T.repeated, mul_zero]
      · rw [T.outside_singleton_zero hweight k i (pair i j) (by simp [hki, hkj]),
          mul_zero]
    · simp
  rw [hs, T.swap12 (single j) (single i)] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (hd j)

theorem two_singletons_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (i j : Fin 4) (v : Middle) :
    T.value (single i) (single j) v = 0 := by
  by_cases hij : i = j
  · subst j; exact T.repeated _ _
  by_cases hi : i ∈ v.val
  · by_cases hj : j ∈ v.val
    · by_cases hv : v = pair i j
      · subst v; exact T.incident_pair_zero hweight hd i j
      · have hsub : ¬ v.val ⊆ {i, j} := by
          intro h
          apply hv
          exact Subtype.ext (Finset.Subset.antisymm h (by
            intro x hx
            rcases (show x = i ∨ x = j by
                simpa only [pair_val, mem_insert, mem_singleton] using hx)
              with rfl | rfl
            · exact hi
            · exact hj))
        obtain ⟨k, hk, hkn⟩ := Finset.not_subset.mp hsub
        have hkij : k ≠ i ∧ k ≠ j := by simpa using hkn
        exact T.separating_pair_zero hweight i j hij v k hk hkij.1 hkij.2
    · rw [T.swap12]
      exact T.outside_singleton_zero hweight j i v hj
  · exact T.outside_singleton_zero hweight i j v hi

theorem one_singleton_separated_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (i : Fin 4) (a b : Middle)
    (k : Fin 4) (hk : k ∈ b.val) (ha : k ∉ a.val) :
    T.value (single i) a b = 0 := by
  rw [T.swap12, T.replace_third a (single i) b k hk ha]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [T.two_singletons_zero hweight hd, mul_zero]

theorem one_singleton_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (i : Fin 4) (a b : Middle) :
    T.value (single i) a b = 0 := by
  by_cases hab : a = b
  · subst b; exact T.repeated23 _ _
  by_cases hba : b.val ⊆ a.val
  · have hnab : ¬ a.val ⊆ b.val := fun h ↦ hab (Subtype.ext (Subset.antisymm h hba))
    obtain ⟨k, hk, hkb⟩ := Finset.not_subset.mp hnab
    rw [T.swap23]
    exact T.one_singleton_separated_zero hweight hd i b a k hk hkb
  · obtain ⟨k, hk, hka⟩ := Finset.not_subset.mp hba
    exact T.one_singleton_separated_zero hweight hd i a b k hk hka

/-- Step D in trilinear form. -/
theorem eq_zero [CharZero K]
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (a b c : Middle) : T.value a b c = 0 := by
  have separated : ∀ a b c : Middle, ∀ k : Fin 4,
      k ∈ b.val → k ∉ a.val → T.value a b c = 0 := by
    intro a b c k hk ha
    rw [T.replace a b c k hk ha]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [T.one_singleton_zero hweight hd, mul_zero]
  by_cases hab : a = b
  · subst b; exact T.repeated _ _
  by_cases hba : b.val ⊆ a.val
  · have hnab : ¬ a.val ⊆ b.val := fun h ↦ hab (Subtype.ext (Subset.antisymm h hba))
    obtain ⟨k, hk, hkb⟩ := Finset.not_subset.mp hnab
    rw [T.swap12]
    exact separated b a c k hk hkb
  · obtain ⟨k, hk, hka⟩ := Finset.not_subset.mp hba
    exact separated a b c k hk hka

end ReplacementTensor

/-- Move one step from `i` towards `j` in the ordered direction list. -/
def stepToward (i j : Fin 4) : Fin 4 :=
  if h : i < j then ⟨i.val + 1, (Nat.succ_le_of_lt h).trans_lt j.isLt⟩
  else ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The multiplier in equations (3), (4), and (10). -/
def momentWeight (r : Fin 4 → K) (k j : Fin 4) (v : Finset (Fin 4)) : K :=
  ∏ i ∈ v, if (k < i ∧ i < j) ∨ (j < i ∧ i < k)
    then r i / r (stepToward i j) else 1

@[simp] theorem momentWeight_empty (r : Fin 4 → K) (k j : Fin 4) :
    momentWeight r k j ∅ = 1 := by simp [momentWeight]

@[simp] theorem momentWeight_singleton (r : Fin 4 → K) (k j : Fin 4) :
    momentWeight r k j {j} = 1 := by simp [momentWeight]

theorem momentWeight_ne_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k j : Fin 4) (v : Finset (Fin 4)) : momentWeight r k j v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split_ifs
  · exact div_ne_zero (hr i) (hr _)
  · exact one_ne_zero

/-- Slice indices, with direction `k` deleted, are subsets of `Fin 3`. -/
abbrev SliceVertex := Finset (Fin 3)

abbrev Slice (K : Type*) := SliceVertex → K

/-- Embed the slice into the zero half of the `k`th direction. -/
def sliceVertex (k : Fin 4) (v : SliceVertex) : Finset (Fin 4) :=
  v.map k.succAboveEmb

/-- The three linear moments on a slice. -/
def moment (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) (x : Slice K) : K :=
  ∑ v, (if j ∈ v then momentWeight r k (k.succAbove j) (sliceVertex k v) else 0) * x v

/-- Sum of a slice, or of a full normalized face. -/
def sigma {V : Type*} [Fintype V] (x : V → K) : K := ∑ v, x v

/-- A slice coordinate vector. -/
def sliceUnit (v : SliceVertex) : Slice K := Pi.single v 1

@[simp] theorem sigma_sliceUnit (v : SliceVertex) : sigma (sliceUnit v : Slice K) = 1 := by
  simp [sigma, sliceUnit, Pi.single_apply]

@[simp] theorem moment_sliceUnit (r : Fin 4 → K) (k : Fin 4) (j : Fin 3)
    (v : SliceVertex) : moment r k j (sliceUnit v) =
      if j ∈ v then momentWeight r k (k.succAbove j) (sliceVertex k v) else 0 := by
  simp [moment, sliceUnit, Pi.single_apply]

@[simp] theorem moment_empty (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) :
    moment r k j (sliceUnit ∅) = 0 := by simp

@[simp] theorem moment_singleton (r : Fin 4 → K) (k : Fin 4) (i j : Fin 3) :
    moment r k j (sliceUnit {i}) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i; simp [sliceVertex]
  · simp [h, Ne.symm h]

theorem sigma_add {V : Type*} [Fintype V] (x y : V → K) :
    sigma (x + y) = sigma x + sigma y := by simp [sigma, Finset.sum_add_distrib]

theorem sigma_scale {V : Type*} [Fintype V] (a : K) (x : V → K) :
    sigma (fun v ↦ a * x v) = a * sigma x := by simp [sigma, Finset.mul_sum]

theorem sigma_sum {I V : Type*} [Fintype V] (s : Finset I) (x : I → V → K) :
    sigma (fun v ↦ ∑ i ∈ s, x i v) = ∑ i ∈ s, sigma (x i) := by
  exact Finset.sum_comm

theorem moment_add (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) (x y : Slice K) :
    moment r k j (x + y) = moment r k j x + moment r k j y := by
  simp [moment, mul_add, Finset.sum_add_distrib]

theorem moment_scale (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) (a : K) (x : Slice K) :
    moment r k j (fun v ↦ a * x v) = a * moment r k j x := by
  simp [moment, Finset.mul_sum, mul_left_comm]

theorem moment_sum {I : Type*} (r : Fin 4 → K) (k : Fin 4) (j : Fin 3)
    (s : Finset I) (x : I → Slice K) :
    moment r k j (fun v ↦ ∑ i ∈ s, x i v) = ∑ i ∈ s, moment r k j (x i) := by
  simp only [moment, Finset.mul_sum]
  exact Finset.sum_comm

/-- Explicit right inverse of the four functionals `(sigma, moment)`,
supported on the empty vertex and the three singleton vertices. -/
def momentRightInverse (s : K) (t : Fin 3 → K) : Slice K :=
  fun v ↦ (s - ∑ j, t j) * sliceUnit ∅ v + ∑ j, t j * sliceUnit {j} v

@[simp] theorem sigma_momentRightInverse (s : K) (t : Fin 3 → K) :
    sigma (momentRightInverse s t) = s := by
  change sigma ((fun v ↦ (s - ∑ j, t j) * sliceUnit ∅ v) +
    fun v ↦ ∑ j, t j * sliceUnit {j} v) = s
  rw [sigma_add, sigma_scale, sigma_sum]
  simp only [sigma_sliceUnit, mul_one, sigma_scale]
  exact sub_add_cancel s _

@[simp] theorem moment_momentRightInverse (r : Fin 4 → K) (k : Fin 4)
    (s : K) (t : Fin 3 → K) (j : Fin 3) :
    moment r k j (momentRightInverse s t) = t j := by
  change moment r k j ((fun v ↦ (s - ∑ j, t j) * sliceUnit ∅ v) +
    fun v ↦ ∑ j, t j * sliceUnit {j} v) = t j
  rw [moment_add, moment_scale, moment_sum]
  simp [moment_scale, sliceVertex]

/-- Every requested sum and three requested moments are attained. -/
theorem moments_surjective (r : Fin 4 → K) (k : Fin 4) (s : K) (t : Fin 3 → K) :
    ∃ x : Slice K, sigma x = s ∧ ∀ j, moment r k j x = t j :=
  ⟨momentRightInverse s t, sigma_momentRightInverse s t,
    moment_momentRightInverse r k s t⟩

/-- The parameter adjacent to `k` on the side of the retained direction `j`. -/
def neighbor (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) : K :=
  r (stepToward k (k.succAbove j))

def momentP (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) : K :=
  if k < k.succAbove j then r k else neighbor r k j

def momentQ (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) : K :=
  if k < k.succAbove j then neighbor r k j else r k

/-- Equations (3), including all four slice-sum constraints. -/
structure CompatibleSlices (r : Fin 4 → K) (k : Fin 4) (A B C D : Slice K) : Prop where
  sumAB : sigma A + sigma B = 0
  sumAC : sigma A + sigma C = 0
  sumAD : sigma A = sigma D
  moments : ∀ j, neighbor r k j * moment r k j A + momentP r k j * moment r k j B +
    momentQ r k j * moment r k j C + r k * moment r k j D = 0

/-- Complete the last slice with the right inverse. -/
def completeD (r : Fin 4 → K) (k : Fin 4) (A B C : Slice K) : Slice K :=
  momentRightInverse (sigma A) fun j ↦
    -(neighbor r k j * moment r k j A + momentP r k j * moment r k j B +
      momentQ r k j * moment r k j C) / r k

theorem completeD_compatible {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (k : Fin 4)
    (A B C : Slice K) (hAB : sigma A + sigma B = 0) (hAC : sigma A + sigma C = 0) :
    CompatibleSlices r k A B C (completeD r k A B C) := by
  refine ⟨hAB, hAC, by simp [completeD], ?_⟩
  intro j
  simp only [completeD, moment_momentRightInverse]
  field_simp [hr k]
  ring

/-- The converse completion divides by the adjacent parameter, never a sum. -/
def completeA (r : Fin 4 → K) (k : Fin 4) (B C D : Slice K) : Slice K :=
  momentRightInverse (sigma D) fun j ↦
    -(momentP r k j * moment r k j B + momentQ r k j * moment r k j C +
      r k * moment r k j D) / neighbor r k j

theorem completeA_compatible {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (k : Fin 4)
    (B C D : Slice K) (hDB : sigma D + sigma B = 0) (hDC : sigma D + sigma C = 0) :
    CompatibleSlices r k (completeA r k B C D) B C D := by
  refine ⟨by simpa [completeA] using hDB, by simpa [completeA] using hDC,
    by simp [completeA], ?_⟩
  intro j
  simp only [completeA, moment_momentRightInverse]
  have hn : neighbor r k j ≠ 0 := hr _
  field_simp
  ring

/-- The four raw slices of an adjacent five-cube. -/
abbrev AdjacentCube (K : Type*) := Bool → Bool → Slice K

def sliceWeight (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) : K :=
  ∏ j ∈ Finset.univ \ v, r (k.succAbove j)

def sliceA (r : Fin 4 → K) (k : Fin 4) (x : AdjacentCube K) : Slice K :=
  fun v ↦ r k * sliceWeight r k v * x false false v

def sliceB (r : Fin 4 → K) (k : Fin 4) (x : AdjacentCube K) : Slice K :=
  fun v ↦ sliceWeight r k v * x false true v

def sliceC (r : Fin 4 → K) (k : Fin 4) (x : AdjacentCube K) : Slice K :=
  fun v ↦ sliceWeight r k v * x true false v

def sliceD (r : Fin 4 → K) (k : Fin 4) (x : AdjacentCube K) : Slice K :=
  fun v ↦ sliceWeight r k v * x true true v / r k

/-- The squarefree exponent associated to a finite vertex set. -/
noncomputable def squarefreeExponent {V : Type*} [DecidableEq V] (S : Finset V) : V →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

/-- Coordinate entries of the polarized tensor of a squarefree form.
Repeated coordinate slots are zero; distinct slots give the squarefree coefficient. -/
noncomputable def coefficientTensor (F : MvPolynomial Middle K) (l : List Middle) : K :=
  if l.Nodup then F.coeff (squarefreeExponent l.toFinset) else 0

theorem coefficientTensor_perm (F : MvPolynomial Middle K) {l l' : List Middle}
    (h : l.Perm l') : coefficientTensor F l = coefficientTensor F l' := by
  simp only [coefficientTensor, h.nodup_iff, List.toFinset_eq_of_perm _ _ h]

@[simp] theorem coefficientTensor_repeated (F : MvPolynomial Middle K)
    (a : Middle) (l : List Middle) : coefficientTensor F (a :: a :: l) = 0 := by
  simp [coefficientTensor]

/-- A homogeneous squarefree polynomial, expressed by its squarefree coefficients.
This is the `homogSqPart` fixed-point condition without any project-specific imports. -/
def HomogeneousSquarefree (n : ℕ) (F : MvPolynomial Middle K) : Prop :=
  F = ∑ S ∈ (Finset.univ : Finset Middle).powersetCard n,
    MvPolynomial.monomial (squarefreeExponent S) (F.coeff (squarefreeExponent S))

/-- Equation (10) after fixing arbitrary additional tensor slots. -/
def TensorReplacement (n : ℕ) (F : MvPolynomial Middle K)
    (weight : Fin 4 → Fin 4 → Middle → K) : Prop :=
  ∀ (tail : List Middle), tail.length + 3 = n → ∀ (a b c : Middle) (k : Fin 4),
    k ∈ b.val → k ∉ a.val →
    coefficientTensor F (a :: b :: c :: tail) =
      ∑ j ∈ a.val, weight k j a * coefficientTensor F (single j :: b :: c :: tail)

/-- The polarized form of zero weighted singleton derivative. -/
def TensorContraction (n : ℕ) (F : MvPolynomial Middle K) (d : Fin 4 → K) : Prop :=
  ∀ (tail : List Middle), tail.length + 3 = n → ∀ a b,
    ∑ i, d i * coefficientTensor F (single i :: a :: b :: tail) = 0

/-- Step D with the remaining tensor slots fixed. -/
theorem coefficientTensor_zero [CharZero K] {n : ℕ} {F : MvPolynomial Middle K}
    {weight : Fin 4 → Fin 4 → Middle → K} {d : Fin 4 → K}
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hrep : TensorReplacement n F weight)
    (hcon : TensorContraction n F d) (tail : List Middle) (htail : tail.length + 3 = n)
    (a b c : Middle) : coefficientTensor F (a :: b :: c :: tail) = 0 := by
  let T : ReplacementTensor weight d := {
    value := fun a b c ↦ coefficientTensor F (a :: b :: c :: tail)
    swap12 := fun a b c ↦ coefficientTensor_perm F (List.Perm.swap b a (c :: tail))
    swap23 := fun a b c ↦ coefficientTensor_perm F ((List.Perm.swap c b tail).cons a)
    repeated := fun a b ↦ coefficientTensor_repeated F a (b :: tail)
    replace := hrep tail htail
    contract := hcon tail htail }
  exact T.eq_zero hweight hd a b c

/-- Reusable squarefree vanishing lemma (Astra 6.3, Step D).

The hypotheses are precisely homogeneous squarefree support, replacement in
every pair of tensor slots, and zero weighted singleton contraction. There is
no restriction on the nonzero parameters other than the stated unit hypotheses. -/
theorem squarefree_zero_of_replacement [CharZero K] {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial Middle K} (hF : HomogeneousSquarefree n F)
    {weight : Fin 4 → Fin 4 → Middle → K} {d : Fin 4 → K}
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hrep : TensorReplacement n F weight)
    (hcon : TensorContraction n F d) : F = 0 := by
  rw [hF]
  apply Finset.sum_eq_zero
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hlen : 3 ≤ S.toList.length := by simpa [hcard] using hn
  have hc : F.coeff (squarefreeExponent S) = 0 := by
    have ht : coefficientTensor F S.toList = 0 := by
      generalize hl : S.toList = l at hlen ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · apply coefficientTensor_zero hweight hd hrep hcon tail
        have he := congrArg List.length hl
        simp only [Finset.length_toList, List.length_cons, hcard] at he
        omega
    simpa [coefficientTensor, S.nodup_toList] using ht
  rw [hc, map_zero]

theorem sigma_sub {V : Type*} [Fintype V] (x y : V → K) :
    sigma (x - y) = sigma x - sigma y := by simp [sigma, Finset.sum_sub_distrib]

theorem moment_sub (r : Fin 4 → K) (k : Fin 4) (j : Fin 3) (x y : Slice K) :
    moment r k j (x - y) = moment r k j x - moment r k j y := by
  simp [moment, mul_sub, Finset.sum_sub_distrib]

/-- The zero-half endpoint contrast. -/
def sliceContrast (v : SliceVertex) : Slice K := sliceUnit v - sliceUnit ∅

/-- Subtract the singleton moment representatives from a slice contrast. -/
def momentResidual (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) : Slice K :=
  sliceContrast v - fun a ↦ ∑ j ∈ v,
    momentWeight r k (k.succAbove j) (sliceVertex k v) * sliceContrast {j} a

@[simp] theorem sigma_sliceContrast (v : SliceVertex) :
    sigma (sliceContrast v : Slice K) = 0 := by
  simp [sliceContrast, sigma_sub]

@[simp] theorem moment_sliceContrast (r : Fin 4 → K) (k : Fin 4) (j : Fin 3)
    (v : SliceVertex) : moment r k j (sliceContrast v) =
      if j ∈ v then momentWeight r k (k.succAbove j) (sliceVertex k v) else 0 := by
  rw [sliceContrast, moment_sub, moment_empty, sub_zero, moment_sliceUnit]

@[simp] theorem sigma_momentResidual (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) :
    sigma (momentResidual r k v) = 0 := by
  simp [momentResidual, sigma_sub, sigma_sum, sigma_scale]

@[simp] theorem moment_momentResidual (r : Fin 4 → K) (k : Fin 4)
    (v : SliceVertex) (j : Fin 3) : moment r k j (momentResidual r k v) = 0 := by
  simp [momentResidual, moment_sub, moment_sum, moment_scale, sliceVertex]

/-- The normalized adjacent equation (2), on precisely the slices satisfying (3).
The scalar is `r k ^ (d - 1)` for a homogeneous degree-`d` pair. -/
def NormalizedPairEquation (r : Fin 4 → K) (k : Fin 4) (scalar : K)
    (F G : Slice K → Slice K → K) : Prop :=
  ∀ A B C D, CompatibleSlices r k A B C D →
    F A B - F A C = scalar * (G B D - G C D)

theorem CompatibleSlices.shiftA {r : Fin 4 → K} {k : Fin 4}
    {A B C D : Slice K} (h : CompatibleSlices r k A B C D)
    (u : Slice K) (hu : sigma u = 0) (hm : ∀ j, moment r k j u = 0) (a : K) :
    CompatibleSlices r k (A + fun v ↦ a * u v) B C D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sigma_add, sigma_scale, hu] using h.sumAB
  · simpa [sigma_add, sigma_scale, hu] using h.sumAC
  · simpa [sigma_add, sigma_scale, hu] using h.sumAD
  · intro j
    simpa [moment_add, moment_scale, hm j] using h.moments j

/-- Moment-null translations of the first slice have the same increment
against every second slice with the prescribed sum. -/
theorem moment_null_increment {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {scalar : K} {F G : Slice K → Slice K → K}
    (hpair : NormalizedPairEquation r k scalar F G)
    (A B C u : Slice K) (hAB : sigma A + sigma B = 0)
    (hAC : sigma A + sigma C = 0) (hu : sigma u = 0)
    (hm : ∀ j, moment r k j u = 0) (a : K) :
    F (A + fun v ↦ a * u v) B - F A B =
      F (A + fun v ↦ a * u v) C - F A C := by
  have hc := completeD_compatible hr k A B C hAB hAC
  have h0 := hpair A B C _ hc
  have h1 := hpair _ B C _ (hc.shiftA u hu hm a)
  linear_combination h1 - h0

/-- The finite-translation form of the mixed replacement identity. -/
theorem mixed_translation_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {scalar : K} {F G : Slice K → Slice K → K}
    (hpair : NormalizedPairEquation r k scalar F G)
    (A B u q : Slice K) (hAB : sigma A + sigma B = 0)
    (hu : sigma u = 0) (hm : ∀ j, moment r k j u = 0)
    (hq : sigma q = 0) (a b : K) :
    F (A + fun v ↦ a * u v) (B + fun v ↦ b * q v) -
      F A (B + fun v ↦ b * q v) =
    F (A + fun v ↦ a * u v) B - F A B := by
  apply moment_null_increment hr hpair A _ B u _ hAB hu hm a
  simpa [sigma_add, sigma_scale, hq] using hAB

open MvPolynomial

/-- Formal directional differentiation; no topology on the field is used. -/
noncomputable def directional {V : Type*} (w : V → K) :
    Derivation K (MvPolynomial V K) (MvPolynomial V K) :=
  MvPolynomial.mkDerivation K (fun v ↦ C (w v))

@[simp] theorem directional_X {V : Type*} (w : V → K) (v : V) :
    directional w (X v) = C (w v) := by simp [directional]

@[simp] theorem directional_C {V : Type*} (w : V → K) (a : K) :
    directional w (C a) = 0 := by simp

theorem directional_mul {V : Type*} (w : V → K) (F G : MvPolynomial V K) :
    directional w (F * G) = directional w F * G + F * directional w G := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using (directional w).leibniz F G

theorem directional_add_direction {V : Type*} (u w : V → K) :
    directional (u + w) = directional u + directional w := by
  ext v
  simp

theorem directional_sub_direction {V : Type*} (u w : V → K) :
    directional (u - w) = directional u - directional w := by
  ext v
  simp

theorem directional_scale_direction {V : Type*} (a : K) (w : V → K) :
    directional (fun v ↦ a * w v) = a • directional w := by
  ext v
  simp [Algebra.smul_def]

theorem directional_comm {V : Type*} (u w : V → K) (F : MvPolynomial V K) :
    directional u (directional w F) = directional w (directional u F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F v hF => simp [hF, mul_comm, add_assoc, add_comm, add_left_comm]

/-- Substitute the affine line `x + t w` into a polynomial. -/
noncomputable def lineShift {V : Type*} (F : MvPolynomial V K) (x w : V → K) :
    Polynomial K :=
  eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F

theorem eval_lineShift {V : Type*} (F : MvPolynomial V K) (x w : V → K) (s : K) :
    Polynomial.eval s (lineShift F x w) = eval (fun v ↦ x v + s * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [lineShift]
  | add F G hF hG => simpa [lineShift] using congrArg₂ (· + ·) hF hG
  | mul_X F v hF =>
    simp only [lineShift] at hF
    simp only [lineShift, eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, hF, map_mul, eval_X]
    ring

theorem coeff_zero_lineShift {V : Type*} (F : MvPolynomial V K) (x w : V → K) :
    (lineShift F x w).coeff 0 = eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_lineShift]
  simp

theorem coeff_one_lineShift {V : Type*} (F : MvPolynomial V K) (x w : V → K) :
    (lineShift F x w).coeff 1 = eval x (directional w F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [lineShift]
  | add F G hF hG =>
    simpa [lineShift] using congrArg₂ (· + ·) hF hG
  | mul_X F v hF =>
    unfold lineShift
    rw [eval₂_mul, eval₂_X]
    change (lineShift F x w * (Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X)).coeff 1 = _
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_zero_lineShift, hF,
      directional_mul, directional_X, map_add, map_mul, map_mul, eval_C, eval_X]

/-- Differentiating an identity on affine lines by its coefficient of degree one. -/
theorem directional_of_line_difference [Infinite K] {V : Type*}
    (F : MvPolynomial V K) (x y u w : V → K) (c : K)
    (h : ∀ s, eval (fun v ↦ x v + s * u v) F -
      eval (fun v ↦ y v + s * w v) F = c) :
    eval x (directional u F) = eval y (directional w F) := by
  have hp : lineShift F x u - lineShift F y w = Polynomial.C c := by
    apply Polynomial.funext
    intro s
    simpa [eval_lineShift] using h s
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  simpa [coeff_one_lineShift, sub_eq_zero] using hc

/-- Tangent differentiation preserves polynomial identities on the sum-zero hyperplane. -/
theorem tangent_differentiation [Infinite K] {V : Type*} [Fintype V]
    {F : MvPolynomial V K} (hF : ∀ x, sigma x = 0 → eval x F = 0)
    (w : V → K) (hw : sigma w = 0) (x : V → K) (hx : sigma x = 0) :
    eval x (directional w F) = 0 := by
  have hp : lineShift F x w = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_zero, eval_lineShift]
    apply hF
    change sigma (x + fun v ↦ s * w v) = 0
    simp [sigma_add, sigma_scale, hx, hw]
  simpa [coeff_one_lineShift] using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp

/-- Concatenate the zero and one halves of a normalized face. -/
def concatenate (A B : Slice K) : Bool × SliceVertex → K :=
  fun v ↦ if v.1 then B v.2 else A v.2

theorem concatenate_lower_line (A B u : Slice K) (a : K) :
    (fun v ↦ concatenate A B v + a * concatenate u 0 v) =
      concatenate (A + fun v ↦ a * u v) B := by
  funext ⟨b, v⟩
  cases b <;> simp [concatenate]

theorem concatenate_upper_line (A B q : Slice K) (b : K) :
    (fun v ↦ concatenate A B v + b * concatenate 0 q v) =
      concatenate A (B + fun v ↦ b * q v) := by
  funext ⟨a, v⟩
  cases a <;> simp [concatenate]

theorem sigma_concatenate (A B : Slice K) :
    sigma (concatenate A B) = sigma A + sigma B := by
  simp [sigma, concatenate, Fintype.sum_prod_type, add_comm]

/-- Mixed differentiation of (2) in a moment-null zero-half direction
and an arbitrary zero-sum one-half direction. -/
theorem mixed_directional_zero [Infinite K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {scalar : K} {F G : MvPolynomial (Bool × SliceVertex) K}
    (hpair : NormalizedPairEquation r k scalar
      (fun A B ↦ eval (concatenate A B) F) (fun A B ↦ eval (concatenate A B) G))
    (A B u q : Slice K) (hAB : sigma A + sigma B = 0)
    (hu : sigma u = 0) (hm : ∀ j, moment r k j u = 0) (hq : sigma q = 0) :
    eval (concatenate A B)
      (directional (concatenate 0 q) (directional (concatenate u 0) F)) = 0 := by
  have hfirst : ∀ b : K,
      eval (concatenate A (B + fun v ↦ b * q v)) (directional (concatenate u 0) F) =
      eval (concatenate A B) (directional (concatenate u 0) F) := by
    intro b
    apply directional_of_line_difference F _ _ _ _
      (eval (concatenate A (B + fun v ↦ b * q v)) F - eval (concatenate A B) F)
    intro a
    rw [concatenate_lower_line, concatenate_lower_line]
    have h := mixed_translation_zero hr hpair A B u q hAB hu hm hq a b
    linear_combination h
  have hp : lineShift (directional (concatenate u 0) F) (concatenate A B)
      (concatenate 0 q) = Polynomial.C (eval (concatenate A B)
        (directional (concatenate u 0) F)) := by
    apply Polynomial.funext
    intro b
    rw [eval_lineShift, concatenate_upper_line, Polynomial.eval_C]
    exact hfirst b
  simpa [coeff_one_lineShift] using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp

theorem directional_momentResidual (r : Fin 4 → K) (k : Fin 4) (v : SliceVertex) :
    directional (concatenate (momentResidual r k v) 0) =
      directional (concatenate (sliceContrast v) 0) -
        ∑ j ∈ v, momentWeight r k (k.succAbove j) (sliceVertex k v) •
          directional (concatenate (sliceContrast {j}) 0) := by
  apply MvPolynomial.derivation_ext
  intro ⟨b, a⟩
  cases b <;> simp [concatenate, momentResidual, Algebra.smul_def]

/-- Equation (4), in the coordinates of the `k`th slice. The second contrast
may be any zero-sum direction in the one half, including every `q_w`. -/
theorem mixed_derivative_replacement [Infinite K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {scalar : K} {F G : MvPolynomial (Bool × SliceVertex) K}
    (hpair : NormalizedPairEquation r k scalar
      (fun A B ↦ eval (concatenate A B) F) (fun A B ↦ eval (concatenate A B) G))
    (A B q : Slice K) (hAB : sigma A + sigma B = 0) (hq : sigma q = 0)
    (v : SliceVertex) :
    eval (concatenate A B) (directional (concatenate 0 q)
      (directional (concatenate (sliceContrast v) 0) F)) =
      ∑ j ∈ v, momentWeight r k (k.succAbove j) (sliceVertex k v) *
        eval (concatenate A B) (directional (concatenate 0 q)
          (directional (concatenate (sliceContrast {j}) 0) F)) := by
  have hz := mixed_directional_zero hr hpair A B (momentResidual r k v) q hAB
    (sigma_momentResidual r k v) (moment_momentResidual r k v) hq
  rw [directional_momentResidual] at hz
  simpa [Algebra.smul_def, sub_eq_zero] using hz

/-- Repeated formal directional differentiation, with the first direction outermost. -/
noncomputable def iteratedDirectional {V : Type*} :
    List (V → K) → MvPolynomial V K → MvPolynomial V K
  | [], F => F
  | w :: ws, F => directional w (iteratedDirectional ws F)

/-- Stability under any finite list of further tangent differentiations. -/
theorem iterated_tangent_differentiation [Infinite K] {V : Type*} [Fintype V]
    {F : MvPolynomial V K} (hF : ∀ x, sigma x = 0 → eval x F = 0)
    (ws : List (V → K)) (hws : ∀ w ∈ ws, sigma w = 0) :
    ∀ x, sigma x = 0 → eval x (iteratedDirectional ws F) = 0 := by
  induction ws with
  | nil => exact hF
  | cons w ws ih =>
    exact tangent_differentiation (ih (fun u hu ↦ hws u (by simp [hu]))) w
      (hws w (by simp))

/-- The cubic Newton identity on the sum-zero hyperplane. -/
theorem three_eval_e3 [CharZero K] {V : Type*} [Fintype V]
    (x : V → K) (hx : sigma x = 0) :
    3 * eval x (esymm V K 3) = ∑ v, x v ^ 3 := by
  classical
  have hn := congrArg (eval x) (MvPolynomial.mul_esymm_eq_sum V K 3)
  have ha : {a ∈ Finset.antidiagonal 3 | a.1 < 3} = {(0, 3), (1, 2), (2, 1)} := by decide
  change (∑ v, x v) = 0 at hx
  norm_num [ha, psum, hx] at hn
  exact hn

theorem mixed_power_sum_cube {V : Type*} [Fintype V]
    (u w : V → K) (hdis : ∀ v, u v * w v = 0) :
    directional u (directional w (psum V K 3)) = 0 := by
  classical
  simp only [psum, map_sum]
  apply Finset.sum_eq_zero
  intro v _
  have hp : directional u (directional w ((X v : MvPolynomial V K) ^ 3)) =
      6 * C (u v * w v) * X v := by
    simp [pow_succ]
    ring
  rw [hp, hdis v, map_zero, mul_zero, zero_mul]

/-- Subtracting an elementary cubic preserves a mixed identity between
disjoint tangent directions, whether or not the elementary pair is in the kernel. -/
theorem mixed_e3_zero [CharZero K] {V : Type*} [Fintype V]
    (u w : V → K) (hu : sigma u = 0) (hw : sigma w = 0)
    (hdis : ∀ v, u v * w v = 0) (x : V → K) (hx : sigma x = 0) :
    eval x (directional u (directional w (esymm V K 3))) = 0 := by
  have hN : ∀ x : V → K, sigma x = 0 →
      eval x (C (3 : K) * esymm V K 3 - psum V K 3) = 0 := by
    intro y hy
    simpa [psum, sub_eq_zero] using three_eval_e3 y hy
  have hwN := tangent_differentiation hN w hw
  have huN := tangent_differentiation hwN u hu x hx
  have hp := mixed_power_sum_cube u w hdis
  simpa [hp, directional_mul] using huN

theorem mixed_sub_e3 [CharZero K] {V : Type*} [Fintype V]
    (F : MvPolynomial V K) (c : K) (u w : V → K)
    (hu : sigma u = 0) (hw : sigma w = 0) (hdis : ∀ v, u v * w v = 0)
    (x : V → K) (hx : sigma x = 0) :
    eval x (directional u (directional w (F - C c * esymm V K 3))) =
      eval x (directional u (directional w F)) := by
  simp [mixed_e3_zero u w hu hw hdis x hx]

@[simp] theorem squarefreeExponent_apply {V : Type*} [DecidableEq V]
    (S : Finset V) (i : V) : squarefreeExponent S i = if i ∈ S then 1 else 0 := by
  simp [squarefreeExponent, Finsupp.single_apply]

theorem coeff_zero_of_repeated_exponent {n : ℕ} {F : MvPolynomial Middle K}
    (hF : HomogeneousSquarefree n F) (m : Middle →₀ ℕ) (i : Middle) (hi : 2 ≤ m i) :
    F.coeff m = 0 := by
  conv_lhs => rw [hF]
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro S _
  have hne : squarefreeExponent S ≠ m := by
    intro h
    have he := congrArg (fun e : Middle →₀ ℕ ↦ e i) h
    rw [squarefreeExponent_apply] at he
    split_ifs at he <;> omega
  simp [coeff_monomial, hne]

/-- A squarefree derivative coefficient is the polarized coordinate entry
with one slot prepended. -/
theorem coeff_pderiv_eq_tensor {n : ℕ} {F : MvPolynomial Middle K}
    (hF : HomogeneousSquarefree n F) (i : Middle) (l : List Middle) (hl : l.Nodup) :
    (pderiv i F).coeff (squarefreeExponent l.toFinset) = coefficientTensor F (i :: l) := by
  classical
  by_cases hi : i ∈ l
  · have hc : F.coeff (squarefreeExponent l.toFinset + Finsupp.single i 1) = 0 :=
      coeff_zero_of_repeated_exponent hF _ i (by simp [hi])
    simp [coeff_pderiv, coefficientTensor, hi, hc]
  · have he : squarefreeExponent l.toFinset + Finsupp.single i 1 =
        squarefreeExponent (i :: l).toFinset := by
      simp [squarefreeExponent, hi, add_comm]
    simp [coeff_pderiv, coefficientTensor, hl, hi, he]

/-- A zero weighted singleton derivative supplies the contraction hypothesis
for every polarization, with no factorial normalization. -/
theorem tensorContraction_of_derivative_zero {n : ℕ} {F : MvPolynomial Middle K}
    (hF : HomogeneousSquarefree n F) (d : Fin 4 → K)
    (hD : (∑ i, C (d i) * pderiv (single i) F) = 0) : TensorContraction n F d := by
  intro tail _ a b
  let l := a :: b :: tail
  change (∑ i, d i * coefficientTensor F (single i :: l)) = 0
  by_cases hl : l.Nodup
  · have hc := congrArg (fun P : MvPolynomial Middle K ↦ P.coeff (squarefreeExponent l.toFinset)) hD
    simpa [coeff_sum, coeff_C_mul, coeff_pderiv_eq_tensor hF _ l hl] using hc
  · simp [coefficientTensor, List.nodup_cons, hl]

/-- Step D with the usual polynomial derivative hypothesis. -/
theorem squarefree_zero_of_weighted_derivative [CharZero K] {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial Middle K} (hF : HomogeneousSquarefree n F)
    {weight : Fin 4 → Fin 4 → Middle → K} {d : Fin 4 → K}
    (hweight : ∀ k j a, j ∈ a.val → k ∉ a.val → weight k j a ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hrep : TensorReplacement n F weight)
    (hD : (∑ i, C (d i) * pderiv (single i) F) = 0) : F = 0 :=
  squarefree_zero_of_replacement hn hF hweight hd hrep
    (tensorContraction_of_derivative_zero hF d hD)

/-- Step D for the actual moment weights of the four-cube. -/
theorem squarefree_middle_zero [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) {F : MvPolynomial Middle K} (hF : HomogeneousSquarefree n F)
    {d : Fin 4 → K} (hd : ∀ i, d i ≠ 0)
    (hrep : TensorReplacement n F (fun k j a ↦ momentWeight r k j a.val))
    (hD : (∑ i, C (d i) * pderiv (single i) F) = 0) : F = 0 :=
  squarefree_zero_of_weighted_derivative hn hF
    (fun k j a _ _ ↦ momentWeight_ne_zero hr k j a.val) hd hrep hD

/-- Three off-diagonal pair sums recover an individual coefficient. -/
theorem recover_pair_sum [CharZero K] (a b c : K) :
    ((a + b) + (a + c) - (b + c)) / 2 = a := by ring

/-- Injectivity of the coefficient list in equation (8). -/
theorem pair_sum_injective [CharZero K] {V : Type*} (o s t : V)
    (hos : o ≠ s) (hot : o ≠ t) (hst : s ≠ t) (a b : V → K)
    (h : ∀ u v, u ≠ v → a u + a v = b u + b v) : a = b := by
  have ho : a o = b o := by
    linear_combination (1 / 2 : K) * h o s hos +
      (1 / 2 : K) * h o t hot - (1 / 2 : K) * h s t hst
  funext v
  by_cases hv : v = o
  · simpa [hv] using ho
  · linear_combination h v o hv - ho

/-- The commuted layered equations force the wedge coefficients to vanish,
provided the sum of the layer multiplicities is different from two. -/
theorem weighted_commutator_zero [CharZero K] (c B : Fin 5 → K)
    (hc : (∑ m, c m) ≠ 2)
    (h : ∀ m, 2 * B m = ∑ n, c n * B n) : ∀ m, B m = 0 := by
  have hconst : ∀ m, B m = B 0 := by
    intro m
    apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
    exact (h m).trans (h 0).symm
  have he : ((∑ m, c m) - 2) * B 0 = 0 := by
    have hz := h 0
    simp only [hconst, ← Finset.sum_mul] at hz
    linear_combination -hz
  have h0 : B 0 = 0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc)
  intro m
  rw [hconst, h0]

/-- The concrete multiplicities are `(1,4,6,4,1)`, of total sixteen. -/
theorem layer_commutator_zero [CharZero K] (B : Fin 5 → K)
    (h : ∀ m, 2 * B m = ∑ n : Fin 5, (Nat.choose 4 n.val : K) * B n) :
    ∀ m, B m = 0 := by
  apply weighted_commutator_zero (fun n ↦ (Nat.choose 4 n.val : K)) B _ h
  norm_num [Fin.sum_univ_succ, Nat.choose]

/-- Vanishing of every wedge against a nonzero coordinate functional gives
the proportionality `A_m(h) = lambda_m * h_m`. -/
theorem proportional_of_wedge_zero {W : Type*} (A l : W → K)
    (hl : ∃ w, l w ≠ 0) (h : ∀ u v, A u * l v = A v * l u) :
    ∃ c : K, ∀ w, A w = c * l w := by
  obtain ⟨v, hv⟩ := hl
  refine ⟨A v / l v, fun w ↦ ?_⟩
  apply (mul_right_inj' hv).mp
  field_simp
  simpa only [mul_comm] using h w v

/-- Algebraic endpoint decomposition underlying (9), with coefficients in
an arbitrary commutative ring of middle-variable polynomials. -/
theorem endpoint_decomposition {R : Type*} [CommRing R] (A B D E : R)
    (h : pderiv false (C E + X false * C A + X true * C B + X false * X true * C D) -
      pderiv true (C E + X false * C A + X true * C B + X false * X true * C D) = 0) :
    D = 0 ∧ A = B ∧
      (C E + X false * C A + X true * C B + X false * X true * C D : MvPolynomial Bool R) =
        C E + (X false + X true) * C A := by
  have h0 := congrArg (eval (fun _ : Bool ↦ (0 : R))) h
  have h1 := congrArg (eval (fun b : Bool ↦ if b then (1 : R) else 0)) h
  simp at h0 h1
  have hD : D = 0 := by linear_combination h1 - h0
  have hAB : A = B := sub_eq_zero.mp h0
  refine ⟨hD, hAB, ?_⟩
  rw [hD, hAB]
  simp [add_mul, add_assoc]

/-- The layer hyperplane, with arbitrary total weights for the five layers. -/
abbrev LayerHyperplane (c : Fin 5 → K) := {h : Fin 5 → K // ∑ m, c m * h m = 0}

theorem layer_coordinate_witness (c : Fin 5 → K) (m n : Fin 5)
    (hmn : m ≠ n) (hn : c n ≠ 0) : ∃ h : LayerHyperplane c, h.val m = 1 := by
  let h : Fin 5 → K := Pi.single m (1 : K) -
    fun i ↦ (c m / c n) * (Pi.single n (1 : K) : Fin 5 → K) i
  have hs : (∑ i, c i * h i) = 0 := by
    simp [h, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite]
    field_simp
    ring
  refine ⟨⟨h, hs⟩, ?_⟩
  simp [h, Pi.single_apply, hmn]

/-- Endpoint units make every layer coordinate nonzero as a functional
on the layer hyperplane. No interior layer sum is inverted. -/
theorem layer_coordinate_nonzero (c : Fin 5 → K) (hc0 : c 0 ≠ 0) (hc4 : c 4 ≠ 0)
    (m : Fin 5) : ∃ h : LayerHyperplane c, h.val m ≠ 0 := by
  by_cases hm : m = 0
  · obtain ⟨h, hh⟩ := layer_coordinate_witness c m 4 (by simp [hm]) hc4
    exact ⟨h, by rw [hh]; exact one_ne_zero⟩
  · obtain ⟨h, hh⟩ := layer_coordinate_witness c m 0 hm hc0
    exact ⟨h, by rw [hh]; exact one_ne_zero⟩

/-- The proportionality step in §4.4, from the commuted equations (8). -/
theorem layered_proportionality [CharZero K] (c : Fin 5 → K)
    (hc0 : c 0 ≠ 0) (hc4 : c 4 ≠ 0) (A : LayerHyperplane c → Fin 5 → K)
    (hcomm : ∀ h k : LayerHyperplane c, ∀ m,
      2 * (A h m * k.val m - A k m * h.val m) =
        ∑ n : Fin 5, (Nat.choose 4 n.val : K) * (A h n * k.val n - A k n * h.val n)) :
    ∃ lam : Fin 5 → K, ∀ h : LayerHyperplane c, ∀ m, A h m = lam m * h.val m := by
  have hwedge : ∀ h k : LayerHyperplane c, ∀ m,
      A h m * k.val m = A k m * h.val m := by
    intro h k m
    exact sub_eq_zero.mp (layer_commutator_zero
      (fun n ↦ A h n * k.val n - A k n * h.val n) (hcomm h k) m)
  have hprop : ∀ m, ∃ a : K, ∀ h : LayerHyperplane c, A h m = a * h.val m := by
    intro m
    exact proportional_of_wedge_zero (fun h ↦ A h m) (fun h ↦ h.val m)
      (layer_coordinate_nonzero c hc0 hc4 m) (fun h k ↦ hwedge h k m)
  choose lam hlam using hprop
  exact ⟨lam, fun h m ↦ hlam m h⟩

/-- The two scalar equations for a six-level tangent cube. -/
def SixLayerTangent (c : Fin 5 → K) (H : Fin 6 → K) : Prop :=
  (∑ m, c m * H m.castSucc) = 0 ∧ (∑ m, c m * H m.succ) = 0

/-- Lift a lower five-level tangent profile by solving for its last level. -/
def lowerLayerLift (c : Fin 5 → K) (h : LayerHyperplane c) : Fin 6 → K :=
  Fin.lastCases (-(∑ m : Fin 4, c m.castSucc * h.val m.succ) / c 4) h.val

@[simp] theorem lowerLayerLift_projection (c : Fin 5 → K) (h : LayerHyperplane c)
    (m : Fin 5) : lowerLayerLift c h m.castSucc = h.val m := by
  exact Fin.lastCases_castSucc m

theorem lowerLayerLift_tangent (c : Fin 5 → K) (hc4 : c 4 ≠ 0) (h : LayerHyperplane c) :
    SixLayerTangent c (lowerLayerLift c h) := by
  constructor
  · simpa [lowerLayerLift_projection] using h.property
  · rw [Fin.sum_univ_castSucc]
    have he : ∀ m : Fin 4, lowerLayerLift c h m.castSucc.succ = h.val m.succ := by
      intro m
      change lowerLayerLift c h m.succ.castSucc = h.val m.succ
      exact lowerLayerLift_projection c h m.succ
    simp only [he]
    change (∑ m : Fin 4, c m.castSucc * h.val m.succ) +
      c 4 * (-(∑ m : Fin 4, c m.castSucc * h.val m.succ) / c 4) = 0
    field_simp
    ring

/-- Lift an upper five-level tangent profile by solving for its first level. -/
def upperLayerLift (c : Fin 5 → K) (h : LayerHyperplane c) : Fin 6 → K :=
  Fin.cases (-(∑ m : Fin 4, c m.succ * h.val m.castSucc) / c 0) h.val

@[simp] theorem upperLayerLift_projection (c : Fin 5 → K) (h : LayerHyperplane c)
    (m : Fin 5) : upperLayerLift c h m.succ = h.val m := rfl

theorem upperLayerLift_tangent (c : Fin 5 → K) (hc0 : c 0 ≠ 0) (h : LayerHyperplane c) :
    SixLayerTangent c (upperLayerLift c h) := by
  constructor
  · rw [Fin.sum_univ_succ]
    have he : ∀ m : Fin 4, upperLayerLift c h m.succ.castSucc = h.val m.castSucc := by
      intro m
      change upperLayerLift c h m.castSucc.succ = h.val m.castSucc
      exact upperLayerLift_projection c h m.castSucc
    simp only [he]
    change c 0 * (-(∑ m : Fin 4, c m.succ * h.val m.castSucc) / c 0) +
      (∑ m : Fin 4, c m.succ * h.val m.castSucc) = 0
    field_simp
    ring
  · simpa only [upperLayerLift_projection] using h.property

/-- Stability of the mixed moment identity under arbitrary further tangent
differentiation, expressed using its moment-null residual direction. -/
theorem mixed_replacement_iterated_zero [Infinite K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {scalar : K} {F G : MvPolynomial (Bool × SliceVertex) K}
    (hpair : NormalizedPairEquation r k scalar
      (fun A B ↦ eval (concatenate A B) F) (fun A B ↦ eval (concatenate A B) G))
    (q : Slice K) (hq : sigma q = 0) (v : SliceVertex)
    (ws : List ((Bool × SliceVertex) → K)) (hws : ∀ w ∈ ws, sigma w = 0)
    (y : (Bool × SliceVertex) → K) (hy : sigma y = 0) :
    eval y (iteratedDirectional ws (directional (concatenate 0 q)
      (directional (concatenate (momentResidual r k v) 0) F))) = 0 := by
  apply iterated_tangent_differentiation _ ws hws y hy
  intro x hx
  let A : Slice K := fun a ↦ x (false, a)
  let B : Slice K := fun a ↦ x (true, a)
  have he : concatenate A B = x := by
    funext ⟨b, a⟩
    cases b <;> rfl
  have hAB : sigma A + sigma B = 0 := by
    rw [← sigma_concatenate, he]
    exact hx
  simpa only [he] using mixed_directional_zero hr hpair A B (momentResidual r k v) q hAB
    (sigma_momentResidual r k v) (moment_momentResidual r k v) hq

/-- The normalized full-face Segre weights `g_v`. -/
def segreWeight (r : Fin 4 → K) (v : Finset (Fin 4)) : K :=
  ∏ i ∈ Finset.univ \ v, r i

@[simp] theorem segreWeight_top (r : Fin 4 → K) : segreWeight r Finset.univ = 1 := by
  simp [segreWeight]

theorem segreWeight_ne_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (v : Finset (Fin 4)) :
    segreWeight r v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr i)

theorem segreWeight_singleton (r : Fin 4 → K) (i : Fin 4) :
    r i * segreWeight r {i} = segreWeight r ∅ := by
  simp only [segreWeight, Finset.sdiff_singleton_eq_erase, Finset.sdiff_empty]
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)

end IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

end
