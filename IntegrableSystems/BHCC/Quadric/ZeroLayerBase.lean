module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.IrreducibleConverse4Support

/-!
# Shared infrastructure for zero-layer exclusions (`Z0`, `Z1`, `Z2`)

This module provides:
1. Five-cube index combinatorics (`dIdx`, `missPair`, `lowerInit`, `upperInit`, `lowVerts`).
2. Multiaffine quadric decompositions (`topSlope`, `topFree`, `tripleLin`, `lowPart`) and
   exact coefficient consequences of `layerA P = 0` and `layerPoly P = 0`.
3. The linear variable-elimination homomorphism `elimVarHom` (proving `L ∣ f ↔ elimVarHom f = 0`,
   primality of nonconstant affine-linear polynomials, and degree-1 division).
4. Exact polynomial formulas for `lowerA4`, `lowerB4`, `upperA4`, `upperB4` of a multiaffine
   quadric in the 26-variable ring `MvPolynomial (Cube.InitialVertex 4) K`.
5. The five-row high-coordinate matrix kernel classification (`highKernel_cases`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section Combinatorics

/-- For `j ≠ i` in `Fin 5`, the index `d_i(j) ∈ Fin 4` (`j` if `j < i`, else `j - 1`). -/
def dIdx (i j : Fin 5) : Fin 4 :=
  if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem dIdx_succAbove (i : Fin 5) (n : Fin 4) : dIdx i (i.succAbove n) = n := by
  revert i n; decide

theorem succAbove_dIdx {i j : Fin 5} (hji : j ≠ i) : i.succAbove (dIdx i j) = j := by
  revert i j hji; decide

theorem dIdx_inj {i j₁ j₂ : Fin 5} (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i) (heq : dIdx i j₁ = dIdx i j₂) :
    j₁ = j₂ := by
  rw [← succAbove_dIdx h₁, ← succAbove_dIdx h₂, heq]

theorem dIdx_lt_dIdx {i j k : Fin 5} (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    dIdx i j < dIdx i k := by
  revert i j k hj hk hjk; decide

theorem dIdx_lt_dIdx_iff {i j k : Fin 5} (hj : j ≠ i) (hk : k ≠ i) :
    dIdx i j < dIdx i k ↔ j < k := by
  revert i j k hj hk; decide

theorem upperPos_eq_lagW3 {i j : Fin 5} (hji : j ≠ i) : upperPos i j = lagW3 (dIdx i j) := by
  revert i j hji; decide

theorem weight_lagW3 (n : Fin 4) : Cube.weight (lagW3 n) = 3 := by
  revert n; decide

theorem lagW3_ne_top4V (n : Fin 4) : lagW3 n ≠ top4V := by
  revert n; decide

theorem lagW3_injective : Function.Injective lagW3 := by
  decide

theorem weight_eq_three_iff (v : Vertex 4) : Cube.weight v = 3 ↔ ∃ n : Fin 4, v = lagW3 n := by
  revert v; decide

theorem weight_le_two_iff (v : Vertex 4) :
    Cube.weight v ≤ 2 ↔ v ≠ top4V ∧ ∀ n : Fin 4, v ≠ lagW3 n := by
  revert v; decide

theorem vertex4_cases (v : Vertex 4) :
    Cube.weight v ≤ 2 ∨ (∃ n : Fin 4, v = lagW3 n) ∨ v = top4V := by
  revert v; decide

/-- The finset of four-cube vertices of Hamming weight at most two. -/
def lowVerts : Finset (Vertex 4) :=
  Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v ≤ 2

theorem mem_lowVerts {v : Vertex 4} : v ∈ lowVerts ↔ Cube.weight v ≤ 2 := by
  simp [lowVerts]

theorem weight_insertNth_true_lt_four {i : Fin 5} {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth i true v) < 4 := by
  revert i v hv; decide

/-- Initial vertex `ι_j^0(v)` for a non-top four-cube vertex `v`. -/
def lowerInit (j : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) : InitialVertex 4 :=
  ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩

/-- Initial vertex `ι_i^1(v)` for a low-weight four-cube vertex `v` (`|v| ≤ 2`). -/
def upperInit (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) : InitialVertex 4 :=
  ⟨Fin.insertNth i true v, weight_insertNth_true_lt_four hv⟩

theorem lowerInit_val_self (j : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    (lowerInit j v hv).val j = false := by
  simp [lowerInit]

theorem upperInit_val_self (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    (upperInit i v hv).val i = true := by
  simp [upperInit]

theorem lowerInit_injective (j : Fin 5) {u v : Vertex 4} (hu : u ≠ top4V) (hv : v ≠ top4V)
    (heq : lowerInit j u hu = lowerInit j v hv) : u = v := by
  have h1 : (Fin.insertNth j false u : Vertex 5) = Fin.insertNth j false v :=
    congrArg Subtype.val heq
  have h2 := congrArg (Fin.removeNth j) h1
  simpa using h2

theorem upperInit_injective (i : Fin 5) {u v : Vertex 4} (hu : Cube.weight u ≤ 2)
    (hv : Cube.weight v ≤ 2) (heq : upperInit i u hu = upperInit i v hv) : u = v := by
  have h1 : (Fin.insertNth i true u : Vertex 5) = Fin.insertNth i true v :=
    congrArg Subtype.val heq
  have h2 := congrArg (Fin.removeNth i) h1
  simpa using h2

/-- The weight-three initial vertex `S \ {i, j}` (false at `i` and `j`, true elsewhere). -/
def missPair (i j : Fin 5) (hij : i ≠ j) : InitialVertex 4 :=
  ⟨fun k ↦ decide (k ≠ i ∧ k ≠ j), by revert i j hij; decide⟩

theorem missPair_symm {i j : Fin 5} (hij : i ≠ j) :
    missPair i j hij = missPair j i hij.symm := by
  apply Subtype.ext
  funext k
  simp [missPair, and_comm]

theorem missPair_val_left {i j : Fin 5} (hij : i ≠ j) : (missPair i j hij).val i = false := by
  simp [missPair]

theorem missPair_val_right {i j : Fin 5} (hij : i ≠ j) : (missPair i j hij).val j = false := by
  simp [missPair]

theorem missPair_val_of_ne {i j k : Fin 5} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (missPair i j hij).val k = true := by
  simp [missPair, hki, hkj]

theorem weight_missPair {i j : Fin 5} (hij : i ≠ j) :
    Cube.weight (missPair i j hij).val = 3 := by
  revert i j hij; decide

theorem lowerInit_lagW3_dIdx {j i : Fin 5} (hij : i ≠ j) :
    lowerInit j (lagW3 (dIdx j i)) (lagW3_ne_top4V _) = missPair i j hij := by
  revert j i hij; decide

theorem lowerInit_lagW3_succAbove (j : Fin 5) (n : Fin 4) :
    lowerInit j (lagW3 n) (lagW3_ne_top4V n) =
      missPair j (j.succAbove n) (Fin.succAbove_ne j n).symm := by
  revert j n; decide

theorem missPair_eq_iff {i₁ j₁ i₂ j₂ : Fin 5} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    missPair i₁ j₁ h₁ = missPair i₂ j₂ h₂ ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  revert i₁ j₁ i₂ j₂ h₁ h₂; decide

theorem missPair_ne_upperInit_left {i j : Fin 5} (hij : i ≠ j) {v : Vertex 4}
    (hv : Cube.weight v ≤ 2) : missPair i j hij ≠ upperInit i v hv := by
  intro h
  have h1 := congrArg (fun x : InitialVertex 4 ↦ x.val i) h
  rw [missPair_val_left, upperInit_val_self] at h1
  exact Bool.noConfusion h1

theorem missPair_ne_upperInit_right {i j : Fin 5} (hij : i ≠ j) {v : Vertex 4}
    (hv : Cube.weight v ≤ 2) : missPair i j hij ≠ upperInit j v hv := by
  rw [missPair_symm]
  exact missPair_ne_upperInit_left hij.symm hv

theorem exists_missPair_of_weight_three (w : InitialVertex 4) (hw : Cube.weight w.val = 3) :
    ∃ (i j : Fin 5) (hij : i ≠ j), i < j ∧ w = missPair i j hij := by
  revert w hw; decide

theorem weight_lowerInit (j : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (lowerInit j v hv).val = Cube.weight v := by
  revert j v hv; decide

theorem weight_upperInit (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (upperInit i v hv).val = Cube.weight v + 1 := by
  revert i v hv; decide

theorem upperInit_bot4V_val (i : Fin 5) :
    (upperInit i bot4V (by decide)).val = fun k : Fin 5 ↦ decide (k = i) := by
  revert i; decide

theorem weight_eq_zero_iff (v : Vertex 4) : Cube.weight v = 0 ↔ v = bot4V := by
  revert v; decide

theorem weight_eq_four_iff (v : Vertex 4) : Cube.weight v = 4 ↔ v = top4V := by
  revert v; decide

end Combinatorics

section QuadricDecomp

variable {K : Type*} [Field K]

/-- The top couplings `h_v = q_{T, v}` (note `h_T = 0` and `h_{ν_n} = r_n`). -/
noncomputable def hCoeff (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : K :=
  quadCoeff P top4V v

/-- The triple-triple couplings `s_{nm} = q_{ν_n, ν_m}`. -/
noncomputable def sCoeff (P : MvPolynomial (Vertex 4) K) (n m : Fin 4) : K :=
  quadCoeff P (lagW3 n) (lagW3 m)

@[simp] theorem hCoeff_top4V (P : MvPolynomial (Vertex 4) K) : hCoeff P top4V = 0 :=
  quadCoeff_self P top4V

@[simp] theorem hCoeff_lagW3 (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    hCoeff P (lagW3 n) = rCoeff P n := rfl

theorem sCoeff_symm (P : MvPolynomial (Vertex 4) K) (n m : Fin 4) :
    sCoeff P n m = sCoeff P m n :=
  quadCoeff_symm P (lagW3 n) (lagW3 m)

@[simp] theorem sCoeff_self (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    sCoeff P n n = 0 :=
  quadCoeff_self P (lagW3 n)

theorem linCoeff_zero (v : Vertex 4) : linCoeff (0 : MvPolynomial (Vertex 4) K) v = 0 := by
  simp [linCoeff]

theorem linCoeff_add (P Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    linCoeff (P + Q) v = linCoeff P v + linCoeff Q v := by
  simp [linCoeff]

theorem linCoeff_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    linCoeff (C c * P) v = c * linCoeff P v := by
  simp [linCoeff]

theorem quadCoeff_zero (u v : Vertex 4) : quadCoeff (0 : MvPolynomial (Vertex 4) K) u v = 0 := by
  simp [quadCoeff]

theorem quadCoeff_add (P Q : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff (P + Q) u v = quadCoeff P u v + quadCoeff Q u v := by
  by_cases h : u = v <;> simp [quadCoeff, h]

theorem quadCoeff_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff (C c * P) u v = c * quadCoeff P u v := by
  by_cases h : u = v <;> simp [quadCoeff, h]

theorem hCoeff_zero (v : Vertex 4) : hCoeff (0 : MvPolynomial (Vertex 4) K) v = 0 :=
  quadCoeff_zero top4V v

theorem hCoeff_add (P Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    hCoeff (P + Q) v = hCoeff P v + hCoeff Q v :=
  quadCoeff_add P Q top4V v

theorem hCoeff_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    hCoeff (C c * P) v = c * hCoeff P v :=
  quadCoeff_C_mul c P top4V v

theorem sCoeff_zero (n m : Fin 4) : sCoeff (0 : MvPolynomial (Vertex 4) K) n m = 0 :=
  quadCoeff_zero (lagW3 n) (lagW3 m)

theorem sCoeff_add (P Q : MvPolynomial (Vertex 4) K) (n m : Fin 4) :
    sCoeff (P + Q) n m = sCoeff P n m + sCoeff Q n m :=
  quadCoeff_add P Q (lagW3 n) (lagW3 m)

theorem sCoeff_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (n m : Fin 4) :
    sCoeff (C c * P) n m = c * sCoeff P n m :=
  quadCoeff_C_mul c P (lagW3 n) (lagW3 m)

private theorem linCoeff_one (v : Vertex 4) :
    linCoeff (1 : MvPolynomial (Vertex 4) K) v = 0 := by
  have hne : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single v 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp [linCoeff, coeff_one, hne]

private theorem linCoeff_X (u v : Vertex 4) :
    linCoeff (X u : MvPolynomial (Vertex 4) K) v = if u = v then 1 else 0 := by
  simp [linCoeff, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem linCoeff_X_mul_X {u w : Vertex 4} (huw : u ≠ w) (v : Vertex 4) :
    linCoeff (X u * X w : MvPolynomial (Vertex 4) K) v = 0 := by
  have _ := huw
  have hmon : (X u * X w : MvPolynomial (Vertex 4) K) =
      monomial (Finsupp.single u 1 + Finsupp.single w 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hne : Finsupp.single u (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single v 1 := by
    intro h
    have hs := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl] at hs
    omega
  simp [linCoeff, hmon, coeff_monomial, hne]

private theorem quadCoeff_one (a b : Vertex 4) :
    quadCoeff (1 : MvPolynomial (Vertex 4) K) a b = 0 := by
  by_cases hab : a = b
  · simp [quadCoeff, hab]
  · have hne : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h
      have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f a) h
      simp [hab] at this
    simp [quadCoeff, hab, coeff_one, hne]

private theorem quadCoeff_X (v a b : Vertex 4) :
    quadCoeff (X v : MvPolynomial (Vertex 4) K) a b = 0 := by
  by_cases hab : a = b
  · simp [quadCoeff, hab]
  · have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h
      have hs := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
      rw [Finsupp.sum_single_index rfl,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hs
      omega
    simp [quadCoeff, hab, coeff_X, hne]

private theorem quadCoeff_X_mul_X {u w : Vertex 4} (huw : u ≠ w) (a b : Vertex 4) :
    quadCoeff (X u * X w : MvPolynomial (Vertex 4) K) a b =
      if (u = a ∧ w = b) ∨ (u = b ∧ w = a) then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hfalse : ¬((u = a ∧ w = a) ∨ (u = a ∧ w = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huw rfl
    rw [ite_eq_right hfalse]
    simp [quadCoeff]
  · have hmon : (X u * X w : MvPolynomial (Vertex 4) K) =
        monomial (Finsupp.single u 1 + Finsupp.single w 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    simp only [quadCoeff, hab, ite_false, hmon, coeff_monomial]
    congr 1
    apply propext
    constructor
    · intro heq
      have ha := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f a) heq
      have hb := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f b) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hab, Ne.symm hab,
        ite_false, add_zero, zero_add] at ha hb
      by_cases hua : u = a
      · subst hua
        have hwb : w = b := by by_contra h; simp [hab, h] at hb
        exact Or.inl ⟨rfl, hwb⟩
      · have hwa : w = a := by by_contra h; simp [hua, h] at ha
        subst hwa
        have hub : u = b := by by_contra h; simp [h] at hb; exact hab hb
        exact Or.inr ⟨hub, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _

/-- Top solving slope `L = ∂_T P`. -/
noncomputable def topSlope (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  pderiv top4V P

/-- Top-free part `M = P|_{X_T = 0}`. -/
noncomputable def topFree (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P

/-- The low-weight polynomial `D(U) = P|_{X_v = 0 for |v| ≥ 3}`. -/
noncomputable def lowPart (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v : Vertex 4 ↦ if Cube.weight v ≤ 2 then X v else 0) P

/-- The affine coefficient `C_n(U) = b_{ν_n} + ∑_{|v| ≤ 2} q_{ν_n, v} X_v` of triple `ν_n`. -/
noncomputable def tripleLin (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    MvPolynomial (Vertex 4) K :=
  C (linCoeff P (lagW3 n)) + ∑ v ∈ lowVerts, C (quadCoeff P (lagW3 n) v) * X v

theorem tripleLin_zero (n : Fin 4) :
    tripleLin (0 : MvPolynomial (Vertex 4) K) n = 0 := by
  simp [tripleLin, linCoeff_zero, quadCoeff_zero]

theorem tripleLin_add (P Q : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    tripleLin (P + Q) n = tripleLin P n + tripleLin Q n := by
  simp only [tripleLin, linCoeff_add, quadCoeff_add, map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem tripleLin_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    tripleLin (C c * P) n = C c * tripleLin P n := by
  simp only [tripleLin, linCoeff_C_mul, quadCoeff_C_mul, map_mul, mul_add, Finset.mul_sum,
    mul_assoc]

theorem topSlope_eq {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    topSlope P = C (linCoeff P top4V) + ∑ v : Vertex 4, C (hCoeff P v) * X v :=
  pderiv_eq_of_isQuadric h top4V

theorem eq_topSlope_add_topFree {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    P = X top4V * topSlope P + topFree P := by
  refine quadric_linear_ind h (fun Q ↦ Q = X top4V * topSlope Q + topFree Q) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [topSlope, topFree]
  · intro p q hp hq
    simp only [topSlope, topFree, map_add] at hp hq ⊢
    linear_combination hp + hq
  · intro c p hp
    simp only [topSlope, topFree, map_mul, Derivation.leibniz, pderiv_C, aeval_C, algebraMap_eq] at hp ⊢
    linear_combination C c * hp
  · simp [topSlope, topFree]
  · intro v
    by_cases hv : v = top4V
    · subst hv; simp [topSlope, topFree]
    · simp [topSlope, topFree, pderiv_X, hv]
  · intro u v huv
    simp only [topSlope, topFree, map_mul, Derivation.leibniz, pderiv_X, aeval_X]
    by_cases hu : u = top4V
    · subst hu
      have hv : v ≠ top4V := Ne.symm huv
      simp [hv, mul_comm]
    · by_cases hv : v = top4V
      · subst hv
        simp [hu, mul_comm]
      · simp [hu, hv]

theorem top4V_notMem_vars_topSlope {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    top4V ∉ (topSlope P).vars := by
  classical
  rw [topSlope_eq h]
  intro hmem
  have h1 := vars_add_subset _ _ hmem
  rw [vars_C, Finset.empty_union] at h1
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h1)
  by_cases hvt : v = top4V
  · subst hvt; simp [hCoeff_top4V] at hv
  · have h2 := vars_mul _ _ hv
    rw [vars_C, Finset.empty_union, vars_X] at h2
    exact hvt (Finset.mem_singleton.mp h2).symm

theorem top4V_notMem_vars_topFree (P : MvPolynomial (Vertex 4) K) :
    top4V ∉ (topFree P).vars := by
  classical
  intro hmem
  have h := CubeType.vars_aeval_update_subset top4V (0 : MvPolynomial (Vertex 4) K) P hmem
  simp at h

/-- Decomposition of `topFree P` into low-weight terms, linear triple terms, and quadratic
triple-triple terms. -/
theorem topFree_eq_split {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    topFree P =
      lowPart P +
      ∑ n : Fin 4, X (lagW3 n) * tripleLin P n +
      ∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0 := by
  refine quadric_linear_ind h (fun Q ↦
      topFree Q =
        lowPart Q +
        ∑ n : Fin 4, X (lagW3 n) * tripleLin Q n +
        ∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (sCoeff Q n m) * X (lagW3 n) * X (lagW3 m) else 0)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [topFree, lowPart, tripleLin_zero, sCoeff_zero]
  · intro p q hp hq
    simp only [topFree, lowPart, map_add, tripleLin_add, sCoeff_add, mul_add,
      Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
    have hs : (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then (C (sCoeff p n m) + C (sCoeff q n m)) * X (lagW3 n) * X (lagW3 m) else 0) =
      (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C (sCoeff p n m) * X (lagW3 n) * X (lagW3 m) else 0) +
      (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C (sCoeff q n m) * X (lagW3 n) * X (lagW3 m) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [hs]; ring
  · intro c p hp
    simp only [topFree, lowPart, map_mul, aeval_C, algebraMap_eq, tripleLin_C_mul,
      sCoeff_C_mul] at hp ⊢
    rw [hp]
    have hs1 : (∑ n : Fin 4, X (lagW3 n) * (C c * tripleLin p n)) =
        C c * ∑ n : Fin 4, X (lagW3 n) * tripleLin p n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hs2 : (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C c * C (sCoeff p n m) * X (lagW3 n) * X (lagW3 m) else 0) =
        C c * ∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (sCoeff p n m) * X (lagW3 n) * X (lagW3 m) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [hs1, hs2]; ring
  · simp [topFree, lowPart, tripleLin, linCoeff_one, quadCoeff_one, sCoeff]
  · intro v
    simp only [topFree, lowPart, aeval_X, tripleLin, linCoeff_X, quadCoeff_X, sCoeff,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero, ite_self]
    rcases vertex4_cases v with hv | ⟨n, rfl⟩ | rfl
    · have hne : v ≠ top4V := (weight_le_two_iff v).mp hv |>.1
      have hnl : ∀ n, v ≠ lagW3 n := (weight_le_two_iff v).mp hv |>.2
      simp [hv, update_of_ne hne, hnl]
    · have hne : lagW3 n ≠ top4V := lagW3_ne_top4V n
      have hnotle : ¬ Cube.weight (lagW3 n) ≤ 2 := by rw [weight_lagW3]; omega
      simp only [update_of_ne hne, hnotle, ite_false, zero_add]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have : lagW3 n ≠ lagW3 m := fun h ↦ hmn (lagW3_injective h).symm
        simp [this]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    · have hnotle : ¬ Cube.weight top4V ≤ 2 := by decide
      have hnl : ∀ n, top4V ≠ lagW3 n := fun n h ↦ lagW3_ne_top4V n h.symm
      simp [hnotle, hnl]
  · intro u v huv
    simp only [topFree, lowPart, map_mul, aeval_X, tripleLin, linCoeff_X_mul_X huv,
      quadCoeff_X_mul_X huv, sCoeff, map_zero, zero_add]
    rcases vertex4_cases u with hu | ⟨a, rfl⟩ | rfl <;>
      rcases vertex4_cases v with hv | ⟨b, rfl⟩ | rfl
    · have hu' := (weight_le_two_iff u).mp hu
      have hv' := (weight_le_two_iff v).mp hv
      have hnot : ∀ (n : Fin 4) (w : Vertex 4),
          ¬((u = lagW3 n ∧ v = w) ∨ (u = w ∧ v = lagW3 n)) := by
        rintro n w (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hu'.2 n h1
        · exact hv'.2 n h2
      simp [hu, hv, update_of_ne hu'.1, update_of_ne hv'.1, hnot]
    · have hu' := (weight_le_two_iff u).mp hu
      have hbnot : ¬ Cube.weight (lagW3 b) ≤ 2 := by rw [weight_lagW3]; omega
      simp only [update_of_ne hu'.1, update_of_ne (lagW3_ne_top4V b), hu, hbnot, ite_true,
        ite_false, mul_zero, zero_add]
      have hs0 : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (u = lagW3 n ∧ lagW3 b = lagW3 m) ∨
              (u = lagW3 m ∧ lagW3 b = lagW3 n) then (1 : K) else 0) *
            X (lagW3 n) * X (lagW3 m) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        have hfalse : ¬((u = lagW3 n ∧ lagW3 b = lagW3 m) ∨ (u = lagW3 m ∧ lagW3 b = lagW3 n)) := by
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hu'.2 _ h1
        simp [hfalse]
      rw [hs0, add_zero]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single u]
        · simp [mul_comm]
        · intro w _ hwu
          have hf : ¬((u = lagW3 b ∧ lagW3 b = w) ∨ (u = w ∧ lagW3 b = lagW3 b)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hu'.2 b h1
            · exact hwu h1.symm
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
        · intro hu_mem; exact absurd (mem_lowVerts.mpr hu) hu_mem
      · intro n _ hnb
        have hzero : ∀ w ∈ lowVerts,
            C (if (u = lagW3 n ∧ lagW3 b = w) ∨ (u = w ∧ lagW3 b = lagW3 n) then (1 : K) else 0) *
              X w = 0 := by
          intro w _
          have hf : ¬((u = lagW3 n ∧ lagW3 b = w) ∨ (u = w ∧ lagW3 b = lagW3 n)) := by
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hu'.2 n h1
            · exact hnb (lagW3_injective h2).symm
          simp [hf]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · have hvnot : ¬ Cube.weight top4V ≤ 2 := by decide
      have hnl : ∀ n, top4V ≠ lagW3 n := fun n h ↦ lagW3_ne_top4V n h.symm
      have hu' := (weight_le_two_iff u).mp hu
      have h1 : ∀ (n : Fin 4) (w : Vertex 4), w ∈ lowVerts →
          ¬((u = lagW3 n ∧ top4V = w) ∨ (u = w ∧ top4V = lagW3 n)) := by
        rintro n w _ (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hu'.2 n h1
        · exact hnl n h2
      have h2 : ∀ (n m : Fin 4),
          ¬((u = lagW3 n ∧ top4V = lagW3 m) ∨ (u = lagW3 m ∧ top4V = lagW3 n)) := by
        rintro n m (⟨_, h⟩ | ⟨_, h⟩) <;> exact hnl _ h
      simp only [update_self, mul_zero, hvnot, ite_false, zero_add]
      symm
      rw [add_eq_zero_iff_eq_neg]
      have ha : (∑ n : Fin 4, X (lagW3 n) *
          ∑ w ∈ lowVerts, C (if (u = lagW3 n ∧ top4V = w) ∨ (u = w ∧ top4V = lagW3 n)
            then (1 : K) else 0) * X w) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by
          rw [Finset.sum_eq_zero fun w hw ↦ by simp [h1 n w hw], mul_zero]
      have hb : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (u = lagW3 n ∧ top4V = lagW3 m) ∨ (u = lagW3 m ∧ top4V = lagW3 n)
            then (1 : K) else 0) * X (lagW3 n) * X (lagW3 m) else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [h2 n m]
      rw [ha, hb, neg_zero]
    · have hv' := (weight_le_two_iff v).mp hv
      have hanot : ¬ Cube.weight (lagW3 a) ≤ 2 := by rw [weight_lagW3]; omega
      simp only [update_of_ne (lagW3_ne_top4V a), update_of_ne hv'.1, hanot, hv, ite_true,
        ite_false, zero_mul, zero_add]
      have hs0 : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (lagW3 a = lagW3 n ∧ v = lagW3 m) ∨
              (lagW3 a = lagW3 m ∧ v = lagW3 n) then (1 : K) else 0) *
            X (lagW3 n) * X (lagW3 m) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        have hfalse : ¬((lagW3 a = lagW3 n ∧ v = lagW3 m) ∨ (lagW3 a = lagW3 m ∧ v = lagW3 n)) := by
          rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact hv'.2 _ h2
        simp [hfalse]
      rw [hs0, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hwv
          have hf : ¬((lagW3 a = lagW3 a ∧ v = w) ∨ (lagW3 a = w ∧ v = lagW3 a)) := by
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hwv h2.symm
            · exact hv'.2 a h2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
        · intro hv_mem; exact absurd (mem_lowVerts.mpr hv) hv_mem
      · intro n _ hna
        have hzero : ∀ w ∈ lowVerts,
            C (if (lagW3 a = lagW3 n ∧ v = w) ∨ (lagW3 a = w ∧ v = lagW3 n) then (1 : K) else 0) *
              X w = 0 := by
          intro w _
          have hf : ¬((lagW3 a = lagW3 n ∧ v = w) ∨ (lagW3 a = w ∧ v = lagW3 n)) := by
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hna (lagW3_injective h1).symm
            · exact hv'.2 n h2
          simp [hf]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hab : a ≠ b := fun h ↦ huv (by rw [h])
      have hanot : ¬ Cube.weight (lagW3 a) ≤ 2 := by rw [weight_lagW3]; omega
      have hbnot : ¬ Cube.weight (lagW3 b) ≤ 2 := by rw [weight_lagW3]; omega
      simp only [update_of_ne (lagW3_ne_top4V a), update_of_ne (lagW3_ne_top4V b),
        hanot, hbnot, ite_false, mul_zero, zero_add]
      have hlin0 : (∑ n : Fin 4, X (lagW3 n) *
          ∑ w ∈ lowVerts, C (if (lagW3 a = lagW3 n ∧ lagW3 b = w) ∨
              (lagW3 a = w ∧ lagW3 b = lagW3 n) then (1 : K) else 0) * X w) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [Finset.sum_eq_zero, mul_zero]
        intro w hw
        have hw' := (weight_le_two_iff w).mp (mem_lowVerts.mp hw)
        have hf : ¬((lagW3 a = lagW3 n ∧ lagW3 b = w) ∨ (lagW3 a = w ∧ lagW3 b = lagW3 n)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hw'.2 b h2.symm
          · exact hw'.2 a h1.symm
        simp [hf]
      rw [hlin0, zero_add]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hlt]
          · intro m _ hmb
            have hf : ¬((lagW3 a = lagW3 a ∧ lagW3 b = lagW3 m) ∨
                (lagW3 a = lagW3 m ∧ lagW3 b = lagW3 a)) := by
              rintro (⟨_, h2⟩ | ⟨_, h2⟩)
              · exact hmb (lagW3_injective h2).symm
              · exact hab (lagW3_injective h2).symm
            by_cases ham : a < m
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd ham h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ham]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro n _ hna
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hnm : n < m
          · have hf : ¬((lagW3 a = lagW3 n ∧ lagW3 b = lagW3 m) ∨
                (lagW3 a = lagW3 m ∧ lagW3 b = lagW3 n)) := by
              rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
              · exact hna (lagW3_injective h1).symm
              · have := lagW3_injective h1
                have := lagW3_injective h2
                subst this; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [hgt, mul_comm]
          · intro m _ hma
            have hf : ¬((lagW3 a = lagW3 b ∧ lagW3 b = lagW3 m) ∨
                (lagW3 a = lagW3 m ∧ lagW3 b = lagW3 b)) := by
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hab (lagW3_injective h1)
              · exact hma (lagW3_injective h1).symm
            by_cases hbm : b < m
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbm h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro n _ hnb
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hnm : n < m
          · have hf : ¬((lagW3 a = lagW3 n ∧ lagW3 b = lagW3 m) ∨
                (lagW3 a = lagW3 m ∧ lagW3 b = lagW3 n)) := by
              rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
              · have := lagW3_injective h1
                have := lagW3_injective h2
                subst this; omega
              · exact hnb (lagW3_injective h2).symm
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
    · have hanot : ¬ Cube.weight (lagW3 a) ≤ 2 := by rw [weight_lagW3]; omega
      have hnl : ∀ n, top4V ≠ lagW3 n := fun n h ↦ lagW3_ne_top4V n h.symm
      have h1 : ∀ (n : Fin 4) (w : Vertex 4), w ∈ lowVerts →
          ¬((lagW3 a = lagW3 n ∧ top4V = w) ∨ (lagW3 a = w ∧ top4V = lagW3 n)) := by
        rintro n w hw (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact (weight_le_two_iff w).mp (mem_lowVerts.mp hw) |>.1 h2.symm
        · exact hnl n h2
      have h2 : ∀ (n m : Fin 4),
          ¬((lagW3 a = lagW3 n ∧ top4V = lagW3 m) ∨ (lagW3 a = lagW3 m ∧ top4V = lagW3 n)) := by
        rintro n m (⟨_, h⟩ | ⟨_, h⟩) <;> exact hnl _ h
      simp only [update_self, mul_zero, hanot, ite_false, zero_mul, zero_add]
      have ha : (∑ n : Fin 4, X (lagW3 n) *
          ∑ w ∈ lowVerts, C (if (lagW3 a = lagW3 n ∧ top4V = w) ∨
            (lagW3 a = w ∧ top4V = lagW3 n) then (1 : K) else 0) * X w) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by
          rw [Finset.sum_eq_zero fun w hw ↦ by simp [h1 n w hw], mul_zero]
      have hb : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (lagW3 a = lagW3 n ∧ top4V = lagW3 m) ∨
            (lagW3 a = lagW3 m ∧ top4V = lagW3 n) then (1 : K) else 0) *
            X (lagW3 n) * X (lagW3 m) else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [h2 n m]
      rw [ha, hb, add_zero]
    · have hv' := (weight_le_two_iff v).mp hv
      have hnl : ∀ n, top4V ≠ lagW3 n := fun n h ↦ lagW3_ne_top4V n h.symm
      have htnot : ¬ Cube.weight top4V ≤ 2 := by decide
      have h1 : ∀ (n : Fin 4) (w : Vertex 4), w ∈ lowVerts →
          ¬((top4V = lagW3 n ∧ v = w) ∨ (top4V = w ∧ v = lagW3 n)) := by
        rintro n w _ (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hnl n h1
        · exact hv'.2 n h2
      have h2 : ∀ (n m : Fin 4),
          ¬((top4V = lagW3 n ∧ v = lagW3 m) ∨ (top4V = lagW3 m ∧ v = lagW3 n)) := by
        rintro n m (⟨h, _⟩ | ⟨h, _⟩) <;> exact hnl _ h
      simp only [update_self, zero_mul, htnot, ite_false, zero_add]
      have ha : (∑ n : Fin 4, X (lagW3 n) *
          ∑ w ∈ lowVerts, C (if (top4V = lagW3 n ∧ v = w) ∨
            (top4V = w ∧ v = lagW3 n) then (1 : K) else 0) * X w) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by
          rw [Finset.sum_eq_zero fun w hw ↦ by simp [h1 n w hw], mul_zero]
      have hb : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (top4V = lagW3 n ∧ v = lagW3 m) ∨
            (top4V = lagW3 m ∧ v = lagW3 n) then (1 : K) else 0) *
            X (lagW3 n) * X (lagW3 m) else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [h2 n m]
      rw [ha, hb, add_zero]
    · have htnot : ¬ Cube.weight top4V ≤ 2 := by decide
      have hnl : ∀ n, top4V ≠ lagW3 n := fun n h ↦ lagW3_ne_top4V n h.symm
      have h1 : ∀ (n : Fin 4) (w : Vertex 4), w ∈ lowVerts →
          ¬((top4V = lagW3 n ∧ lagW3 b = w) ∨ (top4V = w ∧ lagW3 b = lagW3 n)) := by
        rintro n w hw (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hnl n h1
        · exact (weight_le_two_iff w).mp (mem_lowVerts.mp hw) |>.1 h1.symm
      have h2 : ∀ (n m : Fin 4),
          ¬((top4V = lagW3 n ∧ lagW3 b = lagW3 m) ∨ (top4V = lagW3 m ∧ lagW3 b = lagW3 n)) := by
        rintro n m (⟨h, _⟩ | ⟨h, _⟩) <;> exact hnl _ h
      simp only [update_self, zero_mul, htnot, ite_false, zero_add]
      have ha : (∑ n : Fin 4, X (lagW3 n) *
          ∑ w ∈ lowVerts, C (if (top4V = lagW3 n ∧ lagW3 b = w) ∨
            (top4V = w ∧ lagW3 b = lagW3 n) then (1 : K) else 0) * X w) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by
          rw [Finset.sum_eq_zero fun w hw ↦ by simp [h1 n w hw], mul_zero]
      have hb : (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (if (top4V = lagW3 n ∧ lagW3 b = lagW3 m) ∨
            (top4V = lagW3 m ∧ lagW3 b = lagW3 n) then (1 : K) else 0) *
            X (lagW3 n) * X (lagW3 m) else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [h2 n m]
      rw [ha, hb, add_zero]
    · exact absurd rfl huv

private theorem layerA_pair_aux (a b : Fin 5) (h44 : ¬(a = 4 ∧ b = 4)) :
    C (if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then (1 : K) else 0) * X 0 +
      rename Fin.succ (embedMid 0 1 a * embedMid 0 1 b - embedMid 0 0 a * embedMid 0 0 b) =
      if a = 4 then
        if hb : b.val < 4 then X ⟨b.val, hb⟩ else 0
      else if b = 4 then
        if ha : a.val < 4 then X ⟨a.val, ha⟩ else 0
      else 0 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd ⟨rfl, rfl⟩ h44
    | simp [embedMid]

/-- Explicit formula for `layerA P` in terms of `linCoeff P top4V` and weight-layer sums of
`hCoeff P`. -/
theorem layerA_eq_sum {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerA P = C (linCoeff P top4V) +
      ∑ k : Fin 4,
        C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val), hCoeff P v) *
          X k := by
  refine quadric_linear_ind h (fun Q ↦
      layerA Q = C (linCoeff Q top4V) +
        ∑ k : Fin 4,
          C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val), hCoeff Q v) *
            X k) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [layerA, layerAlpha_zero, layerGamma_zero, linCoeff_zero, hCoeff_zero]
  · intro p q hp hq
    simp only [layerA, layerAlpha_add, layerGamma_add, map_add, linCoeff_add, hCoeff_add,
      Finset.sum_add_distrib, add_mul] at hp hq ⊢
    linear_combination hp + hq
  · intro c p hp
    rw [layerA_C_mul, hp, linCoeff_C_mul, mul_add, ← map_mul, Finset.mul_sum]
    refine congrArg (C (c * linCoeff p top4V) + ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hCoeff_C_mul, ← Finset.mul_sum, map_mul, mul_assoc]
  · simp [layerA, layerAlpha, layerGamma, layerDelta, layerPoly, quadCoeff_one,
      linCoeff_one, hCoeff]
  · intro v
    simp only [layerA, layerAlpha, layerGamma, layerDelta, layerPoly, rename_X, eval₂_X,
      quadCoeff_X, hCoeff, linCoeff_X, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hv : v = top4V
    · subst hv; simp [embedMid]
    · have hne4 : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
      simp only [hv, ite_false, map_zero]
      generalize weightFin5 v = w at hne4 ⊢
      fin_cases w
      · simp [embedMid]
      · simp [embedMid]
      · simp [embedMid]
      · simp [embedMid]
      · exact absurd rfl hne4
  · intro u v huv
    have h44 : ¬(weightFin5 u = 4 ∧ weightFin5 v = 4) := by
      rintro ⟨hu4, hv4⟩
      exact huv (((weightFin5_eq_four_iff u).mp hu4).trans ((weightFin5_eq_four_iff v).mp hv4).symm)
    have hlA : layerA (X u * X v : MvPolynomial (Vertex 4) K) =
        C (if (weightFin5 u = 0 ∧ weightFin5 v = 4) ∨ (weightFin5 u = 4 ∧ weightFin5 v = 0)
            then (1 : K) else 0) * X 0 +
        rename Fin.succ (embedMid 0 1 (weightFin5 u) * embedMid 0 1 (weightFin5 v) -
          embedMid 0 0 (weightFin5 u) * embedMid 0 0 (weightFin5 v)) := by
      have hcond : ((u = bot4V ∧ v = top4V) ∨ (u = top4V ∧ v = bot4V)) ↔
          ((weightFin5 u = 0 ∧ weightFin5 v = 4) ∨ (weightFin5 u = 4 ∧ weightFin5 v = 0)) := by
        simp only [weightFin5_eq_zero_iff, weightFin5_eq_four_iff]
      simp only [layerA, layerAlpha, quadCoeff_X_mul_X huv, hcond, layerGamma, layerDelta,
        layerPoly, map_mul, rename_X, eval₂_mul, eval₂_X]
    rw [hlA, layerA_pair_aux (K := K) (weightFin5 u) (weightFin5 v) h44, linCoeff_X_mul_X huv,
      map_zero, zero_add]
    simp only [hCoeff, quadCoeff_X_mul_X huv]
    by_cases hu : u = top4V
    · subst hu
      have hv : v ≠ top4V := Ne.symm huv
      have hv4 : Cube.weight v < 4 := by
        have hle := Cube.CountingCompletion.weight_le v
        have hne : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
        omega
      let k₀ : Fin 4 := ⟨Cube.weight v, hv4⟩
      have hv4' : (weightFin5 v).val < 4 := hv4
      rw [weightFin5_top4V, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, dite_eq_left hv4']
      symm
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single v]
        · simp [k₀, weightFin5]
        · intro w _ hwv
          have hf : ¬((top4V = top4V ∧ v = w) ∨ (top4V = w ∧ v = top4V)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact hwv h.symm
            · exact hv h
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]
        · intro hv_mem; exact absurd (by simp [k₀]) hv_mem
      · intro k _ hkk₀
        rw [Finset.sum_eq_zero, map_zero, zero_mul]
        intro w hw
        have hwk : Cube.weight w = k.val := (Finset.mem_filter.mp hw).2
        have hf : ¬((top4V = top4V ∧ v = w) ∨ (top4V = w ∧ v = top4V)) := by
          rintro (⟨_, rfl⟩ | ⟨_, h⟩)
          · exact hkk₀ (Fin.ext hwk.symm)
          · exact hv h
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · by_cases hv : v = top4V
      · subst hv
        have hu4 : Cube.weight u < 4 := by
          have hle := Cube.CountingCompletion.weight_le u
          have hne : Cube.weight u ≠ 4 := fun h4 ↦ hu ((weight_eq_four_iff u).mp h4)
          omega
        let k₀ : Fin 4 := ⟨Cube.weight u, hu4⟩
        have hu4' : (weightFin5 u).val < 4 := hu4
        have hu_ne4 : weightFin5 u ≠ 4 := fun h4 ↦ hu ((weightFin5_eq_four_iff u).mp h4)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne4, weightFin5_top4V,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, dite_eq_left hu4']
        symm
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single u]
          · simp [k₀, weightFin5]
          · intro w _ hwu
            have hf : ¬((u = top4V ∧ top4V = w) ∨ (u = w ∧ top4V = top4V)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hu h
              · exact hwu h.symm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]
          · intro hu_mem; exact absurd (by simp [k₀]) hu_mem
        · intro k _ hkk₀
          rw [Finset.sum_eq_zero, map_zero, zero_mul]
          intro w hw
          have hwk : Cube.weight w = k.val := (Finset.mem_filter.mp hw).2
          have hf : ¬((u = top4V ∧ top4V = w) ∨ (u = w ∧ top4V = top4V)) := by
            rintro (⟨h, _⟩ | ⟨rfl, _⟩)
            · exact hu h
            · exact hkk₀ (Fin.ext hwk.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      · have hu_ne4 : weightFin5 u ≠ 4 := fun h4 ↦ hu ((weightFin5_eq_four_iff u).mp h4)
        have hv_ne4 : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne4,
          ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne4]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Finset.sum_eq_zero, map_zero, zero_mul]
        intro w _
        have hf : ¬((u = top4V ∧ v = w) ∨ (u = w ∧ v = top4V)) := by
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hu h
          · exact hv h
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]

theorem linCoeff_top4V_eq_zero_of_layerA_zero {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hA : layerA P = 0) : linCoeff P top4V = 0 := by
  have h1 := congrArg (fun f : MvPolynomial (Fin 4) K ↦ f.coeff 0) hA
  rw [layerA_eq_sum h, AddMonoidAlgebra.coeff_zero] at h1
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_true] at h1
  have hsum : (∑ k : Fin 4, C (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val),
      hCoeff P v) * X k).coeff 0 = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : Finsupp.single k (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  rw [hsum, add_zero] at h1
  exact h1

theorem sum_hCoeff_weight_eq_zero_of_layerA_zero {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hA : layerA P = 0) (k : Fin 4) :
    (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.val), hCoeff P v) = 0 := by
  have h1 := congrArg (fun f : MvPolynomial (Fin 4) K ↦ f.coeff (Finsupp.single k 1)) hA
  rw [layerA_eq_sum h, AddMonoidAlgebra.coeff_zero] at h1
  have h0ne : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single k 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, h0ne, ite_false, zero_add,
    coeff_sum] at h1
  rw [Finset.sum_eq_single k] at h1
  · rw [coeff_C_mul, coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at h1
    exact h1
  · intro j _ hjk
    have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single k 1 := fun heq ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
      simp [hjk] at this
    rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem hCoeff_bot4V_eq_zero_of_layerA_zero {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hA : layerA P = 0) : hCoeff P bot4V = 0 := by
  have h0 := sum_hCoeff_weight_eq_zero_of_layerA_zero h hA 0
  have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = (0 : Fin 4).val) = {bot4V} := by
    ext v; simp [weight_eq_zero_iff]
  rw [hfilt, Finset.sum_singleton] at h0
  exact h0

theorem sum_rCoeff_eq_zero_of_layerA_zero {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hA : layerA P = 0) : ∑ n : Fin 4, rCoeff P n = 0 := by
  have h3 := sum_hCoeff_weight_eq_zero_of_layerA_zero h hA 3
  have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = (3 : Fin 4).val) =
      Finset.univ.image lagW3 := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    change Cube.weight v = 3 ↔ ∃ a, lagW3 a = v
    rw [weight_eq_three_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ heq ↦ lagW3_injective heq)] at h3
  exact h3

theorem topSlope_eq_of_layerA_zero {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hA : layerA P = 0) :
    topSlope P = ∑ v : Vertex 4, C (hCoeff P v) * X v := by
  rw [topSlope_eq h, linCoeff_top4V_eq_zero_of_layerA_zero h hA, map_zero, zero_add]

theorem topSlope_ne_zero_of_fullSupport {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hfs : FullSupport P) : topSlope P ≠ 0 := by
  intro h0
  have hmem := hfs top4V
  rw [eq_topSlope_add_topFree h, h0, mul_zero, zero_add] at hmem
  exact top4V_notMem_vars_topFree P hmem

theorem totalDegree_topSlope_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (topSlope P).totalDegree ≤ 1 := by
  rw [topSlope_eq h]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
  exact (totalDegree_C_mul_le _ _).trans (by simp)

theorem not_dvd_topFree_of_irreducible {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) :
    ¬ topSlope P ∣ topFree P := by
  rintro ⟨Q, hQ⟩
  have hP : P = topSlope P * (X top4V + Q) := by
    conv_lhs => rw [eq_topSlope_add_topFree h.isQuadric]
    rw [hQ]; ring
  rcases h.irreducible.isUnit_or_isUnit hP with huL | huR
  · have hne : topSlope P ≠ 0 := topSlope_ne_zero_of_fullSupport h.isQuadric h.fullSupport
    obtain ⟨v, hv⟩ : ∃ v : Vertex 4, hCoeff P v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [topSlope_eq_of_layerA_zero h.isQuadric hA]
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hall v]
    have hcoeff : (topSlope P).coeff (Finsupp.single v 1) = hCoeff P v := by
      rw [topSlope_eq_of_layerA_zero h.isQuadric hA, coeff_sum]
      rw [Finset.sum_eq_single v]
      · simp [coeff_C_mul, coeff_X]
      · intro w _ hwv
        have hne' : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun heq ↦ by
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) heq
          simp [hwv] at this
        simp [coeff_C_mul, coeff_X, hne']
      · intro hv'; exact absurd (Finset.mem_univ v) hv'
    have hnil := (MvPolynomial.isUnit_iff.mp huL).2 (Finsupp.single v 1)
      (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [isNilpotent_iff_eq_zero, hcoeff] at hnil
    exact hv hnil
  · have hQtop : top4V ∉ Q.vars := by
      by_contra hmem
      have hneL : topSlope P ≠ 0 := topSlope_ne_zero_of_fullSupport h.isQuadric h.fullSupport
      have hneQ : Q ≠ 0 := fun h0 ↦ by simp [h0] at hmem
      have hdegM : (topFree P).degreeOf top4V = 0 := by
        by_contra h0; exact top4V_notMem_vars_topFree P (mem_vars_iff_degreeOf_ne_zero.mpr h0)
      rw [hQ, degreeOf_mul_eq hneL hneQ] at hdegM
      exact (mem_vars_iff_degreeOf_ne_zero.mp hmem) (Nat.eq_zero_of_add_eq_zero_left hdegM)
    have hcoeff : (X top4V + Q).coeff (Finsupp.single top4V 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hQ0 : Q.coeff (Finsupp.single top4V 1) = 0 := by
        by_contra hc
        exact hQtop ((mem_vars_iff_mem_support top4V).mpr
          ⟨Finsupp.single top4V 1, mem_support_iff.mpr hc, by simp⟩)
      rw [hQ0, add_zero]
    have hnil := (MvPolynomial.isUnit_iff.mp huR).2 (Finsupp.single top4V 1)
      (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [isNilpotent_iff_eq_zero, hcoeff] at hnil
    exact one_ne_zero hnil

end QuadricDecomp

/-! ### Section 3: Linear variable elimination and divisibility in polynomial rings -/

section LinearElim

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The `y`-free remainder `H` of a polynomial `L` obtained by setting `X y ↦ 0`. -/
noncomputable def restPoly (L : MvPolynomial σ K) (y : σ) :
    MvPolynomial {w : σ // w ≠ y} K :=
  aeval (fun w : σ ↦ if h : w = y then (0 : MvPolynomial {w : σ // w ≠ y} K) else X ⟨w, h⟩) L

/-- Any polynomial `L` of total degree at most 1 splits as `C c * X y + rename Subtype.val H`. -/
theorem linear_eq_C_mul_X_add_restPoly {L : MvPolynomial σ K} (hL : L.totalDegree ≤ 1) (y : σ) :
    L = C (L.coeff (Finsupp.single y 1)) * X y + rename Subtype.val (restPoly L y) := by
  classical
  have h1 : ∀ P : MvPolynomial σ K,
      rename (Subtype.val : {w : σ // w ≠ y} → σ) (restPoly P y) =
      aeval (update (X : σ → MvPolynomial σ K) y 0) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [restPoly]
    | add p q hp hq =>
      rw [restPoly, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | mul_X p w ih =>
      rw [restPoly, map_mul, map_mul, map_mul]
      refine congrArg₂ (· * ·) ih ?_
      simp only [aeval_X]
      by_cases hw : w = y
      · subst hw; simp
      · simp [hw]
  have haeval : ∀ (P : MvPolynomial σ K) (d : σ →₀ ℕ),
      (aeval (update (X : σ → MvPolynomial σ K) y 0) P).coeff d =
        if d y = 0 then P.coeff d else 0 := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial m a =>
      intro d
      rw [aeval_monomial, algebraMap_eq]
      by_cases hmy : m y = 0
      · have hprod : (m.prod fun i e ↦ (update (X : σ → MvPolynomial σ K) y 0 i) ^ e) =
            monomial m (1 : K) := by
          rw [Finsupp.prod]
          have hcongr : ∀ i ∈ m.support,
              (update (X : σ → MvPolynomial σ K) y 0 i) ^ m i = (X i) ^ m i := by
            intro i hi
            have hiy : i ≠ y := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hi hmy
            rw [update_of_ne hiy]
          rw [Finset.prod_congr rfl hcongr, MvPolynomial.monomial_eq]
          simp [Finsupp.prod]
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
        by_cases hmd : m = d
        · subst hmd; simp [hmy]
        · simp [hmd]
      · have hzero : (m.prod fun i e ↦ (update (X : σ → MvPolynomial σ K) y 0 i) ^ e) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmy) ?_
          rw [update_self, zero_pow hmy]
        rw [hzero, mul_zero, coeff_monomial]
        by_cases hmd : m = d
        · subst hmd; simp [hmy]
        · simp [hmd]
    | add p q hp hq =>
      intro d
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      split_ifs <;> simp
  rw [h1 L]
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X]
  by_cases hdy : d y = 0
  · have hne : Finsupp.single y (1 : ℕ) ≠ d := fun h ↦ by
      have := congrArg (fun f : σ →₀ ℕ ↦ f y) h
      simp [hdy] at this
    simp only [hne, ite_false, mul_zero, zero_add]
    rw [haeval, ite_eq_left_iff.mpr fun h ↦ absurd hdy h]
  · rw [haeval, ite_eq_right_iff.mpr fun h ↦ absurd h hdy, add_zero]
    by_cases hd : d = Finsupp.single y 1
    · subst hd; simp
    · have hne : Finsupp.single y (1 : ℕ) ≠ d := Ne.symm hd
      simp only [hne, ite_false, mul_zero]
      by_contra hLc
      have hmem : d ∈ L.support := mem_support_iff.mpr hLc
      have htot : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hmem).trans hL
      have hdy_pos : 0 < d y := Nat.pos_of_ne_zero hdy
      have hdy_le : d y ≤ d.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hdy)
      have hdy_eq : d y = 1 := by omega
      apply hd
      ext w
      by_cases hwy : w = y
      · subst hwy; simp [hdy_eq]
      · rw [Finsupp.single_eq_of_ne hwy]
        by_contra hdw
        have hpair : d y + d w ≤ d.sum (fun _ e ↦ e) :=
          Finset.add_le_sum (s := d.support) (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hdy) (Finsupp.mem_support_iff.mpr hdw) (Ne.symm hwy)
        have : 0 < d w := Nat.pos_of_ne_zero hdw
        omega

/-- The variable-elimination ring homomorphism sending `X y ↦ -C c⁻¹ * H` and fixing all other
variables. -/
noncomputable def elimVarHom (y : σ) (c : K) (H : MvPolynomial {w : σ // w ≠ y} K) :
    MvPolynomial σ K →+* MvPolynomial {w : σ // w ≠ y} K :=
  (aeval (fun w : σ ↦ if h : w = y then -C c⁻¹ * H else X ⟨w, h⟩)).toRingHom

theorem elimVarHom_C (y : σ) (c : K) (H : MvPolynomial {w : σ // w ≠ y} K) (a : K) :
    elimVarHom y c H (C a) = C a := by
  simp [elimVarHom]

theorem elimVarHom_X_self (y : σ) (c : K) (H : MvPolynomial {w : σ // w ≠ y} K) :
    elimVarHom y c H (X y) = -C c⁻¹ * H := by
  simp [elimVarHom]

theorem elimVarHom_X_ne (y : σ) (c : K) (H : MvPolynomial {w : σ // w ≠ y} K)
    {w : σ} (hwy : w ≠ y) :
    elimVarHom y c H (X w) = X ⟨w, hwy⟩ := by
  simp [elimVarHom, hwy]

theorem elimVarHom_rename_val (y : σ) (c : K) (H : MvPolynomial {w : σ // w ≠ y} K)
    (q : MvPolynomial {w : σ // w ≠ y} K) :
    elimVarHom y c H (rename Subtype.val q) = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [elimVarHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p w ih => simp [map_mul, rename_X, ih, elimVarHom_X_ne y c H w.property]

/-- Exact divisibility characterization: `elimVarHom` kills `f` iff `L ∣ f`. -/
theorem elimVarHom_eq_zero_iff {L : MvPolynomial σ K} (hL : L.totalDegree ≤ 1)
    {y : σ} (hc : L.coeff (Finsupp.single y 1) ≠ 0) (f : MvPolynomial σ K) :
    elimVarHom y (L.coeff (Finsupp.single y 1)) (restPoly L y) f = 0 ↔ L ∣ f := by
  set c := L.coeff (Finsupp.single y 1)
  set H := restPoly L y
  let e := Equiv.optionSubtypeNe y
  let Φ : MvPolynomial σ K ≃+* Polynomial (MvPolynomial {w : σ // w ≠ y} K) :=
    (renameEquiv K e.symm).toRingEquiv.trans (optionEquivLeft K {w : σ // w ≠ y}).toRingEquiv
  have hΦ_C (a : K) : Φ (C a) = Polynomial.C (C a) := by
    simp [Φ, e]
  have hΦ_Xy : Φ (X y) = Polynomial.X := by
    simp [Φ, e, Equiv.optionSubtypeNe_symm_apply]
  have hΦ_Xne (w : {w : σ // w ≠ y}) : Φ (X w.val) = Polynomial.C (X w) := by
    simp [Φ, e, Equiv.optionSubtypeNe_symm_apply, w.property]
  have hΦ_rename (q : MvPolynomial {w : σ // w ≠ y} K) :
      Φ (rename Subtype.val q) = Polynomial.C q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [hΦ_C]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p w ih => simp [map_mul, rename_X, ih, hΦ_Xne]
  have hΦ_eval (g : MvPolynomial σ K) :
      (Φ g).eval (-C c⁻¹ * H) = elimVarHom y c H g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [hΦ_C, elimVarHom_C]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p w ih =>
      rw [map_mul, Polynomial.eval_mul, map_mul, ih]
      by_cases hwy : w = y
      · subst hwy; simp [hΦ_Xy, elimVarHom_X_self]
      · have h1 := hΦ_Xne ⟨w, hwy⟩
        simp [h1, elimVarHom_X_ne y c H hwy]
  have hΦL : Φ L = Polynomial.C (C c) * (Polynomial.X - Polynomial.C (-C c⁻¹ * H)) := by
    conv_lhs => rw [linear_eq_C_mul_X_add_restPoly hL y]
    rw [map_add, map_mul, hΦ_C, hΦ_Xy, hΦ_rename]
    have hmul : Polynomial.C (C c) * Polynomial.C (-C c⁻¹ * H) = -Polynomial.C H := by
      rw [← Polynomial.C_mul, ← Polynomial.C_neg]
      congr 1
      calc C c * (-C c⁻¹ * H) = -(C (c * c⁻¹) * H) := by rw [map_mul]; ring
        _ = -H := by rw [mul_inv_cancel₀ hc, map_one, one_mul]
    rw [mul_sub, hmul, sub_neg_eq_add]
  have hunit : IsUnit (Polynomial.C (C c : MvPolynomial {w : σ // w ≠ y} K)) := by
    refine ⟨⟨Polynomial.C (C c), Polynomial.C (C c⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    · rw [← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
  rw [← hΦ_eval f, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
  constructor
  · intro hdvd
    have hdvd' : Φ L ∣ Φ f := by
      rw [hΦL]
      exact hunit.mul_left_dvd.mpr hdvd
    obtain ⟨q, hq⟩ := hdvd'
    refine ⟨Φ.symm q, ?_⟩
    apply Φ.injective
    simp [map_mul, hq]
  · rintro ⟨q, hq⟩
    have hdvd' : Φ L ∣ Φ f := ⟨Φ q, by rw [hq, map_mul]⟩
    rw [hΦL] at hdvd'
    exact hunit.mul_left_dvd.mp hdvd'

/-- Any nonconstant affine-linear polynomial in `MvPolynomial σ K` is prime. -/
theorem prime_of_totalDegree_le_one {L : MvPolynomial σ K} (hL : L.totalDegree ≤ 1)
    {y : σ} (hc : L.coeff (Finsupp.single y 1) ≠ 0) : Prime L := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0; simp at hc
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have h0 := (elimVarHom_eq_zero_iff hL hc L).mpr dvd_rfl
    have h1 := congrArg (elimVarHom y (L.coeff (Finsupp.single y 1)) (restPoly L y)) hg
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  · intro a b hab
    have h0 := (elimVarHom_eq_zero_iff hL hc (a * b)).mpr hab
    rw [map_mul, mul_eq_zero] at h0
    exact h0.imp (elimVarHom_eq_zero_iff hL hc a).mp (elimVarHom_eq_zero_iff hL hc b).mp

/-- If a nonconstant affine-linear polynomial `L` divides a polynomial `f` of total degree at
most 1, then `f = C μ * L` for some scalar `μ ∈ K`. -/
theorem eq_C_mul_of_dvd_totalDegree_le_one {L f : MvPolynomial σ K}
    (hL : L.totalDegree ≤ 1) (hf : f.totalDegree ≤ 1)
    {y : σ} (hc : L.coeff (Finsupp.single y 1) ≠ 0) (hdvd : L ∣ f) :
    ∃ μ : K, f = C μ * L := by
  classical
  obtain ⟨g, hg⟩ := hdvd
  by_cases hg0 : g = 0
  · subst hg0; exact ⟨0, by simp [hg]⟩
  have hL0 : L ≠ 0 := fun h0 ↦ by subst h0; simp at hc
  have hLy : L.degreeOf y = 1 := by
    apply le_antisymm ((degreeOf_le_totalDegree L y).trans hL)
    exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp
      ((mem_vars_iff_mem_support y).mpr ⟨Finsupp.single y 1, mem_support_iff.mpr hc, by simp⟩))
  have hgy : g.degreeOf y = 0 := by
    have hfy : f.degreeOf y ≤ 1 := (degreeOf_le_totalDegree f y).trans hf
    rw [hg, degreeOf_mul_eq hL0 hg0, hLy] at hfy
    omega
  have hpL : pderiv y L = C (L.coeff (Finsupp.single y 1)) := by
    conv_lhs => rw [linear_eq_C_mul_X_add_restPoly hL y]
    have hpr : pderiv y (rename Subtype.val (restPoly L y)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      obtain ⟨w, _, hw⟩ := mem_vars_rename Subtype.val (restPoly L y) hmem
      exact w.property hw
    simp [Derivation.leibniz, pderiv_X, hpr]
  have hpg : pderiv y g = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hmem ↦ mem_vars_iff_degreeOf_ne_zero.mp hmem hgy)
  have hpf : pderiv y f = C (L.coeff (Finsupp.single y 1)) * g := by
    rw [hg, Derivation.leibniz, hpL, hpg]
    simp [mul_comm]
  have hpfC : pderiv y f = C (f.coeff (Finsupp.single y 1)) := by
    conv_lhs => rw [linear_eq_C_mul_X_add_restPoly hf y]
    have hpr : pderiv y (rename Subtype.val (restPoly f y)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      obtain ⟨w, _, hw⟩ := mem_vars_rename Subtype.val (restPoly f y) hmem
      exact w.property hw
    simp [Derivation.leibniz, pderiv_X, hpr]
  have hgC : g = C ((L.coeff (Finsupp.single y 1))⁻¹ * f.coeff (Finsupp.single y 1)) := by
    have hmul : C (L.coeff (Finsupp.single y 1)) * g = C (f.coeff (Finsupp.single y 1)) :=
      hpf.symm.trans hpfC
    calc g = C (L.coeff (Finsupp.single y 1))⁻¹ * (C (L.coeff (Finsupp.single y 1)) * g) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      _ = C (L.coeff (Finsupp.single y 1))⁻¹ * C (f.coeff (Finsupp.single y 1)) := by rw [hmul]
      _ = C ((L.coeff (Finsupp.single y 1))⁻¹ * f.coeff (Finsupp.single y 1)) := by rw [map_mul]
  exact ⟨_, by rw [hg, hgC, mul_comm]⟩

omit [DecidableEq σ] in
/-- Nondivisibility is preserved under injective variable renaming into a larger polynomial ring. -/
theorem not_dvd_rename_of_not_dvd [DecidableEq σ] {τ : Type*} [DecidableEq τ] {e : σ → τ}
    (he : Function.Injective e) {L M : MvPolynomial σ K} (hnd : ¬ L ∣ M) :
    ¬ rename e L ∣ rename e M := by
  classical
  rintro ⟨G, hG⟩
  let retract : MvPolynomial τ K →ₐ[K] MvPolynomial σ K :=
    aeval (fun t : τ ↦ if h : ∃ s : σ, e s = t then X (Classical.choose h) else 0)
  have hret (p : MvPolynomial σ K) : retract (rename e p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [retract]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p s ih =>
      rw [map_mul, rename_X, map_mul, ih]
      have hex : ∃ s' : σ, e s' = e s := ⟨s, rfl⟩
      have hch : Classical.choose hex = s := he (Classical.choose_spec hex)
      simp [retract, hex, hch]
  apply hnd
  refine ⟨retract G, ?_⟩
  have := congrArg retract hG
  rwa [map_mul, hret, hret] at this

end LinearElim

/-! ### Section 4: Exact polynomial face formulas for multiaffine quadrics -/

section QuadricFaceFormulas

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-- Upper-face raw initial variable map (`X (upperInit i v)` for `|v| ≤ 2`, else `0`). -/
noncomputable def upperInitVec (i : Fin 5) : Vertex 4 → 𝓡 :=
  fun v ↦ if hv : Cube.weight v ≤ 2 then X (upperInit i v hv) else 0

/-- Raw upper top slope `U_i^{raw} = b_T + ∑_{|v| ≤ 2} h_v X_{ι_i^1(v)}`. -/
noncomputable def upperRawSlope (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : 𝓡 :=
  aeval (upperInitVec i) (topSlope P)

/-- Upper triple-linear coefficient `C_{ij} = b_{ν_{d_i(j)}} + ∑_{|v| ≤ 2} q_{ν_{d_i(j)}, v} X_{ι_i^1(v)}`. -/
noncomputable def upperC (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) : 𝓡 :=
  aeval (upperInitVec i) (tripleLin P (dIdx i j))

/-- Raw upper low-weight part `D(ι_i^1(U))`. -/
noncomputable def upperLow (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : 𝓡 :=
  aeval (upperInitVec i) (lowPart P)

theorem lowerA4_eq_aeval [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (j : Fin 5) :
    lowerA4 (polyFn P) j = aeval (lowerVec4 0 j) (topSlope P) := by
  have hQ := multiAffine4_polyFn h.1
  apply sub_eq_zero.mp
  apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : 𝓡)) one_ne_zero
  intro a _
  rw [map_sub, eval_lowerA4 hQ, CubeType.eval_aeval_eq, eval_lowerVec4, map_zero,
    lower4_update_top]
  have h1 := eval_update_of_degreeOf_le_one (h.1 top4V) (lower4 a j) 1
  simp only [slope4, polyFn, topSlope]
  linear_combination h1

theorem lowerB4_eq_aeval [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (j : Fin 5) :
    lowerB4 (polyFn P) j = aeval (lowerVec4 0 j) (topFree P) := by
  have hQ := multiAffine4_polyFn h.1
  apply sub_eq_zero.mp
  apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : 𝓡)) one_ne_zero
  intro a _
  rw [map_sub, eval_lowerB4 hQ, CubeType.eval_aeval_eq, eval_lowerVec4, map_zero,
    lower4_update_top, topFree, CubeType.eval_aeval_eq]
  have hupd : (fun v : Vertex 4 ↦ eval (lower4 a j)
      (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v)) =
      update (lower4 a j) top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [update_of_ne hv]
  rw [hupd, lower4_update_top]
  simp [polyFn]

theorem lowerA4_eq_sum [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (j : Fin 5) :
    lowerA4 (polyFn P) j =
      C (linCoeff P top4V) +
        ∑ v : Vertex 4, if hv : v = top4V then 0 else C (hCoeff P v) * X (lowerInit j v hv) := by
  rw [lowerA4_eq_aeval h j, topSlope_eq h, map_add, aeval_C, algebraMap_eq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
  by_cases hv : v = top4V
  · subst hv; simp [hCoeff_top4V]
  · simp [hv, lowerVec4, lower4_of_ne_top j hv, lowerInit]

theorem lowerA4_eq_sum_of_layerA_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hA : layerA P = 0) (j : Fin 5) :
    lowerA4 (polyFn P) j =
      ∑ v : Vertex 4, if hv : v = top4V then 0 else C (hCoeff P v) * X (lowerInit j v hv) := by
  rw [lowerA4_eq_sum h j, linCoeff_top4V_eq_zero_of_layerA_zero h hA, map_zero, zero_add]

theorem totalDegree_lowerA4_le [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (j : Fin 5) : (lowerA4 (polyFn P) j).totalDegree ≤ 1 := by
  rw [lowerA4_eq_sum h j]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
  split_ifs
  · simp
  · exact (totalDegree_C_mul_le _ _).trans (by simp)

theorem coeff_lowerA4_lowerInit [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    (lowerA4 (polyFn P) j).coeff (Finsupp.single (lowerInit j v hv) 1) = hCoeff P v := by
  rw [lowerA4_eq_sum h j, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h0ne : (0 : InitialVertex 4 →₀ ℕ) ≠ Finsupp.single (lowerInit j v hv) 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_C, ite_eq_right h0ne, zero_add, coeff_sum]
  rw [Finset.sum_eq_single v]
  · simp [hv, coeff_C_mul, coeff_X]
  · intro w _ hwv
    split_ifs with hw
    · simp
    · have hne : Finsupp.single (lowerInit j w hw) (1 : ℕ) ≠ Finsupp.single (lowerInit j v hv) 1 :=
        fun heq ↦ by
          have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (lowerInit j w hw)) heq
          have hinj : lowerInit j w hw ≠ lowerInit j v hv := fun h' ↦ hwv (lowerInit_injective j hw hv h')
          simp [hinj] at this
      simp [coeff_C_mul, coeff_X, hne]
  · intro hv'; exact absurd (Finset.mem_univ v) hv'

theorem coeff_lowerA4_of_val_true [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (j : Fin 5) {w : InitialVertex 4} (hw : w.val j = true) :
    (lowerA4 (polyFn P) j).coeff (Finsupp.single w 1) = 0 := by
  rw [lowerA4_eq_sum h j, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h0ne : (0 : InitialVertex 4 →₀ ℕ) ≠ Finsupp.single w 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_C, ite_eq_right h0ne, zero_add, coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs with hv
  · simp
  · have hne : lowerInit j v hv ≠ w := fun heq ↦ by
      have := congrArg (fun x : InitialVertex 4 ↦ x.val j) heq
      rw [lowerInit_val_self, hw] at this
      exact Bool.noConfusion this
    have hne' : Finsupp.single (lowerInit j v hv) (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦ by
      have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f w) heq
      simp [hne.symm] at this
    simp [coeff_C_mul, coeff_X, hne']

theorem coeff_lowerA4_missPair [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    {i j : Fin 5} (hij : i ≠ j) :
    (lowerA4 (polyFn P) j).coeff (Finsupp.single (missPair i j hij) 1) = rCoeff P (dIdx j i) := by
  rw [← lowerInit_lagW3_dIdx hij]
  exact coeff_lowerA4_lowerInit h j (lagW3_ne_top4V _)

theorem totalDegree_upperC_le (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) :
    (upperC P i j).totalDegree ≤ 1 := by
  rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_sum]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv ↦ ?_)
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left (mem_lowVerts.mp hv)]
  exact (totalDegree_C_mul_le _ _).trans (by simp)

theorem coeff_upperC_of_val_false (P : MvPolynomial (Vertex 4) K) (i j : Fin 5)
    {w : InitialVertex 4} (hw : w.val i = false) :
    (upperC P i j).coeff (Finsupp.single w 1) = 0 := by
  rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_sum,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h0ne : (0 : InitialVertex 4 →₀ ℕ) ≠ Finsupp.single w 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_C, ite_eq_right h0ne, zero_add, coeff_sum]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left (mem_lowVerts.mp hv)]
  have hne : upperInit i v (mem_lowVerts.mp hv) ≠ w := fun heq ↦ by
    have := congrArg (fun x : InitialVertex 4 ↦ x.val i) heq
    rw [upperInit_val_self, hw] at this
    exact Bool.noConfusion this
  have hne' : Finsupp.single (upperInit i v (mem_lowVerts.mp hv)) (1 : ℕ) ≠ Finsupp.single w 1 :=
    fun heq ↦ by
      have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f w) heq
      simp [hne.symm] at this
  simp [coeff_C_mul, coeff_X, hne']

theorem coeff_upperC_upperInit (P : MvPolynomial (Vertex 4) K) (i j : Fin 5)
    {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    (upperC P i j).coeff (Finsupp.single (upperInit i v hv) 1) = quadCoeff P (lagW3 (dIdx i j)) v := by
  rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_sum,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h0ne : (0 : InitialVertex 4 →₀ ℕ) ≠ Finsupp.single (upperInit i v hv) 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_C, ite_eq_right h0ne, zero_add, coeff_sum]
  rw [Finset.sum_eq_single v]
  · rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left hv]
    simp [coeff_C_mul, coeff_X]
  · intro w hw hwv
    rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left (mem_lowVerts.mp hw)]
    have hne : upperInit i w (mem_lowVerts.mp hw) ≠ upperInit i v hv :=
      fun heq ↦ hwv (upperInit_injective i _ _ heq)
    have hne' : Finsupp.single (upperInit i w (mem_lowVerts.mp hw)) (1 : ℕ) ≠
        Finsupp.single (upperInit i v hv) 1 := fun heq ↦ by
      have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (upperInit i v hv)) heq
      simp [hne.symm] at this
    simp [coeff_C_mul, coeff_X, hne']
  · intro hv'; exact absurd (mem_lowVerts.mpr hv) hv'

theorem coeff_zero_upperC (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) :
    (upperC P i j).coeff 0 = linCoeff P (lagW3 (dIdx i j)) := by
  rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_sum,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_left rfl, coeff_sum]
  rw [Finset.sum_eq_zero, add_zero]
  intro v hv
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left (mem_lowVerts.mp hv)]
  have hne : Finsupp.single (upperInit i v (mem_lowVerts.mp hv)) (1 : ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  simp [coeff_C_mul, coeff_X, hne]

/-- Nondivisibility `¬ lowerA4 j ∣ lowerB4 j` for an irreducible quadric with `layerA = 0`. -/
theorem not_dvd_lowerB4_of_irreducible [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) (j : Fin 5) :
    ¬ lowerA4 (polyFn P) j ∣ lowerB4 (polyFn P) j := by
  rw [lowerA4_eq_aeval h.isQuadric j, lowerB4_eq_aeval h.isQuadric j]
  let e : {v : Vertex 4 // v ≠ top4V} → InitialVertex 4 := fun v ↦ lowerInit j v.val v.property
  have he : Function.Injective e :=
    fun u v huv ↦ Subtype.ext (lowerInit_injective j u.property v.property huv)
  let restrict : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial {v : Vertex 4 // v ≠ top4V} K :=
    aeval (fun v : Vertex 4 ↦ if hv : v = top4V then 0 else X ⟨v, hv⟩)
  have hrename (F : MvPolynomial (Vertex 4) K) :
      aeval (lowerVec4 0 j) F = rename e (restrict F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [restrict]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      dsimp only [restrict]
      simp only [aeval_X]
      by_cases hv : v = top4V
      · subst hv; simp [lowerVec4, weight_insertNth_false_top]
      · simp [hv, lowerVec4, lower4_of_ne_top j hv, e, lowerInit]
  rw [hrename, hrename]
  apply not_dvd_rename_of_not_dvd he
  intro hdvd
  apply not_dvd_topFree_of_irreducible h hA
  obtain ⟨G, hG⟩ := hdvd
  refine ⟨rename Subtype.val G, ?_⟩
  have hcomp (F : MvPolynomial (Vertex 4) K) :
      rename (Subtype.val : {v : Vertex 4 // v ≠ top4V} → Vertex 4) (restrict F) =
      aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [restrict]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      dsimp only [restrict]
      simp only [aeval_X]
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv]
  have hval (F : MvPolynomial (Vertex 4) K) (hF : top4V ∉ F.vars) :
      rename Subtype.val (restrict F) = F := by
    rw [hcomp F]
    conv_rhs => rw [← aeval_X_left_apply (R := K) F]
    refine MvPolynomial.eval₂_congr (p := F) (f := C) _ _ fun {v} {c} hv hc ↦ ?_
    have hvt : v ≠ top4V := fun heq ↦ by
      subst heq
      exact hF ((mem_vars_iff_mem_support top4V).mpr ⟨c, mem_support_iff.mpr hc, hv⟩)
    simp [update_of_ne hvt]
  have h1 := congrArg (rename Subtype.val) hG
  rw [map_mul, hval (topSlope P) (top4V_notMem_vars_topSlope h.isQuadric),
    hval (topFree P) (top4V_notMem_vars_topFree P)] at h1
  exact h1

/-- Exact formula for `upperScale4` of a multiaffine quadric: it is `∏_{j ≠ i} eval a (lowerA4 j)`. -/
theorem upperScale4_eq_prod [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (a : Cube.InitialData 4 K) (i : Fin 5) :
    upperScale4 (polyFn P) a i =
      ∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j) := by
  have _ := h
  rw [upperScale4]
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight (Fin.insertNth i true v) = 4) ∪
      (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight (Fin.insertNth i true v) ≠ 4) := by
    ext v; simp [em]
  have hdisj : Disjoint
      (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight (Fin.insertNth i true v) = 4)
      (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight (Fin.insertNth i true v) ≠ 4) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [hpart, Finset.prod_union hdisj]
  have hone : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight (Fin.insertNth i true v) ≠ 4),
      eval a (upperD4 (polyFn P) 1 i v)) = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hne4 : Cube.weight (Fin.insertNth i true v) ≠ 4 := (Finset.mem_filter.mp hv).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperD4, h3]
    · exact absurd h4 hne4
    · simp [upperD4, h5, weight_top5]
  rw [hone, mul_one]
  refine Finset.prod_bij (fun v hv ↦ missCoord (Fin.insertNth i true v)) ?_ ?_ ?_ ?_
  · intro v hv
    have h4 : Cube.weight (Fin.insertNth i true v) = 4 := (Finset.mem_filter.mp hv).2
    have hne : missCoord (Fin.insertNth i true v) ≠ i := by
      intro heq
      have hfalse := missCoord_false (Fin.insertNth i true v) h4
      rw [heq, Fin.insertNth_apply_same] at hfalse
      exact Bool.noConfusion hfalse
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h4₁ : Cube.weight (Fin.insertNth i true v₁) = 4 := (Finset.mem_filter.mp hv₁).2
    have h4₂ : Cube.weight (Fin.insertNth i true v₂) = 4 := (Finset.mem_filter.mp hv₂).2
    have hx₁ := eq_insertNth_missCoord (Fin.insertNth i true v₁) h4₁
    have hx₂ := eq_insertNth_missCoord (Fin.insertNth i true v₂) h4₂
    have hsame : (Fin.insertNth i true v₁ : Vertex 5) = Fin.insertNth i true v₂ := by
      rw [hx₁, hx₂, heq]
    have := congrArg (Fin.removeNth i) hsame
    simpa using this
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    refine ⟨upperPos i j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [insertNth_upperPos hji, weight_insertNth_false_top]
    · rw [insertNth_upperPos hji, missCoord_insertNth_false_top]
  · intro v hv
    have h4 : Cube.weight (Fin.insertNth i true v) = 4 := (Finset.mem_filter.mp hv).2
    simp [upperD4, h4]

/-- Exact polynomial identity for `upperA4` of a multiaffine quadric in `𝓡`. -/
theorem upperA4_eq_quadric [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    upperA4 (polyFn P) i =
      upperRawSlope P i * (∏ j ∈ Finset.univ.erase i, lowerA4 (polyFn P) j) -
        ∑ j ∈ Finset.univ.erase i,
          C (rCoeff P (dIdx i j)) * lowerB4 (polyFn P) j *
            ∏ l ∈ (Finset.univ.erase i).erase j, lowerA4 (polyFn P) l := by
  have hQ := multiAffine4_polyFn h.1
  have hprod : (∏ j : Fin 5, lowerA4 (polyFn P) j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL j
  apply sub_eq_zero.mp
  apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod
  intro a ha
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  have hlow : ∀ j : Fin 5, slope4 (polyFn P) (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQ]; exact ha j (Finset.mem_univ j)
  have hLa : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 := fun j ↦ ha j (Finset.mem_univ j)
  rw [map_sub, eval_upperA4 hQ a hlow, upperScale4_eq_prod h a i]
  have hslope : slope4 (polyFn P) (upper4 (polyFn P) a i) =
      eval (upper4 (polyFn P) a i) (topSlope P) := by
    have h1 := eval_update_of_degreeOf_le_one (h.1 top4V) (upper4 (polyFn P) a i) 1
    simp only [slope4, polyFn, topSlope]
    linear_combination h1
  rw [hslope, topSlope_eq h]
  simp only [map_add, eval_C, map_sum, map_mul, eval_X, map_sub, map_prod]
  -- Split the sum over v : Vertex 4 into lowVerts, lagW3 n, and top4V
  have hsplit_sum (f : Vertex 4 → K) (htop : f top4V = 0) :
      (∑ v : Vertex 4, f v) = (∑ v ∈ lowVerts, f v) + ∑ j ∈ Finset.univ.erase i, f (lagW3 (dIdx i j)) := by
    have huniv : (Finset.univ : Finset (Vertex 4)) =
        lowVerts ∪ (Finset.univ.image lagW3) ∪ {top4V} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, mem_lowVerts, Finset.mem_image,
        Finset.mem_singleton, true_iff]
      rcases vertex4_cases v with hv | ⟨n, rfl⟩ | rfl
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr ⟨n, trivial, rfl⟩)
      · exact Or.inr rfl
    have hd1 : Disjoint lowVerts (Finset.univ.image lagW3) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hv₂
        have := mem_lowVerts.mp hv₁
        rw [weight_lagW3] at this; omega
    have hd2 : Disjoint (lowVerts ∪ Finset.univ.image lagW3) {top4V} :=
      Finset.disjoint_singleton_right.mpr fun hm ↦ by
        rcases Finset.mem_union.mp hm with h1 | h2
        · have := mem_lowVerts.mp h1; revert this; decide
        · obtain ⟨n, _, hn⟩ := Finset.mem_image.mp h2
          exact lagW3_ne_top4V n hn
    rw [huniv, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, htop, add_zero]
    congr 1
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ lagW3_injective heq)]
    refine Finset.sum_bij (fun n _ ↦ i.succAbove n) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i n, Finset.mem_univ _⟩
    · intro a _ b _ heq; exact Fin.succAbove_right_injective heq
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact ⟨dIdx i j, Finset.mem_univ _, succAbove_dIdx hji⟩
    · intro n _; rw [dIdx_succAbove]
  rw [hsplit_sum _ (by simp [hCoeff_top4V])]
  have hraw : eval a (upperRawSlope P i) =
      linCoeff P top4V + ∑ v ∈ lowVerts, hCoeff P v * upper4 (polyFn P) a i v := by
    rw [upperRawSlope, topSlope_eq h, map_add, aeval_C, algebraMap_eq, map_sum,
      map_add, eval_C, map_sum]
    congr 1
    rw [hsplit_sum _ (by simp [hCoeff_top4V])]
    have hzero : (∑ j ∈ Finset.univ.erase i,
        eval a (aeval (upperInitVec i) (C (hCoeff P (lagW3 (dIdx i j))) * X (lagW3 (dIdx i j))))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ Cube.weight (lagW3 (dIdx i j)) ≤ 2 := by rw [weight_lagW3]; omega
      simp [upperInitVec, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvle : Cube.weight v ≤ 2 := mem_lowVerts.mp hv
    have hlt : Cube.weight (Fin.insertNth i true v) < 4 := weight_insertNth_true_lt_four hvle
    simp [upperInitVec, hvle, upper4, ext1, hlt, upperInit]
  have hmul_sum : (∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j)) *
      (∑ j ∈ Finset.univ.erase i, hCoeff P (lagW3 (dIdx i j)) * upper4 (polyFn P) a i (lagW3 (dIdx i j))) =
      -(∑ j ∈ Finset.univ.erase i,
        rCoeff P (dIdx i j) * eval a (lowerB4 (polyFn P) j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, eval a (lowerA4 (polyFn P) l)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hup : upper4 (polyFn P) a i (lagW3 (dIdx i j)) =
        -eval a (lowerB4 (polyFn P) j) / eval a (lowerA4 (polyFn P) j) := by
      rw [← upperPos_eq_lagW3 hji, upper4, insertNth_upperPos hji, ext1_lowerTop, lowerVal4,
        solve4, lower4_update_top, ← eval_lowerB4 hQ, ← eval_lowerA4 hQ]
    rw [hup, hCoeff_lagW3]
    have hprod_split : (∏ l ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) l)) =
        eval a (lowerA4 (polyFn P) j) * ∏ l ∈ (Finset.univ.erase i).erase j, eval a (lowerA4 (polyFn P) l) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) _ hj).symm
    rw [hprod_split]
    have hLj := hLa j
    field_simp
  rw [sub_eq_zero]
  calc (∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j)) *
        (linCoeff P top4V + ((∑ v ∈ lowVerts, hCoeff P v * upper4 (polyFn P) a i v) +
          ∑ j ∈ Finset.univ.erase i, hCoeff P (lagW3 (dIdx i j)) * upper4 (polyFn P) a i (lagW3 (dIdx i j))))
      = (linCoeff P top4V + ∑ v ∈ lowVerts, hCoeff P v * upper4 (polyFn P) a i v) *
          (∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j)) +
        (∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j)) *
          (∑ j ∈ Finset.univ.erase i, hCoeff P (lagW3 (dIdx i j)) * upper4 (polyFn P) a i (lagW3 (dIdx i j))) := by
        ring
    _ = eval a (upperRawSlope P i) * (∏ j ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) j)) -
        ∑ j ∈ Finset.univ.erase i, rCoeff P (dIdx i j) * eval a (lowerB4 (polyFn P) j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, eval a (lowerA4 (polyFn P) l) := by
        rw [← hraw, hmul_sum]; ring

/-- Exact polynomial identity for `upperB4` of a multiaffine quadric in `𝓡`. -/
theorem upperB4_eq_quadric [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    upperB4 (polyFn P) i =
      upperLow P i * (∏ j ∈ Finset.univ.erase i, lowerA4 (polyFn P) j) -
      (∑ j ∈ Finset.univ.erase i,
        upperC P i j * lowerB4 (polyFn P) j *
          ∏ l ∈ (Finset.univ.erase i).erase j, lowerA4 (polyFn P) l) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        if j < k then
          C (sCoeff P (dIdx i j) (dIdx i k)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) k *
            ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, lowerA4 (polyFn P) l
        else 0 := by
  have hQ := multiAffine4_polyFn h.1
  have hprod : (∏ j : Fin 5, lowerA4 (polyFn P) j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL j
  apply sub_eq_zero.mp
  apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod
  intro a ha
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  have hlow : ∀ j : Fin 5, slope4 (polyFn P) (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQ]; exact ha j (Finset.mem_univ j)
  have hLa : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 := fun j ↦ ha j (Finset.mem_univ j)
  rw [map_sub, eval_upperB4 hQ a hlow, upperScale4_eq_prod h a i]
  have hvalP : polyFn P (upper4 (polyFn P) a i) = eval (upper4 (polyFn P) a i) (topFree P) := by
    rw [polyFn, topFree, CubeType.eval_aeval_eq]
    have hupd : (fun v : Vertex 4 ↦ eval (upper4 (polyFn P) a i)
        (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v)) =
        update (upper4 (polyFn P) a i) top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [update_of_ne hv]
    rw [hupd, upper4_update_top]
  rw [hvalP, topFree_eq_split h]
  simp only [map_add, map_sub, map_sum, map_mul, map_prod, eval_X]
  have hup_low : MvPolynomial.eval (upper4 (polyFn P) a i) (lowPart P) =
      MvPolynomial.eval a (upperLow P i) := by
    rw [upperLow, lowPart, CubeType.eval_aeval_eq, CubeType.eval_aeval_eq, CubeType.eval_aeval_eq]
    congr 2; funext v
    by_cases hv : Cube.weight v ≤ 2
    · have hlt : Cube.weight (Fin.insertNth i true v) < 4 := weight_insertNth_true_lt_four hv
      simp [upperInitVec, hv, upper4, ext1, hlt, upperInit]
    · simp [upperInitVec, hv]
  have hup_C (j : Fin 5) (_hji : j ≠ i) :
      MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P (dIdx i j)) =
        MvPolynomial.eval a (upperC P i j) := by
    rw [upperC, tripleLin, map_add, map_sum, map_add, aeval_C, algebraMap_eq, map_sum,
      map_add, eval_C, map_sum, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvle : Cube.weight v ≤ 2 := mem_lowVerts.mp hv
    have hlt : Cube.weight (Fin.insertNth i true v) < 4 := weight_insertNth_true_lt_four hvle
    simp [upperInitVec, hvle, upper4, ext1, hlt, upperInit]
  have hup_Z (j : Fin 5) (hji : j ≠ i) :
      upper4 (polyFn P) a i (lagW3 (dIdx i j)) =
        -MvPolynomial.eval a (lowerB4 (polyFn P) j) / MvPolynomial.eval a (lowerA4 (polyFn P) j) := by
    rw [← upperPos_eq_lagW3 hji, upper4, insertNth_upperPos hji, ext1_lowerTop, lowerVal4,
      solve4, lower4_update_top, ← eval_lowerB4 hQ, ← eval_lowerA4 hQ]
  have hterm1 : (∏ j ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) j)) *
      (∑ n : Fin 4, upper4 (polyFn P) a i (lagW3 n) *
        MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P n)) =
      -(∑ j ∈ Finset.univ.erase i,
        MvPolynomial.eval a (upperC P i j) * MvPolynomial.eval a (lowerB4 (polyFn P) j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval a (lowerA4 (polyFn P) l)) := by
    have hbij : (∑ n : Fin 4, upper4 (polyFn P) a i (lagW3 n) *
          MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P n)) =
        ∑ j ∈ Finset.univ.erase i, upper4 (polyFn P) a i (lagW3 (dIdx i j)) *
          MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P (dIdx i j)) := by
      refine Finset.sum_bij (fun n _ ↦ i.succAbove n) ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i n, Finset.mem_univ _⟩
      · intro x _ y _ heq; exact Fin.succAbove_right_injective heq
      · intro j hj; exact ⟨dIdx i j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩
      · intro n _; rw [dIdx_succAbove]
    rw [hbij, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hup_Z j hji, hup_C j hji]
    have hps : (∏ l ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) l)) =
        MvPolynomial.eval a (lowerA4 (polyFn P) j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval a (lowerA4 (polyFn P) l) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) _ hj).symm
    rw [hps]
    have hLj := hLa j
    field_simp
  have hterm2 : (∏ l ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) l)) *
      (∑ n : Fin 4, ∑ m : Fin 4,
        MvPolynomial.eval (upper4 (polyFn P) a i) (if n < m then
          C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        MvPolynomial.eval a (if j < k then
          C (sCoeff P (dIdx i j) (dIdx i k)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) k *
            ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, lowerA4 (polyFn P) l
        else 0) := by
    have hbij : (∑ n : Fin 4, ∑ m : Fin 4,
          MvPolynomial.eval (upper4 (polyFn P) a i) (if n < m then
            C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) =
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          if j < k then
            sCoeff P (dIdx i j) (dIdx i k) *
              upper4 (polyFn P) a i (lagW3 (dIdx i j)) *
              upper4 (polyFn P) a i (lagW3 (dIdx i k))
          else 0 := by
      refine Finset.sum_bij (fun n _ ↦ i.succAbove n) ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i n, Finset.mem_univ _⟩
      · intro x _ y _ heq; exact Fin.succAbove_right_injective heq
      · intro j hj; exact ⟨dIdx i j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩
      · intro n _
        refine Finset.sum_bij (fun m _ ↦ i.succAbove m) ?_ ?_ ?_ ?_
        · intro m _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i m, Finset.mem_univ _⟩
        · intro x _ y _ heq; exact Fin.succAbove_right_injective heq
        · intro k hk; exact ⟨dIdx i k, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hk).1⟩
        · intro m _
          rw [dIdx_succAbove, dIdx_succAbove]
          have hlt_iff : n < m ↔ i.succAbove n < i.succAbove m := by
            rw [← dIdx_lt_dIdx_iff (Fin.succAbove_ne i n) (Fin.succAbove_ne i m),
              dIdx_succAbove, dIdx_succAbove]
          by_cases hnm : n < m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hlt_iff.mp hnm) h]
            simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
              ite_eq_right_iff.mpr fun h ↦ absurd h (mt hlt_iff.mpr hnm)]
            simp
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hjk : j < k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := ne_of_gt hjk
      have hk_mem : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
      rw [hup_Z j hji, hup_Z k hki]
      have hps1 : (∏ l ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) l)) =
          MvPolynomial.eval a (lowerA4 (polyFn P) j) *
            ∏ l ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval a (lowerA4 (polyFn P) l) :=
        (Finset.mul_prod_erase (Finset.univ.erase i) _ hj).symm
      have hps2 : (∏ l ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval a (lowerA4 (polyFn P) l)) =
          MvPolynomial.eval a (lowerA4 (polyFn P) k) *
            ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, MvPolynomial.eval a (lowerA4 (polyFn P) l) :=
        (Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _ hk_mem).symm
      simp only [map_mul, eval_C, map_prod]
      rw [hps1, hps2]
      have hLj := hLa j
      have hLk := hLa k
      field_simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
        mul_zero, map_zero]
  rw [sub_eq_zero, hup_low]
  have hdist : (∏ j ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) j)) *
      (MvPolynomial.eval a (upperLow P i) +
        (∑ n : Fin 4, upper4 (polyFn P) a i (lagW3 n) *
          MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P n)) +
        ∑ n : Fin 4, ∑ m : Fin 4, MvPolynomial.eval (upper4 (polyFn P) a i)
          (if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) =
      MvPolynomial.eval a (upperLow P i) * (∏ j ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) j)) +
      (∏ j ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) j)) *
        (∑ n : Fin 4, upper4 (polyFn P) a i (lagW3 n) *
          MvPolynomial.eval (upper4 (polyFn P) a i) (tripleLin P n)) +
      (∏ j ∈ Finset.univ.erase i, MvPolynomial.eval a (lowerA4 (polyFn P) j)) *
        (∑ n : Fin 4, ∑ m : Fin 4, MvPolynomial.eval (upper4 (polyFn P) a i)
          (if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) := by
    ring
  rw [hdist, hterm1, hterm2]
  ring

end QuadricFaceFormulas

/-! ### Section 5: The five-row high-coordinate matrix kernel classification -/

section HighKernel

variable {K : Type*} [Field K]

/-- Left-kernel condition for the five-row weight-three coefficient matrix `H(r)`:
`v i * r (d_i(j)) + v j * r (d_j(i)) = 0` for all `i < j`. -/
def IsHighKernel (r : Fin 4 → K) (v : Fin 5 → K) : Prop :=
  ∀ i j : Fin 5, i < j → v i * r (dIdx i j) + v j * r (dIdx j i) = 0

/-- Complete classification of nonzero left-kernel vectors of `H(r)` when `r ≠ 0` and `∑ r = 0`
in characteristic zero (`Lemma 2.1` / `o1-zero-layer-reciprocal-reduction` §3). -/
theorem highKernel_cases [CharZero K] {r : Fin 4 → K} {v : Fin 5 → K}
    (hr : ∃ n : Fin 4, r n ≠ 0) (hsum : ∑ n : Fin 4, r n = 0)
    (hk : IsHighKernel r v) (hv : v ≠ 0) :
    (∃ a c : K, a ≠ 0 ∧ c ≠ 0 ∧ r = ![a, -a, a, -a] ∧ v = ![c, -c, c, -c, c]) ∨
    (∃ a c : K, a ≠ 0 ∧ c ≠ 0 ∧ r = ![a, -a, 0, 0] ∧ v = ![c, -c, c, 0, 0]) ∨
    (∃ a c : K, a ≠ 0 ∧ c ≠ 0 ∧ r = ![0, a, -a, 0] ∧ v = ![0, c, -c, c, 0]) ∨
    (∃ a c : K, a ≠ 0 ∧ c ≠ 0 ∧ r = ![0, 0, a, -a] ∧ v = ![0, 0, c, -c, c]) := by
  have e01 : v 0 * r 0 + v 1 * r 0 = 0 := hk 0 1 (by decide)
  have e02 : v 0 * r 1 + v 2 * r 0 = 0 := hk 0 2 (by decide)
  have e03 : v 0 * r 2 + v 3 * r 0 = 0 := hk 0 3 (by decide)
  have e04 : v 0 * r 3 + v 4 * r 0 = 0 := hk 0 4 (by decide)
  have e12 : v 1 * r 1 + v 2 * r 1 = 0 := hk 1 2 (by decide)
  have e13 : v 1 * r 2 + v 3 * r 1 = 0 := hk 1 3 (by decide)
  have e14 : v 1 * r 3 + v 4 * r 1 = 0 := hk 1 4 (by decide)
  have e23 : v 2 * r 2 + v 3 * r 2 = 0 := hk 2 3 (by decide)
  have e24 : v 2 * r 3 + v 4 * r 2 = 0 := hk 2 4 (by decide)
  have e34 : v 3 * r 3 + v 4 * r 3 = 0 := hk 3 4 (by decide)
  have hs : r 0 + r 1 + r 2 + r 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv; funext i; fin_cases i <;> tauto
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hr0 : r 0 = 0
  · by_cases hr1 : r 1 = 0
    · by_cases hr2 : r 2 = 0
      · have hr3 : r 3 = 0 := by linear_combination hs - hr0 - hr1 - hr2
        obtain ⟨n, hn⟩ := hr
        fin_cases n <;> exact absurd (by assumption) hn
      · -- r 0 = 0, r 1 = 0, r 2 ≠ 0, r 3 = -r 2 ≠ 0
        have hr3 : r 3 = -r 2 := by linear_combination hs - hr0 - hr1
        have hr3' : r 3 ≠ 0 := by rw [hr3]; exact neg_ne_zero.mpr hr2
        have hv0 : v 0 = 0 := mul_right_cancel₀ hr2 (by linear_combination e03 - v 3 * hr0)
        have hv1 : v 1 = 0 := mul_right_cancel₀ hr2 (by linear_combination e13 - v 3 * hr1)
        have hv3 : v 3 = -v 2 := mul_right_cancel₀ hr2 (by linear_combination e23)
        have hv4 : v 4 = v 2 := mul_right_cancel₀ hr3' (by linear_combination e34 - r 3 * hv3)
        have hv2 : v 2 ≠ 0 := by rcases hv_ne with h | h | h | h | h <;> simp_all
        right; right; right
        refine ⟨r 2, v 2, hr2, hv2, ?_, ?_⟩
        · funext i; fin_cases i <;> simp [hr0, hr1, hr3]
        · funext i; fin_cases i <;> simp [hv0, hv1, hv3, hv4]
    · -- r 0 = 0, r 1 ≠ 0
      have hv0 : v 0 = 0 := mul_right_cancel₀ hr1 (by linear_combination e02 - v 2 * hr0)
      have hv2 : v 2 = -v 1 := mul_right_cancel₀ hr1 (by linear_combination e12)
      by_cases hr2 : r 2 = 0
      · -- r 0 = 0, r 1 ≠ 0, r 2 = 0, r 3 = -r 1 ≠ 0
        have hr3 : r 3 = -r 1 := by linear_combination hs - hr0 - hr2
        have hr3' : r 3 ≠ 0 := by rw [hr3]; exact neg_ne_zero.mpr hr1
        have hv3 : v 3 = 0 := mul_right_cancel₀ hr1 (by linear_combination e13 - v 1 * hr2)
        have hv4 : v 4 = 0 := mul_right_cancel₀ hr3' (by linear_combination e34 - r 3 * hv3)
        have hv1 : v 1 = 0 := mul_right_cancel₀ hr3' (by linear_combination e14 - r 1 * hv4)
        have hv2' : v 2 = 0 := by simp [hv2, hv1]
        rcases hv_ne with h | h | h | h | h <;> exact absurd (by assumption) h
      · -- r 0 = 0, r 1 ≠ 0, r 2 ≠ 0
        have hv3 : v 3 = -v 2 := mul_right_cancel₀ hr2 (by linear_combination e23)
        have hr12 : v 1 * (r 2 + r 1) = 0 := by linear_combination e13 - r 1 * hv3 + r 1 * hv2
        by_cases hv1 : v 1 = 0
        · have hv2' : v 2 = 0 := by simp [hv2, hv1]
          have hv3' : v 3 = 0 := by simp [hv3, hv2']
          have hv4 : v 4 = 0 := mul_right_cancel₀ hr1 (by linear_combination e14 - r 3 * hv1)
          rcases hv_ne with h | h | h | h | h <;> exact absurd (by assumption) h
        · have hr2eq : r 2 = -r 1 := by
            have h12 : r 2 + r 1 = 0 := (mul_eq_zero.mp hr12).resolve_left hv1
            linear_combination h12
          have hr3 : r 3 = 0 := by linear_combination hs - hr0 - hr2eq
          have hv4 : v 4 = 0 := mul_right_cancel₀ hr1 (by linear_combination e14 - v 1 * hr3)
          right; right; left
          refine ⟨r 1, v 1, hr1, hv1, ?_, ?_⟩
          · funext i; fin_cases i <;> simp [hr0, hr2eq, hr3]
          · funext i; fin_cases i <;> simp [hv0, hv2, hv3, hv4]
  · -- r 0 ≠ 0
    have hv1 : v 1 = -v 0 := mul_right_cancel₀ hr0 (by linear_combination e01)
    by_cases hv0 : v 0 = 0
    · have hv1' : v 1 = 0 := by simp [hv1, hv0]
      have hv2 : v 2 = 0 := mul_right_cancel₀ hr0 (by linear_combination e02 - r 1 * hv0)
      have hv3 : v 3 = 0 := mul_right_cancel₀ hr0 (by linear_combination e03 - r 2 * hv0)
      have hv4 : v 4 = 0 := mul_right_cancel₀ hr0 (by linear_combination e04 - r 3 * hv0)
      rcases hv_ne with h | h | h | h | h <;> exact absurd (by assumption) h
    · -- r 0 ≠ 0 and v 0 ≠ 0
      by_cases hr1 : r 1 = 0
      · have hv2 : v 2 = 0 := mul_right_cancel₀ hr0 (by linear_combination e02 - v 0 * hr1)
        by_cases hr2 : r 2 = 0
        · have hr3 : r 3 = -r 0 := by linear_combination hs - hr1 - hr2
          have hr3' : r 3 ≠ 0 := by rw [hr3]; exact neg_ne_zero.mpr hr0
          have hv3 : v 3 = 0 := mul_right_cancel₀ hr0 (by linear_combination e03 - v 0 * hr2)
          have hv4 : v 4 = 0 := mul_right_cancel₀ hr3' (by linear_combination e34 - r 3 * hv3)
          have : v 0 * r 3 = 0 := by linear_combination e04 - r 0 * hv4
          exact absurd ((mul_eq_zero.mp this).resolve_left hv0) hr3'
        · have hv3 : v 3 = 0 := mul_right_cancel₀ hr2 (by linear_combination e23 - r 2 * hv2)
          have : v 0 * r 2 = 0 := by linear_combination e03 - r 0 * hv3
          exact absurd ((mul_eq_zero.mp this).resolve_left hv0) hr2
      · -- r 0 ≠ 0, v 0 ≠ 0, r 1 ≠ 0
        have hv2 : v 2 = v 0 := mul_right_cancel₀ hr1 (by linear_combination e12 - r 1 * hv1)
        have hr1eq : r 1 = -r 0 := by
          have : v 0 * (r 1 + r 0) = 0 := by linear_combination e02 - r 0 * hv2
          have h10 : r 1 + r 0 = 0 := (mul_eq_zero.mp this).resolve_left hv0
          linear_combination h10
        by_cases hr2 : r 2 = 0
        · have hr3 : r 3 = 0 := by linear_combination hs - hr1eq - hr2
          have hv3 : v 3 = 0 := mul_right_cancel₀ hr0 (by linear_combination e03 - v 0 * hr2)
          have hv4 : v 4 = 0 := mul_right_cancel₀ hr0 (by linear_combination e04 - v 0 * hr3)
          right; left
          refine ⟨r 0, v 0, hr0, hv0, ?_, ?_⟩
          · funext i; fin_cases i <;> simp [hr1eq, hr2, hr3]
          · funext i; fin_cases i <;> simp [hv1, hv2, hv3, hv4]
        · -- r 0 ≠ 0, v 0 ≠ 0, r 1 = -r 0 ≠ 0, r 2 ≠ 0
          have hv3 : v 3 = -v 0 := mul_right_cancel₀ hr2 (by linear_combination e23 - r 2 * hv2)
          have hr2eq : r 2 = r 0 := by
            have : v 0 * (r 2 - r 0) = 0 := by linear_combination e03 - r 0 * hv3
            have h20 : r 2 - r 0 = 0 := (mul_eq_zero.mp this).resolve_left hv0
            linear_combination h20
          have hr3eq : r 3 = -r 0 := by linear_combination hs - hr1eq - hr2eq
          have hr3' : r 3 ≠ 0 := by rw [hr3eq]; exact neg_ne_zero.mpr hr0
          have hv4 : v 4 = v 0 := mul_right_cancel₀ hr3' (by linear_combination e34 - r 3 * hv3)
          left
          refine ⟨r 0, v 0, hr0, hv0, ?_, ?_⟩
          · funext i; fin_cases i <;> simp [hr1eq, hr2eq, hr3eq]
          · funext i; fin_cases i <;> simp [hv1, hv2, hv3, hv4]

/-- No two rows of `H(r)` are linearly dependent when `r ≠ 0` and `∑ r = 0`. -/
theorem highKernel_pair_indep [CharZero K] {r : Fin 4 → K} {v : Fin 5 → K}
    (hr : ∃ n : Fin 4, r n ≠ 0) (hsum : ∑ n : Fin 4, r n = 0)
    (hk : IsHighKernel r v) {a b : Fin 5} (hsupp : ∀ k : Fin 5, k ≠ a → k ≠ b → v k = 0) :
    v = 0 := by
  by_contra hv
  rcases highKernel_cases hr hsum hk hv with
    ⟨_, c, _, hc, _, rfl⟩ | ⟨_, c, _, hc, _, rfl⟩ | ⟨_, c, _, hc, _, rfl⟩ | ⟨_, c, _, hc, _, rfl⟩
  · -- all 5 entries nonzero, at most 2 in {a, b}
    have hcard : ({0, 1, 2, 3, 4} : Finset (Fin 5)).card ≤ ({a, b} : Finset (Fin 5)).card := by
      refine Finset.card_le_card fun k _ ↦ ?_
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hsupp k hnot.1 hnot.2
      fin_cases k <;> simp [hc] at this
    have hle : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 5)).card = 5 := by decide
    omega
  · have hcard : ({0, 1, 2} : Finset (Fin 5)).card ≤ ({a, b} : Finset (Fin 5)).card := by
      refine Finset.card_le_card fun k hk ↦ ?_
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hsupp k hnot.1 hnot.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hc] at this
    have hle : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    omega
  · have hcard : ({1, 2, 3} : Finset (Fin 5)).card ≤ ({a, b} : Finset (Fin 5)).card := by
      refine Finset.card_le_card fun k hk ↦ ?_
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hsupp k hnot.1 hnot.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hc] at this
    have hle : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have h3 : ({1, 2, 3} : Finset (Fin 5)).card = 3 := by decide
    omega
  · have hcard : ({2, 3, 4} : Finset (Fin 5)).card ≤ ({a, b} : Finset (Fin 5)).card := by
      refine Finset.card_le_card fun k hk ↦ ?_
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hsupp k hnot.1 hnot.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hc] at this
    have hle : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have h3 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
    omega

/-- Whenever a linear combination `∑ j, v j * lowerA4 j = 0` holds, `v` is in the high kernel
of `rCoeff P`. -/
theorem isHighKernel_of_sum_lowerA4_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) {v : Fin 5 → K}
    (hsum : (∑ j : Fin 5, C (v j) * lowerA4 (polyFn P) j) = 0) :
    IsHighKernel (rCoeff P) v := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have h1 := congrArg (fun f : MvPolynomial (InitialVertex 4) K ↦
    f.coeff (Finsupp.single (missPair i j hne) 1)) hsum
  simp only [coeff_sum, AddMonoidAlgebra.coeff_zero] at h1
  have hterm : ∀ k : Fin 5,
      (C (v k) * lowerA4 (polyFn P) k).coeff (Finsupp.single (missPair i j hne) 1) =
        if k = i then v i * rCoeff P (dIdx i j)
        else if k = j then v j * rCoeff P (dIdx j i)
        else 0 := by
    intro k
    rw [coeff_C_mul]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, missPair_symm hne, coeff_lowerA4_missPair h hne.symm]
    · by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_right hki, ite_eq_left rfl, coeff_lowerA4_missPair h hne]
      · rw [ite_eq_right hki, ite_eq_right hkj,
          coeff_lowerA4_of_val_true h k (missPair_val_of_ne hne hki hkj), mul_zero]
  simp only [hterm] at h1
  have hsum2 : (∑ k : Fin 5, if k = i then v i * rCoeff P (dIdx i j)
      else if k = j then v j * rCoeff P (dIdx j i) else 0) =
      v i * rCoeff P (dIdx i j) + v j * rCoeff P (dIdx j i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [hne.symm]
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki, hkj]
    · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩) hj
  exact hsum2.symm.trans h1

end HighKernel

end IntegrableSystems.BHCC.Quadric


