module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.Top4
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators

/-!
# Alternating linear 5-cube faces and the multiaffine defect operator

Defines the unique 5-cube extension `linSol z` of arbitrary initial data `z : InitialData 4 R`
solving all ten alternating linear face equations `∑ v, (-1)^|v| x_v = 0` over any commutative
ring `R`, together with the linear defect operator

`defectEval P z i = P(L_i) - P(L_0) - P(U_i) + P(U_0)`

and its invariances under:
- ring homomorphisms (`linSol_map`, `defectEval_map`),
- constant shifts (`linSol_add_const`), yielding translation lowering (`defectEval_delta_of_zero`),
- coordinate reversal `rev4V` and bit-flip involution `anti4V` (`defectEval_rename_rev4`,
  `defectEval_rename_anti4`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC

/-! ## Finite combinatorics on `Vertex 4` and `Vertex 5` -/

theorem weight_insertNth_false (j : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth j false v) = weight v := by
  revert j v; decide

theorem weight_insertNth_true (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v) = weight v + 1 := by
  revert i v; decide

theorem weight_upperPos {i j : Fin 5} (hji : j ≠ i) :
    weight (upperPos i j) = 3 := by
  revert i j; decide

theorem g4_upperPos {R : Type*} [Ring R] {i j : Fin 5} (hji : j ≠ i) :
    g4 (R := R) (upperPos i j) = -1 := by
  norm_num [g4, altSign, weight_upperPos hji]

theorem altSign_map {n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (v : Vertex n) :
    φ (altSign R v) = altSign S v := by
  simp [altSign]

theorem g4_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (v : Vertex 4) :
    φ (g4 v) = g4 v :=
  altSign_map φ v

private theorem count_false_erase_eq (y : Vertex 5) (i : Fin 5) :
    ((if y i = true then (1 : ℤ) else 0) -
      (((Finset.univ : Finset (Fin 5)).erase i).filter (fun j ↦ y j = false)).card) =
    (weight y : ℤ) - 4 := by
  revert y i; decide

/-! ## Alternating linear 5-cube solution -/

section LinearSolution

variable {R : Type*} [CommRing R]

/-- The solved weight-4 value on the lower face orthogonal to direction `j`. -/
def linLowerTop (z : InitialData 4 R) (j : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    g4 v * (if h : weight (Fin.insertNth j false v) < 4 then z ⟨_, h⟩ else 0)

/-- Initial data together with the five solved weight-4 values; `0` at `top5V`. -/
def linExt1 (z : InitialData 4 R) (x : Vertex 5) : R :=
  if h : weight x < 4 then z ⟨x, h⟩
  else if weight x = 4 then linLowerTop z (missCoord x)
  else 0

/-- The solved top-vertex value from upper face `i`. -/
def linUpperTop (z : InitialData 4 R) (i : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    g4 v * linExt1 z (Fin.insertNth i true v)

theorem linExt1_initial (z : InitialData 4 R) (v : InitialVertex 4) :
    linExt1 z v.val = z v := by
  simp [linExt1, v.2]

theorem linExt1_lowerTop (z : InitialData 4 R) (j : Fin 5) :
    linExt1 z (Fin.insertNth j false top4V) = linLowerTop z j := by
  simp [linExt1, weight_insertNth_false_top, missCoord_insertNth_false_top]

theorem linExt1_top5 (z : InitialData 4 R) : linExt1 z top5V = 0 := by
  simp [linExt1, weight_top5]

/-- Rewrite `linLowerTop z j` as a sum over initial vertices with `j`-th coordinate `false`. -/
theorem linLowerTop_eq_sum_initial (z : InitialData 4 R) (j : Fin 5) :
    linLowerTop z j =
      -∑ y : InitialVertex 4,
        if y.val j = false then altSign R y.val * z y else 0 := by
  classical
  unfold linLowerTop
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun v hv ↦ ⟨Fin.insertNth j false v, lower4_of_ne_top j (Finset.ne_of_mem_erase hv)⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun y hy ↦ ?_) (fun v hv ↦ ?_)
  · simp [Finset.mem_filter]
  · have hval := congrArg Subtype.val h
    dsimp only at hval
    have hrem := congrArg (Fin.removeNth j) hval
    simpa [Fin.removeNth_insertNth] using hrem
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨Fin.removeNth j y.val,
      Finset.mem_erase.mpr ⟨removeNth_ne_top y j hy, Finset.mem_univ _⟩, ?_⟩
    apply Subtype.ext
    simp [hy]
  · have hlt : weight (Fin.insertNth j false v) < 4 :=
      lower4_of_ne_top j (Finset.ne_of_mem_erase hv)
    dsimp only
    rw [dite_eq_left hlt]
    simp [g4, altSign, weight_insertNth_false]

/-- Closed-form expression for `linUpperTop z i`, manifestly independent of `i`. -/
theorem linUpperTop_eq_sum (z : InitialData 4 R) (i : Fin 5) :
    linUpperTop z i =
      ∑ y : InitialVertex 4, altSign R y.val * ((weight y.val : R) - 4) * z y := by
  classical
  unfold linUpperTop
  have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3) ∪
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 3) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · intro hv
      have hle : weight v < 4 := by
        revert v hv; decide
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hle) with hlt | heq
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, heq⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3))
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 3)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, neg_add]
  have hlt_part :
      -∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3),
          g4 v * linExt1 z (Fin.insertNth i true v) =
        ∑ y : InitialVertex 4,
          if y.val i = true then altSign R y.val * z y else 0 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun v hv ↦ ⟨Fin.insertNth i true v, by
        simp only [Finset.mem_filter] at hv
        rw [weight_insertNth_true]; omega⟩)
      (fun v _ ↦ by simp [Finset.mem_filter])
      (fun v₁ _ v₂ _ h ↦ by
        have hval := congrArg (Fin.removeNth i) (congrArg Subtype.val h)
        simpa [Fin.removeNth_insertNth] using hval)
      (fun y hy ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hw : weight (Fin.removeNth i y.val) < 3 := by
        have hins : Fin.insertNth i true (Fin.removeNth i y.val) = y.val := by
          simp [hy]
        have := y.2
        rw [← hins, weight_insertNth_true] at this
        omega
      have hne : Fin.removeNth i y.val ≠ top4V := by
        intro h
        have hwtop : weight top4V = 4 := by decide
        rw [h, hwtop] at hw
        omega
      refine ⟨Fin.removeNth i y.val, ?_, ?_⟩
      · simp [Finset.mem_filter, Finset.mem_erase, hne, hw]
      · apply Subtype.ext
        simp [hy]
    · simp only [Finset.mem_filter] at hv
      have hlt : weight (Fin.insertNth i true v) < 4 := by
        rw [weight_insertNth_true]; omega
      rw [linExt1_initial z ⟨Fin.insertNth i true v, hlt⟩]
      have hsign : -g4 (R := R) v = altSign R (Fin.insertNth i true v) := by
        simp [g4, altSign, weight_insertNth_true, pow_succ]
      rw [← neg_mul, hsign]
  have heq3_part :
      -∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 3),
          g4 v * linExt1 z (Fin.insertNth i true v) =
        ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i, linLowerTop z j := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun j _ ↦ upperPos i j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun v hv ↦ ?_) (fun j hj ↦ ?_)
    · have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Finset.mem_filter, Finset.mem_erase, upperPos_ne_top hji, weight_upperPos hji]
    · by_contra hne
      exact upperPos_injective (Finset.ne_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₂) hne h
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      have hw4 : weight (Fin.insertNth i true v) = 4 := by
        rw [weight_insertNth_true, hv.2]
      let j := missCoord (Fin.insertNth i true v)
      have hji : j ≠ i := by
        intro heq
        have hf := missCoord_false (Fin.insertNth i true v) hw4
        change (Fin.insertNth i true v : Vertex 5) j = false at hf
        rw [heq] at hf
        simp at hf
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
      have hx := eq_insertNth_missCoord (Fin.insertNth i true v) hw4
      have hrem := congrArg (Fin.removeNth i) hx
      simpa [upperPos, j, Fin.removeNth_insertNth] using hrem.symm
    · have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [insertNth_upperPos hji, linExt1_lowerTop, g4_upperPos hji]
      ring
  rw [hlt_part, heq3_part]
  simp_rw [linLowerTop_eq_sum_initial]
  rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hinner :
      -(∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
          if y.val j = false then altSign R y.val * z y else 0) =
        -((((Finset.univ : Finset (Fin 5)).erase i).filter (fun j ↦ y.val j = false)).card : R) *
          (altSign R y.val * z y) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, neg_mul]
  rw [hinner]
  have hcoefZ := congrArg (Int.cast : ℤ → R) (count_false_erase_eq y.val i)
  push_cast at hcoefZ
  cases hy : y.val i
  · simp only [hy, Bool.false_eq_true, ite_false, zero_sub] at hcoefZ ⊢
    calc 0 +
          -↑(((Finset.univ : Finset (Fin 5)).erase i).filter (fun j ↦ y.val j = false)).card *
            (altSign R y.val * z y)
        = -↑(((Finset.univ : Finset (Fin 5)).erase i).filter (fun j ↦ y.val j = false)).card *
            (altSign R y.val * z y) := by ring
      _ = ((weight y.val : R) - 4) * (altSign R y.val * z y) := by rw [hcoefZ]
      _ = altSign R y.val * ((weight y.val : R) - 4) * z y := by ring
  · simp only [hy, ite_true] at hcoefZ ⊢
    calc altSign R y.val * z y +
          -↑(((Finset.univ : Finset (Fin 5)).erase i).filter (fun j ↦ y.val j = false)).card *
            (altSign R y.val * z y)
        = (1 - ↑(((Finset.univ : Finset (Fin 5)).erase i).filter
            (fun j ↦ y.val j = false)).card) * (altSign R y.val * z y) := by ring
      _ = ((weight y.val : R) - 4) * (altSign R y.val * z y) := by rw [hcoefZ]
      _ = altSign R y.val * ((weight y.val : R) - 4) * z y := by ring

/-- The five upper-face linear top values agree identically over every commutative ring. -/
theorem linUpperTop_agree (z : InitialData 4 R) (i : Fin 5) :
    linUpperTop z i = linUpperTop z 0 := by
  rw [linUpperTop_eq_sum, linUpperTop_eq_sum]

/-- The unique 5-cube extension of `z` solving all ten alternating linear face equations. -/
def linSol (z : InitialData 4 R) (x : Vertex 5) : R :=
  Function.update (linExt1 z) top5V (linUpperTop z 0) x

/-- Lower face `j` of the alternating linear 5-cube solution. -/
def linLower (z : InitialData 4 R) (j : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSol z (Fin.insertNth j false v)

/-- Upper face `i` of the alternating linear 5-cube solution. -/
def linUpper (z : InitialData 4 R) (i : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSol z (Fin.insertNth i true v)

theorem linSol_initial (z : InitialData 4 R) (v : InitialVertex 4) :
    linSol z v.val = z v := by
  have hne : v.val ≠ top5V := by
    intro h; have := v.2; rw [h, weight_top5] at this; omega
  rw [linSol, Function.update_of_ne hne, linExt1_initial]

theorem linSol_lowerTop (z : InitialData 4 R) (j : Fin 5) :
    linSol z (Fin.insertNth j false top4V) = linLowerTop z j := by
  have hne : Fin.insertNth j false top4V ≠ top5V := fun h ↦
    Bool.false_ne_true ((insertNth_eq_top5_iff j false top4V).1 h).1
  rw [linSol, Function.update_of_ne hne, linExt1_lowerTop]

theorem linSol_top5 (z : InitialData 4 R) : linSol z top5V = linUpperTop z 0 := by
  rw [linSol, Function.update_self]

theorem linSol_face (z : InitialData 4 R) (i : Fin 5) (b : Bool) :
    ∑ v : Vertex 4, g4 v * linSol z (Fin.insertNth i b v) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), g4_top, one_mul]
  cases b
  · rw [linSol_lowerTop]
    have hsum :
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * linSol z (Fin.insertNth i false v) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * (if h : weight (Fin.insertNth i false v) < 4 then z ⟨_, h⟩ else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt : weight (Fin.insertNth i false v) < 4 :=
        lower4_of_ne_top i (Finset.ne_of_mem_erase hv)
      rw [dite_eq_left hlt, linSol_initial z ⟨_, hlt⟩]
    rw [hsum, linLowerTop, neg_add_cancel]
  · have htop : Fin.insertNth i true top4V = top5V :=
      (insertNth_eq_top5_iff i true top4V).2 ⟨rfl, rfl⟩
    rw [htop, linSol_top5, ← linUpperTop_agree z i]
    have hsum :
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * linSol z (Fin.insertNth i true v) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * linExt1 z (Fin.insertNth i true v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : Fin.insertNth i true v ≠ top5V := fun h ↦
        (Finset.ne_of_mem_erase hv) ((insertNth_eq_top5_iff i true v).1 h).2
      rw [linSol, Function.update_of_ne hne]
    rw [hsum, linUpperTop, neg_add_cancel]

/-- Uniqueness of the alternating linear 5-cube solution from initial data, the five lower faces,
and upper face `0`. -/
theorem linSol_unique {z : InitialData 4 R} {w : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, w v.val = z v)
    (hlow : ∀ j : Fin 5, ∑ v : Vertex 4, g4 v * w (Fin.insertNth j false v) = 0)
    (hup0 : ∑ v : Vertex 4, g4 v * w (Fin.insertNth 0 true v) = 0) :
    w = linSol z := by
  have hlowTop (j : Fin 5) : w (Fin.insertNth j false top4V) = linLowerTop z j := by
    have h := hlow j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), g4_top, one_mul] at h
    have hsum :
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * w (Fin.insertNth j false v) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * (if h : weight (Fin.insertNth j false v) < 4 then z ⟨_, h⟩ else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt : weight (Fin.insertNth j false v) < 4 :=
        lower4_of_ne_top j (Finset.ne_of_mem_erase hv)
      rw [dite_eq_left hlt, hinit ⟨_, hlt⟩]
    rw [hsum] at h
    unfold linLowerTop
    exact eq_neg_of_add_eq_zero_left h
  have hoff (x : Vertex 5) (hx : x ≠ top5V) : w x = linExt1 z x := by
    rcases weight_cases x with h3 | h4 | h5
    · rw [hinit ⟨x, h3⟩, linExt1_initial z ⟨x, h3⟩]
    · rw [eq_insertNth_missCoord x h4, hlowTop, linExt1_lowerTop]
    · exact absurd h5 hx
  have htop5 : w top5V = linUpperTop z 0 := by
    have h := hup0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), g4_top, one_mul] at h
    have htop : Fin.insertNth (0 : Fin 5) true top4V = top5V :=
      (insertNth_eq_top5_iff 0 true top4V).2 ⟨rfl, rfl⟩
    rw [htop] at h
    have hsum :
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * w (Fin.insertNth 0 true v) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * linExt1 z (Fin.insertNth 0 true v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : Fin.insertNth (0 : Fin 5) true v ≠ top5V := fun heq ↦
        (Finset.ne_of_mem_erase hv) ((insertNth_eq_top5_iff 0 true v).1 heq).2
      rw [hoff _ hne]
    rw [hsum] at h
    unfold linUpperTop
    exact eq_neg_of_add_eq_zero_left h
  funext x
  by_cases hx : x = top5V
  · subst hx; rw [htop5, linSol_top5]
  · rw [hoff x hx, linSol, Function.update_of_ne hx]

theorem linSol_zero (x : Vertex 5) : linSol (0 : InitialData 4 R) x = 0 := by
  have h : (0 : Vertex 5 → R) = linSol (0 : InitialData 4 R) :=
    linSol_unique (fun _ ↦ rfl) (fun _ ↦ by simp) (by simp)
  exact (congrFun h x).symm

theorem linSol_map {S : Type*} [CommRing S] (φ : R →+* S) (z : InitialData 4 R) (x : Vertex 5) :
    linSol (fun v ↦ φ (z v)) x = φ (linSol z x) := by
  have h : (fun y ↦ φ (linSol z y)) = linSol (fun v ↦ φ (z v)) := by
    refine linSol_unique (fun v ↦ by rw [linSol_initial]) (fun j ↦ ?_) ?_
    · have hf := congrArg φ (linSol_face z j false)
      simpa only [map_sum, map_mul, map_zero, g4_map] using hf
    · have hf := congrArg φ (linSol_face z 0 true)
      simpa only [map_sum, map_mul, map_zero, g4_map] using hf
  exact (congrFun h x).symm

theorem linLower_map {S : Type*} [CommRing S] (φ : R →+* S) (z : InitialData 4 R) (j : Fin 5)
    (v : Vertex 4) :
    linLower (fun u ↦ φ (z u)) j v = φ (linLower z j v) :=
  linSol_map φ z (Fin.insertNth j false v)

theorem linUpper_map {S : Type*} [CommRing S] (φ : R →+* S) (z : InitialData 4 R) (i : Fin 5)
    (v : Vertex 4) :
    linUpper (fun u ↦ φ (z u)) i v = φ (linUpper z i v) :=
  linSol_map φ z (Fin.insertNth i true v)

theorem linSol_add_const (z : InitialData 4 R) (s : R) (x : Vertex 5) :
    linSol (fun v ↦ z v + s) x = linSol z x + s := by
  have h : (fun y ↦ linSol z y + s) = linSol (fun v ↦ z v + s) := by
    refine linSol_unique (fun v ↦ by rw [linSol_initial]) (fun j ↦ ?_) ?_
    · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, linSol_face, sum_g4, zero_mul,
        add_zero]
    · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, linSol_face, sum_g4, zero_mul,
        add_zero]
  exact (congrFun h x).symm

/-- Linear face sum on a lower face when all initial vertices vanish. -/
theorem sum_lower_of_initial_zero {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (j : Fin 5) :
    ∑ v : Vertex 4, g4 v * δ (Fin.insertNth j false v) = δ (Fin.insertNth j false top4V) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), g4_top, one_mul]
  have hzero :
      ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          g4 v * δ (Fin.insertNth j false v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hlt := lower4_of_ne_top j (Finset.ne_of_mem_erase hv)
    rw [hinit ⟨_, hlt⟩, mul_zero]
  rw [hzero, add_zero]

/-- Linear face sum on an upper face when all initial vertices vanish. -/
theorem sum_upper_of_initial_zero {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (i : Fin 5) :
    ∑ v : Vertex 4, g4 v * δ (Fin.insertNth i true v) =
      δ top5V +
        ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
          (-1 : R) * δ (Fin.insertNth j false top4V) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), g4_top, one_mul]
  have htop : Fin.insertNth i true top4V = top5V :=
    (insertNth_eq_top5_iff i true top4V).2 ⟨rfl, rfl⟩
  rw [htop]
  congr 1
  have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3) ∪
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 3) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hv
      have hle : weight v < 4 := by revert v hv; decide
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hle) with hlt | heq
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, heq⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3))
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 3)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero :
      ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3),
          g4 v * δ (Fin.insertNth i true v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter] at hv
    have hlt : weight (Fin.insertNth i true v) < 4 := by
      rw [weight_insertNth_true]; omega
    rw [hinit ⟨_, hlt⟩, mul_zero]
  rw [hzero, zero_add]
  symm
  refine Finset.sum_bij (fun j _ ↦ upperPos i j) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun v hv ↦ ?_) (fun j hj ↦ ?_)
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Finset.mem_filter, Finset.mem_erase, upperPos_ne_top hji, weight_upperPos hji]
  · by_contra hne
    exact upperPos_injective (Finset.ne_of_mem_erase hj₁) (Finset.ne_of_mem_erase hj₂) hne h
  · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
    have hw4 : weight (Fin.insertNth i true v) = 4 := by
      rw [weight_insertNth_true, hv.2]
    let j := missCoord (Fin.insertNth i true v)
    have hji : j ≠ i := by
      intro heq
      have hf := missCoord_false (Fin.insertNth i true v) hw4
      change (Fin.insertNth i true v : Vertex 5) j = false at hf
      rw [heq] at hf
      simp at hf
    refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
    have hx := eq_insertNth_missCoord (Fin.insertNth i true v) hw4
    have hrem := congrArg (Fin.removeNth i) hx
    simpa [upperPos, j, Fin.removeNth_insertNth] using hrem.symm
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [insertNth_upperPos hji, g4_upperPos hji]

end LinearSolution

/-! ## The defect operator -/

section DefectEval

variable {R : Type*} [CommRing R]

/-- The linear 5-cube defect operator evaluated at initial data `z` and upper-face index `i`:
`P(L_i) - P(L_0) - P(U_i) + P(U_0)`. -/
def defectEval (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  eval (linLower z i) P - eval (linLower z 0) P - eval (linUpper z i) P + eval (linUpper z 0) P

@[simp] theorem defectEval_zero (z : InitialData 4 R) (i : Fin 5) :
    defectEval (0 : MvPolynomial (Vertex 4) R) z i = 0 := by
  simp [defectEval]

theorem defectEval_add (P Q : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (P + Q) z i = defectEval P z i + defectEval Q z i := by
  simp only [defectEval, map_add]
  ring

theorem defectEval_sub (P Q : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (P - Q) z i = defectEval P z i - defectEval Q z i := by
  simp only [defectEval, map_sub]
  ring

theorem defectEval_neg (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (-P) z i = -defectEval P z i := by
  simp only [defectEval, map_neg]
  ring

theorem defectEval_smul (c : R) (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (c • P) z i = c * defectEval P z i := by
  simp only [defectEval, smul_eq_C_mul, map_mul, eval_C]
  ring

theorem defectEval_C_mul (c : R) (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (C c * P) z i = c * defectEval P z i := by
  simp only [defectEval, map_mul, eval_C]
  ring

theorem defectEval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEval (∑ a ∈ s, f a) z i = ∑ a ∈ s, defectEval (f a) z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, defectEval_add, ih]

theorem eval_map_comp {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : σ → R) (P : MvPolynomial σ R) :
    eval (fun v ↦ φ (f v)) (MvPolynomial.map φ P) = φ (eval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p v ihp => simp [map_mul, ihp]

theorem defectEval_map {S : Type*} [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEval (MvPolynomial.map φ P) (fun v ↦ φ (z v)) i = φ (defectEval P z i) := by
  simp only [defectEval, map_add, map_sub]
  have hL (j : Fin 5) :
      eval (linLower (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linLower z j) P) := by
    have hfun : linLower (fun v ↦ φ (z v)) j = fun v ↦ φ (linLower z j v) :=
      funext fun v ↦ linLower_map φ z j v
    rw [hfun, eval_map_comp]
  have hU (j : Fin 5) :
      eval (linUpper (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linUpper z j) P) := by
    have hfun : linUpper (fun v ↦ φ (z v)) j = fun v ↦ φ (linUpper z j v) :=
      funext fun v ↦ linUpper_map φ z j v
    rw [hfun, eval_map_comp]
  rw [hL i, hL 0, hU i, hU 0]

end DefectEval

/-! ## Translation lowering (`δ = ∑_v ∂_v`) -/

section TranslationLowering

private theorem eval_poly_shift {σ R : Type*} [CommRing R] (x : σ → R) (s : R)
    (F : MvPolynomial σ R) :
    Polynomial.eval s (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F) =
      eval (fun v ↦ x v + s) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [eval₂_add, map_add, ihp, ihq]
  | mul_X p v ihp => simp [eval₂_mul, map_mul, ihp]

private theorem coeff_zero_poly_shift {σ R : Type*} [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 0 = eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_poly_shift]
  simp

private theorem coeff_one_poly_shift {σ R : Type*} [Fintype σ] [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 1 =
      eval x (∑ v : σ, pderiv v F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q ihp ihq =>
    rw [eval₂_add, Polynomial.coeff_add, ihp, ihq]
    simp only [map_add, Finset.sum_add_distrib]
  | mul_X p v ihp =>
    rw [eval₂_mul, eval₂_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, coeff_zero_poly_shift, ihp]
    have hpd : ∑ u : σ, pderiv u (p * X v) =
        (∑ u : σ, pderiv u p) * X v + p := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have h1 : ∑ u : σ, (Pi.single u (1 : MvPolynomial σ R) v) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [h1, mul_one]
      ring
    rw [hpd, map_add, map_mul, eval_X]

/-- Translation lowering: if `defectEval F z i = 0` for all `z, i` over an infinite field
(in particular any field of characteristic zero), then `defectEval (∑ v, pderiv v F) z i = 0`. -/
theorem defectEval_delta_of_zero {K : Type*} [Field K] [Infinite K]
    {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval F z i = 0)
    (z : InitialData 4 K) (i : Fin 5) :
    defectEval (∑ v : Vertex 4, pderiv v F) z i = 0 := by
  classical
  let poly : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLower z i v) + Polynomial.X) F -
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLower z 0 v) + Polynomial.X) F -
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpper z i v) + Polynomial.X) F +
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpper z 0 v) + Polynomial.X) F
  have hvanish : ∀ s : K, Polynomial.eval s poly = 0 := by
    intro s
    simp only [poly, Polynomial.eval_add, Polynomial.eval_sub, eval_poly_shift]
    have hL (j : Fin 5) : (fun v ↦ linLower z j v + s) = linLower (fun u ↦ z u + s) j := by
      funext v; exact (linSol_add_const z s (Fin.insertNth j false v)).symm
    have hU (j : Fin 5) : (fun v ↦ linUpper z j v + s) = linUpper (fun u ↦ z u + s) j := by
      funext v; exact (linSol_add_const z s (Fin.insertNth j true v)).symm
    rw [hL i, hL 0, hU i, hU 0]
    exact hdef (fun u ↦ z u + s) i
  have hpoly0 : poly = 0 := by
    by_contra hne
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset poly.roots.toFinset
    have hroot : Polynomial.IsRoot poly s := hvanish s
    exact hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
  have hc1 : poly.coeff 1 = 0 := by rw [hpoly0, Polynomial.coeff_zero]
  simpa only [poly, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_one_poly_shift,
    defectEval] using hc1

end TranslationLowering

/-! ## `C_2 × C_2` symmetries (`rev4V` and `anti4V`) of `defectEval` -/

section Symmetries

/-- Coordinate reversal on the 4-cube. -/
def rev4V (v : Vertex 4) : Vertex 4 := fun j ↦ v ⟨3 - j.val, by omega⟩

/-- Bit-flip (antipodal) involution on the 4-cube. -/
def anti4V (v : Vertex 4) : Vertex 4 := fun j ↦ !(v j)

/-- Coordinate reversal on the 5-cube. -/
def rev5V (x : Vertex 5) : Vertex 5 := fun k ↦ x ⟨4 - k.val, by omega⟩

/-- Bit-flip (antipodal) involution on the 5-cube. -/
def anti5V (x : Vertex 5) : Vertex 5 := fun k ↦ !(x k)

theorem rev4V_invol (v : Vertex 4) : rev4V (rev4V v) = v := by
  revert v; decide

theorem anti4V_invol (v : Vertex 4) : anti4V (anti4V v) = v := by
  revert v; decide

theorem weight_rev4V (v : Vertex 4) : weight (rev4V v) = weight v := by
  revert v; decide

theorem weight_rev5V (x : Vertex 5) : weight (rev5V x) = weight x := by
  revert x; decide

theorem g4_rev4V {R : Type*} [Ring R] (v : Vertex 4) : g4 (R := R) (rev4V v) = g4 v := by
  simp [g4, altSign, weight_rev4V]

theorem g4_anti4V {R : Type*} [CommRing R] (v : Vertex 4) : g4 (R := R) (anti4V v) = g4 v := by
  have hZ : g4Z (anti4V v) = g4Z v := by revert v; decide
  have h := congrArg (Int.cast : ℤ → R) hZ
  simpa [g4, g4Z, altSign] using h

theorem rev5V_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    rev5V (Fin.insertNth i b v) = Fin.insertNth (Fin.rev i) b (rev4V v) := by
  revert i b v; decide

theorem anti5V_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    anti5V (Fin.insertNth i b v) = Fin.insertNth i (!b) (anti4V v) := by
  revert i b v; decide

theorem rev4V_bijective : Function.Bijective rev4V :=
  Function.Involutive.bijective rev4V_invol

theorem anti4V_bijective : Function.Bijective anti4V :=
  Function.Involutive.bijective anti4V_invol

/-- `defectEval` vanishing is invariant under coordinate reversal `rev4V`. -/
theorem defectEval_rename_rev4 {R : Type*} [CommRing R]
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectEval F z i = 0)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEval (rename rev4V F) z i = 0 := by
  let z' : InitialData 4 R := fun v ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩
  have hsol : (fun x ↦ linSol z (rev5V x)) = linSol z' := by
    refine linSol_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
    · exact linSol_initial z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩
    · have hsum :
          ∑ v : Vertex 4, g4 v * linSol z (rev5V (Fin.insertNth j false v)) =
            ∑ v : Vertex 4, g4 (rev4V v) * linSol z (Fin.insertNth (Fin.rev j) false (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [g4_rev4V, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z (Fin.rev j) false)
    · have hsum :
          ∑ v : Vertex 4, g4 v * linSol z (rev5V (Fin.insertNth 0 true v)) =
            ∑ v : Vertex 4, g4 (rev4V v) * linSol z (Fin.insertNth (Fin.rev 0) true (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [g4_rev4V, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z (Fin.rev 0) true)
  have hL (j : Fin 5) : linLower z j ∘ rev4V = linLower z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j false (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) false v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linLower, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) false v)
  have hU (j : Fin 5) : linUpper z j ∘ rev4V = linUpper z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j true (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) true v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linUpper, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) true v)
  have h1 := hdef z' (Fin.rev i)
  have h2 := hdef z' (Fin.rev 0)
  simp only [defectEval, eval_rename, hL, hU] at h1 h2 ⊢
  linear_combination h1 - h2

/-- `defectEval` vanishing is invariant under the bit-flip involution `anti4V`. -/
theorem defectEval_rename_anti4 {R : Type*} [CommRing R]
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectEval F z i = 0)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEval (rename anti4V F) z i = 0 := by
  let w : Vertex 5 → R := fun x ↦ linSol z (anti5V x)
  let z' : InitialData 4 R := fun v ↦ w v.val
  have hsol : w = linSol z' := by
    refine linSol_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
    · have hsum :
          ∑ v : Vertex 4, g4 v * w (Fin.insertNth j false v) =
            ∑ v : Vertex 4, g4 (anti4V v) * linSol z (Fin.insertNth j true (anti4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w, g4_anti4V, anti5V_insertNth, Bool.not_false]
      rw [hsum]
      exact (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z j true)
    · have hsum :
          ∑ v : Vertex 4, g4 v * w (Fin.insertNth 0 true v) =
            ∑ v : Vertex 4, g4 (anti4V v) * linSol z (Fin.insertNth 0 false (anti4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w, g4_anti4V, anti5V_insertNth, Bool.not_true]
      rw [hsum]
      exact (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z 0 false)
  have hL (j : Fin 5) : linLower z j ∘ anti4V = linUpper z' j := by
    funext v
    have h1 : Fin.insertNth j false (anti4V v) = anti5V (Fin.insertNth j true v) := by
      rw [anti5V_insertNth, Bool.not_true]
    simp only [Function.comp_apply, linLower, linUpper, h1]
    exact congrFun hsol (Fin.insertNth j true v)
  have hU (j : Fin 5) : linUpper z j ∘ anti4V = linLower z' j := by
    funext v
    have h1 : Fin.insertNth j true (anti4V v) = anti5V (Fin.insertNth j false v) := by
      rw [anti5V_insertNth, Bool.not_false]
    simp only [Function.comp_apply, linLower, linUpper, h1]
    exact congrFun hsol (Fin.insertNth j false v)
  have h := hdef z' i
  simp only [defectEval, eval_rename, hL, hU] at h ⊢
  linear_combination -h

end Symmetries

end IntegrableSystems.BHCC.AllMinusAllDeg
