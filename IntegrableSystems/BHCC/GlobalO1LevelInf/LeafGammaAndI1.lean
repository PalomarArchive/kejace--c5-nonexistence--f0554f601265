module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.IndetElim

/-!
# Unconditional Exclusion of Leaf `(γ)` and Sharp `S₁` Wronskian Collapse (`d ≤ 16`)

This module applies the pure-algebraic Single Indeterminacy Elimination, Möbius Surjectivity,
and Universal `c₀`-Miracle from `IndetElim.lean` over ANY infinite field `K` to prove:

1. **`not_upper0_zero_of_S1_nonvanish` (Unconditional Death of Leaf `(γ)` on `Σ₀(S₀)`):**
   For EVERY `AllDegCandidate P` over ANY infinite field `K`, if `W₀(P)` does NOT vanish
   identically on `S₁`, then `(upperA4 (polyFn P) 0, upperB4 (polyFn P) 0)` CANNOT both vanish
   identically on `Σ₀(S₀)`!
2. **`wronskian_S1_dir1_dir3_of_dir0_ne_zero` (Sharp Leaf `(γ)` Elimination):**
   For EVERY `AllDegCandidate P` in Stratum 5c (`topA P ≡ 0 ∧ topB P ≡ 0`), whenever `W₀(P)` is
   nonzero on `S₁`, BOTH `W₁(P)` AND `W₃(P)` vanish identically on `S₁`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section Helpers

variable {K : Type*} [Field K]

/-- Coordinate-collapse map for `S_{W₃_all} = {all 4 weight-3 vertices equal}`. -/
def collapseSW3All (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 3 then lagW3 0 else v.1

/-- Representative weight-2 vertex with `v m = false`. -/
def repW2Block (m : Fin 4) : Vertex 4 :=
  match m with
  | 0 => ![false, false, true, true]
  | 1 => ![false, false, true, true]
  | 2 => ![false, true, false, true]
  | 3 => ![false, true, true, false]

/-- Coordinate-collapse map for `S_{W₂, 3of6}^(m) = {all 3 weight-2 vertices with v m = false equal}`. -/
def collapseSW2Block (m : Fin 4) (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 2 ∧ v.1 m = false then repW2Block m else v.1

/-- Coordinate-collapse map for `S_{W₁_all} = {all 4 weight-1 vertices equal}`. -/
def collapseSW1All (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 1 then ![true, false, false, false] else v.1

/-- Coordinate-collapse map for `S_{W₁, 3of4}^(0) = {3 weight-1 vertices with v 0 = false equal}`. -/
def collapseSW1Block0 (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 1 ∧ v.1 0 = false then ![false, false, false, true] else v.1

/-- Private weight-3 variable `y_{a, b}` (`a ≠ b`) of the 5-cube: weight-3 vertex missing coords `a, b`. -/
def edgeY5 (a b : Fin 5) (hab : a ≠ b) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k ≠ a ∧ k ≠ b), by revert a b hab; decide⟩

theorem edgeY5_val (a b : Fin 5) (hab : a ≠ b) (k : Fin 5) :
    (edgeY5 a b hab).1 k = decide (k ≠ a ∧ k ≠ b) := rfl

theorem edgeY5_eq_lowerInit (a b : Fin 5) (hab : a ≠ b) :
    edgeY5 a b hab = lowerInitSub a ⟨lagW3 (dIdx a b), lagW3_ne_top4V _⟩ := by
  revert a b hab; decide

theorem edgeY5_not_in_lower {a b c : Fin 5} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (v : NonTop4) : lowerInitSub c v ≠ edgeY5 a b hab := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 c) heq
  simp only [lowerInitSub, lowerInit_val_self, edgeY5_val] at h1
  have ht : decide (c ≠ a ∧ c ≠ b) = true := decide_eq_true ⟨hca, hcb⟩
  rw [ht] at h1
  exact Bool.false_ne_true h1

theorem edgeY5_not_in_upper_left {a b : Fin 5} (hab : a ≠ b)
    {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upperInit a v hv ≠ edgeY5 a b hab := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 a) heq
  simp only [upperInit_val_self, edgeY5_val, ne_eq, not_true_eq_false, false_and, decide_false] at h1
  exact Bool.false_ne_true h1.symm

theorem edgeY5_not_in_upper_right {a b : Fin 5} (hab : a ≠ b)
    {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upperInit b v hv ≠ edgeY5 a b hab := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 b) heq
  simp only [upperInit_val_self, edgeY5_val, ne_eq, not_true_eq_false, and_false, decide_false] at h1
  exact Bool.false_ne_true h1.symm

private theorem insertNth_inj (j : Fin 5) (b : Bool) {u v : Vertex 4}
    (h : Fin.insertNth (α := fun _ ↦ Bool) j b u = Fin.insertNth (α := fun _ ↦ Bool) j b v) : u = v :=
  funext fun k ↦ by
    have hk := congrFun h (j.succAbove k)
    simpa using hk

private theorem lowerInitSub_inj (j : Fin 5) : Function.Injective (lowerInitSub j) := fun _ _ h ↦
  Subtype.ext (insertNth_inj j false (congrArg Subtype.val h))

private theorem dIdx_zero_eq_zero (j : Fin 5) (hj : j ≠ 0) : dIdx j 0 = 0 := by
  revert j hj; decide

private theorem dIdx_succAbove_eq (i : Fin 5) (k : Fin 4) : dIdx i (i.succAbove k) = k := by
  revert i k; decide

private theorem succAbove_zero_eq_zero (i : Fin 5) (hi : i ≠ 0) : i.succAbove 0 = 0 := by
  revert i hi; decide

private theorem missCoord_insertNth_true_lagW3 (i : Fin 5) (k : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 k)) = i.succAbove k := by
  revert i k; decide

private theorem lagW3Idx_lagW3 (k : Fin 4) : lagW3Idx (lagW3 k) = k := by
  revert k; decide

private theorem edgeY5_succAbove_ne (i : Fin 5) (k₁ k₂ : Fin 4) (h : k₁ ≠ k₂) :
    edgeY5 (i.succAbove k₁) i (Fin.succAbove_ne i k₁) ≠
    edgeY5 (i.succAbove k₂) i (Fin.succAbove_ne i k₂) := by
  revert i k₁ k₂ h; decide

private theorem collapseSW1Block0_ne_top4V (v : NonTop4) : collapseSW1Block0 v ≠ top4V := by
  revert v; decide

private theorem collapseSW1Block0_lagW3 (k : Fin 4) :
    collapseSW1Block0 ⟨lagW3 k, lagW3_ne_top4V k⟩ = lagW3 k := by
  revert k; decide

/-- Updating `a` at `edgeY5 j i` updates ONLY `lagW3 (dIdx j i)` in `lower j`! -/
theorem eval_lower_update_edgeY5 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {j i : Fin 5} (hji : j ≠ i) (a : InitialData 4 K) (t : K) :
    eval (update a (edgeY5 j i hji) t) (lowerA4 (polyFn P) j) =
      eval (update (fun v : NonTop4 ↦ lower4 a j v.1) ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩ t) (topASub P) ∧
    eval (update a (edgeY5 j i hji) t) (lowerB4 (polyFn P) j) =
      eval (update (fun v : NonTop4 ↦ lower4 a j v.1) ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩ t) (topBSub P) := by
  rw [lowerA4_eq_rename_topASub hMA j, lowerB4_eq_rename_topBSub hMA j,
    eval_rename_lowerInitSub, eval_rename_lowerInitSub]
  have hfn : (fun v : NonTop4 ↦ lower4 (update a (edgeY5 j i hji) t) j v.1) =
      update (fun v : NonTop4 ↦ lower4 a j v.1) ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩ t := by
    funext v
    have hlt := lower4_of_ne_top j v.2
    simp only [lower4, ext0, hlt, dite_true]
    by_cases hv : v = ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩
    · subst hv
      rw [update_self]
      have heq : (⟨Fin.insertNth j false (lagW3 (dIdx j i)), hlt⟩ : InitialVertex 4) = edgeY5 j i hji :=
        (edgeY5_eq_lowerInit j i hji).symm
      rw [heq, update_self]
    · rw [update_of_ne hv]
      simp only [lower4, ext0, hlt, dite_true]
      have hne : (⟨Fin.insertNth j false v.1, hlt⟩ : InitialVertex 4) ≠ edgeY5 j i hji := by
        rw [edgeY5_eq_lowerInit j i hji]
        exact fun h ↦ hv (lowerInitSub_inj j h)
      exact update_of_ne hne t a
  rw [hfn]; exact ⟨rfl, rfl⟩

/-- One-variable Möbius surjectivity directly on `lower j` via `edgeY5 j i`! -/
theorem exists_update_edgeY5_ratio [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {j i : Fin 5} (hji : j ≠ i) (a : InitialData 4 K)
    (hW : eval (fun v : NonTop4 ↦ lower4 a j v.1)
      (wronskianSub P ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩) ≠ 0) :
    ∃ bad : K, ∀ z : K, z ≠ bad → ∃ t : K,
      eval (update a (edgeY5 j i hji) t) (lowerA4 (polyFn P) j) ≠ 0 ∧
      -eval (update a (edgeY5 j i hji) t) (lowerB4 (polyFn P) j) /
        eval (update a (edgeY5 j i hji) t) (lowerA4 (polyFn P) j) = z := by
  let f : NonTop4 → K := fun v ↦ lower4 a j v.1
  let w₀ : NonTop4 := ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩
  have hA1 : (topASub P).degreeOf w₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) w₀
  have hB1 : (topBSub P).degreeOf w₀ ≤ 1 := degreeOf_restrictNonTop_le hMA w₀
  let a₁ : K := eval f (pderiv w₀ (topASub P))
  let a₀ : K := eval (update f w₀ 0) (topASub P)
  let b₁ : K := eval f (pderiv w₀ (topBSub P))
  let b₀ : K := eval (update f w₀ 0) (topBSub P)
  have hAf (t : K) : eval (update f w₀ t) (topASub P) = a₁ * t + a₀ := by
    have h1 := eval_update_of_degreeOf_le_one hA1 f t
    linear_combination h1
  have hBf (t : K) : eval (update f w₀ t) (topBSub P) = b₁ * t + b₀ := by
    have h1 := eval_update_of_degreeOf_le_one hB1 f t
    linear_combination h1
  have hdet : a₁ * b₀ - a₀ * b₁ ≠ 0 := by
    have hA_self := hAf (f w₀)
    have hB_self := hBf (f w₀)
    rw [update_eq_self] at hA_self hB_self
    have hWeq : eval f (wronskianSub P w₀) = a₁ * b₀ - a₀ * b₁ := by
      rw [wronskianSub, map_sub, map_mul, map_mul, hA_self, hB_self]
      change a₁ * (b₁ * f w₀ + b₀) - (a₁ * f w₀ + a₀) * b₁ = a₁ * b₀ - a₀ * b₁
      ring
    rwa [← hWeq]
  by_cases ha1 : a₁ = 0
  · refine ⟨0, fun z _ ↦ ?_⟩
    have hb1 : b₁ ≠ 0 := fun hb ↦ hdet (by simp [ha1, hb])
    have hz : a₁ * z + b₁ ≠ 0 := by simp [ha1, hb1]
    obtain ⟨t, htA, htr⟩ := mobius_surj hdet hz
    refine ⟨t, ?_, ?_⟩
    · rw [(eval_lower_update_edgeY5 hMA hji a t).1]; rwa [hAf t]
    · rw [(eval_lower_update_edgeY5 hMA hji a t).1, (eval_lower_update_edgeY5 hMA hji a t).2,
        hAf t, hBf t]; exact htr
  · refine ⟨-b₁ / a₁, fun z hz ↦ ?_⟩
    have hz' : a₁ * z + b₁ ≠ 0 := fun h0 ↦ hz (by
      apply mul_left_cancel₀ ha1
      rw [mul_div_cancel₀ _ ha1]; linear_combination h0)
    obtain ⟨t, htA, htr⟩ := mobius_surj hdet hz'
    refine ⟨t, ?_, ?_⟩
    · rw [(eval_lower_update_edgeY5 hMA hji a t).1]; rwa [hAf t]
    · rw [(eval_lower_update_edgeY5 hMA hji a t).1, (eval_lower_update_edgeY5 hMA hji a t).2,
        hAf t, hBf t]; exact htr

/-- **4-Slot Independent Möbius Surjectivity on `F : MvPolynomial NonTop4 K`.** -/
theorem eval_eq_zero_of_avoid_four [Infinite K] (F : MvPolynomial NonTop4 K)
    (base : NonTop4 → K) (bad : Fin 4 → K)
    (hvan : ∀ z : Fin 4 → K, (∀ m : Fin 4, z m ≠ bad m) →
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 3 then z (lagW3Idx v.1) else base v) F = 0) :
    ∀ z : Fin 4 → K,
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 3 then z (lagW3Idx v.1) else base v) F = 0 := by
  let G : MvPolynomial (Fin 4) K :=
    aeval (fun v : NonTop4 ↦ if Cube.weight v.1 = 3 then X (lagW3Idx v.1) else C (base v)) F
  have hevG (z : Fin 4 → K) :
      eval z G = eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 3 then z (lagW3Idx v.1) else base v) F := by
    dsimp only [G]; rw [eval_aeval_eq]
    congr 2; funext v; split_ifs <;> simp
  have hprod_ne : (∏ m : Fin 4, ((X m : MvPolynomial (Fin 4) K) - C (bad m))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ ?_
    have := congrArg (MvPolynomial.eval (fun _ ↦ bad m + 1)) h0
    simp at this
  have hG0 : G = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun z hz ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hz
    rw [hevG z]
    refine hvan z fun m hzm ↦ ?_
    have hm := hz m (Finset.mem_univ m)
    simp [hzm] at hm
  intro z
  rw [← hevG z, hG0, map_zero]

/-- **Standalone 3-slot rational homogenization helper:**
Given `P : MvPolynomial σ K`, three distinct slots `e₁, e₂, e₃ : σ`, base evaluation `a : σ → K`,
and rational functions `numP k / denP k` (`k = 1, 2, 3`) in `MvPolynomial τ K`, builds a polynomial
`homog3Poly` whose evaluation at any `z` with `denP 1, denP 2, denP 3 ≠ 0` equals
`(eval z (denP 1) * eval z (denP 2) * eval z (denP 3)) ^ P.totalDegree * eval a_t P`. -/
noncomputable def homog3Poly {σ τ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ K) (e1 e2 e3 : σ) (a : σ → K)
    (num1 den1 num2 den2 num3 den3 : MvPolynomial τ K) : MvPolynomial τ K :=
  let D := P.totalDegree
  ∑ d ∈ P.support,
    C (P.coeff d) *
    (∏ w ∈ d.support,
      if w = e1 then num1 ^ d w * den1 ^ (D - d w)
      else if w = e2 then num2 ^ d w * den2 ^ (D - d w)
      else if w = e3 then num3 ^ d w * den3 ^ (D - d w)
      else C (a w ^ d w)) *
    (if e1 ∈ d.support then 1 else den1 ^ D) *
    (if e2 ∈ d.support then 1 else den2 ^ D) *
    (if e3 ∈ d.support then 1 else den3 ^ D)

private theorem homog3_factor {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (e1 e2 e3 : σ) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (c1 c2 c3 : K) :
    (∏ w ∈ s, if w = e1 then c1 else if w = e2 then c2 else if w = e3 then c3 else 1) *
    (if e1 ∈ s then 1 else c1) * (if e2 ∈ s then 1 else c2) * (if e3 ∈ s then 1 else c3) =
    c1 * c2 * c3 := by
  classical
  have h1 : ∀ t : Finset σ, e1 ∉ t → e2 ∉ t → e3 ∉ t →
      (∏ w ∈ t, if w = e1 then c1 else if w = e2 then c2 else if w = e3 then c3 else 1) = 1 :=
    fun t h1 h2 h3 ↦ Finset.prod_eq_one fun w hw ↦ by
      have ha : w ≠ e1 := fun h ↦ h1 (h ▸ hw)
      have hb : w ≠ e2 := fun h ↦ h2 (h ▸ hw)
      have hc : w ≠ e3 := fun h ↦ h3 (h ▸ hw)
      simp [ha, hb, hc]
  have hstep (e : σ) (t : Finset σ) (he : e ∈ t) (f : σ → K) :
      ∏ w ∈ t, f w = f e * ∏ w ∈ t.erase e, f w := (Finset.mul_prod_erase t f he).symm
  -- Peel `e1`, then `e2`, then `e3` from `s`!
  let f : σ → K := fun w ↦ if w = e1 then c1 else if w = e2 then c2 else if w = e3 then c3 else 1
  change (∏ w ∈ s, f w) * (if e1 ∈ s then 1 else c1) * (if e2 ∈ s then 1 else c2) * (if e3 ∈ s then 1 else c3) = c1 * c2 * c3
  have hf1 : f e1 = c1 := by simp [f]
  have hf2 : f e2 = c2 := by simp [f, h12.symm]
  have hf3 : f e3 = c3 := by simp [f, h13.symm, h23.symm]
  have hpeel1 : (∏ w ∈ s, f w) * (if e1 ∈ s then 1 else c1) = c1 * ∏ w ∈ s.erase e1, f w := by
    by_cases hm : e1 ∈ s
    · rw [hstep e1 s hm f, hf1, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), mul_one]
    · rw [Finset.erase_eq_of_notMem hm, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_comm]
  let s1 := s.erase e1
  have hpeel2 : (∏ w ∈ s1, f w) * (if e2 ∈ s then 1 else c2) = c2 * ∏ w ∈ s1.erase e2, f w := by
    have hiff : e2 ∈ s1 ↔ e2 ∈ s := Finset.mem_erase.trans (and_iff_right h12.symm)
    by_cases hm : e2 ∈ s
    · have hm1 : e2 ∈ s1 := hiff.mpr hm
      rw [hstep e2 s1 hm1 f, hf2, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), mul_one]
    · have hm1 : e2 ∉ s1 := fun h ↦ hm (hiff.mp h)
      rw [Finset.erase_eq_of_notMem hm1, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_comm]
  let s2 := s1.erase e2
  have hpeel3 : (∏ w ∈ s2, f w) * (if e3 ∈ s then 1 else c3) = c3 * ∏ w ∈ s2.erase e3, f w := by
    have hiff : e3 ∈ s2 ↔ e3 ∈ s :=
      (Finset.mem_erase.trans (and_iff_right h23.symm)).trans
        (Finset.mem_erase.trans (and_iff_right h13.symm))
    by_cases hm : e3 ∈ s
    · have hm2 : e3 ∈ s2 := hiff.mpr hm
      rw [hstep e3 s2 hm2 f, hf3, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), mul_one]
    · have hm2 : e3 ∉ s2 := fun h ↦ hm (hiff.mp h)
      rw [Finset.erase_eq_of_notMem hm2, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_comm]
  have hrest : ∏ w ∈ s2.erase e3, f w = 1 :=
    h1 (s2.erase e3) (by simp [s2, s1]) (by simp [s2]) (by simp)
  calc (∏ w ∈ s, f w) * (if e1 ∈ s then 1 else c1) * (if e2 ∈ s then 1 else c2) * (if e3 ∈ s then 1 else c3)
      = (c1 * ∏ w ∈ s1, f w) * (if e2 ∈ s then 1 else c2) * (if e3 ∈ s then 1 else c3) := by rw [hpeel1]
    _ = c1 * ((∏ w ∈ s1, f w) * (if e2 ∈ s then 1 else c2)) * (if e3 ∈ s then 1 else c3) := by ring
    _ = c1 * (c2 * ∏ w ∈ s2, f w) * (if e3 ∈ s then 1 else c3) := by rw [hpeel2]
    _ = c1 * c2 * ((∏ w ∈ s2, f w) * (if e3 ∈ s then 1 else c3)) := by ring
    _ = c1 * c2 * (c3 * ∏ w ∈ s2.erase e3, f w) := by rw [hpeel3]
    _ = c1 * c2 * c3 := by rw [hrest, mul_one]

theorem eval_homog3Poly {σ τ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ K) (e1 e2 e3 : σ) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (a : σ → K) (num1 den1 num2 den2 num3 den3 : MvPolynomial τ K)
    (z : τ → K) (hd1 : eval z den1 ≠ 0) (hd2 : eval z den2 ≠ 0) (hd3 : eval z den3 ≠ 0) :
    eval z (homog3Poly P e1 e2 e3 a num1 den1 num2 den2 num3 den3) =
      (eval z den1 * eval z den2 * eval z den3) ^ P.totalDegree *
      eval (fun w ↦
        if w = e1 then eval z num1 / eval z den1
        else if w = e2 then eval z num2 / eval z den2
        else if w = e3 then eval z num3 / eval z den3
        else a w) P := by
  classical
  let D := P.totalDegree
  dsimp only [homog3Poly]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial]
  have hle_D (w : σ) : d w ≤ D := by
    have h1 : d w ≤ d.sum (fun _ e ↦ e) := by
      by_cases hw : w ∈ d.support
      · exact Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hw
      · have := Finsupp.notMem_support_iff.mp hw; omega
    exact h1.trans (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hd)
  simp only [map_mul, eval_C, map_prod]
  have hterm (w : σ) (_ : w ∈ d.support) :
      eval z (if w = e1 then num1 ^ d w * den1 ^ (D - d w)
        else if w = e2 then num2 ^ d w * den2 ^ (D - d w)
        else if w = e3 then num3 ^ d w * den3 ^ (D - d w)
        else C (a w ^ d w)) =
      (if w = e1 then eval z den1 ^ D else if w = e2 then eval z den2 ^ D
        else if w = e3 then eval z den3 ^ D else 1) *
      (if w = e1 then eval z num1 / eval z den1
        else if w = e2 then eval z num2 / eval z den2
        else if w = e3 then eval z num3 / eval z den3
        else a w) ^ d w := by
    by_cases h1 : w = e1
    · subst h1
      simp only [↓reduceIte, map_mul, map_pow, div_pow]
      have hd1p : eval z den1 ^ d w ≠ 0 := pow_ne_zero _ hd1
      field_simp [hd1p]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hle_D w)]
    · by_cases h2 : w = e2
      · subst h2
        simp only [h1, ↓reduceIte, map_mul, map_pow, div_pow]
        have hd2p : eval z den2 ^ d w ≠ 0 := pow_ne_zero _ hd2
        field_simp [hd2p]
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hle_D w)]
      · by_cases h3 : w = e3
        · subst h3
          simp only [h1, h2, ↓reduceIte, map_mul, map_pow, div_pow]
          have hd3p : eval z den3 ^ d w ≠ 0 := pow_ne_zero _ hd3
          field_simp [hd3p]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hle_D w)]
        · simp [h1, h2, h3]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finsupp.prod]
  have hfac := homog3_factor d.support e1 e2 e3 h12 h13 h23
    (eval z den1 ^ D) (eval z den2 ^ D) (eval z den3 ^ D)
  have hite (e : σ) (den : MvPolynomial τ K) :
      eval z (if e ∈ d.support then (1 : MvPolynomial τ K) else den ^ D) =
      if e ∈ d.support then 1 else eval z den ^ D := by
    split_ifs <;> simp
  rw [hite e1 den1, hite e2 den2, hite e3 den3]
  have hpow : eval z den1 ^ D * eval z den2 ^ D * eval z den3 ^ D =
      (eval z den1 * eval z den2 * eval z den3) ^ D := by rw [mul_pow, mul_pow]
  rw [hpow] at hfac
  have hD : (∑ v ∈ P.support, monomial v (P.coeff v)).totalDegree = D := by rw [← P.as_sum]
  rw [hD]
  linear_combination (P.coeff d * ∏ w ∈ d.support,
    (if w = e1 then eval z num1 / eval z den1 else if w = e2 then eval z num2 / eval z den2
      else if w = e3 then eval z num3 / eval z den3 else a w) ^ d w) * hfac

end Helpers

section LeafGammaKill

variable {K : Type*} [Field K]

/-- The 5-cube coordinate-collapse map `φS0 : InitialVertex 4 → InitialVertex 4` defining `Σ₀(S₀)`.
It collapses the 4 `W₁`-vertices of `lower 0` to `(0,0,0,0,1)` and the 6 `W₂`-vertices of `lower 0`
to `(0,0,0,1,1)`, while leaving ALL 11 vertices of `upper 0` AND all 4 `privY0 j` FIXED! -/
def φS0 (w : InitialVertex 4) : InitialVertex 4 :=
  if w.1 0 = false ∧ Cube.weight w.1 = 1 then
    ⟨![false, false, false, false, true], by decide⟩
  else if w.1 0 = false ∧ Cube.weight w.1 = 2 then
    ⟨![false, false, false, true, true], by decide⟩
  else w

private theorem φS0_low0_0 (v : NonTop4) (hw : Cube.weight v.1 = 0) :
    φS0 (lowerInitSub 0 v) = ⟨![false, false, false, false, false], by decide⟩ := by
  revert v hw; decide

private theorem φS0_low0_1 (v : NonTop4) (hw : Cube.weight v.1 = 1) :
    φS0 (lowerInitSub 0 v) = ⟨![false, false, false, false, true], by decide⟩ := by
  revert v hw; decide

private theorem φS0_low0_2 (v : NonTop4) (hw : Cube.weight v.1 = 2) :
    φS0 (lowerInitSub 0 v) = ⟨![false, false, false, true, true], by decide⟩ := by
  revert v hw; decide

private theorem φS0_low0_3 (v : NonTop4) (hw : Cube.weight v.1 = 3) :
    φS0 (lowerInitSub 0 v) = lowerInitSub 0 ⟨lagW3 (lagW3Idx v.1), lagW3_ne_top4V _⟩ := by
  revert v hw; decide

private theorem φS0_low0 (a : InitialData 4 K) :
    ∃ y : Fin 3 ⊕ Fin 4 → K, ∀ v : NonTop4, lower4 (a ∘ φS0) 0 v.1 = y (collapseS0 v) := by
  let x₀ : K := a ⟨![false, false, false, false, false], by decide⟩
  let x₁ : K := a ⟨![false, false, false, false, true], by decide⟩
  let x₂ : K := a ⟨![false, false, false, true, true], by decide⟩
  refine ⟨fun s ↦ match s with
    | Sum.inl 0 => x₀
    | Sum.inl 1 => x₁
    | Sum.inl 2 => x₂
    | Sum.inr m => a (lowerInitSub 0 ⟨lagW3 m, lagW3_ne_top4V m⟩), fun v ↦ ?_⟩
  have hlt := lower4_of_ne_top 0 v.2
  simp only [lower4, ext0, hlt, dite_true, Function.comp_apply, collapseS0]
  have hw_le : Cube.weight v.1 ≤ 3 := by
    have := Cube.CountingCompletion.weight_le v.1
    have h4 : Cube.weight v.1 ≠ 4 := fun h ↦ v.2 ((weight_eq_four_iff v.1).mp h)
    omega
  change a (φS0 (lowerInitSub 0 v)) = _
  rcases (by omega : Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2 ∨ Cube.weight v.1 = 3) with
    h0 | h1 | h2 | h3
  · rw [φS0_low0_0 v h0]; simp [h0, x₀]
  · rw [φS0_low0_1 v h1]; simp [h1, x₁]
  · rw [φS0_low0_2 v h2]; simp [h2, x₂]
  · rw [φS0_low0_3 v h3]; simp [h3]

private theorem φS0_fixes_upper0 (v : NonTop4) (hv : Cube.weight (Fin.insertNth 0 true v.1) < 4) :
    φS0 ⟨Fin.insertNth 0 true v.1, hv⟩ = ⟨Fin.insertNth 0 true v.1, hv⟩ := by
  dsimp only [φS0]; simp

private theorem φS0_fixes_edgeY5 {a b : Fin 5} (hab : a ≠ b) :
    φS0 (edgeY5 a b hab) = edgeY5 a b hab := by
  revert a b hab; decide

private theorem φS0_eq_edgeY5_iff {a b : Fin 5} (hab : a ≠ b) (w : InitialVertex 4) :
    φS0 w = edgeY5 a b hab ↔ w = edgeY5 a b hab := by
  revert a b hab w; decide

private theorem φS0_lower_eq_iff_collapseS1 {j : Fin 5} (hj : j ≠ 0) (u v : NonTop4) :
    φS0 (lowerInitSub j u) = φS0 (lowerInitSub j v) ↔ collapseS1 u = collapseS1 v := by
  revert j hj u v; decide

private theorem φS0_upper_eq_iff_collapseSW1Block0 {i : Fin 5} (hi : i ≠ 0)
    (u v : NonTop4) (hu : Cube.weight (Fin.insertNth i true u.1) < 4)
    (hv : Cube.weight (Fin.insertNth i true v.1) < 4) :
    φS0 ⟨Fin.insertNth i true u.1, hu⟩ = φS0 ⟨Fin.insertNth i true v.1, hv⟩ ↔
      collapseSW1Block0 u = collapseSW1Block0 v := by
  revert i hi u v hu hv; decide

/-- Helper: if `F : MvPolynomial NonTop4 K` does NOT vanish identically on `S₁`, then for every
`j ≠ 0`, `rename φS0 (rename (lowerInitSub j) F) ≠ 0`! -/
theorem rename_φS0_lower_ne_zero_of_S1_ne_zero {F : MvPolynomial NonTop4 K}
    (hF : ∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v)) F ≠ 0)
    {j : Fin 5} (hj : j ≠ 0) :
    rename φS0 (rename (lowerInitSub j) F) ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := hF
  intro h0
  let a : InitialData 4 K := fun w ↦
    if hmem : ∃ v : NonTop4, φS0 (lowerInitSub j v) = w then y (collapseS1 hmem.choose) else 0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_rename, eval_rename] at hev
  apply hy
  rw [← hev]
  refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
  have hex : ∃ u : NonTop4, φS0 (lowerInitSub j u) = φS0 (lowerInitSub j v) := ⟨v, rfl⟩
  change y (collapseS1 v) =
    if hmem : ∃ u : NonTop4, φS0 (lowerInitSub j u) = φS0 (lowerInitSub j v)
    then y (collapseS1 hmem.choose) else 0
  simp only [hex, ↓reduceDIte]
  have hcol : collapseS1 hex.choose = collapseS1 v :=
    (φS0_lower_eq_iff_collapseS1 hj hex.choose v).mp hex.choose_spec
  rw [hcol]

/-- **Unconditional Death of Leaf `(γ)` on `Σ₀(S₀)` (`not_upper0_zero_of_S1_nonvanish`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K`, if `W₀(P)` does NOT vanish
identically on `S₁`, then `(upperA4 (polyFn P) 0, upperB4 (polyFn P) 0)` CANNOT both vanish
identically on `Σ₀(S₀)`! -/
theorem not_upper0_zero_of_S1_nonvanish [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hW0 : ∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0) :
    rename φS0 (upperA4 (polyFn P) 0) ≠ 0 ∨ rename φS0 (upperB4 (polyFn P) 0) ≠ 0 := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hAup0, _⟩ := hboth
  let G : MvPolynomial (InitialVertex 4) K :=
    ∏ j ∈ Finset.univ.erase (0 : Fin 5),
      rename φS0 (rename (lowerInitSub j) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩))
  have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    rename_φS0_lower_ne_zero_of_S1_ne_zero hW0 (Finset.ne_of_mem_erase hj)
  have hA0 : topASub P = 0 := by
    have hvan_a (a : InitialData 4 K) (haG : eval a G ≠ 0) :
        ∀ z : Fin 4 → K,
          eval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
            else if hw : Cube.weight (Fin.insertNth 0 true v.1) < 4 then a ⟨_, hw⟩ else 0)
            (topASub P) = 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff] at haG
      have hWj (j : Fin 5) (hj : j ≠ 0) :
          eval (fun v : NonTop4 ↦ lower4 (a ∘ φS0) j v.1)
            (wronskianSub P ⟨lagW3 (dIdx j 0), lagW3_ne_top4V _⟩) ≠ 0 := by
        have h0 := haG j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        rw [eval_rename, eval_rename] at h0
        rw [dIdx_zero_eq_zero j hj]
        have heq : eval (fun v : NonTop4 ↦ lower4 (a ∘ φS0) j v.1)
            (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) =
            eval ((a ∘ φS0) ∘ lowerInitSub j) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) := by
          refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
          have hlt := lower4_of_ne_top j v.2
          simp [lower4, ext0, hlt, lowerInitSub, lowerInit]
        rw [heq]; exact h0
      have hbad (m : Fin 4) : ∃ bad : K, ∀ z : K, z ≠ bad → ∃ t : K,
          eval (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) t)
            (lowerA4 (polyFn P) ((0 : Fin 5).succAbove m)) ≠ 0 ∧
          -eval (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) t)
            (lowerB4 (polyFn P) ((0 : Fin 5).succAbove m)) /
          eval (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) t)
            (lowerA4 (polyFn P) ((0 : Fin 5).succAbove m)) = z :=
        exists_update_edgeY5_ratio h.multiAffine (Fin.succAbove_ne 0 m) (a ∘ φS0)
          (hWj _ (Fin.succAbove_ne 0 m))
      choose bad hbad_spec using hbad
      refine eval_eq_zero_of_avoid_four (topASub P)
        (fun v : NonTop4 ↦ if hw : Cube.weight (Fin.insertNth 0 true v.1) < 4 then a ⟨_, hw⟩ else 0)
        bad fun z hz ↦ ?_
      choose t htA htr using fun m : Fin 4 ↦ hbad_spec m (z m) (hz m)
      let a' : InitialData 4 K := fun w ↦
        if w = edgeY5 1 0 (by decide) then t 0
        else if w = edgeY5 2 0 (by decide) then t 1
        else if w = edgeY5 3 0 (by decide) then t 2
        else if w = edgeY5 4 0 (by decide) then t 3
        else a w
      have ha'_φ : a' ∘ φS0 = fun w ↦
          if w = edgeY5 1 0 (by decide) then t 0
          else if w = edgeY5 2 0 (by decide) then t 1
          else if w = edgeY5 3 0 (by decide) then t 2
          else if w = edgeY5 4 0 (by decide) then t 3
          else (a ∘ φS0) w := by
        funext w
        simp only [Function.comp_apply, a', φS0_eq_edgeY5_iff]
      have hne_01 : (edgeY5 1 0 (by decide) : InitialVertex 4) ≠ edgeY5 2 0 (by decide) := by decide
      have hne_02 : (edgeY5 1 0 (by decide) : InitialVertex 4) ≠ edgeY5 3 0 (by decide) := by decide
      have hne_03 : (edgeY5 1 0 (by decide) : InitialVertex 4) ≠ edgeY5 4 0 (by decide) := by decide
      have hne_12 : (edgeY5 2 0 (by decide) : InitialVertex 4) ≠ edgeY5 3 0 (by decide) := by decide
      have hne_13 : (edgeY5 2 0 (by decide) : InitialVertex 4) ≠ edgeY5 4 0 (by decide) := by decide
      have hne_23 : (edgeY5 3 0 (by decide) : InitialVertex 4) ≠ edgeY5 4 0 (by decide) := by decide
      have hlow_eq (m : Fin 4) :
          eval (a' ∘ φS0) (lowerA4 (polyFn P) ((0 : Fin 5).succAbove m)) =
            eval (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) (t m))
              (lowerA4 (polyFn P) ((0 : Fin 5).succAbove m)) ∧
          eval (a' ∘ φS0) (lowerB4 (polyFn P) ((0 : Fin 5).succAbove m)) =
            eval (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) (t m))
              (lowerB4 (polyFn P) ((0 : Fin 5).succAbove m)) := by
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub]
        have hfn : (fun v : NonTop4 ↦ lower4 (a' ∘ φS0) ((0 : Fin 5).succAbove m) v.1) =
            fun v : NonTop4 ↦ lower4 (update (a ∘ φS0) (edgeY5 ((0 : Fin 5).succAbove m) 0 (Fin.succAbove_ne 0 m)) (t m))
              ((0 : Fin 5).succAbove m) v.1 := by
          funext v
          have hlt := lower4_of_ne_top ((0 : Fin 5).succAbove m) v.2
          simp only [lower4, ext0, hlt, dite_true, ha'_φ]
          fin_cases m
          · change (if lowerInitSub 1 v = edgeY5 1 0 (by decide) then t 0
              else if lowerInitSub 1 v = edgeY5 2 0 (by decide) then t 1
              else if lowerInitSub 1 v = edgeY5 3 0 (by decide) then t 2
              else if lowerInitSub 1 v = edgeY5 4 0 (by decide) then t 3
              else (a ∘ φS0) (lowerInitSub 1 v)) = update (a ∘ φS0) (edgeY5 1 0 (by decide)) (t 0) (lowerInitSub 1 v)
            by_cases hv : lowerInitSub 1 v = edgeY5 1 0 (by decide)
            · rw [hv, update_self]; simp only [↓reduceIte]
            · rw [update_of_ne hv]
              have h2 := edgeY5_not_in_lower (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide) v
              have h3 := edgeY5_not_in_lower (a := 3) (b := 0) (c := 1) (by decide) (by decide) (by decide) v
              have h4 := edgeY5_not_in_lower (a := 4) (b := 0) (c := 1) (by decide) (by decide) (by decide) v
              simp only [hv, h2, h3, h4, ↓reduceIte]
          · change (if lowerInitSub 2 v = edgeY5 1 0 (by decide) then t 0
              else if lowerInitSub 2 v = edgeY5 2 0 (by decide) then t 1
              else if lowerInitSub 2 v = edgeY5 3 0 (by decide) then t 2
              else if lowerInitSub 2 v = edgeY5 4 0 (by decide) then t 3
              else (a ∘ φS0) (lowerInitSub 2 v)) = update (a ∘ φS0) (edgeY5 2 0 (by decide)) (t 1) (lowerInitSub 2 v)
            by_cases hv : lowerInitSub 2 v = edgeY5 2 0 (by decide)
            · rw [hv, update_self]; simp only [hne_01.symm, ↓reduceIte]
            · rw [update_of_ne hv]
              have h1 := edgeY5_not_in_lower (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide) v
              have h3 := edgeY5_not_in_lower (a := 3) (b := 0) (c := 2) (by decide) (by decide) (by decide) v
              have h4 := edgeY5_not_in_lower (a := 4) (b := 0) (c := 2) (by decide) (by decide) (by decide) v
              simp only [hv, h1, h3, h4, ↓reduceIte]
          · change (if lowerInitSub 3 v = edgeY5 1 0 (by decide) then t 0
              else if lowerInitSub 3 v = edgeY5 2 0 (by decide) then t 1
              else if lowerInitSub 3 v = edgeY5 3 0 (by decide) then t 2
              else if lowerInitSub 3 v = edgeY5 4 0 (by decide) then t 3
              else (a ∘ φS0) (lowerInitSub 3 v)) = update (a ∘ φS0) (edgeY5 3 0 (by decide)) (t 2) (lowerInitSub 3 v)
            by_cases hv : lowerInitSub 3 v = edgeY5 3 0 (by decide)
            · rw [hv, update_self]; simp only [hne_02.symm, hne_12.symm, ↓reduceIte]
            · rw [update_of_ne hv]
              have h1 := edgeY5_not_in_lower (a := 1) (b := 0) (c := 3) (by decide) (by decide) (by decide) v
              have h2 := edgeY5_not_in_lower (a := 2) (b := 0) (c := 3) (by decide) (by decide) (by decide) v
              have h4 := edgeY5_not_in_lower (a := 4) (b := 0) (c := 3) (by decide) (by decide) (by decide) v
              simp only [hv, h1, h2, h4, ↓reduceIte]
          · change (if lowerInitSub 4 v = edgeY5 1 0 (by decide) then t 0
              else if lowerInitSub 4 v = edgeY5 2 0 (by decide) then t 1
              else if lowerInitSub 4 v = edgeY5 3 0 (by decide) then t 2
              else if lowerInitSub 4 v = edgeY5 4 0 (by decide) then t 3
              else (a ∘ φS0) (lowerInitSub 4 v)) = update (a ∘ φS0) (edgeY5 4 0 (by decide)) (t 3) (lowerInitSub 4 v)
            by_cases hv : lowerInitSub 4 v = edgeY5 4 0 (by decide)
            · rw [hv, update_self]; simp only [hne_03.symm, hne_13.symm, hne_23.symm, ↓reduceIte]
            · rw [update_of_ne hv]
              have h1 := edgeY5_not_in_lower (a := 1) (b := 0) (c := 4) (by decide) (by decide) (by decide) v
              have h2 := edgeY5_not_in_lower (a := 2) (b := 0) (c := 4) (by decide) (by decide) (by decide) v
              have h3 := edgeY5_not_in_lower (a := 3) (b := 0) (c := 4) (by decide) (by decide) (by decide) v
              simp only [hv, h1, h2, h3, ↓reduceIte]
        rw [hfn]; exact ⟨rfl, rfl⟩
      have hlowA' : ∀ j : Fin 5, j ≠ 0 → eval (a' ∘ φS0) (lowerA4 (polyFn P) j) ≠ 0 := by
        intro j hj
        have hj_eq : j = (0 : Fin 5).succAbove (dIdx 0 j) := (succAbove_dIdx hj).symm
        rw [hj_eq, (hlow_eq (dIdx 0 j)).1]
        exact htA (dIdx 0 j)
      have hup0 : eval (a' ∘ φS0) (upperA4 (polyFn P) 0) = 0 := by
        have := congrArg (MvPolynomial.eval a') hAup0
        simpa [eval_rename] using this
      rw [eval_upperA4_of_lowerA4_ne_zero h.multiAffine (a' ∘ φS0) 0 hlowA'] at hup0
      have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ φS0) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlowA' j (Finset.ne_of_mem_erase hj)
      have htop0 := (mul_eq_zero.mp hup0).resolve_left hprod_ne
      rw [← htop0]
      refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun v ↦ ?_)
      by_cases hw3 : Cube.weight v.1 = 3
      · obtain ⟨m, hm⟩ := (weight_eq_three_iff v.1).mp hw3
        have hnotlt : ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 := by
          rw [hm, Cube.CountingCompletion.weight_insertNth, weight_lagW3]; decide
        have hmc : missCoord (Fin.insertNth 0 true v.1) = (0 : Fin 5).succAbove m := by
          rw [hm]; exact missCoord_insertNth_true_lagW3 0 m
        have hidx : lagW3Idx v.1 = m := by rw [hm]; exact lagW3Idx_lagW3 m
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw3 h), dite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
          hmc, hidx, (hlow_eq m).1, (hlow_eq m).2, htr m]
      · have hv2 : Cube.weight v.1 ≤ 2 := by
          have := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hlt : Cube.weight (Fin.insertNth 0 true v.1) < 4 := by
          have hwi := Cube.CountingCompletion.weight_insertNth (0 : Fin 5) true v.1
          simp only [↓reduceIte] at hwi; omega
        simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte]
        change a ⟨Fin.insertNth 0 true v.1, hlt⟩ = (a' ∘ φS0) ⟨Fin.insertNth 0 true v.1, hlt⟩
        rw [ha'_φ]
        have hne_e (k : Fin 5) (hk : k ≠ 0) :
            (⟨Fin.insertNth 0 true v.1, hlt⟩ : InitialVertex 4) ≠ edgeY5 k 0 hk :=
          edgeY5_not_in_upper_right hk hv2
        simp only [hne_e 1 (by decide), hne_e 2 (by decide), hne_e 3 (by decide), hne_e 4 (by decide),
          ↓reduceIte, Function.comp_apply, φS0_fixes_upper0 v hlt]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
    let z : Fin 4 → K := fun m ↦ f ⟨lagW3 m, lagW3_ne_top4V m⟩
    let F_z : MvPolynomial (InitialVertex 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 3 then C (z (lagW3Idx v.1))
        else if hw : Cube.weight (Fin.insertNth 0 true v.1) < 4 then X ⟨_, hw⟩ else 0) (topASub P)
    have hFz0 : F_z = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ ?_
      dsimp only [F_z]; rw [eval_aeval_eq]
      trans (eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth 0 true v.1) < 4 then a ⟨_, hw⟩ else 0) (topASub P))
      · refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun v ↦ ?_)
        split_ifs <;> simp
      · exact hvan_a a haG z
    let a_f : InitialData 4 K := fun w ↦
      if hmem : ∃ v : NonTop4, Fin.insertNth 0 true v.1 = w.1 then f hmem.choose else 0
    have hev := congrArg (MvPolynomial.eval a_f) hFz0
    rw [map_zero] at hev
    dsimp only [F_z] at hev
    rw [eval_aeval_eq] at hev
    trans (eval (fun v : NonTop4 ↦
      eval a_f (if Cube.weight v.1 = 3 then C (z (lagW3Idx v.1))
        else if hw : Cube.weight (Fin.insertNth 0 true v.1) < 4 then X ⟨_, hw⟩ else 0)) (topASub P))
    · refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun v ↦ ?_)
      by_cases hw3 : Cube.weight v.1 = 3
      · obtain ⟨m, hm⟩ := (weight_eq_three_iff v.1).mp hw3
        have hidx : lagW3Idx v.1 = m := by rw [hm]; exact lagW3Idx_lagW3 m
        have hv_eq : v = ⟨lagW3 m, lagW3_ne_top4V m⟩ := Subtype.ext hm
        simp only [hw3, ↓reduceIte, eval_C, hidx]
        dsimp only [z]; rw [← hv_eq]
      · have hlt : Cube.weight (Fin.insertNth 0 true v.1) < 4 := by
          have hle : Cube.weight v.1 ≤ 2 := by
            have := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hwi := Cube.CountingCompletion.weight_insertNth (0 : Fin 5) true v.1
          simp only [↓reduceIte] at hwi; omega
        simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_X, a_f]
        have hex : ∃ u : NonTop4, Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1 =
            Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1 := ⟨v, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heq : hex.choose = v := Subtype.ext (insertNth_inj 0 true hex.choose_spec)
        rw [heq]
    · exact hev
  exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1 hA0

/-- Helper: if `topASub P` vanishes identically on `S₁`, then `W₀(P)` vanishes identically on `S₁`! -/
private theorem wronskian0_S1_zero_of_topA_S1_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hA0_S1 : ∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v)) (topASub P) = 0) :
    ∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
  intro y
  rw [wronskianSub, map_sub, map_mul, map_mul, hA0_S1 y, zero_mul, sub_zero]
  have hne_col : ∀ v : NonTop4, v ≠ ⟨lagW3 0, lagW3_ne_top4V 0⟩ → collapseS1 v ≠ lagW3 0 := by
    decide
  have h0_eq : update (fun v : NonTop4 ↦ y (collapseS1 v)) ⟨lagW3 0, lagW3_ne_top4V 0⟩ 0 =
      fun v : NonTop4 ↦ (update y (lagW3 0) 0) (collapseS1 v) := by
    funext v
    by_cases hv : v = ⟨lagW3 0, lagW3_ne_top4V 0⟩
    · subst hv; simp [collapseS1, weight_lagW3]
    · rw [update_of_ne hv, update_of_ne (hne_col v hv)]
  have h1_eq : update (fun v : NonTop4 ↦ y (collapseS1 v)) ⟨lagW3 0, lagW3_ne_top4V 0⟩ 1 =
      fun v : NonTop4 ↦ (update y (lagW3 0) 1) (collapseS1 v) := by
    funext v
    by_cases hv : v = ⟨lagW3 0, lagW3_ne_top4V 0⟩
    · subst hv; simp [collapseS1, weight_lagW3]
    · rw [update_of_ne hv, update_of_ne (hne_col v hv)]
  have hlin := eval_update_of_degreeOf_le_one
    (degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) ⟨lagW3 0, lagW3_ne_top4V 0⟩)
    (fun v : NonTop4 ↦ y (collapseS1 v)) 1
  rw [h0_eq, h1_eq] at hlin
  change eval (fun v : NonTop4 ↦ (update y (lagW3 0) 1) (collapseS1 v)) (topASub P) =
      1 * eval (fun v : NonTop4 ↦ y (collapseS1 v)) (pderiv ⟨lagW3 0, lagW3_ne_top4V 0⟩ (topASub P)) +
      eval (fun v : NonTop4 ↦ (update y (lagW3 0) 0) (collapseS1 v)) (topASub P) at hlin
  rw [hA0_S1, hA0_S1] at hlin
  have hd0 : eval (fun v : NonTop4 ↦ y (collapseS1 v)) (pderiv ⟨lagW3 0, lagW3_ne_top4V 0⟩ (topASub P)) = 0 := by
    linear_combination -hlin
  rw [hd0, zero_mul]

/-- Helper: `wronskianSub P w0` does not use variable `w0`. -/
private theorem notMem_vars_wronskianSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w0 : NonTop4) :
    w0 ∉ (wronskianSub P w0).vars := by
  have hA1 : (topASub P).degreeOf w0 ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) w0
  have hB1 : (topBSub P).degreeOf w0 ≤ 1 := degreeOf_restrictNonTop_le hMA w0
  have hW_eq : wronskianSub P w0 =
      pderiv w0 (topASub P) * evalZeroVar w0 (topBSub P) -
      evalZeroVar w0 (topASub P) * pderiv w0 (topBSub P) := by
    rw [wronskianSub]
    have hA_eq := eq_X_mul_pderiv_add_evalZeroVar hA1
    have hB_eq := eq_X_mul_pderiv_add_evalZeroVar hB1
    conv_lhs =>
      arg 1; arg 2; rw [hB_eq]
    conv_lhs =>
      arg 2; arg 1; rw [hA_eq]
    ring
  rw [hW_eq]
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA1 ha
    · exact notMem_vars_evalZeroVar w0 _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact notMem_vars_evalZeroVar w0 _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB1 hb

private theorem collapseS1_eq_comp_collapseSW1Block0 {K : Type*} (y : Vertex 4 → K) :
    (fun v : NonTop4 ↦ y (collapseS1 v)) =
      fun v : NonTop4 ↦
        (fun u : Vertex 4 ↦
          if Cube.weight u = 2 ∧ u 0 = false then y ![false, false, true, true] else y u)
          (collapseSW1Block0 v) := by
  have h : ∀ u : NonTop4,
      (if Cube.weight (collapseSW1Block0 u) = 2 ∧ (collapseSW1Block0 u) 0 = false
        then ![false, false, true, true] else collapseSW1Block0 u) = collapseS1 u := by
    decide
  funext v
  have hv := h v
  by_cases hc : Cube.weight (collapseSW1Block0 v) = 2 ∧ (collapseSW1Block0 v) 0 = false
  · simp only [hc, and_self, ↓reduceIte] at hv ⊢; rw [hv]
  · simp only [hc, ↓reduceIte] at hv ⊢; rw [hv]

set_option maxHeartbeats 400000 in
/-- **Sharp Leaf `(γ)` Elimination (`wronskian_S1_dir1_dir3_of_dir0_ne_zero`):**
For EVERY `AllDegCandidate P` in Stratum 5c (`topA P ≡ 0 ∧ topB P ≡ 0`), if `W₀(P)` is
nonzero on `S₁`, then BOTH `W₁(P)` AND `W₃(P)` vanish identically on `S₁`! -/
theorem wronskian_S1_dir1_dir3_of_dir0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0)
    (hB : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0)
    (hW0 : ∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0) :
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩) = 0) ∧
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 3, lagW3_ne_top4V 3⟩) = 0) := by
  classical
  have hup0_ne := not_upper0_zero_of_S1_nonvanish h hW0
  have hkill (i : Fin 5) (hi0 : i ≠ 0) (m : Fin 4)
      (hdidx_j : ∀ j : Fin 5, j ≠ 0 → j ≠ i → dIdx j i = m)
      (hWm : ∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
        (wronskianSub P ⟨lagW3 m, lagW3_ne_top4V m⟩) ≠ 0) : False := by
    let up0Poly : MvPolynomial (InitialVertex 4) K :=
      if rename φS0 (upperA4 (polyFn P) 0) ≠ 0 then rename φS0 (upperA4 (polyFn P) 0)
      else rename φS0 (upperB4 (polyFn P) 0)
    have hup0_poly_ne : up0Poly ≠ 0 := by
      dsimp only [up0Poly]; split_ifs with h1
      · exact h1
      · exact hup0_ne.resolve_left h1
    let S3 : Finset (Fin 5) := (Finset.univ.erase i).erase 0
    have hA_S1_ne : ∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v)) (topASub P) ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨y, hy⟩ := hW0
      exact hy (wronskian0_S1_zero_of_topA_S1_zero h.multiAffine h0 y)
    let G' : MvPolynomial (InitialVertex 4) K :=
      up0Poly *
      (∏ j ∈ S3, rename φS0 (rename (lowerInitSub j) (wronskianSub P ⟨lagW3 m, lagW3_ne_top4V m⟩))) *
      (∏ j ∈ S3, rename φS0 (lowerA4 (polyFn P) j))
    have hG'_ne : G' ≠ 0 := mul_ne_zero (mul_ne_zero hup0_poly_ne
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦
        rename_φS0_lower_ne_zero_of_S1_ne_zero hWm (Finset.ne_of_mem_erase hj)))
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        rw [lowerA4_eq_rename_topASub h.multiAffine j]
        exact rename_φS0_lower_ne_zero_of_S1_ne_zero hA_S1_ne (Finset.ne_of_mem_erase hj))
    have hj_mem (k : Fin 4) (hk : k ≠ 0) : i.succAbove k ∈ S3 := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩⟩
      intro h0
      have : dIdx i 0 = k := by
        have := congrArg (dIdx i) h0; rw [dIdx_succAbove_eq] at this; exact this.symm
      exact hk (this.symm.trans (dIdx_zero_eq_zero i hi0))
    have hvan_a (a : InitialData 4 K) (haG' : eval a G' ≠ 0) :
        ∀ z : Fin 4 → K, z 0 = 0 →
          eval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
            else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a ∘ φS0) ⟨_, hw⟩ else 0)
            (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
      have haG : eval a (up0Poly * ∏ j ∈ S3, rename φS0 (rename (lowerInitSub j) (wronskianSub P ⟨lagW3 m, lagW3_ne_top4V m⟩))) ≠ 0 :=
        left_ne_zero_of_mul (by rwa [map_mul] at haG')
      have haL : eval a (∏ j ∈ S3, rename φS0 (lowerA4 (polyFn P) j)) ≠ 0 :=
        right_ne_zero_of_mul (by rwa [map_mul] at haG')
      have haUp0 : eval a up0Poly ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at haG)
      have haW : eval a (∏ j ∈ S3, rename φS0 (rename (lowerInitSub j) (wronskianSub P ⟨lagW3 m, lagW3_ne_top4V m⟩))) ≠ 0 :=
        right_ne_zero_of_mul (by rwa [map_mul] at haG)
      rw [map_prod, Finset.prod_ne_zero_iff] at haL haW
      let f_j (k : Fin 4) : NonTop4 → K := fun v ↦ lower4 (a ∘ φS0) (i.succAbove k) v.1
      let wm : NonTop4 := ⟨lagW3 m, lagW3_ne_top4V m⟩
      let a₁ (k : Fin 4) : K := eval (f_j k) (pderiv wm (topASub P))
      let a₀ (k : Fin 4) : K := eval (update (f_j k) wm 0) (topASub P)
      let b₁ (k : Fin 4) : K := eval (f_j k) (pderiv wm (topBSub P))
      let b₀ (k : Fin 4) : K := eval (update (f_j k) wm 0) (topBSub P)
      have hA1 : (topASub P).degreeOf wm ≤ 1 :=
        degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) wm
      have hB1 : (topBSub P).degreeOf wm ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine wm
      have hdet (k : Fin 4) (hk : k ≠ 0) : a₁ k * b₀ k - a₀ k * b₁ k ≠ 0 := by
        have hAf := eval_update_of_degreeOf_le_one hA1 (f_j k) (f_j k wm)
        have hBf := eval_update_of_degreeOf_le_one hB1 (f_j k) (f_j k wm)
        rw [update_eq_self] at hAf hBf
        have hWeq : eval (f_j k) (wronskianSub P wm) = a₁ k * b₀ k - a₀ k * b₁ k := by
          rw [wronskianSub, map_sub, map_mul, map_mul, hAf, hBf]
          ring
        rw [← hWeq]
        have h0 := haW (i.succAbove k) (hj_mem k hk)
        rw [eval_rename, eval_rename] at h0
        have heq : eval (f_j k) (wronskianSub P wm) = eval ((a ∘ φS0) ∘ lowerInitSub (i.succAbove k)) (wronskianSub P wm) := by
          refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
          have hlt := lower4_of_ne_top (i.succAbove k) v.2
          simp [f_j, lower4, ext0, hlt, lowerInitSub, lowerInit]
        rw [heq]; exact h0
      let W_poly : MvPolynomial (Fin 4) K :=
        aeval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then
            if lagW3Idx v.1 = 0 then 0 else X (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then C ((a ∘ φS0) ⟨_, hw⟩) else 0)
          (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩)
      let denP (k : Fin 4) : MvPolynomial (Fin 4) K := C (a₁ k) * X k + C (b₁ k)
      let numP (k : Fin 4) : MvPolynomial (Fin 4) K := -(C (a₀ k) * X k + C (b₀ k))
      let e1 : InitialVertex 4 := edgeY5 (i.succAbove 1) i (Fin.succAbove_ne i 1)
      let e2 : InitialVertex 4 := edgeY5 (i.succAbove 2) i (Fin.succAbove_ne i 2)
      let e3 : InitialVertex 4 := edgeY5 (i.succAbove 3) i (Fin.succAbove_ne i 3)
      have he12 : e1 ≠ e2 := edgeY5_succAbove_ne i 1 2 (by decide)
      have he13 : e1 ≠ e3 := edgeY5_succAbove_ne i 1 3 (by decide)
      have he23 : e2 ≠ e3 := edgeY5_succAbove_ne i 2 3 (by decide)
      let Q_up0 : MvPolynomial (Fin 4) K :=
        homog3Poly up0Poly e1 e2 e3 a (numP 1) (denP 1) (numP 2) (denP 2) (numP 3) (denP 3)
      let z_a : Fin 4 → K := fun k ↦
        if k = 0 then 0
        else -eval (a ∘ φS0) (lowerB4 (polyFn P) (i.succAbove k)) /
              eval (a ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k))
      have hz_a_den (k : Fin 4) (hk : k ≠ 0) :
          eval z_a (denP k) ≠ 0 ∧
          eval z_a (numP k) / eval z_a (denP k) = a (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) := by
        have hAk : eval (a ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) ≠ 0 := by
          have := haL (i.succAbove k) (hj_mem k hk); simpa [eval_rename] using this
        have hAf := eval_update_of_degreeOf_le_one hA1 (f_j k) (f_j k wm)
        have hBf := eval_update_of_degreeOf_le_one hB1 (f_j k) (f_j k wm)
        rw [update_eq_self] at hAf hBf
        have hA_eq : eval (a ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) = a₁ k * f_j k wm + a₀ k := by
          rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename_lowerInitSub]
          change eval (f_j k) (topASub P) = _; rw [hAf]; ring
        have hB_eq : eval (a ∘ φS0) (lowerB4 (polyFn P) (i.succAbove k)) = b₁ k * f_j k wm + b₀ k := by
          rw [lowerB4_eq_rename_topBSub h.multiAffine, eval_rename_lowerInitSub]
          change eval (f_j k) (topBSub P) = _; rw [hBf]; ring
        have hfwm : f_j k wm = a (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) := by
          have hlt := lower4_of_ne_top (i.succAbove k) wm.2
          simp only [f_j, lower4, ext0, hlt, dite_true, Function.comp_apply]
          have h1 : (⟨Fin.insertNth (i.succAbove k) false wm.1, hlt⟩ : InitialVertex 4) =
              edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k) := by
            rw [edgeY5_eq_lowerInit (i.succAbove k) i (Fin.succAbove_ne i k)]
            have hm_eq : dIdx (i.succAbove k) i = m :=
              hdidx_j (i.succAbove k) (Finset.ne_of_mem_erase (hj_mem k hk)) (Fin.succAbove_ne i k)
            simp [wm, hm_eq, lowerInitSub, lowerInit]
          rw [h1, φS0_fixes_edgeY5]
        rw [hA_eq] at hAk
        have hden_val : eval z_a (denP k) = -(a₁ k * b₀ k - a₀ k * b₁ k) / (a₁ k * f_j k wm + a₀ k) := by
          simp only [denP, map_add, map_mul, eval_C, eval_X, z_a, hk, ↓reduceIte, hA_eq, hB_eq]
          field_simp [hAk]; ring
        have hnum_val : eval z_a (numP k) = -(a₁ k * b₀ k - a₀ k * b₁ k) * f_j k wm / (a₁ k * f_j k wm + a₀ k) := by
          simp only [numP, map_neg, map_add, map_mul, eval_C, eval_X, z_a, hk, ↓reduceIte, hA_eq, hB_eq]
          rw [eq_div_iff hAk]
          have h1 : a₀ k * (-(b₁ k * f_j k wm + b₀ k) / (a₁ k * f_j k wm + a₀ k)) * (a₁ k * f_j k wm + a₀ k) =
              a₀ k * -(b₁ k * f_j k wm + b₀ k) := by
            rw [mul_assoc, div_mul_cancel₀ _ hAk]
          linear_combination -h1
        have hdne : eval z_a (denP k) ≠ 0 := by
          rw [hden_val]; exact div_ne_zero (neg_ne_zero.mpr (hdet k hk)) hAk
        refine ⟨hdne, ?_⟩
        rw [hnum_val, hden_val, ← hfwm]
        have hd := hdet k hk
        field_simp [hd, hAk]
      have hQden_ne : Q_up0 * denP 1 * denP 2 * denP 3 ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval z_a) h0
        rw [map_zero, map_mul, map_mul, map_mul,
          eval_homog3Poly up0Poly e1 e2 e3 he12 he13 he23 a _ _ _ _ _ _ z_a
            (hz_a_den 1 (by decide)).1 (hz_a_den 2 (by decide)).1 (hz_a_den 3 (by decide)).1] at hev
        have ha_eq : (fun w : InitialVertex 4 ↦
            if w = e1 then eval z_a (numP 1) / eval z_a (denP 1)
            else if w = e2 then eval z_a (numP 2) / eval z_a (denP 2)
            else if w = e3 then eval z_a (numP 3) / eval z_a (denP 3)
            else a w) = a := by
          funext w
          by_cases h1 : w = e1
          · subst h1; simp [e1, (hz_a_den 1 (by decide)).2]
          · by_cases h2 : w = e2
            · subst h2; simp [h1, e2, (hz_a_den 2 (by decide)).2]
            · by_cases h3 : w = e3
              · subst h3; simp [h1, h2, e3, (hz_a_den 3 (by decide)).2]
              · simp [h1, h2, h3]
        rw [ha_eq] at hev
        have hne_prod : ((eval z_a (denP 1) * eval z_a (denP 2) * eval z_a (denP 3)) ^ up0Poly.totalDegree * eval a up0Poly) *
            eval z_a (denP 1) * eval z_a (denP 2) * eval z_a (denP 3) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hz_a_den 1 (by decide)).1 (hz_a_den 2 (by decide)).1)
              (hz_a_den 3 (by decide)).1)) haUp0)
            (hz_a_den 1 (by decide)).1) (hz_a_den 2 (by decide)).1) (hz_a_den 3 (by decide)).1
        exact hne_prod hev
      have hWpoly0 : W_poly = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQden_ne fun z hz ↦ ?_
        rw [map_mul, map_mul, map_mul] at hz
        have hd3 : eval z (denP 3) ≠ 0 := right_ne_zero_of_mul hz
        have hd2 : eval z (denP 2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
        have hd1 : eval z (denP 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
        have hQz : eval z Q_up0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
        let t1 := eval z (numP 1) / eval z (denP 1)
        let t2 := eval z (numP 2) / eval z (denP 2)
        let t3 := eval z (numP 3) / eval z (denP 3)
        let a_t : InitialData 4 K := fun w ↦
          if w = e1 then t1 else if w = e2 then t2 else if w = e3 then t3 else a w
        have hup0_t : eval a_t up0Poly ≠ 0 := by
          have hq := eval_homog3Poly up0Poly e1 e2 e3 he12 he13 he23 a
            (numP 1) (denP 1) (numP 2) (denP 2) (numP 3) (denP 3) z hd1 hd2 hd3
          intro h0; rw [h0, mul_zero] at hq; exact hQz hq
        have ha_t_φ : a_t ∘ φS0 = fun w ↦
            if w = e1 then t1 else if w = e2 then t2 else if w = e3 then t3 else (a ∘ φS0) w := by
          funext w; simp only [Function.comp_apply, a_t, e1, e2, e3, φS0_eq_edgeY5_iff]
        have hlow_t (k : Fin 4) (hk : k ≠ 0) :
            eval (a_t ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) ≠ 0 ∧
            -eval (a_t ∘ φS0) (lowerB4 (polyFn P) (i.succAbove k)) /
              eval (a_t ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) = z k := by
          let tk := eval z (numP k) / eval z (denP k)
          have hdk : eval z (denP k) ≠ 0 := by fin_cases k <;> simp_all
          have hdk' : a₁ k * z k + b₁ k ≠ 0 := by simpa [denP] using hdk
          have hmob : a₁ k * tk + a₀ k ≠ 0 ∧ -(b₁ k * tk + b₀ k) / (a₁ k * tk + a₀ k) = z k := by
            have hden : a₁ k * tk + a₀ k = -(a₁ k * b₀ k - a₀ k * b₁ k) / (a₁ k * z k + b₁ k) := by
              simp only [tk, numP, denP, map_neg, map_add, map_mul, eval_C, eval_X]
              field_simp [hdk']; ring
            have hne : a₁ k * tk + a₀ k ≠ 0 := by rw [hden]; exact div_ne_zero (neg_ne_zero.mpr (hdet k hk)) hdk'
            refine ⟨hne, ?_⟩
            rw [div_eq_iff hne]
            have htk : tk * (a₁ k * z k + b₁ k) = -(a₀ k * z k + b₀ k) := by
              simp only [tk, numP, denP, map_neg, map_add, map_mul, eval_C, eval_X]
              exact div_mul_cancel₀ _ hdk'
            apply mul_right_cancel₀ hdk'
            linear_combination -(b₁ k + a₁ k * z k) * htk
          have hstep : eval (a_t ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) = a₁ k * tk + a₀ k ∧
              eval (a_t ∘ φS0) (lowerB4 (polyFn P) (i.succAbove k)) = b₁ k * tk + b₀ k := by
            have hupd : eval (a_t ∘ φS0) (lowerA4 (polyFn P) (i.succAbove k)) =
                eval (update (a ∘ φS0) (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) tk)
                  (lowerA4 (polyFn P) (i.succAbove k)) ∧
              eval (a_t ∘ φS0) (lowerB4 (polyFn P) (i.succAbove k)) =
                eval (update (a ∘ φS0) (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) tk)
                  (lowerB4 (polyFn P) (i.succAbove k)) := by
              rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
                eval_rename_lowerInitSub, eval_rename_lowerInitSub,
                eval_rename_lowerInitSub, eval_rename_lowerInitSub]
              have hfn : (fun v : NonTop4 ↦ lower4 (a_t ∘ φS0) (i.succAbove k) v.1) =
                  fun v : NonTop4 ↦ lower4 (update (a ∘ φS0) (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) tk)
                    (i.succAbove k) v.1 := by
                funext v
                have hlt := lower4_of_ne_top (i.succAbove k) v.2
                simp only [lower4, ext0, hlt, dite_true, ha_t_φ]
                fin_cases k
                · exact absurd rfl hk
                · change (if lowerInitSub (i.succAbove 1) v = e1 then t1
                    else if lowerInitSub (i.succAbove 1) v = e2 then t2
                    else if lowerInitSub (i.succAbove 1) v = e3 then t3
                    else (a ∘ φS0) (lowerInitSub (i.succAbove 1) v)) =
                    update (a ∘ φS0) e1 tk (lowerInitSub (i.succAbove 1) v)
                  by_cases hv : lowerInitSub (i.succAbove 1) v = e1
                  · rw [hv, update_self]; simp only [↓reduceIte]; rfl
                  · rw [update_of_ne hv]
                    have hne2 : lowerInitSub (i.succAbove 1) v ≠ e2 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 2) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 1) v
                    have hne3 : lowerInitSub (i.succAbove 1) v ≠ e3 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 3) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 1) v
                    simp only [hv, hne2, hne3, ↓reduceIte]
                · change (if lowerInitSub (i.succAbove 2) v = e1 then t1
                    else if lowerInitSub (i.succAbove 2) v = e2 then t2
                    else if lowerInitSub (i.succAbove 2) v = e3 then t3
                    else (a ∘ φS0) (lowerInitSub (i.succAbove 2) v)) =
                    update (a ∘ φS0) e2 tk (lowerInitSub (i.succAbove 2) v)
                  by_cases hv : lowerInitSub (i.succAbove 2) v = e2
                  · rw [hv, update_self]; simp only [he12.symm, ↓reduceIte]; rfl
                  · rw [update_of_ne hv]
                    have hne1 : lowerInitSub (i.succAbove 2) v ≠ e1 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 1) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 2) v
                    have hne3 : lowerInitSub (i.succAbove 2) v ≠ e3 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 3) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 2) v
                    simp only [hv, hne1, hne3, ↓reduceIte]
                · change (if lowerInitSub (i.succAbove 3) v = e1 then t1
                    else if lowerInitSub (i.succAbove 3) v = e2 then t2
                    else if lowerInitSub (i.succAbove 3) v = e3 then t3
                    else (a ∘ φS0) (lowerInitSub (i.succAbove 3) v)) =
                    update (a ∘ φS0) e3 tk (lowerInitSub (i.succAbove 3) v)
                  by_cases hv : lowerInitSub (i.succAbove 3) v = e3
                  · rw [hv, update_self]; simp only [he13.symm, he23.symm, ↓reduceIte]; rfl
                  · rw [update_of_ne hv]
                    have hne1 : lowerInitSub (i.succAbove 3) v ≠ e1 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 1) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 3) v
                    have hne2 : lowerInitSub (i.succAbove 3) v ≠ e2 :=
                      edgeY5_not_in_lower (Fin.succAbove_ne i 2) (fun h ↦ by have := Fin.succAbove_right_injective h; omega) (Fin.succAbove_ne i 3) v
                    simp only [hv, hne1, hne2, ↓reduceIte]
              rw [hfn]; exact ⟨rfl, rfl⟩
            rw [hupd.1, hupd.2, (eval_lower_update_edgeY5 h.multiAffine _ _ _).1,
              (eval_lower_update_edgeY5 h.multiAffine _ _ _).2]
            have hm_eq : dIdx (i.succAbove k) i = m :=
              hdidx_j (i.succAbove k) (Finset.ne_of_mem_erase (hj_mem k hk)) (Fin.succAbove_ne i k)
            have hw_eq : (⟨lagW3 (dIdx (i.succAbove k) i), lagW3_ne_top4V _⟩ : NonTop4) = wm := by
              simp [wm, hm_eq]
            rw [hw_eq]
            have hAf := eval_update_of_degreeOf_le_one hA1 (f_j k) tk
            have hBf := eval_update_of_degreeOf_le_one hB1 (f_j k) tk
            exact ⟨by linear_combination hAf, by linear_combination hBf⟩
          rw [hstep.1, hstep.2]; exact hmob
        have hlowA_all : ∀ j : Fin 5, j ≠ 0 → j ≠ i → eval (a_t ∘ φS0) (lowerA4 (polyFn P) j) ≠ 0 := by
          intro j hj0 hji
          have hj_eq : j = i.succAbove (dIdx i j) := (succAbove_dIdx hji).symm
          have hkne0 : dIdx i j ≠ 0 := by
            intro h0
            have := congrArg i.succAbove h0
            rw [succAbove_dIdx hji] at this
            exact hj0 (this.trans (succAbove_zero_eq_zero i hi0))
          rw [hj_eq]; exact (hlow_t (dIdx i j) hkne0).1
        have hup0_at : eval (a_t ∘ φS0) (upperA4 (polyFn P) 0) ≠ 0 ∨
            eval (a_t ∘ φS0) (upperB4 (polyFn P) 0) ≠ 0 := by
          dsimp only [up0Poly] at hup0_t
          split_ifs at hup0_t with h1
          · left; simpa [eval_rename] using hup0_t
          · right; simpa [eval_rename] using hup0_t
        have hW0_at := wronskian_upperSubst_eq_zero_of_collapse h collapseS0
          (eval_topASub_collapseS0_eq_zero hA) (eval_topBSub_collapseS0_eq_zero hB)
          hi0.symm (a_t ∘ φS0) (φS0_low0 a_t) hlowA_all hup0_at
        rw [dIdx_zero_eq_zero i hi0] at hW0_at
        dsimp only [W_poly]; rw [eval_aeval_eq, ← hW0_at]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        by_cases hw3 : Cube.weight v.1 = 3
        · obtain ⟨k, hk⟩ := (weight_eq_three_iff v.1).mp hw3
          have hnotlt : ¬ Cube.weight (Fin.insertNth i true v.1) < 4 := by
            simp [hk, Cube.CountingCompletion.weight_insertNth, weight_lagW3]
          have hmc : missCoord (Fin.insertNth i true v.1) = i.succAbove k := by
            rw [hk]; exact missCoord_insertNth_true_lagW3 i k
          have hidx : lagW3Idx v.1 = k := by rw [hk]; exact lagW3Idx_lagW3 k
          simp only [hw3, ↓reduceIte, hidx, hnotlt, ↓reduceDIte, hmc]
          by_cases hk0 : k = 0
          · subst hk0; simp [succAbove_zero_eq_zero i hi0]
          · have hne0 : i.succAbove k ≠ 0 := Finset.ne_of_mem_erase (hj_mem k hk0)
            simp only [hk0, ↓reduceIte, hne0, eval_X]
            exact (hlow_t k hk0).2.symm
        · have hv2 : Cube.weight v.1 ≤ 2 := by
            have := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by
            simp [Cube.CountingCompletion.weight_insertNth]; omega
          have hne1 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e1 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i 1) hv2
          have hne2 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e2 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i 2) hv2
          have hne3 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e3 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i 3) hv2
          simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_C]
          change (a ∘ φS0) ⟨Fin.insertNth i true v.1, hlt⟩ = (a_t ∘ φS0) ⟨Fin.insertNth i true v.1, hlt⟩
          rw [ha_t_φ]; simp only [hne1, hne2, hne3, ↓reduceIte]
      intro z hz0
      have hev := congrArg (MvPolynomial.eval z) hWpoly0
      rw [map_zero] at hev
      dsimp only [W_poly] at hev
      rw [eval_aeval_eq] at hev
      trans (eval (fun v : NonTop4 ↦
        eval z (if Cube.weight v.1 = 3 then
          if lagW3Idx v.1 = 0 then 0 else X (lagW3Idx v.1)
        else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then C ((a ∘ φS0) ⟨_, hw⟩) else 0))
        (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩))
      · refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        by_cases hw3 : Cube.weight v.1 = 3
        · by_cases hm : lagW3Idx v.1 = 0
          · simp [hw3, hm, hz0]
          · simp [hw3, hm]
        · simp only [hw3, ↓reduceIte]
          split_ifs <;> simp
      · exact hev
    have hnot_Y0 := notMem_vars_wronskianSub h.multiAffine ⟨lagW3 0, lagW3_ne_top4V 0⟩
    have hW0_SW1 : ∀ y : Vertex 4 → K,
        eval (fun v : NonTop4 ↦ y (collapseSW1Block0 v))
          (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
      intro y
      let z : Fin 4 → K := fun k ↦ if k = 0 then 0 else y (lagW3 k)
      let F_z : MvPolynomial (InitialVertex 4) K :=
        aeval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then C (z (lagW3Idx v.1))
          else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then X (φS0 ⟨_, hw⟩) else 0)
          (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩)
      have hFz0 : F_z = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG'_ne fun a haG' ↦ ?_
        dsimp only [F_z]; rw [eval_aeval_eq, ← hvan_a a haG' z (by simp [z])]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        split_ifs <;> simp
      let a_y : InitialData 4 K := fun w ↦
        if hmem : ∃ v : NonTop4, ∃ hv : Cube.weight (Fin.insertNth i true v.1) < 4,
          φS0 ⟨Fin.insertNth i true v.1, hv⟩ = w
        then y (collapseSW1Block0 hmem.choose) else 0
      have hev := congrArg (MvPolynomial.eval a_y) hFz0
      rw [map_zero] at hev
      dsimp only [F_z] at hev
      rw [eval_aeval_eq] at hev
      rw [← hev]
      refine eval_congr_vars fun v hv ↦ ?_
      by_cases hw3 : Cube.weight v.1 = 3
      · obtain ⟨k, hk⟩ := (weight_eq_three_iff v.1).mp hw3
        have hidx : lagW3Idx v.1 = k := by rw [hk]; exact lagW3Idx_lagW3 k
        have hk0 : k ≠ 0 := by
          intro h0; subst h0
          have hv_eq : v = ⟨lagW3 0, lagW3_ne_top4V 0⟩ := Subtype.ext hk
          exact hnot_Y0 (hv_eq ▸ hv)
        have hv_eq : v = ⟨lagW3 k, lagW3_ne_top4V k⟩ := Subtype.ext hk
        have hcol : collapseSW1Block0 v = lagW3 k := by rw [hv_eq]; exact collapseSW1Block0_lagW3 k
        simp [hw3, hidx, z, hk0, hcol]
      · have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by
          have hle : Cube.weight v.1 ≤ 2 := by
            have := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          simp [Cube.CountingCompletion.weight_insertNth]; omega
        simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_X, a_y]
        have hex : ∃ u : NonTop4, ∃ hu : Cube.weight (Fin.insertNth i true u.1) < 4,
            φS0 ⟨Fin.insertNth i true u.1, hu⟩ = φS0 ⟨Fin.insertNth i true v.1, hlt⟩ := ⟨v, hlt, rfl⟩
        split_ifs with hmem
        · obtain ⟨hu, hspec⟩ := hmem.choose_spec
          have hcol : collapseSW1Block0 hmem.choose = collapseSW1Block0 v :=
            (φS0_upper_eq_iff_collapseSW1Block0 hi0 hmem.choose v hu hlt).mp hspec
          rw [hcol]
        · exact absurd hex hmem
    obtain ⟨y, hy⟩ := hW0
    apply hy
    rw [collapseS1_eq_comp_collapseSW1Block0 y]
    exact hW0_SW1 (fun u : Vertex 4 ↦
      if Cube.weight u = 2 ∧ u 0 = false then y ![false, false, true, true] else y u)
  constructor
  · intro y; by_contra hne
    have hd1 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → dIdx j 1 = 1 := by
      intro j hj0 hj1; fin_cases j <;> simp_all [dIdx]
    exact hkill 1 (by decide) 1 hd1 ⟨y, hne⟩
  · intro y; by_contra hne
    have hd4 : ∀ j : Fin 5, j ≠ 0 → j ≠ 4 → dIdx j 4 = 3 := by
      intro j hj0 hj4; fin_cases j <;> simp_all [dIdx]
    exact hkill 4 (by decide) 3 hd4 ⟨y, hne⟩

end LeafGammaKill

end IntegrableSystems.BHCC.GlobalO1LevelInf
