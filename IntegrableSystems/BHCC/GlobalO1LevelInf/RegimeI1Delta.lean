module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Helper
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Nullspace4of5

/-!
# Regime `I₁` Weight-2 Perturbation (`δ¹`) & 4-of-5 Taylor Non-Vanishing (`RegimeI1Delta`)

This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic,
arbitrary degree `d ≤ 16`) the two core pure-kernel engines for **Regime `I₁`** (`InRegimeI1 P`):

1. **`not_four_upper_vanish_of_rank2`:**
   Via strong induction on the `(W₁, W₂)` Taylor degree `k = 0..10` and `Nullspace4of5`, if
   `[a1Poly P; b1Poly P]` has rank 2 at some `(x₀, x₁, w₀, y₀)` and `topASub P` does not vanish
   identically at `W₀ = x₁`, then 4 of the 5 `upperProfI1` faces CANNOT vanish identically.
2. **`delta_crossPoly4_zero` (`j₀ = 0` and `j₀ = 4`):**
   Setting `w_{j₀, k} = x₁' + δ · v_k` (`k ≠ j₀`) on the 5-cube `Q₅` (keeping all 21 other
   initial vertices completely free!), expanding `crossPoly4 j₀ i = 0` at `O(δ¹)` yields the exact
   characteristic-free identity
   `a1_m(upper j₀) * B(upper i) = b1_m(upper j₀) * A(upper i)` for every `m : Fin 4` and `i ≠ j₀`!
3. **Consequence A (`branch3A_false_of_block3_wronskian`):**
   If `W_{lagW3 0}(P) ≠ 0` on `Block3(0)` (`w_{01} = w_{02} = w_{03}`) and at least one of
   `W_{lagW3 1}(P), W_{lagW3 3}(P)` is nonzero on `Block3(0)`, then **Branch 3A**
   (`∃ m₁ m₂, a1Poly P m₁ * b1Poly P m₂ ≠ b1Poly P m₁ * a1Poly P m₂`) is **IMPOSSIBLE** (`False`)!
4. **Consequence B (`branch3B_dep_y0_of_block3_wronskian` & `branch3B_dep_y3_of_block3_wronskian`):**
   Under the same `Block3(0)` (resp. `Block3(3)`) nonvanishing condition, in **Branch 3B**
   (`∀ m₁ m₂, a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂`), the common ratio
   `b1Poly P m / a1Poly P m` MUST depend on `y₀` (resp. `y₃`)!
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

noncomputable section

section RegimeI1Delta

variable {K : Type*} [Field K]

/-! ## 1. The `Block3(m)` 3-of-6 Weight-2 Block and `δ¹` Perturbation on `Q₅` -/

/-- Representative weight-2 vertex in `Vertex 4` with bit `m = true`. -/
def repBlock3 (m : Fin 4) : Vertex 4 :=
  match m with
  | 0 => ![true, true, false, false]
  | 1 => ![true, true, false, false]
  | 2 => ![true, false, true, false]
  | 3 => ![true, false, false, true]

/-- Coordinate collapse onto `Block3(m)`: the 3 weight-2 vertices with bit `m = true` are set equal
to `repBlock3 m`, while all other 12 non-top vertices stay free! -/
def collapseBlock3 (m : Fin 4) (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 2 ∧ v.1 m = true then repBlock3 m else v.1

/-- Explicit `Block3(m)` profile setting the 3 weight-2 vertices with bit `m = true` to `x₁'`. -/
def block3Profile (m : Fin 4) (x₁' : K) (f : NonTop4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 2 ∧ v.1 m = true then x₁' else f v

/-- The 4 weight-2 vertices of `Q₅` with bit `j₀ = true`, indexed by `m : Fin 4` via `j₀.succAbove m`. -/
def w2EdgeInit (j₀ : Fin 5) (m : Fin 4) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = j₀ ∨ k = j₀.succAbove m), by
    revert j₀ m; decide⟩

theorem w2EdgeInit_weight (j₀ : Fin 5) (m : Fin 4) :
    Cube.weight (w2EdgeInit j₀ m).1 = 2 := by
  revert j₀ m; decide

theorem w2EdgeInit_bit (j₀ : Fin 5) (m : Fin 4) :
    (w2EdgeInit j₀ m).1 j₀ = true := by
  revert j₀ m; decide

theorem insertNth_true_w1Sub_eq_w2EdgeInit (j₀ : Fin 5) (m : Fin 4) :
    (⟨Fin.insertNth j₀ true (w1Sub m).1, by
      have hw : Cube.weight (Fin.insertNth j₀ true (w1Sub m).1) = 2 := by
        simp [Cube.CountingCompletion.weight_insertNth, w1Sub_weight]
      omega⟩ : InitialVertex 4) = w2EdgeInit j₀ m := by
  apply Subtype.ext; revert j₀ m; decide

/-- 5-cube `δ`-perturbation around `w_{j₀, k} = x₁'`: sets `w_{j₀, k} = x₁' + δ · v_k` and keeps
all 21 other initial vertices of `Q₅` equal to `a`! -/
def block3PerturbInit (j₀ : Fin 5) (x₁' δ : K) (v : Fin 4 → K) (a : InitialData 4 K)
    (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 2 ∧ w.1 j₀ = true then
    x₁' + δ * v (w1Idx (Fin.removeNth j₀ w.1))
  else a w

/-- Base (`δ = 0`) 5-cube initial data with the 4 edges `w_{j₀, k}` set to `x₁'`. -/
def block3BaseInit (j₀ : Fin 5) (x₁' : K) (a : InitialData 4 K) (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 2 ∧ w.1 j₀ = true then x₁' else a w

private theorem block3PerturbInit_zero (j₀ : Fin 5) (x₁' : K) (v : Fin 4 → K) (a : InitialData 4 K) :
    block3PerturbInit j₀ x₁' 0 v a = block3BaseInit j₀ x₁' a := by
  funext w; simp [block3PerturbInit, block3BaseInit]

private theorem aeval_congr_vars {σ R : Type*} [CommSemiring R] [Algebra K R]
    {f g : σ → R} {p : MvPolynomial σ K} (h : ∀ i ∈ p.vars, f i = g i) :
    aeval f p = aeval g p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  rw [h i ((mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)]

private theorem edgeY5_weight (a b : Fin 5) (hab : a ≠ b) :
    Cube.weight (edgeY5 a b hab).1 = 3 := by
  revert a b hab; decide

private theorem weight_insertNth_true (r : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth r true v) = Cube.weight v + 1 := by
  revert r v; decide

private theorem missCoord_insertNth_true_of_wt3 (r : Fin 5) (v : Vertex 4) (hw : Cube.weight v = 3) :
    missCoord (Fin.insertNth r true v) = r.succAbove (lagW3Idx v) := by
  revert r v hw; decide

private theorem succAbove_zero_dIdx (i : Fin 5) (hi : i ≠ 0) :
    (0 : Fin 5).succAbove (dIdx 0 i) = i := by
  revert i hi; decide

private theorem succAbove_zero_of_ne (i : Fin 5) (hi : i ≠ 0) :
    i.succAbove 0 = 0 := by
  revert i hi; decide

private theorem weight_insertNth_true_lagW3 (r : Fin 5) (s : Fin 4) :
    Cube.weight (Fin.insertNth r true (lagW3 s)) = 4 := by
  revert r s; decide

private theorem w1Idx_removeNth_insertNth_true (j₀ : Fin 5) (u : NonTop4) :
    w1Idx (Fin.removeNth j₀ (Fin.insertNth (α := fun _ ↦ Bool) j₀ true u.1)) = w1Idx u.1 := by
  simp [Fin.removeNth_insertNth]

private theorem upper_w2_eq_iff (j₀ : Fin 5) (u : NonTop4) :
    (Cube.weight (Fin.insertNth j₀ true u.1) = 2 ∧
      (Fin.insertNth (α := fun _ ↦ Bool) j₀ true u.1) j₀ = true) ↔
      Cube.weight u.1 = 1 := by
  have hwt := weight_insertNth_true j₀ u.1
  have hbit : (Fin.insertNth (α := fun _ ↦ Bool) j₀ true u.1) j₀ = true := by simp
  constructor
  · intro ⟨h2, _⟩; omega
  · intro h1; exact ⟨by omega, hbit⟩

/-- The `δ = 0` upper-face profile on face `r : Fin 5` from `block3BaseInit j₀ x₁' a`! -/
def block3UpperProf (P : MvPolynomial (Vertex 4) K) (j₀ : Fin 5) (x₁' : K) (a : InitialData 4 K)
    (r : Fin 5) (v : NonTop4) : K :=
  if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
    block3BaseInit j₀ x₁' a ⟨Fin.insertNth r true v.1, hw⟩
  else
    -eval (block3BaseInit j₀ x₁' a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
      eval (block3BaseInit j₀ x₁' a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))

/-- **Master `δ¹` Cross-Identity (`delta_crossPoly4_zero`):**
Over ANY infinite field `K`, for ANY `AllDegCandidate P` in `InRegimeI1 P`, ANY `j₀ i : Fin 5`,
ANY `x₁' : K`, ANY `a : InitialData 4 K` with `∀ k : Fin 5, eval (block3BaseInit j₀ x₁' a) (lowerA4 k) ≠ 0`,
and ANY `m : Fin 4`:
`(∂_{w1Sub m} topASub P)(upper j₀) * (topBSub P)(upper i) = (∂_{w1Sub m} topBSub P)(upper j₀) * (topASub P)(upper i)`! -/
theorem delta_crossPoly4_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (j₀ i : Fin 5) (x₁' : K) (a : InitialData 4 K)
    (hlow_nz : ∀ k : Fin 5, eval (block3BaseInit j₀ x₁' a) (lowerA4 (polyFn P) k) ≠ 0)
    (m : Fin 4) :
    eval (block3UpperProf P j₀ x₁' a j₀) (pderiv (w1Sub m) (topASub P)) *
      eval (block3UpperProf P j₀ x₁' a i) (topBSub P) =
    eval (block3UpperProf P j₀ x₁' a j₀) (pderiv (w1Sub m) (topBSub P)) *
      eval (block3UpperProf P j₀ x₁' a i) (topASub P) := by
  classical
  let v : Fin 4 → K := Pi.single m (1 : K)
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  -- Linear polynomial substitution on `InitialVertex 4 → Polynomial K` for `δ ↦ block3PerturbInit j₀ x₁' δ v a`:
  let initPoly : InitialVertex 4 → Polynomial K := fun w ↦
    if Cube.weight w.1 = 2 ∧ w.1 j₀ = true then
      Polynomial.C x₁' + Polynomial.C (v (w1Idx (Fin.removeNth j₀ w.1))) * Polynomial.X
    else Polynomial.C (a w)
  have hinitPoly_ev (δ : K) (w : InitialVertex 4) :
      (initPoly w).eval δ = block3PerturbInit j₀ x₁' δ v a w := by
    dsimp only [initPoly, block3PerturbInit]
    split_ifs
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
    · simp
  have hinitPoly_ev0 (w : InitialVertex 4) :
      (initPoly w).eval 0 = block3BaseInit j₀ x₁' a w := by
    rw [hinitPoly_ev 0 w, block3PerturbInit_zero]
  let qA (k : Fin 5) : Polynomial K := aeval initPoly (lowerA4 (polyFn P) k)
  let qB (k : Fin 5) : Polynomial K := aeval initPoly (lowerB4 (polyFn P) k)
  have hqA_ev (k : Fin 5) (δ : K) :
      (qA k).eval δ = eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k) := by
    dsimp only [qA]
    have hev : ∀ R : MvPolynomial (InitialVertex 4) K,
        (aeval initPoly R).eval δ = eval (fun w ↦ (initPoly w).eval δ) R := by
      intro R; induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev]; refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext (hinitPoly_ev δ))
  have hqB_ev (k : Fin 5) (δ : K) :
      (qB k).eval δ = eval (block3PerturbInit j₀ x₁' δ v a) (lowerB4 (polyFn P) k) := by
    dsimp only [qB]
    have hev : ∀ R : MvPolynomial (InitialVertex 4) K,
        (aeval initPoly R).eval δ = eval (fun w ↦ (initPoly w).eval δ) R := by
      intro R; induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp [ih]
    rw [hev]; refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext (hinitPoly_ev δ))
  have hqA_ev0 (k : Fin 5) : (qA k).eval 0 = eval (block3BaseInit j₀ x₁' a) (lowerA4 (polyFn P) k) := by
    rw [hqA_ev k 0, block3PerturbInit_zero]
  have hqB_ev0 (k : Fin 5) : (qB k).eval 0 = eval (block3BaseInit j₀ x₁' a) (lowerB4 (polyFn P) k) := by
    rw [hqB_ev k 0, block3PerturbInit_zero]
  have hqA_ne (k : Fin 5) : qA k ≠ 0 := fun h0 ↦
    hlow_nz k (by rw [← hqA_ev0 k, h0, Polynomial.eval_zero])
  -- Cleared upper-face polynomial `uPoly r R : Polynomial K`!
  let uPoly (r : Fin 5) (R : MvPolynomial NonTop4 K) : Polynomial K :=
    ∑ d ∈ R.support, Polynomial.C (R.coeff d) *
      ∏ u : NonTop4,
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          (initPoly ⟨Fin.insertNth r true u.1, hw⟩) ^ d u
        else
          (let k := missCoord (Fin.insertNth r true u.1)
           if d u = 0 then qA k else -qB k)
  have huPoly_ev (r : Fin 5) (R : MvPolynomial NonTop4 K) (hR : ∀ u : NonTop4, R.degreeOf u ≤ 1)
      (δ : K) (hq_nz : ∀ k : Fin 5, (qA k).eval δ ≠ 0) :
      (uPoly r R).eval δ =
        (∏ k ∈ Finset.univ.erase r, (qA k).eval δ) *
          eval (fun u : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
              block3PerturbInit j₀ x₁' δ v a ⟨Fin.insertNth r true u.1, hw⟩
            else
              -(qB (missCoord (Fin.insertNth r true u.1))).eval δ /
                (qA (missCoord (Fin.insertNth r true u.1))).eval δ) R := by
    have hprod_bij : (∏ k ∈ Finset.univ.erase r, (qA k).eval δ) =
        ∏ u : NonTop4, if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
          else (qA (missCoord (Fin.insertNth r true u.1))).eval δ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun u : NonTop4 ↦ Cube.weight (Fin.insertNth r true u.1) < 4)]
      have h1 : ∏ u ∈ Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight (Fin.insertNth r true u.1) < 4),
          (if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
            else (qA (missCoord (Fin.insertNth r true u.1))).eval δ) = 1 :=
        Finset.prod_eq_one fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      rw [h1, one_mul]
      have hstep1 : (∏ k ∈ Finset.univ.erase r, (qA k).eval δ) =
          ∏ s : Fin 4, (qA (r.succAbove s)).eval δ := by
        symm
        refine Finset.prod_bij (fun (s : Fin 4) _ ↦ r.succAbove s)
          (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
        intro k hk
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
        exact ⟨s, Finset.mem_univ s, rfl⟩
      rw [hstep1]
      refine Finset.prod_bij (fun (s : Fin 4) _ ↦ ⟨lagW3 s, lagW3_ne_top4V s⟩) ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        have hwt : Cube.weight (Fin.insertNth r true (lagW3 s)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        omega
      · intro s1 _ s2 _ heq
        exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) s1 s2 (congrArg Subtype.val heq)
      · intro u hu
        have hge : ¬ Cube.weight (Fin.insertNth r true u.1) < 4 := (Finset.mem_filter.mp hu).2
        have hw3 : Cube.weight u.1 = 3 := by
          have h1' := Cube.CountingCompletion.weight_insertNth r true u.1
          have hle := Cube.CountingCompletion.weight_le u.1
          have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          simp only [↓reduceIte] at h1'; omega
        refine ⟨lagW3Idx u.1, Finset.mem_univ _, Subtype.ext ?_⟩
        exact (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) u.1 hw3
      · intro s _
        dsimp only
        have hwt : Cube.weight (Fin.insertNth r true (lagW3 s)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 s)) < 4 := by omega
        rw [ite_eq_right hnotlt]
        have hmiss : missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s :=
          (by decide : ∀ (r : Fin 5) (s : Fin 4), missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s) r s
        rw [hmiss]
    dsimp only [uPoly]
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_monomial,
      mul_left_comm, hprod_bij,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hdu : d u ≤ 1 := (monomial_le_degreeOf u hd).trans (hR u)
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul, Polynomial.eval_pow, hinitPoly_ev]
    · simp only [hw, ↓reduceDIte, ↓reduceIte]
      interval_cases hdue : d u
      · simp
      · simp only [pow_one, Nat.reduceEqDiff, ↓reduceIte, Polynomial.eval_neg]
        exact (mul_div_cancel₀ _ (hq_nz _)).symm
  -- Cleared cross polynomial `Cpoly : Polynomial K` vanishes identically!
  let Cpoly : Polynomial K :=
    uPoly j₀ (topASub P) * uPoly i (topBSub P) - uPoly j₀ (topBSub P) * uPoly i (topASub P)
  have hCpoly0 : Cpoly = 0 := by
    by_contra hne
    let bad : Set K := (Cpoly.roots.toFinset : Set K) ∪
      ⋃ k : Fin 5, ((qA k).roots.toFinset : Set K)
    have hbad_fin : bad.Finite :=
      (Finset.finite_toSet _).union (Set.finite_iUnion fun k ↦ Finset.finite_toSet _)
    obtain ⟨δ, -, hδ⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbad_fin).nonempty
    have hq_nz (k : Fin 5) : (qA k).eval δ ≠ 0 := fun h0 ↦
      hδ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k,
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hqA_ne k)).mpr h0))⟩))
    have hlowA_nz (k : Fin 5) : eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [← hqA_ev k δ]; exact hq_nz k
    have hcross0 : crossPoly4 (polyFn P) j₀ i = 0 :=
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent j₀ i
    have hcross : eval (block3PerturbInit j₀ x₁' δ v a) (crossPoly4 (polyFn P) j₀ i) = 0 := by
      rw [hcross0, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (block3PerturbInit j₀ x₁' δ v a) j₀ (fun k _ ↦ hlowA_nz k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (block3PerturbInit j₀ x₁' δ v a) i (fun k _ ↦ hlowA_nz k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (block3PerturbInit j₀ x₁' δ v a) j₀ (fun k _ ↦ hlowA_nz k),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (block3PerturbInit j₀ x₁' δ v a) i (fun k _ ↦ hlowA_nz k)] at hcross
    have hprof_eq (r : Fin 5) :
        (fun u : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
            block3PerturbInit j₀ x₁' δ v a ⟨Fin.insertNth r true u.1, hw⟩
          else
            -eval (block3PerturbInit j₀ x₁' δ v a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true u.1))) /
              eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) =
        fun u : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
            block3PerturbInit j₀ x₁' δ v a ⟨Fin.insertNth r true u.1, hw⟩
          else
            -(qB (missCoord (Fin.insertNth r true u.1))).eval δ /
              (qA (missCoord (Fin.insertNth r true u.1))).eval δ := by
      funext u; split_ifs with hw
      · rfl
      · rw [hqA_ev, hqB_ev]
    rw [hprof_eq j₀, hprof_eq i] at hcross
    have hCev : Cpoly.eval δ = 0 := by
      dsimp only [Cpoly]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        huPoly_ev j₀ (topASub P) hAdeg δ hq_nz, huPoly_ev i (topBSub P) hBdeg δ hq_nz,
        huPoly_ev j₀ (topBSub P) hBdeg δ hq_nz, huPoly_ev i (topASub P) hAdeg δ hq_nz]
      have hprod_ne : (∏ k ∈ Finset.univ.erase j₀, eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase i, eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k)) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_nz k)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_nz k)
      let profD (r : Fin 5) : NonTop4 → K := fun u ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          block3PerturbInit j₀ x₁' δ v a ⟨Fin.insertNth r true u.1, hw⟩
        else -(qB (missCoord (Fin.insertNth r true u.1))).eval δ /
          (qA (missCoord (Fin.insertNth r true u.1))).eval δ
      have hfac : eval (profD j₀) (topASub P) * eval (profD i) (topBSub P) -
          eval (profD j₀) (topBSub P) * eval (profD i) (topASub P) = 0 := by
        have hmul0 : ((∏ k ∈ Finset.univ.erase j₀, eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k)) *
            (∏ k ∈ Finset.univ.erase i, eval (block3PerturbInit j₀ x₁' δ v a) (lowerA4 (polyFn P) k))) *
            (eval (profD j₀) (topASub P) * eval (profD i) (topBSub P) -
             eval (profD j₀) (topBSub P) * eval (profD i) (topASub P)) = 0 := by
          dsimp only [profD]; linear_combination -hcross
        exact (mul_eq_zero.mp hmul0).resolve_left hprod_ne
      dsimp only [profD] at hfac
      linear_combination ((∏ k ∈ Finset.univ.erase j₀, (qA k).eval δ) *
        (∏ k ∈ Finset.univ.erase i, (qA k).eval δ)) * hfac
    exact hδ (Set.mem_union_left _ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hne).mpr hCev))))
  -- Now extract `Cpoly.coeff 1 = 0`!
  -- First show `uPoly j₀ (topASub P)` and `uPoly j₀ (topBSub P)` vanish at `0`, AND compute their `coeff 1`!
  have hq0_nz (k : Fin 5) : (qA k).eval 0 ≠ 0 := by rw [hqA_ev0 k]; exact hlow_nz k
  have hprof0 (r : Fin 5) :
      (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          block3PerturbInit j₀ x₁' 0 v a ⟨Fin.insertNth r true u.1, hw⟩
        else -(qB (missCoord (Fin.insertNth r true u.1))).eval 0 /
          (qA (missCoord (Fin.insertNth r true u.1))).eval 0) =
      block3UpperProf P j₀ x₁' a r := by
    funext u; dsimp only [block3UpperProf]
    split_ifs with hw
    · rw [block3PerturbInit_zero]
    · rw [hqA_ev0, hqB_ev0]
  have hprof_j0_w1 : block3UpperProf P j₀ x₁' a j₀ =
      fun u : NonTop4 ↦ if Cube.weight u.1 = 1 then x₁' else block3UpperProf P j₀ x₁' a j₀ u := by
    funext u
    by_cases hw1 : Cube.weight u.1 = 1
    · simp only [hw1, ↓reduceIte, block3UpperProf]
      have hlt : Cube.weight (Fin.insertNth j₀ true u.1) < 4 := by
        have hwt := weight_insertNth_true j₀ u.1; omega
      rw [dite_eq_left hlt]
      dsimp only [block3BaseInit]
      exact ite_eq_left ((upper_w2_eq_iff j₀ u).mpr hw1)
    · simp [hw1]
  have huA0_ev0 : (uPoly j₀ (topASub P)).eval 0 = 0 := by
    rw [huPoly_ev j₀ (topASub P) hAdeg 0 hq0_nz, hprof0 j₀, hprof_j0_w1,
      (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁' _).1, mul_zero]
  have huB0_ev0 : (uPoly j₀ (topBSub P)).eval 0 = 0 := by
    rw [huPoly_ev j₀ (topBSub P) hBdeg 0 hq0_nz, hprof0 j₀, hprof_j0_w1,
      (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁' _).2, mul_zero]
  -- Compute `(uPoly j₀ R).coeff 1` for `R ∈ {topASub P, topBSub P}`!
  -- Key trick: `uPoly j₀ R` evaluated as a polynomial in `T`:
  -- Since `R|_{W₁ = x₁'⁴} = 0` IDENTICALLY (for ALL values of `W₀, W₂, W₃`!), every `W₃`-derivative
  -- of `R` at `W₁ = x₁'⁴` ALSO vanishes! Wait: `qA k, qB k` are polynomials in `T`, so write
  -- `uPoly j₀ R = (∏ qA_k(T)) * R(W₁ = x₁' + T * v, W₃ = Z(T))`!
  -- Wait: expand `R` directly along `W₁` using `eq_X_mul_pderiv_add_evalZeroVar` or `coeff 1` via
  -- `Polynomial.coeff_one_eq_eval_derivative`? Even simpler: `Polynomial.derivative`!
  -- Let's compute `(uPoly j₀ R).coeff 1` cleanly using `Polynomial.coeff_mul` and `eval 0` of `R`!
  have huPoly_c1 (R : MvPolynomial NonTop4 K) (hR : ∀ u : NonTop4, R.degreeOf u ≤ 1)
      (hR_w1 : ∀ f : NonTop4 → K, eval (fun u : NonTop4 ↦ if Cube.weight u.1 = 1 then x₁' else f u) R = 0) :
      (uPoly j₀ R).coeff 1 =
        (∏ k ∈ Finset.univ.erase j₀, (qA k).eval 0) *
          eval (block3UpperProf P j₀ x₁' a j₀) (pderiv (w1Sub m) R) := by
    -- Write `g_T : NonTop4 → Polynomial K` with `g_T u = (initPoly ...)` for wt < 4, and split `uPoly j₀ R`
    -- into `T`-degree 1 via the exact `W₁ = x₁' + T · v` expansion on `R`!
    -- Specifically, `R = (X (w1Sub m) - C x₁') * pderiv (w1Sub m) R + evalAt (w1Sub m) x₁' R`!
    -- Wait: ONLY `u = w1Sub m` has `v (w1Idx u) = 1`; for ALL OTHER `W₁`-vertices `u ≠ w1Sub m`,
    -- `v (w1Idx u) = 0`, so `initPoly ⟨insertNth j₀ true u, _⟩ = Polynomial.C x₁'` (CONSTANT IN `T`!!)!
    -- HOLY COW!! Because `v = Pi.single m 1`, ONLY ONE SINGLE VARIABLE `w1Sub m` HAS A `T`-TERM
    -- AMONG THE 4 `W₁`-VERTICES OF `upper j₀`!!
    let w₀ : NonTop4 := w1Sub m
    let R₁ : MvPolynomial NonTop4 K := pderiv w₀ R
    let R₀ : MvPolynomial NonTop4 K := aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) w₀ (C x₁')) R
    have hR_split : R = (X w₀ - C x₁') * R₁ + R₀ := by
      have h0 := eq_X_mul_pderiv_add_evalZeroVar (hR w₀)
      have hR₀_eq : R₀ = C x₁' * R₁ + evalZeroVar w₀ R := by
        dsimp only [R₀, R₁]
        conv_lhs => rw [h0]
        rw [map_add, map_mul, aeval_X, update_self]
        have hfix (Q : MvPolynomial NonTop4 K) (hnot : w₀ ∉ Q.vars) :
            aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) w₀ (C x₁')) Q = Q := by
          conv_rhs => rw [← aeval_X_left_apply Q]
          refine aeval_congr_vars fun u hu ↦ ?_
          have hne : u ≠ w₀ := fun heq ↦ hnot (heq ▸ hu)
          simp [update_of_ne hne]
        rw [hfix (pderiv w₀ R) (notMem_vars_pderiv_of_degreeOf_le_one (hR w₀)),
            hfix (evalZeroVar w₀ R) (notMem_vars_evalZeroVar w₀ R)]
      rw [hR₀_eq]; linear_combination h0
    have hR₀_van : ∀ f : NonTop4 → K,
        eval (fun u : NonTop4 ↦ if Cube.weight u.1 = 1 then x₁' else f u) R₀ = 0 := by
      intro f
      dsimp only [R₀]; rw [eval_aeval_eq]
      have heq : (fun u : NonTop4 ↦ eval (fun u' : NonTop4 ↦ if Cube.weight u'.1 = 1 then x₁' else f u')
            (update (X : NonTop4 → MvPolynomial NonTop4 K) w₀ (C x₁') u)) =
          fun u : NonTop4 ↦ if Cube.weight u.1 = 1 then x₁' else f u := by
        funext u
        by_cases hu : u = w₀
        · subst hu; rw [update_self, eval_C]
          have hw1 : Cube.weight w₀.1 = 1 := w1Sub_weight m
          simp [hw1]
        · rw [update_of_ne hu, eval_X]
      rw [heq]; exact hR_w1 f
    -- Now notice: for EVERY `δ` with `∀ k, (qA k).eval δ ≠ 0`, `R₀` evaluates to `0` on `upper j₀(δ)`
    -- because EVERY `W₁`-vertex `u ≠ w₀` of `upper j₀(δ)` has value `x₁' + δ * 0 = x₁'`, AND `R₀` has
    -- `w₀ ∉ R₀.vars`!!
    -- Therefore `(uPoly j₀ R).eval δ = δ * (uPoly j₀ R₁).eval δ` for INFINITELY MANY `δ`,
    -- SO `uPoly j₀ R = Polynomial.X * uPoly j₀ R₁` AS POLYNOMIALS IN `Polynomial K`!!
    have hR₁_deg : ∀ u : NonTop4, R₁.degreeOf u ≤ 1 := fun u ↦
      (degreeOf_pderiv_le' w₀ u R).trans (hR u)
    have hR₁_notMem : w₀ ∉ R₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (hR w₀)
    have hR₀_notMem : w₀ ∉ R₀.vars := by
      intro hmem
      have hR₀_eq : R₀ = C x₁' * R₁ + evalZeroVar w₀ R := by
        dsimp only [R₀, R₁]
        have h0 := eq_X_mul_pderiv_add_evalZeroVar (hR w₀)
        conv_lhs => rw [h0]
        rw [map_add, map_mul, aeval_X, update_self]
        have hfix (Q : MvPolynomial NonTop4 K) (hnot : w₀ ∉ Q.vars) :
            aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) w₀ (C x₁')) Q = Q := by
          conv_rhs => rw [← aeval_X_left_apply Q]
          refine aeval_congr_vars fun u hu ↦ ?_
          have hne : u ≠ w₀ := fun heq ↦ hnot (heq ▸ hu)
          simp [update_of_ne hne]
        rw [hfix (pderiv w₀ R) (notMem_vars_pderiv_of_degreeOf_le_one (hR w₀)),
            hfix (evalZeroVar w₀ R) (notMem_vars_evalZeroVar w₀ R)]
      rw [hR₀_eq] at hmem
      rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hc | hr
        · simp at hc
        · exact hR₁_notMem hr
      · exact notMem_vars_evalZeroVar w₀ R h2
    have huPoly_eq_X_mul : uPoly j₀ R = Polynomial.X * uPoly j₀ R₁ := by
      by_contra hne
      have hdiff_ne : uPoly j₀ R - Polynomial.X * uPoly j₀ R₁ ≠ 0 := sub_ne_zero.mpr hne
      let bad : Set K := ((uPoly j₀ R - Polynomial.X * uPoly j₀ R₁).roots.toFinset : Set K) ∪
        ⋃ k : Fin 5, ((qA k).roots.toFinset : Set K)
      have hbad_fin : bad.Finite :=
        (Finset.finite_toSet _).union (Set.finite_iUnion fun k ↦ Finset.finite_toSet _)
      obtain ⟨δ, -, hδ⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbad_fin).nonempty
      have hq_nz (k : Fin 5) : (qA k).eval δ ≠ 0 := fun h0 ↦
        hδ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k,
          Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hqA_ne k)).mpr h0))⟩))
      let prof : NonTop4 → K := fun u ↦
        if hw : Cube.weight (Fin.insertNth j₀ true u.1) < 4 then
          block3PerturbInit j₀ x₁' δ v a ⟨Fin.insertNth j₀ true u.1, hw⟩
        else -(qB (missCoord (Fin.insertNth j₀ true u.1))).eval δ /
          (qA (missCoord (Fin.insertNth j₀ true u.1))).eval δ
      have hprof_w0 : prof w₀ = x₁' + δ := by
        dsimp only [prof, w₀]
        have hlt : Cube.weight (Fin.insertNth j₀ true (w1Sub m).1) < 4 := by
          have hw := weight_insertNth_true j₀ (w1Sub m).1
          have hw1 := w1Sub_weight m; omega
        rw [dite_eq_left hlt]
        dsimp only [block3PerturbInit]
        rw [ite_eq_left ((upper_w2_eq_iff j₀ (w1Sub m)).mpr (w1Sub_weight m)),
          w1Idx_removeNth_insertNth_true j₀ (w1Sub m), w1Idx_w1Sub]
        simp [v]
      have hprof_other (u : NonTop4) (hu : u ≠ w₀) (hw1 : Cube.weight u.1 = 1) : prof u = x₁' := by
        dsimp only [prof]
        have hlt : Cube.weight (Fin.insertNth j₀ true u.1) < 4 := by
          have hw := weight_insertNth_true j₀ u.1; omega
        have hidx_ne : w1Idx u.1 ≠ m := fun heq ↦ hu (Subtype.ext (by
          rw [← w1Sub_w1Idx hw1, heq]))
        rw [dite_eq_left hlt]
        dsimp only [block3PerturbInit]
        rw [ite_eq_left ((upper_w2_eq_iff j₀ u).mpr hw1),
          w1Idx_removeNth_insertNth_true j₀ u]
        simp [v, Pi.single_eq_of_ne hidx_ne]
      have hR₀_ev : eval prof R₀ = 0 := by
        have hcongr : eval prof R₀ = eval (fun u : NonTop4 ↦ if Cube.weight u.1 = 1 then x₁' else prof u) R₀ := by
          refine eval_congr_vars fun u hu ↦ ?_
          have hne : u ≠ w₀ := fun heq ↦ hR₀_notMem (heq ▸ hu)
          by_cases hw1 : Cube.weight u.1 = 1
          · rw [ite_eq_left hw1]; exact hprof_other u hne hw1
          · simp [hw1]
        rw [hcongr]; exact hR₀_van prof
      have hev_eq : (uPoly j₀ R - Polynomial.X * uPoly j₀ R₁).eval δ = 0 := by
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          huPoly_ev j₀ R hR δ hq_nz, huPoly_ev j₀ R₁ hR₁_deg δ hq_nz]
        change (∏ k ∈ Finset.univ.erase j₀, (qA k).eval δ) * eval prof R -
            δ * ((∏ k ∈ Finset.univ.erase j₀, (qA k).eval δ) * eval prof R₁) = 0
        conv_lhs => arg 1; arg 2; rw [hR_split]
        rw [map_add, map_mul, map_sub, eval_X, eval_C, hprof_w0, hR₀_ev]
        ring
      exact hδ (Set.mem_union_left _ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hdiff_ne).mpr hev_eq))))
    rw [huPoly_eq_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
      huPoly_ev j₀ R₁ hR₁_deg 0 hq0_nz, hprof0 j₀]
  have hC1 : Cpoly.coeff 1 = 0 := by rw [hCpoly0, Polynomial.coeff_zero]
  have hprod_mul_c1 (P₁ P₂ : Polynomial K) (hP1_0 : P₁.eval 0 = 0) :
      (P₁ * P₂).coeff 1 = P₁.coeff 1 * P₂.eval 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [Polynomial.coeff_zero_eq_eval_zero, hP1_0]
  dsimp only [Cpoly] at hC1
  rw [Polynomial.coeff_sub, hprod_mul_c1 _ _ huA0_ev0, hprod_mul_c1 _ _ huB0_ev0,
    huPoly_c1 (topASub P) hAdeg (fun f ↦ (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁' f).1),
    huPoly_c1 (topBSub P) hBdeg (fun f ↦ (eval_topABSub_w1Const_eq_zero_of_inRegimeI1 h.multiAffine hI1 x₁' f).2),
    huPoly_ev i (topBSub P) hBdeg 0 hq0_nz, huPoly_ev i (topASub P) hAdeg 0 hq0_nz,
    hprof0 i] at hC1
  have hprod0_ne : (∏ k ∈ Finset.univ.erase j₀, (qA k).eval 0) *
      (∏ k ∈ Finset.univ.erase i, (qA k).eval 0) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hq0_nz k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hq0_nz k)
  have hmul0 : ((∏ k ∈ Finset.univ.erase j₀, (qA k).eval 0) *
      (∏ k ∈ Finset.univ.erase i, (qA k).eval 0)) *
      (eval (block3UpperProf P j₀ x₁' a j₀) (pderiv (w1Sub m) (topASub P)) *
        eval (block3UpperProf P j₀ x₁' a i) (topBSub P) -
       eval (block3UpperProf P j₀ x₁' a j₀) (pderiv (w1Sub m) (topBSub P)) *
        eval (block3UpperProf P j₀ x₁' a i) (topASub P)) = 0 := by
    linear_combination hC1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hprod0_ne)

/-! ## 2. 4-Variable Independent `edgeY5` Sweep on `block3BaseInit` -/

/-- The coordinate-collapse `φBlock3 j₀ : InitialVertex 4 → InitialVertex 4` mapping the 4 edges
`w_{j₀, k}` (`k ≠ j₀`) to the representative edge `w2EdgeInit j₀ 0`, leaving all 21 other vertices fixed. -/
def φBlock3 (j₀ : Fin 5) (w : InitialVertex 4) : InitialVertex 4 :=
  if Cube.weight w.1 = 2 ∧ w.1 j₀ = true then w2EdgeInit j₀ 0 else w

private theorem block3BaseInit_eq_comp_φBlock3 (j₀ : Fin 5) (a : InitialData 4 K) :
    block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a = a ∘ φBlock3 j₀ := by
  funext w; dsimp only [block3BaseInit, φBlock3, Function.comp_apply]; split_ifs <;> rfl

private theorem φBlock3_upper_inj (i : Fin 5) (hi : i ≠ 0) :
    Function.Injective (fun v : {v : NonTop4 // Cube.weight (Fin.insertNth i true v.1) < 4} ↦
      φBlock3 0 ⟨Fin.insertNth i true v.1.1, v.2⟩) := by
  intro ⟨v1, hv1⟩ ⟨v2, hv2⟩ heq
  apply Subtype.ext; apply Subtype.ext
  revert i hi v1 hv1 v2 hv2 heq; decide

private theorem φBlock3_eq_edgeY5_iff (j₀ a b : Fin 5) (hab : a ≠ b) (w : InitialVertex 4) :
    φBlock3 j₀ w = edgeY5 a b hab ↔ w = edgeY5 a b hab := by
  revert j₀ a b hab w; decide

private theorem block3BaseInit_update_edgeY5 (j₀ a b : Fin 5) (hab : a ≠ b)
    (x₁' : K) (f : InitialData 4 K) (t : K) :
    block3BaseInit j₀ x₁' (update f (edgeY5 a b hab) t) =
      update (block3BaseInit j₀ x₁' f) (edgeY5 a b hab) t := by
  funext w
  by_cases hw : w = edgeY5 a b hab
  · subst hw
    have hwt : Cube.weight (edgeY5 a b hab).1 ≠ 2 := by
      have : Cube.weight (edgeY5 a b hab).1 = 3 := by revert a b hab; decide
      omega
    simp [block3BaseInit, hwt]
  · simp [block3BaseInit, update_of_ne hw]

private theorem eval_lower_block3BaseInit_eq_block3Profile (j₀ k : Fin 5) (hk : k ≠ j₀)
    (x₁' : K) (a : InitialData 4 K) :
    (fun v : NonTop4 ↦ lower4 (block3BaseInit j₀ x₁' a) k v.1) =
      block3Profile (dIdx k j₀) x₁' (fun v : NonTop4 ↦ lower4 a k v.1) := by
  funext v
  have hlt := lower4_of_ne_top k v.2
  simp only [lower4, ext0, hlt, dite_true, block3BaseInit, block3Profile]
  have hiff : (Cube.weight (Fin.insertNth k false v.1) = 2 ∧
        (Fin.insertNth (α := fun _ ↦ Bool) k false v.1) j₀ = true) ↔
      (Cube.weight v.1 = 2 ∧ v.1 (dIdx k j₀) = true) := by
    revert j₀ k hk v; decide
  by_cases h1 : Cube.weight v.1 = 2 ∧ v.1 (dIdx k j₀) = true
  · simp [hiff.mpr h1, h1]
  · simp [show ¬ (Cube.weight (Fin.insertNth k false v.1) = 2 ∧
        (Fin.insertNth (α := fun _ ↦ Bool) k false v.1) j₀ = true) from
      fun h2 ↦ h1 (hiff.mp h2), h1]

private theorem lower_block3BaseInit_self (j₀ : Fin 5) (x₁' : K) (a : InitialData 4 K) :
    (fun v : NonTop4 ↦ lower4 (block3BaseInit j₀ x₁' a) j₀ v.1) =
      fun v : NonTop4 ↦ lower4 a j₀ v.1 := by
  funext v
  have hlt := lower4_of_ne_top j₀ v.2
  simp only [lower4, ext0, hlt, dite_true, block3BaseInit]
  have hbit : (Fin.insertNth (α := fun _ ↦ Bool) j₀ false v.1) j₀ = false := by simp
  simp [hbit]

private theorem dIdx_zero_ne (k : Fin 5) (hk : k ≠ 0) : dIdx k 0 = 0 := by
  revert k hk; decide

private theorem dIdx_four_ne (k : Fin 5) (hk : k ≠ 4) : dIdx k 4 = 3 := by
  revert k hk; decide

/-- **4-Slot Independent Sweep of `block3UpperProf` (`eval_upper_zero_of_block3_wronskian`):**
For ANY `r : Fin 5`, ANY `j₀ : Fin 5`, ANY `x₁' : K`, and ANY polynomial `F : MvPolynomial NonTop4 K`:
if `eval (block3UpperProf P j₀ x₁' a r) F = 0` for all `a : InitialData 4 K` with
`∀ k, eval (block3BaseInit j₀ x₁' a) (lowerA4 k) ≠ 0`, AND for some base `a₀` EVERY `k ≠ r` has
`wronskianSub P ⟨lagW3 (dIdx k r), _⟩ ≠ 0` at `lower4 (block3BaseInit j₀ x₁' a₀) k` (and if `r ≠ j₀`,
`eval (block3BaseInit j₀ x₁' a₀) (lowerA4 r) ≠ 0`), then `eval (fun v ↦ if wt v = 3 then z v else base v) F = 0`
for ALL `z : Fin 4 → K`! -/
private theorem eval_block3UpperProf_sweep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (j₀ r : Fin 5) (x₁' : K) (a₀ : InitialData 4 K)
    (hW : ∀ m : Fin 4,
      eval (fun v : NonTop4 ↦ lower4 (block3BaseInit j₀ x₁' a₀) (r.succAbove m) v.1)
        (wronskianSub P ⟨lagW3 (dIdx (r.succAbove m) r), lagW3_ne_top4V _⟩) ≠ 0)
    (hlow_r : eval (block3BaseInit j₀ x₁' a₀) (lowerA4 (polyFn P) r) ≠ 0)
    (F : MvPolynomial NonTop4 K)
    (hvan : ∀ a : InitialData 4 K,
      (∀ k : Fin 5, eval (block3BaseInit j₀ x₁' a) (lowerA4 (polyFn P) k) ≠ 0) →
      eval (block3UpperProf P j₀ x₁' a r) F = 0) :
    ∀ z : Fin 4 → K,
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          block3BaseInit j₀ x₁' a₀ ⟨Fin.insertNth r true v.1, hw⟩
        else z (lagW3Idx v.1)) F = 0 := by
  -- For each `m : Fin 4`, `exists_update_edgeY5_ratio` gives a single bad value `bad m`!
  have hstep (m : Fin 4) : ∃ bad : K, ∀ zm : K, zm ≠ bad → ∃ t : K,
      eval (update (block3BaseInit j₀ x₁' a₀) (edgeY5 (r.succAbove m) r (Fin.succAbove_ne r m)) t)
        (lowerA4 (polyFn P) (r.succAbove m)) ≠ 0 ∧
      -eval (update (block3BaseInit j₀ x₁' a₀) (edgeY5 (r.succAbove m) r (Fin.succAbove_ne r m)) t)
          (lowerB4 (polyFn P) (r.succAbove m)) /
        eval (update (block3BaseInit j₀ x₁' a₀) (edgeY5 (r.succAbove m) r (Fin.succAbove_ne r m)) t)
          (lowerA4 (polyFn P) (r.succAbove m)) = zm :=
    exists_update_edgeY5_ratio hMA (Fin.succAbove_ne r m) (block3BaseInit j₀ x₁' a₀) (hW m)
  choose bad hbad using hstep
  -- Notice `eval (block3BaseInit j₀ x₁' a₀) (lowerA4 r)` ALSO depends on the 4 `edgeY5 (r.succAbove m) r`!
  -- So instead of fixing `a₀` and worrying that the 4 updates hit `lowerA4 r = 0`, we avoid `lowerA4 r = 0`
  -- by using `CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus` on `MvPolynomial (Fin 4) K`?
  -- Even cleaner: for each `m : Fin 4`, `t ↦ eval (update ... t) (lowerA4 (r.succAbove m))` is linear,
  -- and we just compose the 4 disjoint updates `a(t₀, t₁, t₂, t₃)`!
  -- Wait: if we apply the 4 updates `t₀, t₁, t₂, t₃` to `a₀`, ONLY `lowerA4 r` depends on ALL FOUR `t₀..t₃`,
  -- AND at `(a₀ (edgeY5 ...))`, `lowerA4 r ≠ 0`, so the polynomial `G_r(t₀, t₁, t₂, t₃) := lowerA4 r(a(t)) ≠ 0`!
  -- Expressing `z_m = -(b₁_m t_m + b₀_m) / (a₁_m t_m + a₀_m)` (each a nonconstant Möbius in `t_m`!),
  -- `G_r(t)` is nonzero on an open set of `t ∈ K^4` where ALSO `a₁_m t_m + a₀_m ≠ 0`,
  -- which by 4-variable coordinate-wise `eval_eq_zero_of_eval_eq_zero_on_nonzero_locus` forces `F_z = 0`!
  let e (m : Fin 4) : InitialVertex 4 := edgeY5 (r.succAbove m) r (Fin.succAbove_ne r m)
  have he_inj : Function.Injective e := by
    intro m1 m2 heq
    by_contra hne
    have h1 : (e m1).1 (r.succAbove m1) = false := by
      simp [e, edgeY5_val]
    have h2 : (e m2).1 (r.succAbove m1) = true := by
      simp [e, edgeY5_val, Fin.succAbove_ne r m1, show r.succAbove m1 ≠ r.succAbove m2 from
        fun h ↦ hne (Fin.succAbove_right_injective h)]
    rw [heq] at h1; exact Bool.false_ne_true (h1.symm.trans h2)
  let mkA (t : Fin 4 → K) : InitialData 4 K := fun w ↦
    if w = e 0 then t 0
    else if w = e 1 then t 1
    else if w = e 2 then t 2
    else if w = e 3 then t 3
    else a₀ w
  have he_wt3 (m : Fin 4) : Cube.weight (e m).1 = 3 :=
    edgeY5_weight _ _ _
  have hmkA_base (t : Fin 4 → K) :
      block3BaseInit j₀ x₁' (mkA t) = fun w ↦
        if w = e 0 then t 0
        else if w = e 1 then t 1
        else if w = e 2 then t 2
        else if w = e 3 then t 3
        else block3BaseInit j₀ x₁' a₀ w := by
    funext w
    dsimp only [block3BaseInit, mkA]
    by_cases h0 : w = e 0
    · subst h0; have := he_wt3 0; simp [show Cube.weight (e 0).1 ≠ 2 by omega]
    · by_cases h1 : w = e 1
      · subst h1; have := he_wt3 1; simp [h0, show Cube.weight (e 1).1 ≠ 2 by omega]
      · by_cases h2 : w = e 2
        · subst h2; have := he_wt3 2; simp [h0, h1, show Cube.weight (e 2).1 ≠ 2 by omega]
        · by_cases h3 : w = e 3
          · subst h3; have := he_wt3 3; simp [h0, h1, h2, show Cube.weight (e 3).1 ≠ 2 by omega]
          · simp [h0, h1, h2, h3]
  have hmkA_low (m : Fin 4) (t : Fin 4 → K) :
      (fun v : NonTop4 ↦ lower4 (block3BaseInit j₀ x₁' (mkA t)) (r.succAbove m) v.1) =
        fun v : NonTop4 ↦ lower4 (update (block3BaseInit j₀ x₁' a₀) (e m) (t m)) (r.succAbove m) v.1 := by
    funext v
    have hlt := lower4_of_ne_top (r.succAbove m) v.2
    simp only [lower4, ext0, hlt, dite_true, hmkA_base]
    change (if lowerInitSub (r.succAbove m) v = e 0 then t 0
        else if lowerInitSub (r.succAbove m) v = e 1 then t 1
        else if lowerInitSub (r.succAbove m) v = e 2 then t 2
        else if lowerInitSub (r.succAbove m) v = e 3 then t 3
        else block3BaseInit j₀ x₁' a₀ (lowerInitSub (r.succAbove m) v)) =
      update (block3BaseInit j₀ x₁' a₀) (e m) (t m) (lowerInitSub (r.succAbove m) v)
    have hnot (m' : Fin 4) (hm' : m' ≠ m) : lowerInitSub (r.succAbove m) v ≠ e m' :=
      edgeY5_not_in_lower (Fin.succAbove_ne r m')
        (fun heq ↦ hm' (Fin.succAbove_right_injective heq.symm))
        (Fin.succAbove_ne r m) v
    match m with
    | 0 =>
      by_cases hv : lowerInitSub (r.succAbove 0) v = e 0
      · rw [hv, update_self]; simp
      · rw [update_of_ne hv]; simp [hv, hnot 1 (by decide), hnot 2 (by decide), hnot 3 (by decide)]
    | 1 =>
      by_cases hv : lowerInitSub (r.succAbove 1) v = e 1
      · rw [hv, update_self]; simp [show e 1 ≠ e 0 from fun h ↦ absurd (he_inj h) (by decide)]
      · rw [update_of_ne hv]; simp [hv, hnot 0 (by decide), hnot 2 (by decide), hnot 3 (by decide)]
    | 2 =>
      by_cases hv : lowerInitSub (r.succAbove 2) v = e 2
      · rw [hv, update_self]
        simp [show e 2 ≠ e 0 from fun h ↦ absurd (he_inj h) (by decide),
              show e 2 ≠ e 1 from fun h ↦ absurd (he_inj h) (by decide)]
      · rw [update_of_ne hv]; simp [hv, hnot 0 (by decide), hnot 1 (by decide), hnot 3 (by decide)]
    | 3 =>
      by_cases hv : lowerInitSub (r.succAbove 3) v = e 3
      · rw [hv, update_self]
        simp [show e 3 ≠ e 0 from fun h ↦ absurd (he_inj h) (by decide),
              show e 3 ≠ e 1 from fun h ↦ absurd (he_inj h) (by decide),
              show e 3 ≠ e 2 from fun h ↦ absurd (he_inj h) (by decide)]
      · rw [update_of_ne hv]; simp [hv, hnot 0 (by decide), hnot 1 (by decide), hnot 2 (by decide)]
  have hmkA_up_lt (t : Fin 4 → K) (v : NonTop4) (hw : Cube.weight (Fin.insertNth r true v.1) < 4) :
      block3BaseInit j₀ x₁' (mkA t) ⟨Fin.insertNth r true v.1, hw⟩ =
        block3BaseInit j₀ x₁' a₀ ⟨Fin.insertNth r true v.1, hw⟩ := by
    rw [hmkA_base]
    have hne (m : Fin 4) : (⟨Fin.insertNth r true v.1, hw⟩ : InitialVertex 4) ≠ e m := fun heq ↦ by
      have h1 : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) r = true := by simp
      have h2 : (e m).1 r = false := by simp [e, edgeY5_val]
      have h3 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
      exact (by decide : true ≠ false) (h1.symm.trans (h3.trans h2))
    simp [hne 0, hne 1, hne 2, hne 3]
  -- Define `subT : InitialVertex 4 → MvPolynomial (Fin 4) K` substituting `X m` at `e m`!
  let subT : InitialVertex 4 → MvPolynomial (Fin 4) K := fun w ↦
    if w = e 0 then X 0
    else if w = e 1 then X 1
    else if w = e 2 then X 2
    else if w = e 3 then X 3
    else C (block3BaseInit j₀ x₁' a₀ w)
  have hsubT_ev (t : Fin 4 → K) (R : MvPolynomial (InitialVertex 4) K) :
      eval t (aeval subT R) = eval (block3BaseInit j₀ x₁' (mkA t)) R := by
    rw [eval_aeval_eq]
    refine congrArg (fun g ↦ eval g R) ?_
    funext w; rw [hmkA_base]; dsimp only [subT]; split_ifs <;> simp
  let G_r : MvPolynomial (Fin 4) K := aeval subT (lowerA4 (polyFn P) r)
  have hGr_ne : G_r ≠ 0 := by
    intro h0
    let t₀ : Fin 4 → K := fun m ↦ a₀ (e m)
    have ht₀_eq : mkA t₀ = a₀ := by
      funext w; dsimp only [mkA, t₀]; split_ifs with h0' h1' h2' h3'
      · rw [h0']
      · rw [h1']
      · rw [h2']
      · rw [h3']
      · rfl
    have hev := congrArg (MvPolynomial.eval t₀) h0
    rw [map_zero, hsubT_ev, ht₀_eq] at hev
    exact hlow_r hev
  -- For each `m : Fin 4`, `A_m(X m)` and `B_m(X m)` are linear in `X m` with nonzero Wronskian!
  let A_m (m : Fin 4) : MvPolynomial (Fin 4) K := aeval subT (lowerA4 (polyFn P) (r.succAbove m))
  let B_m (m : Fin 4) : MvPolynomial (Fin 4) K := aeval subT (lowerB4 (polyFn P) (r.succAbove m))
  have hAm_ev (m : Fin 4) (t : Fin 4 → K) :
      eval t (A_m m) = eval (update (block3BaseInit j₀ x₁' a₀) (e m) (t m)) (lowerA4 (polyFn P) (r.succAbove m)) := by
    rw [hsubT_ev, lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
    have hl : (block3BaseInit j₀ x₁' (mkA t) ∘ lowerInitSub (r.succAbove m)) =
        (update (block3BaseInit j₀ x₁' a₀) (e m) (t m) ∘ lowerInitSub (r.succAbove m)) := by
      funext v
      have h1 := congrFun (hmkA_low m t) v
      have hlt := lower4_of_ne_top (r.succAbove m) v.2
      simpa [lower4, ext0, hlt, lowerInitSub, lowerInit] using h1
    rw [hl]
  have hBm_ev (m : Fin 4) (t : Fin 4 → K) :
      eval t (B_m m) = eval (update (block3BaseInit j₀ x₁' a₀) (e m) (t m)) (lowerB4 (polyFn P) (r.succAbove m)) := by
    rw [hsubT_ev, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
    have hl : (block3BaseInit j₀ x₁' (mkA t) ∘ lowerInitSub (r.succAbove m)) =
        (update (block3BaseInit j₀ x₁' a₀) (e m) (t m) ∘ lowerInitSub (r.succAbove m)) := by
      funext v
      have h1 := congrFun (hmkA_low m t) v
      have hlt := lower4_of_ne_top (r.succAbove m) v.2
      simpa [lower4, ext0, hlt, lowerInitSub, lowerInit] using h1
    rw [hl]
  -- Define `Fz : MvPolynomial (Fin 4) K` as `F` restricted to `z = (z₀, z₁, z₂, z₃)`!
  let Fz : MvPolynomial (Fin 4) K :=
    aeval (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
        C (block3BaseInit j₀ x₁' a₀ ⟨Fin.insertNth r true v.1, hw⟩)
      else X (lagW3Idx v.1)) F
  have hFz_ev (z : Fin 4 → K) :
      eval z Fz = eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          block3BaseInit j₀ x₁' a₀ ⟨Fin.insertNth r true v.1, hw⟩
        else z (lagW3Idx v.1)) F := by
    dsimp only [Fz]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ eval g F) (funext fun v ↦ ?_)
    split_ifs <;> simp
  suffices hFz0 : Fz = 0 by
    intro z; rw [← hFz_ev z, hFz0, map_zero]
  -- Clear denominators of `Fz(-B_m/A_m)`: multiply by `∏ m, (A_m m) ^ D`!
  let D : ℕ := Fz.totalDegree
  let H : MvPolynomial (Fin 4) K :=
    ∑ d ∈ Fz.support, C (Fz.coeff d) *
      ∏ m : Fin 4, (-B_m m) ^ d m * (A_m m) ^ (D - d m)
  have hH_ev (t : Fin 4 → K) (hA_nz : ∀ m : Fin 4, eval t (A_m m) ≠ 0) :
      eval t H = (∏ m : Fin 4, (eval t (A_m m)) ^ D) *
        eval (fun m : Fin 4 ↦ -eval t (B_m m) / eval t (A_m m)) Fz := by
    dsimp only [H]
    rw [map_sum]
    conv_rhs => rw [Fz.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial, mul_left_comm,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hdm : d m ≤ D := by
      by_cases hm : m ∈ d.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm).trans
          (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd)
      · simp [Finsupp.notMem_support_iff.mp hm]
    rw [map_mul, map_pow, map_pow, map_neg, div_pow]
    have hpow : (eval t (A_m m)) ^ D = (eval t (A_m m)) ^ (D - d m) * (eval t (A_m m)) ^ d m := by
      rw [← pow_add, Nat.sub_add_cancel hdm]
    rw [hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hA_nz m)), mul_comm]
  have hprod_nz : G_r * ∏ m : Fin 4, A_m m ≠ 0 := by
    refine mul_ne_zero hGr_ne (Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ ?_)
    obtain ⟨t, htA, _⟩ := hbad m (bad m + 1) (by simp)
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ t)) h0
    rw [map_zero, hAm_ev] at hev
    exact htA hev
  have hH0 : H = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_nz fun t ht ↦ ?_
    rw [map_mul, map_prod] at ht
    have hGr_t : eval t G_r ≠ 0 := (mul_ne_zero_iff.mp ht).1
    have hAm_t (m : Fin 4) : eval t (A_m m) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2) m (Finset.mem_univ m)
    rw [hH_ev t hAm_t]
    have hlow_all (k : Fin 5) : eval (block3BaseInit j₀ x₁' (mkA t)) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hkr : k = r
      · subst hkr; rwa [← hsubT_ev]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr
        have := hAm_t m; rwa [← hsubT_ev]
    have hvan_t := hvan (mkA t) hlow_all
    have hprof_eq : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          block3BaseInit j₀ x₁' a₀ ⟨Fin.insertNth r true v.1, hw⟩
        else -eval t (B_m (lagW3Idx v.1)) / eval t (A_m (lagW3Idx v.1))) =
        block3UpperProf P j₀ x₁' (mkA t) r := by
      funext v; dsimp only [block3UpperProf]
      split_ifs with hw
      · exact (hmkA_up_lt t v hw).symm
      · have hw3 : Cube.weight v.1 = 3 := by
          have h1' := Cube.CountingCompletion.weight_insertNth r true v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          simp only [↓reduceIte] at h1'; omega
        have hmiss : missCoord (Fin.insertNth r true v.1) = r.succAbove (lagW3Idx v.1) :=
          missCoord_insertNth_true_of_wt3 r v.1 hw3
        rw [hmiss, hsubT_ev, hsubT_ev]
    rw [hFz_ev, hprof_eq, hvan_t, mul_zero]
  -- Now evaluate `H = 0` at `t` chosen by `hbad` for ANY `z` avoiding `bad`!
  have hFz_avoid : ∀ z : Fin 4 → K, (∀ m : Fin 4, z m ≠ bad m) → eval z Fz = 0 := by
    intro z hz
    have hch (m : Fin 4) := hbad m (z m) (hz m)
    choose t htA htr using hch
    have hev := congrArg (MvPolynomial.eval t) hH0
    rw [map_zero, hH_ev t (fun m ↦ by rw [hAm_ev]; exact htA m)] at hev
    have hprod_t : (∏ m : Fin 4, (eval t (A_m m)) ^ D) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero D (by rw [hAm_ev]; exact htA m)
    have hFz_t := (mul_eq_zero.mp hev).resolve_left hprod_t
    have hzeq : (fun m : Fin 4 ↦ -eval t (B_m m) / eval t (A_m m)) = z := by
      funext m; rw [hAm_ev, hBm_ev]; exact htr m
    rwa [hzeq] at hFz_t
  have hprod_bad : (∏ m : Fin 4, ((X m : MvPolynomial (Fin 4) K) - C (bad m))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ ?_
    have := congrArg (MvPolynomial.eval (fun _ ↦ bad m + 1)) h0
    simp at this
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_bad fun z hz ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  refine hFz_avoid z fun m hzm ↦ ?_
  have hm := hz m (Finset.mem_univ m)
  simp [hzm] at hm

/-! ## 3. Consequence A: `Block3(0)` Nonvanishing Kills ALL of Branch 3A! -/

/-- Helper: `eval (block3Profile 0 x₁' f) R ≠ 0` implies there exists `a : InitialData 4 K` where
the corresponding lower faces on `block3BaseInit 0 x₁' a` all satisfy the nonvanishing! -/
private theorem exists_block3_witness_j0_0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hW0 : ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0)
    {i : Fin 5} (_hi : i ≠ 0)
    (hWi : ∀ m : Fin 4, i.succAbove m ≠ 0 →
      ∃ (x₁' : K) (f : NonTop4 → K),
        eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩) ≠ 0) :
    ∃ (a₀ : InitialData 4 K),
      (∀ k : Fin 5, eval (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) (lowerA4 (polyFn P) k) ≠ 0) ∧
      (∀ m : Fin 4,
        eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) ((0 : Fin 5).succAbove m) v.1)
          (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove m) 0), lagW3_ne_top4V _⟩) ≠ 0) ∧
      (∀ m : Fin 4,
        eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) (i.succAbove m) v.1)
          (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩) ≠ 0) := by
  -- Helper: lift any `(x₁', f)` on `block3Profile 0` to `a : InitialData 4 K` on `lower k` (`k ≠ 0`)!
  have hlift (k : Fin 5) (hk : k ≠ 0) (x₁' : K) (f : NonTop4 → K) :
      ∃ a : InitialData 4 K, a (w2EdgeInit 0 0) = x₁' ∧
        (fun v : NonTop4 ↦ lower4 (a ∘ φBlock3 0) k v.1) = block3Profile 0 x₁' f := by
    let a : InitialData 4 K := fun w ↦
      if w = w2EdgeInit 0 0 then x₁'
      else if hbit : w.1 k = false then f ⟨Fin.removeNth k w.1, by
        intro h4
        have hwt : Cube.weight w.1 = 4 := by
          have := Cube.CountingCompletion.weight_insertNth k false (Fin.removeNth k w.1)
          have heq : Fin.insertNth (α := fun _ ↦ Bool) k false (Fin.removeNth k w.1) = w.1 := by
            rw [← hbit]; exact Fin.insertNth_self_removeNth k w.1
          rw [heq, h4, show Cube.weight top4V = 4 by decide] at this; simpa using this
        have := w.2; omega⟩
      else 0
    refine ⟨a, by simp [a], ?_⟩
    rw [← block3BaseInit_eq_comp_φBlock3 0 a, show a (w2EdgeInit 0 0) = x₁' by simp [a],
      eval_lower_block3BaseInit_eq_block3Profile 0 k hk x₁' a, dIdx_zero_ne k hk]
    funext v; dsimp only [block3Profile]
    split_ifs with hcond
    · rfl
    · have hlt := lower4_of_ne_top k v.2
      simp only [lower4, ext0, hlt, dite_true, a]
      have hne : (⟨Fin.insertNth k false v.1, hlt⟩ : InitialVertex 4) ≠ w2EdgeInit 0 0 := fun heq ↦ by
        have hval : Fin.insertNth (α := fun _ ↦ Bool) k false v.1 = (w2EdgeInit 0 0).1 :=
          congrArg Subtype.val heq
        have hw2 : Cube.weight (Fin.insertNth k false v.1) = 2 := by
          rw [hval]; exact w2EdgeInit_weight 0 0
        have hbit0' : (Fin.insertNth (α := fun _ ↦ Bool) k false v.1) 0 = true := by
          rw [hval]; exact w2EdgeInit_bit 0 0
        have hiff : (Cube.weight (Fin.insertNth k false v.1) = 2 ∧
              (Fin.insertNth (α := fun _ ↦ Bool) k false v.1) 0 = true) ↔
            (Cube.weight v.1 = 2 ∧ v.1 0 = true) := by
          revert k hk v; decide
        exact hcond (hiff.mp ⟨hw2, hbit0'⟩)
      have hbk : (Fin.insertNth (α := fun _ ↦ Bool) k false v.1) k = false := by simp
      simp only [hne, ↓reduceIte, hbk, ↓reduceDIte]
      congr 1; apply Subtype.ext; exact Fin.removeNth_insertNth (α := fun _ ↦ Bool) k false v.1
  have hlift0 (f : NonTop4 → K) :
      ∃ a : InitialData 4 K, (a ∘ (φBlock3 0 ∘ lowerInitSub 0)) = f := by
    let a : InitialData 4 K := fun w ↦
      if hbit : w.1 0 = false then f ⟨Fin.removeNth 0 w.1, by
        intro h4
        have hwt : Cube.weight w.1 = 4 := by
          have := Cube.CountingCompletion.weight_insertNth 0 false (Fin.removeNth 0 w.1)
          have heq : Fin.insertNth (α := fun _ ↦ Bool) 0 false (Fin.removeNth 0 w.1) = w.1 := by
            rw [← hbit]; exact Fin.insertNth_self_removeNth 0 w.1
          rw [heq, h4, show Cube.weight top4V = 4 by decide] at this; simpa using this
        have := w.2; omega⟩
      else 0
    refine ⟨a, ?_⟩
    funext v
    have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 false v.1) 0 = false := by simp
    have hφ : φBlock3 0 (lowerInitSub 0 v) = lowerInitSub 0 v := by
      dsimp only [φBlock3, lowerInitSub, lowerInit]
      exact ite_eq_right (fun hc ↦ (by decide : false ≠ true) (hbit.symm.trans hc.2))
    simp only [Function.comp_apply, hφ]
    dsimp only [a, lowerInitSub, lowerInit]
    rw [dite_eq_left hbit]
    exact congrArg f (Subtype.ext (Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 false v.1))
  have hA_ne_blk : ∃ (x₁' : K) (f' : NonTop4 → K), eval (block3Profile 0 x₁' f') (topASub P) ≠ 0 := by
    rcases hW0 with ⟨x₁', f, hfW⟩
    refine ⟨x₁', ?_⟩
    by_contra hall; push Not at hall
    have hA1 : (topASub P).degreeOf ⟨lagW3 0, lagW3_ne_top4V 0⟩ ≤ 1 :=
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) _
    have h1 := hall (update f ⟨lagW3 0, lagW3_ne_top4V 0⟩ (f ⟨lagW3 0, lagW3_ne_top4V 0⟩ + 1))
    have h0' := hall f
    have hupd : block3Profile 0 x₁' (update f ⟨lagW3 0, lagW3_ne_top4V 0⟩ (f ⟨lagW3 0, lagW3_ne_top4V 0⟩ + 1)) =
        update (block3Profile 0 x₁' f) ⟨lagW3 0, lagW3_ne_top4V 0⟩ (f ⟨lagW3 0, lagW3_ne_top4V 0⟩ + 1) := by
      funext v
      by_cases hv : v = ⟨lagW3 0, lagW3_ne_top4V 0⟩
      · subst hv; have : Cube.weight (lagW3 0) = 3 := weight_lagW3 0
        simp [block3Profile, show Cube.weight (lagW3 0) ≠ 2 by omega]
      · rw [update_of_ne hv]; dsimp only [block3Profile]; rw [update_of_ne hv]
    rw [hupd] at h1
    have hlin1 := eval_update_of_degreeOf_le_one hA1 (block3Profile 0 x₁' f) (f ⟨lagW3 0, lagW3_ne_top4V 0⟩ + 1)
    have hlin0 := eval_update_of_degreeOf_le_one hA1 (block3Profile 0 x₁' f) (block3Profile 0 x₁' f ⟨lagW3 0, lagW3_ne_top4V 0⟩)
    rw [update_eq_self] at hlin0
    have hval : block3Profile 0 x₁' f ⟨lagW3 0, lagW3_ne_top4V 0⟩ = f ⟨lagW3 0, lagW3_ne_top4V 0⟩ := by
      have : Cube.weight (lagW3 0) = 3 := weight_lagW3 0
      simp [block3Profile, show Cube.weight (lagW3 0) ≠ 2 by omega]
    have hpd0 : eval (block3Profile 0 x₁' f) (pderiv ⟨lagW3 0, lagW3_ne_top4V 0⟩ (topASub P)) = 0 := by
      rw [hval] at hlin0; linear_combination h1 - h0' - hlin1 + hlin0
    rw [wronskianSub, map_sub, map_mul, map_mul, hpd0, h0'] at hfW
    simp at hfW
  let P_A (k : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    rename (φBlock3 0) (lowerA4 (polyFn P) k)
  let P_W0 (m : Fin 4) : MvPolynomial (InitialVertex 4) K :=
    rename (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))
      (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove m) 0), lagW3_ne_top4V _⟩)
  have hPA_ne (k : Fin 5) : P_A k ≠ 0 := by
    by_cases hk : k = 0
    · subst hk; intro h0
      obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
      obtain ⟨a, ha⟩ := hlift0 f
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename, lowerA4_eq_rename_topASub h.multiAffine, eval_rename] at hev
      change eval (a ∘ (φBlock3 0 ∘ lowerInitSub 0)) (topASub P) = 0 at hev
      rw [ha] at hev; exact hf hev
    · intro h0
      rcases hA_ne_blk with ⟨x₁', f', hf'⟩
      obtain ⟨a, _, ha_eq⟩ := hlift k hk x₁' f'
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename, lowerA4_eq_rename_topASub h.multiAffine, eval_rename] at hev
      have hcomp : ((a ∘ φBlock3 0) ∘ lowerInitSub k) = block3Profile 0 x₁' f' := by
        rw [← ha_eq]; funext v; simp [lower4, ext0, lower4_of_ne_top k v.2, lowerInitSub, lowerInit]
      rw [hcomp] at hev; exact hf' hev
  have hPW0_ne (m : Fin 4) : P_W0 m ≠ 0 := by
    intro h0
    rcases hW0 with ⟨x₁', f, hfW⟩
    obtain ⟨a, _, ha_eq⟩ := hlift ((0 : Fin 5).succAbove m) (Fin.succAbove_ne 0 m) x₁' f
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_rename] at hev
    have hcomp : (a ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))) = block3Profile 0 x₁' f := by
      rw [← ha_eq]; funext v; simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
    rw [hcomp, dIdx_zero_ne _ (Fin.succAbove_ne 0 m)] at hev
    exact hfW hev
  let P_Wi (m : Fin 4) : MvPolynomial (InitialVertex 4) K :=
    rename (φBlock3 0 ∘ lowerInitSub (i.succAbove m))
      (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩)
  have hPWi_ne (m : Fin 4) : P_Wi m ≠ 0 := by
    intro h0
    by_cases hm0 : i.succAbove m = 0
    · have hWne := wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine
        ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩
      obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr hWne
      obtain ⟨a, ha⟩ := hlift0 f
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename] at hev
      have hcomp : (a ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove m))) = f := by
        rw [hm0]; exact ha
      rw [hcomp] at hev; exact hf hev
    · rcases hWi m hm0 with ⟨x₁', f, hfW⟩
      obtain ⟨a, _, ha_eq⟩ := hlift (i.succAbove m) hm0 x₁' f
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename] at hev
      have hcomp : (a ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove m))) = block3Profile 0 x₁' f := by
        rw [← ha_eq]; funext v; simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
      rw [hcomp] at hev; exact hfW hev
  let ProdAll : MvPolynomial (InitialVertex 4) K :=
    (∏ k : Fin 5, P_A k) * (∏ m : Fin 4, P_W0 m) * (∏ m : Fin 4, P_Wi m)
  have hProd_ne : ProdAll ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hPA_ne k)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hPW0_ne m))
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hPWi_ne m)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProd_ne
  simp only [ProdAll, map_mul, map_prod] at ha₀
  have h1 := (mul_ne_zero_iff.mp ha₀).1
  have h2 := (mul_ne_zero_iff.mp ha₀).2
  have h11 := (mul_ne_zero_iff.mp h1).1
  have h12 := (mul_ne_zero_iff.mp h1).2
  refine ⟨a₀, ?_, ?_, ?_⟩
  · intro k
    have hk := (Finset.prod_ne_zero_iff.mp h11) k (Finset.mem_univ k)
    rwa [block3BaseInit_eq_comp_φBlock3, ← eval_rename]
  · intro m
    have hm := (Finset.prod_ne_zero_iff.mp h12) m (Finset.mem_univ m)
    rw [block3BaseInit_eq_comp_φBlock3]
    have hfn : (fun v : NonTop4 ↦ lower4 (a₀ ∘ φBlock3 0) ((0 : Fin 5).succAbove m) v.1) =
        a₀ ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m)) := by
      funext v; simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
    rwa [hfn, ← eval_rename]
  · intro m
    have hm := (Finset.prod_ne_zero_iff.mp h2) m (Finset.mem_univ m)
    rw [block3BaseInit_eq_comp_φBlock3]
    have hfn : (fun v : NonTop4 ↦ lower4 (a₀ ∘ φBlock3 0) (i.succAbove m) v.1) =
        a₀ ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove m)) := by
      funext v; simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
    rwa [hfn, ← eval_rename]

/-- Cleared polynomial version of `eval (block3UpperProf P j₀ (a (w2EdgeInit j₀ 0)) a r) R`:
for any multiaffine `R : MvPolynomial NonTop4 K`, defines `clearedBlock3Upper P j₀ r R` in
`MvPolynomial (InitialVertex 4) K` whose evaluation at `a` equals
`(∏ k ∈ univ.erase r, eval (a ∘ φBlock3 j₀) (lowerA4 k)) * eval (block3UpperProf ...) R`! -/
def clearedBlock3Upper (P : MvPolynomial (Vertex 4) K) (j₀ r : Fin 5) (R : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ R.support, C (R.coeff d) *
    ∏ v : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
        X (φBlock3 j₀ ⟨Fin.insertNth r true v.1, hw⟩) ^ d v
      else
        let k := missCoord (Fin.insertNth r true v.1)
        if d v = 0 then rename (φBlock3 j₀) (lowerA4 (polyFn P) k)
        else -rename (φBlock3 j₀) (lowerB4 (polyFn P) k)

private theorem eval_clearedBlock3Upper {P : MvPolynomial (Vertex 4) K}
    (j₀ r : Fin 5) (R : MvPolynomial NonTop4 K) (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1)
    (a : InitialData 4 K)
    (hlow_nz : ∀ k : Fin 5, eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedBlock3Upper P j₀ r R) =
      (∏ k ∈ Finset.univ.erase r, eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) k)) *
        eval (block3UpperProf P j₀ (a (w2EdgeInit j₀ 0)) a r) R := by
  have hprod_bij : (∏ k ∈ Finset.univ.erase r, eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) k)) =
      ∏ v : NonTop4, if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
        else eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4)]
    have h1 : ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4),
        (if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
          else eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [h1, one_mul]
    have hstep1 : (∏ k ∈ Finset.univ.erase r, eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) k)) =
        ∏ s : Fin 4, eval (block3BaseInit j₀ (a (w2EdgeInit j₀ 0)) a) (lowerA4 (polyFn P) (r.succAbove s)) := by
      symm
      refine Finset.prod_bij (fun (s : Fin 4) _ ↦ r.succAbove s)
        (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
      intro k hk; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
      exact ⟨s, Finset.mem_univ s, rfl⟩
    rw [hstep1]
    refine Finset.prod_bij (fun (s : Fin 4) _ ↦ ⟨lagW3 s, lagW3_ne_top4V s⟩) ?_ ?_ ?_ ?_
    · intro s _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have hwt : Cube.weight (Fin.insertNth r true (lagW3 s)) = 4 := by
        simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
      omega
    · intro s1 _ s2 _ heq
      exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) s1 s2 (congrArg Subtype.val heq)
    · intro v hv
      have hge : ¬ Cube.weight (Fin.insertNth r true v.1) < 4 := (Finset.mem_filter.mp hv).2
      have hw3 : Cube.weight v.1 = 3 := by
        have h1' := Cube.CountingCompletion.weight_insertNth r true v.1
        have hle := Cube.CountingCompletion.weight_le v.1
        have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
        simp only [↓reduceIte] at h1'; omega
      refine ⟨lagW3Idx v.1, Finset.mem_univ _, Subtype.ext ?_⟩
      exact (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
    · intro s _
      dsimp only
      have hwt : Cube.weight (Fin.insertNth r true (lagW3 s)) = 4 := by
        simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
      have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 s)) < 4 := by omega
      rw [ite_eq_right hnotlt]
      have hmiss : missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s :=
        (by decide : ∀ (r : Fin 5) (s : Fin 4), missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s) r s
      rw [hmiss]
  dsimp only [clearedBlock3Upper]
  rw [map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod, eval_monomial, mul_left_comm, hprod_bij,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hdv : d v ≤ 1 := (monomial_le_degreeOf v hd).trans (hR v)
  by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
  · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul, map_pow, eval_X, block3UpperProf,
      block3BaseInit_eq_comp_φBlock3, Function.comp_apply]
  · simp only [hw, ↓reduceDIte, ↓reduceIte, block3UpperProf]
    interval_cases hdve : d v
    · simp [eval_rename, block3BaseInit_eq_comp_φBlock3]
    · simp only [pow_one, Nat.reduceEqDiff, ↓reduceIte, map_neg, eval_rename,
        ← block3BaseInit_eq_comp_φBlock3]
      exact (mul_div_cancel₀ _ (hlow_nz _)).symm

/-- **Consequence A (`branch3A_false_of_block3_wronskian`):**
Over ANY infinite field `K`, for ANY `AllDegCandidate P` in `InRegimeI1 P`:
if `W_{lagW3 0}(P) ≠ 0` on `Block3(0)` and at least one of `W_{lagW3 1}(P), W_{lagW3 3}(P)`
is nonzero on `Block3(0)`, then `a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂` for ALL
`m₁, m₂ : Fin 4` (completely closing Branch 3A!)! -/
theorem branch3A_prop_of_block3_wronskian [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hW0 : ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0)
    (hWi : (∃ (x₁' : K) (f : NonTop4 → K),
        eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩) ≠ 0) ∨
      (∃ (x₁' : K) (f : NonTop4 → K),
        eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 3, lagW3_ne_top4V 3⟩) ≠ 0))
    (m₁ m₂ : Fin 4) :
    a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂ := by
  have hWi' : ∃ (i : Fin 5) (hi : i ≠ 0),
      ∀ m : Fin 4, i.succAbove m ≠ 0 →
        ∃ (x₁' : K) (f : NonTop4 → K),
          eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩) ≠ 0 := by
    rcases hWi with h1 | h3
    · refine ⟨1, by decide, fun m hm ↦ ?_⟩
      have hd : dIdx ((1 : Fin 5).succAbove m) 1 = 1 := by revert m hm; decide
      rwa [hd]
    · refine ⟨4, by decide, fun m hm ↦ ?_⟩
      have hd : dIdx ((4 : Fin 5).succAbove m) 4 = 3 := by revert m hm; decide
      rwa [hd]
  rcases hWi' with ⟨i, hi, hWi''⟩
  obtain ⟨a₀, hlow_a₀, hW_up0, hW_upi⟩ := exists_block3_witness_j0_0 h hW0 hi hWi''
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Step 1: Show `clearedBlock3Upper P 0 i (topASub P) ≠ 0 ∨ clearedBlock3Upper P 0 i (topBSub P) ≠ 0`!
  -- Actually `clearedBlock3Upper P 0 i (topASub P) ≠ 0` directly via `eval_block3UpperProf_sweep`!
  have hupA_ne : clearedBlock3Upper P 0 i (topASub P) ≠ 0 := by
    intro h0
    have hAne : topASub P ≠ 0 := (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
    -- For ANY `a` with `hlow_nz`, `eval (block3UpperProf ...) (topASub P) = 0`!
    -- Apply `eval_block3UpperProf_sweep` at EVERY `a` near `a₀`!
    -- Even better: vary `W₀, W₁, W₂` of `upper i` too, via `hW_upi`!
    -- Actually `clearedBlock3Upper P 0 i (topASub P) = 0` means for ALL `a` with `∀ k, lowerA4 k ≠ 0`,
    -- `eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a i) (topASub P) = 0`!
    -- Pick a witness `(x₀, u, w, y)` where `topASub P ≠ 0`?
    -- Use `CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus` on `topASub P`:
    -- Fix ANY `g : NonTop4 → K` where `∀ k ≠ i`, `wronskianSub` is nonzero?
    -- Wait: we can define `a_g` agreeing with `g` on `upper i`'s `(W₀, W₁, W₂)` and with `a₀` elsewhere!
    -- Wait: changing `upper i`'s `(W₀, W₁, W₂)` changes `lower k` (`k ≠ i`), so instead:
    -- just note that `a ↦ eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a i) (topASub P)` vanishes on the
    -- open set where `∀ k, lowerA4 k ≠ 0` AND `∀ m, W_m(lower (i.succAbove m)) ≠ 0`!
    -- By `eval_block3UpperProf_sweep`, on that open set `eval (base(a), z) (topASub P) = 0` for ALL `z : Fin 4 → K`!
    -- Now let `Q : MvPolynomial NonTop4 K := topASub P`, and for ANY fixed `z : Fin 4 → K`,
    -- `Qz(a) := eval (base_i(a), z) (topASub P)` is a polynomial in `a : InitialData 4 K` that vanishes on a
    -- nonempty Zariski-open set of `InitialData 4 K` (containing `a₀`!), hence `Qz = 0` for ALL `a`!
    -- Since `(a ∘ φBlock3 0)` on `upper i`'s 11 non-W3 vertices IS INJECTIVE (ONLY `w_{0, i}` is in `upper i`
    -- and it maps to `w2EdgeInit 0 0`, which is NOT in `upper i` unless `i = 1` — and even for `i = 1`,
    -- `w2EdgeInit 0 0 = w_{0, 1}` IS the unique `w_{0, i}` edge of `upper i`!!), `base_i(a)` hits EVERY
    -- 11-tuple `(W₀, W₁, W₂)`!!
    have hupper_i_inj : Function.Injective (fun v : {v : NonTop4 // Cube.weight (Fin.insertNth i true v.1) < 4} ↦
        φBlock3 0 ⟨Fin.insertNth i true v.1.1, v.2⟩) :=
      φBlock3_upper_inj i hi
    have hbase_surj (g : NonTop4 → K) : ∃ a : InitialData 4 K,
        ∀ v : NonTop4, ∀ hw : Cube.weight (Fin.insertNth i true v.1) < 4,
          block3BaseInit 0 (a (w2EdgeInit 0 0)) a ⟨Fin.insertNth i true v.1, hw⟩ = g v := by
      let S := {v : NonTop4 // Cube.weight (Fin.insertNth i true v.1) < 4}
      let emb : S → InitialVertex 4 := fun v ↦ φBlock3 0 ⟨Fin.insertNth i true v.1.1, v.2⟩
      let a : InitialData 4 K := fun w ↦
        if hex : ∃ v : S, emb v = w then g hex.choose.1 else 0
      refine ⟨a, fun v hw ↦ ?_⟩
      rw [block3BaseInit_eq_comp_φBlock3]
      change a (emb ⟨v, hw⟩) = g v
      have hex : ∃ u : S, emb u = emb ⟨v, hw⟩ := ⟨⟨v, hw⟩, rfl⟩
      simp only [a, hex, ↓reduceDIte]
      have heq := hupper_i_inj hex.choose_spec
      exact congrArg (fun u : S ↦ g u.1) heq
    -- Now for EVERY `z : Fin 4 → K`, prove `∀ g : NonTop4 → K, eval (wt=3 ? z : g) (topASub P) = 0`!
    have hProd_open : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) *
        (∏ m : Fin 4, rename (φBlock3 0 ∘ lowerInitSub (i.succAbove m))
          (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩)) ≠ 0 := by
      intro h0'
      have hev := congrArg (MvPolynomial.eval a₀) h0'
      rw [map_zero, map_mul, map_prod, map_prod] at hev
      have h1 : (∏ k : Fin 5, eval a₀ (rename (φBlock3 0) (lowerA4 (polyFn P) k))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k
      have h2 : (∏ m : Fin 4, eval a₀ (rename (φBlock3 0 ∘ lowerInitSub (i.succAbove m))
          (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
          rw [eval_rename]
          have hfn : (a₀ ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove m))) =
              fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) (i.succAbove m) v.1 := by
            funext v; rw [block3BaseInit_eq_comp_φBlock3]
            simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
          rw [hfn]; exact hW_upi m
      exact mul_ne_zero h1 h2 hev
    have hall_z (z : Fin 4 → K) :
        aeval (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
            X (φBlock3 0 ⟨Fin.insertNth i true v.1, hw⟩)
          else C (z (lagW3Idx v.1))) (topASub P) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProd_open fun a ha ↦ ?_
      rw [map_mul, map_prod, map_prod] at ha
      have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
        have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1) k (Finset.mem_univ k)
        rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
      have hW_a (m : Fin 4) :
          eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (i.succAbove m) v.1)
            (wronskianSub P ⟨lagW3 (dIdx (i.succAbove m) i), lagW3_ne_top4V _⟩) ≠ 0 := by
        have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) m (Finset.mem_univ m)
        rw [eval_rename] at hm
        have hfn : (a ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove m))) =
            fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (i.succAbove m) v.1 := by
          funext v; rw [block3BaseInit_eq_comp_φBlock3]
          simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
        rwa [← hfn]
      have hvan_x : ∀ a' : InitialData 4 K,
          (∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a') (lowerA4 (polyFn P) k) ≠ 0) →
          eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' i) (topASub P) = 0 := by
        intro a' ha'
        let a'' : InitialData 4 K := update a' (w2EdgeInit 0 0) (a (w2EdgeInit 0 0))
        have hbase_eq : block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'' =
            block3BaseInit 0 (a (w2EdgeInit 0 0)) a' := by
          funext w; dsimp only [block3BaseInit, a'']
          simp only [update_self]
          by_cases hcond : Cube.weight w.1 = 2 ∧ w.1 0 = true
          · simp [hcond]
          · have hne : w ≠ w2EdgeInit 0 0 := fun heq ↦
              hcond ⟨heq ▸ w2EdgeInit_weight 0 0, heq ▸ w2EdgeInit_bit 0 0⟩
            simp [hcond, update_of_ne hne]
        have hlow'' : ∀ k : Fin 5, eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k) ≠ 0 := by
          intro k; rw [hbase_eq]; exact ha' k
        have hev0 := congrArg (MvPolynomial.eval a'') h0
        rw [map_zero, eval_clearedBlock3Upper 0 i (topASub P) hAdeg a'' hlow''] at hev0
        have hprod_ne : (∏ k ∈ Finset.univ.erase i, eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow'' k
        have hup0 := (mul_eq_zero.mp hev0).resolve_left hprod_ne
        have hpeq : block3UpperProf P 0 (a'' (w2EdgeInit 0 0)) a'' i =
            block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' i := by
          funext v; simp only [block3UpperProf, hbase_eq]
        rwa [hpeq] at hup0
      have hsweep := eval_block3UpperProf_sweep h.multiAffine 0 i (a (w2EdgeInit 0 0)) a hW_a (hlow_a i)
        (topASub P) hvan_x z
      rw [eval_aeval_eq]
      refine (congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) ?_).trans hsweep
      funext v; split_ifs with hw
      · rw [eval_X, block3BaseInit_eq_comp_φBlock3]; rfl
      · rw [eval_C]
    -- Now `topASub P` vanishes on ALL of `K^15` -> contradicts `topASub P ≠ 0`!
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAne
    obtain ⟨a, ha⟩ := hbase_surj g
    have hev := congrArg (MvPolynomial.eval a) (hall_z (fun m ↦ g ⟨lagW3 m, lagW3_ne_top4V m⟩))
    rw [map_zero, eval_aeval_eq] at hev
    have hgeq : (fun v : NonTop4 ↦
        eval a (if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
          X (φBlock3 0 ⟨Fin.insertNth i true v.1, hw⟩)
        else C (g ⟨lagW3 (lagW3Idx v.1), lagW3_ne_top4V _⟩))) = g := by
      funext v; split_ifs with hw
      · rw [eval_X, ← ha v hw, block3BaseInit_eq_comp_φBlock3]; rfl
      · rw [eval_C]
        have hw3 : Cube.weight v.1 = 3 := by
          have h1' := Cube.CountingCompletion.weight_insertNth i true v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          simp only [↓reduceIte] at h1'; omega
        congr 1; apply Subtype.ext
        exact (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
    rw [hgeq] at hev; exact hg hev
  -- Step 2: By `delta_crossPoly4_zero` for `m₁` and `m₂`, the cleared determinant vanishes on ALL `a`
  -- with `∀ k, lowerA4 k ≠ 0`, hence as a polynomial in `MvPolynomial (InitialVertex 4) K`!
  let D_up0 : MvPolynomial (InitialVertex 4) K :=
    clearedBlock3Upper P 0 0 (pderiv (w1Sub m₁) (topASub P)) *
      clearedBlock3Upper P 0 0 (pderiv (w1Sub m₂) (topBSub P)) -
    clearedBlock3Upper P 0 0 (pderiv (w1Sub m₁) (topBSub P)) *
      clearedBlock3Upper P 0 0 (pderiv (w1Sub m₂) (topASub P))
  have hD_mul_A : D_up0 * clearedBlock3Upper P 0 i (topASub P) = 0 := by
    have hlow_prod : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval a₀) h0
      rw [map_zero, map_prod] at hev
      exact (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k) hev
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hlow_prod fun a ha ↦ ?_
    rw [map_prod] at ha
    have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
      have hk := (Finset.prod_ne_zero_iff.mp ha) k (Finset.mem_univ k)
      rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
    have h1 := delta_crossPoly4_zero h hI1 0 i (a (w2EdgeInit 0 0)) a hlow_a m₁
    have h2 := delta_crossPoly4_zero h hI1 0 i (a (w2EdgeInit 0 0)) a hlow_a m₂
    have hpdA_deg (m : Fin 4) : ∀ v : NonTop4, (pderiv (w1Sub m) (topASub P)).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_pderiv_le' (w1Sub m) v _).trans (hAdeg v)
    have hpdB_deg (m : Fin 4) : ∀ v : NonTop4, (pderiv (w1Sub m) (topBSub P)).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_pderiv_le' (w1Sub m) v _).trans (hBdeg v)
    dsimp only [D_up0]
    rw [map_mul, map_sub, map_mul, map_mul,
      eval_clearedBlock3Upper 0 0 _ (hpdA_deg m₁) a hlow_a,
      eval_clearedBlock3Upper 0 0 _ (hpdB_deg m₂) a hlow_a,
      eval_clearedBlock3Upper 0 0 _ (hpdB_deg m₁) a hlow_a,
      eval_clearedBlock3Upper 0 0 _ (hpdA_deg m₂) a hlow_a,
      eval_clearedBlock3Upper 0 i _ hAdeg a hlow_a]
    let c0 := ∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k)
    let ci := ∏ k ∈ Finset.univ.erase i, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k)
    -- `a1_{m₁} B_i = b1_{m₁} A_i` and `a1_{m₂} B_i = b1_{m₂} A_i` -> `(a1_{m₁} b1_{m₂} - b1_{m₁} a1_{m₂}) A_i = 0`!
    -- Wait: `(a1_{m₁} B_i - b1_{m₁} A_i) * a1_{m₂} - (a1_{m₂} B_i - b1_{m₂} A_i) * a1_{m₁} = (b1_{m₂} a1_{m₁} - b1_{m₁} a1_{m₂}) A_i`!
    linear_combination (c0 * c0 * ci) * (
      eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a 0) (pderiv (w1Sub m₂) (topASub P)) * h1 -
      eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a 0) (pderiv (w1Sub m₁) (topASub P)) * h2)
  have hD0 : D_up0 = 0 := (mul_eq_zero.mp hD_mul_A).resolve_right hupA_ne
  -- Step 3: Sweep `Z_{-0}` over ALL of `K^4` via `eval_block3UpperProf_sweep` on `upper 0`!
  -- Notice `upper 0` has `W₀ = u₀`, `W₁ = x₁'⁴`, `W₂ = y^{(0)}` (ALL 8 vars FREE and INJECTIVE under `φBlock3 0`!)
  -- and `W₃ = Z_{-0}`!
  let Det4 : MvPolynomial NonTop4 K :=
    pderiv (w1Sub m₁) (topASub P) * pderiv (w1Sub m₂) (topBSub P) -
    pderiv (w1Sub m₁) (topBSub P) * pderiv (w1Sub m₂) (topASub P)
  have hProd_up0 : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) *
      (∏ m : Fin 4, rename (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))
        (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove m) 0), lagW3_ne_top4V _⟩)) ≠ 0 := by
    intro h0'
    have hev := congrArg (MvPolynomial.eval a₀) h0'
    rw [map_zero, map_mul, map_prod, map_prod] at hev
    have h1 : (∏ k : Fin 5, eval a₀ (rename (φBlock3 0) (lowerA4 (polyFn P) k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k
    have h2 : (∏ m : Fin 4, eval a₀ (rename (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))
        (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove m) 0), lagW3_ne_top4V _⟩))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
        rw [eval_rename]
        have hfn : (a₀ ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))) =
            fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) ((0 : Fin 5).succAbove m) v.1 := by
          funext v; rw [block3BaseInit_eq_comp_φBlock3]
          simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
        rw [hfn]; exact hW_up0 m
    exact mul_ne_zero h1 h2 hev
  have hall_z0 (z : Fin 4 → K) :
      aeval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          X (φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩)
        else C (z (lagW3Idx v.1))) Det4 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProd_up0 fun a ha ↦ ?_
    rw [map_mul, map_prod, map_prod] at ha
    have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
      have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1) k (Finset.mem_univ k)
      rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
    have hW_a (m : Fin 4) :
        eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) ((0 : Fin 5).succAbove m) v.1)
          (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove m) 0), lagW3_ne_top4V _⟩) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) m (Finset.mem_univ m)
      rw [eval_rename] at hm
      have hfn : (a ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove m))) =
          fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) ((0 : Fin 5).succAbove m) v.1 := by
        funext v; rw [block3BaseInit_eq_comp_φBlock3]
        simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
      rwa [← hfn]
    have hvan_x : ∀ a' : InitialData 4 K,
        (∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a') (lowerA4 (polyFn P) k) ≠ 0) →
        eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' 0) Det4 = 0 := by
      intro a' ha'
      let a'' : InitialData 4 K := update a' (w2EdgeInit 0 0) (a (w2EdgeInit 0 0))
      have hbase_eq : block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'' =
          block3BaseInit 0 (a (w2EdgeInit 0 0)) a' := by
        funext w; dsimp only [block3BaseInit, a'']; simp only [update_self]
        by_cases hcond : Cube.weight w.1 = 2 ∧ w.1 0 = true
        · simp [hcond]
        · have hne : w ≠ w2EdgeInit 0 0 := fun heq ↦
            hcond ⟨heq ▸ w2EdgeInit_weight 0 0, heq ▸ w2EdgeInit_bit 0 0⟩
          simp [hcond, update_of_ne hne]
      have hlow'' (k : Fin 5) : eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k) ≠ 0 := by
        rw [hbase_eq]; exact ha' k
      have hpdA_deg (m : Fin 4) : ∀ v : NonTop4, (pderiv (w1Sub m) (topASub P)).degreeOf v ≤ 1 := fun v ↦
        (degreeOf_pderiv_le' (w1Sub m) v _).trans (hAdeg v)
      have hpdB_deg (m : Fin 4) : ∀ v : NonTop4, (pderiv (w1Sub m) (topBSub P)).degreeOf v ≤ 1 := fun v ↦
        (degreeOf_pderiv_le' (w1Sub m) v _).trans (hBdeg v)
      have hev0 := congrArg (MvPolynomial.eval a'') hD0
      rw [map_zero] at hev0
      dsimp only [D_up0] at hev0
      rw [map_sub, map_mul, map_mul,
        eval_clearedBlock3Upper 0 0 _ (hpdA_deg m₁) a'' hlow'',
        eval_clearedBlock3Upper 0 0 _ (hpdB_deg m₂) a'' hlow'',
        eval_clearedBlock3Upper 0 0 _ (hpdB_deg m₁) a'' hlow'',
        eval_clearedBlock3Upper 0 0 _ (hpdA_deg m₂) a'' hlow''] at hev0
      let c0 := ∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k)
      have hc0_ne : c0 * c0 ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow'' k)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow'' k)
      have hmul0 : (c0 * c0) * eval (block3UpperProf P 0 (a'' (w2EdgeInit 0 0)) a'' 0) Det4 = 0 := by
        dsimp only [Det4, c0]; rw [map_sub, map_mul, map_mul]; linear_combination hev0
      have hdet0 := (mul_eq_zero.mp hmul0).resolve_left hc0_ne
      have hpeq : block3UpperProf P 0 (a'' (w2EdgeInit 0 0)) a'' 0 =
          block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' 0 := by
        funext v; simp only [block3UpperProf, hbase_eq]
      rwa [hpeq] at hdet0
    have hsweep := eval_block3UpperProf_sweep h.multiAffine 0 0 (a (w2EdgeInit 0 0)) a hW_a (hlow_a 0)
      Det4 hvan_x z
    rw [eval_aeval_eq]
    refine (congrArg (fun g ↦ MvPolynomial.eval g Det4) ?_).trans hsweep
    funext v; split_ifs with hw
    · rw [eval_X, block3BaseInit_eq_comp_φBlock3]; rfl
    · rw [eval_C]
  -- Evaluate `hall_z0` at `a` encoding any `(x₀, x₁, w, z)` to conclude `a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂`!
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K) ≠ 0) fun pt _ ↦ ?_)
  let x₀ : K := pt (Sum.inl 0)
  let x₁ : K := pt (Sum.inl 1)
  let w : Fin 6 → K := fun s ↦ pt (Sum.inr (Sum.inl s))
  let z : Fin 4 → K := fun m ↦ pt (Sum.inr (Sum.inr m))
  have hpt_eq : pt = w1DiagPt x₀ x₁ w z := by
    funext s; rcases s with i | (s | m)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  let a : InitialData 4 K := fun u ↦
    if Cube.weight u.1 = 1 ∧ u.1 0 = true then x₀
    else if Cube.weight u.1 = 2 ∧ u.1 0 = true then x₁
    else if Cube.weight u.1 = 3 ∧ u.1 0 = true then w (lagW2Idx (Fin.removeNth 0 u.1))
    else 0
  have hev := congrArg (MvPolynomial.eval a) (hall_z0 z)
  rw [map_zero, eval_aeval_eq] at hev
  have hprof_w1 : (fun v : NonTop4 ↦
      eval a (if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
        X (φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩)
      else C (z (lagW3Idx v.1)))) = w1DiagProfile x₀ x₁ w z := by
    funext v
    have hwt := weight_insertNth_true 0 v.1
    have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := by simp
    dsimp only [w1DiagProfile]
    by_cases hw0 : Cube.weight v.1 = 0
    · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
      have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ := by
        dsimp only [φBlock3]; exact ite_eq_right (fun hc ↦ by omega)
      rw [dite_eq_left hlt, eval_X, ite_eq_left hw0, hφ]
      dsimp only [a]; exact ite_eq_left ⟨by omega, hbit⟩
    · by_cases hw1 : Cube.weight v.1 = 1
      · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
        have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = w2EdgeInit 0 0 := by
          dsimp only [φBlock3]; exact ite_eq_left ⟨by omega, hbit⟩
        rw [dite_eq_left hlt, eval_X, ite_eq_right hw0, ite_eq_left hw1, hφ]
        dsimp only [a]
        have h2 := w2EdgeInit_weight 0 0
        have hb := w2EdgeInit_bit 0 0
        rw [ite_eq_right (fun hc ↦ by omega), ite_eq_left ⟨h2, hb⟩]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
          have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ := by
            dsimp only [φBlock3]; exact ite_eq_right (fun hc ↦ by omega)
          rw [dite_eq_left hlt, eval_X, ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2, hφ]
          dsimp only [a]
          rw [ite_eq_right (fun hc ↦ by omega), ite_eq_right (fun hc ↦ by omega), ite_eq_left ⟨by omega, hbit⟩]
          exact congrArg (fun x ↦ w (lagW2Idx x)) (Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 true v.1)
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hnotlt : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
          rw [dite_eq_right hnotlt, eval_C, ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2]
  rw [hprof_w1] at hev
  rw [hpt_eq, map_sub, map_mul, map_mul, eval_a1Poly, eval_b1Poly, eval_b1Poly, eval_a1Poly]
  simpa only [Det4, map_sub, map_mul] using hev

/-! ## 4. Consequence B: In Branch 3B, `Block3(0)` Nonvanishing Forces `dep_y0` (via `i=1`) and `dep_y3` (via `i=4`)! -/

private theorem branch3B_w0_vanish_on_upper_i [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    {i : Fin 5} (hi : i ≠ 0) (m : Fin 4)
    (hprop_y : ∀ (pt : Fin 2 ⊕ Fin 6 ⊕ Fin 4 → K) (t : K),
      eval (update pt (Sum.inr (Sum.inr (dIdx 0 i))) t) (b1Poly P m) * eval pt (a1Poly P m) =
      eval pt (b1Poly P m) * eval (update pt (Sum.inr (Sum.inr (dIdx 0 i))) t) (a1Poly P m))
    (a : InitialData 4 K)
    (hlow_a : ∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0)
    (ha1_nz : eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a 0) (pderiv (w1Sub m) (topASub P)) ≠ 0)
    (hW_low0 : eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) 0 v.1)
      (wronskianSub P ⟨lagW3 (dIdx 0 i), lagW3_ne_top4V (dIdx 0 i)⟩) ≠ 0) :
    eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a i)
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
  classical
  set ySlot : Fin 4 := dIdx 0 i
  set x₁' : K := a (w2EdgeInit 0 0)
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  let e₀ : InitialVertex 4 := edgeY5 0 i hi.symm
  have he₀_not_up0 (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) :
      (⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩ : InitialVertex 4) ≠ e₀ := fun heq ↦ by
    have h1 : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := by simp
    have h2 : e₀.1 0 = false := by simp [e₀, edgeY5_val]
    exact (by decide : true ≠ false) (h1.symm.trans ((congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq).trans h2))
  have he₀_not_upi (v : NonTop4) (hw : Cube.weight (Fin.insertNth i true v.1) < 4) :
      (⟨Fin.insertNth i true v.1, hw⟩ : InitialVertex 4) ≠ e₀ := fun heq ↦ by
    have h1 : (Fin.insertNth (α := fun _ ↦ Bool) i true v.1) i = true := by simp
    have h2 : e₀.1 i = false := by simp [e₀, edgeY5_val]
    exact (by decide : true ≠ false) (h1.symm.trans ((congrArg (fun w : InitialVertex 4 ↦ w.1 i) heq).trans h2))
  have he₀_not_low (k : Fin 5) (hk0 : k ≠ 0) (hki : k ≠ i) (v : NonTop4) :
      lowerInitSub k v ≠ e₀ := edgeY5_not_in_lower hi.symm hk0 hki v
  have hup0_is_w1Diag :
      ∃ (x₀ : K) (w : Fin 6 → K) (z : Fin 4 → K),
        block3UpperProf P 0 x₁' a 0 = w1DiagProfile x₀ x₁' w z := by
    refine ⟨a ⟨Fin.insertNth 0 true (fun _ ↦ false), by decide⟩,
      fun s ↦ a ⟨Fin.insertNth 0 true (lagW2 s), by
        have hw := weight_insertNth_true 0 (lagW2 s)
        have hw2 : Cube.weight (lagW2 s) = 2 := weight_lagW2 s
        omega⟩,
      fun s ↦ -eval (block3BaseInit 0 x₁' a) (lowerB4 (polyFn P) ((0 : Fin 5).succAbove s)) /
        eval (block3BaseInit 0 x₁' a) (lowerA4 (polyFn P) ((0 : Fin 5).succAbove s)),
      ?_⟩
    funext v; dsimp only [block3UpperProf, w1DiagProfile]
    have hwt := weight_insertNth_true 0 v.1
    have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := by simp
    by_cases hw0 : Cube.weight v.1 = 0
    · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
      have hv0 : v.1 = fun _ ↦ false := (by decide : ∀ w : Vertex 4, Cube.weight w = 0 → w = fun _ ↦ false) v.1 hw0
      rw [dite_eq_left hlt, ite_eq_left hw0]
      dsimp only [block3BaseInit]
      rw [ite_eq_right (fun hc ↦ by omega)]
      exact congrArg a (Subtype.ext (congrArg (Fin.insertNth (α := fun _ ↦ Bool) 0 true) hv0))
    · by_cases hw1 : Cube.weight v.1 = 1
      · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
        rw [dite_eq_left hlt, ite_eq_right hw0, ite_eq_left hw1]
        dsimp only [block3BaseInit]
        exact ite_eq_left ⟨by omega, hbit⟩
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
          have hv2 : lagW2 (lagW2Idx v.1) = v.1 :=
            (by decide : ∀ w : Vertex 4, Cube.weight w = 2 → lagW2 (lagW2Idx w) = w) v.1 hw2
          rw [dite_eq_left hlt, ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2]
          dsimp only [block3BaseInit]
          rw [ite_eq_right (fun hc ↦ by omega)]
          exact congrArg a (Subtype.ext (congrArg (Fin.insertNth (α := fun _ ↦ Bool) 0 true) hv2.symm))
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hnotlt : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
          have hmiss : missCoord (Fin.insertNth (0 : Fin 5) true v.1) = (0 : Fin 5).succAbove (lagW3Idx v.1) :=
            missCoord_insertNth_true_of_wt3 0 v.1 hw3
          rw [dite_eq_right hnotlt, ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2, hmiss]
  obtain ⟨bad0, hbad0⟩ := exists_update_edgeY5_ratio h.multiAffine hi.symm (block3BaseInit 0 x₁' a) hW_low0
  let z0_cur : K := -eval (block3BaseInit 0 x₁' a) (lowerB4 (polyFn P) 0) /
    eval (block3BaseInit 0 x₁' a) (lowerA4 (polyFn P) 0)
  let fA0 : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w))
    (lowerA4 (polyFn P) 0)
  let fAi : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w))
    (lowerA4 (polyFn P) i)
  let fB0 : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w))
    (lowerB4 (polyFn P) 0)
  have hpoly_ev (R : MvPolynomial (InitialVertex 4) K) (t : K) :
      (aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w)) R).eval t =
        eval (update (block3BaseInit 0 x₁' a) e₀ t) R := by
    have hev : (aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w)) R).eval t =
        eval (fun w ↦ (if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w)).eval t) R := by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    rw [hev]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    by_cases hw : w = e₀
    · subst hw; simp
    · simp [hw]
  have hfA0_ne : fA0 ≠ 0 := fun h0 ↦ hlow_a 0 (by
    have := congrArg (Polynomial.eval (block3BaseInit 0 x₁' a e₀)) h0
    rw [Polynomial.eval_zero, hpoly_ev, update_eq_self] at this; exact this)
  have hfAi_ne : fAi ≠ 0 := fun h0 ↦ hlow_a i (by
    have := congrArg (Polynomial.eval (block3BaseInit 0 x₁' a e₀)) h0
    rw [Polynomial.eval_zero, hpoly_ev, update_eq_self] at this; exact this)
  let fDiff : Polynomial K := fB0 + Polynomial.C z0_cur * fA0
  have hfDiff_ne : fDiff ≠ 0 := by
    intro h0
    obtain ⟨z1, -, hz1⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
      ({bad0, z0_cur} : Set K).toFinite).nonempty
    have hz1_bad : z1 ≠ bad0 := fun heq ↦ hz1 (by simp [heq])
    have hz1_cur : z1 ≠ z0_cur := fun heq ↦ hz1 (by simp [heq])
    obtain ⟨t1, htA1, htr1⟩ := hbad0 z1 hz1_bad
    have hev := congrArg (Polynomial.eval t1) h0
    rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hpoly_ev, hpoly_ev] at hev
    have hB1 : eval (update (block3BaseInit 0 x₁' a) e₀ t1) (lowerB4 (polyFn P) 0) =
        -z1 * eval (update (block3BaseInit 0 x₁' a) e₀ t1) (lowerA4 (polyFn P) 0) := by
      have := (div_eq_iff htA1).mp htr1
      linear_combination -this
    rw [hB1] at hev
    have hmul : (z0_cur - z1) * eval (update (block3BaseInit 0 x₁' a) e₀ t1) (lowerA4 (polyFn P) 0) = 0 := by
      linear_combination hev
    exact hz1_cur (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right htA1)).symm
  have hdelta_a := delta_crossPoly4_zero h hI1 0 i x₁' a hlow_a m
  obtain ⟨x₀, w6, z4, hup0_eq⟩ := hup0_is_w1Diag
  let fA1' : Polynomial K :=
    Polynomial.C (eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topASub P))) * fAi +
    Polynomial.C (eval (block3UpperProf P 0 x₁' a 0) (pderiv ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ (pderiv (w1Sub m) (topASub P)))) *
      (-aeval (fun w : InitialVertex 4 ↦ if w = e₀ then Polynomial.X else Polynomial.C (block3BaseInit 0 x₁' a w))
        (lowerB4 (polyFn P) i) -
       Polynomial.C (block3UpperProf P 0 x₁' a 0 ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) * fAi)
  have hpd_A_deg : (pderiv (w1Sub m) (topASub P)).degreeOf ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ ≤ 1 :=
    (degreeOf_pderiv_le' (w1Sub m) _ _).trans (hAdeg _)
  have hA1'_ev (t' : K) (ht'_Ai : eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i) ≠ 0) :
      fA1'.eval t' = eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i) *
        eval (update (block3UpperProf P 0 x₁' a 0) ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩
          (-eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerB4 (polyFn P) i) /
            eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i)))
          (pderiv (w1Sub m) (topASub P)) := by
    let zi_t := -eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerB4 (polyFn P) i) /
      eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i)
    have hlin1 := eval_update_of_degreeOf_le_one hpd_A_deg (block3UpperProf P 0 x₁' a 0) zi_t
    have hlin0 := eval_update_of_degreeOf_le_one hpd_A_deg (block3UpperProf P 0 x₁' a 0)
      (block3UpperProf P 0 x₁' a 0 ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩)
    rw [update_eq_self] at hlin0
    have hdiff : eval (update (block3UpperProf P 0 x₁' a 0) ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ zi_t)
          (pderiv (w1Sub m) (topASub P)) =
        eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topASub P)) +
        (zi_t - block3UpperProf P 0 x₁' a 0 ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) *
          eval (block3UpperProf P 0 x₁' a 0) (pderiv ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ (pderiv (w1Sub m) (topASub P))) := by
      linear_combination hlin1 - hlin0
    dsimp only [fA1']
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_C, hpoly_ev, hpoly_ev, hdiff]
    have hmul_zi : eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i) * zi_t =
        -eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerB4 (polyFn P) i) := by
      dsimp only [zi_t]; rw [mul_div_cancel₀ _ ht'_Ai]
    linear_combination -eval (block3UpperProf P 0 x₁' a 0)
      (pderiv ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ (pderiv (w1Sub m) (topASub P))) * hmul_zi
  have hnotlt_ySlot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 ySlot)) < 4 := by
    have := weight_insertNth_true_lagW3 0 ySlot; omega
  have hmiss_ySlot : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 ySlot)) = i := by
    have h1 := (by decide : ∀ s : Fin 4, missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 s)) = (0 : Fin 5).succAbove s) ySlot
    exact h1.trans (succAbove_zero_dIdx i hi)
  have hnotlt_i0 : ¬ Cube.weight (Fin.insertNth i true (lagW3 0)) < 4 := by
    have := weight_insertNth_true_lagW3 i 0; omega
  have hmiss_i0 : missCoord (Fin.insertNth i true (lagW3 0)) = 0 := by
    have h1 := (by decide : ∀ (r : Fin 5) (s : Fin 4), missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s) i 0
    exact h1.trans (succAbove_zero_of_ne i hi)
  have hfA1'_ne : fA1' ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (block3BaseInit 0 x₁' a e₀)) h0
    rw [Polynomial.eval_zero, hA1'_ev _ (by rw [update_eq_self]; exact hlow_a i), update_eq_self] at hev
    have hzi_self : -eval (block3BaseInit 0 x₁' a) (lowerB4 (polyFn P) i) /
        eval (block3BaseInit 0 x₁' a) (lowerA4 (polyFn P) i) =
        block3UpperProf P 0 x₁' a 0 ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ := by
      dsimp only [block3UpperProf]
      rw [dite_eq_right hnotlt_ySlot, hmiss_ySlot]
    rw [hzi_self, update_eq_self] at hev
    exact mul_ne_zero (hlow_a i) ha1_nz hev
  by_contra hW_ne
  let bad4 : Set K := (fA0.roots.toFinset : Set K) ∪ (fAi.roots.toFinset : Set K) ∪
    (fDiff.roots.toFinset : Set K) ∪ (fA1'.roots.toFinset : Set K)
  have hbad4_fin : bad4.Finite :=
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  obtain ⟨t', -, ht'⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbad4_fin).nonempty
  have htA0' : fA0.eval t' ≠ 0 := fun h0 ↦ ht' (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfA0_ne).mpr h0))))))
  have htAi' : fAi.eval t' ≠ 0 := fun h0 ↦ ht' (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _
    (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfAi_ne).mpr h0))))))
  have htDiff' : fDiff.eval t' ≠ 0 := fun h0 ↦ ht' (Set.mem_union_left _ (Set.mem_union_right _
    (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfDiff_ne).mpr h0)))))
  have htA1' : fA1'.eval t' ≠ 0 := fun h0 ↦ ht' (Set.mem_union_right _
    (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfA1'_ne).mpr h0))))
  let a2 : InitialData 4 K := update a e₀ t'
  have ha2_base : block3BaseInit 0 x₁' a2 = update (block3BaseInit 0 x₁' a) e₀ t' :=
    block3BaseInit_update_edgeY5 0 0 i hi.symm x₁' a t'
  have hlow_a2 (k : Fin 5) : eval (block3BaseInit 0 x₁' a2) (lowerA4 (polyFn P) k) ≠ 0 := by
    rw [ha2_base]
    by_cases hk0 : k = 0
    · rw [hk0, ← hpoly_ev (lowerA4 (polyFn P) 0) t']; exact htA0'
    · by_cases hki : k = i
      · rw [hki, ← hpoly_ev (lowerA4 (polyFn P) i) t']; exact htAi'
      · have heq : (update (block3BaseInit 0 x₁' a) e₀ t' ∘ lowerInitSub k) =
            (block3BaseInit 0 x₁' a ∘ lowerInitSub k) := by
          funext v; simp [update_of_ne (he₀_not_low k hk0 hki v)]
        rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename, heq, ← eval_rename,
          ← lowerA4_eq_rename_topASub h.multiAffine]; exact hlow_a k
  have hda2 := delta_crossPoly4_zero h hI1 0 i x₁' a2 hlow_a2 m
  let zi2 : K := -eval (block3BaseInit 0 x₁' a2) (lowerB4 (polyFn P) i) /
    eval (block3BaseInit 0 x₁' a2) (lowerA4 (polyFn P) i)
  let z02 : K := -eval (block3BaseInit 0 x₁' a2) (lowerB4 (polyFn P) 0) /
    eval (block3BaseInit 0 x₁' a2) (lowerA4 (polyFn P) 0)
  have hz02_ne : z02 ≠ z0_cur := fun heq ↦ htDiff' (by
    have htA0'' : eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) 0) ≠ 0 := by
      rw [← hpoly_ev (lowerA4 (polyFn P) 0) t']; exact htA0'
    have h1 : -eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerB4 (polyFn P) 0) /
        eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) 0) = z0_cur := by
      simpa [z02, ha2_base] using heq
    have h2 := (div_eq_iff htA0'').mp h1
    dsimp only [fDiff]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hpoly_ev (lowerB4 (polyFn P) 0) t', hpoly_ev (lowerA4 (polyFn P) 0) t']; linear_combination -h2)
  have hup0_a2 : block3UpperProf P 0 x₁' a2 0 =
      update (block3UpperProf P 0 x₁' a 0) ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ zi2 := by
    funext v
    by_cases hv : v = ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩
    · subst hv; rw [update_self]; dsimp only [block3UpperProf]; rw [dite_eq_right hnotlt_ySlot, hmiss_ySlot]
    · rw [update_of_ne hv]; dsimp only [block3UpperProf]; split_ifs with hw
      · rw [ha2_base, update_of_ne (he₀_not_up0 v hw)]
      · have hwt3 : Cube.weight v.1 = 3 := by
          have h1' := weight_insertNth_true 0 v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hmiss := missCoord_insertNth_true_of_wt3 0 v.1 hwt3
        have hk_ne_0 : missCoord (Fin.insertNth (0 : Fin 5) true v.1) ≠ 0 := by
          rw [hmiss]; exact Fin.succAbove_ne 0 _
        have hk_ne_i : missCoord (Fin.insertNth (0 : Fin 5) true v.1) ≠ i := by
          intro hmi
          have hidx_eq : lagW3Idx v.1 = ySlot :=
            Fin.succAbove_right_injective ((hmiss.symm.trans hmi).trans (succAbove_zero_dIdx i hi).symm)
          have hv3 : lagW3 (lagW3Idx v.1) = v.1 :=
            (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hwt3
          exact hv (Subtype.ext (by rw [← hv3, hidx_eq]))
        set k := missCoord (Fin.insertNth (0 : Fin 5) true v.1)
        have hcomp : (block3BaseInit 0 x₁' a2 ∘ lowerInitSub k) = (block3BaseInit 0 x₁' a ∘ lowerInitSub k) := by
          funext u; rw [ha2_base]; exact update_of_ne (he₀_not_low k hk_ne_0 hk_ne_i u) _ _
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, hcomp, ← eval_rename, ← eval_rename,
          ← lowerA4_eq_rename_topASub h.multiAffine, ← lowerB4_eq_rename_topBSub h.multiAffine]
  have hupi_a2 : block3UpperProf P 0 x₁' a2 i =
      update (block3UpperProf P 0 x₁' a i) ⟨lagW3 0, lagW3_ne_top4V 0⟩ z02 := by
    funext v
    by_cases hv : v = ⟨lagW3 0, lagW3_ne_top4V 0⟩
    · subst hv; rw [update_self]; dsimp only [block3UpperProf]; rw [dite_eq_right hnotlt_i0, hmiss_i0]
    · rw [update_of_ne hv]; dsimp only [block3UpperProf]; split_ifs with hw
      · rw [ha2_base, update_of_ne (he₀_not_upi v hw)]
      · have hwt3 : Cube.weight v.1 = 3 := by
          have h1' := weight_insertNth_true i v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hmiss := missCoord_insertNth_true_of_wt3 i v.1 hwt3
        have hk_ne_i : missCoord (Fin.insertNth i true v.1) ≠ i := by
          rw [hmiss]; exact Fin.succAbove_ne i _
        have hk_ne_0 : missCoord (Fin.insertNth i true v.1) ≠ 0 := by
          intro hm0
          have hidx_eq : lagW3Idx v.1 = 0 :=
            Fin.succAbove_right_injective ((hmiss.symm.trans hm0).trans (succAbove_zero_of_ne i hi).symm)
          have hv3 : lagW3 (lagW3Idx v.1) = v.1 :=
            (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hwt3
          exact hv (Subtype.ext (by rw [← hv3, hidx_eq]))
        set k := missCoord (Fin.insertNth i true v.1)
        have hcomp : (block3BaseInit 0 x₁' a2 ∘ lowerInitSub k) = (block3BaseInit 0 x₁' a ∘ lowerInitSub k) := by
          funext u; rw [ha2_base]; exact update_of_ne (he₀_not_low k hk_ne_0 hk_ne_i u) _ _
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, hcomp, ← eval_rename, ← eval_rename,
          ← lowerA4_eq_rename_topASub h.multiAffine, ← lowerB4_eq_rename_topBSub h.multiAffine]
  have ha1_a2_ne : eval (block3UpperProf P 0 x₁' a2 0) (pderiv (w1Sub m) (topASub P)) ≠ 0 := by
    have htAi'' : eval (update (block3BaseInit 0 x₁' a) e₀ t') (lowerA4 (polyFn P) i) ≠ 0 := by
      rw [← hpoly_ev (lowerA4 (polyFn P) i) t']; exact htAi'
    have hev := hA1'_ev t' htAi''
    rw [hev] at htA1'
    have hright := right_ne_zero_of_mul htA1'
    simpa only [hup0_a2, zi2, ha2_base] using hright
  have hprop_a2 : eval (block3UpperProf P 0 x₁' a2 0) (pderiv (w1Sub m) (topBSub P)) *
        eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topASub P)) =
      eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topBSub P)) *
        eval (block3UpperProf P 0 x₁' a2 0) (pderiv (w1Sub m) (topASub P)) := by
    have hp := hprop_y (w1DiagPt x₀ x₁' w6 z4) zi2
    have hupd_pt : update (w1DiagPt x₀ x₁' w6 z4) (Sum.inr (Sum.inr ySlot)) zi2 =
        w1DiagPt x₀ x₁' w6 (update z4 ySlot zi2) := by
      funext s; rcases s with j | (s | s)
      · rw [update_of_ne (fun h ↦ by cases h)]; rfl
      · rw [update_of_ne (fun h ↦ by cases h)]; rfl
      · by_cases hs : s = ySlot
        · subst hs; rw [update_self]; dsimp only [w1DiagPt, Sum.elim_inr]; rw [update_self]
        · rw [update_of_ne (fun h ↦ hs (Sum.inr.inj (Sum.inr.inj h)))]; dsimp only [w1DiagPt, Sum.elim_inr]; rw [update_of_ne hs]
    rw [hupd_pt, eval_a1Poly, eval_b1Poly, eval_a1Poly, eval_b1Poly] at hp
    have hupd_prof : w1DiagProfile x₀ x₁' w6 (update z4 ySlot zi2) =
        update (w1DiagProfile x₀ x₁' w6 z4) ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ zi2 := by
      funext v
      by_cases hv : v = ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩
      · subst hv; rw [update_self]; dsimp only [w1DiagProfile]
        have hw3 : Cube.weight (lagW3 ySlot) = 3 := weight_lagW3 ySlot
        have hidx : lagW3Idx (lagW3 ySlot) = ySlot :=
          (by decide : ∀ s : Fin 4, lagW3Idx (lagW3 s) = s) ySlot
        simp [hw3, hidx]
      · rw [update_of_ne hv]; dsimp only [w1DiagProfile]; split_ifs with h0 h1 h2
        · rfl
        · rfl
        · rfl
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hne : lagW3Idx v.1 ≠ ySlot := fun heq ↦ hv (Subtype.ext (by
            have := (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
            rw [← this, heq]))
          rw [update_of_ne hne]
    rw [hupd_prof, ← hup0_eq, ← hup0_a2] at hp; exact hp
  have hAB_eq : eval (block3UpperProf P 0 x₁' a i) (topASub P) * eval (block3UpperProf P 0 x₁' a2 i) (topBSub P) =
      eval (block3UpperProf P 0 x₁' a i) (topBSub P) * eval (block3UpperProf P 0 x₁' a2 i) (topASub P) := by
    have hmul : (eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topASub P)) *
          eval (block3UpperProf P 0 x₁' a2 0) (pderiv (w1Sub m) (topASub P))) *
        (eval (block3UpperProf P 0 x₁' a i) (topASub P) * eval (block3UpperProf P 0 x₁' a2 i) (topBSub P) -
         eval (block3UpperProf P 0 x₁' a i) (topBSub P) * eval (block3UpperProf P 0 x₁' a2 i) (topASub P)) = 0 := by
      linear_combination
        eval (block3UpperProf P 0 x₁' a 0) (pderiv (w1Sub m) (topASub P)) *
          eval (block3UpperProf P 0 x₁' a i) (topASub P) * hda2 -
        eval (block3UpperProf P 0 x₁' a2 0) (pderiv (w1Sub m) (topASub P)) *
          eval (block3UpperProf P 0 x₁' a2 i) (topASub P) * hdelta_a +
        eval (block3UpperProf P 0 x₁' a i) (topASub P) *
          eval (block3UpperProf P 0 x₁' a2 i) (topASub P) * hprop_a2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha1_nz ha1_a2_ne))
  rw [hupi_a2] at hAB_eq
  have hA_upd := eval_update_of_degreeOf_le_one (hAdeg ⟨lagW3 0, lagW3_ne_top4V 0⟩) (block3UpperProf P 0 x₁' a i) z02
  have hA_self := eval_update_of_degreeOf_le_one (hAdeg ⟨lagW3 0, lagW3_ne_top4V 0⟩) (block3UpperProf P 0 x₁' a i)
    (block3UpperProf P 0 x₁' a i ⟨lagW3 0, lagW3_ne_top4V 0⟩)
  rw [update_eq_self] at hA_self
  have hB_upd := eval_update_of_degreeOf_le_one (hBdeg ⟨lagW3 0, lagW3_ne_top4V 0⟩) (block3UpperProf P 0 x₁' a i) z02
  have hB_self := eval_update_of_degreeOf_le_one (hBdeg ⟨lagW3 0, lagW3_ne_top4V 0⟩) (block3UpperProf P 0 x₁' a i)
    (block3UpperProf P 0 x₁' a i ⟨lagW3 0, lagW3_ne_top4V 0⟩)
  rw [update_eq_self] at hB_self
  have hcur_eq : block3UpperProf P 0 x₁' a i ⟨lagW3 0, lagW3_ne_top4V 0⟩ = z0_cur := by
    dsimp only [block3UpperProf, z0_cur]
    rw [dite_eq_right hnotlt_i0, hmiss_i0]
  have hW_mul : (z02 - z0_cur) * eval (block3UpperProf P 0 x₁' a i)
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rw [hcur_eq] at hA_self hB_self
    linear_combination -hAB_eq +
      eval (block3UpperProf P 0 x₁' a i) (topASub P) * (hB_upd - hB_self) -
      eval (block3UpperProf P 0 x₁' a i) (topBSub P) * (hA_upd - hA_self)
  exact hW_ne ((mul_eq_zero.mp hW_mul).resolve_left (sub_ne_zero.mpr hz02_ne))

/-- Unified helper: for ANY `i : Fin 5` with `i ≠ 0` (so `dIdx 0 i` ranges over ALL `Fin 4`!),
if `W_{lagW3 s}(P) ≠ 0` on `Block3(0)` for all `s : Fin 4`, then for EVERY `m : Fin 4` with
`a1Poly P m ≠ 0`, `b1Poly P m / a1Poly P m` MUST depend on `y_{dIdx 0 i}`! -/
theorem branch3B_dep_y_of_block3_wronskian [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hWall : ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0)
    {i : Fin 5} (hi : i ≠ 0)
    (m : Fin 4) (hm_ne : a1Poly P m ≠ 0) :
    pderiv (Sum.inr (Sum.inr (dIdx 0 i))) (b1Poly P m) * a1Poly P m -
      b1Poly P m * pderiv (Sum.inr (Sum.inr (dIdx 0 i))) (a1Poly P m) ≠ 0 := by
  classical
  intro hW_y_zero
  set ySlot : Fin 4 := dIdx 0 i
  obtain ⟨a₀, hlow_a₀, hW_up0, hW_upi⟩ := exists_block3_witness_j0_0 h (hWall 0) hi (fun _ _ ↦ hWall _)
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Step 1: `a1Poly P m` and `b1Poly P m` have degree ≤ 1 in `ySlot`!
  have hdeg_ySlot (Q : MvPolynomial NonTop4 K) (hQ : ∀ v : NonTop4, Q.degreeOf v ≤ 1) :
      (aeval (w1DiagMap (K := K)) Q).degreeOf (Sum.inr (Sum.inr ySlot)) ≤ 1 := by
    have hQ1 : Q.degreeOf ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ ≤ 1 := hQ _
    have hnot (R : MvPolynomial NonTop4 K) (hR : ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ ∉ R.vars) :
        (aeval (w1DiagMap (K := K)) R).degreeOf (Sum.inr (Sum.inr ySlot)) = 0 := by
      have hmap_deg (v : NonTop4) (hne : v ≠ ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) :
          (w1DiagMap (K := K) v).degreeOf (Sum.inr (Sum.inr ySlot)) = 0 := by
        dsimp only [w1DiagMap]
        split_ifs with h0 h1 h2
        · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
        · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
        · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hidx_ne : lagW3Idx v.1 ≠ ySlot := fun heq ↦ hne (Subtype.ext (by
            have := (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
            rw [← this, heq]))
          exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ hidx_ne (Sum.inr.inj (Sum.inr.inj h)).symm)
      rw [R.as_sum, map_sum]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_))
      rw [aeval_monomial, algebraMap_eq]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      have hprod_deg : (d.prod fun v e ↦ (w1DiagMap (K := K) v) ^ e).degreeOf (Sum.inr (Sum.inr ySlot)) ≤
          ∑ v ∈ d.support, ((w1DiagMap (K := K) v) ^ d v).degreeOf (Sum.inr (Sum.inr ySlot)) :=
        degreeOf_prod_le _ _ _
      have hsum0 : (∑ v ∈ d.support, ((w1DiagMap (K := K) v) ^ d v).degreeOf (Sum.inr (Sum.inr ySlot))) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hne : v ≠ ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩ := fun heq ↦
            hR ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)
          exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [hmap_deg v hne, mul_zero]))
      rw [hsum0] at hprod_deg; exact hprod_deg
    have hsplit := eq_X_mul_pderiv_add_evalZeroVar hQ1
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul]
    have hX : aeval (w1DiagMap (K := K)) (X (R := K) ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) =
        X (Sum.inr (Sum.inr ySlot)) := by
      have hw3 : Cube.weight (lagW3 ySlot) = 3 := weight_lagW3 ySlot
      have hidx : lagW3Idx (lagW3 ySlot) = ySlot :=
        (by decide : ∀ s : Fin 4, lagW3Idx (lagW3 s) = s) ySlot
      simp [w1DiagMap, hw3, hidx]
    rw [hX]
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_X_self, hnot _ (notMem_vars_pderiv_of_degreeOf_le_one hQ1)]
    · rw [hnot _ (notMem_vars_evalZeroVar _ Q)]; exact Nat.zero_le 1
  have ham_deg : (a1Poly P m).degreeOf (Sum.inr (Sum.inr ySlot)) ≤ 1 :=
    hdeg_ySlot _ (fun v ↦ (degreeOf_pderiv_le' (w1Sub m) v _).trans (hAdeg v))
  have hbm_deg : (b1Poly P m).degreeOf (Sum.inr (Sum.inr ySlot)) ≤ 1 :=
    hdeg_ySlot _ (fun v ↦ (degreeOf_pderiv_le' (w1Sub m) v _).trans (hBdeg v))
  have hprop_y (pt : Fin 2 ⊕ Fin 6 ⊕ Fin 4 → K) (t : K) :
      eval (update pt (Sum.inr (Sum.inr ySlot)) t) (b1Poly P m) * eval pt (a1Poly P m) =
      eval pt (b1Poly P m) * eval (update pt (Sum.inr (Sum.inr ySlot)) t) (a1Poly P m) := by
    have hA1 := eval_update_of_degreeOf_le_one ham_deg pt t
    have hA0 := eval_update_of_degreeOf_le_one ham_deg pt (pt (Sum.inr (Sum.inr ySlot)))
    rw [update_eq_self] at hA0
    have hB1 := eval_update_of_degreeOf_le_one hbm_deg pt t
    have hB0 := eval_update_of_degreeOf_le_one hbm_deg pt (pt (Sum.inr (Sum.inr ySlot)))
    rw [update_eq_self] at hB0
    have hW := congrArg (MvPolynomial.eval pt) hW_y_zero
    rw [map_zero, map_sub, map_mul, map_mul] at hW
    linear_combination (t - pt (Sum.inr (Sum.inr ySlot))) * hW +
      eval pt (a1Poly P m) * (hB1 - hB0) - eval pt (b1Poly P m) * (hA1 - hA0)
  -- Step 2: Notice `clearedBlock3Upper P 0 0 (pderiv (w1Sub m) (topASub P)) ≠ 0` by `eval_block3UpperProf_sweep`!
  have ha1_up0_ne : clearedBlock3Upper P 0 0 (pderiv (w1Sub m) (topASub P)) ≠ 0 := by
    intro h0
    have hpdA_deg : ∀ v : NonTop4, (pderiv (w1Sub m) (topASub P)).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_pderiv_le' (w1Sub m) v _).trans (hAdeg v)
    have hProd_up0 : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) *
        (∏ s : Fin 4, rename (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove s))
          (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove s) 0), lagW3_ne_top4V _⟩)) ≠ 0 := by
      intro h0'
      have hev := congrArg (MvPolynomial.eval a₀) h0'
      rw [map_zero, map_mul, map_prod, map_prod] at hev
      have h1 : (∏ k : Fin 5, eval a₀ (rename (φBlock3 0) (lowerA4 (polyFn P) k))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k
      have h2 : (∏ s : Fin 4, eval a₀ (rename (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove s))
          (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove s) 0), lagW3_ne_top4V _⟩))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ by
          rw [eval_rename]
          have hfn : (a₀ ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove s))) =
              fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) ((0 : Fin 5).succAbove s) v.1 := by
            funext v; rw [block3BaseInit_eq_comp_φBlock3]
            simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
          rw [hfn]; exact hW_up0 s
      exact mul_ne_zero h1 h2 hev
    have hall_z0 (z : Fin 4 → K) :
        aeval (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
            X (φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩)
          else C (z (lagW3Idx v.1))) (pderiv (w1Sub m) (topASub P)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProd_up0 fun a ha ↦ ?_
      rw [map_mul, map_prod, map_prod] at ha
      have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
        have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1) k (Finset.mem_univ k)
        rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
      have hW_a (s : Fin 4) :
          eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) ((0 : Fin 5).succAbove s) v.1)
            (wronskianSub P ⟨lagW3 (dIdx ((0 : Fin 5).succAbove s) 0), lagW3_ne_top4V _⟩) ≠ 0 := by
        have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) s (Finset.mem_univ s)
        rw [eval_rename] at hm
        have hfn : (a ∘ (φBlock3 0 ∘ lowerInitSub ((0 : Fin 5).succAbove s))) =
            fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) ((0 : Fin 5).succAbove s) v.1 := by
          funext v; rw [block3BaseInit_eq_comp_φBlock3]
          simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
        rwa [← hfn]
      have hvan_x : ∀ a' : InitialData 4 K,
          (∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a') (lowerA4 (polyFn P) k) ≠ 0) →
          eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' 0) (pderiv (w1Sub m) (topASub P)) = 0 := by
        intro a' ha'
        let a'' : InitialData 4 K := update a' (w2EdgeInit 0 0) (a (w2EdgeInit 0 0))
        have hbase_eq : block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'' =
            block3BaseInit 0 (a (w2EdgeInit 0 0)) a' := by
          funext w; dsimp only [block3BaseInit, a'']; simp only [update_self]
          by_cases hcond : Cube.weight w.1 = 2 ∧ w.1 0 = true
          · simp [hcond]
          · have hne : w ≠ w2EdgeInit 0 0 := fun heq ↦
              hcond ⟨heq ▸ w2EdgeInit_weight 0 0, heq ▸ w2EdgeInit_bit 0 0⟩
            simp [hcond, update_of_ne hne]
        have hlow'' (k : Fin 5) : eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k) ≠ 0 := by
          rw [hbase_eq]; exact ha' k
        have hev0 := congrArg (MvPolynomial.eval a'') h0
        rw [map_zero, eval_clearedBlock3Upper 0 0 _ hpdA_deg a'' hlow''] at hev0
        have hc0_ne : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow'' k
        have hup0 := (mul_eq_zero.mp hev0).resolve_left hc0_ne
        have hpeq : block3UpperProf P 0 (a'' (w2EdgeInit 0 0)) a'' 0 =
            block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' 0 := by
          funext v; simp only [block3UpperProf, hbase_eq]
        rwa [hpeq] at hup0
      have hsweep := eval_block3UpperProf_sweep h.multiAffine 0 0 (a (w2EdgeInit 0 0)) a hW_a (hlow_a 0)
        (pderiv (w1Sub m) (topASub P)) hvan_x z
      rw [eval_aeval_eq]
      refine (congrArg (fun g ↦ MvPolynomial.eval g (pderiv (w1Sub m) (topASub P))) ?_).trans hsweep
      funext v; split_ifs with hw
      · rw [eval_X, block3BaseInit_eq_comp_φBlock3]; rfl
      · rw [eval_C]
    obtain ⟨pt, hpt⟩ := CubeType.exists_eval_ne_zero_iff.mpr hm_ne
    let x₀ : K := pt (Sum.inl 0)
    let x₁ : K := pt (Sum.inl 1)
    let w : Fin 6 → K := fun s ↦ pt (Sum.inr (Sum.inl s))
    let z : Fin 4 → K := fun s ↦ pt (Sum.inr (Sum.inr s))
    have hpt_eq : pt = w1DiagPt x₀ x₁ w z := by
      funext s; rcases s with j | (s | s)
      · fin_cases j <;> rfl
      · rfl
      · rfl
    let a : InitialData 4 K := fun u ↦
      if Cube.weight u.1 = 1 ∧ u.1 0 = true then x₀
      else if Cube.weight u.1 = 2 ∧ u.1 0 = true then x₁
      else if Cube.weight u.1 = 3 ∧ u.1 0 = true then w (lagW2Idx (Fin.removeNth 0 u.1))
      else 0
    have hev := congrArg (MvPolynomial.eval a) (hall_z0 z)
    rw [map_zero, eval_aeval_eq] at hev
    have hprof_w1 : (fun v : NonTop4 ↦
        eval a (if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          X (φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩)
        else C (z (lagW3Idx v.1)))) = w1DiagProfile x₀ x₁ w z := by
      funext v
      have hwt := weight_insertNth_true 0 v.1
      have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 true v.1) 0 = true := by simp
      dsimp only [w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
        have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ := by
          dsimp only [φBlock3]; exact ite_eq_right (fun hc ↦ by omega)
        rw [dite_eq_left hlt, eval_X, ite_eq_left hw0, hφ]
        dsimp only [a]; exact ite_eq_left ⟨by omega, hbit⟩
      · by_cases hw1 : Cube.weight v.1 = 1
        · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
          have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = w2EdgeInit 0 0 := by
            dsimp only [φBlock3]; exact ite_eq_left ⟨by omega, hbit⟩
          rw [dite_eq_left hlt, eval_X, ite_eq_right hw0, ite_eq_left hw1, hφ]
          dsimp only [a]
          have h2 := w2EdgeInit_weight 0 0
          have hb := w2EdgeInit_bit 0 0
          rw [ite_eq_right (fun hc ↦ by omega), ite_eq_left ⟨h2, hb⟩]
        · by_cases hw2 : Cube.weight v.1 = 2
          · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
            have hφ : φBlock3 0 ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ = ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ := by
              dsimp only [φBlock3]; exact ite_eq_right (fun hc ↦ by omega)
            rw [dite_eq_left hlt, eval_X, ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2, hφ]
            dsimp only [a]
            rw [ite_eq_right (fun hc ↦ by omega), ite_eq_right (fun hc ↦ by omega), ite_eq_left ⟨by omega, hbit⟩]
            exact congrArg (fun x ↦ w (lagW2Idx x)) (Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 true v.1)
          · have hw3 : Cube.weight v.1 = 3 := by
              have hle := Cube.CountingCompletion.weight_le v.1
              have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hnotlt : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by omega
            rw [dite_eq_right hnotlt, eval_C, ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2]
    rw [hprof_w1] at hev
    rw [hpt_eq, eval_a1Poly] at hpt; exact hpt hev
  -- Step 3: Apply `branch3B_w0_vanish_on_upper_i`!
  have hW_upi_van : ∀ a : InitialData 4 K,
      (∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0) →
      eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a 0) (pderiv (w1Sub m) (topASub P)) ≠ 0 →
      eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) 0 v.1)
        (wronskianSub P ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) ≠ 0 →
      eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a i)
        (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 :=
    fun a hlow_a ha1_nz hW_low0 ↦
      branch3B_w0_vanish_on_upper_i h hI1 hi m hprop_y a hlow_a ha1_nz hW_low0
  -- Step 4: Therefore `clearedW0 = 0` on ALL of `InitialData 4 K`!
  -- Wait: `wronskianSub P ⟨lagW3 0, _⟩` has `degreeOf ≤ 2` (NOT `≤ 1`!) in `lagW3 1, 2, 3`, so instead of
  -- `clearedBlock3Upper`, just clear with `D = totalDegree` or directly show `wronskianSub P ⟨lagW3 0, _⟩ = 0`
  -- by `eval_block3UpperProf_sweep` on `upper i`!
  have hW_deg (v : NonTop4) : (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩).degreeOf v ≤ 2 := by
    rw [wronskianSub]
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 := (degreeOf_pderiv_le' ⟨lagW3 0, lagW3_ne_top4V 0⟩ v (topASub P)).trans (hAdeg v)
      have h2 := hBdeg v; omega
    · refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 := hAdeg v
      have h2 := (degreeOf_pderiv_le' ⟨lagW3 0, lagW3_ne_top4V 0⟩ v (topBSub P)).trans (hBdeg v); omega
  -- Define `clearedW0` by clearing each `W₃`-slot with `(lowerA4 k)^2`!
  let W0 := wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩
  let clearedW0 : MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ W0.support, C (W0.coeff d) *
      ∏ v : NonTop4,
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
          X (φBlock3 0 ⟨Fin.insertNth i true v.1, hw⟩) ^ d v
        else
          let k := missCoord (Fin.insertNth i true v.1)
          (-rename (φBlock3 0) (lowerB4 (polyFn P) k)) ^ d v *
            (rename (φBlock3 0) (lowerA4 (polyFn P) k)) ^ (2 - d v)
  have hclearedW0_ev (a : InitialData 4 K)
      (hlow_a : ∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0) :
      eval a clearedW0 =
        (∏ k ∈ Finset.univ.erase i, (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k)) ^ 2) *
          eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a i) W0 := by
    have hprod_bij : (∏ k ∈ Finset.univ.erase i, (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k)) ^ 2) =
        ∏ v : NonTop4, if Cube.weight (Fin.insertNth i true v.1) < 4 then (1 : K)
          else (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) ^ 2 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth i true v.1) < 4)]
      have h1 : ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth i true v.1) < 4),
          (if Cube.weight (Fin.insertNth i true v.1) < 4 then (1 : K)
            else (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) ^ 2) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      rw [h1, one_mul]
      have hstep1 : (∏ k ∈ Finset.univ.erase i, (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k)) ^ 2) =
          ∏ s : Fin 4, (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (i.succAbove s))) ^ 2 := by
        symm
        refine Finset.prod_bij (fun (s : Fin 4) _ ↦ i.succAbove s)
          (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i s, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
        intro k hk; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
        exact ⟨s, Finset.mem_univ s, rfl⟩
      rw [hstep1]
      refine Finset.prod_bij (fun (s : Fin 4) _ ↦ ⟨lagW3 s, lagW3_ne_top4V s⟩) ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        have hwt : Cube.weight (Fin.insertNth i true (lagW3 s)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        omega
      · intro s1 _ s2 _ heq
        exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) s1 s2 (congrArg Subtype.val heq)
      · intro v hv
        have hge : ¬ Cube.weight (Fin.insertNth i true v.1) < 4 := (Finset.mem_filter.mp hv).2
        have hw3 : Cube.weight v.1 = 3 := by
          have h1' := Cube.CountingCompletion.weight_insertNth i true v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          simp only [↓reduceIte] at h1'; omega
        refine ⟨lagW3Idx v.1, Finset.mem_univ _, Subtype.ext ?_⟩
        exact (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
      · intro s _
        dsimp only
        have hwt : Cube.weight (Fin.insertNth i true (lagW3 s)) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth, weight_lagW3]
        have hnotlt : ¬ Cube.weight (Fin.insertNth i true (lagW3 s)) < 4 := by omega
        rw [ite_eq_right hnotlt]
        have hmiss : missCoord (Fin.insertNth i true (lagW3 s)) = i.succAbove s :=
          (by decide : ∀ (r : Fin 5) (s : Fin 4), missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s) i s
        rw [hmiss]
    dsimp only [clearedW0]
    rw [map_sum]
    conv_rhs => rw [W0.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial, mul_left_comm, hprod_bij,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hdv : d v ≤ 2 := (monomial_le_degreeOf v hd).trans (hW_deg v)
    by_cases hw : Cube.weight (Fin.insertNth i true v.1) < 4
    · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul, map_pow, eval_X, block3UpperProf,
        block3BaseInit_eq_comp_φBlock3, Function.comp_apply]
    · simp only [hw, ↓reduceDIte, ↓reduceIte, block3UpperProf, map_mul, map_pow, map_neg, eval_rename,
        ← block3BaseInit_eq_comp_φBlock3, div_pow]
      have hpow : (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) ^ 2 =
          (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) ^ (2 - d v) *
          (eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) ^ d v := by
        rw [← pow_add, Nat.sub_add_cancel hdv]
      rw [hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hlow_a _)), mul_comm]
  have hW_low0_ne : rename (φBlock3 0 ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) ≠ 0 := by
    intro h0
    have hWne := wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine
      ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩
    obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr hWne
    let a : InitialData 4 K := fun w ↦
      if hbit : w.1 0 = false then f ⟨Fin.removeNth 0 w.1, by
        intro h4
        have hwt : Cube.weight w.1 = 4 := by
          have := Cube.CountingCompletion.weight_insertNth 0 false (Fin.removeNth 0 w.1)
          have heq : Fin.insertNth (α := fun _ ↦ Bool) 0 false (Fin.removeNth 0 w.1) = w.1 := by
            rw [← hbit]; exact Fin.insertNth_self_removeNth 0 w.1
          rw [heq, h4, show Cube.weight top4V = 4 by decide] at this; simpa using this
        have := w.2; omega⟩
      else 0
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_rename] at hev
    have hcomp : (a ∘ (φBlock3 0 ∘ lowerInitSub 0)) = f := by
      funext v
      have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 0 false v.1) 0 = false := by simp
      have hφ : φBlock3 0 (lowerInitSub 0 v) = lowerInitSub 0 v := by
        dsimp only [φBlock3, lowerInitSub, lowerInit]
        exact ite_eq_right (fun hc ↦ (by decide : false ≠ true) (hbit.symm.trans hc.2))
      simp only [Function.comp_apply, hφ]
      dsimp only [a, lowerInitSub, lowerInit]
      rw [dite_eq_left hbit]
      exact congrArg f (Subtype.ext (Fin.removeNth_insertNth (α := fun _ ↦ Bool) 0 false v.1))
    rw [hcomp] at hev; exact hf hev
  have hclearedW0_zero : clearedW0 = 0 := by
    have hlow_prod : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval a₀) h0
      rw [map_zero, map_prod] at hev
      exact (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k) hev
    have hopen_ne : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) *
        clearedBlock3Upper P 0 0 (pderiv (w1Sub m) (topASub P)) *
        rename (φBlock3 0 ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlow_prod ha1_up0_ne) hW_low0_ne
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun a ha ↦ ?_
    rw [map_mul, map_mul, map_prod] at ha
    have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
      have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1) k (Finset.mem_univ k)
      rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
    have ha1_a : eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a 0) (pderiv (w1Sub m) (topASub P)) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hpdA_deg : ∀ v : NonTop4, (pderiv (w1Sub m) (topASub P)).degreeOf v ≤ 1 := fun v ↦
        (degreeOf_pderiv_le' (w1Sub m) v _).trans (hAdeg v)
      rw [eval_clearedBlock3Upper 0 0 _ hpdA_deg a hlow_a] at h1
      exact right_ne_zero_of_mul h1
    have hW0_a : eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) 0 v.1)
        (wronskianSub P ⟨lagW3 ySlot, lagW3_ne_top4V ySlot⟩) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_rename] at h1
      have hfn : (a ∘ (φBlock3 0 ∘ lowerInitSub 0)) =
          fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) 0 v.1 := by
        funext v; rw [block3BaseInit_eq_comp_φBlock3]
        have hlt := lower4_of_ne_top (0 : Fin 5) v.2
        simp only [Function.comp_apply, lower4, ext0, hlt, ↓reduceDIte, lowerInitSub, lowerInit]
      rwa [← hfn]
    rw [hclearedW0_ev a hlow_a, hW_upi_van a hlow_a ha1_a hW0_a, mul_zero]
  -- Step 5: Sweep `upper i` over ALL of `K^15` via `eval_block3UpperProf_sweep` -> `W0 = 0` -> contradicts `wronskianSub_ne_zero`!
  have hupper_i_inj : Function.Injective (fun v : {v : NonTop4 // Cube.weight (Fin.insertNth i true v.1) < 4} ↦
      φBlock3 0 ⟨Fin.insertNth i true v.1.1, v.2⟩) :=
    φBlock3_upper_inj i hi
  have hbase_surj (g : NonTop4 → K) : ∃ a : InitialData 4 K,
      ∀ v : NonTop4, ∀ hw : Cube.weight (Fin.insertNth i true v.1) < 4,
        block3BaseInit 0 (a (w2EdgeInit 0 0)) a ⟨Fin.insertNth i true v.1, hw⟩ = g v := by
    let S := {v : NonTop4 // Cube.weight (Fin.insertNth i true v.1) < 4}
    let emb : S → InitialVertex 4 := fun v ↦ φBlock3 0 ⟨Fin.insertNth i true v.1.1, v.2⟩
    let a : InitialData 4 K := fun w ↦
      if hex : ∃ v : S, emb v = w then g hex.choose.1 else 0
    refine ⟨a, fun v hw ↦ ?_⟩
    rw [block3BaseInit_eq_comp_φBlock3]
    change a (emb ⟨v, hw⟩) = g v
    have hex : ∃ u : S, emb u = emb ⟨v, hw⟩ := ⟨⟨v, hw⟩, rfl⟩
    simp only [a, hex, ↓reduceDIte]
    exact congrArg (fun u : S ↦ g u.1) (hupper_i_inj hex.choose_spec)
  have hProd_open : (∏ k : Fin 5, rename (φBlock3 0) (lowerA4 (polyFn P) k)) *
      (∏ s : Fin 4, rename (φBlock3 0 ∘ lowerInitSub (i.succAbove s))
        (wronskianSub P ⟨lagW3 (dIdx (i.succAbove s) i), lagW3_ne_top4V _⟩)) ≠ 0 := by
    intro h0'
    have hev := congrArg (MvPolynomial.eval a₀) h0'
    rw [map_zero, map_mul, map_prod, map_prod] at hev
    have h1 : (∏ k : Fin 5, eval a₀ (rename (φBlock3 0) (lowerA4 (polyFn P) k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [eval_rename, ← block3BaseInit_eq_comp_φBlock3]; exact hlow_a₀ k
    have h2 : (∏ s : Fin 4, eval a₀ (rename (φBlock3 0 ∘ lowerInitSub (i.succAbove s))
        (wronskianSub P ⟨lagW3 (dIdx (i.succAbove s) i), lagW3_ne_top4V _⟩))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ by
        rw [eval_rename]
        have hfn : (a₀ ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove s))) =
            fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a₀ (w2EdgeInit 0 0)) a₀) (i.succAbove s) v.1 := by
          funext v; rw [block3BaseInit_eq_comp_φBlock3]
          simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
        rw [hfn]; exact hW_upi s
    exact mul_ne_zero h1 h2 hev
  have hall_z (z : Fin 4 → K) :
      aeval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
          X (φBlock3 0 ⟨Fin.insertNth i true v.1, hw⟩)
        else C (z (lagW3Idx v.1))) W0 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProd_open fun a ha ↦ ?_
    rw [map_mul, map_prod, map_prod] at ha
    have hlow_a (k : Fin 5) : eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (lowerA4 (polyFn P) k) ≠ 0 := by
      have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1) k (Finset.mem_univ k)
      rwa [eval_rename, ← block3BaseInit_eq_comp_φBlock3] at hk
    have hW_a (s : Fin 4) :
        eval (fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (i.succAbove s) v.1)
          (wronskianSub P ⟨lagW3 (dIdx (i.succAbove s) i), lagW3_ne_top4V _⟩) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) s (Finset.mem_univ s)
      rw [eval_rename] at hm
      have hfn : (a ∘ (φBlock3 0 ∘ lowerInitSub (i.succAbove s))) =
          fun v : NonTop4 ↦ lower4 (block3BaseInit 0 (a (w2EdgeInit 0 0)) a) (i.succAbove s) v.1 := by
        funext v; rw [block3BaseInit_eq_comp_φBlock3]
        simp [lower4, ext0, lower4_of_ne_top _ v.2, lowerInitSub, lowerInit]
      rwa [← hfn]
    have hvan_x : ∀ a' : InitialData 4 K,
        (∀ k : Fin 5, eval (block3BaseInit 0 (a (w2EdgeInit 0 0)) a') (lowerA4 (polyFn P) k) ≠ 0) →
        eval (block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' i) W0 = 0 := by
      intro a' ha'
      let a'' : InitialData 4 K := update a' (w2EdgeInit 0 0) (a (w2EdgeInit 0 0))
      have hbase_eq : block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'' =
          block3BaseInit 0 (a (w2EdgeInit 0 0)) a' := by
        funext w; dsimp only [block3BaseInit, a'']; simp only [update_self]
        by_cases hcond : Cube.weight w.1 = 2 ∧ w.1 0 = true
        · simp [hcond]
        · have hne : w ≠ w2EdgeInit 0 0 := fun heq ↦
            hcond ⟨heq ▸ w2EdgeInit_weight 0 0, heq ▸ w2EdgeInit_bit 0 0⟩
          simp [hcond, update_of_ne hne]
      have hlow'' (k : Fin 5) : eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k) ≠ 0 := by
        rw [hbase_eq]; exact ha' k
      have hev0 := congrArg (MvPolynomial.eval a'') hclearedW0_zero
      rw [map_zero, hclearedW0_ev a'' hlow''] at hev0
      have hprod_ne : (∏ k ∈ Finset.univ.erase i, (eval (block3BaseInit 0 (a'' (w2EdgeInit 0 0)) a'') (lowerA4 (polyFn P) k)) ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hlow'' k)
      have hup0 := (mul_eq_zero.mp hev0).resolve_left hprod_ne
      have hpeq : block3UpperProf P 0 (a'' (w2EdgeInit 0 0)) a'' i =
          block3UpperProf P 0 (a (w2EdgeInit 0 0)) a' i := by
        funext v; simp only [block3UpperProf, hbase_eq]
      rwa [hpeq] at hup0
    have hsweep := eval_block3UpperProf_sweep h.multiAffine 0 i (a (w2EdgeInit 0 0)) a hW_a (hlow_a i)
      W0 hvan_x z
    rw [eval_aeval_eq]
    refine (congrArg (fun g ↦ MvPolynomial.eval g W0) ?_).trans hsweep
    funext v; split_ifs with hw
    · rw [eval_X, block3BaseInit_eq_comp_φBlock3]; rfl
    · rw [eval_C]
  have hW0_ne := wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine ⟨lagW3 0, lagW3_ne_top4V 0⟩
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW0_ne
  obtain ⟨a, ha⟩ := hbase_surj g
  have hev := congrArg (MvPolynomial.eval a) (hall_z (fun s ↦ g ⟨lagW3 s, lagW3_ne_top4V s⟩))
  rw [map_zero, eval_aeval_eq] at hev
  have hgeq : (fun v : NonTop4 ↦
      eval a (if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
        X (φBlock3 0 ⟨Fin.insertNth i true v.1, hw⟩)
      else C (g ⟨lagW3 (lagW3Idx v.1), lagW3_ne_top4V _⟩))) = g := by
    funext v; split_ifs with hw
    · rw [eval_X, ← ha v hw, block3BaseInit_eq_comp_φBlock3]; rfl
    · rw [eval_C]
      have hw3 : Cube.weight v.1 = 3 := by
        have h1' := Cube.CountingCompletion.weight_insertNth i true v.1
        have hle := Cube.CountingCompletion.weight_le v.1
        have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
        simp only [↓reduceIte] at h1'; omega
      congr 1; apply Subtype.ext
      exact (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
  rw [hgeq] at hev; exact hg hev

end RegimeI1Delta

end

end IntegrableSystems.BHCC.GlobalO1LevelInf

