module

public import IntegrableSystems.BHCC.ConstantGradient
public import IntegrableSystems.BHCC.AffineCubeConjugacy
public import IntegrableSystems.BHCC.PolynomialJetTower
public import IntegrableSystems.BHCC.AffineExclusion
public import Mathlib.Tactic

/-!
# Shared definitions and normal-form reductions for O1 quadric certificates

Provides:
* canonical bit-indexed vertices `vtx : Fin 16 → Cube.Vertex 4` matching `OppositeVertex4.vertex`;
* canonical 120 unordered pairs `pairOf : Fin 120 → Fin 16 × Fin 16` matching Python's
  `itertools.combinations(range(16), 2)`;
* normalized Segre-gradient quadrics `quadPoly r h` with `g_v = ∏_{i ∉ v} r_i` and Hessian `h`;
* reduction `exists_normalized_quadric` from any consistent multiaffine quadric with a regular
  constant root to `quadPoly r h`;
* irreducibility / full-support exclusion lemmas `not_irreducible_and_fullSupport_of_factor` and
  `not_fullSupport_of_zero_bottom`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert

open Cube MvPolynomial Function ConstantGradient

/-! ## Canonical 4-cube vertices and 120 pairs -/

/-- Bit-indexed vertex of the 4-cube (`vtx n i = n.val.testBit i`), matching Python's `0..15`. -/
def vtx (n : Fin 16) : Vertex 4 := OppositeVertex4.vertex (n := 4) n.val

/-- Inverse bit-encoding of a 4-cube vertex into `Fin 16`. -/
def vtxBit (v : Vertex 4) : Fin 16 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide⟩

theorem vtxBit_vtx (n : Fin 16) : vtxBit (vtx n) = n := by
  revert n; decide

theorem vtx_vtxBit (v : Vertex 4) : vtx (vtxBit v) = v := by
  funext i
  have hv : v = ![v 0, v 1, v 2, v 3] := by funext j; fin_cases j <;> rfl
  rw [hv]
  generalize v 0 = b0, v 1 = b1, v 2 = b2, v 3 = b3
  revert b0 b1 b2 b3 i; decide

/-- Equivalence `Fin 16 ≃ Vertex 4`. -/
def vtxEquiv : Fin 16 ≃ Vertex 4 where
  toFun := vtx
  invFun := vtxBit
  left_inv := vtxBit_vtx
  right_inv := vtx_vtxBit

theorem vtx_injective : Function.Injective vtx := vtxEquiv.injective

theorem vtx_top : vtx 15 = top4V := by decide

theorem vtx_bot : vtx 0 = (fun _ ↦ false) := by decide

/-- Bit-index of the weight-3 vertex `lagW3 i = top4V[i := false]`. -/
def lagIdx (i : Fin 4) : Fin 16 :=
  match i with
  | 0 => 14
  | 1 => 13
  | 2 => 11
  | 3 => 7

theorem vtx_lagIdx (i : Fin 4) : vtx (lagIdx i) = lagW3 i := by
  revert i; decide

/-- Lexicographically ordered list of all 120 pairs `(u, v)` with `0 ≤ u < v < 16`. -/
def pairList : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun u ↦
    ((List.finRange 16).filter fun v ↦ u < v).map fun v ↦ (u, v)

theorem pairList_length : pairList.length = 120 := by decide +kernel

/-- Canonical indexing `Fin 120 → Fin 16 × Fin 16` matching `itertools.combinations(range(16), 2)`. -/
def pairOf (k : Fin 120) : Fin 16 × Fin 16 :=
  pairList.getD k.val (0, 1)

theorem pairOf_lt (k : Fin 120) : (pairOf k).1 < (pairOf k).2 := by
  have h : ∀ k : Fin 120, (pairOf k).1 < (pairOf k).2 := by decide +kernel
  exact h k

theorem pairOf_ne (k : Fin 120) : (pairOf k).1 ≠ (pairOf k).2 :=
  ne_of_lt (pairOf_lt k)

theorem pairOf_injective : Function.Injective pairOf := by
  have h : ∀ a b : Fin 120, pairOf a = pairOf b → a = b := by decide +kernel
  exact h

/-- Look up the `Fin 120` index of a pair `(u, v)` with `u < v`. -/
def pairIdx (u v : Fin 16) : Fin 120 :=
  match (List.finRange 120).find? fun k ↦ decide (pairOf k = (u, v)) with
  | some k => k
  | none => 0

theorem pairOf_pairIdx (u v : Fin 16) (h : u < v) : pairOf (pairIdx u v) = (u, v) := by
  have hall : ∀ u v : Fin 16, u < v → pairOf (pairIdx u v) = (u, v) := by decide +kernel
  exact hall u v h

theorem pairIdx_pairOf (k : Fin 120) : pairIdx (pairOf k).1 (pairOf k).2 = k := by
  have hall : ∀ k : Fin 120, pairIdx (pairOf k).1 (pairOf k).2 = k := by decide +kernel
  exact hall k

/-! ## Segre gradient and normalized quadric polynomial -/

section QuadPoly

variable {K : Type*} [CommRing K]

/-- Normalized Segre gradient `g_v = ∏_{i : ¬v_i} r_i` (`g_15 = 1`). -/
def segreGrad (r : Fin 4 → K) (v : Fin 16) : K :=
  ∏ i : Fin 4, if vtx v i then 1 else r i

@[simp] theorem segreGrad_top (r : Fin 4 → K) : segreGrad r 15 = 1 := by
  simp [segreGrad, vtx_top, top4V]

@[simp] theorem segreGrad_bot (r : Fin 4 → K) : segreGrad r 0 = r 0 * r 1 * r 2 * r 3 := by
  simp only [segreGrad, vtx_bot, Bool.false_eq_true, ite_false, Fin.prod_univ_four]

theorem segreGrad_lagIdx (r : Fin 4 → K) (i : Fin 4) : segreGrad r (lagIdx i) = r i := by
  have h0 : vtx 14 = ![false, true, true, true] := by decide
  have h1 : vtx 13 = ![true, false, true, true] := by decide
  have h2 : vtx 11 = ![true, true, false, true] := by decide
  have h3 : vtx 7 = ![true, true, true, false] := by decide
  fin_cases i
  · simp [segreGrad, lagIdx, h0, Fin.prod_univ_four]
  · simp [segreGrad, lagIdx, h1, Fin.prod_univ_four]
  · simp [segreGrad, lagIdx, h2, Fin.prod_univ_four]
  · simp [segreGrad, lagIdx, h3, Fin.prod_univ_four]

/-- Normalized multiaffine quadric with constant term 0, Segre gradient `r`, and Hessian `h`. -/
noncomputable def quadPoly (r : Fin 4 → K) (h : Fin 120 → K) : MvPolynomial (Vertex 4) K :=
  (∑ v : Fin 16, C (segreGrad r v) * X (vtx v)) +
    ∑ k : Fin 120, C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2)

theorem eval_quadPoly (r : Fin 4 → K) (h : Fin 120 → K) (f : Vertex 4 → K) :
    eval f (quadPoly r h) =
      (∑ v : Fin 16, segreGrad r v * f (vtx v)) +
        ∑ k : Fin 120, h k * f (vtx (pairOf k).1) * f (vtx (pairOf k).2) := by
  simp [quadPoly]

private theorem totalDegree_C_mul_le' (c : K) (p : MvPolynomial (Vertex 4) K) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul (C c) p).trans (by simp)

private theorem totalDegree_X_le_one (v : Vertex 4) :
    (X v : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with h | h
  · rw [Subsingleton.elim (X v) 0, totalDegree_zero]; exact Nat.zero_le 1
  · simp [totalDegree_X]

private theorem degreeOf_X_le_ite (u w : Vertex 4) :
    (X u : MvPolynomial (Vertex 4) K).degreeOf w ≤ if w = u then 1 else 0 := by
  rcases subsingleton_or_nontrivial K with h | h
  · rw [Subsingleton.elim (X u) 0, degreeOf_zero]; exact Nat.zero_le _
  · by_cases hwu : w = u
    · subst hwu; simp
    · simp [degreeOf_X, hwu]

private theorem degreeOf_C_mul_X_le (c : K) (u w : Vertex 4) :
    (C c * X u : MvPolynomial (Vertex 4) K).degreeOf w ≤ 1 := by
  refine (degreeOf_mul_le w (C c) (X u)).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_X_le_ite u w).trans ?_
  split_ifs <;> omega

private theorem degreeOf_C_mul_X_mul_X_le (c : K) (u v w : Vertex 4) (huv : u ≠ v) :
    (C c * X u * X v : MvPolynomial (Vertex 4) K).degreeOf w ≤ 1 := by
  rw [mul_assoc]
  refine (degreeOf_mul_le w (C c) (X u * X v)).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_mul_le w (X u) (X v)).trans ?_
  refine (Nat.add_le_add (degreeOf_X_le_ite u w) (degreeOf_X_le_ite v w)).trans ?_
  by_cases h1 : w = u
  · subst h1; simp [huv]
  · simp [h1]; split_ifs <;> omega

theorem degreeOf_quadPoly_le_one (r : Fin 4 → K) (h : Fin 120 → K) (w : Vertex 4) :
    (quadPoly r h).degreeOf w ≤ 1 := by
  classical
  refine (degreeOf_add_le w _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_sum_le w _ _).trans (Finset.sup_le fun v _ ↦ degreeOf_C_mul_X_le _ _ w)
  · exact (degreeOf_sum_le w _ _).trans (Finset.sup_le fun k _ ↦
      degreeOf_C_mul_X_mul_X_le _ _ _ w (vtx_injective.ne (pairOf_ne k)))

theorem totalDegree_quadPoly_le_two (r : Fin 4 → K) (h : Fin 120 → K) :
    (quadPoly r h).totalDegree ≤ 2 := by
  classical
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    exact ((totalDegree_C_mul_le' _ _).trans (totalDegree_X_le_one _)).trans (by omega)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    rw [mul_assoc]
    refine (totalDegree_C_mul_le' _ _).trans ?_
    refine (totalDegree_mul _ _).trans ?_
    exact add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _)

theorem isAffine_quadPoly_of_h_eq_zero (r : Fin 4 → K) (h : Fin 120 → K)
    (hh : ∀ k : Fin 120, h k = 0) : (quadPoly r h).totalDegree ≤ 1 := by
  classical
  have hq : quadPoly r h = ∑ v : Fin 16, C (segreGrad r v) * X (vtx v) := by
    simp [quadPoly, hh]
  rw [hq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
  exact (totalDegree_C_mul_le' _ _).trans (totalDegree_X_le_one _)

theorem pderiv_quadPoly_zero (r : Fin 4 → K) (h : Fin 120 → K) (v : Fin 16) :
    eval (fun _ ↦ 0) (pderiv (vtx v) (quadPoly r h)) = segreGrad r v := by
  classical
  have hterm_quad : ∀ k : Fin 120,
      eval (fun _ ↦ (0 : K)) (pderiv (vtx v) (C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2))) = 0 := by
    intro k
    simp only [pderiv_mul, map_add, map_mul, eval_X, mul_zero, zero_mul, add_zero]
  simp only [quadPoly, map_add, map_sum, hterm_quad, Finset.sum_const_zero, add_zero]
  have hterm_lin : ∀ u : Fin 16,
      eval (fun _ ↦ (0 : K)) (pderiv (vtx v) (C (segreGrad r u) * X (vtx u))) =
        if u = v then segreGrad r v else 0 := by
    intro u
    rw [pderiv_C_mul, pderiv_X, map_mul, eval_C]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : vtx u ≠ vtx v := vtx_injective.ne huv
      simp [huv, hne]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm_lin u]
  simp

private theorem coeff_C_mul_X_mul_X (c : K) (u v : Vertex 4) (m : Vertex 4 →₀ ℕ) :
    (C c * X u * X v).coeff m = if Finsupp.single u 1 + Finsupp.single v 1 = m then c else 0 := by
  have hmon : (C c * X u * X v : MvPolynomial (Vertex 4) K) =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) c := by
    rw [mul_assoc, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [hmon, coeff_monomial]

end QuadPoly

section QuadPolyField

variable {K : Type*} [Field K]

theorem polyFn_quadPoly (r : Fin 4 → K) (h : Fin 120 → K) (f : Vertex 4 → K) :
    polyFn (quadPoly r h) f =
      (∑ v : Fin 16, segreGrad r v * f (vtx v)) +
        ∑ k : Fin 120, h k * f (vtx (pairOf k).1) * f (vtx (pairOf k).2) :=
  eval_quadPoly r h f

theorem eval_zero_quadPoly (r : Fin 4 → K) (h : Fin 120 → K) :
    polyFn (quadPoly r h) (fun _ ↦ 0) = 0 := by
  simp [polyFn_quadPoly]

theorem slope4_quadPoly_zero (r : Fin 4 → K) (h : Fin 120 → K) :
    slope4 (polyFn (quadPoly r h)) (fun _ ↦ 0) = 1 := by
  rw [slope_eq_gradient (degreeOf_quadPoly_le_one r h top4V) 0, gradient, ← vtx_top,
    pderiv_quadPoly_zero, segreGrad_top]

end QuadPolyField

/-! ## Normal-form reduction from a general consistent multiaffine quadric -/

section Normalize

variable {K : Type*} [Field K]

private theorem mem_support_of_quadric {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ v, P.degreeOf v ≤ 1) (hdeg : P.totalDegree ≤ 2)
    {m : Vertex 4 →₀ ℕ} (hm : m ∈ P.support) :
    m = 0 ∨ (∃ v : Fin 16, m = Finsupp.single (vtx v) 1) ∨
      ∃ k : Fin 120, m = Finsupp.single (vtx (pairOf k).1) 1 + Finsupp.single (vtx (pairOf k).2) 1 := by
  classical
  have hle1 : ∀ v, m v ≤ 1 := fun v ↦ (monomial_le_degreeOf v hm).trans (hma v)
  have htot : m.sum (fun _ e ↦ e) ≤ 2 := (le_totalDegree hm).trans hdeg
  have hcard : m.support.card = m.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have := hle1 v; omega
  have hcard_le : m.support.card ≤ 2 := hcard ▸ htot
  rcases Nat.le_succ_iff.mp hcard_le with h1 | h2
  · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
    · left
      exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
    · right; left
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1'
      refine ⟨vtxBit w, ?_⟩
      rw [vtx_vtxBit]
      ext u
      by_cases hu : u = w
      · subst hu
        have hmem : u ∈ m.support := by rw [hw]; simp
        have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have := hle1 u
        simp [show m u = 1 by omega]
      · have hnot : u ∉ m.support := by rw [hw]; simp [hu]
        simp [hu, Finsupp.notMem_support_iff.mp hnot]
  · right; right
    obtain ⟨w1, w2, hne, hsup⟩ := Finset.card_eq_two.mp h2
    let u1 := vtxBit w1
    let u2 := vtxBit w2
    have hne' : u1 ≠ u2 := fun he ↦ hne (by
      have := congrArg vtx he
      simpa [u1, u2, vtx_vtxBit] using this)
    have heq_m : ∀ (a b : Fin 16), a ≠ b → m.support = {vtx a, vtx b} →
        m = Finsupp.single (vtx a) 1 + Finsupp.single (vtx b) 1 := by
      intro a b hab hs
      have habv : vtx a ≠ vtx b := vtx_injective.ne hab
      ext x
      by_cases hxa : x = vtx a
      · subst hxa
        have hmem : vtx a ∈ m.support := by rw [hs]; simp
        have hpos : 0 < m (vtx a) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have := hle1 (vtx a)
        simp [habv, show m (vtx a) = 1 by omega]
      · by_cases hxb : x = vtx b
        · subst hxb
          have hmem : vtx b ∈ m.support := by rw [hs]; simp
          have hpos : 0 < m (vtx b) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
          have := hle1 (vtx b)
          simp [Ne.symm habv, show m (vtx b) = 1 by omega]
        · have hnot : x ∉ m.support := by rw [hs]; simp [hxa, hxb]
          simp [hxa, hxb, Finsupp.notMem_support_iff.mp hnot]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨pairIdx u1 u2, ?_⟩
      rw [pairOf_pairIdx u1 u2 hlt]
      exact heq_m u1 u2 hne' (by simpa [u1, u2, vtx_vtxBit] using hsup)
    · refine ⟨pairIdx u2 u1, ?_⟩
      rw [pairOf_pairIdx u2 u1 hgt]
      exact heq_m u2 u1 (Ne.symm hne') (by rw [Finset.pair_comm]; simpa [u1, u2, vtx_vtxBit] using hsup)

private theorem eval_zero_eq_coeff_zero (p : MvPolynomial (Vertex 4) K) :
    eval (fun _ ↦ (0 : K)) p = p.coeff 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [eval_monomial, coeff_monomial]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [ite_eq_right hd]
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
      have hpos : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hprod : d.prod (fun _ e ↦ (0 : K) ^ e) = 0 :=
        Finset.prod_eq_zero hv (zero_pow hpos)
      rw [hprod, mul_zero]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    rfl

private theorem quadPoly_eq_of_zero_root {Q : MvPolynomial (Vertex 4) K}
    (hma : ∀ v, Q.degreeOf v ≤ 1) (hdeg : Q.totalDegree ≤ 2)
    (h0 : eval (fun _ ↦ 0) Q = 0)
    (r : Fin 4 → K)
    (hg : ∀ v : Fin 16, eval (fun _ ↦ 0) (pderiv (vtx v) Q) = segreGrad r v) :
    ∃ h : Fin 120 → K, Q = quadPoly r h := by
  classical
  let h : Fin 120 → K := fun k ↦
    Q.coeff (Finsupp.single (vtx (pairOf k).1) 1 + Finsupp.single (vtx (pairOf k).2) 1)
  refine ⟨h, ?_⟩
  have hlin (v : Fin 16) : Q.coeff (Finsupp.single (vtx v) 1) = segreGrad r v := by
    have hp := hg v
    rw [eval_zero_eq_coeff_zero, coeff_pderiv] at hp
    simpa using hp
  have hqcoeff (m : Vertex 4 →₀ ℕ) :
      (quadPoly r h).coeff m =
        (∑ v : Fin 16, (C (segreGrad r v) * X (vtx v)).coeff m) +
        (∑ k : Fin 120, (C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2)).coeff m) := by
    rw [quadPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum]
  ext m
  rw [hqcoeff]
  by_cases hm : m ∈ Q.support
  · rcases mem_support_of_quadric hma hdeg hm with rfl | ⟨v, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      have hc0 : Q.coeff 0 = 0 := by rw [← eval_zero_eq_coeff_zero]; exact h0
      exact (mem_support_iff.mp hm) hc0
    · rw [hlin v]
      have hq0 : ∀ k : Fin 120,
          (C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2)).coeff (Finsupp.single (vtx v) 1) = 0 := by
        intro k
        rw [coeff_C_mul_X_mul_X, ite_eq_right]
        intro heq
        have hcard := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d.sum (fun _ e ↦ e)) heq
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl] at hcard
        omega
      rw [Finset.sum_eq_zero (fun k _ ↦ hq0 k), add_zero]
      rw [Finset.sum_eq_single v]
      · simp [coeff_C_mul, coeff_X]
      · intro u _ huv
        rw [coeff_C_mul, coeff_X, ite_eq_right]
        · ring
        · intro heq
          have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (vtx u)) heq
          have hne : vtx u ≠ vtx v := vtx_injective.ne huv
          simp [hne] at this
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · have hl0 : ∀ v : Fin 16,
          (C (segreGrad r v) * X (vtx v)).coeff
            (Finsupp.single (vtx (pairOf k).1) 1 + Finsupp.single (vtx (pairOf k).2) 1) = 0 := by
        intro v
        rw [coeff_C_mul, coeff_X, ite_eq_right]
        · ring
        · intro heq
          have hcard := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d.sum (fun _ e ↦ e)) heq
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl] at hcard
          omega
      rw [Finset.sum_eq_zero (fun v _ ↦ hl0 v), zero_add]
      rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul_X_mul_X, ite_eq_left rfl]
      · intro j _ hjk
        rw [coeff_C_mul_X_mul_X, ite_eq_right]
        intro heq
        apply hjk
        apply pairOf_injective
        have hs (a b : Vertex 4) (hab : a ≠ b) :
            (Finsupp.single a 1 + Finsupp.single b 1).support = {a, b} := by
          ext x
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases hxa : x = a
          · subst hxa; simp [hab]
          · by_cases hxb : x = b
            · subst hxb; simp [Ne.symm hab]
            · simp [hxa, hxb]
        have hsupp : ({vtx (pairOf j).1, vtx (pairOf j).2} : Finset (Vertex 4)) =
            {vtx (pairOf k).1, vtx (pairOf k).2} := by
          have h1 := congrArg Finsupp.support heq
          rw [hs _ _ (vtx_injective.ne (pairOf_ne j)),
              hs _ _ (vtx_injective.ne (pairOf_ne k))] at h1
          exact h1
        have hmem1 : vtx (pairOf j).1 ∈ ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset _) := by
          rw [← hsupp]; simp
        have hmem2 : vtx (pairOf j).2 ∈ ({vtx (pairOf k).1, vtx (pairOf k).2} : Finset _) := by
          rw [← hsupp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hltj := pairOf_lt j
        have hltk := pairOf_lt k
        rcases hmem1 with h1a | h1b <;> rcases hmem2 with h2a | h2b
        · exfalso; exact (pairOf_ne j) (vtx_injective (h1a.trans h2a.symm))
        · exact Prod.ext (vtx_injective h1a) (vtx_injective h2b)
        · exfalso
          have e1 := vtx_injective h1b
          have e2 := vtx_injective h2a
          omega
        · exfalso; exact (pairOf_ne j) (vtx_injective (h1b.trans h2b.symm))
      · intro hk; exact absurd (Finset.mem_univ k) hk
  · have hQm : Q.coeff m = 0 := notMem_support_iff.mp hm
    rw [hQm]
    symm
    have h1 : ∀ v : Fin 16, (C (segreGrad r v) * X (vtx v)).coeff m = 0 := by
      intro v
      rw [coeff_C_mul, coeff_X]
      split_ifs with heq
      · subst heq
        rw [← hlin v, hQm, zero_mul]
      · ring
    have h2 : ∀ k : Fin 120,
        (C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2)).coeff m = 0 := by
      intro k
      rw [coeff_C_mul_X_mul_X]
      split_ifs with heq
      · subst heq
        exact hQm
      · rfl
    simp [h1, h2]

/-- Translation `X_v ↦ X_v + t` as an algebra automorphism of `MvPolynomial (Vertex 4) K`. -/
noncomputable def translateAlgEquiv (t : K) :
    MvPolynomial (Vertex 4) K ≃ₐ[K] MvPolynomial (Vertex 4) K :=
  AlgEquiv.ofAlgHom
    (aeval (fun v : Vertex 4 ↦ X v + C t))
    (aeval (fun v : Vertex 4 ↦ X v + C (-t)))
    (by ext v; simp)
    (by ext v; simp)

theorem eval_translateAlgEquiv (t : K) (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (translateAlgEquiv t P) = eval (fun v ↦ f v + t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translateAlgEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p w hp =>
    rw [map_mul, eval_mul, eval_mul, hp]
    simp [translateAlgEquiv]

theorem pderiv_translateAlgEquiv (t : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (translateAlgEquiv t P) = translateAlgEquiv t (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translateAlgEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p w hp =>
    have hX : translateAlgEquiv t (X w) = X w + C t := by simp [translateAlgEquiv]
    simp only [map_mul, map_add, hX, pderiv_mul, pderiv_C, add_zero, pderiv_X, hp]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [Ne.symm hvw]

private theorem degreeOf_aeval_translate_le (t : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (aeval (fun w : Vertex 4 ↦ X w + C t) P).degreeOf v ≤ P.degreeOf v := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (degreeOf_mul_le v (C (P.coeff d)) _).trans ?_
  rw [degreeOf_C, zero_add]
  change (∏ w ∈ d.support, (X w + C t : MvPolynomial (Vertex 4) K) ^ d w).degreeOf v ≤ _
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm : ∀ w ∈ d.support,
      ((X w + C t : MvPolynomial (Vertex 4) K) ^ d w).degreeOf v ≤
        if w = v then d v else 0 := by
    intro w _
    refine (degreeOf_pow_le v _ _).trans ?_
    have hdeg1 : (X w + C t : MvPolynomial (Vertex 4) K).degreeOf v ≤ if w = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
      exact (degreeOf_X_le_ite w v).trans (by by_cases h : v = w <;> simp [h, Ne.symm])
    split_ifs with hw
    · subst hw; simpa using Nat.mul_le_mul_left (d w) hdeg1
    · have h0 : (X w + C t : MvPolynomial (Vertex 4) K).degreeOf v = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [hw] using hdeg1)
      simp [h0]
  refine (Finset.sum_le_sum hterm).trans ?_
  by_cases hv : v ∈ d.support
  · rw [Finset.sum_ite_eq' d.support v, ite_eq_left hv]
    exact monomial_le_degreeOf v hd
  · rw [Finset.sum_ite_eq' d.support v, ite_eq_right hv]
    exact Nat.zero_le _

theorem degreeOf_translateAlgEquiv (t : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (translateAlgEquiv t P).degreeOf v = P.degreeOf v := by
  apply le_antisymm (degreeOf_aeval_translate_le t P v)
  have h := degreeOf_aeval_translate_le (-t) (translateAlgEquiv t P) v
  have hinv : aeval (fun w : Vertex 4 ↦ X w + C (-t)) (translateAlgEquiv t P) = P :=
    (translateAlgEquiv t).symm_apply_apply P
  rwa [hinv] at h

private theorem totalDegree_aeval_translate_le (t : K) (P : MvPolynomial (Vertex 4) K) :
    (aeval (fun w : Vertex 4 ↦ X w + C t) P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_C_mul_le' _ _).trans ?_
  change (∏ w ∈ d.support, (X w + C t : MvPolynomial (Vertex 4) K) ^ d w).totalDegree ≤ _
  refine (totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ w ∈ d.support,
      ((X w + C t : MvPolynomial (Vertex 4) K) ^ d w).totalDegree ≤ d w := by
    intro w _
    refine (totalDegree_pow _ _).trans ?_
    have h1 : (X w + C t : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (by simp))
    simpa using Nat.mul_le_mul_left (d w) h1
  exact (Finset.sum_le_sum hterm).trans (le_totalDegree hd)

theorem totalDegree_translateAlgEquiv (t : K) (P : MvPolynomial (Vertex 4) K) :
    (translateAlgEquiv t P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_aeval_translate_le t P)
  have h := totalDegree_aeval_translate_le (-t) (translateAlgEquiv t P)
  have hinv : aeval (fun w : Vertex 4 ↦ X w + C (-t)) (translateAlgEquiv t P) = P :=
    (translateAlgEquiv t).symm_apply_apply P
  rwa [hinv] at h

/-- **Normal-form reduction**: any consistent multiaffine quadric `P` with a regular constant root `t`
normalizes (by translation `z ↦ z + t` and rescaling by `(∂_T P(t))⁻¹`) to `quadPoly r h` with
the exact same consistency, irreducibility, full-support, affineness, and nonzero-gradient properties. -/
theorem exists_normalized_quadric [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ v, P.degreeOf v ≤ 1) (hdeg : P.totalDegree ≤ 2)
    (hcons : Consistent5 (polyFn P))
    {t : K} (hroot : polyFn P (fun _ ↦ t) = 0)
    (hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0) :
    ∃ (r : Fin 4 → K) (h : Fin 120 → K),
      Consistent5 (polyFn (quadPoly r h)) ∧
      (P.totalDegree ≤ 1 ↔ (quadPoly r h).totalDegree ≤ 1) ∧
      ((∀ k : Fin 120, h k = 0) → P.totalDegree ≤ 1) ∧
      (Irreducible P → Irreducible (quadPoly r h)) ∧
      ((∀ v, v ∈ P.vars) → ∀ v, v ∈ (quadPoly r h).vars) ∧
      ((∀ v, eval (fun _ ↦ t) (pderiv v P) ≠ 0) ↔ ∀ i : Fin 4, r i ≠ 0) := by
  set gtop : K := eval (fun _ ↦ t) (pderiv top4V P)
  set Q : MvPolynomial (Vertex 4) K := C gtop⁻¹ * translateAlgEquiv t P
  have hgtop_inv : gtop⁻¹ ≠ 0 := inv_ne_zero hreg
  have hQ_cons : Consistent5 (polyFn Q) := by
    apply AffineCubeConjugacy.consistent5_of_face_affine
      (P := polyFn P) (Q := polyFn Q)
      (scale := fun _ ↦ 1) (shift := fun _ ↦ t) (unit := fun _ _ ↦ gtop)
      (fun _ ↦ one_ne_zero) (fun _ _ ↦ hreg) ?_ hcons
    intro i b f
    simp only [one_mul, Q, polyFn, map_mul, eval_C, eval_translateAlgEquiv]
    rw [← mul_assoc, mul_inv_cancel₀ hreg, one_mul]
  have hQ_ma : ∀ v, Q.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_translateAlgEquiv]; exact hma v)
  have hQ_deg : Q.totalDegree ≤ 2 :=
    (totalDegree_C_mul_le' _ _).trans (by rw [totalDegree_translateAlgEquiv]; exact hdeg)
  have hQ_root : polyFn Q (fun _ ↦ 0) = 0 := by
    simp only [Q, polyFn, map_mul, eval_C, eval_translateAlgEquiv, zero_add]
    rw [show eval (fun _ ↦ t) P = 0 from hroot, mul_zero]
  have hQ_pderiv (v : Vertex 4) :
      eval (fun _ ↦ 0) (pderiv v Q) = gtop⁻¹ * eval (fun _ ↦ t) (pderiv v P) := by
    rw [show Q = C gtop⁻¹ * translateAlgEquiv t P from rfl, pderiv_C_mul,
      pderiv_translateAlgEquiv, map_mul, eval_C, eval_translateAlgEquiv]
    simp only [zero_add]
  have hQ_slope : slope4 (polyFn Q) (fun _ ↦ 0) ≠ 0 := by
    rw [slope_eq_gradient (hQ_ma top4V) 0, gradient, hQ_pderiv top4V, inv_mul_cancel₀ hreg]
    exact one_ne_zero
  let r : Fin 4 → K := fun i ↦ gradient Q 0 (lagW3 i)
  have hQ_top : gradient Q 0 top4V = 1 := by
    change eval (fun _ ↦ 0) (pderiv top4V Q) = 1
    rw [hQ_pderiv top4V, inv_mul_cancel₀ hreg]
  have hQ_grad (v : Fin 16) : eval (fun _ ↦ 0) (pderiv (vtx v) Q) = segreGrad r v := by
    have hs := gradient_segre hQ_ma hQ_cons hQ_root hQ_slope (vtx v)
    rw [hQ_top, one_mul] at hs
    change gradient Q 0 (vtx v) = segreGrad r v
    rw [hs]
    unfold segreGrad
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [r]
  obtain ⟨h, hQ_eq⟩ := quadPoly_eq_of_zero_root hQ_ma hQ_deg hQ_root r hQ_grad
  have hdeg_eq : Q.totalDegree = P.totalDegree := by
    apply le_antisymm
    · exact (totalDegree_C_mul_le' _ _).trans (by rw [totalDegree_translateAlgEquiv])
    · have h1 := totalDegree_C_mul_le' gtop Q
      have h2 : C gtop * Q = translateAlgEquiv t P := by
        simp [Q, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hreg]
      rw [h2, totalDegree_translateAlgEquiv] at h1
      exact h1
  refine ⟨r, h, hQ_eq ▸ hQ_cons, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hQ_eq, hdeg_eq]
  · intro hh
    rw [← hdeg_eq, hQ_eq]
    exact isAffine_quadPoly_of_h_eq_zero r h hh
  · intro hirr
    rw [← hQ_eq]
    have htr : Irreducible (translateAlgEquiv t P) := hirr.map (translateAlgEquiv t).toMulEquiv
    exact (associated_unit_mul_left (translateAlgEquiv t P) (C gtop⁻¹)
      (hgtop_inv.isUnit.map C)).irreducible_iff.mpr htr
  · intro hsupp v
    rw [← hQ_eq, mem_vars_iff_degreeOf_ne_zero]
    have hneC : (C gtop⁻¹ : MvPolynomial (Vertex 4) K) ≠ 0 := by simp [hgtop_inv]
    have hPne : P ≠ 0 := by
      intro h0
      have hv := hsupp v
      simp [h0] at hv
    have htrne : translateAlgEquiv t P ≠ 0 := by
      intro h0
      apply hPne
      simpa using congrArg (translateAlgEquiv t).symm h0
    rw [show Q.degreeOf v = (C gtop⁻¹ * translateAlgEquiv t P).degreeOf v from rfl,
      degreeOf_mul_eq hneC htrne, degreeOf_C, zero_add, degreeOf_translateAlgEquiv]
    exact mem_vars_iff_degreeOf_ne_zero.mp (hsupp v)
  · constructor
    · intro hall i
      change eval (fun _ ↦ 0) (pderiv (lagW3 i) Q) ≠ 0
      rw [hQ_pderiv]
      exact mul_ne_zero hgtop_inv (hall (lagW3 i))
    · intro hr v
      have hv := hQ_grad (vtxBit v)
      rw [vtx_vtxBit, hQ_pderiv] at hv
      have hseg : segreGrad r (vtxBit v) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        split_ifs
        · exact one_ne_zero
        · exact hr i
      intro hzero
      rw [hzero, mul_zero] at hv
      exact hseg hv.symm

/-! ## Factorization and zero-bottom exclusions for zero-gradient quadrics -/

private theorem degreeOf_eq_zero_of_isUnit {p : MvPolynomial (Vertex 4) K}
    (hu : IsUnit p) (v : Vertex 4) : p.degreeOf v = 0 := by
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  have hp : p ≠ 0 := hu.ne_zero
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact zero_ne_one hq
  have hd : (p * q).degreeOf v = p.degreeOf v + q.degreeOf v := degreeOf_mul_eq hp hq0
  rw [hq, degreeOf_one] at hd
  omega

/-- If `r_i = 0` for some `i` and `h_{u,v} = a_u g_v + a_v g_u` with `a` supported outside `S`
(where `S = {v | g_v ≠ 0}`), then `quadPoly r h = L * (1 + A)` fails `Irreducible ∧ FullSupport`. -/
theorem not_irreducible_and_fullSupport_of_factor {r : Fin 4 → K} {h : Fin 120 → K}
    (hzero : ∃ i : Fin 4, r i = 0)
    (a : Fin 16 → K) (ha_supp : ∀ v : Fin 16, segreGrad r v ≠ 0 → a v = 0)
    (hh : ∀ k : Fin 120,
      h k = a (pairOf k).1 * segreGrad r (pairOf k).2 +
            a (pairOf k).2 * segreGrad r (pairOf k).1) :
    ¬ (Irreducible (quadPoly r h) ∧ ∀ v : Vertex 4, v ∈ (quadPoly r h).vars) := by
  classical
  rintro ⟨hirr, hsupp⟩
  let L : MvPolynomial (Vertex 4) K := ∑ v : Fin 16, C (segreGrad r v) * X (vtx v)
  let A : MvPolynomial (Vertex 4) K := ∑ v : Fin 16, C (a v) * X (vtx v)
  have hQ_fac : quadPoly r h = L * (1 + A) := by
    have hLA : L * A = ∑ k : Fin 120, C (h k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2) := by
      have hdiag : ∀ u : Fin 16, segreGrad r u * a u = 0 := by
        intro u
        by_cases hg : segreGrad r u = 0
        · simp [hg]
        · simp [ha_supp u hg]
      have hexp : L * A = ∑ u : Fin 16, ∑ v : Fin 16,
          C (segreGrad r u * a v) * (X (vtx u) * X (vtx v)) := by
        simp only [L, A, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_mul]; ring
      rw [hexp]
      have hsplit : (∑ u : Fin 16, ∑ v : Fin 16,
            C (segreGrad r u * a v) * (X (vtx u) * X (vtx v))) =
          ∑ k : Fin 120,
            C (a (pairOf k).1 * segreGrad r (pairOf k).2 +
               a (pairOf k).2 * segreGrad r (pairOf k).1) *
              (X (vtx (pairOf k).1) * X (vtx (pairOf k).2)) := by
        have hsum_prod : (∑ u : Fin 16, ∑ v : Fin 16,
              C (segreGrad r u * a v) * (X (vtx u) * X (vtx v))) =
            (∑ p ∈ (Finset.univ : Finset (Fin 16 × Fin 16)).filter (fun p ↦ p.1 < p.2),
              (C (segreGrad r p.1 * a p.2 + segreGrad r p.2 * a p.1) *
                (X (vtx p.1) * X (vtx p.2)))) := by
          have huniv : (Finset.univ : Finset (Fin 16)) ×ˢ (Finset.univ : Finset (Fin 16)) =
              (Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 = p.2)) ∪
              ((Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 < p.2)) ∪
               (Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.2 < p.1))) := by
            ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
              Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy u v with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          rw [← Finset.sum_product', huniv, Finset.sum_union, Finset.sum_union]
          · have hd0 : ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 = p.2),
                C (segreGrad r p.1 * a p.2) * (X (vtx p.1) * X (vtx p.2)) = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              have he : p.1 = p.2 := (Finset.mem_filter.mp hp).2
              rw [he, hdiag p.2, map_zero, zero_mul]
            rw [hd0, zero_add]
            have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.2 < p.1),
                C (segreGrad r p.1 * a p.2) * (X (vtx p.1) * X (vtx p.2)) =
              ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 < p.2),
                C (segreGrad r p.2 * a p.1) * (X (vtx p.1) * X (vtx p.2)) := by
              refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
              · intro p1 _ p2 _ he; exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
              · intro p hp
                exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
              · intro p _; ring
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [map_add]; ring
          · rw [Finset.disjoint_left]; intro p h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            omega
          · rw [Finset.disjoint_left]; intro p h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
            rcases h2 with h2 | h2 <;> omega
        rw [hsum_prod]
        refine (Finset.sum_bij (fun (k : Fin 120) _ ↦ pairOf k) ?_ ?_ ?_ ?_).symm
        · intro k _; simp [pairOf_lt k]
        · intro k1 _ k2 _ he; exact pairOf_injective he
        · intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          exact ⟨pairIdx p.1 p.2, Finset.mem_univ _, pairOf_pairIdx p.1 p.2 hlt⟩
        · intro k _
          have hc : a (pairOf k).1 * segreGrad r (pairOf k).2 +
              a (pairOf k).2 * segreGrad r (pairOf k).1 =
              segreGrad r (pairOf k).1 * a (pairOf k).2 +
              segreGrad r (pairOf k).2 * a (pairOf k).1 := by ring
          rw [hc]
      rw [hsplit]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hh k]; ring
    rw [mul_add, mul_one, hLA]
    rfl
  by_cases hA : A = 0
  · rw [hA, add_zero, mul_one] at hQ_fac
    have hg0 : segreGrad r 0 = 0 := by
      obtain ⟨i, hi⟩ := hzero
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [vtx_bot, hi])
    have hnot : vtx 0 ∉ L.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sum_le (vtx 0) _ _).trans (Finset.sup_le fun v _ ↦ ?_)
      by_cases hv : v = 0
      · subst hv; simp [hg0]
      · refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add]
        exact (degreeOf_X_le_ite (vtx v) (vtx 0)).trans (by simp [vtx_injective.ne (Ne.symm hv)])
    exact hnot (hQ_fac ▸ hsupp (vtx 0))
  · have hL_nu : ¬ IsUnit L := by
      intro hU
      have hdeg0 := degreeOf_eq_zero_of_isUnit hU top4V
      have hcoeff : L.coeff (Finsupp.single top4V 1) = 1 := by
        simp only [L, coeff_sum, coeff_C_mul, coeff_X]
        rw [Finset.sum_eq_single (15 : Fin 16)]
        · simp [vtx_top]
        · intro v _ hv
          rw [ite_eq_right]
          · ring
          · intro heq
            have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (vtx v)) heq
            have hne : vtx v ≠ top4V := by rw [← vtx_top]; exact vtx_injective.ne hv
            simp [hne] at this
        · intro h15; exact absurd (Finset.mem_univ 15) h15
      have hmem : Finsupp.single top4V 1 ∈ L.support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      have hle : 1 ≤ L.degreeOf top4V := by
        simpa using monomial_le_degreeOf top4V hmem
      omega
    have h1A_nu : ¬ IsUnit (1 + A) := by
      intro hU
      have hex : ∃ v : Fin 16, a v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA (by simp [A, hall])
      obtain ⟨v, hv⟩ := hex
      have hdeg0 := degreeOf_eq_zero_of_isUnit hU (vtx v)
      have hcoeff : (1 + A).coeff (Finsupp.single (vtx v) 1) = a v := by
        have hne0 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (vtx v) 1 := by
          intro h
          have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (vtx v)) h
          simp at this
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, ite_eq_right hne0, zero_add]
        simp only [A, coeff_sum, coeff_C_mul, coeff_X]
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          rw [ite_eq_right]
          · ring
          · intro heq
            have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d (vtx u)) heq
            have hne : vtx u ≠ vtx v := vtx_injective.ne huv
            simp [hne] at this
        · intro hv'; exact absurd (Finset.mem_univ v) hv'
      have hmem : Finsupp.single (vtx v) 1 ∈ (1 + A).support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact hv)
      have hle : 1 ≤ (1 + A).degreeOf (vtx v) := by
        simpa using monomial_le_degreeOf (vtx v) hmem
      omega
    rcases hirr.isUnit_or_isUnit hQ_fac with hU | hU
    · exact hL_nu hU
    · exact h1A_nu hU

/-- If `g_0 = 0` and every quadratic coefficient involving vertex `0` vanishes,
then `quadPoly r h` omits vertex `0` and fails full support. -/
theorem not_fullSupport_of_zero_bottom {r : Fin 4 → K} {h : Fin 120 → K}
    (hg0 : segreGrad r 0 = 0)
    (hh0 : ∀ k : Fin 120, (pairOf k).1 = 0 → h k = 0) :
    ¬ (∀ v : Vertex 4, v ∈ (quadPoly r h).vars) := by
  classical
  intro hsupp
  have hmem := hsupp (vtx 0)
  rw [mem_vars_iff_degreeOf_ne_zero] at hmem
  apply hmem
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le (vtx 0) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sum_le (vtx 0) _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    by_cases hv : v = 0
    · subst hv; simp [hg0]
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_X_le_ite (vtx v) (vtx 0)).trans (by simp [vtx_injective.ne (Ne.symm hv)])
  · refine (degreeOf_sum_le (vtx 0) _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    by_cases hk : (pairOf k).1 = 0
    · simp [hh0 k hk]
    · rw [mul_assoc]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      refine (degreeOf_mul_le _ _ _).trans ?_
      have hne2 : (pairOf k).2 ≠ 0 := by
        have := pairOf_lt k; omega
      refine (Nat.add_le_add (degreeOf_X_le_ite _ _) (degreeOf_X_le_ite _ _)).trans ?_
      simp [vtx_injective.ne (Ne.symm hk), vtx_injective.ne (Ne.symm hne2)]

end Normalize

end IntegrableSystems.BHCC.QuadricCert
