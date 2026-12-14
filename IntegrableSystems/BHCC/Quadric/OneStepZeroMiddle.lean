module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import IntegrableSystems.BHCC.Quadric.OneStepDeficient
public import IntegrableSystems.BHCC.Quadric.OneStepSparse

/-!
# Excluding zero middle coefficients and covering the eight sparse templates

Formalizes `docs/conjectures/o1-one-step-zero-middle-exclusion.md` §§2–7:
Given a multiaffine quadric `P` over a characteristic-zero field `K` with `IsOneStepLayerForm P a b c d`,
constant lower gradient `g` satisfying `IsSparseGrad a c d g`, complemented gradient
`g' = hK P ∘ vertexComplement` satisfying `IsSparseGrad a⁻¹ (d / a) (c / a) g'`, and
second-order factorization `QOneStep P a b c d i = LOneStep P a b c d i * F`:
1. `d_ne_zero_of_sparse_factor`: proves `d ≠ 0` (covering `c = d = 0`, `d = 0 ∧ c ≠ 0` with ≥ 4
   active slopes, and the exceptional 3-active-slope case via three explicit linear derivations).
2. `not_sparse_nonzero_middle`: once `c ≠ 0` and `d ≠ 0`, proves that either `P` or
   `revDirPoly P` has `(g, h)` matching one of the eight sparse templates
   `(gTemplate t a c d, hTemplate s a c d)` and invokes `not_sparse_template`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function

section PureCombinatorics

/-! ### Pure decidable combinatorial helpers (no `Classical` in scope) -/

private theorem eq_bot4V_of_weight_zero {v : Vertex 4} (hw : weight v = 0) : v = bot4V := by
  revert v hw; decide

private theorem eq_singV_of_weight_one {v : Vertex 4} (hw : weight v = 1) :
    v = singV 0 ∨ v = singV 1 ∨ v = singV 2 ∨ v = singV 3 := by
  revert v hw; decide

private theorem eq_pairV_of_weight_two {v : Vertex 4} (hw : weight v = 2) :
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 ∨
    v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  revert v hw; decide

private theorem eq_lagW3_of_weight_three {v : Vertex 4} (hw : weight v = 3) :
    v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 := by
  revert v hw; decide

private theorem card_fin4_interval (i k : Fin 5) (hik : i < k) :
    (Finset.univ.filter (fun n : Fin 4 ↦ i.val ≤ n.val ∧ n.val < k.val)).card = k.val - i.val := by
  revert i k hik; decide

private theorem vcomp_eq_top4V (v : Vertex 4) : (vertexComplement v = top4V) ↔ (v = bot4V) := by
  revert v; decide

private theorem vcomp_eq_1 (v : Vertex 4) : (vertexComplement v = vMask4 1) ↔ (v = vMask4 14) := by
  revert v; decide

private theorem vcomp_eq_3 (v : Vertex 4) : (vertexComplement v = vMask4 3) ↔ (v = vMask4 12) := by
  revert v; decide

private theorem vcomp_eq_5 (v : Vertex 4) : (vertexComplement v = vMask4 5) ↔ (v = vMask4 10) := by
  revert v; decide

private theorem vcomp_eq_13 (v : Vertex 4) : (vertexComplement v = vMask4 13) ↔ (v = vMask4 2) := by
  revert v; decide

private theorem rev_eq_top4V (v : Vertex 4) : (revVertex v = top4V) ↔ (v = top4V) := by
  revert v; decide

private theorem rev_eq_8 (v : Vertex 4) : (revVertex v = vMask4 8) ↔ (v = vMask4 1) := by
  revert v; decide

private theorem rev_eq_10 (v : Vertex 4) : (revVertex v = vMask4 10) ↔ (v = vMask4 5) := by
  revert v; decide

private theorem rev_eq_11 (v : Vertex 4) : (revVertex v = vMask4 11) ↔ (v = vMask4 13) := by
  revert v; decide

private theorem rev_eq_12 (v : Vertex 4) : (revVertex v = vMask4 12) ↔ (v = vMask4 3) := by
  revert v; decide

private theorem revVertex_pairV_zm (a b : Fin 4) : revVertex (pairV a b) = pairV b.rev a.rev := by
  revert a b; decide

private theorem lagW3_ell_ne_bot4V (i j : Fin 5) : lagW3 (ell i j) ≠ bot4V := by revert i j; decide
private theorem lagW3_ell_ne_singV1 (i j : Fin 5) : lagW3 (ell i j) ≠ singV 1 := by revert i j; decide

private theorem eq_zero_of_ell_eq_zero {i j : Fin 5} (hi2 : 2 ≤ i.val) (hji : j ≠ i)
    (hell0 : ell i j = 0) : j = 0 := by revert i j hi2 hji hell0; decide

private theorem removeNth_zero_singInit_ne {i : Fin 5} (hi2 : 2 ≤ i.val) :
    (Fin.removeNth (0 : Fin 5) (singInit i).val : Vertex 4) ≠ top4V ∧
    (Fin.removeNth (0 : Fin 5) (singInit i).val : Vertex 4) ≠ singV 0 ∧
    (Fin.removeNth (0 : Fin 5) (singInit i).val : Vertex 4) ≠ pairV 0 1 := by
  revert i hi2; decide

private theorem ell_zero_ge_two {i : Fin 5} (hi2 : 2 ≤ i.val) :
    ell 0 i = 1 ∨ ell 0 i = 2 ∨ ell 0 i = 3 := by revert i hi2; decide

private theorem ell_zero_ne_of_ne_succ {i : Fin 5} {k : Fin 4} (hi0 : i ≠ 0) (hik : i ≠ k.succ) :
    ell 0 i ≠ k := by revert i k hi0 hik; decide

private theorem lagW3_ell_zero_ne {j : Fin 5} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    lagW3 (ell 0 j) ≠ lagW3 0 := by revert j hj0 hj1; decide

private theorem lagW3_ell_ne_zero_of_ne {i j : Fin 5} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hji : j ≠ i) :
    lagW3 (ell i j) ≠ lagW3 0 := by revert i j hi0 hj0 hji; decide

private def e0M : Cube.InitialVertex 4 := initMask 1 (by decide)
private def e1M : Cube.InitialVertex 4 := initMask 2 (by decide)
private def e2M : Cube.InitialVertex 4 := initMask 4 (by decide)
private def e01M : Cube.InitialVertex 4 := initMask 3 (by decide)
private def e02M : Cube.InitialVertex 4 := initMask 5 (by decide)
private def e12M : Cube.InitialVertex 4 := initMask 6 (by decide)
private def e23M : Cube.InitialVertex 4 := initMask 12 (by decide)
private def e24M : Cube.InitialVertex 4 := initMask 20 (by decide)
private def e234M : Cube.InitialVertex 4 := initMask 28 (by decide)

private theorem insertNth_2_ne_pairs_of_wt_ne_one {v : Vertex 4} (hv1 : weight v ≠ 1) :
    (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e02M.val ∧
    (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e12M.val ∧
    (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e23M.val ∧
    (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e24M.val := by
  revert v hv1; decide

private theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k; decide

private theorem fin4_ne_zero_cases (s : Fin 4) (hs : s ≠ 0) : s = 1 ∨ s = 2 ∨ s = 3 := by
  revert s hs; decide

private theorem removeNth_singInit_self (i : Fin 5) :
    (Fin.removeNth i (singInit i).val : Vertex 4) = bot4V := by
  revert i; decide

private abbrev isGoodExcIdx (m : Vertex 5) (i : Fin 5) : Prop :=
  m i = false ∧
    ∀ j : Fin 5, m j = false →
      (Fin.removeNth j m : Vertex 4) ≠ singV 0 ∧
      (Fin.removeNth j m : Vertex 4) ≠ pairV 0 1

private theorem exists_active_miss_exc_aux (m : Vertex 5) (hm : weight m < 4)
    (h0 : m ≠ vMask5 1) (h1 : m ≠ vMask5 2) (h01 : m ≠ vMask5 3)
    (h02 : m ≠ vMask5 5) (h12 : m ≠ vMask5 6) (h234 : m ≠ vMask5 28) :
    isGoodExcIdx m 2 ∨ isGoodExcIdx m 3 ∨ isGoodExcIdx m 4 := by
  revert m hm h0 h1 h01 h02 h12 h234; decide

private theorem exists_active_miss_exc (m : Vertex 5) (hm : weight m < 4)
    (h0 : m ≠ vMask5 1) (h1 : m ≠ vMask5 2) (h01 : m ≠ vMask5 3)
    (h02 : m ≠ vMask5 5) (h12 : m ≠ vMask5 6) (h234 : m ≠ vMask5 28) :
    ∃ i : Fin 5, 2 ≤ i.val ∧ m i = false ∧
      ∀ j : Fin 5, m j = false →
        (Fin.removeNth j m : Vertex 4) ≠ singV 0 ∧
        (Fin.removeNth j m : Vertex 4) ≠ pairV 0 1 := by
  rcases exists_active_miss_exc_aux m hm h0 h1 h01 h02 h12 h234 with h | h | h
  · exact ⟨2, by decide, h.1, h.2⟩
  · exact ⟨3, by decide, h.1, h.2⟩
  · exact ⟨4, by decide, h.1, h.2⟩

private theorem rev_insertNth_false (j : Fin 5) (u : Vertex 4) :
    (Fin.insertNth j false u : Vertex 5) = revVertex (Fin.insertNth j.rev false (revVertex u)) := by
  revert j u; decide

private theorem rev_insertNth_true (i : Fin 5) (v : Vertex 4) :
    (Fin.insertNth i true v : Vertex 5) = revVertex (Fin.insertNth i.rev true (revVertex v)) := by
  revert i v; decide

private theorem rev_weight_insertNth_true (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) =
      weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) := by
  revert i v; decide

private theorem rev_missCoord_insertNth_true (i : Fin 5) (v : Vertex 4)
    (hw4 : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) = 4) :
    (missCoord (Fin.insertNth i true v)).rev =
      missCoord (Fin.insertNth i.rev true (revVertex v)) := by
  revert i v hw4; decide

end PureCombinatorics

section ZeroMiddle

variable {K : Type*} [Field K]

/-! ### Part 1: Elementary linear derivation machinery on `DevRing K` -/

private noncomputable def linDeriv (w : Cube.InitialVertex 4 → LayerField K) (p : DevRing K) :
    DevRing K :=
  ∑ M : Cube.InitialVertex 4, C (w M) * pderiv M p

private theorem linDeriv_sum {ι : Type*} (s : Finset ι) (w : Cube.InitialVertex 4 → LayerField K)
    (f : ι → DevRing K) :
    linDeriv w (∑ i ∈ s, f i) = ∑ i ∈ s, linDeriv w (f i) := by
  simp only [linDeriv, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem linDeriv_C_mul (w : Cube.InitialVertex 4 → LayerField K) (c : LayerField K)
    (p : DevRing K) :
    linDeriv w (C c * p) = C c * linDeriv w p := by
  simp only [linDeriv, pderiv_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ by ring

private theorem linDeriv_mul (w : Cube.InitialVertex 4 → LayerField K) (p q : DevRing K) :
    linDeriv w (p * q) = p * linDeriv w q + q * linDeriv w p := by
  simp only [linDeriv, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ by ring

private theorem linDeriv_X (w : Cube.InitialVertex 4 → LayerField K) (M : Cube.InitialVertex 4) :
    linDeriv w (X M) = C (w M) := by
  rw [linDeriv, Finset.sum_eq_single M]
  · simp [pderiv_X]
  · intro N _ hNM
    rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm hNM), mul_zero]
  · intro h; exact absurd (Finset.mem_univ M) h

private theorem linDeriv_linear (w c : Cube.InitialVertex 4 → LayerField K) :
    linDeriv w (∑ M : Cube.InitialVertex 4, C (c M) * X M) = C (∑ M, w M * c M) := by
  rw [linDeriv_sum, map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [linDeriv_C_mul, linDeriv_X, ← map_mul, mul_comm]

private theorem linDeriv_eval₂_Q_poly {P : MvPolynomial (Vertex 4) K}
    (w : Cube.InitialVertex 4 → LayerField K) (U : Vertex 4 → DevRing K)
    (δ : Vertex 4 → LayerField K)
    (hU : ∀ v : Vertex 4, v ≠ top4V → linDeriv w (U v) = C (δ v)) :
    linDeriv w (eval₂ (C.comp toE) U (Q_poly P)) =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        C (∑ v ∈ Finset.univ.filter (· ≠ top4V), toE (quadCoeff P u v) * δ v) * U u := by
  set S : Finset (Vertex 4) := Finset.univ.filter (· ≠ top4V)
  rw [Q_poly, eval₂_sum, linDeriv_sum]
  have hterm (u : Vertex 4) (hu : u ∈ S) :
      linDeriv w (eval₂ (C.comp toE) U
        (∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff P u v) * X u * X v)) =
      ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        C (toE (quadCoeff P u v)) * (C (δ v) * U u + C (δ u) * U v) := by
    have hfilt : Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) =
        S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) := by
      ext v; simp [S]
    rw [hfilt, eval₂_sum, linDeriv_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, mul_assoc]
    rw [linDeriv_C_mul, linDeriv_mul, hU u hut, hU v hvt]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
      C (toE (quadCoeff P u v)) * (C (δ v) * U u + C (δ u) * U v) =
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        C (toE (quadCoeff P u v) * δ v) * U u) +
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        C (toE (quadCoeff P u v) * δ u) * U v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_mul]; ring
  rw [hsplit]
  have hswap : ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
      C (toE (quadCoeff P u v) * δ u) * U v =
      ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u),
        C (toE (quadCoeff P u v) * δ v) * U u := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [quadCoeff_symm P v u]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [map_sum, Finset.sum_mul, ← Finset.sum_union]
  · have hun : S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) ∪
        S.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u) =
        S.erase u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hv, hlt⟩ | ⟨hv, hgt⟩)
        · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hlt), hv⟩
        · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hgt), hv⟩
      · rintro ⟨hvu, hv⟩
        rcases lt_or_gt_of_ne (fun he ↦ hvu ((Fintype.equivFin (Vertex 4)).injective he)) with h | h
        · right; exact ⟨hv, h⟩
        · left; exact ⟨hv, h⟩
    rw [hun, ← Finset.add_sum_erase S _ hu]
    simp [quadCoeff_self]
  · rw [Finset.disjoint_filter]; intro v _ h1 h2; exact lt_asymm h1 h2

/-- Layer-sum derivative identity for weight 1 (`∂_{s_1} Q = (c/a) G + a Ahat`). -/
private theorem linDeriv_QOneStep_wt1 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (w : Cube.InitialVertex 4 → LayerField K) (i : Fin 5)
    (hU : ∀ v : Vertex 4, v ≠ top4V →
      linDeriv w (UForm (gE P a b c d) i v) = C (if weight v = 1 then 1 else 0)) :
    linDeriv w (QOneStep P a b c d i) =
      C (toE (c / a)) * LForm (gE P a b c d) (gE P a b c d) i +
      C (toE a) * LOneStep P a b c d i := by
  rw [QOneStep, linDeriv_eval₂_Q_poly w _ (fun v ↦ if weight v = 1 then 1 else 0) hU]
  have hX1 := (constGrad_coeffs hQ h1 hg).2.2.1
  have hrhs : C (toE (c / a)) * LForm (gE P a b c d) (gE P a b c d) i +
      C (toE a) * LOneStep P a b c d i =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        C (toE (c / a) * gE P a b c d u + toE a * toE (hK P u)) * UForm (gE P a b c d) i u := by
    simp only [LOneStep, LForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun v _ ↦ v.val) (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ ?_)
    rw [map_add, map_mul, map_mul]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 2
  have hsum : ∑ v ∈ Finset.univ.filter (· ≠ top4V),
      toE (quadCoeff P u v) * (if weight v = 1 then (1 : LayerField K) else 0) =
      toE (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1), quadCoeff P u v) := by
    have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
        (Finset.univ.filter (· ≠ top4V)).filter (fun v : Vertex 4 ↦ weight v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightFin5, Fin.ext_iff, Fin.val_one]
      constructor
      · intro h; refine ⟨fun ht ↦ ?_, h⟩
        rw [ht, weight_top4V] at h; omega
      · exact fun h ↦ h.2
    rw [hfilt, map_sum]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, hX1 u, hg u, map_add, map_mul, map_mul]

/-- Layer-sum derivative identity for weight 2 (`∂_{s_2} Q = (d/a) G + c Ahat`). -/
private theorem linDeriv_QOneStep_wt2 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (w : Cube.InitialVertex 4 → LayerField K) (i : Fin 5)
    (hU : ∀ v : Vertex 4, v ≠ top4V →
      linDeriv w (UForm (gE P a b c d) i v) = C (if weight v = 2 then 1 else 0)) :
    linDeriv w (QOneStep P a b c d i) =
      C (toE (d / a)) * LForm (gE P a b c d) (gE P a b c d) i +
      C (toE c) * LOneStep P a b c d i := by
  rw [QOneStep, linDeriv_eval₂_Q_poly w _ (fun v ↦ if weight v = 2 then 1 else 0) hU]
  have hX2 := (constGrad_coeffs hQ h1 hg).2.2.2.1
  have hrhs : C (toE (d / a)) * LForm (gE P a b c d) (gE P a b c d) i +
      C (toE c) * LOneStep P a b c d i =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        C (toE (d / a) * gE P a b c d u + toE c * toE (hK P u)) * UForm (gE P a b c d) i u := by
    simp only [LOneStep, LForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun v _ ↦ v.val) (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ ?_)
    rw [map_add, map_mul, map_mul]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 2
  have hsum : ∑ v ∈ Finset.univ.filter (· ≠ top4V),
      toE (quadCoeff P u v) * (if weight v = 2 then (1 : LayerField K) else 0) =
      toE (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2), quadCoeff P u v) := by
    have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
        (Finset.univ.filter (· ≠ top4V)).filter (fun v : Vertex 4 ↦ weight v = 2) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightFin5, Fin.ext_iff, Fin.val_two]
      constructor
      · intro h; refine ⟨fun ht ↦ ?_, h⟩
        rw [ht, weight_top4V] at h; omega
      · exact fun h ↦ h.2
    rw [hfilt, map_sum]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, hX2 u, hg u, map_add, map_mul, map_mul]

private theorem linDeriv_UForm (w : Cube.InitialVertex 4 → LayerField K)
    (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4) :
    linDeriv w (UForm g i v) = C (∑ M, w M * uCoeff g i v M) := by
  rw [UForm_eq_sum_single g i v, linDeriv_linear]

private theorem sum_mul_f_eq_zero_of_linDeriv_UForm_zero
    {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (w : Cube.InitialVertex 4 → LayerField K) (i : Fin 5)
    (hLi : LOneStep P a b c d i ≠ 0)
    (hU : ∀ v : Vertex 4, v ≠ top4V → linDeriv w (UForm (gE P a b c d) i v) = 0) :
    ∑ M : Cube.InitialVertex 4, w M * f M = 0 := by
  have hQ0 : linDeriv w (QOneStep P a b c d i) = 0 := by
    rw [QOneStep, linDeriv_eval₂_Q_poly w _ (fun _ ↦ 0) (fun v hv ↦ by simpa using hU v hv)]
    simp
  have hL0 : linDeriv w (LOneStep P a b c d i) = 0 := by
    rw [LOneStep, LForm, linDeriv_sum]
    apply Finset.sum_eq_zero; intro v _
    rw [linDeriv_C_mul, hU v.val v.property, mul_zero]
  have hleib := congrArg (linDeriv w) (hQF i)
  rw [hQ0, linDeriv_mul, hL0, mul_zero, add_zero, linDeriv_linear] at hleib
  have hc0 : (C (∑ M, w M * f M) : DevRing K) = 0 :=
    (mul_eq_zero.mp hleib.symm).resolve_left hLi
  exact C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using hc0)

private theorem f_eq_zero_of_uCoeff_zero
    {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (i : Fin 5) (hLi : LOneStep P a b c d i ≠ 0) (M : Cube.InitialVertex 4)
    (hM : ∀ v : Vertex 4, v ≠ top4V → uCoeff (gE P a b c d) i v M = 0) :
    f M = 0 := by
  have h := sum_mul_f_eq_zero_of_linDeriv_UForm_zero hQF
    (fun N ↦ if N = M then 1 else 0) i hLi fun v hv ↦ by
      rw [linDeriv_UForm]
      have hs : ∑ N : Cube.InitialVertex 4, (if N = M then (1 : LayerField K) else 0) *
          uCoeff (gE P a b c d) i v N = 0 := by
        rw [Finset.sum_eq_single M]
        · simp [hM v hv]
        · intro N _ hNM; simp [hNM]
        · intro hm; exact absurd (Finset.mem_univ M) hm
      rw [hs, map_zero]
  rw [Finset.sum_eq_single M] at h
  · simpa using h
  · intro N _ hNM; simp [hNM]
  · intro hm; exact absurd (Finset.mem_univ M) hm

/-! ### Part 2: Sparse-gradient consequences when `c = 0` or `d = 0` (§3) -/

private theorem weight_two_zero_of_sparse {a d : K} {g : Vertex 4 → K}
    (hgs : IsSparseGrad a 0 d g) : ∀ v : Vertex 4, weight v = 2 → g v = 0 := by
  rcases hgs with ⟨_, _, h2 | hE | hI⟩
  · rcases h2 with ⟨r, s, _, _, _, _, _, hpair, _, _⟩
    intro v hv; rw [hpair v hv]; split_ifs <;> rfl
  · rcases hE with ⟨_, _, _, _, _, _, _, _, hp | hp | ⟨hp, _⟩⟩ |
        ⟨_, _, _, _, _, _, _, _, hp | hp | ⟨hp, _⟩⟩
    all_goals (intro v hv; rw [hp v hv]; split_ifs <;> rfl)
  · rcases hI with ⟨_, _, _, _, _, _, hp | hp | hp | h6⟩ |
        ⟨_, _, _, _, _, _, hp | hp | hp | h6⟩
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv
      rcases eq_pairV_of_weight_two hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h6]
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv; rw [hp v hv]; split_ifs <;> rfl
    · intro v hv
      rcases eq_pairV_of_weight_two hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h6]

private theorem weight_three_zero_of_sparse {a c : K} {g : Vertex 4 → K}
    (hgs : IsSparseGrad a c 0 g) : ∀ v : Vertex 4, weight v = 3 → g v = 0 := by
  intro v hv
  have hlag : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx v hv).symm
  rw [hlag]
  rcases hgs with ⟨_, _, h2 | hE | hI⟩
  · rcases h2 with ⟨_, _, _, _, _, _, _, _, h3, _⟩; exact h3 _
  · rcases hE with ⟨_, _, _, _, h0, h1, h2, h3, _⟩ | ⟨_, _, _, _, h0, h1, h2, h3, _⟩
    all_goals (generalize lagW3Idx v = k; fin_cases k <;> assumption)
  · rcases hI with ⟨_, _, _, _, h3, _, _⟩ | ⟨_, _, _, _, h3, _, _⟩ <;> exact h3 _

private theorem sing_support_le_two_of_sparse {a c d : K} {g : Vertex 4 → K}
    (hgs : IsSparseGrad a c d g) :
    ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ ∀ k : Fin 4, k ∉ s → g (singV k) = 0 := by
  rcases hgs with ⟨_, _, h2 | hE | hI⟩
  · rcases h2 with ⟨r, s, _, _, _, _, hother, _, _, _⟩
    refine ⟨{r, s}, Finset.card_le_two, fun k hk ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hother k hk.1 hk.2
  · rcases hE with ⟨_, h1, h2, h3, _⟩ | ⟨h0, h1, h2, _, _⟩
    · refine ⟨{0}, by simp, fun k hk ↦ ?_⟩
      fin_cases k
      · exact absurd (by simp) hk
      · exact h1
      · exact h2
      · exact h3
    · refine ⟨{3}, by simp, fun k hk ↦ ?_⟩
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact absurd (by simp) hk
  · rcases hI with ⟨h0, _, h2, h3, _⟩ | ⟨h0, h1, _, h3, _⟩
    · refine ⟨{1}, by simp, fun k hk ↦ ?_⟩
      fin_cases k
      · exact h0
      · exact absurd (by simp) hk
      · exact h2
      · exact h3
    · refine ⟨{2}, by simp, fun k hk ↦ ?_⟩
      fin_cases k
      · exact h0
      · exact h1
      · exact absurd (by simp) hk
      · exact h3

/-! ### Part 3: Exclusion when `c = d = 0` (§4) -/

/-- If `p, r : Fin 4 → K` each vanish outside a set of size at most 2, then `singletonBlock r p`
has at least 3 nonzero rows. -/
private theorem card_nonzero_rows_ge_three {r p : Fin 4 → K}
    (hr : ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ ∀ k : Fin 4, k ∉ s → r k = 0)
    (hp : ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ ∀ k : Fin 4, k ∉ s → p k = 0) :
    ∃ T : Finset (Fin 5), 3 ≤ T.card ∧ ∀ i ∈ T, ∃ k : Fin 5, singletonBlock r p i k ≠ 0 := by
  classical
  rcases hr with ⟨sr, hsr_card, hsr_zero⟩
  rcases hp with ⟨sp, hsp_card, hsp_zero⟩
  let nz : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 ↦ ∃ k : Fin 5, singletonBlock r p i k ≠ 0)
  refine ⟨nz, ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  by_contra hlt
  have hle : nz.card ≤ 2 := by omega
  have hcompl : 3 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ ∀ k : Fin 5, singletonBlock r p i k = 0)).card := by
    have hsum : nz.card +
        (Finset.univ.filter (fun i : Fin 5 ↦ ∀ k : Fin 5, singletonBlock r p i k = 0)).card = 5 := by
      have hdisj : Disjoint nz
          (Finset.univ.filter (fun i : Fin 5 ↦ ∀ k : Fin 5, singletonBlock r p i k = 0)) := by
        rw [Finset.disjoint_filter]; intro i _ ⟨k, hk⟩ hall; exact hk (hall k)
      have hun : nz ∪
          Finset.univ.filter (fun i : Fin 5 ↦ ∀ k : Fin 5, singletonBlock r p i k = 0) = Finset.univ := by
        ext i; simp only [nz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : ∀ k : Fin 5, singletonBlock r p i k = 0
        · right; exact h
        · left; push Not at h; exact h
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl
  have hS3 := Finset.card_eq_three.mp hScard
  rcases hS3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hza : ∀ m, singletonBlock r p a m = 0 := (Finset.mem_filter.mp (hSsub (by simp))).2
  have hzb : ∀ m, singletonBlock r p b m = 0 := (Finset.mem_filter.mp (hSsub (by simp))).2
  have hzc : ∀ m, singletonBlock r p c m = 0 := (Finset.mem_filter.mp (hSsub (by simp))).2
  have hsorted : ∃ i j k : Fin 5, i < j ∧ j < k ∧
      (∀ m, singletonBlock r p i m = 0) ∧ (∀ m, singletonBlock r p j m = 0) ∧
      (∀ m, singletonBlock r p k m = 0) := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact ⟨a, b, c, h1, h3, hza, hzb, hzc⟩
    · exact ⟨a, c, b, h2, h3, hza, hzc, hzb⟩
    · exact absurd (lt_trans h1 h3) (lt_asymm h2)
    · exact ⟨c, a, b, h2, h1, hzc, hza, hzb⟩
    · exact ⟨b, a, c, h1, h2, hzb, hza, hzc⟩
    · exact absurd (lt_trans h3 h1) (lt_asymm h2)
    · exact ⟨b, c, a, h3, h2, hzb, hzc, hza⟩
    · exact ⟨c, b, a, h3, h1, hzc, hzb, hza⟩
  rcases hsorted with ⟨i, j, k, hij, hjk, hzi, hzj, hzk⟩
  have hrange : ∀ (x y : Fin 5), x < y →
      (∀ m, singletonBlock r p x m = 0) → (∀ m, singletonBlock r p y m = 0) →
      ∀ n : Fin 4, x.val ≤ n.val → n.val < y.val → r n * p n = 1 := by
    intro x y hxy hzx hzy
    have hxlt := x.isLt; have hylt := y.isLt
    have hsum_eq (m : Fin 5) :
        ∑ n ∈ Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < y.val),
          (1 - r n * p n) * ((if m = n.castSucc then (1 : K) else 0) - (if m = n.succ then 1 else 0)) = 0 := by
      have htel : ∀ d : ℕ, ∀ (hd : x.val + d < 5),
          ∑ n ∈ Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + d),
            (singletonBlock r p n.castSucc m - singletonBlock r p n.succ m) =
          singletonBlock r p x m - singletonBlock r p ⟨x.val + d, hd⟩ m := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hemp : Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + 0) = ∅ := by
            ext n; simp
          rw [hemp, Finset.sum_empty]
          have : (⟨x.val + 0, hd⟩ : Fin 5) = x := Fin.ext (by simp)
          rw [this, sub_self]
        | succ d ih =>
          intro hd
          have hlt4 : x.val + d < 4 := by omega
          let nf : Fin 4 := ⟨x.val + d, hlt4⟩
          have hsplit : Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + (d + 1)) =
              insert nf (Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + d)) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, nf]; omega
          have hnm : nf ∉ Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + d) := by
            simp [nf]
          rw [hsplit, Finset.sum_insert hnm, ih (by omega)]
          have hcs : nf.castSucc = ⟨x.val + d, by omega⟩ := Fin.ext rfl
          have hsc : nf.succ = ⟨x.val + (d + 1), hd⟩ := Fin.ext rfl
          rw [hcs, hsc]; ring
      have hdiff := htel (y.val - x.val) (by omega)
      have hy_eq : (⟨x.val + (y.val - x.val), by omega⟩ : Fin 5) = y := Fin.ext (by dsimp; omega)
      rw [hy_eq, hzx m, hzy m, sub_self] at hdiff
      have hsame : Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < y.val) =
          Finset.univ.filter (fun n : Fin 4 ↦ x.val ≤ n.val ∧ n.val < x.val + (y.val - x.val)) := by
        ext n; simp; omega
      rw [hsame]
      refine (Finset.sum_congr rfl fun n _ ↦ (singletonBlock_row_sub r p n m).symm).trans hdiff
    intro n hxn hny
    suffices h0 : ∀ t : ℕ, ∀ (n : Fin 4), x.val ≤ n.val → n.val < y.val → n.val - x.val ≤ t →
        1 - r n * p n = 0 by
      have := h0 (n.val - x.val) n hxn hny (le_refl _)
      linear_combination -this
    intro t
    induction t with
    | zero =>
      intro n hxn hny hle0
      have hnx : n.val = x.val := by omega
      have h := hsum_eq n.castSucc
      rw [Finset.sum_eq_single n] at h
      · have hne : n.castSucc ≠ n.succ := castSucc_ne_succ n
        simpa [hne] using h
      · intro m hm hmn
        have h1 : n.castSucc ≠ m.castSucc := fun he ↦ hmn (Fin.castSucc_injective 4 he).symm
        have h2 : n.castSucc ≠ m.succ := fun he ↦ by
          have := congrArg Fin.val he; simp at this
          have := (Finset.mem_filter.mp hm).2.1; omega
        simp [h1, h2]
      · intro hnm
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hxn, hny⟩) hnm
    | succ t ih =>
      intro n hxn hny hlet
      by_cases hprev : n.val - x.val ≤ t
      · exact ih n hxn hny hprev
      · have hcur : n.val = x.val + t + 1 := by omega
        let nprev : Fin 4 := ⟨n.val - 1, by omega⟩
        have hprev0 : 1 - r nprev * p nprev = 0 :=
          ih nprev (by simp [nprev]; omega) (by simp [nprev]; omega) (by simp [nprev]; omega)
        have h := hsum_eq n.castSucc
        have hkill (m : Fin 4) (hm : m ∈ Finset.univ.filter (fun m : Fin 4 ↦ x.val ≤ m.val ∧ m.val < y.val))
            (hmn : m ≠ n) :
            (1 - r m * p m) * ((if n.castSucc = m.castSucc then (1 : K) else 0) - (if n.castSucc = m.succ then 1 else 0)) = 0 := by
          by_cases hms : n.castSucc = m.succ
          · have hmeq : m = nprev := Fin.ext (by have := congrArg Fin.val hms; simp [nprev] at this ⊢; omega)
            rw [hmeq, hprev0, zero_mul]
          · have hmc : n.castSucc ≠ m.castSucc := fun he ↦ hmn (Fin.castSucc_injective 4 he).symm
            simp [hmc, hms]
        rw [Finset.sum_eq_single n hkill (fun hnm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hxn, hny⟩) hnm)] at h
        have hne : n.castSucc ≠ n.succ := castSucc_ne_succ n
        simpa [hne] using h
  have hall : ∀ n : Fin 4, i.val ≤ n.val → n.val < k.val → r n * p n = 1 :=
    hrange i k (lt_trans hij hjk) hzi hzk
  have hsub_r : Finset.univ.filter (fun n : Fin 4 ↦ i.val ≤ n.val ∧ n.val < k.val) ⊆ sr := by
    intro n hn
    have h1 := hall n (Finset.mem_filter.mp hn).2.1 (Finset.mem_filter.mp hn).2.2
    by_contra hns
    rw [hsr_zero n hns, zero_mul] at h1; exact zero_ne_one h1
  have hcard_int : (Finset.univ.filter (fun n : Fin 4 ↦ i.val ≤ n.val ∧ n.val < k.val)).card = k.val - i.val :=
    card_fin4_interval i k (lt_trans hij hjk)
  have hk_le : k.val - i.val ≤ 2 := by
    rw [← hcard_int]; exact (Finset.card_le_card hsub_r).trans hsr_card
  have hk_eq : k.val = i.val + 2 := by
    have : i.val < j.val := hij; have : j.val < k.val := hjk; omega
  have hsupp_r : sr = Finset.univ.filter (fun n : Fin 4 ↦ i.val ≤ n.val ∧ n.val < k.val) :=
    (Finset.eq_of_subset_of_card_le hsub_r (by rw [hcard_int]; omega)).symm
  have hr_zero : ∀ n : Fin 4, ¬(i.val ≤ n.val ∧ n.val < k.val) → r n = 0 := by
    intro n hn
    apply hsr_zero n
    rw [hsupp_r]; simp [hn]
  have hilt := i.isLt; have hklt := k.isLt
  let i1 : Fin 5 := ⟨i.val + 1, by omega⟩
  let i2 : Fin 5 := ⟨i.val + 2, by omega⟩
  let n1 : Fin 4 := ⟨i.val + 1, by omega⟩
  have hM := hzi i1
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply] at hM
  have hi_ne_i1 : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this
  simp only [hi_ne_i1, ite_false, zero_sub, neg_eq_zero] at hM
  have honly : ∑ m : Fin 5, zeroDiagMat r i m * zeroDiagMat p m i1 = r n1 * p n1 := by
    rw [Finset.sum_eq_single i2]
    · have hi_ne_i2 : i ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i2] at this
      have hi2_ne_i1 : i2 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i2] at this
      have hell1 : ell i i2 = n1 := by ext; simp [ell, i2, n1]
      have hell2 : ell i2 i1 = n1 := by ext; simp [ell, i1, i2, n1]
      simp [zeroDiagMat, hi_ne_i2, hi2_ne_i1, hell1, hell2]
    · intro m _ hmi2
      by_cases hmi : m = i
      · subst hmi; simp [zeroDiagMat]
      · by_cases hmi1 : m = i1
        · subst hmi1; simp [zeroDiagMat]
        · have hout : ¬(i.val ≤ (ell i m).val ∧ (ell i m).val < k.val) := by
            have hmlt := m.isLt
            have hm_ne_i : m.val ≠ i.val := fun h ↦ hmi (Fin.ext h)
            have hm_ne_i1 : m.val ≠ i.val + 1 := fun h ↦ hmi1 (Fin.ext h)
            have hm_ne_i2 : m.val ≠ i.val + 2 := fun h ↦ hmi2 (Fin.ext h)
            simp only [ell]; split_ifs <;> dsimp <;> omega
          simp [zeroDiagMat, Ne.symm hmi, hr_zero (ell i m) hout]
    · intro h; exact absurd (Finset.mem_univ i2) h
  rw [honly, hall n1 (by simp [n1]) (by simp [n1]; omega)] at hM
  exact one_ne_zero hM

/-- Helper: `c = d = 0` exclusion (§4 of `o1-one-step-zero-middle-exclusion.md`). -/
private theorem not_zero_c_and_d {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b : K} (h1 : IsOneStepLayerForm P a b 0 0)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b 0 0 v = toE (g v))
    (hgs : IsSparseGrad a 0 0 g)
    (hhs : IsSparseGrad a⁻¹ 0 0 (fun v ↦ hK P (vertexComplement v)))
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b 0 0 i = LOneStep P a b 0 0 i * ∑ M, C (f M) * X M) :
    False := by
  have ha : a ≠ 0 := h1.1
  have hg2 : ∀ v : Vertex 4, weight v = 2 → g v = 0 := weight_two_zero_of_sparse hgs
  have hh1 : ∀ v : Vertex 4, weight v = 1 → hK P v = 0 := by
    intro v hv
    have hw3 : weight (vertexComplement v) = 3 := by revert v hv; decide
    have := weight_three_zero_of_sparse hhs (vertexComplement v) hw3
    simpa [vertexComplement_involutive] using this
  have hp_supp := sing_support_le_two_of_sparse hgs
  have hr_supp : ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ ∀ k : Fin 4, k ∉ s → hK P (lagW3 k) = 0 := by
    have hcomp : ∀ k : Fin 4, vertexComplement (singV k) = lagW3 k := by decide
    rcases sing_support_le_two_of_sparse hhs with ⟨s, hsc, hsz⟩
    exact ⟨s, hsc, fun k hk ↦ by simpa [hcomp k] using hsz k hk⟩
  obtain ⟨T, hT3, hTnz⟩ := card_nonzero_rows_ge_three hr_supp hp_supp
  have hT_L : ∀ i ∈ T, LOneStep P a b 0 0 i ≠ 0 := by
    intro i hi hLi0
    rcases hTnz i hi with ⟨k, hk⟩
    have hcoeff := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit k) 1)) hLi0
    rw [AddMonoidAlgebra.coeff_zero, LOneStep, coeff_LForm_singInit _ _ (by rw [hK_bot hQ h1, map_one])] at hcoeff
    have heq : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b 0 0 (singV n)) i k =
        toE (singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) i k) := by
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        zeroDiagMat, hg, map_sub, map_sum, map_mul]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [heq] at hcoeff
    exact hk (toE_injective (by simpa using hcoeff))
  have hf_pair : ∀ M : Cube.InitialVertex 4, weight M.val = 2 → f M = 0 := by
    intro M hMw
    have hMcard : (Finset.univ.filter (fun i : Fin 5 ↦ M.val i = true)).card = 2 := hMw
    have hex : ∃ i ∈ T, M.val i = false := by
      by_contra hall
      push Not at hall
      have hsub : T ⊆ Finset.univ.filter (fun i : Fin 5 ↦ M.val i = true) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        cases h : M.val i
        · exact absurd h (hall i hi)
        · rfl
      have := Finset.card_le_card hsub
      omega
    rcases hex with ⟨i, hiT, hMi⟩
    apply f_eq_zero_of_uCoeff_zero hQF i (hT_L i hiT) M
    intro v hv
    rw [uCoeff_eq]
    by_cases hw1 : weight (Fin.insertNth i true v : Vertex 5) < 4
    · simp only [hw1, ite_true]
      have hne : (Fin.insertNth i true v : Vertex 5) ≠ M.val := fun heq ↦ by
        rw [← heq] at hMi; simp at hMi
      simp [hne]
    · simp only [hw1, hv, ite_false]
      by_cases hmiss : M.val (missCoord (Fin.insertNth i true v)) = false
      · simp only [hmiss, ite_true]
        have hwM : weight (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val : Vertex 4) = 2 := by
          have := Cube.CountingCompletion.weight_insertNth (missCoord (Fin.insertNth i true v)) false
            (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val)
          have hins : (Fin.insertNth (missCoord (Fin.insertNth i true v)) false
              (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val) : Vertex 5) = M.val := by
            rw [← hmiss, Fin.insertNth_self_removeNth]
          rw [hins, hMw] at this; simpa using this.symm
        rw [hg, hg2 _ hwM, map_zero, neg_zero]
      · simp [hmiss]
  obtain ⟨i, hiT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hLi : LOneStep P a b 0 0 i ≠ 0 := hT_L i hiT
  set w : Cube.InitialVertex 4 → LayerField K :=
    fun M ↦ if M.val i = true ∧ weight M.val = 2 then 1 else 0
  have hUw : ∀ v : Vertex 4, v ≠ top4V →
      linDeriv w (UForm (gE P a b 0 0) i v) = C (if weight v = 1 then 1 else 0) := by
    intro v hv
    rw [linDeriv_UForm]
    congr 1
    by_cases hv1 : weight v = 1
    · simp only [hv1, ite_true]
      have hw4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by
        rw [weight_insertNth_true_lt4_iff]; omega
      let Mv : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v, hw4⟩
      rw [Finset.sum_eq_single Mv]
      · have hMw : weight Mv.val = 2 := by
          have := Cube.CountingCompletion.weight_insertNth i true v; simp [Mv, hv1] at this ⊢; exact this
        have hMi : Mv.val i = true := by simp [Mv]
        simp [w, hMw, uCoeff_eq, Mv]
      · intro N _ hNM
        simp only [uCoeff_eq, hw4, ite_true]
        have hne : (Fin.insertNth i true v : Vertex 5) ≠ N.val := fun h ↦ hNM (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ Mv) hm
    · simp only [hv1, ite_false]
      apply Finset.sum_eq_zero; intro N _
      by_cases hN : N.val i = true ∧ weight N.val = 2
      · simp only [w, hN, and_self, ite_true, one_mul, uCoeff_eq]
        by_cases hw1 : weight (Fin.insertNth i true v : Vertex 5) < 4
        · simp only [hw1, ite_true]
          have hne : (Fin.insertNth i true v : Vertex 5) ≠ N.val := fun heq ↦ by
            have := Cube.CountingCompletion.weight_insertNth i true v
            rw [heq, hN.2] at this; simp at this; omega
          simp [hne]
        · simp only [hw1, hv, ite_false]
          by_cases hmiss : N.val (missCoord (Fin.insertNth i true v)) = false
          · simp only [hmiss, ite_true]
            have hwN : weight (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val : Vertex 4) = 2 := by
              have := Cube.CountingCompletion.weight_insertNth (missCoord (Fin.insertNth i true v)) false
                (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val)
              have hins : (Fin.insertNth (missCoord (Fin.insertNth i true v)) false
                  (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val) : Vertex 5) = N.val := by
                rw [← hmiss, Fin.insertNth_self_removeNth]
              rw [hins, hN.2] at this; simpa using this.symm
            rw [hg, hg2 _ hwN, map_zero, neg_zero]
          · simp [hmiss]
      · simp [w, hN]
  have hQ_deriv := linDeriv_QOneStep_wt1 hQ h1 hg w i hUw
  simp only [zero_div, map_zero, zero_mul, zero_add] at hQ_deriv
  have hL_deriv : linDeriv w (LOneStep P a b 0 0 i) = 0 := by
    rw [LOneStep, LForm, linDeriv_sum]
    apply Finset.sum_eq_zero; intro v _
    rw [linDeriv_C_mul, hUw v.val v.property]
    by_cases hv1 : weight v.val = 1
    · simp [hv1, hh1 v.val hv1]
    · simp [hv1]
  have hF_deriv : linDeriv w (∑ M, C (f M) * X M) = 0 := by
    rw [linDeriv_linear]
    have hs : ∑ M : Cube.InitialVertex 4, w M * f M = 0 := by
      apply Finset.sum_eq_zero; intro M _
      by_cases hM : M.val i = true ∧ weight M.val = 2
      · simp [w, hM, hf_pair M hM.2]
      · simp [w, hM]
    rw [hs, map_zero]
  have hleib := congrArg (linDeriv w) (hQF i)
  rw [hQ_deriv, linDeriv_mul, hL_deriv, hF_deriv, mul_zero, mul_zero, add_zero] at hleib
  have hca : (C (toE a) : DevRing K) = 0 := (mul_eq_zero.mp hleib).resolve_right hLi
  have ha0E : toE a = 0 := C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using hca)
  exact ha (toE_injective (by simpa using ha0E))

/-! ### Part 4: Exclusion when `d = 0, c ≠ 0` (§§5–6) -/

private theorem not_d_zero_of_four_active {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c : K} (h1 : IsOneStepLayerForm P a b c 0) (hc : c ≠ 0)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c 0 v = toE (g v))
    (hg3 : ∀ v : Vertex 4, weight v = 3 → g v = 0)
    (hh2 : ∀ v : Vertex 4, weight v = 2 → hK P v = 0)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c 0 i = LOneStep P a b c 0 i * ∑ M, C (f M) * X M)
    {T : Finset (Fin 5)} (hT4 : 4 ≤ T.card) (hT_L : ∀ i ∈ T, LOneStep P a b c 0 i ≠ 0) :
    False := by
  have hf_triple : ∀ M : Cube.InitialVertex 4, weight M.val = 3 → f M = 0 := by
    intro M hMw
    have hMcard : (Finset.univ.filter (fun i : Fin 5 ↦ M.val i = true)).card = 3 := hMw
    have hex : ∃ i ∈ T, M.val i = false := by
      by_contra hall
      push Not at hall
      have hsub : T ⊆ Finset.univ.filter (fun i : Fin 5 ↦ M.val i = true) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        cases h : M.val i
        · exact absurd h (hall i hi)
        · rfl
      have := Finset.card_le_card hsub
      omega
    rcases hex with ⟨i, hiT, hMi⟩
    apply f_eq_zero_of_uCoeff_zero hQF i (hT_L i hiT) M
    intro v hv
    rw [uCoeff_eq]
    by_cases hw1 : weight (Fin.insertNth i true v : Vertex 5) < 4
    · simp only [hw1, ite_true]
      have hne : (Fin.insertNth i true v : Vertex 5) ≠ M.val := fun heq ↦ by
        rw [← heq] at hMi; simp at hMi
      simp [hne]
    · simp only [hw1, hv, ite_false]
      by_cases hmiss : M.val (missCoord (Fin.insertNth i true v)) = false
      · simp only [hmiss, ite_true]
        have hwM : weight (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val : Vertex 4) = 3 := by
          have := Cube.CountingCompletion.weight_insertNth (missCoord (Fin.insertNth i true v)) false
            (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val)
          have hins : (Fin.insertNth (missCoord (Fin.insertNth i true v)) false
              (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val) : Vertex 5) = M.val := by
            rw [← hmiss, Fin.insertNth_self_removeNth]
          rw [hins, hMw] at this; simpa using this.symm
        rw [hg, hg3 _ hwM, map_zero, neg_zero]
      · simp [hmiss]
  obtain ⟨i, hiT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hLi : LOneStep P a b c 0 i ≠ 0 := hT_L i hiT
  set w : Cube.InitialVertex 4 → LayerField K :=
    fun M ↦ if M.val i = true ∧ weight M.val = 3 then 1 else 0
  have hUw : ∀ v : Vertex 4, v ≠ top4V →
      linDeriv w (UForm (gE P a b c 0) i v) = C (if weight v = 2 then 1 else 0) := by
    intro v hv
    rw [linDeriv_UForm]
    congr 1
    by_cases hv2 : weight v = 2
    · simp only [hv2, ite_true]
      have hw4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by
        rw [weight_insertNth_true_lt4_iff]; omega
      let Mv : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v, hw4⟩
      rw [Finset.sum_eq_single Mv]
      · have hMw : weight Mv.val = 3 := by
          have := Cube.CountingCompletion.weight_insertNth i true v; simp [Mv, hv2] at this ⊢; exact this
        have hMi : Mv.val i = true := by simp [Mv]
        simp [w, hMw, uCoeff_eq, Mv]
      · intro N _ hNM
        simp only [uCoeff_eq, hw4, ite_true]
        have hne : (Fin.insertNth i true v : Vertex 5) ≠ N.val := fun h ↦ hNM (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ Mv) hm
    · simp only [hv2, ite_false]
      apply Finset.sum_eq_zero; intro N _
      by_cases hN : N.val i = true ∧ weight N.val = 3
      · simp only [w, hN, and_self, ite_true, one_mul, uCoeff_eq]
        by_cases hw1 : weight (Fin.insertNth i true v : Vertex 5) < 4
        · simp only [hw1, ite_true]
          have hne : (Fin.insertNth i true v : Vertex 5) ≠ N.val := fun heq ↦ by
            have := Cube.CountingCompletion.weight_insertNth i true v
            rw [heq, hN.2] at this; simp at this; omega
          simp [hne]
        · simp only [hw1, hv, ite_false]
          by_cases hmiss : N.val (missCoord (Fin.insertNth i true v)) = false
          · simp only [hmiss, ite_true]
            have hwN : weight (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val : Vertex 4) = 3 := by
              have := Cube.CountingCompletion.weight_insertNth (missCoord (Fin.insertNth i true v)) false
                (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val)
              have hins : (Fin.insertNth (missCoord (Fin.insertNth i true v)) false
                  (Fin.removeNth (missCoord (Fin.insertNth i true v)) N.val) : Vertex 5) = N.val := by
                rw [← hmiss, Fin.insertNth_self_removeNth]
              rw [hins, hN.2] at this; simpa using this.symm
            rw [hg, hg3 _ hwN, map_zero, neg_zero]
          · simp [hmiss]
      · simp [w, hN]
  have hQ_deriv := linDeriv_QOneStep_wt2 hQ h1 hg w i hUw
  simp only [zero_div, map_zero, zero_mul, zero_add] at hQ_deriv
  have hL_deriv : linDeriv w (LOneStep P a b c 0 i) = 0 := by
    rw [LOneStep, LForm, linDeriv_sum]
    apply Finset.sum_eq_zero; intro v _
    rw [linDeriv_C_mul, hUw v.val v.property]
    by_cases hv2 : weight v.val = 2
    · simp [hv2, hh2 v.val hv2]
    · simp [hv2]
  have hF_deriv : linDeriv w (∑ M, C (f M) * X M) = 0 := by
    rw [linDeriv_linear]
    have hs : ∑ M : Cube.InitialVertex 4, w M * f M = 0 := by
      apply Finset.sum_eq_zero; intro M _
      by_cases hM : M.val i = true ∧ weight M.val = 3
      · simp [w, hM, hf_triple M hM.2]
      · simp [w, hM]
    rw [hs, map_zero]
  have hleib := congrArg (linDeriv w) (hQF i)
  rw [hQ_deriv, linDeriv_mul, hL_deriv, hF_deriv, mul_zero, mul_zero, add_zero] at hleib
  have hcc : (C (toE c) : DevRing K) = 0 := (mul_eq_zero.mp hleib).resolve_right hLi
  have hc0E : toE c = 0 := C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using hcc)
  exact hc (toE_injective (by simpa using hc0E))

/-! ### Exceptional 3-active-slope case (§6) -/

private def gExc (a c : K) (v : Vertex 4) : K :=
  if v = top4V then 1 else if v = singV 0 then a else if v = pairV 0 1 then c else 0

private theorem uCoeff_gExc_w0 (a c : K) (v : Vertex 4) (hv : v ≠ top4V) :
    toE c * uCoeff (toE ∘ gExc a c) 3 v e0M -
    toE a * uCoeff (toE ∘ gExc a c) 3 v e01M -
    toE a * uCoeff (toE ∘ gExc a c) 3 v e02M = 0 := by
  by_cases hw : weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · have h0 : (Fin.insertNth (3 : Fin 5) true v : Vertex 5) ≠ e0M.val := by clear hw hv; revert v; decide
    have h01 : (Fin.insertNth (3 : Fin 5) true v : Vertex 5) ≠ e01M.val := by clear hw hv; revert v; decide
    have h02 : (Fin.insertNth (3 : Fin 5) true v : Vertex 5) ≠ e02M.val := by clear hw hv; revert v; decide
    simp [uCoeff_eq, hw, h0, h01, h02]
  · have hw3 : weight v = 3 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      rw [weight_insertNth_true_lt4_iff] at hw; omega
    rcases eq_lagW3_of_weight_three hw3 with rfl | rfl | rfl | rfl
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 0 := by decide
      simp [uCoeff_eq, hw, hv, hmiss, e0M, e01M, e02M, initMask, vMask5]
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 1 := by decide
      have hm0 : e0M.val 1 = false := by decide
      have hm01 : e01M.val 1 = true := by decide
      have hm02 : e02M.val 1 = false := by decide
      have hr0 : (Fin.removeNth (1 : Fin 5) e0M.val : Vertex 4) = singV 0 := by decide
      have hr02 : (Fin.removeNth (1 : Fin 5) e02M.val : Vertex 4) = pairV 0 1 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm0, hm01, hm02, hr0, hr02, ite_true, ite_false,
        Bool.true_eq_false, Function.comp_apply, gExc, show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide,
        show pairV 0 1 ≠ singV 0 by decide]
      ring
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 2 := by decide
      have hm0 : e0M.val 2 = false := by decide
      have hm01 : e01M.val 2 = false := by decide
      have hm02 : e02M.val 2 = true := by decide
      have hr0 : (Fin.removeNth (2 : Fin 5) e0M.val : Vertex 4) = singV 0 := by decide
      have hr01 : (Fin.removeNth (2 : Fin 5) e01M.val : Vertex 4) = pairV 0 1 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm0, hm01, hm02, hr0, hr01, ite_true, ite_false,
        Bool.true_eq_false, Function.comp_apply, gExc, show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide,
        show pairV 0 1 ≠ singV 0 by decide]
      ring
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 3)) = 4 := by decide
      have hm0 : e0M.val 4 = false := by decide
      have hm01 : e01M.val 4 = false := by decide
      have hm02 : e02M.val 4 = false := by decide
      have hr0 : (Fin.removeNth (4 : Fin 5) e0M.val : Vertex 4) = singV 0 := by decide
      have hr01 : (Fin.removeNth (4 : Fin 5) e01M.val : Vertex 4) = pairV 0 1 := by decide
      have hr02 : (Fin.removeNth (4 : Fin 5) e02M.val : Vertex 4) = pairV 0 2 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm0, hm01, hm02, hr0, hr01, hr02, ite_true, ite_false,
        Function.comp_apply, gExc, map_zero,
        show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide,
        show pairV 0 1 ≠ singV 0 by decide, show pairV 0 2 ≠ top4V by decide,
        show pairV 0 2 ≠ singV 0 by decide, show pairV 0 2 ≠ pairV 0 1 by decide]
      ring

private theorem uCoeff_gExc_w1 (a c : K) (v : Vertex 4) (hv : v ≠ top4V) :
    toE c * uCoeff (toE ∘ gExc a c) 3 v e1M -
    toE a * uCoeff (toE ∘ gExc a c) 3 v e12M = 0 := by
  by_cases hw : weight (Fin.insertNth (3 : Fin 5) true v : Vertex 5) < 4
  · have h1 : (Fin.insertNth (3 : Fin 5) true v : Vertex 5) ≠ e1M.val := by clear hw hv; revert v; decide
    have h12 : (Fin.insertNth (3 : Fin 5) true v : Vertex 5) ≠ e12M.val := by clear hw hv; revert v; decide
    simp [uCoeff_eq, hw, h1, h12]
  · have hw3 : weight v = 3 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      rw [weight_insertNth_true_lt4_iff] at hw; omega
    rcases eq_lagW3_of_weight_three hw3 with rfl | rfl | rfl | rfl
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 0 := by decide
      have hm1 : e1M.val 0 = false := by decide
      have hm12 : e12M.val 0 = false := by decide
      have hr1 : (Fin.removeNth (0 : Fin 5) e1M.val : Vertex 4) = singV 0 := by decide
      have hr12 : (Fin.removeNth (0 : Fin 5) e12M.val : Vertex 4) = pairV 0 1 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm1, hm12, hr1, hr12, ite_true, ite_false,
        Function.comp_apply, gExc, show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide,
        show pairV 0 1 ≠ singV 0 by decide]
      ring
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 1 := by decide
      have hm1 : e1M.val 1 = true := by decide
      have hm12 : e12M.val 1 = true := by decide
      simp [uCoeff_eq, hw, hv, hmiss, hm1, hm12]
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 2 := by decide
      have hm1 : e1M.val 2 = false := by decide
      have hm12 : e12M.val 2 = true := by decide
      have hr1 : (Fin.removeNth (2 : Fin 5) e1M.val : Vertex 4) = singV 1 := by decide
      simp [uCoeff_eq, hw, hv, hmiss, hm1, hm12, hr1, gExc,
        show singV 1 ≠ top4V by decide, show singV 1 ≠ singV 0 by decide,
        show singV 1 ≠ pairV 0 1 by decide]
    · have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 3)) = 4 := by decide
      have hm1 : e1M.val 4 = false := by decide
      have hm12 : e12M.val 4 = false := by decide
      have hr1 : (Fin.removeNth (4 : Fin 5) e1M.val : Vertex 4) = singV 1 := by decide
      have hr12 : (Fin.removeNth (4 : Fin 5) e12M.val : Vertex 4) = pairV 1 2 := by decide
      simp [uCoeff_eq, hw, hv, hmiss, hm1, hm12, hr1, hr12, gExc,
        show singV 1 ≠ top4V by decide, show singV 1 ≠ singV 0 by decide,
        show singV 1 ≠ pairV 0 1 by decide, show pairV 1 2 ≠ top4V by decide,
        show pairV 1 2 ≠ singV 0 by decide, show pairV 1 2 ≠ pairV 0 1 by decide]

private theorem uCoeff_gExc_wΔ {a c : K} (ha : a ≠ 0) (v : Vertex 4) (hv : v ≠ top4V) :
    uCoeff (toE ∘ gExc a c) 2 v e02M + uCoeff (toE ∘ gExc a c) 2 v e12M +
    uCoeff (toE ∘ gExc a c) 2 v e23M + uCoeff (toE ∘ gExc a c) 2 v e24M -
    toE (c / a) * uCoeff (toE ∘ gExc a c) 2 v e0M -
    toE (c / a) * uCoeff (toE ∘ gExc a c) 2 v e1M +
    uCoeff (toE ∘ gExc a c) 2 v e01M =
    if weight v = 1 then 1 else 0 := by
  have hca : toE (c / a) * toE a = toE c := by rw [← map_mul, div_mul_cancel₀ c ha]
  by_cases hw : weight (Fin.insertNth (2 : Fin 5) true v : Vertex 5) < 4
  · have hn0 : (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e0M.val := by clear hw hv; revert v; decide
    have hn1 : (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e1M.val := by clear hw hv; revert v; decide
    have hn01 : (Fin.insertNth (2 : Fin 5) true v : Vertex 5) ≠ e01M.val := by clear hw hv; revert v; decide
    simp only [uCoeff_eq, hw, ite_true, hn0, hn1, hn01, ite_false, mul_zero, sub_zero, add_zero]
    by_cases hv1 : weight v = 1
    · simp only [hv1, ite_true]
      rcases eq_singV_of_weight_one hv1 with rfl | rfl | rfl | rfl
      · simp [show (Fin.insertNth (2 : Fin 5) true (singV 0) : Vertex 5) = e02M.val by decide,
          show e02M.val ≠ e12M.val by decide, show e02M.val ≠ e23M.val by decide,
          show e02M.val ≠ e24M.val by decide]
      · simp [show (Fin.insertNth (2 : Fin 5) true (singV 1) : Vertex 5) = e12M.val by decide,
          show e12M.val ≠ e02M.val by decide, show e12M.val ≠ e23M.val by decide,
          show e12M.val ≠ e24M.val by decide]
      · simp [show (Fin.insertNth (2 : Fin 5) true (singV 2) : Vertex 5) = e23M.val by decide,
          show e23M.val ≠ e02M.val by decide, show e23M.val ≠ e12M.val by decide,
          show e23M.val ≠ e24M.val by decide]
      · simp [show (Fin.insertNth (2 : Fin 5) true (singV 3) : Vertex 5) = e24M.val by decide,
          show e24M.val ≠ e02M.val by decide, show e24M.val ≠ e12M.val by decide,
          show e24M.val ≠ e23M.val by decide]
    · simp only [hv1, ite_false]
      have hnp := insertNth_2_ne_pairs_of_wt_ne_one hv1
      simp [hnp.1, hnp.2.1, hnp.2.2.1, hnp.2.2.2]
  · have hw3 : weight v = 3 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      rw [weight_insertNth_true_lt4_iff] at hw; omega
    have hne1 : weight v ≠ 1 := by omega
    simp only [hne1, ite_false]
    rcases eq_lagW3_of_weight_three hw3 with rfl | rfl | rfl | rfl
    · have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 0)) = 0 := by decide
      have hm : e02M.val 0 = true ∧ e12M.val 0 = false ∧ e23M.val 0 = false ∧ e24M.val 0 = false ∧
          e0M.val 0 = true ∧ e1M.val 0 = false ∧ e01M.val 0 = true := by decide
      have hr : (Fin.removeNth (0 : Fin 5) e12M.val : Vertex 4) = pairV 0 1 ∧
          (Fin.removeNth (0 : Fin 5) e23M.val : Vertex 4) = pairV 1 2 ∧
          (Fin.removeNth (0 : Fin 5) e24M.val : Vertex 4) = pairV 1 3 ∧
          (Fin.removeNth (0 : Fin 5) e1M.val : Vertex 4) = singV 0 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_true, ite_false,
        Bool.true_eq_false, Function.comp_apply, gExc, map_zero,
        show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide, show pairV 0 1 ≠ singV 0 by decide,
        show pairV 1 2 ≠ top4V by decide, show pairV 1 2 ≠ singV 0 by decide, show pairV 1 2 ≠ pairV 0 1 by decide,
        show pairV 1 3 ≠ top4V by decide, show pairV 1 3 ≠ singV 0 by decide, show pairV 1 3 ≠ pairV 0 1 by decide]
      linear_combination hca
    · have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 1)) = 1 := by decide
      have hm : e02M.val 1 = false ∧ e12M.val 1 = true ∧ e23M.val 1 = false ∧ e24M.val 1 = false ∧
          e0M.val 1 = false ∧ e1M.val 1 = true ∧ e01M.val 1 = true := by decide
      have hr : (Fin.removeNth (1 : Fin 5) e02M.val : Vertex 4) = pairV 0 1 ∧
          (Fin.removeNth (1 : Fin 5) e23M.val : Vertex 4) = pairV 1 2 ∧
          (Fin.removeNth (1 : Fin 5) e24M.val : Vertex 4) = pairV 1 3 ∧
          (Fin.removeNth (1 : Fin 5) e0M.val : Vertex 4) = singV 0 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_true, ite_false,
        Bool.true_eq_false, Function.comp_apply, gExc, map_zero,
        show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide, show pairV 0 1 ≠ singV 0 by decide,
        show pairV 1 2 ≠ top4V by decide, show pairV 1 2 ≠ singV 0 by decide, show pairV 1 2 ≠ pairV 0 1 by decide,
        show pairV 1 3 ≠ top4V by decide, show pairV 1 3 ≠ singV 0 by decide, show pairV 1 3 ≠ pairV 0 1 by decide]
      linear_combination hca
    · have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 2)) = 3 := by decide
      have hm : e02M.val 3 = false ∧ e12M.val 3 = false ∧ e23M.val 3 = true ∧ e24M.val 3 = false ∧
          e0M.val 3 = false ∧ e1M.val 3 = false ∧ e01M.val 3 = false := by decide
      have hr : (Fin.removeNth (3 : Fin 5) e02M.val : Vertex 4) = pairV 0 2 ∧
          (Fin.removeNth (3 : Fin 5) e12M.val : Vertex 4) = pairV 1 2 ∧
          (Fin.removeNth (3 : Fin 5) e24M.val : Vertex 4) = pairV 2 3 ∧
          (Fin.removeNth (3 : Fin 5) e0M.val : Vertex 4) = singV 0 ∧
          (Fin.removeNth (3 : Fin 5) e1M.val : Vertex 4) = singV 1 ∧
          (Fin.removeNth (3 : Fin 5) e01M.val : Vertex 4) = pairV 0 1 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
        hr.2.2.2.2.2, ite_true, ite_false, Bool.true_eq_false, Function.comp_apply, gExc, map_zero,
        show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide, show pairV 0 1 ≠ singV 0 by decide,
        show singV 1 ≠ top4V by decide, show singV 1 ≠ singV 0 by decide, show singV 1 ≠ pairV 0 1 by decide,
        show pairV 0 2 ≠ top4V by decide, show pairV 0 2 ≠ singV 0 by decide, show pairV 0 2 ≠ pairV 0 1 by decide,
        show pairV 1 2 ≠ top4V by decide, show pairV 1 2 ≠ singV 0 by decide, show pairV 1 2 ≠ pairV 0 1 by decide,
        show pairV 2 3 ≠ top4V by decide, show pairV 2 3 ≠ singV 0 by decide, show pairV 2 3 ≠ pairV 0 1 by decide]
      linear_combination hca
    · have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 3)) = 4 := by decide
      have hm : e02M.val 4 = false ∧ e12M.val 4 = false ∧ e23M.val 4 = false ∧ e24M.val 4 = true ∧
          e0M.val 4 = false ∧ e1M.val 4 = false ∧ e01M.val 4 = false := by decide
      have hr : (Fin.removeNth (4 : Fin 5) e02M.val : Vertex 4) = pairV 0 2 ∧
          (Fin.removeNth (4 : Fin 5) e12M.val : Vertex 4) = pairV 1 2 ∧
          (Fin.removeNth (4 : Fin 5) e23M.val : Vertex 4) = pairV 2 3 ∧
          (Fin.removeNth (4 : Fin 5) e0M.val : Vertex 4) = singV 0 ∧
          (Fin.removeNth (4 : Fin 5) e1M.val : Vertex 4) = singV 1 ∧
          (Fin.removeNth (4 : Fin 5) e01M.val : Vertex 4) = pairV 0 1 := by decide
      simp only [uCoeff_eq, hw, hv, hmiss, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
        hr.2.2.2.2.2, ite_true, ite_false, Bool.true_eq_false, Function.comp_apply, gExc, map_zero,
        show singV 0 ≠ top4V by decide, show pairV 0 1 ≠ top4V by decide, show pairV 0 1 ≠ singV 0 by decide,
        show singV 1 ≠ top4V by decide, show singV 1 ≠ singV 0 by decide, show singV 1 ≠ pairV 0 1 by decide,
        show pairV 0 2 ≠ top4V by decide, show pairV 0 2 ≠ singV 0 by decide, show pairV 0 2 ≠ pairV 0 1 by decide,
        show pairV 1 2 ≠ top4V by decide, show pairV 1 2 ≠ singV 0 by decide, show pairV 1 2 ≠ pairV 0 1 by decide,
        show pairV 2 3 ≠ top4V by decide, show pairV 2 3 ≠ singV 0 by decide, show pairV 2 3 ≠ pairV 0 1 by decide]
      linear_combination hca

/-- The exceptional 3-active-slope case (§6 of `o1-one-step-zero-middle-exclusion.md`). -/
private theorem not_exceptional_three_active {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c : K} (h1 : IsOneStepLayerForm P a b c 0)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c 0 v = toE (g v))
    (hg_eq : ∀ v : Vertex 4, g v = gExc a c v)
    (hh_eq : ∀ v : Vertex 4, hK P v =
      if v = bot4V then 1 else if v = singV 1 then c / a else if v = lagW3 0 then a⁻¹ else 0)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c 0 i = LOneStep P a b c 0 i * ∑ M, C (f M) * X M) :
    False := by
  have ha : a ≠ 0 := h1.1
  have haE : toE a ≠ 0 := fun h ↦ ha (toE_injective (by simpa using h))
  have hgfun : gE P a b c 0 = toE ∘ gExc a c := funext fun v ↦ by rw [hg v, hg_eq v]; rfl
  have hL_act (i : Fin 5) (hi2 : 2 ≤ i.val) : LOneStep P a b c 0 i ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit i) 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, LOneStep, coeff_LForm] at hcoeff
    have hti : (singInit i).val i = true := by simp [singInit]
    have hrem : (Fin.removeNth i (singInit i).val : Vertex 4) = bot4V := removeNth_singInit_self i
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ (singInit i).val j = false),
        toE (hK P (lagW3 (ell i j))) * gE P a b c 0 (Fin.removeNth j (singInit i).val) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2.1
      rw [hh_eq, hg, hg_eq, gExc]
      by_cases h0j : lagW3 (ell i j) = lagW3 0
      · have hell0 : ell i j = 0 := by
          have := congrArg lagW3Idx h0j; simpa [lagW3Idx_lagW3] using this
        have hj0 : j = 0 := eq_zero_of_ell_eq_zero hi2 hji hell0
        subst hj0
        have hrem_ne := removeNth_zero_singInit_ne hi2
        rw [ite_eq_right hrem_ne.1, ite_eq_right hrem_ne.2.1, ite_eq_right hrem_ne.2.2, map_zero, mul_zero]
      · simp [lagW3_ell_ne_bot4V i j, lagW3_ell_ne_singV1 i j, h0j]
    rw [hti, ite_eq_left rfl, hrem, hsum0, hh_eq] at hcoeff
    simp at hcoeff
  have hL3 : LOneStep P a b c 0 3 ≠ 0 := hL_act 3 (by decide)
  have hf_outside : ∀ M : Cube.InitialVertex 4,
      M ≠ e0M → M ≠ e1M → M ≠ e01M → M ≠ e02M → M ≠ e12M → M ≠ e234M → f M = 0 := by
    intro M h0 h1' h01 h02 h12 h234
    rcases M with ⟨m, hm⟩
    have hex := exists_active_miss_exc m hm
      (fun he ↦ h0 (Subtype.ext he)) (fun he ↦ h1' (Subtype.ext he))
      (fun he ↦ h01 (Subtype.ext he)) (fun he ↦ h02 (Subtype.ext he))
      (fun he ↦ h12 (Subtype.ext he)) (fun he ↦ h234 (Subtype.ext he))
    rcases hex with ⟨i, hi2, hMi, hnoZ⟩
    apply f_eq_zero_of_uCoeff_zero hQF i (hL_act i hi2) ⟨m, hm⟩
    intro v hv
    rw [uCoeff_eq]
    by_cases hw1 : weight (Fin.insertNth i true v : Vertex 5) < 4
    · simp only [hw1, ite_true]
      have hne : (Fin.insertNth i true v : Vertex 5) ≠ m := fun heq ↦ by
        rw [← heq] at hMi; simp at hMi
      simp [hne]
    · simp only [hw1, hv, ite_false]
      by_cases hmiss : m (missCoord (Fin.insertNth i true v)) = false
      · simp only [hmiss, ite_true]
        have hrem_top : (Fin.removeNth (missCoord (Fin.insertNth i true v)) m : Vertex 4) ≠ top4V :=
          removeNth_ne_top ⟨m, hm⟩ _ hmiss
        have hnz := hnoZ _ hmiss
        rw [hg, hg_eq, gExc]
        simp [hrem_top, hnz.1, hnz.2]
      · simp [hmiss]
  have hrel0 : toE c * f e0M - toE a * f e01M - toE a * f e02M = 0 := by
    set w0 : Cube.InitialVertex 4 → LayerField K := fun M ↦
      if M = e0M then toE c else if M = e01M then -toE a else if M = e02M then -toE a else 0
    have hS0 : ∀ φ : Cube.InitialVertex 4 → LayerField K,
        ∑ M : Cube.InitialVertex 4, w0 M * φ M =
          toE c * φ e0M - toE a * φ e01M - toE a * φ e02M := by
      intro φ
      rw [← Finset.sum_subset (Finset.subset_univ {e0M, e01M, e02M})]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have hne01 : e01M ≠ e0M := by decide
        have hne02 : e02M ≠ e0M := by decide
        have hne12 : e02M ≠ e01M := by decide
        simp [w0, hne01, hne02, hne12]; ring
      · intro M _ hM
        have : M ≠ e0M ∧ M ≠ e01M ∧ M ≠ e02M := by simpa using hM
        simp [w0, this.1, this.2.1, this.2.2]
    have h0 := sum_mul_f_eq_zero_of_linDeriv_UForm_zero hQF w0 3 hL3 fun v hv ↦ by
      rw [linDeriv_UForm, hS0, hgfun, uCoeff_gExc_w0 a c v hv, map_zero]
    rw [hS0] at h0; exact h0
  have hrel1 : toE c * f e1M - toE a * f e12M = 0 := by
    set w1 : Cube.InitialVertex 4 → LayerField K := fun M ↦
      if M = e1M then toE c else if M = e12M then -toE a else 0
    have hS1 : ∀ φ : Cube.InitialVertex 4 → LayerField K,
        ∑ M : Cube.InitialVertex 4, w1 M * φ M = toE c * φ e1M - toE a * φ e12M := by
      intro φ
      rw [← Finset.sum_subset (Finset.subset_univ {e1M, e12M})]
      · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
        have hne : e12M ≠ e1M := by decide
        simp [w1, hne]; ring
      · intro M _ hM
        have : M ≠ e1M ∧ M ≠ e12M := by simpa using hM
        simp [w1, this.1, this.2]
    have h0 := sum_mul_f_eq_zero_of_linDeriv_UForm_zero hQF w1 3 hL3 fun v hv ↦ by
      rw [linDeriv_UForm, hS1, hgfun, uCoeff_gExc_w1 a c v hv, map_zero]
    rw [hS1] at h0; exact h0
  set wΔ : Cube.InitialVertex 4 → LayerField K := fun M ↦
    if M = e02M then 1 else if M = e12M then 1 else if M = e23M then 1 else if M = e24M then 1
    else if M = e0M then -toE (c / a) else if M = e1M then -toE (c / a) else if M = e01M then 1 else 0
  have hSΔ : ∀ φ : Cube.InitialVertex 4 → LayerField K,
      ∑ M : Cube.InitialVertex 4, wΔ M * φ M =
        φ e02M + φ e12M + φ e23M + φ e24M - toE (c / a) * φ e0M - toE (c / a) * φ e1M + φ e01M := by
    intro φ
    let S7 : Finset (Cube.InitialVertex 4) := {e02M, e12M, e23M, e24M, e0M, e1M, e01M}
    rw [← Finset.sum_subset (Finset.subset_univ S7)]
    · simp only [S7]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hne : e12M ≠ e02M ∧ e23M ≠ e02M ∧ e23M ≠ e12M ∧ e24M ≠ e02M ∧ e24M ≠ e12M ∧ e24M ≠ e23M ∧
          e0M ≠ e02M ∧ e0M ≠ e12M ∧ e0M ≠ e23M ∧ e0M ≠ e24M ∧
          e1M ≠ e02M ∧ e1M ≠ e12M ∧ e1M ≠ e23M ∧ e1M ≠ e24M ∧ e1M ≠ e0M ∧
          e01M ≠ e02M ∧ e01M ≠ e12M ∧ e01M ≠ e23M ∧ e01M ≠ e24M ∧ e01M ≠ e0M ∧ e01M ≠ e1M := by
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩
      simp [wΔ, hne]; ring
    · intro M _ hM
      have hnot : M ≠ e02M ∧ M ≠ e12M ∧ M ≠ e23M ∧ M ≠ e24M ∧ M ≠ e0M ∧ M ≠ e1M ∧ M ≠ e01M := by
        simpa [S7] using hM
      simp [wΔ, hnot]
  have hUΔ : ∀ v : Vertex 4, v ≠ top4V →
      linDeriv wΔ (UForm (gE P a b c 0) 2 v) = C (if weight v = 1 then 1 else 0) := fun v hv ↦ by
    rw [linDeriv_UForm, hSΔ, hgfun, uCoeff_gExc_wΔ ha v hv]
  have hQΔ := linDeriv_QOneStep_wt1 hQ h1 hg wΔ 2 hUΔ
  have hFΔ : linDeriv wΔ (∑ M, C (f M) * X M) = 0 := by
    rw [linDeriv_linear, hSΔ]
    have hf23 : f e23M = 0 := hf_outside e23M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hf24 : f e24M = 0 := hf_outside e24M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hf23, hf24]
    have hca_eq : toE (c / a) = toE c / toE a := map_div₀ toE c a
    have h0 : f e02M + f e12M + 0 + 0 - toE (c / a) * f e0M - toE (c / a) * f e1M + f e01M = 0 := by
      rw [hca_eq]
      field_simp [haE]
      linear_combination -hrel0 - hrel1
    rw [h0, map_zero]
  have hLΔ : linDeriv wΔ (LOneStep P a b c 0 2) = C (toE (c / a)) := by
    rw [LOneStep, LForm, linDeriv_sum]
    have hterm : ∀ v : {v : Vertex 4 // v ≠ top4V},
        linDeriv wΔ (C (toE (hK P v.val)) * UForm (gE P a b c 0) 2 v.val) =
          C (if weight v.val = 1 then toE (hK P v.val) else 0) := by
      intro v
      rw [linDeriv_C_mul, hUΔ v.val v.property]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← map_sum]
    congr 1
    rw [Finset.sum_eq_single ⟨singV 1, by decide⟩]
    · have hw1 : weight (singV 1) = 1 := by decide
      simp [hw1, hh_eq, show singV 1 ≠ bot4V by decide]
    · intro v _ hv
      by_cases hw1 : weight v.val = 1
      · simp only [hw1, ite_true, hh_eq]
        have hnb : v.val ≠ bot4V := fun h ↦ by rw [h, show weight bot4V = 0 by decide] at hw1; omega
        have hn1 : v.val ≠ singV 1 := fun h ↦ hv (Subtype.ext h)
        have hnl : v.val ≠ lagW3 0 := fun h ↦ by rw [h, weight_lagW3] at hw1; omega
        simp [hnb, hn1, hnl]
      · simp [hw1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hleib := congrArg (linDeriv wΔ) (hQF 2)
  rw [hQΔ, linDeriv_mul, hLΔ, hFΔ, mul_zero, zero_add] at hleib
  have hce2 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single e2M 1)) hleib
  have hGe2 : (LForm (gE P a b c 0) (gE P a b c 0) 2).coeff (Finsupp.single e2M 1) = 0 := by
    rw [coeff_LForm]
    have ht : e2M.val 2 = true := by decide
    have hrem : (Fin.removeNth (2 : Fin 5) e2M.val : Vertex 4) = bot4V := by decide
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 2 ∧ e2M.val j = false),
        gE P a b c 0 (lagW3 (ell 2 j)) * gE P a b c 0 (Fin.removeNth j e2M.val) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [hg, hg_eq, gExc]
      have hne1 : lagW3 (ell 2 j) ≠ top4V := lagW3_ne_top4V _
      have hne2 : lagW3 (ell 2 j) ≠ singV 0 := by revert j; decide
      have hne3 : lagW3 (ell 2 j) ≠ pairV 0 1 := by revert j; decide
      simp [hne1, hne2, hne3]
    rw [ht, ite_eq_left rfl, hrem, hsum0, gE_bot h1, sub_zero]
  have hLe2 : (LOneStep P a b c 0 2).coeff (Finsupp.single e2M 1) = 1 := by
    rw [LOneStep, coeff_LForm]
    have ht : e2M.val 2 = true := by decide
    have hrem : (Fin.removeNth (2 : Fin 5) e2M.val : Vertex 4) = bot4V := by decide
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 2 ∧ e2M.val j = false),
        toE (hK P (lagW3 (ell 2 j))) * gE P a b c 0 (Fin.removeNth j e2M.val) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hji : j ≠ 2 := (Finset.mem_filter.mp hj).2.1
      rw [hh_eq, hg, hg_eq, gExc]
      by_cases h0j : lagW3 (ell 2 j) = lagW3 0
      · have hell0 : ell 2 j = 0 := by
          have := congrArg lagW3Idx h0j; simpa [lagW3Idx_lagW3] using this
        have hj0 : j = 0 := eq_zero_of_ell_eq_zero (by decide) hji hell0
        subst hj0
        have hrem_ne : (Fin.removeNth (0 : Fin 5) e2M.val : Vertex 4) ≠ top4V ∧
            (Fin.removeNth (0 : Fin 5) e2M.val : Vertex 4) ≠ singV 0 ∧
            (Fin.removeNth (0 : Fin 5) e2M.val : Vertex 4) ≠ pairV 0 1 := by decide
        rw [ite_eq_right hrem_ne.1, ite_eq_right hrem_ne.2.1, ite_eq_right hrem_ne.2.2, map_zero, mul_zero]
      · simp [lagW3_ell_ne_bot4V 2 j, lagW3_ell_ne_singV1 2 j, h0j]
    rw [ht, ite_eq_left rfl, hrem, hsum0, hh_eq]; simp
  have hFe2 : (∑ M : Cube.InitialVertex 4, C (f M) * X M).coeff (Finsupp.single e2M 1) = 0 := by
    rw [coeff_sum, Finset.sum_eq_single e2M]
    · simp [hf_outside e2M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · intro M _ hM
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single M (1 : ℕ) ≠ Finsupp.single e2M 1 := fun he ↦ by
        have h1' := congrArg (fun φ : Cube.InitialVertex 4 →₀ ℕ ↦ φ e2M) he
        rw [Finsupp.single_eq_of_ne hM.symm, Finsupp.single_eq_same] at h1'
        exact zero_ne_one h1'
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ e2M) hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, mul_comm (∑ M, C (f M) * X M),
    MvPolynomial.coeff_C_mul, hGe2, hLe2, hFe2] at hce2
  simp only [mul_zero, mul_one, zero_add] at hce2
  exact haE hce2

/-! ### Part 5: Direction-reversal transport for `QOneStep = LOneStep * F` and `IsSparseGrad` -/

theorem gE_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (a b c d : K) (v : Vertex 4) :
    gE (revDirPoly P) a b c d v = gE P a b c d (revVertex v) := by
  rw [gE, gE, pderiv_revDirPoly, revDirPoly, eval₂_rename]
  have hcomp : lowerLayerE a b c d ∘ revVertex = lowerLayerE a b c d := by
    funext w; simp [lowerLayerE, weightFin5, weight_revVertex]
  rw [hcomp]

theorem hK_revDirPoly {P : MvPolynomial (Vertex 4) K} (v : Vertex 4) :
    hK (revDirPoly P) v = hK P (revVertex v) := by
  simp only [hK, quadCoeff_revDirPoly, revVertex_top4V]

/-- Transport of `IsSparseGrad` across `revVertex`. -/
theorem isSparseGrad_revVertex {a c d : K} {g : Vertex 4 → K}
    (hgs : IsSparseGrad a c d g) : IsSparseGrad a c d (g ∘ revVertex) := by
  have hrev_pair (x y : Fin 4) (v : Vertex 4) :
      (revVertex v = pairV x y) ↔ (v = pairV y.rev x.rev) := by
    rw [← revVertex_pairV_zm x y]
    constructor
    · intro h; have := congrArg revVertex h; simpa [revVertex_involutive] using this
    · intro h; rw [h, revVertex_involutive]
  refine ⟨by simpa [revVertex_bot4V] using hgs.1, by simpa [revVertex_top4V] using hgs.2.1, ?_⟩
  rcases hgs.2.2 with h2 | hE | hI
  · left
    rcases h2 with ⟨r, s, hrs, hr, hs, hsum, hother, hpair, h3, hd0⟩
    refine ⟨s.rev, r.rev, Fin.rev_lt_rev.mpr hrs, ?_, ?_, ?_, ?_, ?_, ?_, hd0⟩
    · simpa [revVertex_singV] using hs
    · simpa [revVertex_singV] using hr
    · simpa [revVertex_singV, add_comm] using hsum
    · intro k hks hkr
      have hk1 : k.rev ≠ r := fun h ↦ hkr (by rw [← Fin.rev_rev k, h])
      have hk2 : k.rev ≠ s := fun h ↦ hks (by rw [← Fin.rev_rev k, h])
      simpa [revVertex_singV] using hother k.rev hk1 hk2
    · intro v hv
      have hvr : weight (revVertex v) = 2 := by rw [weight_revVertex]; exact hv
      simp only [Function.comp_apply, hpair (revVertex v) hvr, hrev_pair r s v]
    · intro k; simpa [revVertex_lagW3] using h3 k.rev
  · right; left
    rcases hE with ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, hp⟩ |
        ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, hp⟩
    · right
      refine ⟨by simpa [revVertex_singV] using hs3, by simpa [revVertex_singV] using hs2,
        by simpa [revVertex_singV] using hs1, by simpa [revVertex_singV] using hs0,
        by simpa [revVertex_lagW3] using hl3, by simpa [revVertex_lagW3] using hl2,
        by simpa [revVertex_lagW3] using hl1, by simpa [revVertex_lagW3] using hl0, ?_⟩
      rcases hp with hp | hp | ⟨hp, hd0⟩
      · left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 1 v]
      · right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 2 v]
      · right; right; refine ⟨fun v hv ↦ ?_, hd0⟩
        simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 3 v]
    · left
      refine ⟨by simpa [revVertex_singV] using hs3, by simpa [revVertex_singV] using hs2,
        by simpa [revVertex_singV] using hs1, by simpa [revVertex_singV] using hs0,
        by simpa [revVertex_lagW3] using hl3, by simpa [revVertex_lagW3] using hl2,
        by simpa [revVertex_lagW3] using hl1, by simpa [revVertex_lagW3] using hl0, ?_⟩
      rcases hp with hp | hp | ⟨hp, hd0⟩
      · left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 2 3 v]
      · right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 1 3 v]
      · right; right; refine ⟨fun v hv ↦ ?_, hd0⟩
        simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 3 v]
  · right; right
    rcases hI with ⟨hs0, hs1, hs2, hs3, hl, hd0, hp⟩ | ⟨hs0, hs1, hs2, hs3, hl, hd0, hp⟩
    · right
      refine ⟨by simpa [revVertex_singV] using hs3, by simpa [revVertex_singV] using hs2,
        by simpa [revVertex_singV] using hs1, by simpa [revVertex_singV] using hs0,
        fun k ↦ by simpa [revVertex_lagW3] using hl k.rev, hd0, ?_⟩
      rcases hp with hp | hp | hp | ⟨h01, h02, h12, h03, h13, h23⟩
      · left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 1 v]
      · right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 1 2 v]
      · right; right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 1 3 v]
      · right; right; right
        refine ⟨by simpa [show revVertex (pairV 1 2) = pairV 1 2 by decide] using h12,
          by simpa [show revVertex (pairV 1 3) = pairV 0 2 by decide] using h02,
          by simpa [show revVertex (pairV 2 3) = pairV 0 1 by decide] using h01,
          by simpa [show revVertex (pairV 0 1) = pairV 2 3 by decide] using h23,
          by simpa [show revVertex (pairV 0 2) = pairV 1 3 by decide] using h13,
          by simpa [show revVertex (pairV 0 3) = pairV 0 3 by decide] using h03⟩
    · left
      refine ⟨by simpa [revVertex_singV] using hs3, by simpa [revVertex_singV] using hs2,
        by simpa [revVertex_singV] using hs1, by simpa [revVertex_singV] using hs0,
        fun k ↦ by simpa [revVertex_lagW3] using hl k.rev, hd0, ?_⟩
      rcases hp with hp | hp | hp | ⟨h12, h13, h23, h01, h02, h03⟩
      · left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 2 3 v]
      · right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 1 2 v]
      · right; right; left; intro v hv; simp [Function.comp_apply, hp (revVertex v) (by rw [weight_revVertex]; exact hv),
          hrev_pair 0 2 v]
      · right; right; right
        refine ⟨by simpa [show revVertex (pairV 0 1) = pairV 2 3 by decide] using h23,
          by simpa [show revVertex (pairV 0 2) = pairV 1 3 by decide] using h13,
          by simpa [show revVertex (pairV 1 2) = pairV 1 2 by decide] using h12,
          by simpa [show revVertex (pairV 0 3) = pairV 0 3 by decide] using h03,
          by simpa [show revVertex (pairV 1 3) = pairV 0 2 by decide] using h02,
          by simpa [show revVertex (pairV 2 3) = pairV 0 1 by decide] using h01⟩

/-- Unordered-pair sum invariance under `revVertex`. -/
private theorem sum_unordered_pairs_revVertex {R : Type*} [AddCommMonoid R]
    (φ : Vertex 4 → Vertex 4 → R) (hsym : ∀ u v, φ u v = φ v u) :
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        φ u v =
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        φ (revVertex u) (revVertex v) := by
  let P_set : Finset (Vertex 4 × Vertex 4) :=
    Finset.univ.filter fun p ↦ p.1 ≠ top4V ∧ p.2 ≠ top4V ∧
      Fintype.equivFin (Vertex 4) p.1 < Fintype.equivFin (Vertex 4) p.2
  have hsigma (ψ : Vertex 4 → Vertex 4 → R) :
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          ψ u v = ∑ p ∈ P_set, ψ p.1 p.2 := by
    simp only [P_set, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u = top4V
    · simp [hu]
    · simp [hu]
  rw [hsigma φ, hsigma (fun u v ↦ φ (revVertex u) (revVertex v))]
  let σ : Vertex 4 × Vertex 4 → Vertex 4 × Vertex 4 := fun p ↦
    if Fintype.equivFin (Vertex 4) (revVertex p.1) < Fintype.equivFin (Vertex 4) (revVertex p.2) then
      (revVertex p.1, revVertex p.2)
    else (revVertex p.2, revVertex p.1)
  have hσ_mem : ∀ p ∈ P_set, σ p ∈ P_set := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1', h2', hlt⟩
    have hne : revVertex p.1 ≠ revVertex p.2 := fun h ↦ by
      have := congrArg revVertex h; simp only [revVertex_involutive] at this
      exact lt_irrefl _ (this ▸ hlt)
    have hr1 : revVertex p.1 ≠ top4V := fun h ↦ h1' (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)
    have hr2 : revVertex p.2 ≠ top4V := fun h ↦ h2' (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)
    simp only [σ]
    split_ifs with hc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hr2, hc⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2, hr1, ?_⟩
      rcases lt_or_gt_of_ne (fun h ↦ hne ((Fintype.equivFin (Vertex 4)).injective h)) with h | h
      · exact absurd h hc
      · exact h
  have hσ_inv : ∀ p ∈ P_set, σ (σ p) = p := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hlt⟩
    simp only [σ]
    split_ifs with hc1 hc2 hc3
    · simp [revVertex_involutive]
    · simp only [revVertex_involutive] at hc2; exact absurd hlt hc2
    · simp only [revVertex_involutive] at hc3; exact absurd hc3 (lt_asymm hlt)
    · simp [revVertex_involutive]
  refine Finset.sum_bij (fun p _ ↦ σ p) hσ_mem
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [← hσ_inv p₁ hp₁, ← hσ_inv p₂ hp₂, heq])
    (fun p hp ↦ ⟨σ p, hσ_mem p hp, hσ_inv p hp⟩)
    (fun p _ ↦ ?_)
  simp only [σ]
  split_ifs
  · simp [revVertex_involutive]
  · simp only [revVertex_involutive]; exact hsym p.1 p.2

private theorem ZForm_revDirPoly {P : MvPolynomial (Vertex 4) K} (a b c d : K) (j : Fin 5) :
    ZForm (gE (revDirPoly P) a b c d) j = rename revInitVertex (ZForm (gE P a b c d) j.rev) := by
  rw [ZForm, ZForm, map_neg, map_sum]
  apply congrArg Neg.neg
  refine Finset.sum_bij (fun v _ ↦ ⟨revVertex v.val, fun h ↦ v.property (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ heq ↦ Subtype.ext (by
      have := congrArg (fun x : {v : Vertex 4 // v ≠ top4V} ↦ revVertex x.val) heq
      simpa [revVertex_involutive] using this))
    (fun v _ ↦ ⟨⟨revVertex v.val, fun h ↦ v.property (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)⟩,
      Finset.mem_univ _, Subtype.ext (revVertex_involutive v.val)⟩)
    (fun v _ ↦ ?_)
  rw [map_mul, rename_C, rename_X, gE_revDirPoly a b c d v.val]
  congr 2
  apply Subtype.ext
  exact rev_insertNth_false j v.val

private theorem UForm_revDirPoly {P : MvPolynomial (Vertex 4) K} (a b c d : K) (i : Fin 5)
    (v : Vertex 4) :
    UForm (gE (revDirPoly P) a b c d) i v =
      rename revInitVertex (UForm (gE P a b c d) i.rev (revVertex v)) := by
  unfold UForm
  have hweq := rev_weight_insertNth_true i v
  by_cases hw : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) < 4
  · have hw' : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    simp only [hw, hw', dite_true, rename_X]
    congr 1; apply Subtype.ext
    exact rev_insertNth_true i v
  · have hw' : ¬(weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
    simp only [hw, hw', dite_false]
    by_cases hv : revVertex v = top4V
    · have hv' : v = top4V := (rev_eq_top4V v).mp hv
      simp [hv']
    · have hv' : v ≠ top4V := fun h ↦ hv ((rev_eq_top4V v).mpr h)
      simp only [hv, hv', ite_false]
      have hw4 : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) = 4 := by
        have hle := Cube.CountingCompletion.weight_le (Fin.insertNth i.rev true (revVertex v) : Vertex 5)
        have hne5 : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) ≠ 5 := by
          intro h5
          have htop5 : (Fin.insertNth i.rev true (revVertex v) : Vertex 5) = top5V :=
            (Cube.CountingCompletion.weight_eq_dimension _).mp h5
          apply hv; funext k
          have := congrFun htop5 (i.rev.succAbove k)
          simpa [top5V, top4V] using this
        omega
      rw [ZForm_revDirPoly, rev_missCoord_insertNth_true i v hw4]

private theorem LOneStep_revDirPoly {P : MvPolynomial (Vertex 4) K} (a b c d : K) (i : Fin 5) :
    LOneStep (revDirPoly P) a b c d i = rename revInitVertex (LOneStep P a b c d i.rev) := by
  simp only [LOneStep, LForm, map_sum, map_mul, rename_C]
  refine Finset.sum_bij (fun v _ ↦ ⟨revVertex v.val, fun h ↦ v.property (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ heq ↦ Subtype.ext (by
      have := congrArg (fun x : {v : Vertex 4 // v ≠ top4V} ↦ revVertex x.val) heq
      simpa [revVertex_involutive] using this))
    (fun v _ ↦ ⟨⟨revVertex v.val, fun h ↦ v.property (by
      have := congrArg revVertex h; simpa [revVertex_involutive, revVertex_top4V] using this)⟩,
      Finset.mem_univ _, Subtype.ext (revVertex_involutive v.val)⟩)
    (fun v _ ↦ by rw [hK_revDirPoly, UForm_revDirPoly])

private theorem QOneStep_revDirPoly {P : MvPolynomial (Vertex 4) K} (a b c d : K) (i : Fin 5) :
    QOneStep (revDirPoly P) a b c d i = rename revInitVertex (QOneStep P a b c d i.rev) := by
  have hsym_eval : ∀ (R : MvPolynomial (Vertex 4) K) (U : Vertex 4 → DevRing K),
      eval₂ (C.comp toE) U (Q_poly R) =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (toE (quadCoeff R u v)) * U u * U v := by
    intro R U; simp [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
  rw [QOneStep, QOneStep, hsym_eval, hsym_eval, map_sum]
  simp_rw [map_sum, map_mul, rename_C]
  rw [sum_unordered_pairs_revVertex (fun u v ↦ C (toE (quadCoeff P u v)) *
      rename revInitVertex (UForm (gE P a b c d) i.rev u) *
      rename revInitVertex (UForm (gE P a b c d) i.rev v))
    (fun u v ↦ by rw [quadCoeff_symm P u v]; ring)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [quadCoeff_revDirPoly, UForm_revDirPoly a b c d i u, UForm_revDirPoly a b c d i v]

/-- Direction reversal on `DevRing K` via `rename revInitVertex`. -/
theorem QOneStep_revDirPoly_factor {P : MvPolynomial (Vertex 4) K}
    {a b c d : K}
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) :
    ∀ i : Fin 5, QOneStep (revDirPoly P) a b c d i =
      LOneStep (revDirPoly P) a b c d i * ∑ M, C (f (revInitVertex M)) * X M := by
  have hrev_invol : ∀ M : Cube.InitialVertex 4, revInitVertex (revInitVertex M) = M := by
    intro ⟨m, hm⟩; apply Subtype.ext; exact revVertex_involutive m
  intro i
  rw [QOneStep_revDirPoly, LOneStep_revDirPoly, hQF i.rev, map_mul, map_sum]
  congr 1
  simp_rw [map_mul, rename_C, rename_X]
  refine Finset.sum_bij (fun M _ ↦ revInitVertex M) (fun _ _ ↦ Finset.mem_univ _)
    (fun M₁ _ M₂ _ heq ↦ by rw [← hrev_invol M₁, ← hrev_invol M₂, heq])
    (fun M _ ↦ ⟨revInitVertex M, Finset.mem_univ _, hrev_invol M⟩)
    (fun M _ ↦ by rw [hrev_invol M])

/-! ### Part 6: Main `d ≠ 0` theorem and eight-template covering (§§5–7) -/

private theorem not_d_zero_of_c_ne_zero_endpoint0 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c : K} (h1 : IsOneStepLayerForm P a b c 0) (hc : c ≠ 0)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c 0 v = toE (g v))
    (hgs : IsSparseGrad a c 0 g)
    (hh_eq : ∀ v : Vertex 4, hK P v =
      if v = bot4V then 1 else if v = singV 1 then c / a else if v = lagW3 0 then a⁻¹ else 0)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c 0 i = LOneStep P a b c 0 i * ∑ M, C (f M) * X M) :
    False := by
  have ha : a ≠ 0 := h1.1
  have hg3 : ∀ v : Vertex 4, weight v = 3 → g v = 0 := weight_three_zero_of_sparse hgs
  have hh2 : ∀ v : Vertex 4, weight v = 2 → hK P v = 0 := by
    intro v hv
    rw [hh_eq]
    have hnb : v ≠ bot4V := fun h ↦ by rw [h, show weight bot4V = 0 by decide] at hv; omega
    have hn1 : v ≠ singV 1 := fun h ↦ by rw [h, show weight (singV 1) = 1 by decide] at hv; omega
    have hnl : v ≠ lagW3 0 := fun h ↦ by rw [h, weight_lagW3] at hv; omega
    simp [hnb, hn1, hnl]
  have hM_row (i k : Fin 5) :
      (LOneStep P a b c 0 i).coeff (Finsupp.single (singInit k) 1) =
        (if i = k then (1 : LayerField K) else 0) -
        if i = 0 then
          if k = 1 then 0 else toE (a⁻¹ * g (singV (ell 1 k)))
        else
          if k = 0 then 0 else toE (a⁻¹ * g (singV (ell 0 k))) := by
    rw [LOneStep, coeff_LForm_singInit _ _ (by rw [hK_bot hQ h1, map_one])]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, zeroDiagMat]
    congr 1
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single (1 : Fin 5)]
      · have h01 : (0 : Fin 5) ≠ 1 := by decide
        have hell01 : ell 0 1 = 0 := by decide
        simp only [h01, ite_false, hell01, hh_eq, show lagW3 0 ≠ bot4V by decide,
          show lagW3 0 ≠ singV 1 by decide, ite_true, hg]
        by_cases hk1 : k = 1
        · subst hk1; simp
        · simp [hk1, Ne.symm hk1, map_mul]
      · intro j _ hj1
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [Ne.symm hj0, hh_eq, lagW3_ell_ne_bot4V 0 j, lagW3_ell_ne_singV1 0 j,
            lagW3_ell_zero_ne hj0 hj1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single (0 : Fin 5)]
      · have helli0 : ell i 0 = 0 := by revert i hi0; decide
        simp only [hi0, ite_false, helli0, hh_eq, show lagW3 0 ≠ bot4V by decide,
          show lagW3 0 ≠ singV 1 by decide, ite_true, hg]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [hk0, Ne.symm hk0, map_mul]
      · intro j _ hj0
        by_cases hji : j = i
        · subst hji; simp
        · simp [Ne.symm hji, hh_eq, lagW3_ell_ne_bot4V i j, lagW3_ell_ne_singV1 i j,
            lagW3_ell_ne_zero_of_ne hi0 hj0 hji]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  by_cases hp0 : g (singV 0) = a ∧ g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0
  · have hL234 : ∀ i : Fin 5, 2 ≤ i.val → LOneStep P a b c 0 i ≠ 0 := by
      intro i hi2 h0
      have hc0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit i) 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, hM_row i i] at hc0
      have hi0 : i ≠ 0 := fun h ↦ by subst h; omega
      have hgi : g (singV (ell 0 i)) = 0 := by
        rcases ell_zero_ge_two hi2 with h | h | h <;> simp [h, hp0]
      simp [hi0, hgi] at hc0
    have hpair_cases :
        (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 1 then c else 0) ∨
        (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 2 then c else 0) ∨
        (∀ v : Vertex 4, weight v = 2 → g v = if v = pairV 0 3 then c else 0) := by
      rcases hgs.2.2 with h2 | hE | hI
      · rcases h2 with ⟨r, s, hrs, _, hs, _, _, _, _, _⟩
        have hs0 : s ≠ 0 := fun h ↦ by subst h; exact absurd hrs (Fin.not_lt_zero r)
        rcases fin4_ne_zero_cases s hs0 with rfl | rfl | rfl
        · exact absurd hp0.2.1 hs
        · exact absurd hp0.2.2.1 hs
        · exact absurd hp0.2.2.2 hs
      · rcases hE with ⟨_, _, _, _, _, _, _, _, hp | hp | ⟨hp, _⟩⟩ | ⟨h0, _, _, _, _⟩
        · exact Or.inl hp
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr hp)
        · exact absurd (hp0.1.symm.trans h0) ha
      · rcases hI with ⟨h0, _, _, _, _⟩ | ⟨h0, _, _, _, _⟩ <;> exact absurd (hp0.1.symm.trans h0) ha
    rcases hpair_cases with h01 | h02 | h03
    · apply not_exceptional_three_active hQ h1 hg _ hh_eq hQF
      intro v
      simp only [gExc]
      by_cases htop : v = top4V
      · subst htop; simp [hgs.2.1]
      · simp only [htop, ite_false]
        have hlt4 : weight v < 4 := by
          have hle := Cube.CountingCompletion.weight_le v
          have hne : weight v ≠ 4 := fun h4 ↦ htop ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
          omega
        interval_cases hw : weight v
        · have hb : v = bot4V := eq_bot4V_of_weight_zero hw
          subst hb; simp [hgs.1, show bot4V ≠ singV 0 by decide, show bot4V ≠ pairV 0 1 by decide]
        · rcases eq_singV_of_weight_one hw with rfl | rfl | rfl | rfl
          · simp [hp0.1]
          · simp [hp0.2.1, show singV 1 ≠ singV 0 by decide, show singV 1 ≠ pairV 0 1 by decide]
          · simp [hp0.2.2.1, show singV 2 ≠ singV 0 by decide, show singV 2 ≠ pairV 0 1 by decide]
          · simp [hp0.2.2.2, show singV 3 ≠ singV 0 by decide, show singV 3 ≠ pairV 0 1 by decide]
        · rw [h01 v hw]
          have hns : v ≠ singV 0 := fun h ↦ by rw [h, show weight (singV 0) = 1 by decide] at hw; omega
          simp [hns]
        · rw [hg3 v hw]
          have hns : v ≠ singV 0 := fun h ↦ by rw [h, show weight (singV 0) = 1 by decide] at hw; omega
          have hnp : v ≠ pairV 0 1 := fun h ↦ by rw [h, show weight (pairV 0 1) = 2 by decide] at hw; omega
          simp [hns, hnp]
    · have hL0 : LOneStep P a b c 0 0 ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single e02M 1)) h0
        rw [AddMonoidAlgebra.coeff_zero, LOneStep, coeff_LForm] at hc0
        have ht : e02M.val 0 = true := by decide
        have hrem : (Fin.removeNth (0 : Fin 5) e02M.val : Vertex 4) = singV 1 := by decide
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ e02M.val j = false),
            toE (hK P (lagW3 (ell 0 j))) * gE P a b c 0 (Fin.removeNth j e02M.val) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2.1
          rw [hh_eq, hg]
          by_cases hj1 : j = 1
          · subst hj1
            have hrem1 : (Fin.removeNth (1 : Fin 5) e02M.val : Vertex 4) = pairV 0 1 := by decide
            rw [hrem1, h02 _ (by decide)]
            simp [show pairV 0 1 ≠ pairV 0 2 by decide]
          · simp [lagW3_ell_ne_bot4V 0 j, lagW3_ell_ne_singV1 0 j, lagW3_ell_zero_ne hj0 hj1]
        rw [ht, ite_eq_left rfl, hrem, hsum0, hh_eq] at hc0
        simp [show singV 1 ≠ bot4V by decide, ha, hc] at hc0
      refine not_d_zero_of_four_active hQ h1 hc hg hg3 hh2 hQF
        (T := ({0, 2, 3, 4} : Finset (Fin 5))) (by decide) fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hL0
      · exact hL234 2 (by decide)
      · exact hL234 3 (by decide)
      · exact hL234 4 (by decide)
    · have hL0 : LOneStep P a b c 0 0 ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single e02M 1)) h0
        rw [AddMonoidAlgebra.coeff_zero, LOneStep, coeff_LForm] at hc0
        have ht : e02M.val 0 = true := by decide
        have hrem : (Fin.removeNth (0 : Fin 5) e02M.val : Vertex 4) = singV 1 := by decide
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ e02M.val j = false),
            toE (hK P (lagW3 (ell 0 j))) * gE P a b c 0 (Fin.removeNth j e02M.val) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2.1
          rw [hh_eq, hg]
          by_cases hj1 : j = 1
          · subst hj1
            have hrem1 : (Fin.removeNth (1 : Fin 5) e02M.val : Vertex 4) = pairV 0 1 := by decide
            rw [hrem1, h03 _ (by decide)]
            simp [show pairV 0 1 ≠ pairV 0 3 by decide]
          · simp [lagW3_ell_ne_bot4V 0 j, lagW3_ell_ne_singV1 0 j, lagW3_ell_zero_ne hj0 hj1]
        rw [ht, ite_eq_left rfl, hrem, hsum0, hh_eq] at hc0
        simp [show singV 1 ≠ bot4V by decide, ha, hc] at hc0
      refine not_d_zero_of_four_active hQ h1 hc hg hg3 hh2 hQF
        (T := ({0, 2, 3, 4} : Finset (Fin 5))) (by decide) fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hL0
      · exact hL234 2 (by decide)
      · exact hL234 3 (by decide)
      · exact hL234 4 (by decide)
  · have hdiag_ne (i : Fin 5) (hi0 : i ≠ 0) (hpa : g (singV (ell 0 i)) ≠ a) :
        LOneStep P a b c 0 i ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit i) 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, hM_row i i] at hc0
      simp only [ite_true, hi0, ite_false] at hc0
      have h1' : (1 : K) - a⁻¹ * g (singV (ell 0 i)) = 0 :=
        toE_injective (by simpa [map_sub, map_one, map_zero] using hc0)
      apply hpa
      have := congrArg (a * ·) h1'
      simp only [mul_sub, mul_one, mul_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
      linear_combination -this
    by_cases hex : ∃ k : Fin 4, g (singV k) = a
    · rcases hex with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        intro h0; subst h0
        rcases hgs.2.2 with h2 | hE | hI
        · rcases h2 with ⟨r, s, hrs, _, hs, hsum2, hother, _, _, _⟩
          have hr0 : r = 0 := by
            by_contra hrne
            have hsne : s ≠ 0 := fun h ↦ by subst h; exact absurd hrs (Fin.not_lt_zero r)
            exact ha (hk.symm.trans (hother 0 (Ne.symm hrne) (Ne.symm hsne)))
          subst hr0
          rw [hk] at hsum2
          exact hs (by linear_combination hsum2)
        · rcases hE with ⟨h0', h1', h2', h3', _⟩ | ⟨h0', _, _, _, _⟩
          · exact hp0 ⟨h0', h1', h2', h3'⟩
          · exact ha (hk.symm.trans h0')
        · rcases hI with ⟨h0', _, _, _, _⟩ | ⟨h0', _, _, _, _⟩ <;> exact ha (hk.symm.trans h0')
      have hother0 : ∀ m : Fin 4, m ≠ k → g (singV m) = 0 := by
        intro m hmk
        rcases hgs.2.2 with h2 | hE | hI
        · rcases h2 with ⟨r, s, _, hr, hs, hsum2, hother, _, _, _⟩
          by_cases hkr : k = r
          · subst hkr; rw [hk] at hsum2; exact absurd (by linear_combination hsum2 : g (singV s) = 0) hs
          · by_cases hks : k = s
            · subst hks; rw [hk] at hsum2; exact absurd (by linear_combination hsum2 : g (singV r) = 0) hr
            · exact absurd (hk.symm.trans (hother k hkr hks)) ha
        · rcases hE with ⟨_, h1', h2', h3', _⟩ | ⟨h0', h1', h2', _, _⟩
          · fin_cases k
            · exact absurd rfl hk0
            · exact absurd (hk.symm.trans h1') ha
            · exact absurd (hk.symm.trans h2') ha
            · exact absurd (hk.symm.trans h3') ha
          · fin_cases k
            · exact absurd (hk.symm.trans h0') ha
            · exact absurd (hk.symm.trans h1') ha
            · exact absurd (hk.symm.trans h2') ha
            · fin_cases m <;> first | exact absurd rfl hmk | assumption
        · rcases hI with ⟨h0', _, h2', h3', _⟩ | ⟨h0', h1', _, h3', _⟩
          · fin_cases k
            · exact absurd (hk.symm.trans h0') ha
            · fin_cases m <;> first | exact absurd rfl hmk | assumption
            · exact absurd (hk.symm.trans h2') ha
            · exact absurd (hk.symm.trans h3') ha
          · fin_cases k
            · exact absurd (hk.symm.trans h0') ha
            · exact absurd (hk.symm.trans h1') ha
            · fin_cases m <;> first | exact absurd rfl hmk | assumption
            · exact absurd (hk.symm.trans h3') ha
      have hL0 : LOneStep P a b c 0 0 ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit 0) 1)) h0
        rw [AddMonoidAlgebra.coeff_zero, hM_row 0 0] at hc0
        have hell : ell 1 0 = 0 := by decide
        simp [hell, hother0 0 hk0.symm] at hc0
      have hcard : 4 ≤ (Finset.univ.erase k.succ).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      refine not_d_zero_of_four_active hQ h1 hc hg hg3 hh2 hQF hcard fun i hi ↦ ?_
      have hik : i ≠ k.succ := Finset.ne_of_mem_erase hi
      by_cases hi0 : i = 0
      · subst hi0; exact hL0
      · apply hdiag_ne i hi0
        rw [hother0 _ (ell_zero_ne_of_ne_succ hi0 hik)]; exact ha.symm
    · push Not at hex
      refine not_d_zero_of_four_active hQ h1 hc hg hg3 hh2 hQF
        (T := Finset.univ.erase (0 : Fin 5)) (by decide) fun i hi ↦ ?_
      exact hdiag_ne i (Finset.ne_of_mem_erase hi) (hex (ell 0 i))

/-- **Main Theorem 1 of `OneStepZeroMiddle`**: under sparse `g` and sparse `g' = h ∘ complement`
with the second-order factorization `Q_i = L_i * F`, we must have `d ≠ 0`. -/
theorem d_ne_zero_of_sparse_factor {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hgs : IsSparseGrad a c d g)
    (hhs : IsSparseGrad a⁻¹ (d / a) (c / a) (fun v ↦ hK P (vertexComplement v)))
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) :
    d ≠ 0 := by
  intro hd0
  subst hd0
  have ha : a ≠ 0 := h1.1
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_div] at hhs
    exact not_zero_c_and_d hQ h1 hg hgs hhs hQF
  · have hca : c / a ≠ 0 := div_ne_zero hc0 ha
    simp only [zero_div] at hhs
    have hh2 : ∀ v : Vertex 4, weight v = 2 → hK P v = 0 := by
      intro v hv
      have hw2 : weight (vertexComplement v) = 2 := by revert v hv; decide
      have := weight_two_zero_of_sparse hhs (vertexComplement v) hw2
      simpa [vertexComplement_involutive] using this
    rcases hhs.2.2 with h2 | hE | hI
    · exact hca h2.choose_spec.choose_spec.2.2.2.2.2.2.2
    · rcases hE with ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, _⟩ |
          ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, _⟩
      · have hh_eq : ∀ v : Vertex 4, hK P v =
            if v = bot4V then 1 else if v = singV 1 then c / a else if v = lagW3 0 then a⁻¹ else 0 := by
          intro v
          by_cases hbot : v = bot4V
          · subst hbot; simpa [show vertexComplement bot4V = top4V by decide] using hhs.2.1
          · by_cases htop : v = top4V
            · subst htop
              have h0 : hK P top4V = 0 := by rw [hK, quadCoeff_self]
              simp [h0, show top4V ≠ bot4V by decide, show top4V ≠ singV 1 by decide,
                show top4V ≠ lagW3 0 by decide]
            · simp only [hbot, ite_false]
              have hlt4 : weight v < 4 := by
                have hle := Cube.CountingCompletion.weight_le v
                have hne : weight v ≠ 4 := fun h4 ↦ htop ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
                omega
              interval_cases hw : weight v
              · exact absurd (eq_bot4V_of_weight_zero hw) hbot
              · rcases eq_singV_of_weight_one hw with rfl | rfl | rfl | rfl
                · simpa [show vertexComplement (lagW3 0) = singV 0 by decide,
                    show singV 0 ≠ singV 1 by decide, show singV 0 ≠ lagW3 0 by decide] using hl0
                · simpa [show vertexComplement (lagW3 1) = singV 1 by decide] using hl1
                · simpa [show vertexComplement (lagW3 2) = singV 2 by decide,
                    show singV 2 ≠ singV 1 by decide, show singV 2 ≠ lagW3 0 by decide] using hl2
                · simpa [show vertexComplement (lagW3 3) = singV 3 by decide,
                    show singV 3 ≠ singV 1 by decide, show singV 3 ≠ lagW3 0 by decide] using hl3
              · rw [hh2 v hw]
                have hn1 : v ≠ singV 1 := fun h ↦ by rw [h, show weight (singV 1) = 1 by decide] at hw; omega
                have hnl : v ≠ lagW3 0 := fun h ↦ by rw [h, weight_lagW3] at hw; omega
                simp [hn1, hnl]
              · rcases eq_lagW3_of_weight_three hw with rfl | rfl | rfl | rfl
                · simpa [show vertexComplement (singV 0) = lagW3 0 by decide,
                    show lagW3 0 ≠ singV 1 by decide] using hs0
                · simpa [show vertexComplement (singV 1) = lagW3 1 by decide,
                    show lagW3 1 ≠ singV 1 by decide, show lagW3 1 ≠ lagW3 0 by decide] using hs1
                · simpa [show vertexComplement (singV 2) = lagW3 2 by decide,
                    show lagW3 2 ≠ singV 1 by decide, show lagW3 2 ≠ lagW3 0 by decide] using hs2
                · simpa [show vertexComplement (singV 3) = lagW3 3 by decide,
                    show lagW3 3 ≠ singV 1 by decide, show lagW3 3 ≠ lagW3 0 by decide] using hs3
        exact not_d_zero_of_c_ne_zero_endpoint0 hQ h1 hc0 hg hgs hh_eq hQF
      · have hQ_rev := isQuadric_revDirPoly hQ
        have h1_rev := isOneStepLayerForm_revDirPoly h1
        have hg_rev : ∀ v, gE (revDirPoly P) a b c 0 v = toE ((g ∘ revVertex) v) := fun v ↦ by
          rw [gE_revDirPoly a b c 0 v, hg]; rfl
        have hgs_rev := isSparseGrad_revVertex hgs
        have hQF_rev := QOneStep_revDirPoly_factor hQF
        have hh_rev_eq : ∀ v : Vertex 4, hK (revDirPoly P) v =
            if v = bot4V then 1 else if v = singV 1 then c / a else if v = lagW3 0 then a⁻¹ else 0 := by
          intro v
          rw [hK_revDirPoly]
          by_cases hbot : v = bot4V
          · subst hbot; simpa [revVertex_bot4V, show vertexComplement top4V = bot4V by decide] using hhs.2.1
          · by_cases htop : v = top4V
            · subst htop
              have h0 : hK P top4V = 0 := by rw [hK, quadCoeff_self]
              simp [revVertex_top4V, h0, show top4V ≠ bot4V by decide, show top4V ≠ singV 1 by decide,
                show top4V ≠ lagW3 0 by decide]
            · simp only [hbot, ite_false]
              have hlt4 : weight v < 4 := by
                have hle := Cube.CountingCompletion.weight_le v
                have hne : weight v ≠ 4 := fun h4 ↦ htop ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
                omega
              interval_cases hw : weight v
              · exact absurd (eq_bot4V_of_weight_zero hw) hbot
              · rcases eq_singV_of_weight_one hw with rfl | rfl | rfl | rfl
                · simpa [show revVertex (singV 0) = vertexComplement (lagW3 3) by decide,
                    show singV 0 ≠ singV 1 by decide, show singV 0 ≠ lagW3 0 by decide] using hl3
                · simpa [show revVertex (singV 1) = vertexComplement (lagW3 2) by decide] using hl2
                · simpa [show revVertex (singV 2) = vertexComplement (lagW3 1) by decide,
                    show singV 2 ≠ singV 1 by decide, show singV 2 ≠ lagW3 0 by decide] using hl1
                · simpa [show revVertex (singV 3) = vertexComplement (lagW3 0) by decide,
                    show singV 3 ≠ singV 1 by decide, show singV 3 ≠ lagW3 0 by decide] using hl0
              · rw [hh2 (revVertex v) (by rw [weight_revVertex]; exact hw)]
                have hn1 : v ≠ singV 1 := fun h ↦ by rw [h, show weight (singV 1) = 1 by decide] at hw; omega
                have hnl : v ≠ lagW3 0 := fun h ↦ by rw [h, weight_lagW3] at hw; omega
                simp [hn1, hnl]
              · rcases eq_lagW3_of_weight_three hw with rfl | rfl | rfl | rfl
                · simpa [show revVertex (lagW3 0) = vertexComplement (singV 3) by decide,
                    show lagW3 0 ≠ singV 1 by decide] using hs3
                · simpa [show revVertex (lagW3 1) = vertexComplement (singV 2) by decide,
                    show lagW3 1 ≠ singV 1 by decide, show lagW3 1 ≠ lagW3 0 by decide] using hs2
                · simpa [show revVertex (lagW3 2) = vertexComplement (singV 1) by decide,
                    show lagW3 2 ≠ singV 1 by decide, show lagW3 2 ≠ lagW3 0 by decide] using hs1
                · simpa [show revVertex (lagW3 3) = vertexComplement (singV 0) by decide,
                    show lagW3 3 ≠ singV 1 by decide, show lagW3 3 ≠ lagW3 0 by decide] using hs0
        exact not_d_zero_of_c_ne_zero_endpoint0 hQ_rev h1_rev hc0 hg_rev hgs_rev hh_rev_eq hQF_rev
    · rcases hI with ⟨_, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, h0, _⟩ <;> exact hca h0

/-- Shared helper: any `IsSparseGrad a c d g₀` with `d ≠ 0` matches `gTemplate t a c d` for some `t : Fin 4`. -/
private theorem isSparseGrad_eq_gTemplate {a c d : K} (hd : d ≠ 0) {g₀ : Vertex 4 → K}
    (hg₀ : IsSparseGrad a c d g₀) :
    ∃ t : Fin 4, ∀ v : Vertex 4, g₀ v = gTemplate t a c d v := by
  have hmatch : ∀ (t : Fin 4) (v : Vertex 4),
      g₀ bot4V = 0 → g₀ top4V = 1 →
      (∀ k : Fin 4, g₀ (singV k) = gTemplate t a c d (singV k)) →
      (∀ w : Vertex 4, weight w = 2 → g₀ w = gTemplate t a c d w) →
      (∀ k : Fin 4, g₀ (lagW3 k) = gTemplate t a c d (lagW3 k)) →
      g₀ v = gTemplate t a c d v := by
    intro t v hb ht hs hp hl
    by_cases htop : v = top4V
    · subst htop; simp [ht, gTemplate]
    · have hlt4 : weight v < 4 := by
        have hle := Cube.CountingCompletion.weight_le v
        have hne : weight v ≠ 4 := fun h4 ↦ htop ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
        omega
      interval_cases hw : weight v
      · have hv0 : v = bot4V := eq_bot4V_of_weight_zero hw
        subst hv0; rw [hb]; fin_cases t <;> simp [gTemplate, show bot4V ≠ top4V by decide,
          show bot4V ≠ vMask4 1 by decide, show bot4V ≠ vMask4 3 by decide,
          show bot4V ≠ vMask4 5 by decide, show bot4V ≠ vMask4 8 by decide,
          show bot4V ≠ vMask4 10 by decide, show bot4V ≠ vMask4 11 by decide,
          show bot4V ≠ vMask4 12 by decide, show bot4V ≠ vMask4 13 by decide]
      · rcases eq_singV_of_weight_one hw with rfl | rfl | rfl | rfl <;> exact hs _
      · exact hp v hw
      · rcases eq_lagW3_of_weight_three hw with rfl | rfl | rfl | rfl <;> exact hl _
  rcases hg₀ with ⟨hb, ht, h2 | hE | hI⟩
  · exact absurd h2.choose_spec.choose_spec.2.2.2.2.2.2.2 hd
  · rcases hE with ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, hp | hp | ⟨_, hd0⟩⟩ |
        ⟨hs0, hs1, hs2, hs3, hl0, hl1, hl2, hl3, hp | hp | ⟨_, hd0⟩⟩
    · refine ⟨0, fun v ↦ hmatch 0 v hb ht ?_ ?_ ?_⟩
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hs0, show singV 0 = vMask4 1 by decide]; simp [gTemplate, show vMask4 1 ≠ top4V by decide]
        · rw [hs1]; simp [gTemplate, show singV 1 ≠ top4V by decide, show singV 1 ≠ vMask4 1 by decide,
            show singV 1 ≠ vMask4 3 by decide, show singV 1 ≠ vMask4 13 by decide]
        · rw [hs2]; simp [gTemplate, show singV 2 ≠ top4V by decide, show singV 2 ≠ vMask4 1 by decide,
            show singV 2 ≠ vMask4 3 by decide, show singV 2 ≠ vMask4 13 by decide]
        · rw [hs3]; simp [gTemplate, show singV 3 ≠ top4V by decide, show singV 3 ≠ vMask4 1 by decide,
            show singV 3 ≠ vMask4 3 by decide, show singV 3 ≠ vMask4 13 by decide]
      · intro w hw
        rw [hp w hw]; simp only [gTemplate]
        have hnt : w ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hw; omega
        have hn1 : w ≠ vMask4 1 := fun h ↦ by rw [h, show weight (vMask4 1) = 1 by decide] at hw; omega
        have hn13 : w ≠ vMask4 13 := fun h ↦ by rw [h, show weight (vMask4 13) = 3 by decide] at hw; omega
        have hp3 : pairV 0 1 = vMask4 3 := by decide
        simp [hnt, hn1, hn13, hp3]
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hl0]; simp [gTemplate, show lagW3 0 ≠ top4V by decide, show lagW3 0 ≠ vMask4 1 by decide,
            show lagW3 0 ≠ vMask4 3 by decide, show lagW3 0 ≠ vMask4 13 by decide]
        · rw [hl1, show lagW3 1 = vMask4 13 by decide]; simp [gTemplate, show vMask4 13 ≠ top4V by decide,
            show vMask4 13 ≠ vMask4 1 by decide, show vMask4 13 ≠ vMask4 3 by decide]
        · rw [hl2]; simp [gTemplate, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ vMask4 1 by decide,
            show lagW3 2 ≠ vMask4 3 by decide, show lagW3 2 ≠ vMask4 13 by decide]
        · rw [hl3]; simp [gTemplate, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ vMask4 1 by decide,
            show lagW3 3 ≠ vMask4 3 by decide, show lagW3 3 ≠ vMask4 13 by decide]
    · refine ⟨1, fun v ↦ hmatch 1 v hb ht ?_ ?_ ?_⟩
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hs0, show singV 0 = vMask4 1 by decide]; simp [gTemplate, show vMask4 1 ≠ top4V by decide]
        · rw [hs1]; simp [gTemplate, show singV 1 ≠ top4V by decide, show singV 1 ≠ vMask4 1 by decide,
            show singV 1 ≠ vMask4 5 by decide, show singV 1 ≠ vMask4 13 by decide]
        · rw [hs2]; simp [gTemplate, show singV 2 ≠ top4V by decide, show singV 2 ≠ vMask4 1 by decide,
            show singV 2 ≠ vMask4 5 by decide, show singV 2 ≠ vMask4 13 by decide]
        · rw [hs3]; simp [gTemplate, show singV 3 ≠ top4V by decide, show singV 3 ≠ vMask4 1 by decide,
            show singV 3 ≠ vMask4 5 by decide, show singV 3 ≠ vMask4 13 by decide]
      · intro w hw
        rw [hp w hw]; simp only [gTemplate]
        have hnt : w ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hw; omega
        have hn1 : w ≠ vMask4 1 := fun h ↦ by rw [h, show weight (vMask4 1) = 1 by decide] at hw; omega
        have hn13 : w ≠ vMask4 13 := fun h ↦ by rw [h, show weight (vMask4 13) = 3 by decide] at hw; omega
        have hp5 : pairV 0 2 = vMask4 5 := by decide
        simp [hnt, hn1, hn13, hp5]
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hl0]; simp [gTemplate, show lagW3 0 ≠ top4V by decide, show lagW3 0 ≠ vMask4 1 by decide,
            show lagW3 0 ≠ vMask4 5 by decide, show lagW3 0 ≠ vMask4 13 by decide]
        · rw [hl1, show lagW3 1 = vMask4 13 by decide]; simp [gTemplate, show vMask4 13 ≠ top4V by decide,
            show vMask4 13 ≠ vMask4 1 by decide, show vMask4 13 ≠ vMask4 5 by decide]
        · rw [hl2]; simp [gTemplate, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ vMask4 1 by decide,
            show lagW3 2 ≠ vMask4 5 by decide, show lagW3 2 ≠ vMask4 13 by decide]
        · rw [hl3]; simp [gTemplate, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ vMask4 1 by decide,
            show lagW3 3 ≠ vMask4 5 by decide, show lagW3 3 ≠ vMask4 13 by decide]
    · exact absurd hd0 hd
    · refine ⟨2, fun v ↦ hmatch 2 v hb ht ?_ ?_ ?_⟩
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hs0]; simp [gTemplate, show singV 0 ≠ top4V by decide, show singV 0 ≠ vMask4 8 by decide,
            show singV 0 ≠ vMask4 12 by decide, show singV 0 ≠ vMask4 11 by decide]
        · rw [hs1]; simp [gTemplate, show singV 1 ≠ top4V by decide, show singV 1 ≠ vMask4 8 by decide,
            show singV 1 ≠ vMask4 12 by decide, show singV 1 ≠ vMask4 11 by decide]
        · rw [hs2]; simp [gTemplate, show singV 2 ≠ top4V by decide, show singV 2 ≠ vMask4 8 by decide,
            show singV 2 ≠ vMask4 12 by decide, show singV 2 ≠ vMask4 11 by decide]
        · rw [hs3, show singV 3 = vMask4 8 by decide]; simp [gTemplate, show vMask4 8 ≠ top4V by decide]
      · intro w hw
        rw [hp w hw]; simp only [gTemplate]
        have hnt : w ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hw; omega
        have hn8 : w ≠ vMask4 8 := fun h ↦ by rw [h, show weight (vMask4 8) = 1 by decide] at hw; omega
        have hn11 : w ≠ vMask4 11 := fun h ↦ by rw [h, show weight (vMask4 11) = 3 by decide] at hw; omega
        have hp12 : pairV 2 3 = vMask4 12 := by decide
        simp [hnt, hn8, hn11, hp12]
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hl0]; simp [gTemplate, show lagW3 0 ≠ top4V by decide, show lagW3 0 ≠ vMask4 8 by decide,
            show lagW3 0 ≠ vMask4 12 by decide, show lagW3 0 ≠ vMask4 11 by decide]
        · rw [hl1]; simp [gTemplate, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ vMask4 8 by decide,
            show lagW3 1 ≠ vMask4 12 by decide, show lagW3 1 ≠ vMask4 11 by decide]
        · rw [hl2, show lagW3 2 = vMask4 11 by decide]; simp [gTemplate, show vMask4 11 ≠ top4V by decide,
            show vMask4 11 ≠ vMask4 8 by decide, show vMask4 11 ≠ vMask4 12 by decide]
        · rw [hl3]; simp [gTemplate, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ vMask4 8 by decide,
            show lagW3 3 ≠ vMask4 12 by decide, show lagW3 3 ≠ vMask4 11 by decide]
    · refine ⟨3, fun v ↦ hmatch 3 v hb ht ?_ ?_ ?_⟩
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hs0]; simp [gTemplate, show singV 0 ≠ top4V by decide, show singV 0 ≠ vMask4 8 by decide,
            show singV 0 ≠ vMask4 10 by decide, show singV 0 ≠ vMask4 11 by decide]
        · rw [hs1]; simp [gTemplate, show singV 1 ≠ top4V by decide, show singV 1 ≠ vMask4 8 by decide,
            show singV 1 ≠ vMask4 10 by decide, show singV 1 ≠ vMask4 11 by decide]
        · rw [hs2]; simp [gTemplate, show singV 2 ≠ top4V by decide, show singV 2 ≠ vMask4 8 by decide,
            show singV 2 ≠ vMask4 10 by decide, show singV 2 ≠ vMask4 11 by decide]
        · rw [hs3, show singV 3 = vMask4 8 by decide]; simp [gTemplate, show vMask4 8 ≠ top4V by decide]
      · intro w hw
        rw [hp w hw]; simp only [gTemplate]
        have hnt : w ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hw; omega
        have hn8 : w ≠ vMask4 8 := fun h ↦ by rw [h, show weight (vMask4 8) = 1 by decide] at hw; omega
        have hn11 : w ≠ vMask4 11 := fun h ↦ by rw [h, show weight (vMask4 11) = 3 by decide] at hw; omega
        have hp10 : pairV 1 3 = vMask4 10 := by decide
        simp [hnt, hn8, hn11, hp10]
      · intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
        · rw [hl0]; simp [gTemplate, show lagW3 0 ≠ top4V by decide, show lagW3 0 ≠ vMask4 8 by decide,
            show lagW3 0 ≠ vMask4 10 by decide, show lagW3 0 ≠ vMask4 11 by decide]
        · rw [hl1]; simp [gTemplate, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ vMask4 8 by decide,
            show lagW3 1 ≠ vMask4 10 by decide, show lagW3 1 ≠ vMask4 11 by decide]
        · rw [hl2, show lagW3 2 = vMask4 11 by decide]; simp [gTemplate, show vMask4 11 ≠ top4V by decide,
            show vMask4 11 ≠ vMask4 8 by decide, show vMask4 11 ≠ vMask4 10 by decide]
        · rw [hl3]; simp [gTemplate, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ vMask4 8 by decide,
            show lagW3 3 ≠ vMask4 10 by decide, show lagW3 3 ≠ vMask4 11 by decide]
    · exact absurd hd0 hd
  · rcases hI with ⟨_, _, _, _, _, hd0, _⟩ | ⟨_, _, _, _, _, hd0, _⟩ <;> exact absurd hd0 hd

/-- **Main Theorem 2 of `OneStepZeroMiddle`**: once `c ≠ 0` and `d ≠ 0`, sparse `g` and sparse
`g' = hK P ∘ vertexComplement` force either `P` or `revDirPoly P` into one of the eight
templates `(gTemplate t a c d, hTemplate s a c d)`, contradicting `not_sparse_template`. -/
theorem not_sparse_nonzero_middle [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hgs : IsSparseGrad a c d g)
    (hhs : IsSparseGrad a⁻¹ (d / a) (c / a) (fun v ↦ hK P (vertexComplement v)))
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) :
    False := by
  have ha : a ≠ 0 := h1.1
  have hca : c / a ≠ 0 := div_ne_zero hc ha
  have hh_templ_of_ep0 : ∀ {h₀ : Vertex 4 → K} (s : Fin 2),
      (∀ v, h₀ (vertexComplement v) = gTemplate ⟨s.val, by omega⟩ a⁻¹ (d / a) (c / a) v) →
      ∀ v, h₀ v = hTemplate s a c d v := by
    intro h₀ s hgt v
    have hv := hgt (vertexComplement v)
    rw [vertexComplement_involutive] at hv
    rw [hv]
    fin_cases s <;> simp only [gTemplate, hTemplate, vcomp_eq_top4V, vcomp_eq_1, vcomp_eq_3,
      vcomp_eq_5, vcomp_eq_13]
    all_goals
      by_cases h0 : v = bot4V
      · subst h0; simp
      · by_cases h2 : v = vMask4 2
        · subst h2; simp [show vMask4 2 ≠ bot4V by decide, show vMask4 2 ≠ vMask4 14 by decide,
            show vMask4 2 ≠ vMask4 12 by decide, show vMask4 2 ≠ vMask4 10 by decide]
        · by_cases h14 : v = vMask4 14
          · subst h14; simp [show vMask4 14 ≠ bot4V by decide, show vMask4 14 ≠ vMask4 2 by decide]
          · simp [h0, h2, h14]
  have hh_cases : (∃ s : Fin 2, ∀ v, hK P v = hTemplate s a c d v) ∨
      (∃ s : Fin 2, ∀ v, hK (revDirPoly P) v = hTemplate s a c d v) := by
    rcases isSparseGrad_eq_gTemplate hca hhs with ⟨t', ht'⟩
    fin_cases t'
    · exact Or.inl ⟨0, hh_templ_of_ep0 0 ht'⟩
    · exact Or.inl ⟨1, hh_templ_of_ep0 1 ht'⟩
    · right
      refine ⟨0, hh_templ_of_ep0 0 fun v ↦ ?_⟩
      rw [hK_revDirPoly, revVertex_vertexComplement, ht']
      simp [gTemplate, rev_eq_top4V, rev_eq_8, rev_eq_12, rev_eq_11]
    · right
      refine ⟨1, hh_templ_of_ep0 1 fun v ↦ ?_⟩
      rw [hK_revDirPoly, revVertex_vertexComplement, ht']
      simp [gTemplate, rev_eq_top4V, rev_eq_8, rev_eq_10, rev_eq_11]
  rcases hh_cases with ⟨s, hs⟩ | ⟨s, hs⟩
  · rcases isSparseGrad_eq_gTemplate hd hgs with ⟨t, ht⟩
    exact not_sparse_template hQ h1 hc hd t s (fun v ↦ by rw [hg, ht]) hs hQF
  · rcases isSparseGrad_eq_gTemplate hd (isSparseGrad_revVertex hgs) with ⟨t, ht⟩
    exact not_sparse_template (isQuadric_revDirPoly hQ) (isOneStepLayerForm_revDirPoly h1) hc hd t s
      (fun v ↦ by rw [gE_revDirPoly a b c d v, hg]; exact congrArg toE (ht v))
      hs (QOneStep_revDirPoly_factor hQF)

end ZeroMiddle

end IntegrableSystems.BHCC.Quadric.OneStep
