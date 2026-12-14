module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1LayeredFinish

import Mathlib.Tactic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Structural reductions for direct cubic classification

This module proves layered commutator proportionality, endpoint subtraction,
antipodal reversal, stability of the residual mixed identity, and Step A for
an endpoint contrast tensor. The global replacement transfer and residual
Steps B–C remain open; the two cubic classification theorems are not exported.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

open Finset MvPolynomial

variable {K : Type*} [Field K]

theorem HomogeneousSquarefreeOn.sub {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F G : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn d F) (hG : HomogeneousSquarefreeOn d G) :
    HomogeneousSquarefreeOn d (F - G) := by
  simpa [sub_eq_add_neg] using hF.add (hG.C_mul (-1))

theorem squarefree_quadratic_ext {V : Type*} [Fintype V] [DecidableEq V]
    {F G : MvPolynomial V K} (hF : HomogeneousSquarefreeOn 2 F)
    (hG : HomogeneousSquarefreeOn 2 G)
    (h : ∀ v w, v ≠ w → F.coeff (squarefreeExponent {v,w}) =
      G.coeff (squarefreeExponent {v,w})) : F = G := by
  rw [hF, hG]
  apply Finset.sum_congr rfl
  intro S hS
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  rw [h v w hvw]

theorem quadratic_directional_linear_coeff {V : Type*} [Fintype V] [DecidableEq V]
    {Q : MvPolynomial V K} (hQ : HomogeneousSquarefreeOn 2 Q)
    {a w : V → K} (hw : ∑ u, w u = 0)
    (ha : ∀ u v, u ≠ v → Q.coeff (squarefreeExponent {u,v}) = a u + a v)
    (v : V) :
    (directional w Q).coeff (squarefreeExponent {v}) =
      (∑ u, a u * w u) - 2 * a v * w v := by
  classical
  rw [directional_eq_sum_pderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, coeff_sum, coeff_smul, smul_eq_mul]
  simp_rw [hQ.coeff_pderiv]
  have he : ∀ u, w u * (if u ∈ ({v} : Finset V) then 0 else
      Q.coeff (squarefreeExponent (insert u {v}))) =
      w u * (a u + a v) - if u = v then 2 * a v * w v else 0 := by
    intro u
    by_cases huv : u = v
    · subst u; simp; ring
    · simp [huv, ha u v huv]
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem sum_layerIndex (B : Fin 5 → K) :
    (∑ v : CubeVertex, B (layerIndex v)) =
      ∑ m : Fin 5, (Nat.choose 4 m.val : K) * B m := by
  rw [cubeVertices_explicit]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [Fin.sum_univ_succ, layerIndex, Nat.choose]
  ring

theorem cubic_layer_coefficients_proportional [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hQuad : QuadraticKernelClassification r)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ lam : Fin 5 → K, ∀ a : LayerHyperplane (layerTotals r),
      ∀ v w : CubeVertex, v ≠ w →
        (directional (layerDirection r a.val) F).coeff (squarefreeExponent {v,w}) =
          lam (layerIndex v) * a.val (layerIndex v) / segreWeight r v +
          lam (layerIndex w) * a.val (layerIndex w) / segreWeight r w := by
  choose A hA using cubic_layer_derivative_coefficients hr hQuad h
  have hcomm : ∀ a b : LayerHyperplane (layerTotals r), ∀ m,
      2 * (A a m * b.val m - A b m * a.val m) =
        ∑ n : Fin 5, (Nat.choose 4 n.val : K) *
          (A a n * b.val n - A b n * a.val n) := by
    intro a b m
    have he (v : CubeVertex) := congrArg
      (fun P : MvPolynomial CubeVertex K ↦ P.coeff (squarefreeExponent {v}))
      (directional_comm (layerDirection r b.val) (layerDirection r a.val) F)
    have ht (a : LayerHyperplane (layerTotals r)) :
        ∑ v, layerDirection r a.val v = 0 := by
      exact (sigma_layerDirection r a.val).trans a.property
    have hq (a : LayerHyperplane (layerTotals r)) :
        HomogeneousSquarefreeOn 2 (directional (layerDirection r a.val) F) :=
      h.lower.directional _
    have hs (a b : LayerHyperplane (layerTotals r)) :
        (∑ v : CubeVertex, A a (layerIndex v) / segreWeight r v *
          layerDirection r b.val v) =
        ∑ n : Fin 5, (Nat.choose 4 n.val : K) * (A a n * b.val n) := by
      rw [← sum_layerIndex]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [layerDirection]
      field_simp [segreWeight_ne_zero hr v]
    have hv : ∃ v : CubeVertex, layerIndex v = m := by
      fin_cases m
      · exact ⟨∅, rfl⟩
      · exact ⟨{0}, rfl⟩
      · exact ⟨{0,1}, by decide⟩
      · exact ⟨{0,1,2}, by decide⟩
      · exact ⟨univ, by decide⟩
    obtain ⟨v, hv⟩ := hv
    have ev := he v
    rw [quadratic_directional_linear_coeff (hq a) (ht b) (hA a),
      quadratic_directional_linear_coeff (hq b) (ht a) (hA b), hs a b, hs b a] at ev
    have hc (a b : LayerHyperplane (layerTotals r)) :
        A a (layerIndex v) / segreWeight r v * layerDirection r b.val v =
          A a m * b.val m := by
      dsimp [layerDirection]
      rw [hv]
      field_simp [segreWeight_ne_zero hr v]
    simp only [mul_assoc] at ev
    rw [hc a b, hc b a] at ev
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination -ev
  obtain ⟨lam, hlam⟩ := layered_proportionality (layerTotals r)
    (by simpa [layerTotals_bottom] using segreWeight_ne_zero hr ∅)
    (by simp [layerTotals_top]) A hcomm
  exact ⟨lam, fun a v w hvw ↦ by rw [hA a v w hvw, hlam a, hlam a]⟩

/-- Coordinate tensor of the cubic part, also defined for arbitrary polynomials. -/
noncomputable def cubicTensor (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex) : K := (pderiv u (pderiv v (pderiv w F))).coeff 0

theorem cubicTensor_swap12 (F : MvPolynomial CubeVertex K) (u v w : CubeVertex) :
    cubicTensor F u v w = cubicTensor F v u w := by
  exact congrArg (fun P : MvPolynomial CubeVertex K ↦ P.coeff 0)
    (pderiv_comm u v (pderiv w F))

theorem cubicTensor_swap23 (F : MvPolynomial CubeVertex K) (u v w : CubeVertex) :
    cubicTensor F u v w = cubicTensor F u w v := by
  exact congrArg (fun P : MvPolynomial CubeVertex K ↦ (pderiv u P).coeff 0)
    (pderiv_comm v w F)

theorem HomogeneousSquarefreeOn.cubicTensor_repeated {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (u v : CubeVertex) :
    cubicTensor F u u v = 0 := by
  unfold cubicTensor
  simp only [MvPolynomial.coeff_pderiv, Finsupp.zero_apply, Finsupp.single_eq_same,
    Finsupp.add_apply, zero_add, Nat.cast_one]
  rw [hF.coeff_zero_of_repeated _ u (by simp [Finsupp.single_apply])]
  ring

/-- Polarization in arbitrary directions; no evaluation point is needed. -/
noncomputable def cubicPolarization (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex → K) : K :=
  (directional u (directional v (directional w F))).coeff 0

theorem cubicPolarization_swap12 (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex → K) :
    cubicPolarization F u v w = cubicPolarization F v u w := by
  exact congrArg (fun P : MvPolynomial CubeVertex K ↦ P.coeff 0)
    (directional_comm u v (directional w F))

theorem cubicPolarization_swap23 (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex → K) :
    cubicPolarization F u v w = cubicPolarization F u w v := by
  exact congrArg (fun P : MvPolynomial CubeVertex K ↦ (directional u P).coeff 0)
    (directional_comm v w F)

/-- Middle contrasts based at the lower endpoint. -/
def middleContrast (v : Middle) : CubeVertex → K :=
  Pi.single v.val 1 - Pi.single ∅ 1

theorem directional_unit (v : CubeVertex) :
    directional (Pi.single v (1 : K)) = pderiv v := by
  ext w
  simp [Pi.single_apply, eq_comm]

theorem cubicPolarization_coordinates (F : MvPolynomial CubeVertex K)
    (u v w : CubeVertex) :
    cubicPolarization F (Pi.single u 1) (Pi.single v 1) (Pi.single w 1) =
      cubicTensor F u v w := by
  simp only [cubicPolarization, directional_unit, cubicTensor]

theorem HomogeneousSquarefreeOn.directional_coeff {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} {F : MvPolynomial V K}
    (hF : HomogeneousSquarefreeOn d F) (w : V → K) (S : Finset V) :
    (LayeredDerivatives.directional w F).coeff (squarefreeExponent S) =
      ∑ u, w u * if u ∈ S then 0 else F.coeff (squarefreeExponent (insert u S)) := by
  classical
  rw [directional_eq_sum_pderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, coeff_sum, coeff_smul,
    smul_eq_mul, hF.coeff_pderiv]

theorem directional_e3_pair_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → K) (hw : ∑ u, w u = 0) (u v : V) (huv : u ≠ v) :
    (directional w (esymm V K 3)).coeff (squarefreeExponent {u,v}) =
      -(w u + w v) := by
  classical
  rw [(homogeneousSquarefreeOn_esymm 3).directional_coeff]
  have he (x : V) : w x * (if x ∈ ({u,v} : Finset V) then 0 else
      (esymm V K 3).coeff (squarefreeExponent (insert x {u,v}))) =
      w x - if x ∈ ({u,v} : Finset V) then w x else 0 := by
    by_cases hx : x ∈ ({u,v} : Finset V)
    · simp [hx]
    · simp [hx, coeff_esymm_squarefree 3 (insert x {u,v}) (by simp [hx, huv])]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hw]
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun x : V ↦ x ∈ ({u,v} : Finset V)) = {u,v} := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
  rw [hf]
  simp [huv, add_comm]

/-- The endpoint relation and the elementary cubic subtraction from §4.4. -/
theorem cubic_endpoint_residual [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hQuad : QuadraticKernelClassification r)
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ (kap : K) (lam : Fin 5 → K),
      directional endpointDirection (F - C kap * esymm CubeVertex K 3) = 0 ∧
      ∀ a : LayerHyperplane (layerTotals r), ∀ v w : CubeVertex, v ≠ w →
        (directional (layerDirection r a.val) (F - C kap * esymm CubeVertex K 3)).coeff
          (squarefreeExponent {v,w}) =
        (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) * a.val (layerIndex v) +
        (lam (layerIndex w) / segreWeight r w + kap * segreWeight r w) * a.val (layerIndex w) := by
  obtain ⟨lam, hlam⟩ := cubic_layer_coefficients_proportional hr hQuad h
  let a := endpointLayerProfile hr
  have hbot : (∅ : CubeVertex) ≠ univ := by decide
  have he := hlam a ∅ univ hbot
  rw [layerDirection_endpoint, h.lower.coeff_endpoint] at he
  simp only [Finset.mem_insert, true_or, ↓reduceIte, Finset.mem_singleton,
    or_true, sub_self] at he
  have hrel : lam 0 / segreWeight r ∅ ^ 2 = lam 4 := by
    apply sub_eq_zero.mp
    simpa [a, endpointLayerProfile, layerIndex, Pi.single_apply, hbot, div_eq_mul_inv,
      pow_two, mul_assoc, sub_eq_add_neg] using he.symm
  let kap := -lam 4
  have hcoeff (a : LayerHyperplane (layerTotals r)) (v w : CubeVertex) (hvw : v ≠ w) :
      (directional (layerDirection r a.val) (F - C kap * esymm CubeVertex K 3)).coeff
        (squarefreeExponent {v,w}) =
        (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) * a.val (layerIndex v) +
        (lam (layerIndex w) / segreWeight r w + kap * segreWeight r w) * a.val (layerIndex w) := by
    simp only [map_sub, directional_mul, directional_C, zero_mul, zero_add, coeff_sub, coeff_C_mul]
    rw [hlam a v w hvw, directional_e3_pair_coeff _
      ((sigma_layerDirection r a.val).trans a.property) v w hvw]
    dsimp [layerDirection]
    ring
  refine ⟨kap, lam, ?_, hcoeff⟩
  have hR := h.lower.sub ((homogeneousSquarefreeOn_esymm (K := K) 3).C_mul kap)
  apply squarefree_quadratic_ext (hR.directional endpointDirection)
    (by simp [HomogeneousSquarefreeOn])
  intro v w hvw
  rw [← layerDirection_endpoint hr, hcoeff a v w hvw]
  have hz (v : CubeVertex) :
      (lam (layerIndex v) / segreWeight r v + kap * segreWeight r v) *
        a.val (layerIndex v) = 0 := by
    by_cases hv0 : v = ∅
    · subst v
      have hg := segreWeight_ne_zero hr ∅
      dsimp [a, endpointLayerProfile, kap, layerIndex]
      norm_num
      have hrel' := (div_eq_iff (pow_ne_zero 2 hg)).mp hrel
      rw [hrel']
      field_simp [hg]
      ring_nf
      simp
    by_cases hv4 : v = univ
    · subst v
      simp [a, endpointLayerProfile, kap, layerIndex]
    have h0 : layerIndex v ≠ 0 := by
      intro he
      exact hv0 (Finset.card_eq_zero.mp (congrArg Fin.val he))
    have h4 : layerIndex v ≠ 4 := by
      intro he
      exact hv4 (Finset.eq_univ_of_card v (congrArg Fin.val he))
    simp [a, endpointLayerProfile, Ne.symm h0, Ne.symm h4]
  rw [hz, hz]
  simp

/-- Complement all three bits of a slice. -/
def reverseSlice (A : Slice K) : Slice K := fun v ↦ A vᶜ

theorem sigma_reverseSlice (A : Slice K) : sigma (reverseSlice A) = sigma A := by
  exact Equiv.sum_comp (Equiv.ofBijective (fun v : SliceVertex ↦ vᶜ)
    (Function.bijective_iff_has_inverse.mpr ⟨fun v ↦ vᶜ, compl_compl, compl_compl⟩)) A

set_option maxHeartbeats 1000000 in
theorem CompatibleSlices.antipodal {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {k : Fin 4} {A B C D : Slice K}
    (hc : CompatibleSlices (fun i ↦ (r i)⁻¹) k A B C D) :
    CompatibleSlices r k (reverseSlice D) (reverseSlice C) (reverseSlice B) (reverseSlice A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sigma_reverseSlice, sigma_reverseSlice]
    linear_combination hc.sumAC - hc.sumAD
  · rw [sigma_reverseSlice, sigma_reverseSlice]
    linear_combination hc.sumAB - hc.sumAD
  · rw [sigma_reverseSlice, sigma_reverseSlice]
    exact hc.sumAD.symm
  · intro j
    have hAB := hc.sumAB
    have hAC := hc.sumAC
    have hAD := hc.sumAD
    have h0 := hc.moments 0
    have h1 := hc.moments 1
    have h2 := hc.moments 2
    simp only [moment, sigma, sliceVertices_explicit] at hAB hAC hAD h0 h1 h2 ⊢
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at hAB hAC hAD h0 h1 h2 ⊢
    simp only [reverseSlice, Finset.compl_eq_univ_sdiff,
      show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide, Finset.sdiff_eq_filter]
    fin_cases k <;> fin_cases j <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, neighbor, momentP, momentQ, momentWeight, stepToward,
        sliceVertex, Fin.succAbove, Fin.succAboveEmb,
        show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide] at h0 h1 h2 ⊢
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 1 * hAB + r 0 * hAC - r 1 * hAD - (r 0 * r 1) * h0
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 1 ^ 2 / r 2) * hAB + (r 0 * r 1 / r 2) * hAC - (r 1 ^ 2 / r 2) * hAD
        - (r 0 * r 1 * (r 1 - r 2) / r 2) * h0 - (r 0 * r 1 ^ 2 / r 2) * h1
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 1 ^ 2 / r 3) * hAB + (r 0 * r 1 / r 3) * hAC - (r 1 ^ 2 / r 3) * hAD
        - (r 0 * r 1 * (r 1 - r 2) / r 3) * h0
        - (r 0 * r 1 ^ 2 * (r 2 - r 3) / (r 2 * r 3)) * h1 - (r 0 * r 1 ^ 2 / r 3) * h2
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 1 * hAB + r 0 * hAC - r 0 * hAD - (r 0 * r 1) * h0
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 2 * hAB + r 1 * hAC - r 2 * hAD - (r 1 * r 2) * h1
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 2 ^ 2 / r 3) * hAB + (r 1 * r 2 / r 3) * hAC - (r 2 ^ 2 / r 3) * hAD
        - (r 1 * r 2 * (r 2 - r 3) / r 3) * h1 - (r 1 * r 2 ^ 2 / r 3) * h2
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 1 * r 2 / r 0) * hAB + (r 1 ^ 2 / r 0) * hAC - (r 1 ^ 2 / r 0) * hAD
        - (r 1 ^ 2 * r 2 / r 0) * h0 + (r 1 * r 2 * (r 0 - r 1) / r 0) * h1
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 2 * hAB + r 1 * hAC - r 1 * hAD - (r 1 * r 2) * h1
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 3 * hAB + r 2 * hAC - r 3 * hAD - (r 2 * r 3) * h2
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 2 * r 3 / r 0) * hAB + (r 2 ^ 2 / r 0) * hAC - (r 2 ^ 2 / r 0) * hAD
        - (r 2 ^ 2 * r 3 / r 0) * h0 + (r 2 ^ 2 * r 3 * (r 0 - r 1) / (r 0 * r 1)) * h1
        + (r 2 * r 3 * (r 1 - r 2) / r 0) * h2
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        (r 2 * r 3 / r 1) * hAB + (r 2 ^ 2 / r 1) * hAC - (r 2 ^ 2 / r 1) * hAD
        - (r 2 ^ 2 * r 3 / r 1) * h1 + (r 2 * r 3 * (r 1 - r 2) / r 1) * h2
    · linear_combination (norm := (field_simp [hr 0, hr 1, hr 2, hr 3]; ring))
        r 3 * hAB + r 2 * hAC - r 2 * hAD - (r 2 * r 3) * h2

theorem mapDomain_squarefreeExponent {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (S : Finset V) :
    Finsupp.mapDomain f (squarefreeExponent S) = squarefreeExponent (S.image f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [squarefreeExponent]
  | @insert v S hv ih =>
    have hfv : f v ∉ S.image f := by simpa [hf.eq_iff] using hv
    simp only [squarefreeExponent, Finset.sum_insert hv, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finset.image_insert, Finset.sum_insert hfv] at ih ⊢
    rw [ih]

theorem HomogeneousSquarefreeOn.rename_equiv {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {d : ℕ} {F : MvPolynomial V K} (hF : HomogeneousSquarefreeOn d F) (e : V ≃ W) :
    HomogeneousSquarefreeOn d (rename e F) := by
  rw [homogeneousSquarefreeOn_iff] at hF ⊢
  intro m hm
  let n := Finsupp.mapDomain e.symm m
  have hmn : Finsupp.mapDomain e n = m := by
    simp [n, ← Finsupp.mapDomain_comp]
  have hn : F.coeff n ≠ 0 := by
    rw [← coeff_rename_mapDomain e e.injective F n, hmn]
    exact hm
  obtain ⟨S, hS, he⟩ := hF n hn
  refine ⟨S.image e, by simpa [Finset.card_image_of_injective _ e.injective] using hS, ?_⟩
  rw [← mapDomain_squarefreeExponent e e.injective S, he, hmn]

/-- The complement equivalence on the full face. -/
def cubeAntipode : CubeVertex ≃ CubeVertex where
  toFun := compl
  invFun := compl
  left_inv := compl_compl
  right_inv := compl_compl

theorem cubeVertex_compl (k : Fin 4) (b : Bool) (v : SliceVertex) :
    (cubeVertex k (b,v))ᶜ = cubeVertex k (!b,vᶜ) := by
  fin_cases k <;> cases b <;>
    rcases sliceVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Field K] in
theorem cubeConcatenate_compl (k : Fin 4) (A B : Slice K) :
    (fun v ↦ cubeConcatenate k A B vᶜ) =
      cubeConcatenate k (reverseSlice B) (reverseSlice A) := by
  funext v
  obtain ⟨⟨b,a⟩, rfl⟩ := (cubeVertexEquiv k).surjective v
  rw [cubeVertexEquiv_apply, cubeVertex_compl, cubeConcatenate_vertex, cubeConcatenate_vertex]
  cases b <;> rfl

theorem eval_antipodal (k : Fin 4) (F : MvPolynomial CubeVertex K) (A B : Slice K) :
    eval (cubeConcatenate k A B) (rename compl F) =
      eval (cubeConcatenate k (reverseSlice B) (reverseSlice A)) F := by
  rw [eval_rename]
  exact congrArg (fun x ↦ eval x F) (cubeConcatenate_compl k A B)

/-- Antipodal reversal, with the original nonzero parameters made explicit. -/
theorem NormalizedPairKernel.antipodal {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r d F G) :
    NormalizedPairKernel (fun i ↦ (r i)⁻¹) d (rename compl G) (rename compl F) := by
  refine ⟨h.upper.rename_equiv cubeAntipode, h.lower.rename_equiv cubeAntipode, ?_⟩
  intro k A B C D hc
  have he := h.equation k _ _ _ _ (hc.antipodal hr)
  simp only [eval_antipodal, inv_pow]
  apply (mul_right_inj' (pow_ne_zero (d-1) (hr k))).mp
  field_simp [hr k]
  linear_combination he

theorem HomogeneousSquarefreeOn.cubicTensor_repeated13 {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (u v : CubeVertex) :
    cubicTensor F u v u = 0 := by
  rw [cubicTensor_swap23, hF.cubicTensor_repeated]
theorem HomogeneousSquarefreeOn.cubicTensor_repeated23 {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (u v : CubeVertex) :
    cubicTensor F u v v = 0 := by
  rw [cubicTensor_swap12, hF.cubicTensor_repeated13]
theorem cubicPolarization_sub1 (F : MvPolynomial CubeVertex K) (a b v w : CubeVertex → K) :
    cubicPolarization F (a-b) v w = cubicPolarization F a v w - cubicPolarization F b v w := by
  unfold cubicPolarization
  rw [directional_sub_direction]
  change (directional a (directional v (directional w F)) -
    directional b (directional v (directional w F))).coeff 0 = _
  rw [coeff_sub]
theorem cubicPolarization_sub2 (F : MvPolynomial CubeVertex K) (u a b w : CubeVertex → K) :
    cubicPolarization F u (a-b) w = cubicPolarization F u a w - cubicPolarization F u b w := by
  unfold cubicPolarization
  rw [directional_sub_direction]
  change (directional u (_ - _)).coeff 0 = _
  rw [map_sub, coeff_sub]
  rfl
theorem cubicPolarization_sub3 (F : MvPolynomial CubeVertex K) (u v a b : CubeVertex → K) :
    cubicPolarization F u v (a-b) = cubicPolarization F u v a - cubicPolarization F u v b := by
  unfold cubicPolarization
  rw [directional_sub_direction]
  change (directional u (directional v (_ - _))).coeff 0 = _
  rw [map_sub, map_sub, coeff_sub]
  rfl
theorem cubicPolarization_contrasts {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (u v w : Middle) :
    cubicPolarization F (middleContrast u) (middleContrast v) (middleContrast w) =
      cubicTensor F u.val v.val w.val - cubicTensor F ∅ v.val w.val -
        cubicTensor F ∅ u.val w.val - cubicTensor F ∅ u.val v.val := by
  simp only [middleContrast, cubicPolarization_sub1, cubicPolarization_sub2,
    cubicPolarization_sub3, cubicPolarization_coordinates]
  rw [hF.cubicTensor_repeated23, hF.cubicTensor_repeated13,
    hF.cubicTensor_repeated, hF.cubicTensor_repeated]
  rw [cubicTensor_swap23 F u.val v.val ∅, cubicTensor_swap12 F u.val ∅ v.val,
    cubicTensor_swap12 F u.val ∅ w.val]
  ring
theorem cubicTensor_endpoint {F : MvPolynomial CubeVertex K}
    (hD : directional endpointDirection F = 0) (u v : CubeVertex) :
    cubicTensor F ∅ u v = cubicTensor F univ u v := by
  have he := congrArg (fun P : MvPolynomial CubeVertex K ↦
    (pderiv u (pderiv v P)).coeff 0) hD
  rw [directional_endpoint] at he
  simp only [map_sub, coeff_sub, map_zero, AddMonoidAlgebra.coeff_zero] at he
  change cubicTensor F u v ∅ - cubicTensor F u v univ = 0 at he
  rw [cubicTensor_swap23 F u v ∅, cubicTensor_swap12 F u ∅ v,
    cubicTensor_swap23 F u v univ, cubicTensor_swap12 F u univ v] at he
  exact sub_eq_zero.mp he
theorem cubicTensor_both_endpoints {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (hD : directional endpointDirection F = 0)
    (v : CubeVertex) : cubicTensor F ∅ univ v = 0 := by
  have he := cubicTensor_endpoint hD ∅ v
  rw [hF.cubicTensor_repeated, cubicTensor_swap12] at he
  exact he.symm
theorem cubicPolarization_repeated_contrast {F : MvPolynomial CubeVertex K}
    (hF : HomogeneousSquarefreeOn 3 F) (u v : Middle) :
    cubicPolarization F (middleContrast u) (middleContrast u) (middleContrast v) =
      -2 * cubicTensor F ∅ u.val v.val := by
  rw [cubicPolarization_contrasts hF, hF.cubicTensor_repeated,
    hF.cubicTensor_repeated23]
  ring
theorem directional_rename {V W : Type*} (e : V ≃ W) (u : W → K)
    (F : MvPolynomial V K) :
    directional u (rename e F) = rename e (directional (u ∘ e) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF,hG]
  | mul_X F v hF => simp [hF, Function.comp_def]
theorem slicePolynomial_directional (k : Fin 4) (u : CubeVertex → K)
    (F : MvPolynomial CubeVertex K) :
    directional (u ∘ cubeVertex k) (slicePolynomial k F) =
      slicePolynomial k (directional u F) := by
  unfold slicePolynomial
  rw [directional_rename]
  congr 2
  apply congrArg directional
  funext v
  exact congrArg u ((cubeVertexEquiv k).apply_symm_apply v)
theorem slicePolynomial_sub_e3 (k : Fin 4) (F : MvPolynomial CubeVertex K) (c : K) :
    slicePolynomial k (F - C c * esymm CubeVertex K 3) =
      slicePolynomial k F - C c * esymm (Bool × SliceVertex) K 3 := by
  simp [slicePolynomial, rename_esymm]
/-- The mixed replacement identity survives cubic subtraction and every further
tangent differentiation, including the tensor extraction at the origin. -/
theorem residual_mixed_iterated_zero [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {k : Fin 4} {scalar : K}
    {F G : MvPolynomial (Bool × SliceVertex) K}
    (hpair : NormalizedPairEquation r k scalar
      (fun A B ↦ eval (concatenate A B) F) (fun A B ↦ eval (concatenate A B) G))
    (c : K) (q : Slice K) (hq : sigma q = 0) (v : SliceVertex)
    (ws : List ((Bool × SliceVertex) → K)) (hws : ∀ w ∈ ws, sigma w = 0)
    (y : (Bool × SliceVertex) → K) (hy : sigma y = 0) :
    eval y (iteratedDirectional ws (directional (concatenate 0 q)
      (directional (concatenate (momentResidual r k v) 0)
        (F - C c * esymm (Bool × SliceVertex) K 3)))) = 0 := by
  apply iterated_tangent_differentiation _ ws hws y hy
  intro x hx
  let A : Slice K := fun a ↦ x (false,a)
  let B : Slice K := fun a ↦ x (true,a)
  have he : concatenate A B = x := by
    funext ⟨b,a⟩
    cases b <;> rfl
  have hAB : sigma A + sigma B = 0 := by
    rw [← sigma_concatenate, he]
    exact hx
  rw [mixed_sub_e3 F c (concatenate 0 q) (concatenate (momentResidual r k v) 0)
    (by rw [sigma_concatenate]; simpa [sigma] using hq)
    (by rw [sigma_concatenate, sigma_momentResidual]; simp [sigma])
    (by intro ⟨b,a⟩; cases b <;> simp [concatenate]) x hx]
  rw [← he]
  exact mixed_directional_zero hr hpair A B _ q hAB
    (sigma_momentResidual r k v) (moment_momentResidual r k v) hq
/-- The cubic contrast tensor and the quadratic endpoint coefficient in (9). -/
structure EndpointCubicTensor (r : Fin 4 → K) where
  hessian : Middle → Middle → K
  value : Middle → Middle → Middle → K
  hessian_symm : ∀ a b, hessian a b = hessian b a
  hessian_diag : ∀ a, hessian a a = 0
  swap12 : ∀ a b c, value a b c = value b a c
  swap23 : ∀ a b c, value a b c = value a c b
  repeated : ∀ a b, value a a b = -2 * hessian a b
  replace : ∀ a b c k, k ∈ b.val → k ∉ a.val →
    value a b c = ∑ j ∈ a.val, momentWeight r k j a.val * value (single j) b c
namespace EndpointCubicTensor
variable {r : Fin 4 → K} (T : EndpointCubicTensor r)
theorem repeated23 (a b : Middle) : T.value a b b = -2 * T.hessian a b := by
  rw [T.swap12, T.swap23, T.repeated, T.hessian_symm]
theorem repeated13 (a b : Middle) : T.value a b a = -2 * T.hessian a b := by
  rw [T.swap23, T.repeated]
theorem hessian_replace [CharZero K] (a b : Middle) (k : Fin 4)
    (hk : k ∈ b.val) (ha : k ∉ a.val) :
    T.hessian a b = ∑ j ∈ a.val, momentWeight r k j a.val * T.hessian (single j) b := by
  have he := T.replace a b b k hk ha
  simp_rw [T.repeated23] at he
  have hs : (∑ j ∈ a.val, momentWeight r k j a.val * (-2 * T.hessian (single j) b)) =
      -2 * ∑ j ∈ a.val, momentWeight r k j a.val * T.hessian (single j) b := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs] at he
  linear_combination (-1/2 : K) * he
theorem expand_pair (i j : Fin 4) (hij : i ≠ j) (b c : Middle)
    (k : Fin 4) (hk : k ∈ c.val) (hki : k ≠ i) (hkj : k ≠ j) :
    T.value (pair i j) b c =
      momentWeight r k i {i,j} * T.value (single i) b c +
      momentWeight r k j {i,j} * T.value (single j) b c := by
  rw [T.swap23, T.replace (pair i j) c b k hk (by simp [hki,hkj])]
  simp only [pair_val, Finset.sum_pair hij]
  rw [T.swap23 (single i), T.swap23 (single j)]
theorem hessian_expand_pair [CharZero K] (i j : Fin 4) (hij : i ≠ j) (c : Middle)
    (k : Fin 4) (hk : k ∈ c.val) (hki : k ≠ i) (hkj : k ≠ j) :
    T.hessian (pair i j) c =
      momentWeight r k i {i,j} * T.hessian (single i) c +
      momentWeight r k j {i,j} * T.hessian (single j) c := by
  simpa only [pair_val, Finset.sum_pair hij] using
    T.hessian_replace (pair i j) c k hk (by simp [hki,hkj])
/-- Expanding a repeated pair in both slots is the common calculation in
Steps A and C, with the multipliers left visible. -/
theorem pair_comparison [CharZero K] (i j : Fin 4) (hij : i ≠ j) (v : Middle)
    (k : Fin 4) (hk : k ∈ v.val) (hki : k ≠ i) (hkj : k ≠ j) :
    2 * momentWeight r k i {i,j} * momentWeight r k j {i,j} *
      T.value (single i) (single j) v =
      2 * (momentWeight r k i {i,j} ^ 2 - momentWeight r k i {i,j}) *
        T.hessian (single i) v +
      2 * (momentWeight r k j {i,j} ^ 2 - momentWeight r k j {i,j}) *
        T.hessian (single j) v := by
  have hi := T.expand_pair i j hij (single i) v k hk hki hkj
  have hj := T.expand_pair i j hij (single j) v k hk hki hkj
  have hh := T.expand_pair i j hij (pair i j) v k hk hki hkj
  rw [T.repeated, T.swap12 (single j) (single i)] at hi
  rw [T.repeated] at hj
  rw [T.repeated, T.hessian_expand_pair i j hij v k hk hki hkj,
    T.swap12 (single i) (pair i j), T.swap12 (single j) (pair i j), hi, hj] at hh
  linear_combination -hh
theorem separating_pair_zero [CharZero K] (i j k : Fin 4)
    (hij : i < j) (hjk : j < k) (v : Middle) (hj : j ∈ v.val) :
    T.value (single i) (single k) v = 0 := by
  have hw : momentWeight r j i {i,k} = 1 ∧ momentWeight r j k {i,k} = 1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [momentWeight, stepToward] at *
  have he := T.pair_comparison i k (by omega) v j hj (by omega) (by omega)
  rw [hw.1, hw.2] at he
  linear_combination (1/2 : K) * he
theorem ordered_singleton_zero [CharZero K] (i j k : Fin 4)
    (hij : i < j) (hjk : j < k) :
    T.value (single i) (single j) (single k) = 0 := by
  rw [T.swap23]
  exact T.separating_pair_zero i j k hij hjk (single j) (by simp)
theorem singleton_triple_zero [CharZero K] (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.value (single i) (single j) (single k) = 0 := by
  by_cases hi : i < j
  · by_cases hj : j < k
    · exact T.ordered_singleton_zero i j k hi hj
    · by_cases hk : i < k
      · rw [T.swap23]
        exact T.ordered_singleton_zero i k j hk (by omega)
      · rw [T.swap23, T.swap12]
        exact T.ordered_singleton_zero k i j (by omega) hi
  · by_cases hk : i < k
    · rw [T.swap12]
      exact T.ordered_singleton_zero j i k (by omega) hk
    · by_cases hj : j < k
      · rw [T.swap12, T.swap23]
        exact T.ordered_singleton_zero j k i hj (by omega)
      · rw [T.swap12, T.swap23, T.swap12]
        exact T.ordered_singleton_zero k j i (by omega) (by omega)
/-- Step A: a singleton strictly between two others kills the outer Hessian entry. -/
theorem nonadjacent_singletons_zero [CharZero K] (hr : ∀ i, r i ≠ 0)
    (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    T.hessian (single i) (single k) = 0 := by
  have hz := T.separating_pair_zero i j k hij hjk (pair i j) (by simp)
  have he := T.replace (pair i j) (single k) (single i) k (by simp)
    (by simp only [pair_val, mem_insert, mem_singleton, not_or]; constructor <;> omega)
  simp only [pair_val, Finset.sum_pair (show i ≠ j by omega)] at he
  rw [T.swap12 (pair i j) (single k), T.swap23 (single k),
    T.swap12 (single k) (single i)] at he
  rw [hz, T.repeated13, T.singleton_triple_zero j k i (by omega) (by omega) (by omega), mul_zero, add_zero] at he
  have hm := momentWeight_ne_zero hr k i {i,j}
  exact (mul_eq_zero.mp (by linear_combination (1/2 : K) * he :
    momentWeight r k i {i,j} * T.hessian (single i) (single k) = 0)).resolve_left hm
end EndpointCubicTensor
/-- Package the endpoint coefficient and contrast polarization once the
global replacement rule has been transferred from the sliced mixed identity. -/
noncomputable def endpointCubicTensor {r : Fin 4 → K} {R : MvPolynomial CubeVertex K}
    (hR : HomogeneousSquarefreeOn 3 R)
    (hrep : ∀ a b c : Middle, ∀ k : Fin 4, k ∈ b.val → k ∉ a.val →
      cubicPolarization R (middleContrast a) (middleContrast b) (middleContrast c) =
        ∑ j ∈ a.val, momentWeight r k j a.val *
          cubicPolarization R (middleContrast (single j)) (middleContrast b) (middleContrast c)) :
    EndpointCubicTensor r where
  hessian a b := cubicTensor R ∅ a.val b.val
  value a b c := cubicPolarization R (middleContrast a) (middleContrast b) (middleContrast c)
  hessian_symm a b := cubicTensor_swap23 R ∅ a.val b.val
  hessian_diag a := hR.cubicTensor_repeated23 ∅ a.val
  swap12 _ _ _ := cubicPolarization_swap12 R _ _ _
  swap23 _ _ _ := cubicPolarization_swap23 R _ _ _
  repeated a b := cubicPolarization_repeated_contrast hR a b
  replace := hrep
theorem momentWeight_remote_pair (r : Fin 4 → K) :
    momentWeight r 3 0 {0,2} = r 2 / r 1 := by
  norm_num [momentWeight, stepToward]
/-- The upper transport and scalar comparison reduce the full classification
to the lower classification at the parameters and their inverses. -/
theorem cubic_pair_eq_e3_of_lower_classification [CharZero K]
    (hLo : ∀ {s : Fin 4 → K}, (∀ i, s i ≠ 0) → s 3 = 1 →
      QuadraticKernelClassification s → ∀ {P Q : MvPolynomial CubeVertex K},
      NormalizedPairKernel s 3 P Q → ∃ c : K, P = C c * esymm CubeVertex K 3)
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hQuad : QuadraticKernelClassification r)
    (hQuadInv : QuadraticKernelClassification (fun i ↦ (r i)⁻¹))
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ c : K, F = C c * esymm CubeVertex K 3 ∧
      G = C c * esymm CubeVertex K 3 ∧ ∀ i : Fin 4, (r i ^ 2 - 1) * c = 0 := by
  obtain ⟨cLo,hF⟩ := hLo hr hr3 hQuad h
  obtain ⟨cUp,hG⟩ := hLo (fun i ↦ inv_ne_zero (hr i)) (by simp [hr3])
    hQuadInv (h.antipodal hr)
  have hG' : G = C cUp * esymm CubeVertex K 3 := by
    have he := congrArg (rename (compl : CubeVertex → CubeVertex)) hG
    have hinv : (compl : CubeVertex → CubeVertex) ∘ compl = id := by
      funext v
      exact compl_compl v
    rw [rename_rename, hinv, rename_id_apply, map_mul, rename_C,
      show rename (compl : CubeVertex → CubeVertex) (esymm CubeVertex K 3) =
        esymm CubeVertex K 3 from rename_esymm CubeVertex K 3 cubeAntipode] at he
    exact he
  have hh : NormalizedPairKernel r 3 (C cLo * esymm CubeVertex K 3)
      (C cUp * esymm CubeVertex K 3) := by simpa only [← hF, ← hG'] using h
  obtain ⟨hc,hs⟩ := elementary_cubic_pair_scalars hr hr3 cLo cUp hh
  exact ⟨cUp, hc ▸ hF, hG', hs⟩
end IntegrableSystems.BHCC.GlobalO1Branch1.LayeredDerivatives

end
