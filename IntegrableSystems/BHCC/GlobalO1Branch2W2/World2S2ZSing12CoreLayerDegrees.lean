/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreMat

/-!
# The actual multiaffine layer-degree bounds

The four lag coordinates map to layer variable 3. Differentiating in `l1`
(index 12) removes that coordinate and reduces the bound from four to three.
These statements hold over every field, including finite characteristic.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- The Hamming-layer specialization in the normalized output order. -/
def layerSlot : Fin 15 → Fin 4 := ![0,1,1,1,1,2,2,2,2,2,2,3,3,3,3]

def layerMap : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 4) K :=
  rename layerSlot

private theorem lag_exponent (d : Fin 15 →₀ ℕ) :
    (d.mapDomain layerSlot) 3 = d 11 + d 12 + d 13 + d 14 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [layerSlot, Fin.sum_univ_succ, Finsupp.single_apply]
  <;> omega

/-- A bound on the sum of lag exponents gives the exact layer-variable bound. -/
theorem layer_degree_of_exponents (P : MvPolynomial (Fin 15) K) (n : ℕ)
    (h : ∀ d, P.coeff d ≠ 0 → d 11 + d 12 + d 13 + d 14 ≤ n) :
    (layerMap P).degreeOf 3 ≤ n := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨d, hd, hdc⟩ := coeff_rename_ne_zero layerSlot P m (mem_support_iff.mp hm)
  rw [← hd, lag_exponent]
  exact h d hdc

/-- Multiaffinity bounds `deg_u3` by four on the entire layer space. -/
theorem multiaffine_layer_degree (P : MvPolynomial (Fin 15) K)
    (hma : ∀ v, P.degreeOf v ≤ 1) : (layerMap P).degreeOf 3 ≤ 4 := by
  apply layer_degree_of_exponents
  intro d hd
  have hi (v : Fin 15) : d v ≤ 1 :=
    (le_degreeOf_of_mem_support v (mem_support_iff.mpr hd)).trans (hma v)
  have h11 := hi 11
  have h12 := hi 12
  have h13 := hi 13
  have h14 := hi 14
  omega

/-- The actual `l1` derivative has layer degree at most three. -/
theorem multiaffine_l1_derivative_layer_degree (P : MvPolynomial (Fin 15) K)
    (hma : ∀ v, P.degreeOf v ≤ 1) : (layerMap (pderiv 12 P)).degreeOf 3 ≤ 3 := by
  apply layer_degree_of_exponents
  intro d hd
  rw [coeff_pderiv] at hd
  have hp : P.coeff (d + Finsupp.single 12 1) ≠ 0 := left_ne_zero_of_mul hd
  have hi (v : Fin 15) : (d + Finsupp.single 12 1 : Fin 15 →₀ ℕ) v ≤ 1 :=
    (le_degreeOf_of_mem_support v (mem_support_iff.mpr hp)).trans (hma v)
  have h11 := hi 11
  have h12 := hi 12
  have h13 := hi 13
  have h14 := hi 14
  norm_num [Finsupp.add_apply, Finsupp.single_apply] at h11 h12 h13 h14
  omega

#print axioms multiaffine_layer_degree
#print axioms multiaffine_l1_derivative_layer_degree
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
