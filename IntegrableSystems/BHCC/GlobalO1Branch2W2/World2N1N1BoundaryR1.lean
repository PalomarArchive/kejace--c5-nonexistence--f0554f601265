module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2BoundaryGlobal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundarySlot
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryRev

/-!
# World II, stratum `(1,1)`, boundary pairs: the first-order case of the slot principle (lane N11F)

Kernel-checked steps of the proof of Theorem 15.5 of `docs/conjectures/o1-branch2-world2.md`
(§15.10, slot principle) at a layered zero `W = (x₀, x₁, x₂, x₃)` of the top pair, with first-order
paths `W + ε σ`. Write `z j(σ) = −Const j(σ) / Slope j(σ)` for the limit value of lower face `j`.

* `slotRestricted_of_layeredZero` (**restricted slot lemma**): if two of the three common limit
  values `z (slotCommonFace m r₁)`, `z (slotCommonFace m r₂)` agree identically, the two upper faces
  `m.castSucc`, `m.succ` have different limit values, and the values `z (slotCommonFace m r₁)`,
  `z (slotCommonFace m r₃)` have a nonzero `2 × 2` Jacobian minor at some point, then the top solve
  on the profile `(x₁, x₂, x₃)` does not depend on slot `m` on the plane where the weight-3 values
  at the slots `m.succAbove r₁` and `m.succAbove r₂` agree.
* `faceIdent_of_layeredZero` (**Step 0 of §15.10**): if the slot Wronskian of slot `m` does not
  vanish at the diagonal point `φ = −DB bot / DA bot` (all limit values at the direction `e_bot`),
  the limit values of the lower faces `m.castSucc`, `m.succ` agree identically.
* `slotW_ne_zero_of_genericPole`, `g2PolyR1_not_forall`: (G2) at generic pole points, from
  `clearedGradY P (lagW3 m) ≠ 0` and `splitRegPoly P ≠ 0`.
* `slots_zeroOne_of_layeredZero` (and `zeroThree`, `threeTwo`, `zeroTwo`, `threeOne`): the three
  slot statements of Lemma 15.7 at one generic pole point, from `G = layeredGradG` nonzero at the two
  weight-2 vertices `v` with `v n₀ = false`, `v n₀' = true`. All Jacobian and difference witnesses
  are at the directions `e_bot`, `e_bot + e_c` (`c` a weight-2 initial vertex), where they are entries
  of `G` (`jacEntry_r1`, `diffEntry_r1`).
* `cross_all_of_genericPole`, `cross_all_of_diag`: density over the generic pole family and over
  the triples.
* **`piFacet_zeroOne_of_weight2`, `piFacet_zeroThree_of_weight2`, `piFacet_threeTwo_of_weight2`,
  `piFacet_zeroTwo_of_weight2`, `piFacet_threeOne_of_weight2`**: the Π-facet at the pairs `(0,1)`,
  `(0,3)`, `(3,2)`, `(0,2)`, `(3,1)` (top solve depends only on `u n₀`) whenever `G` is not
  identically zero on the generic pole family at both weight-2 vertices `v` with `v n₀ = false`,
  `v n₀' = true` (the first-order case `r = 1` of the dossier). No hypothesis on `∇b*` (no (R1)).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R1Slot

variable {K : Type*} [Field K]

/-! ### The slot Wronskian (copied from the slot-witness module) -/

private def slotSub_r1 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  aeval (fun k : Fin 4 ↦ if k = m then C c else X k) F

private theorem eval_slotSub_r1 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) : eval y (slotSub_r1 m c F) = eval (update y m c) F := by
  rw [slotSub_r1, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f F) (funext fun k ↦ ?_)
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk]

private def slotWronskian_r1 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  slotSub_r1 m 1 B * slotSub_r1 m 0 A - slotSub_r1 m 0 B * slotSub_r1 m 1 A

private theorem eval_slotWronskian_r1 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (slotWronskian_r1 m A B) =
      eval (update y m 1) B * eval (update y m 0) A -
        eval (update y m 0) B * eval (update y m 1) A := by
  simp only [slotWronskian_r1, map_sub, map_mul, eval_slotSub_r1]

private theorem slot_cross_r1 {m : Fin 4} {A B : MvPolynomial (Fin 4) K} (hA : A.degreeOf m ≤ 1)
    (hB : B.degreeOf m ≤ 1) (y : Fin 4 → K) (c c' : K) :
    eval (update y m c) B * eval (update y m c') A -
        eval (update y m c') B * eval (update y m c) A =
      (c - c') * eval y (slotWronskian_r1 m A B) := by
  have a1 := eval_update_of_degreeOf_le_one hA y c
  have a2 := eval_update_of_degreeOf_le_one hA y c'
  have a3 := eval_update_of_degreeOf_le_one hA y 1
  have b1 := eval_update_of_degreeOf_le_one hB y c
  have b2 := eval_update_of_degreeOf_le_one hB y c'
  have b3 := eval_update_of_degreeOf_le_one hB y 1
  simp only [slotWronskian_r1, map_sub, map_mul, eval_slotSub_r1]
  generalize eval (update y m c) A = Ac at a1 ⊢
  generalize eval (update y m c') A = Ac' at a2 ⊢
  generalize eval (update y m 1) A = A1 at a3 ⊢
  generalize eval (update y m c) B = Bc at b1 ⊢
  generalize eval (update y m c') B = Bc' at b2 ⊢
  generalize eval (update y m 1) B = B1 at b3 ⊢
  subst a1 a2 a3 b1 b2 b3
  ring

private theorem castSucc_succAbove_of_ne_r1 : ∀ (m m' : Fin 4), m' ≠ m →
    m.castSucc.succAbove m' = m.succ.succAbove m' := by
  decide

private theorem eval_update_slotWronskian_r1 (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) (c : K) :
    eval (update y m c) (slotWronskian_r1 m A B) = eval y (slotWronskian_r1 m A B) := by
  simp only [slotWronskian_r1, map_sub, map_mul, eval_slotSub_r1, update_idem]

private def slotWronskian3_r1 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 3) K :=
  aeval (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X) (slotWronskian_r1 m A B)

private theorem eval_slotWronskian3_r1 (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) :
    eval (fun r ↦ y (m.succAbove r)) (slotWronskian3_r1 m A B) =
      eval y (slotWronskian_r1 m A B) := by
  rw [slotWronskian3_r1, eval_aeval_eq]
  have h : (fun k ↦ eval (fun r ↦ y (m.succAbove r))
      (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X k)) =
      Fin.insertNth m 0 (fun r ↦ y (m.succAbove r)) := by
    funext k
    refine Fin.succAboveCases m ?_ (fun r ↦ ?_) k
    · simp
    · simp
  rw [h, ← eval_update_slotWronskian_r1 m A B _ (y m), Fin.update_insertNth]
  exact congrArg (fun f ↦ eval f (slotWronskian_r1 m A B)) (Fin.insertNth_self_removeNth m y)

/-! ### Linear forms in the initial data -/

private def faceForm_r1 (D : Vertex 4 → K) (j : Fin 5) : MvPolynomial (InitialVertex 4) K :=
  ∑ v, (if h : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4 then X ⟨_, h⟩ else 0) *
    C (D v)

private theorem eval_faceForm_r1 (D : Vertex 4 → K) (j : Fin 5) (σ : InitialData 4 K) :
    eval σ (faceForm_r1 D j) = ∑ v, lower4 σ j v * D v := by
  simp only [faceForm_r1, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [lower4, ext0]
  split_ifs <;> simp

private theorem eval_pderiv_faceForm_r1 (D : Vertex 4 → K) (j : Fin 5) (w : InitialVertex 4)
    (σ : InitialData 4 K) :
    eval σ (pderiv w (faceForm_r1 D j)) = ∑ v, lower4 (Pi.single w 1) j v * D v := by
  simp only [faceForm_r1, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [lower4, ext0]
  split_ifs with h
  · rw [pderiv_X]
    by_cases hw : w = ⟨_, h⟩
    · subst hw; simp [mul_comm]
    · simp [Ne.symm hw]
  · simp

/-! ### Clearing denominators and vanishing from algebraic independence -/

/-- A polynomial evaluated at the ratios `−pb i / pa i`, with the denominators cleared. -/
private theorem exists_cleared_r1 {τ : Type*} {n : ℕ} (pa pb : Fin n → MvPolynomial τ K)
    (G : MvPolynomial (Fin n) K) :
    ∃ (Cl : MvPolynomial τ K) (D : ℕ), ∀ u : τ → K, (∀ i, eval u (pa i) ≠ 0) →
      eval u Cl = (∏ j : Fin n, eval u (pa j) ^ D) *
        eval (fun i ↦ -eval u (pb i) / eval u (pa i)) G := by
  classical
  set D := G.totalDegree
  refine ⟨∑ m ∈ G.support, C (G.coeff m) * ∏ j : Fin n, ((-pb j) ^ m j * pa j ^ (D - m j)), D,
    fun u hune ↦ ?_⟩
  have hmj_le (m : Fin n →₀ ℕ) (hm : m ∈ G.support) (j : Fin n) : m j ≤ D := by
    by_cases h0 : m j = 0
    · omega
    · exact (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)).trans (le_totalDegree hm)
  let z : Fin n → K := fun j ↦ -eval u (pb j) / eval u (pa j)
  simp only [map_sum, map_mul, eval_C, map_prod, map_pow, map_neg]
  conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod_eq : (∏ j : Fin n, eval u (pa j) ^ D) * (∏ j : Fin n, z j ^ m j) =
      ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmj := hmj_le m hm j
    have hpow_split :
        eval u (pa j) ^ D = eval u (pa j) ^ m j * eval u (pa j) ^ (D - m j) := by
      rw [← pow_add, Nat.add_sub_cancel' hmj]
    have hpa_ne : eval u (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hune j)
    dsimp only [z]
    rw [div_pow, hpow_split]
    field_simp [hpa_ne]
  calc G.coeff m * ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j))
      = G.coeff m * ((∏ j : Fin n, eval u (pa j) ^ D) * ∏ j : Fin n, z j ^ m j) := by
        rw [hprod_eq]
    _ = (∏ j : Fin n, eval u (pa j) ^ D) * (G.coeff m * ∏ j : Fin n, z j ^ m j) := by ring

/-- A polynomial that vanishes at the values of algebraically independent ratios `−pb i / pa i`
on a nonempty principal open set is zero. -/
private theorem eq_zero_of_algIndep_r1 [Infinite K] {τ : Type*} {n : ℕ}
    {pa pb : Fin n → MvPolynomial τ K} (hpa : ∀ i, pa i ≠ 0)
    (hind : Function.Injective
      (aeval (fun i : Fin n ↦
        -(algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)) (pb i)) /
          algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)) (pa i)) :
        MvPolynomial (Fin n) K →ₐ[K] FractionRing (MvPolynomial τ K)))
    {g : MvPolynomial τ K} (hg : g ≠ 0) {G : MvPolynomial (Fin n) K}
    (h : ∀ u : τ → K, eval u g ≠ 0 →
      (∀ i, eval u (pa i) ≠ 0) ∧ eval (fun i ↦ -eval u (pb i) / eval u (pa i)) G = 0) :
    G = 0 := by
  classical
  apply (injective_iff_map_eq_zero _).mp hind
  set D := G.totalDegree
  let cleared : MvPolynomial τ K :=
    ∑ m ∈ G.support, C (G.coeff m) * ∏ j : Fin n, ((-pb j) ^ m j * pa j ^ (D - m j))
  have hmj_le (m : Fin n →₀ ℕ) (hm : m ∈ G.support) (j : Fin n) : m j ≤ D := by
    by_cases h0 : m j = 0
    · omega
    · exact (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)).trans (le_totalDegree hm)
  have hcleared_zero : cleared = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun u hu ↦ ?_
    obtain ⟨hune, hGz⟩ := h u hu
    let z : Fin n → K := fun j ↦ -eval u (pb j) / eval u (pa j)
    have hfac : eval u cleared = (∏ j : Fin n, eval u (pa j) ^ D) * eval z G := by
      simp only [cleared, map_sum, map_mul, eval_C, map_prod, map_pow, map_neg]
      conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod_eq : (∏ j : Fin n, eval u (pa j) ^ D) * (∏ j : Fin n, z j ^ m j) =
          ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hmj := hmj_le m hm j
        have hpow_split :
            eval u (pa j) ^ D = eval u (pa j) ^ m j * eval u (pa j) ^ (D - m j) := by
          rw [← pow_add, Nat.add_sub_cancel' hmj]
        have hpa_ne : eval u (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hune j)
        dsimp only [z]
        rw [div_pow, hpow_split]
        field_simp [hpa_ne]
      calc G.coeff m * ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j))
          = G.coeff m * ((∏ j : Fin n, eval u (pa j) ^ D) * ∏ j : Fin n, z j ^ m j) := by
            rw [hprod_eq]
        _ = (∏ j : Fin n, eval u (pa j) ^ D) * (G.coeff m * ∏ j : Fin n, z j ^ m j) := by ring
    rw [hfac, hGz, mul_zero]
  let ι := algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))
  let zF : Fin n → FractionRing (MvPolynomial τ K) := fun j ↦ -(ι (pb j)) / ι (pa j)
  have hι_ne : ∀ j : Fin n, ι (pa j) ≠ 0 := fun j h0 ↦
    hpa j (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  have hfacF : ι cleared = (∏ j : Fin n, ι (pa j) ^ D) * aeval zF G := by
    simp only [cleared, map_sum, map_mul, map_prod, map_pow, map_neg]
    conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod_eq : (∏ j : Fin n, ι (pa j) ^ D) * (∏ j : Fin n, zF j ^ m j) =
        ∏ j : Fin n, ((-ι (pb j)) ^ m j * ι (pa j) ^ (D - m j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hmj := hmj_le m hm j
      have hpow_split : ι (pa j) ^ D = ι (pa j) ^ m j * ι (pa j) ^ (D - m j) := by
        rw [← pow_add, Nat.add_sub_cancel' hmj]
      have hpa_ne : ι (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hι_ne j)
      dsimp only [zF]
      rw [div_pow, hpow_split]
      field_simp [hpa_ne]
    change algebraMap K _ (G.coeff m) * _ = _
    calc algebraMap K _ (G.coeff m) * ∏ j : Fin n, ((-ι (pb j)) ^ m j * ι (pa j) ^ (D - m j))
        = algebraMap K _ (G.coeff m) *
            ((∏ j : Fin n, ι (pa j) ^ D) * ∏ j : Fin n, zF j ^ m j) := by
          rw [hprod_eq]
      _ = (∏ j : Fin n, ι (pa j) ^ D) *
            (algebraMap K _ (G.coeff m) * ∏ j : Fin n, zF j ^ m j) := by
          ring
  rw [hcleared_zero, map_zero] at hfacF
  exact (mul_eq_zero.mp hfacF.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero D (hι_ne j))

/-- A nonzero polynomial over an infinite field is nonzero at some point. -/
private theorem exists_eval_ne_zero_r1 [Infinite K] {τ : Type*} {g : MvPolynomial τ K}
    (hg : g ≠ 0) : ∃ u : τ → K, eval u g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hg (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])

/-! ### The limit cross identity of two adjacent upper faces -/

/-- At a direction `σ` with all slopes nonzero, the cross identity of the upper faces
`m.castSucc`, `m.succ` reads `(z m.succ − z m.castSucc) · W_m(y) = 0`, with `y` the limit values
seen by upper face `m.succ`. -/
private theorem limit_slot_r1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0) (σ : InitialData 4 K)
    (hσ : ∀ j : Fin 5, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j ≠ 0) :
    let z : Fin 5 → K := fun j ↦
      -layeredConstForm P x₀ x₁ x₂ x₃ σ j / layeredSlopeForm P x₀ x₁ x₂ x₃ σ j
    (z m.succ - z m.castSucc) *
      eval (fun m' ↦ z (m.succ.succAbove m')) (slotWronskian_r1 m (topA P x₁ x₂ x₃)
        (topB P x₁ x₂ x₃)) = 0 := by
  classical
  intro z
  have hAm := isMultiAffine_topA hMA x₁ x₂ x₃ m
  have hBm := isMultiAffine_topB hMA x₁ x₂ x₃ m
  have hlim := layeredZero_firstOrder_pair_cross hMA x₀ x₁ x₂ x₃ hA0 hB0 m.castSucc m.succ
    hcross σ hσ
  dsimp only at hlim
  have hz (j : Fin 5) :
      -(∑ v, lower4 σ j v * eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v P)) /
        (∑ v, lower4 σ j v *
          eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (pderiv top4V P))) = z j := rfl
  simp only [hz] at hlim
  let y : Fin 4 → K := fun m' ↦ z (m.succ.succAbove m')
  have hpt1 : (fun m' ↦ z (m.castSucc.succAbove m')) = update y m (z m.succ) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_castSucc_self]
    · rw [update_of_ne hm', castSucc_succAbove_of_ne_r1 m m' hm']
  have hpt2 : (fun m' ↦ z (m.succ.succAbove m')) = update y m (z m.castSucc) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_succ_self]
    · rw [update_of_ne hm']
  rw [hpt1, hpt2] at hlim
  have hWr := slot_cross_r1 hAm hBm y (z m.succ) (z m.castSucc)
  rw [sub_eq_zero.mpr hlim] at hWr
  exact hWr.symm

/-! ### The restricted slot lemma -/

private theorem fin3_cases_r1 : ∀ r₁ r₂ r₃ r : Fin 3, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ → r ≠ r₃ →
    r = r₁ ∨ r = r₂ := by
  decide

/-- **Restricted slot lemma.** At a layered zero of the top pair, let the limit values
`z j(σ) = −Const j(σ) / Slope j(σ)` of the lower solves along `W + ε σ` satisfy: no slope form is
identically zero; the two common values `z (slotCommonFace m r₁)` and `z (slotCommonFace m r₂)`
agree identically; `z m.castSucc ≢ z m.succ`; and the values `z (slotCommonFace m r₁)`,
`z (slotCommonFace m r₃)` have a nonzero `2 × 2` Jacobian minor at some point. Then the top solve
on the profile `(x₁, x₂, x₃)` does not depend on its `m`-th weight-3 value on the plane where the
values at the slots `m.succAbove r₁` and `m.succAbove r₂` agree. -/
theorem slotRestricted_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (r₁ r₂ r₃ : Fin 3) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hslope : ∀ j : Fin 5, ∃ σ : InitialData 4 K, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j ≠ 0)
    (hident : ∀ σ : InitialData 4 K,
      layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₁) *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₂) =
        layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₂) *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₁))
    (hdiff : ∃ σ : InitialData 4 K,
      layeredConstForm P x₀ x₁ x₂ x₃ σ m.castSucc * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.succ ≠
        layeredConstForm P x₀ x₁ x₂ x₃ σ m.succ * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.castSucc)
    (hjac : ∃ (σ : InitialData 4 K) (ι : Fin 2 → InitialVertex 4),
      (Matrix.of fun i c : Fin 2 ↦
        layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m (![r₁, r₃] i)) *
            layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1) (slotCommonFace m (![r₁, r₃] i)) -
          layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m (![r₁, r₃] i)) *
            layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1)
              (slotCommonFace m (![r₁, r₃] i))).det ≠ 0)
    (y : Fin 4 → K) (hy : y (m.succAbove r₁) = y (m.succAbove r₂)) (c : K) :
    eval (update y m c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y m c) (topA P x₁ x₂ x₃) := by
  classical
  set A := topA P x₁ x₂ x₃ with hA_def
  set B := topB P x₁ x₂ x₃ with hB_def
  have hAm : A.degreeOf m ≤ 1 := isMultiAffine_topA hMA x₁ x₂ x₃ m
  have hBm : B.degreeOf m ≤ 1 := isMultiAffine_topB hMA x₁ x₂ x₃ m
  let pa : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_r1 (layeredGradA P x₀ x₁ x₂ x₃) j
  let pb : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_r1 (layeredGradB P x₀ x₁ x₂ x₃) j
  have hpa_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pa j) = layeredSlopeForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_r1 _ j σ
  have hpb_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pb j) = layeredConstForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_r1 _ j σ
  have hpa : ∀ j, pa j ≠ 0 := fun j h0 ↦ by
    obtain ⟨σ, hσ⟩ := hslope j
    rw [← hpa_ev, h0, map_zero] at hσ
    exact hσ rfl
  let d : MvPolynomial (InitialVertex 4) K :=
    pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc
  have hd : d ≠ 0 := fun h0 ↦ by
    obtain ⟨σ, hσ⟩ := hdiff
    have hev := congrArg (MvPolynomial.eval σ) h0
    simp only [d, map_sub, map_mul, hpa_ev, hpb_ev, map_zero] at hev
    exact hσ (sub_eq_zero.mp hev)
  let g : MvPolynomial (InitialVertex 4) K := (∏ j, pa j) * d
  have hg : g ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa j) hd
  -- the two independent common values
  let F : Fin 3 → Fin 5 := slotCommonFace m
  let sel : Fin 2 → Fin 3 := ![r₁, r₃]
  let κ : Fin 3 → Fin 2 := fun r ↦ if r = r₃ then 1 else 0
  let W2 : MvPolynomial (Fin 2) K := aeval (fun r ↦ X (κ r)) (slotWronskian3_r1 m A B)
  have hW2ev (w : Fin 2 → K) :
      eval w W2 = eval (fun r ↦ w (κ r)) (slotWronskian3_r1 m A B) := by
    simp only [W2, eval_aeval_eq, eval_X]
  obtain ⟨σ₀, ι₀, hdet⟩ := hjac
  have hind := algIndep_neg_div_poly_of_jacobian (fun i ↦ pa (F (sel i)))
    (fun i ↦ pb (F (sel i))) (fun i ↦ hpa _) σ₀ ι₀ (by
      convert hdet using 2
      ext i c
      simp only [Matrix.of_apply, map_sub, map_mul, hpa_ev, hpb_ev, pa, pb,
        eval_pderiv_faceForm_r1]
      rfl)
  have hW2 : W2 = 0 := by
    refine eq_zero_of_algIndep_r1 (fun i ↦ hpa _) hind hg fun σ hσ ↦ ?_
    simp only [g, map_mul, map_prod] at hσ
    have hσa : ∀ j, eval σ (pa j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hσ) j (Finset.mem_univ j)
    have hσd : eval σ d ≠ 0 := right_ne_zero_of_mul hσ
    refine ⟨fun i ↦ hσa _, ?_⟩
    have hσa' : ∀ j, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j ≠ 0 := fun j ↦ by
      rw [← hpa_ev]; exact hσa j
    have hlim := limit_slot_r1 hMA x₀ x₁ x₂ x₃ hA0 hB0 m hcross σ hσa'
    set z : Fin 5 → K := fun j ↦
      -layeredConstForm P x₀ x₁ x₂ x₃ σ j / layeredSlopeForm P x₀ x₁ x₂ x₃ σ j with hz_def
    have hne : z m.succ - z m.castSucc ≠ 0 := by
      have ha1 := hσa' m.succ
      have ha2 := hσa' m.castSucc
      have hdd : eval σ d = layeredConstForm P x₀ x₁ x₂ x₃ σ m.castSucc *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.succ -
          layeredConstForm P x₀ x₁ x₂ x₃ σ m.succ *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.castSucc := by
        simp only [d, map_sub, map_mul, hpa_ev, hpb_ev]
      have hzz : z m.succ - z m.castSucc =
          eval σ d / (layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.succ *
            layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.castSucc) := by
        rw [hdd, hz_def]
        field_simp
        ring
      rw [hzz]
      exact div_ne_zero hσd (mul_ne_zero ha1 ha2)
    have hω := (mul_eq_zero.mp hlim).resolve_left hne
    rw [hW2ev]
    have hvec : (fun r ↦ (fun i ↦ -eval σ (pb (F (sel i))) / eval σ (pa (F (sel i)))) (κ r)) =
        fun r ↦ z (m.succ.succAbove (m.succAbove r)) := by
      funext r
      simp only [hpa_ev, hpb_ev]
      by_cases hr : r = r₃
      · subst hr
        simp [κ, sel, F, slotCommonFace, z]
      · have hκ : κ r = 0 := by simp [κ, hr]
        rw [hκ]
        show z (F r₁) = z (F r)
        rcases fin3_cases_r1 r₁ r₂ r₃ r h12 h13 h23 hr with rfl | rfl
        · rfl
        · have h1 := hσa' (F r₁)
          have h2 := hσa' (F r)
          have hi := hident σ
          simp only [z]
          rw [div_eq_div_iff h1 h2]
          linear_combination -hi
    rw [hvec, eval_slotWronskian3_r1 m A B (fun m' ↦ z (m.succ.succAbove m'))]
    exact hω
  have hWr := slot_cross_r1 hAm hBm y c (y m)
  have hzero : eval y (slotWronskian_r1 m A B) = 0 := by
    rw [← eval_slotWronskian3_r1]
    have hv : (fun r ↦ y (m.succAbove r)) =
        fun r ↦ (![y (m.succAbove r₁), y (m.succAbove r₃)] : Fin 2 → K) (κ r) := by
      funext r
      by_cases hr : r = r₃
      · subst hr; simp [κ]
      · have hκ : κ r = 0 := by simp [κ, hr]
        rw [hκ]
        rcases fin3_cases_r1 r₁ r₂ r₃ r h12 h13 h23 hr with rfl | rfl
        · rfl
        · exact hy.symm
    rw [hv, ← hW2ev, hW2, map_zero]
  rw [hzero, mul_zero, update_eq_self] at hWr
  exact sub_eq_zero.mp hWr

/-! ### Sums over a face for unit directions -/

private theorem ext0_single_r1 (w : InitialVertex 4) (x : Vertex 5) :
    ext0 (Pi.single w (1 : K)) x = if x = w.val then 1 else 0 := by
  unfold ext0
  split_ifs with h hx hx
  · have hw : (⟨x, h⟩ : InitialVertex 4) = w := Subtype.ext hx
    rw [hw, Pi.single_eq_same]
  · exact Pi.single_eq_of_ne (fun heq ↦ hx (congrArg Subtype.val heq)) _
  · exact absurd (by rw [hx]; exact w.property) h
  · rfl

/-- The sum over lower face `j` for the direction `e_w`. -/
theorem faceSum_single_r1 (w : InitialVertex 4) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single w (1 : K)) j v * D v =
      if w.val j = false then D (Fin.removeNth j w.val) else 0 := by
  classical
  have hterm (v : Vertex 4) : lower4 (Pi.single w (1 : K)) j v =
      if (Fin.insertNth j false v : Vertex 5) = w.val then 1 else 0 := ext0_single_r1 w _
  simp only [hterm]
  split_ifs with hw
  · rw [Finset.sum_eq_single (Fin.removeNth j w.val)]
    · have hins : (Fin.insertNth j false (Fin.removeNth j w.val) : Vertex 5) = w.val := by
        have h := Fin.insertNth_self_removeNth j w.val
        rwa [hw] at h
      rw [if_pos hins, one_mul]
    · intro v _ hv
      rw [if_neg, zero_mul]
      intro heq
      exact hv (by rw [← heq, Fin.removeNth_insertNth])
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [if_neg, zero_mul]
    intro heq
    have hsame : (Fin.insertNth j false v : Vertex 5) j = false := by simp
    exact hw (by rw [← heq]; exact hsame)

theorem faceSum_add_r1 (σ₁ σ₂ : InitialData 4 K) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (σ₁ + σ₂) j v * D v =
      ∑ v, lower4 σ₁ j v * D v + ∑ v, lower4 σ₂ j v * D v := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h : lower4 (σ₁ + σ₂) j v = lower4 σ₁ j v + lower4 σ₂ j v := by
    simp only [lower4, ext0]
    split_ifs <;> simp
  rw [h]
  ring

/-- The bottom vertex of the five-cube as an initial vertex. -/
def botInitR1 : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

theorem faceSum_bot_r1 (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (Pi.single botInitR1 (1 : K)) j v * D v = D bot4V := by
  rw [faceSum_single_r1, if_pos (show botInitR1.val j = false from rfl)]
  rfl

/-! ### Step 0: equal limit values of the lower faces `m.castSucc`, `m.succ` -/

/-- **Step 0 of §15.10.** At a layered zero of the top pair with `DA bot ≠ 0`, let
`φ = −DB bot / DA bot` (the common limit value at the direction `e_bot`). If the slot Wronskian of
slot `m` does not vanish at the diagonal point `(φ, φ, φ, φ)`, the limit values of the lower faces
`m.castSucc` and `m.succ` agree identically. -/
theorem faceIdent_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0) {φ : K}
    (hφ : φ = -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V)
    (hW : eval (update (fun _ ↦ φ) m 1) (topB P x₁ x₂ x₃) *
        eval (update (fun _ ↦ φ) m 0) (topA P x₁ x₂ x₃) -
      eval (update (fun _ ↦ φ) m 0) (topB P x₁ x₂ x₃) *
        eval (update (fun _ ↦ φ) m 1) (topA P x₁ x₂ x₃) ≠ 0)
    (σ : InitialData 4 K) :
    layeredConstForm P x₀ x₁ x₂ x₃ σ m.castSucc * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.succ =
      layeredConstForm P x₀ x₁ x₂ x₃ σ m.succ * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.castSucc := by
  classical
  set A := topA P x₁ x₂ x₃ with hA_def
  set B := topB P x₁ x₂ x₃ with hB_def
  let pa : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_r1 (layeredGradA P x₀ x₁ x₂ x₃) j
  let pb : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_r1 (layeredGradB P x₀ x₁ x₂ x₃) j
  have hpa_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pa j) = layeredSlopeForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_r1 _ j σ
  have hpb_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pb j) = layeredConstForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_r1 _ j σ
  let d : MvPolynomial (InitialVertex 4) K :=
    pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc
  suffices hd : d = 0 by
    have hev := congrArg (MvPolynomial.eval σ) hd
    simp only [d, map_sub, map_mul, hpa_ev, hpb_ev, map_zero] at hev
    exact sub_eq_zero.mp hev
  by_contra hd
  let F : Fin 3 → Fin 5 := slotCommonFace m
  obtain ⟨Cl, D, hCl⟩ := exists_cleared_r1 (fun r ↦ pa (F r)) (fun r ↦ pb (F r))
    (slotWronskian3_r1 m A B)
  let e : InitialData 4 K := Pi.single botInitR1 1
  have hbotA (j : Fin 5) : eval e (pa j) = layeredGradA P x₀ x₁ x₂ x₃ bot4V := by
    rw [hpa_ev, layeredSlopeForm, faceSum_bot_r1]
  have hbotB (j : Fin 5) : eval e (pb j) = layeredGradB P x₀ x₁ x₂ x₃ bot4V := by
    rw [hpb_ev, layeredConstForm, faceSum_bot_r1]
  have hCl0 : eval e Cl ≠ 0 := by
    rw [hCl e (fun i ↦ by rw [hbotA]; exact hα)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (by
      rw [hbotA]; exact hα)) ?_
    have hv : (fun i ↦ -eval e (pb (F i)) / eval e (pa (F i))) =
        fun r ↦ (fun _ : Fin 4 ↦ φ) (m.succAbove r) := by
      funext r
      rw [hbotA, hbotB, hφ, neg_div]
    rw [hv, eval_slotWronskian3_r1 m A B (fun _ ↦ φ), eval_slotWronskian_r1]
    exact hW
  have hClne : Cl ≠ 0 := fun h ↦ hCl0 (by rw [h, map_zero])
  have hpa : ∀ j, pa j ≠ 0 := fun j h0 ↦ by
    have := hbotA j
    rw [h0, map_zero] at this
    exact hα this.symm
  let g : MvPolynomial (InitialVertex 4) K := (∏ j, pa j) * d * Cl
  have hg : g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa j) hd) hClne
  obtain ⟨τ, hτ⟩ := exists_eval_ne_zero_r1 hg
  simp only [g, map_mul, map_prod] at hτ
  have hτa : ∀ j, eval τ (pa j) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hτ)) j
      (Finset.mem_univ j)
  have hτd : eval τ d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hτ)
  have hτC : eval τ Cl ≠ 0 := right_ne_zero_of_mul hτ
  have hτa' : ∀ j, layeredSlopeForm P x₀ x₁ x₂ x₃ τ j ≠ 0 := fun j ↦ by
    rw [← hpa_ev]; exact hτa j
  have hlim := limit_slot_r1 hMA x₀ x₁ x₂ x₃ hA0 hB0 m hcross τ hτa'
  set z : Fin 5 → K := fun j ↦
    -layeredConstForm P x₀ x₁ x₂ x₃ τ j / layeredSlopeForm P x₀ x₁ x₂ x₃ τ j with hz_def
  have hne : z m.succ - z m.castSucc ≠ 0 := by
    have ha1 := hτa' m.succ
    have ha2 := hτa' m.castSucc
    have hdd : eval τ d = layeredConstForm P x₀ x₁ x₂ x₃ τ m.castSucc *
        layeredSlopeForm P x₀ x₁ x₂ x₃ τ m.succ -
        layeredConstForm P x₀ x₁ x₂ x₃ τ m.succ *
        layeredSlopeForm P x₀ x₁ x₂ x₃ τ m.castSucc := by
      simp only [d, map_sub, map_mul, hpa_ev, hpb_ev]
    have hzz : z m.succ - z m.castSucc =
        eval τ d / (layeredSlopeForm P x₀ x₁ x₂ x₃ τ m.succ *
          layeredSlopeForm P x₀ x₁ x₂ x₃ τ m.castSucc) := by
      rw [hdd, hz_def]
      field_simp
      ring
    rw [hzz]
    exact div_ne_zero hτd (mul_ne_zero ha1 ha2)
  have hω := (mul_eq_zero.mp hlim).resolve_left hne
  apply hτC
  rw [hCl τ (fun i ↦ hτa _)]
  have hv : (fun i ↦ -eval τ (pb (F i)) / eval τ (pa (F i))) =
      fun r ↦ (fun m' ↦ z (m.succ.succAbove m')) (m.succAbove r) := by
    funext r
    simp only [hpa_ev, hpb_ev, z, F, slotCommonFace]
  rw [hv, eval_slotWronskian3_r1 m A B (fun m' ↦ z (m.succ.succAbove m')), hω, mul_zero]

/-! ### Jacobian and difference entries at the direction `e_bot` -/

theorem iv2_wt_r1 : ∀ a b : Fin 5,
    Cube.weight (fun i : Fin 5 ↦ decide (i = a ∨ i = b)) < 4 := by
  decide

/-- The initial vertex `{a, b}` of the five-cube. -/
def iv2R1 (a b : Fin 5) : InitialVertex 4 := ⟨fun i ↦ decide (i = a ∨ i = b), iv2_wt_r1 a b⟩

/-- Jacobian entry of the limit value of lower face `F` at the direction `e_bot`, column `e_c`. -/
theorem jacEntry_r1 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (F : Fin 5)
    (c : InitialVertex 4) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1) F *
        layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single c 1) F -
      layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1) F *
        layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single c 1) F =
      if c.val F = false then layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth F c.val) else 0 := by
  simp only [layeredSlopeForm, layeredConstForm, faceSum_bot_r1, faceSum_single_r1]
  split_ifs
  · unfold layeredGradG; ring
  · ring

/-- Difference of the limit values of lower faces `F`, `F'` at the direction `e_bot + e_c` when
face `F'` does not see `c`. -/
theorem diffEntry_r1 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (F F' : Fin 5)
    (c : InitialVertex 4) (hc : c.val F' = true) :
    layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1 + Pi.single c 1) F *
        layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1 + Pi.single c 1) F' -
      layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1 + Pi.single c 1) F' *
        layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1 + Pi.single c 1) F =
      if c.val F = false then layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth F c.val) else 0 := by
  simp only [layeredSlopeForm, layeredConstForm, faceSum_add_r1, faceSum_bot_r1,
    faceSum_single_r1, hc, Bool.true_eq_false, if_false, add_zero]
  split_ifs
  · unfold layeredGradG; ring
  · ring

private theorem det2_r1 (M : Matrix (Fin 2) (Fin 2) K) (h10 : M 1 0 = 0) (h00 : M 0 0 ≠ 0)
    (h11 : M 1 1 ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  exact mul_ne_zero h00 h11

private theorem slope_bot_r1 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single botInitR1 1) j = layeredGradA P x₀ x₁ x₂ x₃ bot4V :=
  faceSum_bot_r1 j _

/-- The restricted slot lemma with all witnesses at the directions `e_bot`, `e_bot + e_c`. -/
theorem slotRestricted_of_witness [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (r₁ r₂ r₃ : Fin 3) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hident : ∀ σ : InitialData 4 K,
      layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₁) *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₂) =
        layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₂) *
          layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r₁))
    (cd : InitialVertex 4) (hcd1 : cd.val m.succ = true) (hcd2 : cd.val m.castSucc = false)
    (hGd : layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth m.castSucc cd.val) ≠ 0)
    (c₁ c₂ : InitialVertex 4) (hc1 : c₁.val (slotCommonFace m r₃) = true)
    (hc1' : c₁.val (slotCommonFace m r₁) = false)
    (hc2 : c₂.val (slotCommonFace m r₃) = false)
    (hG1 : layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth (slotCommonFace m r₁) c₁.val) ≠ 0)
    (hG2 : layeredGradG P x₀ x₁ x₂ x₃ (Fin.removeNth (slotCommonFace m r₃) c₂.val) ≠ 0)
    (y : Fin 4 → K) (hy : y (m.succAbove r₁) = y (m.succAbove r₂)) (c : K) :
    eval (update y m c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y m c) (topA P x₁ x₂ x₃) := by
  refine slotRestricted_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 m hcross r₁ r₂ r₃ h12 h13 h23
    (fun j ↦ ⟨Pi.single botInitR1 1, by rw [slope_bot_r1]; exact hα⟩) hident
    ⟨Pi.single botInitR1 1 + Pi.single cd 1, fun h ↦ ?_⟩
    ⟨Pi.single botInitR1 1, ![c₁, c₂], ?_⟩ y hy c
  · have hd := diffEntry_r1 P x₀ x₁ x₂ x₃ m.castSucc m.succ cd hcd1
    rw [h, sub_self, if_pos hcd2] at hd
    exact hGd hd.symm
  · refine det2_r1 _ ?_ ?_ ?_
    · simp only [Matrix.of_apply, jacEntry_r1, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, hc1, Bool.true_eq_false, ↓reduceIte]
    · simp only [Matrix.of_apply, jacEntry_r1, Matrix.cons_val_zero, hc1', ↓reduceIte]
      exact hG1
    · simp only [Matrix.of_apply, jacEntry_r1, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, hc2, ↓reduceIte]
      exact hG2

/-! ### The slot Wronskian at the diagonal point of a generic pole point -/

private theorem topProfile_update_w3_r1 (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (n : Fin 4)
    (c : K) :
    topProfile x₀ x₁ x₂ (update y n c) z = update (topProfile x₀ x₁ x₂ y z) (lagW3 n) c := by
  funext v
  by_cases hv : v = lagW3 n
  · subst hv
    have hw : Cube.weight (lagW3 n) = 3 := by revert n; decide
    simp [topProfile, hw, lagW3Idx_lagW3]
  · rw [update_of_ne hv]
    unfold topProfile
    by_cases hw : Cube.weight v = 3
    · have hne : lagW3Idx v ≠ n := fun h ↦ hv (by rw [← h, lagW3_lagW3Idx hw])
      simp [hw, update_of_ne hne]
    · simp [hw]

private theorem eval_allDegA_r1 (P : MvPolynomial (Vertex 4) K) (c x₁ x₂ t : K) :
    eval ![c, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * c + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![c, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_r1 (P : MvPolynomial (Vertex 4) K) (c x₁ x₂ t : K) :
    eval ![c, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * c + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![c, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- At a generic pole point: `DA bot = α(x₁, x₂, x₃)` and `DB bot = β(x₁, x₂, x₃)`. -/
theorem layeredGrad_bot_eq_of_genericPole [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    {x₀ x₁ x₂ x₃ : K} (hg : GenericPoleTriple P x₀ x₁ x₂) :
    layeredGradA P x₀ x₁ x₂ x₃ bot4V = eval ![x₁, x₂, x₃] (allDegAlpha P) ∧
      layeredGradB P x₀ x₁ x₂ x₃ bot4V = eval ![x₁, x₂, x₃] (allDegBeta P) := by
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
  have hAB := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hg x₃
  rw [eval_allDegA_r1] at hAB
  rw [eval_allDegB_r1] at hAB
  refine ⟨?_, ?_⟩
  · rw [layeredGradA_bot hMA (hpole.1 x₃), (eval_diag_topA_topB_eq_allDeg hMA _ _ _ _).1,
      eval_allDegA_r1]
    linear_combination hAB.1
  · rw [layeredGradB_bot hMA (hpole.2 x₃), (eval_diag_topA_topB_eq_allDeg hMA _ _ _ _).2,
      eval_allDegB_r1]
    linear_combination hAB.2

/-- **(G2) at a generic pole point.** With `x = (x₀, x₁, x₂, x₃)` a generic pole point at which
the upper layered profile `splitProfY P x` is regular and `∂P/∂X_{lagW3 m} ≠ 0` there, the slot
Wronskian of slot `m` of the top pair `(topA, topB) P x₁ x₂ x₃` does not vanish at the diagonal
point `φ = −DB bot / DA bot`, and `DA bot ≠ 0`. -/
theorem slotW_ne_zero_of_genericPole [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    {x₀ x₁ x₂ x₃ : K} (hg : GenericPoleTriple P x₀ x₁ x₂) (m : Fin 4)
    (hα0 : eval (midTriple ![x₀, x₁, x₂, x₃]) (allDegAlpha P) ≠ 0)
    (hα1 : eval (midTriple (shift4Val P ![x₀, x₁, x₂, x₃])) (allDegAlpha P) ≠ 0)
    (hA1 : eval (shift4Val P ![x₀, x₁, x₂, x₃]) (allDegA P) ≠ 0)
    (hq : eval (splitProfY P ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 m) P) ≠ 0) :
    layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0 ∧
      (let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) m 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) m 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) m 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) m 1) (topA P x₁ x₂ x₃) ≠ 0) := by
  classical
  obtain ⟨hDA, hDB⟩ := layeredGrad_bot_eq_of_genericPole (x₃ := x₃) hMA hΔ hW0R hg
  have hmid : midTriple ![x₀, x₁, x₂, x₃] = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  rw [hmid] at hα0
  refine ⟨by rw [hDA]; exact hα0, ?_⟩
  intro φ
  have hφ : φ = x4Val P ![x₀, x₁, x₂, x₃] := by
    show -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V = _
    rw [hDA, hDB, x4Val, hmid, neg_div]
  have hsh : shift4Val P ![x₀, x₁, x₂, x₃] = ![x₁, x₂, x₃, φ] := by
    rw [hφ]
    unfold shift4Val
    rfl
  set x₅ := x5Val P ![x₀, x₁, x₂, x₃] with hx₅
  have hY : splitProfY P ![x₀, x₁, x₂, x₃] = topProfile x₁ x₂ x₃ (fun _ ↦ φ) x₅ := by
    rw [splitProfY_eq_splitProfX_shift, splitProfX_eq_weightFin5, topProfile_diag, hx₅, x5Val, hsh]
    rfl
  set A := topA P x₁ x₂ x₃
  set B := topB P x₁ x₂ x₃
  set y₀ : Fin 4 → K := fun _ ↦ φ
  -- the upper top value solves the layered equation
  have hsol : x₅ * eval y₀ A + eval y₀ B = 0 := by
    rw [← eval_topProfile_eq hMA, ← hY, splitProfY_eq_splitProfX_shift]
    exact eval_splitProfX_eq_zero hMA hΔ hα1
  have hAy : eval y₀ A ≠ 0 := by
    rw [(eval_diag_topA_topB_eq_allDeg hMA x₁ x₂ x₃ φ).1, ← hsh]
    exact hA1
  -- the derivative in slot `m`
  have hd := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (splitProfY P ![x₀, x₁, x₂, x₃]) 1
  have hu1 : update (splitProfY P ![x₀, x₁, x₂, x₃]) (lagW3 m) 1 =
      topProfile x₁ x₂ x₃ (update y₀ m 1) x₅ := by
    rw [hY, topProfile_update_w3_r1]
  have hu0 : update (splitProfY P ![x₀, x₁, x₂, x₃]) (lagW3 m) 0 =
      topProfile x₁ x₂ x₃ (update y₀ m 0) x₅ := by
    rw [hY, topProfile_update_w3_r1]
  rw [hu1, hu0, eval_topProfile_eq hMA, eval_topProfile_eq hMA] at hd
  have ha := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₁ x₂ x₃ m) y₀ 1
  have ha' := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₁ x₂ x₃ m) y₀ φ
  have hb := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA x₁ x₂ x₃ m) y₀ 1
  have hb' := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA x₁ x₂ x₃ m) y₀ φ
  have hfix : update y₀ m φ = y₀ := by
    funext k; by_cases hk : k = m <;> simp [y₀, hk]
  rw [hfix] at ha' hb'
  have hP : eval (splitProfY P ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 m) P) =
      x₅ * eval y₀ (pderiv m A) + eval y₀ (pderiv m B) := by
    linear_combination -hd + x₅ * ha + hb
  have hkey : eval y₀ A * eval (splitProfY P ![x₀, x₁, x₂, x₃]) (pderiv (lagW3 m) P) =
      eval (update y₀ m 1) B * eval (update y₀ m 0) A -
        eval (update y₀ m 0) B * eval (update y₀ m 1) A := by
    linear_combination eval y₀ A * hP + eval y₀ (pderiv m A) * hsol +
      eval y₀ (pderiv m B) * ha' - eval (update y₀ m 0) A * hb +
      eval (update y₀ m 0) B * ha - eval y₀ (pderiv m A) * hb'
  show eval (update y₀ m 1) B * eval (update y₀ m 0) A -
        eval (update y₀ m 0) B * eval (update y₀ m 1) A ≠ 0
  rw [← hkey]
  exact mul_ne_zero hAy hq

/-! ### The pair `(0, 1)` at one layered zero -/

/-- **Pair `(0,1)`, pointwise.** At a layered zero of the top pair with `DA bot ≠ 0`, with the slot
Wronskian of slot `0` nonzero at the diagonal point `φ = −DB bot / DA bot`, and with
`G = layeredGradG` nonzero at the two weight-2 vertices `{1,2}`, `{1,3}`: the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `1`, and on the plane `u₀ = u₁` it depends on
neither slot `2` nor slot `3`. -/
theorem slots_zeroOne_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) 0 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) 0 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 1) (topA P x₁ x₂ x₃) ≠ 0)
    (g12 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0)
    (g13 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
  have hid0 := faceIdent_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 0 (hcross _ _) hα rfl hW
  have hc0 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
  have hc1 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
  simp only [hc0, hc1] at hid0
  refine ⟨topSlotPropAt_one_of_weight2 hMA x₀ x₁ x₂ x₃ hA0 hB0 (hcross _ _) hα
      ⟨pairV 1 2, by decide, by decide, g12⟩ ⟨pairV 1 3, by decide, by decide, g13⟩, ?_, ?_⟩
  · intro y hy c
    have e0 : slotCommonFace 2 0 = 0 := by decide
    have e1 : slotCommonFace 2 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 2 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 1 3) (by decide) (by decide)
      (by rw [show Fin.removeNth (2 : Fin 4).castSucc (iv2R1 1 3).val = pairV 1 2 by decide]
          exact g12)
      (iv2R1 2 4) (iv2R1 1 2) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 2 0) (iv2R1 2 4).val = pairV 1 3 by decide]
          exact g13)
      (by rw [show Fin.removeNth (slotCommonFace 2 2) (iv2R1 1 2).val = pairV 1 2 by decide]
          exact g12)
      y (by rw [show (2 : Fin 4).succAbove 0 = 0 by decide,
        show (2 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c
  · intro y hy c
    have e0 : slotCommonFace 3 0 = 0 := by decide
    have e1 : slotCommonFace 3 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 3 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 1 4) (by decide) (by decide)
      (by rw [show Fin.removeNth (3 : Fin 4).castSucc (iv2R1 1 4).val = pairV 1 3 by decide]
          exact g13)
      (iv2R1 2 3) (iv2R1 1 3) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 3 0) (iv2R1 2 3).val = pairV 1 2 by decide]
          exact g12)
      (by rw [show Fin.removeNth (slotCommonFace 3 2) (iv2R1 1 3).val = pairV 1 2 by decide]
          exact g12)
      y (by rw [show (3 : Fin 4).succAbove 0 = 0 by decide,
        show (3 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c

/-! ### The pair `(0, 3)` at one layered zero -/

/-- **Pair `(0,3)`, pointwise.** At a layered zero of the top pair with `DA bot ≠ 0`, with the slot
Wronskian of slot `0` nonzero at the diagonal point `φ = −DB bot / DA bot`, and with
`G = layeredGradG` nonzero at the two weight-2 vertices `{1,3}`, `{2,3}`: the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `1`, and on the plane `u₀ = u₁` it depends on
neither slot `2` nor slot `3`. -/
theorem slots_zeroThree_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) 0 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) 0 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 1) (topA P x₁ x₂ x₃) ≠ 0)
    (g13 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ≠ 0)
    (g23 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
  have hid0 := faceIdent_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 0 (hcross _ _) hα rfl hW
  have hc0 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
  have hc1 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
  simp only [hc0, hc1] at hid0
  refine ⟨topSlotPropAt_one_of_weight2 hMA x₀ x₁ x₂ x₃ hA0 hB0 (hcross _ _) hα
      ⟨pairV 1 3, by decide, by decide, g13⟩ ⟨pairV 1 3, by decide, by decide, g13⟩, ?_, ?_⟩
  · intro y hy c
    have e0 : slotCommonFace 2 0 = 0 := by decide
    have e1 : slotCommonFace 2 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 2 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 3 4) (by decide) (by decide)
      (by rw [show Fin.removeNth (2 : Fin 4).castSucc (iv2R1 3 4).val = pairV 2 3 by decide]
          exact g23)
      (iv2R1 2 4) (iv2R1 1 3) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 2 0) (iv2R1 2 4).val = pairV 1 3 by decide]
          exact g13)
      (by rw [show Fin.removeNth (slotCommonFace 2 2) (iv2R1 1 3).val = pairV 1 3 by decide]
          exact g13)
      y (by rw [show (2 : Fin 4).succAbove 0 = 0 by decide,
        show (2 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c
  · intro y hy c
    have e0 : slotCommonFace 3 0 = 0 := by decide
    have e1 : slotCommonFace 3 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 3 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 1 4) (by decide) (by decide)
      (by rw [show Fin.removeNth (3 : Fin 4).castSucc (iv2R1 1 4).val = pairV 1 3 by decide]
          exact g13)
      (iv2R1 2 4) (iv2R1 3 4) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 3 0) (iv2R1 2 4).val = pairV 1 3 by decide]
          exact g13)
      (by rw [show Fin.removeNth (slotCommonFace 3 2) (iv2R1 3 4).val = pairV 2 3 by decide]
          exact g23)
      y (by rw [show (3 : Fin 4).succAbove 0 = 0 by decide,
        show (3 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c

/-! ### The pair `(3, 2)` at one layered zero -/

/-- **Pair `(3,2)`, pointwise.** At a layered zero of the top pair with `DA bot ≠ 0`, with the slot
Wronskian of slot `3` nonzero at the diagonal point `φ = −DB bot / DA bot`, and with
`G = layeredGradG` nonzero at the two weight-2 vertices `{0,2}`, `{1,2}`: the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `2`, and on the plane `u₂ = u₃` it depends on
neither slot `0` nor slot `1`. -/
theorem slots_threeTwo_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) 3 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 3 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) 3 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 3 1) (topA P x₁ x₂ x₃) ≠ 0)
    (g02 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ≠ 0)
    (g12 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 2 ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 1 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 1 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 0 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 0 c) (topA P x₁ x₂ x₃)) := by
  have hid3 := faceIdent_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 3 (hcross _ _) hα rfl hW
  have hc0 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
  have hc1 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
  simp only [hc0, hc1] at hid3
  refine ⟨topSlotPropAt_two_of_weight2 hMA x₀ x₁ x₂ x₃ hA0 hB0 (hcross _ _) hα
      ⟨pairV 0 2, by decide, by decide, g02⟩ ⟨pairV 0 2, by decide, by decide, g02⟩, ?_, ?_⟩
  · intro y hy c
    have e1 : slotCommonFace 1 1 = 3 := by decide
    have e2 : slotCommonFace 1 2 = 4 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 1 (hcross _ _) 1 2 0
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e1, e2]; exact hid3 σ)
      (iv2R1 2 3) (by decide) (by decide)
      (by rw [show Fin.removeNth (1 : Fin 4).castSucc (iv2R1 2 3).val = pairV 1 2 by decide]
          exact g12)
      (iv2R1 0 2) (iv2R1 1 3) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 1 1) (iv2R1 0 2).val = pairV 0 2 by decide]
          exact g02)
      (by rw [show Fin.removeNth (slotCommonFace 1 0) (iv2R1 1 3).val = pairV 0 2 by decide]
          exact g02)
      y (by rw [show (1 : Fin 4).succAbove 1 = 2 by decide,
        show (1 : Fin 4).succAbove 2 = 3 by decide]; exact hy) c
  · intro y hy c
    have e1 : slotCommonFace 0 1 = 3 := by decide
    have e2 : slotCommonFace 0 2 = 4 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 0 (hcross _ _) 1 2 0
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e1, e2]; exact hid3 σ)
      (iv2R1 1 3) (by decide) (by decide)
      (by rw [show Fin.removeNth (0 : Fin 4).castSucc (iv2R1 1 3).val = pairV 0 2 by decide]
          exact g02)
      (iv2R1 1 2) (iv2R1 0 3) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 0 1) (iv2R1 1 2).val = pairV 1 2 by decide]
          exact g12)
      (by rw [show Fin.removeNth (slotCommonFace 0 0) (iv2R1 0 3).val = pairV 0 2 by decide]
          exact g02)
      y (by rw [show (0 : Fin 4).succAbove 1 = 2 by decide,
        show (0 : Fin 4).succAbove 2 = 3 by decide]; exact hy) c

/-! ### The pair `(0, 2)` at one layered zero -/

/-- **Pair `(0,2)`, pointwise.** At a layered zero of the top pair with `DA bot ≠ 0`, with the slot
Wronskian of slot `0` nonzero at the diagonal point `φ = −DB bot / DA bot`, and with
`G = layeredGradG` nonzero at the two weight-2 vertices `{1,2}`, `{2,3}`: the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `1`, and on the plane `u₀ = u₁` it depends on
neither slot `2` nor slot `3`. -/
theorem slots_zeroTwo_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) 0 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) 0 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 0 1) (topA P x₁ x₂ x₃) ≠ 0)
    (g12 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0)
    (g23 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
  have hid0 := faceIdent_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 0 (hcross _ _) hα rfl hW
  have hc0 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
  have hc1 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
  simp only [hc0, hc1] at hid0
  refine ⟨topSlotPropAt_one_of_weight2 hMA x₀ x₁ x₂ x₃ hA0 hB0 (hcross _ _) hα
      ⟨pairV 1 2, by decide, by decide, g12⟩ ⟨pairV 2 3, by decide, by decide, g23⟩, ?_, ?_⟩
  · intro y hy c
    have e0 : slotCommonFace 2 0 = 0 := by decide
    have e1 : slotCommonFace 2 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 2 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 1 3) (by decide) (by decide)
      (by rw [show Fin.removeNth (2 : Fin 4).castSucc (iv2R1 1 3).val = pairV 1 2 by decide]
          exact g12)
      (iv2R1 3 4) (iv2R1 1 2) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 2 0) (iv2R1 3 4).val = pairV 2 3 by decide]
          exact g23)
      (by rw [show Fin.removeNth (slotCommonFace 2 2) (iv2R1 1 2).val = pairV 1 2 by decide]
          exact g12)
      y (by rw [show (2 : Fin 4).succAbove 0 = 0 by decide,
        show (2 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c
  · intro y hy c
    have e0 : slotCommonFace 3 0 = 0 := by decide
    have e1 : slotCommonFace 3 1 = 1 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 3 (hcross _ _) 0 1 2
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e0, e1]; exact hid0 σ)
      (iv2R1 2 4) (by decide) (by decide)
      (by rw [show Fin.removeNth (3 : Fin 4).castSucc (iv2R1 2 4).val = pairV 2 3 by decide]
          exact g23)
      (iv2R1 2 3) (iv2R1 1 3) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 3 0) (iv2R1 2 3).val = pairV 1 2 by decide]
          exact g12)
      (by rw [show Fin.removeNth (slotCommonFace 3 2) (iv2R1 1 3).val = pairV 1 2 by decide]
          exact g12)
      y (by rw [show (3 : Fin 4).succAbove 0 = 0 by decide,
        show (3 : Fin 4).succAbove 1 = 1 by decide]; exact hy) c

/-! ### The pair `(3, 1)` at one layered zero -/

/-- **Pair `(3,1)`, pointwise.** At a layered zero of the top pair with `DA bot ≠ 0`, with the slot
Wronskian of slot `3` nonzero at the diagonal point `φ = −DB bot / DA bot`, and with
`G = layeredGradG` nonzero at the two weight-2 vertices `{0,1}`, `{1,2}`: the top solve on the
profile `(x₁, x₂, x₃)` does not depend on slot `2`, and on the plane `u₂ = u₃` it depends on
neither slot `0` nor slot `1`. -/
theorem slots_threeOne_of_layeredZero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) 3 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 3 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) 3 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) 3 1) (topA P x₁ x₂ x₃) ≠ 0)
    (g01 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) ≠ 0)
    (g12 : layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ 2 ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 1 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 1 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 0 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 0 c) (topA P x₁ x₂ x₃)) := by
  have hid3 := faceIdent_of_layeredZero hMA x₀ x₁ x₂ x₃ hA0 hB0 3 (hcross _ _) hα rfl hW
  have hc0 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
  have hc1 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
  simp only [hc0, hc1] at hid3
  refine ⟨topSlotPropAt_two_of_weight2 hMA x₀ x₁ x₂ x₃ hA0 hB0 (hcross _ _) hα
      ⟨pairV 1 2, by decide, by decide, g12⟩ ⟨pairV 0 1, by decide, by decide, g01⟩, ?_, ?_⟩
  · intro y hy c
    have e1 : slotCommonFace 1 1 = 3 := by decide
    have e2 : slotCommonFace 1 2 = 4 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 1 (hcross _ _) 1 2 0
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e1, e2]; exact hid3 σ)
      (iv2R1 0 2) (by decide) (by decide)
      (by rw [show Fin.removeNth (1 : Fin 4).castSucc (iv2R1 0 2).val = pairV 0 1 by decide]
          exact g01)
      (iv2R1 0 1) (iv2R1 1 2) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 1 1) (iv2R1 0 1).val = pairV 0 1 by decide]
          exact g01)
      (by rw [show Fin.removeNth (slotCommonFace 1 0) (iv2R1 1 2).val = pairV 0 1 by decide]
          exact g01)
      y (by rw [show (1 : Fin 4).succAbove 1 = 2 by decide,
        show (1 : Fin 4).succAbove 2 = 3 by decide]; exact hy) c
  · intro y hy c
    have e1 : slotCommonFace 0 1 = 3 := by decide
    have e2 : slotCommonFace 0 2 = 4 := by decide
    refine slotRestricted_of_witness hMA x₀ x₁ x₂ x₃ hA0 hB0 0 (hcross _ _) 1 2 0
      (by decide) (by decide) (by decide) hα (fun σ ↦ by rw [e1, e2]; exact hid3 σ)
      (iv2R1 1 2) (by decide) (by decide)
      (by rw [show Fin.removeNth (0 : Fin 4).castSucc (iv2R1 1 2).val = pairV 0 1 by decide]
          exact g01)
      (iv2R1 1 2) (iv2R1 0 1) (by decide) (by decide) (by decide)
      (by rw [show Fin.removeNth (slotCommonFace 0 1) (iv2R1 1 2).val = pairV 1 2 by decide]
          exact g12)
      (by rw [show Fin.removeNth (slotCommonFace 0 0) (iv2R1 0 1).val = pairV 0 1 by decide]
          exact g01)
      y (by rw [show (0 : Fin 4).succAbove 1 = 2 by decide,
        show (0 : Fin 4).succAbove 2 = 3 by decide]; exact hy) c

/-! ### Density over the generic pole family and over the triples -/

/-- The cross expression `topB(y) · topA(w) − topB(w) · topA(y)` of the top pair at the triple
`(p 0, p 1, p 2)`, as a polynomial in `p` (it does not involve `p 3`). -/
def crossPolyR1 (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  let s (v : Fin 4 → K) : Fin 3 ⊕ Fin 4 → MvPolynomial (Fin 4) K :=
    Sum.elim (fun j : Fin 3 ↦ X j.castSucc) (fun m ↦ C (v m))
  aeval (s y) (topBPoly P) * aeval (s w) (topAPoly P) -
    aeval (s w) (topBPoly P) * aeval (s y) (topAPoly P)

theorem eval_crossPolyR1 (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) (p : Fin 4 → K) :
    eval p (crossPolyR1 P y w) =
      eval y (topB P (p 0) (p 1) (p 2)) * eval w (topA P (p 0) (p 1) (p 2)) -
      eval w (topB P (p 0) (p 1) (p 2)) * eval y (topA P (p 0) (p 1) (p 2)) := by
  have hs (v : Fin 4 → K) (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) :
      eval p (aeval (Sum.elim (fun j : Fin 3 ↦ (X j.castSucc : MvPolynomial (Fin 4) K))
        (fun m ↦ C (v m))) R) = eval (Sum.elim ![p 0, p 1, p 2] v) R := by
    rw [eval_aeval_eq]
    refine congrArg (fun f ↦ eval f R) (funext fun i ↦ ?_)
    cases i with
    | inl j => fin_cases j <;> simp
    | inr m => simp
  simp only [crossPolyR1, map_sub, map_mul, hs, eval_topAPoly, eval_topBPoly]
  rfl

/-- **Density of one cross identity over the generic pole family.** If the cross identity
between `y` and `w` holds at the triple `(x₁, x₂, x₃)` of every generic pole point
`(x₀, x₁, x₂, x₃)` at which `M ≠ 0`, and `M` is nonzero at one generic pole point, it holds at
every triple. -/
theorem cross_all_of_genericPole [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (M : MvPolynomial (Fin 4) K) (y w : Fin 4 → K)
    (hM : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
        eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃))
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂)
    (hne : eval ![x₀, x₁, x₂, x₃] M ≠ 0) (p q r : K) :
    eval y (topB P p q r) * eval w (topA P p q r) =
      eval w (topB P p q r) * eval y (topA P p q r) := by
  obtain ⟨G, hG, hc⟩ := exists_genericPole_chart M hgen hne
  have hT : crossPolyR1 P y w = 0 := by
    have hGT : G * crossPolyR1 P y w = 0 := by
      refine MvPolynomial.funext fun a ↦ ?_
      rw [map_mul, map_zero]
      by_cases ha : eval a G = 0
      · rw [ha, zero_mul]
      · obtain ⟨hα, hMa⟩ := hc a ha
        rw [eval_crossPolyR1, sub_eq_zero.mpr
          (hM _ _ _ _ (genericPoleTriple_genericPoleX0 P a hα) hMa), mul_zero]
    exact (mul_eq_zero.mp hGT).resolve_left hG
  have hev := congrArg (MvPolynomial.eval ![p, q, r, 0]) hT
  rw [eval_crossPolyR1, map_zero] at hev
  exact sub_eq_zero.mp hev

/-- `allDegA P` is not the zero polynomial when `allDegAlpha P ≠ 0`. -/
theorem allDegA_ne_zero_r1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegA P ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_eval_ne_zero_r1 hα
  intro h0
  have hev := congrArg (MvPolynomial.eval
    ![-eval ![m 0, m 1, m 2] (allDegGamma P) / eval ![m 0, m 1, m 2] (allDegAlpha P) + 1,
      m 0, m 1, m 2]) h0
  have hm' : eval ![m 0, m 1, m 2] (allDegAlpha P) ≠ 0 := by
    have : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
    rw [this]; exact hm
  rw [eval_allDegA_r1, map_zero] at hev
  apply hm'
  field_simp at hev
  linear_combination hev

/-- **Density over the triples.** If, at every triple `(b, x₁, x₂)` at which the slope `topA` is
nonzero at some diagonal point, the cross identity between `u` and `u'` holds, it holds at every
triple (given `allDegAlpha P ≠ 0`). -/
theorem cross_all_of_diag [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (u u' : Fin 4 → K)
    (h : ∀ b x₁ x₂ φ : K, eval (fun _ ↦ φ) (topA P b x₁ x₂) ≠ 0 →
      eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
        eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂))
    (b x₁ x₂ : K) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  have hT : crossPolyR1 P u u' = 0 := by
    have hET : allDegA P * crossPolyR1 P u u' = 0 := by
      refine MvPolynomial.funext fun a ↦ ?_
      rw [map_mul, map_zero]
      have hav : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
      by_cases ha : eval a (allDegA P) = 0
      · rw [ha, zero_mul]
      · rw [eval_crossPolyR1, sub_eq_zero.mpr (h (a 0) (a 1) (a 2) (a 3) (by
          rw [(eval_diag_topA_topB_eq_allDeg hMA _ _ _ _).1, ← hav]; exact ha)), mul_zero]
    exact (mul_eq_zero.mp hET).resolve_left (allDegA_ne_zero_r1 hα)
  have hev := congrArg (MvPolynomial.eval ![b, x₁, x₂, 0]) hT
  rw [eval_crossPolyR1, map_zero] at hev
  exact sub_eq_zero.mp hev

/-! ### (G2) is not identically zero on the generic pole family -/

/-- The polynomial in `(x₀, x₁, x₂, x₃)` whose nonvanishing gives the hypotheses of
`slotW_ne_zero_of_genericPole` at slot `m`. -/
def g2PolyR1 (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 4) K :=
  clearedGradY P (lagW3 m) * clearedA1 P * clearedAlpha1 P * rename Fin.succ (allDegAlpha P)

private theorem midTriple_vec_r1 (x : Fin 4 → K) : midTriple x = ![x 1, x 2, x 3] := rfl

/-- What `g2PolyR1 P m ≠ 0` at `x` gives. -/
theorem g2PolyR1_facts {P : MvPolynomial (Vertex 4) K} {m : Fin 4} {x : Fin 4 → K}
    (h : eval x (g2PolyR1 P m) ≠ 0) :
    eval (midTriple x) (allDegAlpha P) ≠ 0 ∧
      eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 ∧
      eval (shift4Val P x) (allDegA P) ≠ 0 ∧
      eval (splitProfY P x) (pderiv (lagW3 m) P) ≠ 0 := by
  simp only [g2PolyR1, map_mul] at h
  have h4 := right_ne_zero_of_mul h
  rw [eval_rename] at h4
  have hα0 : eval (midTriple x) (allDegAlpha P) ≠ 0 := by
    have : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
    rw [← this]; exact h4
  have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  rw [eval_clearedAlpha1 P x hα0] at h3
  have hα1 := right_ne_zero_of_mul h3
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [eval_clearedA1 P x hα0] at h2
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [eval_clearedGradY P _ x hα0 hα1] at h1
  exact ⟨hα0, hα1, right_ne_zero_of_mul h2, right_ne_zero_of_mul h1⟩

/-- `g2PolyR1 P m` is nonzero at some generic pole point. -/
theorem g2PolyR1_not_forall [Infinite K] {P : MvPolynomial (Vertex 4) K} {m : Fin 4}
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 m) ≠ 0) :
    ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      eval ![x₀, x₁, x₂, x₃] (g2PolyR1 P m) = 0 := by
  intro hall
  have hregs := hreg
  simp only [splitRegPoly] at hregs
  have hne : g2PolyR1 P m ≠ 0 := by
    unfold g2PolyR1
    have h1 : rename Fin.succ (allDegAlpha P) * clearedAlpha1 P ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hregs)
    have h2 : clearedA1 P ≠ 0 := right_ne_zero_of_mul hregs
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN h2) (right_ne_zero_of_mul h1))
      (left_ne_zero_of_mul h1)
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_r1 hne
  obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts hx
  set ψ : K := -eval (midTriple x) (allDegGamma P) / eval (midTriple x) (allDegAlpha P)
  set x' : Fin 4 → K := ![ψ, x 1, x 2, x 3]
  have hgen : GenericPoleTriple P ψ (x 1) (x 2) := by
    refine ⟨x 3, hα0, ?_⟩
    show ψ * eval (midTriple x) (allDegAlpha P) + eval (midTriple x) (allDegGamma P) = 0
    simp only [ψ]
    rw [div_mul_cancel₀ _ hα0]
    ring
  have hmid : midTriple x' = midTriple x := rfl
  have hsh : shift4Val P x' = shift4Val P x := rfl
  have hY : splitProfY P x' = splitProfY P x := by
    rw [splitProfY_eq_weightFin5, splitProfY_eq_weightFin5]
    rfl
  have hval : eval x' (g2PolyR1 P m) ≠ 0 := by
    have hα0' : eval (midTriple x') (allDegAlpha P) ≠ 0 := by rw [hmid]; exact hα0
    have hα1' : eval (midTriple (shift4Val P x')) (allDegAlpha P) ≠ 0 := by rw [hsh]; exact hα1
    simp only [g2PolyR1, map_mul, eval_rename, eval_clearedAlpha1 P x' hα0',
      eval_clearedA1 P x' hα0', eval_clearedGradY P _ x' hα0' hα1']
    have : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
    rw [this, hmid, hsh, hY]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ hα0) (pow_ne_zero _ hα1)) hq) (mul_ne_zero (pow_ne_zero _ hα0) hA1))
      (mul_ne_zero (pow_ne_zero _ hα0) hα1)) hα0
  exact hval (hall ψ (x 1) (x 2) (x 3) hgen)

/-! ### The Π-facet at the pair `(0, 1)` in the first-order case -/

omit [Field K] in
private theorem upd_vec_r1 (a b c d e : K) :
    update (![a, b, c, d] : Fin 4 → K) 0 e = ![e, b, c, d] ∧
      update (![a, b, c, d] : Fin 4 → K) 1 e = ![a, e, c, d] ∧
      update (![a, b, c, d] : Fin 4 → K) 2 e = ![a, b, e, d] ∧
      update (![a, b, c, d] : Fin 4 → K) 3 e = ![a, b, c, e] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp [Function.update])

omit [Field K] in
private theorem const_vec_r1 (φ : K) : (![φ, φ, φ, φ] : Fin 4 → K) = fun _ ↦ φ := by
  funext i; fin_cases i <;> rfl

private theorem not_forall_G_r1 {P : MvPolynomial (Vertex 4) K} (v : Vertex 4)
    (h : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → layeredGradG P x₀ x₁ x₂ x₃ v = 0) :
    ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      eval ![x₀, x₁, x₂, x₃] (layeredGradGPoly P v) = 0 := fun h0 ↦
  h fun x₀ x₁ x₂ x₃ hg ↦ by rw [← eval_layeredGradGPoly]; exact h0 _ _ _ _ hg

/-- **Π-facet at the pair `(0, 1)`, first-order case (Theorem 15.5 of the dossier, via §15.10).**
Let `P` be multiaffine with vanishing cross polynomials, `allDegAlpha P ≠ 0`, `Δ = 0`,
`W₀(REV P) = 0`, `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 0) ≠ 0`. If
`G = layeredGradG P` is not identically zero on the generic pole family at the weight-2 vertices
`{1,2}` and `{1,3}`, then the top solve on every profile "bottom `b`, weight 1 `x₁`, weight 2 `x₂`,
weight 3 `u`" depends only on `u 0`. -/
theorem piFacet_zeroOne_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 0) ≠ 0)
    (h12 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) = 0)
    (h13 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = 0)
    (b x₁ x₂ : K) (u u' : Fin 4 → K) (h0 : u 0 = u' 0) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  set M : MvPolynomial (Fin 4) K :=
    g2PolyR1 P 0 * layeredGradGPoly P (pairV 1 2) * layeredGradGPoly P (pairV 1 3) with hMdef
  have hM := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _ (g2PolyR1_not_forall hreg hN)
      (not_forall_G_r1 _ h12)) (not_forall_G_r1 _ h13)
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  rw [← hMdef] at hMz
  have hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul, eval_layeredGradGPoly] at hMx
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts (left_ne_zero_of_mul (left_ne_zero_of_mul hMx))
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hW0R hg 0 hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact slots_zeroOne_of_layeredZero hMA hcross x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃) hDA hW
      (right_ne_zero_of_mul (left_ne_zero_of_mul hMx)) (right_ne_zero_of_mul hMx)
  have S1 : ∀ p q r : K, TopSlotPropAt P p q r 1 :=
    topSlotPropAt_all_of_genericPole 1 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S2 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 2 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c) hgz hMz p q r
  have S3 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 3 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c) hgz hMz p q r
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_slots (A := topA P b x₁ x₂) (B := topB P b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 1) (isMultiAffine_topB hMA _ _ _ 1) (φ := φ)
    (by rw [const_vec_r1]; exact hA)
    (fun τ c a b' ↦ by
      have h := S1 b x₁ x₂ ![τ, τ, a, b'] c
      rw [(upd_vec_r1 τ τ a b' c).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S3 ![τ, τ, a, φ] rfl b' b x₁ x₂
      rw [(upd_vec_r1 τ τ a φ b').2.2.2] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a ↦ by
      have h := S2 ![τ, τ, φ, φ] rfl a b x₁ x₂
      rw [(upd_vec_r1 τ τ φ φ a).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h0
  unfold crossΞ at key
  exact sub_eq_zero.mp key

/-- **Π-facet at the pair `(0, 3)`, first-order case (Theorem 15.5 of the dossier, via §15.10).**
Let `P` be multiaffine with vanishing cross polynomials, `allDegAlpha P ≠ 0`, `Δ = 0`,
`W₀(REV P) = 0`, `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 0) ≠ 0`. If
`G = layeredGradG P` is not identically zero on the generic pole family at the weight-2 vertices
`{1,3}` and `{2,3}`, then the top solve on every profile "bottom `b`, weight 1 `x₁`, weight 2 `x₂`,
weight 3 `u`" depends only on `u 0`. -/
theorem piFacet_zeroThree_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 0) ≠ 0)
    (h13 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = 0)
    (h23 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0)
    (b x₁ x₂ : K) (u u' : Fin 4 → K) (h0 : u 0 = u' 0) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  set M : MvPolynomial (Fin 4) K :=
    g2PolyR1 P 0 * layeredGradGPoly P (pairV 1 3) * layeredGradGPoly P (pairV 2 3) with hMdef
  have hM := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _ (g2PolyR1_not_forall hreg hN)
      (not_forall_G_r1 _ h13)) (not_forall_G_r1 _ h23)
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  rw [← hMdef] at hMz
  have hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul, eval_layeredGradGPoly] at hMx
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts (left_ne_zero_of_mul (left_ne_zero_of_mul hMx))
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hW0R hg 0 hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact slots_zeroThree_of_layeredZero hMA hcross x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃) hDA hW
      (right_ne_zero_of_mul (left_ne_zero_of_mul hMx)) (right_ne_zero_of_mul hMx)
  have S1 : ∀ p q r : K, TopSlotPropAt P p q r 1 :=
    topSlotPropAt_all_of_genericPole 1 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S2 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 2 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c) hgz hMz p q r
  have S3 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 3 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c) hgz hMz p q r
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_slots (A := topA P b x₁ x₂) (B := topB P b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 1) (isMultiAffine_topB hMA _ _ _ 1) (φ := φ)
    (by rw [const_vec_r1]; exact hA)
    (fun τ c a b' ↦ by
      have h := S1 b x₁ x₂ ![τ, τ, a, b'] c
      rw [(upd_vec_r1 τ τ a b' c).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S3 ![τ, τ, a, φ] rfl b' b x₁ x₂
      rw [(upd_vec_r1 τ τ a φ b').2.2.2] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a ↦ by
      have h := S2 ![τ, τ, φ, φ] rfl a b x₁ x₂
      rw [(upd_vec_r1 τ τ φ φ a).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h0
  unfold crossΞ at key
  exact sub_eq_zero.mp key


/-- **Π-facet at the pair `(3, 2)`, first-order case (Theorem 15.5 of the dossier, via §15.10;
the mirror of the pair `(0, 1)`).** As `piFacet_zeroOne_of_weight2`, with `clearedGradY P (lagW3 3)
≠ 0` and the weight-2 vertices `{0,2}`, `{1,2}`: the top solve depends only on `u 3`. -/
theorem piFacet_threeTwo_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 3) ≠ 0)
    (h02 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) = 0)
    (h12 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) = 0)
    (b x₁ x₂ : K) (u u' : Fin 4 → K) (h3 : u 3 = u' 3) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  set M : MvPolynomial (Fin 4) K :=
    g2PolyR1 P 3 * layeredGradGPoly P (pairV 0 2) * layeredGradGPoly P (pairV 1 2) with hMdef
  have hM := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _ (g2PolyR1_not_forall hreg hN)
      (not_forall_G_r1 _ h02)) (not_forall_G_r1 _ h12)
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  rw [← hMdef] at hMz
  have hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ 2 ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 1 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 1 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 0 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 0 c) (topA P x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul, eval_layeredGradGPoly] at hMx
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts (left_ne_zero_of_mul (left_ne_zero_of_mul hMx))
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hW0R hg 3 hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact slots_threeTwo_of_layeredZero hMA hcross x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃) hDA hW
      (right_ne_zero_of_mul (left_ne_zero_of_mul hMx)) (right_ne_zero_of_mul hMx)
  have S2 : ∀ p q r : K, TopSlotPropAt P p q r 2 :=
    topSlotPropAt_all_of_genericPole 2 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S1 (y : Fin 4 → K) (hy : y 2 = y 3) (c p q r : K) :=
    cross_all_of_genericPole M (update y 1 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c) hgz hMz p q r
  have S0 (y : Fin 4 → K) (hy : y 2 = y 3) (c p q r : K) :=
    cross_all_of_genericPole M (update y 0 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c) hgz hMz p q r
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_poleLimits_rev (A := topA P b x₁ x₂) (B := topB P b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 2) (isMultiAffine_topB hMA _ _ _ 2) (φ := φ)
    (by rw [const_vec_r1]; exact hA)
    (fun τ a ↦ by
      have h := S1 ![φ, a, τ, τ] rfl φ b x₁ x₂
      rw [(upd_vec_r1 φ a τ τ φ).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S0 ![b', a, τ, τ] rfl φ b x₁ x₂
      rw [(upd_vec_r1 b' a τ τ φ).1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S2 b x₁ x₂ ![b', a, τ, τ] φ
      rw [(upd_vec_r1 b' a τ τ φ).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h3
  unfold crossΞ at key
  exact sub_eq_zero.mp key

/-- **Π-facet at the pair `(0, 2)`, first-order case (Theorem 15.5 of the dossier, via §15.10).**
Let `P` be multiaffine with vanishing cross polynomials, `allDegAlpha P ≠ 0`, `Δ = 0`,
`W₀(REV P) = 0`, `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 0) ≠ 0`. If
`G = layeredGradG P` is not identically zero on the generic pole family at the weight-2 vertices
`{1,2}` and `{2,3}`, then the top solve on every profile "bottom `b`, weight 1 `x₁`, weight 2 `x₂`,
weight 3 `u`" depends only on `u 0`. -/
theorem piFacet_zeroTwo_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 0) ≠ 0)
    (h12 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) = 0)
    (h23 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0)
    (b x₁ x₂ : K) (u u' : Fin 4 → K) (h0 : u 0 = u' 0) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  set M : MvPolynomial (Fin 4) K :=
    g2PolyR1 P 0 * layeredGradGPoly P (pairV 1 2) * layeredGradGPoly P (pairV 2 3) with hMdef
  have hM := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _ (g2PolyR1_not_forall hreg hN)
      (not_forall_G_r1 _ h12)) (not_forall_G_r1 _ h23)
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  rw [← hMdef] at hMz
  have hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ 1 ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 2 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 2 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 0 = y 1 → ∀ c : K,
        eval (update y 3 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 3 c) (topA P x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul, eval_layeredGradGPoly] at hMx
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts (left_ne_zero_of_mul (left_ne_zero_of_mul hMx))
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hW0R hg 0 hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact slots_zeroTwo_of_layeredZero hMA hcross x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃) hDA hW
      (right_ne_zero_of_mul (left_ne_zero_of_mul hMx)) (right_ne_zero_of_mul hMx)
  have S1 : ∀ p q r : K, TopSlotPropAt P p q r 1 :=
    topSlotPropAt_all_of_genericPole 1 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S2 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 2 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c) hgz hMz p q r
  have S3 (y : Fin 4 → K) (hy : y 0 = y 1) (c p q r : K) :=
    cross_all_of_genericPole M (update y 3 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c) hgz hMz p q r
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_slots (A := topA P b x₁ x₂) (B := topB P b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 1) (isMultiAffine_topB hMA _ _ _ 1) (φ := φ)
    (by rw [const_vec_r1]; exact hA)
    (fun τ c a b' ↦ by
      have h := S1 b x₁ x₂ ![τ, τ, a, b'] c
      rw [(upd_vec_r1 τ τ a b' c).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S3 ![τ, τ, a, φ] rfl b' b x₁ x₂
      rw [(upd_vec_r1 τ τ a φ b').2.2.2] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a ↦ by
      have h := S2 ![τ, τ, φ, φ] rfl a b x₁ x₂
      rw [(upd_vec_r1 τ τ φ φ a).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h0
  unfold crossΞ at key
  exact sub_eq_zero.mp key


/-- **Π-facet at the pair `(3, 1)`, first-order case (Theorem 15.5 of the dossier, via §15.10;
the mirror of the pair `(0, 1)`).** As `piFacet_zeroOne_of_weight2`, with `clearedGradY P (lagW3 3)
≠ 0` and the weight-2 vertices `{0,1}`, `{1,2}`: the top solve depends only on `u 3`. -/
theorem piFacet_threeOne_of_weight2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 3) ≠ 0)
    (h01 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0)
    (h12 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) = 0)
    (b x₁ x₂ : K) (u u' : Fin 4 → K) (h3 : u 3 = u' 3) :
    eval u (topB P b x₁ x₂) * eval u' (topA P b x₁ x₂) =
      eval u' (topB P b x₁ x₂) * eval u (topA P b x₁ x₂) := by
  set M : MvPolynomial (Fin 4) K :=
    g2PolyR1 P 3 * layeredGradGPoly P (pairV 0 1) * layeredGradGPoly P (pairV 1 2) with hMdef
  have hM := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _ (g2PolyR1_not_forall hreg hN)
      (not_forall_G_r1 _ h01)) (not_forall_G_r1 _ h12)
  push Not at hM
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hM
  rw [← hMdef] at hMz
  have hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ 2 ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 1 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 1 c) (topA P x₁ x₂ x₃)) ∧
      (∀ y : Fin 4 → K, y 2 = y 3 → ∀ c : K,
        eval (update y 0 c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
          eval y (topB P x₁ x₂ x₃) * eval (update y 0 c) (topA P x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul, eval_layeredGradGPoly] at hMx
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts (left_ne_zero_of_mul (left_ne_zero_of_mul hMx))
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hW0R hg 3 hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
    exact slots_threeOne_of_layeredZero hMA hcross x₀ x₁ x₂ x₃
      (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃) hDA hW
      (right_ne_zero_of_mul (left_ne_zero_of_mul hMx)) (right_ne_zero_of_mul hMx)
  have S2 : ∀ p q r : K, TopSlotPropAt P p q r 2 :=
    topSlotPropAt_all_of_genericPole 2 M (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).1)
      hgz hMz
  have S1 (y : Fin 4 → K) (hy : y 2 = y 3) (c p q r : K) :=
    cross_all_of_genericPole M (update y 1 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.1 y hy c) hgz hMz p q r
  have S0 (y : Fin 4 → K) (hy : y 2 = y 3) (c p q r : K) :=
    cross_all_of_genericPole M (update y 0 c) y
      (fun x₀ x₁ x₂ x₃ hg hMx ↦ (hpt x₀ x₁ x₂ x₃ hg hMx).2.2 y hy c) hgz hMz p q r
  refine cross_all_of_diag hMA hα u u' (fun b x₁ x₂ φ hA ↦ ?_) b x₁ x₂
  have key := crossΞ_zero_of_poleLimits_rev (A := topA P b x₁ x₂) (B := topB P b x₁ x₂)
    (isMultiAffine_topA hMA _ _ _ 2) (isMultiAffine_topB hMA _ _ _ 2) (φ := φ)
    (by rw [const_vec_r1]; exact hA)
    (fun τ a ↦ by
      have h := S1 ![φ, a, τ, τ] rfl φ b x₁ x₂
      rw [(upd_vec_r1 φ a τ τ φ).2.1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S0 ![b', a, τ, τ] rfl φ b x₁ x₂
      rw [(upd_vec_r1 b' a τ τ φ).1] at h
      unfold crossΞ; rw [h, sub_self])
    (fun τ a b' ↦ by
      have h := S2 b x₁ x₂ ![b', a, τ, τ] φ
      rw [(upd_vec_r1 b' a τ τ φ).2.2.1] at h
      unfold crossΞ; rw [h, sub_self])
    u u' h3
  unfold crossΞ at key
  exact sub_eq_zero.mp key

end R1Slot

end IntegrableSystems.BHCC.GlobalO1Branch2W2
