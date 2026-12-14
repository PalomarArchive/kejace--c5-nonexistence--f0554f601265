module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthGlobal

/-!
# World II: the general slot lemma at a layered zero (lane L7i)

At a layered zero `W` of the top pair, the limit values of the lower solves along `W + ε σ` are
`z j(σ) = −Const j(σ) / Slope j(σ)`, ratios of linear forms in the 26 initial data `σ`.

`topSlotPropAt_of_layeredZero_of_slotWitness`: if no slope form is identically zero, the limit
values of the two upper faces `m.castSucc`, `m.succ` differ as rational functions, and the three
common limit values `z (slotCommonFace m r)` have a nonzero Jacobian minor at some point, then the
top solve on the profile `(x₁, x₂, x₃)` does not depend on its `m`-th weight-3 value.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section SlotWitness

variable {K : Type*} [Field K]

/-! ### The slot Wronskian (copied from the pole-line module) -/

private def slotSub_fs (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  aeval (fun k : Fin 4 ↦ if k = m then C c else X k) F

private theorem eval_slotSub_fs (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) : eval y (slotSub_fs m c F) = eval (update y m c) F := by
  rw [slotSub_fs, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f F) (funext fun k ↦ ?_)
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk]

private def slotWronskian_fs (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  slotSub_fs m 1 B * slotSub_fs m 0 A - slotSub_fs m 0 B * slotSub_fs m 1 A

private theorem slot_cross_fs {m : Fin 4} {A B : MvPolynomial (Fin 4) K} (hA : A.degreeOf m ≤ 1)
    (hB : B.degreeOf m ≤ 1) (y : Fin 4 → K) (c c' : K) :
    eval (update y m c) B * eval (update y m c') A -
        eval (update y m c') B * eval (update y m c) A =
      (c - c') * eval y (slotWronskian_fs m A B) := by
  have a1 := eval_update_of_degreeOf_le_one hA y c
  have a2 := eval_update_of_degreeOf_le_one hA y c'
  have a3 := eval_update_of_degreeOf_le_one hA y 1
  have b1 := eval_update_of_degreeOf_le_one hB y c
  have b2 := eval_update_of_degreeOf_le_one hB y c'
  have b3 := eval_update_of_degreeOf_le_one hB y 1
  simp only [slotWronskian_fs, map_sub, map_mul, eval_slotSub_fs]
  generalize eval (update y m c) A = Ac at a1 ⊢
  generalize eval (update y m c') A = Ac' at a2 ⊢
  generalize eval (update y m 1) A = A1 at a3 ⊢
  generalize eval (update y m c) B = Bc at b1 ⊢
  generalize eval (update y m c') B = Bc' at b2 ⊢
  generalize eval (update y m 1) B = B1 at b3 ⊢
  subst a1 a2 a3 b1 b2 b3
  ring

private theorem castSucc_succAbove_of_ne_fs : ∀ (m m' : Fin 4), m' ≠ m →
    m.castSucc.succAbove m' = m.succ.succAbove m' := by
  decide

/-- The slot Wronskian does not see slot `m`. -/
private theorem eval_update_slotWronskian_fs (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) (c : K) :
    eval (update y m c) (slotWronskian_fs m A B) = eval y (slotWronskian_fs m A B) := by
  simp only [slotWronskian_fs, map_sub, map_mul, eval_slotSub_fs, update_idem]

/-- The slot Wronskian as a polynomial in the three other slots. -/
private def slotWronskian3_fs (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 3) K :=
  aeval (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X) (slotWronskian_fs m A B)

private theorem eval_slotWronskian3_fs (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) :
    eval (fun r ↦ y (m.succAbove r)) (slotWronskian3_fs m A B) =
      eval y (slotWronskian_fs m A B) := by
  rw [slotWronskian3_fs, eval_aeval_eq]
  have h : (fun k ↦ eval (fun r ↦ y (m.succAbove r))
      (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X k)) =
      Fin.insertNth m 0 (fun r ↦ y (m.succAbove r)) := by
    funext k
    refine Fin.succAboveCases m ?_ (fun r ↦ ?_) k
    · simp
    · simp
  rw [h, ← eval_update_slotWronskian_fs m A B _ (y m), Fin.update_insertNth]
  exact congrArg (fun f ↦ eval f (slotWronskian_fs m A B)) (Fin.insertNth_self_removeNth m y)

/-! ### Linear forms in the initial data -/

/-- The linear form `σ ↦ ∑ v, lower4 σ j v * D v` as a polynomial in the initial data. -/
private def faceForm_fs (D : Vertex 4 → K) (j : Fin 5) : MvPolynomial (InitialVertex 4) K :=
  ∑ v, (if h : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4 then X ⟨_, h⟩ else 0) *
    C (D v)

private theorem eval_faceForm_fs (D : Vertex 4 → K) (j : Fin 5) (σ : InitialData 4 K) :
    eval σ (faceForm_fs D j) = ∑ v, lower4 σ j v * D v := by
  simp only [faceForm_fs, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [lower4, ext0]
  split_ifs <;> simp

private theorem eval_pderiv_faceForm_fs (D : Vertex 4 → K) (j : Fin 5) (w : InitialVertex 4)
    (σ : InitialData 4 K) :
    eval σ (pderiv w (faceForm_fs D j)) = ∑ v, lower4 (Pi.single w 1) j v * D v := by
  simp only [faceForm_fs, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [lower4, ext0]
  split_ifs with h
  · rw [pderiv_X]
    by_cases hw : w = ⟨_, h⟩
    · subst hw; simp [mul_comm]
    · simp [Ne.symm hw]
  · simp

/-! ### Vanishing from algebraic independence -/

/-- A polynomial that vanishes at the values of algebraically independent ratios `−pb i / pa i`
on a nonempty principal open set is zero. -/
private theorem eq_zero_of_algIndep_fs [Infinite K] {τ : Type*} {n : ℕ}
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

/-! ### The slot lemma -/

/-- The three lower faces other than `m.castSucc` and `m.succ`, in increasing order. Upper faces
`m.castSucc` and `m.succ` see their limit values in the same weight-3 slots `m.succAbove r`. -/
def slotCommonFace (m : Fin 4) (r : Fin 3) : Fin 5 := m.succ.succAbove (m.succAbove r)

/-- First-order slope of lower face `j` along the direction `σ` at the layered point. -/
def layeredSlopeForm (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (σ : InitialData 4 K)
    (j : Fin 5) : K := ∑ v, lower4 σ j v * layeredGradA P x₀ x₁ x₂ x₃ v

/-- First-order constant term of lower face `j` along the direction `σ` at the layered point. -/
def layeredConstForm (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (σ : InitialData 4 K)
    (j : Fin 5) : K := ∑ v, lower4 σ j v * layeredGradB P x₀ x₁ x₂ x₃ v

/-- **General slot lemma.** At a layered zero of the top pair, let the limit values
`z j(σ) = −Const j(σ) / Slope j(σ)` of the lower solves along `W + ε σ` satisfy: no slope form is
identically zero, `z m.castSucc ≢ z m.succ`, and the three common values `z (slotCommonFace m r)`
have a nonzero Jacobian minor at some point. Then the top solve on the profile `(x₁, x₂, x₃)` does
not depend on its `m`-th weight-3 value. -/
theorem topSlotPropAt_of_layeredZero_of_slotWitness [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (m : Fin 4) (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0)
    (hslope : ∀ j : Fin 5, ∃ σ : InitialData 4 K, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j ≠ 0)
    (hdiff : ∃ σ : InitialData 4 K,
      layeredConstForm P x₀ x₁ x₂ x₃ σ m.castSucc * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.succ ≠
        layeredConstForm P x₀ x₁ x₂ x₃ σ m.succ * layeredSlopeForm P x₀ x₁ x₂ x₃ σ m.castSucc)
    (hjac : ∃ (σ : InitialData 4 K) (ι : Fin 3 → InitialVertex 4),
      (Matrix.of fun r c : Fin 3 ↦
        layeredSlopeForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r) *
            layeredConstForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1) (slotCommonFace m r) -
          layeredConstForm P x₀ x₁ x₂ x₃ σ (slotCommonFace m r) *
            layeredSlopeForm P x₀ x₁ x₂ x₃ (Pi.single (ι c) 1) (slotCommonFace m r)).det ≠ 0) :
    TopSlotPropAt P x₁ x₂ x₃ m := by
  classical
  set A := topA P x₁ x₂ x₃ with hA_def
  set B := topB P x₁ x₂ x₃ with hB_def
  have hAm : A.degreeOf m ≤ 1 := isMultiAffine_topA hMA x₁ x₂ x₃ m
  have hBm : B.degreeOf m ≤ 1 := isMultiAffine_topB hMA x₁ x₂ x₃ m
  let pa : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_fs (layeredGradA P x₀ x₁ x₂ x₃) j
  let pb : Fin 5 → MvPolynomial (InitialVertex 4) K :=
    fun j ↦ faceForm_fs (layeredGradB P x₀ x₁ x₂ x₃) j
  have hpa_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pa j) = layeredSlopeForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_fs _ j σ
  have hpb_ev (σ : InitialData 4 K) (j : Fin 5) :
      eval σ (pb j) = layeredConstForm P x₀ x₁ x₂ x₃ σ j := eval_faceForm_fs _ j σ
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
  -- algebraic independence of the three common limit values
  obtain ⟨σ₀, ι₀, hdet⟩ := hjac
  have hind := algIndep_neg_div_poly_of_jacobian (fun r ↦ pa (slotCommonFace m r))
    (fun r ↦ pb (slotCommonFace m r)) (fun r ↦ hpa _) σ₀ ι₀ (by
      convert hdet using 2
      ext r c
      simp only [Matrix.of_apply, map_sub, map_mul, hpa_ev, hpb_ev, pa, pb,
        eval_pderiv_faceForm_fs]
      rfl)
  -- the slot Wronskian vanishes
  have hΩ : slotWronskian3_fs m A B = 0 := by
    refine eq_zero_of_algIndep_fs (fun r ↦ hpa _) hind hg fun σ hσ ↦ ?_
    simp only [g, map_mul, map_prod] at hσ
    have hσa : ∀ j, eval σ (pa j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hσ) j (Finset.mem_univ j)
    have hσd : eval σ d ≠ 0 := right_ne_zero_of_mul hσ
    refine ⟨fun r ↦ hσa _, ?_⟩
    have hlim := layeredZero_firstOrder_pair_cross hMA x₀ x₁ x₂ x₃ hA0 hB0 m.castSucc m.succ
      hcross σ (fun j ↦ by
        have h := hσa j
        rw [hpa_ev] at h
        exact h)
    dsimp only at hlim
    set z : Fin 5 → K := fun j ↦ -eval σ (pb j) / eval σ (pa j) with hz_def
    have hz (j : Fin 5) :
        -(∑ v, lower4 σ j v * eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v P)) /
          (∑ v, lower4 σ j v *
            eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (pderiv top4V P))) = z j := by
      show _ = -eval σ (pb j) / eval σ (pa j)
      rw [hpa_ev, hpb_ev]
      rfl
    simp only [hz] at hlim
    let y : Fin 4 → K := fun m' ↦ z (m.succ.succAbove m')
    have hpt1 : (fun m' ↦ z (m.castSucc.succAbove m')) = update y m (z m.succ) := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'; rw [update_self, Fin.succAbove_castSucc_self]
      · rw [update_of_ne hm', castSucc_succAbove_of_ne_fs m m' hm']
    have hpt2 : (fun m' ↦ z (m.succ.succAbove m')) = update y m (z m.castSucc) := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'; rw [update_self, Fin.succAbove_succ_self]
      · rw [update_of_ne hm']
    rw [hpt1, hpt2] at hlim
    have hWr := slot_cross_fs hAm hBm y (z m.succ) (z m.castSucc)
    rw [sub_eq_zero.mpr hlim] at hWr
    have hne : z m.succ - z m.castSucc ≠ 0 := by
      have ha1 := hσa m.succ
      have ha2 := hσa m.castSucc
      have hdd : eval σ d = eval σ (pb m.castSucc) * eval σ (pa m.succ) -
          eval σ (pb m.succ) * eval σ (pa m.castSucc) := by
        simp only [d, map_sub, map_mul]
      have hzz : z m.succ - z m.castSucc =
          eval σ d / (eval σ (pa m.succ) * eval σ (pa m.castSucc)) := by
        rw [hdd, hz_def]
        field_simp
        ring
      rw [hzz]
      exact div_ne_zero hσd (mul_ne_zero ha1 ha2)
    have hω : eval y (slotWronskian_fs m A B) = 0 :=
      (mul_eq_zero.mp hWr.symm).resolve_left hne
    rw [← eval_slotWronskian3_fs] at hω
    exact hω
  intro y c
  have hWr := slot_cross_fs hAm hBm y c (y m)
  rw [← eval_slotWronskian3_fs, hΩ, map_zero, mul_zero, update_eq_self] at hWr
  exact sub_eq_zero.mp hWr

end SlotWitness

end IntegrableSystems.BHCC.GlobalO1Branch2W2
