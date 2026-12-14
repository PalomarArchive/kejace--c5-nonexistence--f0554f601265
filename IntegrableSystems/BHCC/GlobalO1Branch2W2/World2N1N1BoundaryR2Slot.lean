module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2LayerSum

/-!
# World II, stratum `(1,1)`: the slot principle for polynomial families of limit values
(lane N11H, step 4 infrastructure)

The restricted slot lemma `slotRestricted_of_layeredZero` of lane N11F with the limit values given
by an arbitrary polynomial family `z j(u) = −pb j(u) / pa j(u)` over a parameter space `u`
(for `r = 2` the parameters are second-order directions on a blow-up locus).

* `slotAbs_restricted`: if the cross identity of the upper faces `m.castSucc`, `m.succ` holds at
  `z(u)` for every `u` off a proper hypersurface, `z (slotCommonFace m r₁) ≡ z (slotCommonFace m r₂)`,
  `z m.castSucc ≢ z m.succ`, and the values at `slotCommonFace m r₁`, `slotCommonFace m r₃` have a
  nonzero Jacobian minor somewhere, then the top solve does not depend on slot `m` on the plane
  where the values at `m.succAbove r₁`, `m.succAbove r₂` agree.
* `slotAbs_full`: the same with the three common values algebraically independent (no plane).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Slot

variable {K : Type*} [Field K]

/-! ### The slot Wronskian (copied from the slot-witness module) -/

private def slotSub_s2 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  aeval (fun k : Fin 4 ↦ if k = m then C c else X k) F

private theorem eval_slotSub_s2 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) : eval y (slotSub_s2 m c F) = eval (update y m c) F := by
  rw [slotSub_s2, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f F) (funext fun k ↦ ?_)
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk]

private def slotWronskian_s2 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  slotSub_s2 m 1 B * slotSub_s2 m 0 A - slotSub_s2 m 0 B * slotSub_s2 m 1 A

private theorem eval_slotWronskian_s2 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (slotWronskian_s2 m A B) =
      eval (update y m 1) B * eval (update y m 0) A -
        eval (update y m 0) B * eval (update y m 1) A := by
  simp only [slotWronskian_s2, map_sub, map_mul, eval_slotSub_s2]

private theorem slot_cross_s2 {m : Fin 4} {A B : MvPolynomial (Fin 4) K} (hA : A.degreeOf m ≤ 1)
    (hB : B.degreeOf m ≤ 1) (y : Fin 4 → K) (c c' : K) :
    eval (update y m c) B * eval (update y m c') A -
        eval (update y m c') B * eval (update y m c) A =
      (c - c') * eval y (slotWronskian_s2 m A B) := by
  have a1 := eval_update_of_degreeOf_le_one hA y c
  have a2 := eval_update_of_degreeOf_le_one hA y c'
  have a3 := eval_update_of_degreeOf_le_one hA y 1
  have b1 := eval_update_of_degreeOf_le_one hB y c
  have b2 := eval_update_of_degreeOf_le_one hB y c'
  have b3 := eval_update_of_degreeOf_le_one hB y 1
  simp only [slotWronskian_s2, map_sub, map_mul, eval_slotSub_s2]
  generalize eval (update y m c) A = Ac at a1 ⊢
  generalize eval (update y m c') A = Ac' at a2 ⊢
  generalize eval (update y m 1) A = A1 at a3 ⊢
  generalize eval (update y m c) B = Bc at b1 ⊢
  generalize eval (update y m c') B = Bc' at b2 ⊢
  generalize eval (update y m 1) B = B1 at b3 ⊢
  subst a1 a2 a3 b1 b2 b3
  ring

private theorem castSucc_succAbove_of_ne_s2 : ∀ (m m' : Fin 4), m' ≠ m →
    m.castSucc.succAbove m' = m.succ.succAbove m' := by
  decide

private theorem eval_update_slotWronskian_s2 (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) (c : K) :
    eval (update y m c) (slotWronskian_s2 m A B) = eval y (slotWronskian_s2 m A B) := by
  simp only [slotWronskian_s2, map_sub, map_mul, eval_slotSub_s2, update_idem]

private def slotWronskian3_s2 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 3) K :=
  aeval (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X) (slotWronskian_s2 m A B)

private theorem eval_slotWronskian3_s2 (m : Fin 4) (A B : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) :
    eval (fun r ↦ y (m.succAbove r)) (slotWronskian3_s2 m A B) =
      eval y (slotWronskian_s2 m A B) := by
  rw [slotWronskian3_s2, eval_aeval_eq]
  have h : (fun k ↦ eval (fun r ↦ y (m.succAbove r))
      (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 3) K) m 0 X k)) =
      Fin.insertNth m 0 (fun r ↦ y (m.succAbove r)) := by
    funext k
    refine Fin.succAboveCases m ?_ (fun r ↦ ?_) k
    · simp
    · simp
  rw [h, ← eval_update_slotWronskian_s2 m A B _ (y m), Fin.update_insertNth]
  exact congrArg (fun f ↦ eval f (slotWronskian_s2 m A B)) (Fin.insertNth_self_removeNth m y)

/-! ### Clearing denominators and vanishing from algebraic independence -/

/-- A polynomial evaluated at the ratios `−pb i / pa i`, with the denominators cleared. -/
private theorem exists_cleared_s2 {τ : Type*} {n : ℕ} (pa pb : Fin n → MvPolynomial τ K)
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
private theorem eq_zero_of_algIndep_s2 [Infinite K] {τ : Type*} {n : ℕ}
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
private theorem exists_eval_ne_zero_s2 [Infinite K] {τ : Type*} {g : MvPolynomial τ K}
    (hg : g ≠ 0) : ∃ u : τ → K, eval u g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hg (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])

/-! ### The limit cross identity of two adjacent upper faces -/

private theorem fin3_cases_s2 : ∀ r₁ r₂ r₃ r : Fin 3, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ → r ≠ r₃ →
    r = r₁ ∨ r = r₂ := by
  decide


/-- The limit cross identity gives `(z m.succ − z m.castSucc) · W_m(y) = 0`. -/
private theorem limit_slot_s2 {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1) (z : Fin 5 → K)
    (hcr : crossΞ A B (fun k ↦ z (m.castSucc.succAbove k)) (fun k ↦ z (m.succ.succAbove k)) = 0) :
    (z m.succ - z m.castSucc) *
      eval (fun m' ↦ z (m.succ.succAbove m')) (slotWronskian_s2 m A B) = 0 := by
  let y : Fin 4 → K := fun m' ↦ z (m.succ.succAbove m')
  have hpt1 : (fun m' ↦ z (m.castSucc.succAbove m')) = update y m (z m.succ) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_castSucc_self]
    · rw [update_of_ne hm', castSucc_succAbove_of_ne_s2 m m' hm']
  have hpt2 : (fun m' ↦ z (m.succ.succAbove m')) = update y m (z m.castSucc) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_succ_self]
    · rw [update_of_ne hm']
  unfold crossΞ at hcr
  rw [hpt1, hpt2] at hcr
  have hWr := slot_cross_s2 hA hB y (z m.succ) (z m.castSucc)
  rw [sub_eq_zero.mpr (sub_eq_zero.mp hcr)] at hWr
  exact hWr.symm

/-- **Restricted slot lemma for a polynomial family of limit values.** -/
theorem slotAbs_restricted [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1)
    (pa pb : Fin 5 → MvPolynomial ι K) (hpa : ∀ j, pa j ≠ 0) {g : MvPolynomial ι K} (hg : g ≠ 0)
    (hcr : ∀ u : ι → K, eval u g ≠ 0 → (∀ j, eval u (pa j) ≠ 0) →
      crossΞ A B (fun k ↦ -eval u (pb (m.castSucc.succAbove k)) / eval u (pa (m.castSucc.succAbove k)))
        (fun k ↦ -eval u (pb (m.succ.succAbove k)) / eval u (pa (m.succ.succAbove k))) = 0)
    (r₁ r₂ r₃ : Fin 3) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hident : pb (slotCommonFace m r₁) * pa (slotCommonFace m r₂) =
      pb (slotCommonFace m r₂) * pa (slotCommonFace m r₁))
    (hdiff : pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc ≠ 0)
    (hjac : ∃ (v : ι → K) (ιc : Fin 2 → ι),
      (Matrix.of fun i c : Fin 2 ↦
        eval v (pa (slotCommonFace m (![r₁, r₃] i)) *
            pderiv (ιc c) (pb (slotCommonFace m (![r₁, r₃] i))) -
          pb (slotCommonFace m (![r₁, r₃] i)) *
            pderiv (ιc c) (pa (slotCommonFace m (![r₁, r₃] i))))).det ≠ 0)
    (y : Fin 4 → K) (hy : y (m.succAbove r₁) = y (m.succAbove r₂)) (c : K) :
    eval (update y m c) B * eval y A = eval y B * eval (update y m c) A := by
  classical
  let d : MvPolynomial ι K := pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc
  let g' : MvPolynomial ι K := (∏ j, pa j) * d * g
  have hg' : g' ≠ 0 := mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa j) hdiff) hg
  let F : Fin 3 → Fin 5 := slotCommonFace m
  let sel : Fin 2 → Fin 3 := ![r₁, r₃]
  let κ : Fin 3 → Fin 2 := fun r ↦ if r = r₃ then 1 else 0
  let W2 : MvPolynomial (Fin 2) K := aeval (fun r ↦ X (κ r)) (slotWronskian3_s2 m A B)
  have hW2ev (w : Fin 2 → K) :
      eval w W2 = eval (fun r ↦ w (κ r)) (slotWronskian3_s2 m A B) := by
    simp only [W2, eval_aeval_eq, eval_X]
  obtain ⟨v₀, ι₀, hdet⟩ := hjac
  have hind := algIndep_neg_div_poly_of_jacobian (fun i ↦ pa (F (sel i)))
    (fun i ↦ pb (F (sel i))) (fun i ↦ hpa _) v₀ ι₀ hdet
  have hW2 : W2 = 0 := by
    refine eq_zero_of_algIndep_s2 (fun i ↦ hpa _) hind hg' fun u hu ↦ ?_
    simp only [g', map_mul, map_prod] at hu
    have hua : ∀ j, eval u (pa j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hu)) j (Finset.mem_univ j)
    have hud : eval u d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have hug : eval u g ≠ 0 := right_ne_zero_of_mul hu
    refine ⟨fun i ↦ hua _, ?_⟩
    set z : Fin 5 → K := fun j ↦ -eval u (pb j) / eval u (pa j) with hz_def
    have hlim := limit_slot_s2 hA hB z (hcr u hug hua)
    have hne : z m.succ - z m.castSucc ≠ 0 := by
      have hzz : z m.succ - z m.castSucc =
          eval u d / (eval u (pa m.succ) * eval u (pa m.castSucc)) := by
        simp only [hz_def, d, map_sub, map_mul]
        field_simp [hua m.succ, hua m.castSucc]
        ring
      rw [hzz]
      exact div_ne_zero hud (mul_ne_zero (hua _) (hua _))
    have hω := (mul_eq_zero.mp hlim).resolve_left hne
    rw [hW2ev]
    have hvec : (fun r ↦ (fun i ↦ -eval u (pb (F (sel i))) / eval u (pa (F (sel i)))) (κ r)) =
        fun r ↦ z (m.succ.succAbove (m.succAbove r)) := by
      funext r
      by_cases hr : r = r₃
      · subst hr
        simp [κ, sel, F, slotCommonFace, z]
      · have hκ : κ r = 0 := by simp [κ, hr]
        rw [hκ]
        show z (F r₁) = z (F r)
        rcases fin3_cases_s2 r₁ r₂ r₃ r h12 h13 h23 hr with rfl | rfl
        · rfl
        · have h1 := hua (F r₁)
          have h2 := hua (F r)
          have hi := congrArg (MvPolynomial.eval u) hident
          simp only [map_mul] at hi
          simp only [z]
          rw [div_eq_div_iff h1 h2]
          linear_combination -hi
    rw [hvec, eval_slotWronskian3_s2 m A B (fun m' ↦ z (m.succ.succAbove m'))]
    exact hω
  have hWr := slot_cross_s2 hA hB y c (y m)
  have hzero : eval y (slotWronskian_s2 m A B) = 0 := by
    rw [← eval_slotWronskian3_s2]
    have hv : (fun r ↦ y (m.succAbove r)) =
        fun r ↦ (![y (m.succAbove r₁), y (m.succAbove r₃)] : Fin 2 → K) (κ r) := by
      funext r
      by_cases hr : r = r₃
      · subst hr; simp [κ]
      · have hκ : κ r = 0 := by simp [κ, hr]
        rw [hκ]
        rcases fin3_cases_s2 r₁ r₂ r₃ r h12 h13 h23 hr with rfl | rfl
        · rfl
        · exact hy.symm
    rw [hv, ← hW2ev, hW2, map_zero]
  rw [hzero, mul_zero, update_eq_self] at hWr
  exact sub_eq_zero.mp hWr

/-- **Full slot lemma for a polynomial family of limit values** (three independent common values). -/
theorem slotAbs_full [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1)
    (pa pb : Fin 5 → MvPolynomial ι K) (hpa : ∀ j, pa j ≠ 0) {g : MvPolynomial ι K} (hg : g ≠ 0)
    (hcr : ∀ u : ι → K, eval u g ≠ 0 → (∀ j, eval u (pa j) ≠ 0) →
      crossΞ A B (fun k ↦ -eval u (pb (m.castSucc.succAbove k)) / eval u (pa (m.castSucc.succAbove k)))
        (fun k ↦ -eval u (pb (m.succ.succAbove k)) / eval u (pa (m.succ.succAbove k))) = 0)
    (hdiff : pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc ≠ 0)
    (hjac : ∃ (v : ι → K) (ιc : Fin 3 → ι),
      (Matrix.of fun i c : Fin 3 ↦
        eval v (pa (slotCommonFace m i) * pderiv (ιc c) (pb (slotCommonFace m i)) -
          pb (slotCommonFace m i) * pderiv (ιc c) (pa (slotCommonFace m i)))).det ≠ 0)
    (y : Fin 4 → K) (c : K) :
    eval (update y m c) B * eval y A = eval y B * eval (update y m c) A := by
  classical
  let d : MvPolynomial ι K := pb m.castSucc * pa m.succ - pb m.succ * pa m.castSucc
  let g' : MvPolynomial ι K := (∏ j, pa j) * d * g
  have hg' : g' ≠ 0 := mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa j) hdiff) hg
  let F : Fin 3 → Fin 5 := slotCommonFace m
  obtain ⟨v₀, ι₀, hdet⟩ := hjac
  have hind := algIndep_neg_div_poly_of_jacobian (fun i ↦ pa (F i))
    (fun i ↦ pb (F i)) (fun i ↦ hpa _) v₀ ι₀ hdet
  have hW3 : slotWronskian3_s2 m A B = 0 := by
    refine eq_zero_of_algIndep_s2 (fun i ↦ hpa _) hind hg' fun u hu ↦ ?_
    simp only [g', map_mul, map_prod] at hu
    have hua : ∀ j, eval u (pa j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hu)) j (Finset.mem_univ j)
    have hud : eval u d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have hug : eval u g ≠ 0 := right_ne_zero_of_mul hu
    refine ⟨fun i ↦ hua _, ?_⟩
    set z : Fin 5 → K := fun j ↦ -eval u (pb j) / eval u (pa j) with hz_def
    have hlim := limit_slot_s2 hA hB z (hcr u hug hua)
    have hne : z m.succ - z m.castSucc ≠ 0 := by
      have hzz : z m.succ - z m.castSucc =
          eval u d / (eval u (pa m.succ) * eval u (pa m.castSucc)) := by
        simp only [hz_def, d, map_sub, map_mul]
        field_simp [hua m.succ, hua m.castSucc]
        ring
      rw [hzz]
      exact div_ne_zero hud (mul_ne_zero (hua _) (hua _))
    have hω := (mul_eq_zero.mp hlim).resolve_left hne
    have hvec : (fun i ↦ -eval u (pb (F i)) / eval u (pa (F i))) =
        fun r ↦ z (m.succ.succAbove (m.succAbove r)) := by
      funext r; simp [F, slotCommonFace, z]
    rw [hvec, eval_slotWronskian3_s2 m A B (fun m' ↦ z (m.succ.succAbove m'))]
    exact hω
  have hWr := slot_cross_s2 hA hB y c (y m)
  have hzero : eval y (slotWronskian_s2 m A B) = 0 := by
    rw [← eval_slotWronskian3_s2, hW3, map_zero]
  rw [hzero, mul_zero, update_eq_self] at hWr
  exact sub_eq_zero.mp hWr

end R2Slot

end IntegrableSystems.BHCC.GlobalO1Branch2W2
