module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg2
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg4
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg3Engine
public import IntegrableSystems.BHCC.SignCornersAllDeg.Defs
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_C_11m11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_C_m1111
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_C_1m1m11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_C_m11m11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_C_m1m111

/-!
# Complete Exclusion of ALL 7 Mixed Projective Sign Corners (`PairMixedCorners`)

Proves unconditionally over any algebraically closed field `K` of characteristic zero that NO
`ProjSegrePairData K` lies at ANY of the 7 mixed projective sign corners
`(p, q, s) ∈ {±1}³ \ {(1, 1, 1)}`:

1. **6-Level Möbius Degree-2 Annihilation (`PairDeg2.exists_mobiusLevel6_homog2_zero`)**:
   gives `c : Fin 6 → K` with `homogSqPart 2 Plo' = 0 ∧ homogSqPart 2 Pup' = 0`.
2. **Exact Degree-3 Classification via 5 Pure-`ℤ` Orbits (`D3_C_*`, ZERO guards)**:
   setting `κ := yLo3 d.r Plo' 559`, the difference `(Plo' - QSign s κ, Pup' - QSign s κ)` has
   `yLo3 d.r (homogSqPart 3 (Plo' - QSign s κ)) 559 = 0`, so the 5 pure-`ℤ` corner certificates
   (plus `Fin.rev` and `-1` scaling covering all 7 mixed corners!) force
   `homogSqPart 3 Plo' = homogSqPart 3 (QSign s κ) ∧ homogSqPart 3 Pup' = homogSqPart 3 (QSign s κ)`.
3. **All-Degree Jet Uniqueness (`d ≥ 4`)**: strong induction using
   `first_diff_pairConsecDefect_zero` + `pair_ge4_injective` forces `Plo' = QSign s κ`!
4. **Universal `E1Edge` Exclusion**: `edgeSectionMinorsZero_QSign` +
   `not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero` yields `False`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.GlobalO1Branch1.Certs

private theorem vec4_rev_c {K : Type*} (a b c d : K) :
    (![a, b, c, d] : Fin 4 → K) ∘ Fin.rev = ![d, c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem vec4_smul_c {K : Type*} [Mul K] (s a b c d : K) :
    (fun i : Fin 4 ↦ s * (![a, b, c, d] : Fin 4 → K) i) = ![s * a, s * b, s * c, s * d] := by
  funext i; fin_cases i <;> rfl

private theorem yLo3_559_eq {K : Type*} [Field K] (r : Fin 4 → K) (F : MvPolynomial (Vertex 4) K) :
    yLo3 r F 559 =
      (segreGrad r 13 * segreGrad r 14 * segreGrad r 15)⁻¹ *
        F.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) := by
  have h559 : tripleIdx3 13 14 15 = 559 := by decide +kernel
  rw [← h559]
  exact yLo3_tripleIdx3 F (by decide) (by decide) (by decide)

private theorem signGrad_eq_segreGrad {K : Type*} [CommRing K] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := K) s v = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := by
  unfold signGrad segreGrad
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [vtx_vtxBit]; cases v i <;> simp

private theorem elemSymSign_three_eq_e3Segre {K : Type*} [CommRing K] (s : Fin 4 → Bool) :
    elemSymSign (R := K) s 3 = e3Segre (fun i ↦ signVal (s i)) := by
  classical
  unfold elemSymSign e3Segre
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1; apply congrArg C
  exact Finset.prod_congr rfl fun v _ ↦ signGrad_eq_segreGrad s v

/-- At any sign corner `s : Fin 4 → Bool`, `(e3Segre r_s, e3Segre r_s)` lies in `ker (pairConsecDefect r_s)`! -/
private theorem pairConsecDefect_e3Segre_signCorner {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (e : Fin 26 → K) (face : Fin 4) :
    pairConsecDefect (fun i ↦ signVal (s i))
      (e3Segre (fun i ↦ signVal (s i))) (e3Segre (fun i ↦ signVal (s i))) e face = 0 := by
  have hQ1 : PairHasFormalCompletion (QSign (R := K) s 1) (QSign (R := K) s 1) :=
    pairHasFormalCompletion_of_same (fun a ha ↦ exists_series_completion_QSign s 1 a ha)
  have hG : ∀ v : Vertex 4, eval 0 (pderiv v (QSign (R := K) s 1)) =
      segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_QSign, signGrad_eq_segreGrad]
  have hdef := pairConsecDefect_eq_zero_of_low_zero (fun i ↦ signVal (s i))
    (degreeOf_QSign_le_one s 1) (degreeOf_QSign_le_one s 1)
    (eval_zero_QSign s 1) (eval_zero_QSign s 1) hG hG hQ1 (by omega : 2 ≤ 3)
    (fun k hk2 hk3 ↦ by
      have hk : k = 2 := by omega
      subst hk; exact ⟨homogSqPart_QSign_two s 1, homogSqPart_QSign_two s 1⟩) e face
  rwa [homogSqPart_QSign_three, map_one, one_mul, elemSymSign_three_eq_e3Segre] at hdef

private theorem pairConsecDefect_sub_smul_e3 {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (α : K) {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ e face, pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0)
    (e : Fin 26 → K) (face : Fin 4) :
    pairConsecDefect (fun i ↦ signVal (s i))
      (Flo - C α * e3Segre (fun i ↦ signVal (s i)))
      (Fup - C α * e3Segre (fun i ↦ signVal (s i))) e face = 0 := by
  have h0 := hdef e face
  have h1 := pairConsecDefect_e3Segre_signCorner (K := K) s e face
  unfold pairConsecDefect at h0 h1 ⊢
  dsimp only at h0 h1 ⊢
  simp only [map_sub, map_mul, eval_C]
  linear_combination h0 - α * h1

private theorem rename_revV4_e3Segre {K : Type*} [CommRing K] (r : Fin 4 → K) :
    rename revV4 (e3Segre r) = e3Segre (r ∘ Fin.rev) := by
  classical
  unfold e3Segre
  rw [map_sum]
  have hinj : Function.Injective revV4 := fun a b h ↦ by have := congrArg revV4 h; simpa using this
  have hsg : ∀ v : Vertex 4, segreGrad r (vtxBit v) = segreGrad (r ∘ Fin.rev) (vtxBit (revV4 v)) := by
    intro v
    have h1 := segreGrad_rev r (vtxBit (revV4 v))
    have h2 : revBit (vtxBit (revV4 v)) = vtxBit v := by
      apply vtx_injective; rw [vtx_revBit, vtx_vtxBit, vtx_vtxBit, revV4_revV4]
    rw [h2] at h1; exact h1.symm
  refine Finset.sum_bij (fun S _ ↦ S.image revV4) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ hinj).trans (Finset.mem_powersetCard.mp hS).2⟩
  · intro S1 _ S2 _ h; ext v
    have := congrArg (revV4 v ∈ ·) h
    simpa [Finset.mem_image, hinj.eq_iff] using this
  · intro T hT
    refine ⟨T.image revV4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ hinj).trans (Finset.mem_powersetCard.mp hT).2⟩, ?_⟩
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, revV4_revV4]; exact hw,
           fun hv ↦ ⟨revV4 v, ⟨v, hv, rfl⟩, revV4_revV4 v⟩⟩
  · intro S _
    rw [map_mul, rename_C, Finset.prod_image (fun a _ b _ h ↦ hinj h),
      Finset.prod_image (fun a _ b _ h ↦ hinj h)]
    congr 1
    · apply congrArg C; exact Finset.prod_congr rfl fun v _ ↦ hsg v
    · rw [map_prod]; exact Finset.prod_congr rfl fun v _ ↦ rename_X revV4 v

private theorem deg3_mixed_of_rev {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 (fun i ↦ signVal (s i)) Flo 559 = 0)
    (hdef : ∀ e face, pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0)
    (hchart : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      yLo3 (fun i ↦ signVal (sRev s i)) Flo' 559 = 0 →
      (∀ e face, pairConsecDefect (fun i ↦ signVal (sRev s i)) Flo' Fup' e face = 0) →
      Flo' = 0 ∧ Fup' = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hr : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
  have hrRev : ∀ i : Fin 4, signVal (R := K) (sRev s i) ≠ 0 := fun i ↦ by cases sRev s i <;> norm_num
  have hrev_def := pairConsecDefect_rev hdef
  have hfn : (fun i : Fin 4 ↦ signVal (R := K) (s i)) ∘ Fin.rev = fun i ↦ signVal (sRev s i) := rfl
  rw [hfn] at hrev_def
  let α : K := yLo3 (fun i ↦ signVal (sRev s i)) (rename revV4 Flo) 559
  let Dlo := rename revV4 Flo - C α * e3Segre (fun i ↦ signVal (sRev s i))
  let Dup := rename revV4 Fup - C α * e3Segre (fun i ↦ signVal (sRev s i))
  have hDlo : homogSqPart 3 Dlo = Dlo := by
    rw [homogSqPart_sub, homogSqPart_C_mul, homogSqPart_rename_revV4 3 hLo, homogSqPart_three_e3Segre]
  have hDup : homogSqPart 3 Dup = Dup := by
    rw [homogSqPart_sub, homogSqPart_C_mul, homogSqPart_rename_revV4 3 hUp, homogSqPart_three_e3Segre]
  have hD559 : yLo3 (fun i ↦ signVal (sRev s i)) Dlo 559 = 0 := by
    dsimp only [Dlo]; rw [yLo3_sub_e3Segre hrRev _ α (by omega)]; exact sub_self _
  obtain ⟨h0, h1⟩ := hchart hDlo hDup hD559 (pairConsecDefect_sub_smul_e3 (sRev s) α hrev_def)
  have hFlo_rev : rename revV4 Flo = C α * e3Segre (fun i ↦ signVal (sRev s i)) := sub_eq_zero.mp h0
  have hFup_rev : rename revV4 Fup = C α * e3Segre (fun i ↦ signVal (sRev s i)) := sub_eq_zero.mp h1
  have hid : revV4 ∘ revV4 = id := funext revV4_revV4
  have hrev2 : (fun i : Fin 4 ↦ signVal (R := K) (sRev s i)) ∘ Fin.rev = fun i ↦ signVal (s i) := by
    funext i; simp [sRev]
  have hFlo_eq : Flo = C α * e3Segre (fun i ↦ signVal (s i)) := by
    have h := congrArg (rename revV4) hFlo_rev
    rw [rename_rename, hid, rename_id, map_mul, rename_C, rename_revV4_e3Segre, hrev2] at h
    exact h
  have hFup_eq : Fup = C α * e3Segre (fun i ↦ signVal (s i)) := by
    have h := congrArg (rename revV4) hFup_rev
    rw [rename_rename, hid, rename_id, map_mul, rename_C, rename_revV4_e3Segre, hrev2] at h
    exact h
  have hα : α = 0 := by
    have := yLo3_sub_e3Segre hr Flo α (by omega : 559 < 560)
    rw [h559, hFlo_eq, sub_self] at this
    have hz : yLo3 (fun i ↦ signVal (R := K) (s i)) 0 559 = 0 := by unfold yLo3; simp
    rw [hz, zero_sub] at this
    exact neg_eq_zero.mp this.symm
  rw [hα, map_zero, zero_mul] at hFlo_eq hFup_eq
  exact ⟨hFlo_eq, hFup_eq⟩

private theorem deg3_mixed_of_neg_scale {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 (fun i ↦ signVal (s i)) Flo 559 = 0)
    (hdef : ∀ e face, pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0)
    (hchart : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      yLo3 (fun i ↦ signVal (sNeg s i)) Flo' 559 = 0 →
      (∀ e face, pairConsecDefect (fun i ↦ signVal (sNeg s i)) Flo' Fup' e face = 0) →
      Flo' = 0 ∧ Fup' = 0) :
    Flo = 0 ∧ Fup = 0 := by
  obtain ⟨hLo', hUp', hdef', hbackL, hbackU⟩ :=
    pairConsecDefect_scale (c := (-1 : K)) (by norm_num) (by omega : 1 ≤ 3) hLo hUp hdef
  have hfn : (fun i : Fin 4 ↦ (-1 : K) * signVal (s i)) = fun i ↦ signVal (sNeg s i) := by
    funext i; simp [sNeg, signVal_not]
  rw [hfn] at hdef'
  have h559' : yLo3 (fun i ↦ signVal (sNeg s i)) (diagScale (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo) 559 = 0 := by
    rw [yLo3_559_eq] at h559 ⊢
    have hcoeff : (diagScale (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo).coeff
        (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) =
        (∏ v ∈ ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4)), ((-1 : K)⁻¹) ^ weight v) *
          Flo.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) := by
      have h1 := diagScale_homogSqPart 3 (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo
      rw [hLo] at h1
      rw [h1, coeff_sum, Finset.sum_eq_single ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))]
      · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
      · intro T _ hne; rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
      · intro hnot; exfalso; apply hnot
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [vtx_injective.ne (by decide : (13 : Fin 16) ≠ 14),
            vtx_injective.ne (by decide : (13 : Fin 16) ≠ 15)]),
          Finset.card_pair (vtx_injective.ne (by decide : (14 : Fin 16) ≠ 15))]
    have hr : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
    have hne : (segreGrad (fun i ↦ signVal (R := K) (s i)) 13 * segreGrad (fun i ↦ signVal (R := K) (s i)) 14 *
        segreGrad (fun i ↦ signVal (R := K) (s i)) 15)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr 13) (pSegreGrad_ne_zero hr 14))
        (pSegreGrad_ne_zero hr 15))
    have hc0 : Flo.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) = 0 :=
      (mul_eq_zero.mp h559).resolve_left hne
    rw [hcoeff, hc0, mul_zero, mul_zero]
  obtain ⟨h0, h1⟩ := hchart hLo' hUp' h559' hdef'
  exact ⟨hbackL h0, hbackU h1⟩

/-- **Master Mixed Sign Corner Degree-3 Theorem (ALL 7 mixed projective sign corners!):**
For any `s : Fin 4 → Bool` with `s 3 = false` (`r 3 = 1`) and `∃ k, s k = true` (not all-plus),
any homogeneous degree-3 pair `(Flo, Fup)` in `ker (pairConsecDefect r_s)` with `yLo3 r_s Flo 559 = 0`
satisfies `Flo = 0 ∧ Fup = 0`! -/
theorem pair_deg3_eq_zero_of_mixed_sign_corner {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (hs3 : s 3 = false) (hmix : ∃ i : Fin 4, s i = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 (fun i ↦ signVal (s i)) Flo 559 = 0)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hs_eq : s = ![s 0, s 1, s 2, false] := by
    funext i; fin_cases i <;> simp [hs3]
  have hvec_eq : ∀ b0 b1 b2 : Bool,
      (fun i : Fin 4 ↦ signVal (R := K) ((![b0, b1, b2, false] : Fin 4 → Bool) i)) =
        ![signVal b0, signVal b1, signVal b2, 1] := by
    intro b0 b1 b2; funext i; fin_cases i <;> simp
  rcases h0 : s 0 <;> rcases h1 : s 1 <;> rcases h2 : s 2
  · -- (false, false, false, false) = (1,1,1,1): impossible by `hmix`!
    exfalso; obtain ⟨i, hi⟩ := hmix
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hi
    · rw [h0] at hi; exact Bool.noConfusion hi
    · rw [h1] at hi; exact Bool.noConfusion hi
    · rw [h2] at hi; exact Bool.noConfusion hi
    · rw [hs3] at hi; exact Bool.noConfusion hi
  · -- (false, false, true, false) = (1, 1, -1, 1) -> D3_C_11m11
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (s i)) = ![1, 1, -1, 1] := by
      rw [hs_eq, h0, h1, h2, hvec_eq]; funext i; fin_cases i <;> simp
    rw [hv] at h559 hdef
    exact D3_C_11m11.deg3_eq_zero_of_col559 hLo hUp h559 hdef
  · -- (false, true, false, false) = (1, -1, 1, 1) -> rev -> (1, 1, -1, 1) -> D3_C_11m11
    refine deg3_mixed_of_rev s hLo hUp h559 hdef fun hL' hU' h559' hd' ↦ ?_
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (sRev s i)) = ![1, 1, -1, 1] := by
      funext i; fin_cases i <;> simp [sRev, h0, h1, h2, hs3]
    rw [hv] at h559' hd'
    exact D3_C_11m11.deg3_eq_zero_of_col559 hL' hU' h559' hd'
  · -- (false, true, true, false) = (1, -1, -1, 1) -> D3_C_1m1m11
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (s i)) = ![1, -1, -1, 1] := by
      rw [hs_eq, h0, h1, h2, hvec_eq]; funext i; fin_cases i <;> simp
    rw [hv] at h559 hdef
    exact D3_C_1m1m11.deg3_eq_zero_of_col559 hLo hUp h559 hdef
  · -- (true, false, false, false) = (-1, 1, 1, 1) -> D3_C_m1111
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (s i)) = ![-1, 1, 1, 1] := by
      rw [hs_eq, h0, h1, h2, hvec_eq]; funext i; fin_cases i <;> simp
    rw [hv] at h559 hdef
    exact D3_C_m1111.deg3_eq_zero_of_col559 hLo hUp h559 hdef
  · -- (true, false, true, false) = (-1, 1, -1, 1) -> D3_C_m11m11
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (s i)) = ![-1, 1, -1, 1] := by
      rw [hs_eq, h0, h1, h2, hvec_eq]; funext i; fin_cases i <;> simp
    rw [hv] at h559 hdef
    exact D3_C_m11m11.deg3_eq_zero_of_col559 hLo hUp h559 hdef
  · -- (true, true, false, false) = (-1, -1, 1, 1) -> D3_C_m1m111
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (s i)) = ![-1, -1, 1, 1] := by
      rw [hs_eq, h0, h1, h2, hvec_eq]; funext i; fin_cases i <;> simp
    rw [hv] at h559 hdef
    exact D3_C_m1m111.deg3_eq_zero_of_col559 hLo hUp h559 hdef
  · -- (true, true, true, false) = (-1, -1, -1, 1) -> rev -> (1, -1, -1, -1) -> neg -> (-1, 1, 1, 1) -> D3_C_m1111
    refine deg3_mixed_of_rev s hLo hUp h559 hdef fun hL1 hU1 h559_1 hd1 ↦ ?_
    refine deg3_mixed_of_neg_scale (sRev s) hL1 hU1 h559_1 hd1 fun hL2 hU2 h559_2 hd2 ↦ ?_
    have hv : (fun i : Fin 4 ↦ signVal (R := K) (sNeg (sRev s) i)) = ![-1, 1, 1, 1] := by
      funext i; fin_cases i <;> simp [sNeg, sRev, h0, h1, h2, hs3]
    rw [hv] at h559_2 hd2
    exact D3_C_m1111.deg3_eq_zero_of_col559 hL2 hU2 h559_2 hd2

/-- **Complete Exclusion of ALL 7 Mixed Projective Sign Corners:**
Over any algebraically closed field `K` of characteristic zero, NO `ProjSegrePairData K` lies at
any mixed projective sign corner `(p, q, s) ∈ {±1}³ \ {(1, 1, 1)}`! -/
theorem not_projSegrePair_of_mixed_sign_corner {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ProjSegrePairData K)
    (hsign : ∀ i : Fin 4, d.r i = 1 ∨ d.r i = -1)
    (hne_diag : ¬ (∀ i : Fin 4, d.r i = 1)) :
    False := by
  classical
  let s : Fin 4 → Bool := fun i ↦ decide (d.r i = -1)
  have hr_eq : d.r = fun i ↦ signVal (s i) := by
    funext i; rcases hsign i with h | h
    · have hne : d.r i ≠ -1 := by rw [h]; norm_num
      dsimp only [s, signVal]; rw [decide_eq_false hne]; simpa using h
    · dsimp only [s, signVal]; rw [decide_eq_true h]; simpa using h
  have hs3 : s 3 = false := by
    simp [s, d.hr3]; norm_num
  have hmix : ∃ i : Fin 4, s i = true := by
    by_contra hall; push Not at hall; apply hne_diag; intro i
    rcases hsign i with h | h
    · exact h
    · exfalso; have := hall i; simp [s, h] at this
  have hne3 : ¬ (d.r 0 = 1 ∧ d.r 1 = 1 ∧ d.r 2 = 1) := by
    intro ⟨h0, h1, h2⟩; apply hne_diag; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact d.hr3
  obtain ⟨c, h2lo, h2up⟩ := exists_mobiusLevel6_homog2_zero d.hr d.hr3 hne3
    d.hLoMA d.hUpMA d.hLo0 d.hUp0 d.hLoGrad d.hUpGrad d.hComp
  let Plo' := mobiusLevel (levelLo c) d.Plo
  let Pup' := mobiusLevel (levelUp c) d.Pup
  have hLoMA' : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hUpMA' : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hLo0' : eval 0 Plo' = 0 := by rw [eval_zero_mobiusLevel _ d.hLoMA, d.hLo0]
  have hUp0' : eval 0 Pup' = 0 := by rw [eval_zero_mobiusLevel _ d.hUpMA, d.hUp0]
  have hLoG' : ∀ v, eval 0 (pderiv v Plo') = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hLo0, d.hLoGrad, hr_eq]
  have hUpG' : ∀ v, eval 0 (pderiv v Pup') = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hUp0, d.hUpGrad, hr_eq]
  have hComp' : PairHasFormalCompletion Plo' Pup' :=
    pairHasFormalCompletion_mobiusLevel6 c d.hLoMA d.hUpMA d.hComp
  -- Match col 559 with `QSign s κ`!
  let κ : K := yLo3 (fun i ↦ signVal (s i)) (homogSqPart 3 Plo') 559
  let Q := QSign (R := K) s κ
  have hQMA : ∀ v, Q.degreeOf v ≤ 1 := degreeOf_QSign_le_one s κ
  have hQ0 : eval 0 Q = 0 := eval_zero_QSign s κ
  have hQG : ∀ v, eval 0 (pderiv v Q) = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_QSign, signGrad_eq_segreGrad]
  have hQComp : PairHasFormalCompletion Q Q :=
    pairHasFormalCompletion_of_same (fun a ha ↦ exists_series_completion_QSign s κ a ha)
  have hr_s : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
  -- Agreement in degrees 0, 1, 2:
  have hagree_lt3 : ∀ k < 3, homogSqPart k Plo' = homogSqPart k Q ∧ homogSqPart k Pup' = homogSqPart k Q := by
    intro k hk
    interval_cases k
    · rw [homogSqPart_QSign_zero, homogSqPart_zero_deg, homogSqPart_zero_deg, hLo0', hUp0', map_zero]
      exact ⟨rfl, rfl⟩
    · simp only [homogSqPart_one_deg, hLoG', hUpG', hQG, and_self]
    · rw [h2lo, h2up, homogSqPart_QSign_two]; exact ⟨rfl, rfl⟩
  -- Degree 3 vanishes via `pair_deg3_eq_zero_of_mixed_sign_corner`!
  have h3_def := first_diff_pairConsecDefect_zero (fun i ↦ signVal (s i))
    hLoMA' hUpMA' hQMA hQMA hLo0' hUp0' hQ0 hQ0 hLoG' hUpG' hQG hQG hComp' hQComp (by omega : 2 ≤ 3) hagree_lt3
  have h559_diff : yLo3 (fun i ↦ signVal (s i)) (homogSqPart 3 (Plo' - Q)) 559 = 0 := by
    rw [homogSqPart_sub, homogSqPart_QSign_three, elemSymSign_three_eq_e3Segre,
      yLo3_sub_e3Segre hr_s _ κ (by omega : 559 < 560)]
    exact sub_self _
  obtain ⟨h3lo_sub, h3up_sub⟩ := pair_deg3_eq_zero_of_mixed_sign_corner s hs3 hmix
    (homogSqPart_homogSqPart 3 _) (homogSqPart_homogSqPart 3 _) h559_diff h3_def
  have h3_eq : homogSqPart 3 Plo' = homogSqPart 3 Q ∧ homogSqPart 3 Pup' = homogSqPart 3 Q := by
    rw [homogSqPart_sub] at h3lo_sub h3up_sub
    exact ⟨sub_eq_zero.mp h3lo_sub, sub_eq_zero.mp h3up_sub⟩
  -- Strong induction for ALL degrees `k`:
  have hall_eq : ∀ k : ℕ, homogSqPart k Plo' = homogSqPart k Q ∧ homogSqPart k Pup' = homogSqPart k Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk3 : k < 3
      · exact hagree_lt3 k hk3
      · by_cases hk3' : k = 3
        · subst hk3'; exact h3_eq
        · have hk4 : 4 ≤ k := by omega
          have hdef_k := first_diff_pairConsecDefect_zero (fun i ↦ signVal (s i))
            hLoMA' hUpMA' hQMA hQMA hLo0' hUp0' hQ0 hQ0 hLoG' hUpG' hQG hQG hComp' hQComp
            (by omega : 2 ≤ k) (fun m hmk ↦ ih m hmk)
          obtain ⟨hL0, hU0⟩ := pair_ge4_injective hr_s hk4 (homogSqPart_homogSqPart k _) (homogSqPart_homogSqPart k _) hdef_k
          rw [homogSqPart_sub] at hL0 hU0
          exact ⟨sub_eq_zero.mp hL0, sub_eq_zero.mp hU0⟩
  -- Therefore `Plo' = Q = QSign s κ`!
  have hPlo'_eq : Plo' = Q := by
    rw [← sum_homogSqPart_of_multiaffine hLoMA', ← sum_homogSqPart_of_multiaffine hQMA]
    exact Finset.sum_congr rfl fun k _ ↦ (hall_eq k).1
  have hQne : Q ≠ 0 := by
    intro h0
    have h1 := eval_zero_pderiv_QSign (R := K) s κ top4V
    rw [show QSign (R := K) s κ = 0 from h0, map_zero, map_zero] at h1
    have htop : signGrad (R := K) s top4V = 1 := by
      unfold signGrad; exact Finset.prod_eq_one fun i _ ↦ by simp [top4V]
    rw [htop] at h1; exact zero_ne_one h1
  exact not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero (levelLo c)
    d.hLoIrr d.hLoMA d.hLoFS d.hLoE1 hQne hQMA hPlo'_eq ⟨0, edgeSectionMinorsZero_QSign s κ⟩

end IntegrableSystems.BHCC.GlobalO1Branch1
