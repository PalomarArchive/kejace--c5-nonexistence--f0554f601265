module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify
public import IntegrableSystems.BHCC.AllDegConstBg.PlusJetBridge
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.Deg2
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_MM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D4_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D4_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D4_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D4_MM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D5_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D5_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D5_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D5_MM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_MM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D7_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D7_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D7_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D7_MM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D8_PP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D8_PM
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D8_MP
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D8_MM

/-!
# All-degree injectivity of `defectEven` (`d ≥ 3`) and `defectPlus` (`d ≥ 4`), plus degree-2 kernel

Combines:
- `Certs.Deg2` (`119 × 119`) for `ker_defectEven_deg2` and `ker_defectPlus_deg2`;
- `Certs.D3_{PP,PM,MP,MM}` (with `F0_deg3` in `D3_PP`) for `deg3_defectEven_injective`;
- `Certs.D4..D8_{PP,PM,MP,MM}` (20 harmonic `C₂ × C₂` blocks) + `deltaStep_injective_of_ge_eight`
  for `defectEven_injective_of_ge_three`;
- Sign-twist duality (`defectPlus_injective_of_odd_ge_five` from `AllMinusAllDeg` for odd `d ≥ 5`,
  and `defectEven_injective_of_ge_three` for even `d ≥ 4`) for `defectPlus_injective_of_ge_four`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
open IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify

/-! ## Degree-2 kernel of `defectEven` and `defectPlus` -/

private theorem homogSqPart_two_eq_sum_pairs' {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) :
    homogSqPart 2 P =
      ∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        C (P.coeff (sqExp ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)))) *
          (X (maskToV4 pq.1) * X (maskToV4 pq.2)) := by
  classical
  unfold homogSqPart
  let f : Fin 120 → Finset (Vertex 4) := fun j ↦
    let pq := allPairs16.getD j.val (0, 0)
    {maskToV4 pq.1, maskToV4 pq.2}
  have hinj_m : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
    ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
     fun h ↦ h ▸ rfl⟩
  have hf_ne : ∀ j : Fin 120,
      maskToV4 (allPairs16.getD j.val (0, 0)).1 ≠ maskToV4 (allPairs16.getD j.val (0, 0)).2 := by
    intro j h
    have hlt := allPairs16_lt j
    rw [hinj_m _ _ (by omega) hlt.2] at h; omega
  have hf_mem : ∀ j : Fin 120, f j ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2 := fun j ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (hf_ne j)⟩
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have h1 := allPairs16_lt j1; have h2 := allPairs16_lt j2
    set p1 := allPairs16.getD j1.val (0, 0); set p2 := allPairs16.getD j2.val (0, 0)
    have hmem : ∀ m < 16, (m = p1.1 ∨ m = p1.2) ↔ (m = p2.1 ∨ m = p2.2) := by
      intro m hm
      have := congrArg (maskToV4 m ∈ ·) heq
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at this
      rw [hinj_m m p1.1 hm (by omega), hinj_m m p1.2 hm h1.2,
        hinj_m m p2.1 hm (by omega), hinj_m m p2.2 hm h2.2] at this
      exact this.to_iff
    have ha1 := (hmem p1.1 (by omega)).mp (Or.inl rfl)
    have hb1 := (hmem p1.2 h1.2).mp (Or.inr rfl)
    have ha2 := (hmem p2.1 (by omega)).mpr (Or.inl rfl)
    have hb2 := (hmem p2.2 h2.2).mpr (Or.inr rfl)
    have hp : p1 = p2 := Prod.ext (by omega) (by omega)
    have hs1 := (pairIndex16_spec j1).1; have hs2 := (pairIndex16_spec j2).1
    change pairIndex16 p1.1 p1.2 = j1.val at hs1
    change pairIndex16 p2.1 p2.2 = j2.val at hs2
    rw [hp] at hs1; exact Fin.ext (hs1.symm.trans hs2)
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 2).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ, card_vertex4]; decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 2 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]; rw [Finset.prod_pair (hf_ne j)]

/-- `defectEven` annihilates `elemSymSigned 2` identically over every characteristic-zero field. -/
theorem defectEven_elemSymSigned_two {K : Type*} [Field K] [CharZero K]
    (y : InitialData 4 K) (i : Fin 5) :
    defectEven (elemSymSigned (n := 4) (R := K) 2) y i = 0 := by
  -- `mobiusTransform 1 linPolyPlus` has `eval 0 = 0`, `∇(0) = 1`, formal completions,
  -- and `homogSqPart 2 (mobiusTransform 1 linPolyPlus) = C 2 * elemSym 2`.
  have hma : ∀ v, (mobiusTransform (1 : K) (linPolyPlus (R := K))).degreeOf v ≤ 1 :=
    degreeOf_mobiusTransform_le_one 1 linPolyPlus
  have hfc : HasFormalCompletion (mobiusTransform (1 : K) (linPolyPlus (R := K))) :=
    fun b hb ↦ exists_series_completion_mobius degreeOf_linPolyPlus_le_one 1
      hasFormalCompletion_linPolyPlus b hb
  have hc0 : (linPolyPlus (R := K)).coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero,
      eval_zero_linPolyPlus]
  have hc1 : ∀ v : Vertex 4, (linPolyPlus (R := K)).coeff (sqExp ({v} : Finset (Vertex 4))) = 1 :=
    fun v ↦ by rw [← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolyPlus]
  have hc2 : ∀ (S : Finset (Vertex 4)), S.card = 2 →
      (linPolyPlus (R := K)).coeff (sqExp S) = 0 := fun S hS ↦ by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (sqExp S))
      (homogSqPart_linPolyPlus_of_ge_two (R := K) (d := 2) le_rfl)
    rw [coeff_homogSqPart_sqExp] at h
    simpa [hS] using h
  have h0 : eval 0 (mobiusTransform (1 : K) (linPolyPlus (R := K))) = 0 := by
    rw [eval_zero_eq_coeff_zero, show (0 : Vertex 4 →₀ ℕ) = sqExp ∅ by simp [sqExp],
      coeff_mobiusTransform_sqExp]; simp [hc0]
  have hg : ∀ v, eval 0 (pderiv v (mobiusTransform (1 : K) (linPolyPlus (R := K)))) = 1 := by
    intro v
    rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
    have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, hc0, hc1 v]; simp
  have h2 : homogSqPart 2 (mobiusTransform (1 : K) (linPolyPlus (R := K))) = C (2 : K) * elemSym 2 := by
    classical
    unfold homogSqPart elemSym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpow : ({a, b} : Finset (Vertex 4)).powerset = {∅, {a}, {b}, {a, b}} := by
      ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hT
        by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
        · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ by simpa using hT hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
        · right; left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
                             · rfl
                             · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb, fun hx ↦ hx ▸ ha⟩
        · right; right; left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
                             · exact absurd hx ha
                             · exact Finset.mem_singleton.mp hxb, fun hx ↦ hx ▸ hb⟩
        · left; ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
          · exact ha hx
          · exact hb (Finset.mem_singleton.mp hxb ▸ hx)
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hne0a : (∅ : Finset (Vertex 4)) ≠ {a} := (Finset.singleton_ne_empty a).symm
    have hne0b : (∅ : Finset (Vertex 4)) ≠ {b} := (Finset.singleton_ne_empty b).symm
    have hne0ab : (∅ : Finset (Vertex 4)) ≠ {a, b} := fun h ↦
      Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
    have hneab : ({a} : Finset (Vertex 4)) ≠ {b} := fun h ↦ hab (Finset.singleton_injective h)
    have hnea_ab : ({a} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
      have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
    have hneb_ab : ({b} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
      have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
    have hcoeff : (mobiusTransform (1 : K) (linPolyPlus (R := K))).coeff (sqExp ({a, b} : Finset (Vertex 4))) = 2 := by
      rw [coeff_mobiusTransform_sqExp, hpow,
        Finset.sum_insert (by simp [hne0a, hne0b, hne0ab]),
        Finset.sum_insert (by simp [hneab, hnea_ab]),
        Finset.sum_insert (by simp [hneb_ab]),
        Finset.sum_singleton, hc0, hc1 a, hc1 b, hc2 {a, b} (Finset.card_pair hab),
        Finset.card_pair hab]
      norm_num
    rw [hcoeff]
  have hdefPlus : ∀ z j, defectPlus (C (2 : K) * elemSym 2) z j = 0 := fun z j ↦ by
    rw [← h2]; exact deg2_defectPlus_zero hma h0 hg hfc z j
  have hhom : homogSqPart 2 (C (2 : K) * elemSym (n := 4) (R := K) 2) =
      C (2 : K) * elemSym (n := 4) (R := K) 2 := by
    simp only [homogSqPart_C_mul, homogSqPart_elemSym, ite_true]
  have hdefEven := defectEven_signTwist_of_defectPlus_even ⟨1, rfl⟩ hhom hdefPlus y i
  rw [map_mul, signTwist_C, signTwist_elemSym, defectEven_C_mul] at hdefEven
  exact (mul_eq_zero.mp hdefEven).resolve_left (by norm_num)

/-- **Degree-2 kernel of `defectEven`:** spanned by `elemSymSigned 2`. -/
theorem ker_defectEven_deg2 {K : Type*} [Field K] [CharZero K]
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven H z i = 0) :
    ∃ κ : K, H = C κ * elemSymSigned 2 := by
  classical
  let S0 : Finset (Vertex 4) := {maskToV4 0, maskToV4 1}
  have hne01 : maskToV4 0 ≠ maskToV4 1 := by decide
  have hcard0 : S0.card = 2 := Finset.card_pair hne01
  have he2_0 : (elemSymSigned (n := 4) (R := K) 2).coeff (sqExp S0) = -1 := by
    have hof : (elemSymSigned (n := 4) (R := K) 2).coeff (sqExp S0) = ∏ v ∈ S0, g4 v := by
      simpa only [ofMvPoly, LinearMap.coe_mk, AddHom.coe_mk] using
        ofMvPoly_elemSymSigned_two (R := K) ⟨S0, hcard0⟩
    rw [hof, Finset.prod_pair hne01]
    have hg0 : g4 (R := K) (maskToV4 0) = 1 := by
      have : weight (maskToV4 0) = 0 := by decide
      simp [g4, altSign, this]
    have hg1 : g4 (R := K) (maskToV4 1) = -1 := by
      have : weight (maskToV4 1) = 1 := by decide
      simp [g4, altSign, this]
    rw [hg0, hg1]; ring
  have hhom_e2 : homogSqPart 2 (elemSymSigned (n := 4) (R := K) 2) = elemSymSigned 2 := by
    rw [← signTwist_elemSym (R := K) (j := 2), ← signTwist_homogSqPart, homogSqPart_elemSym]
    simp only [ite_true]
  let κ : K := -H.coeff (sqExp S0)
  let H' : MvPolynomial (Vertex 4) K := H - C κ * elemSymSigned 2
  have hH'_hom : homogSqPart 2 H' = H' := by
    simp only [H', homogSqPart_sub, hH, homogSqPart_C_mul, hhom_e2]
  have hH'_def : ∀ z i, defectEven H' z i = 0 := fun z i ↦ by
    simp only [H', defectEven_sub, defectEven_C_mul, hdef z i, defectEven_elemSymSigned_two z i,
      mul_zero, sub_self]
  have hH'_0 : H'.coeff (sqExp S0) = 0 := by
    simp only [H', coeff_sub, coeff_C_mul, he2_0, κ]; ring
  let c : Fin 119 → K := fun k ↦
    let pq := allPairs16.getD (k.val + 1) (0, 0)
    H'.coeff (sqExp ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)))
  have hc0 : ∀ k : Fin 119, c k = 0 := by
    apply Certs.Deg2.deg2Even_injective c
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := hH'_def (initOfPtK K pt) fi
    rw [← hH'_hom, homogSqPart_two_eq_sum_pairs', defectEven_sum, Fin.sum_univ_succ] at h0
    have hp0 : allPairs16.getD 0 (0, 0) = (0, 1) := rfl
    have hfirst : defectEven (C (H'.coeff (sqExp ({maskToV4 (allPairs16.getD 0 (0, 0)).1,
        maskToV4 (allPairs16.getD 0 (0, 0)).2} : Finset (Vertex 4)))) *
        (X (maskToV4 (allPairs16.getD 0 (0, 0)).1) * X (maskToV4 (allPairs16.getD 0 (0, 0)).2)))
        (initOfPtK K pt) fi = 0 := by
      rw [hp0]; change defectEven (C (H'.coeff (sqExp S0)) * _) _ _ = 0
      rw [hH'_0, map_zero, zero_mul, defectEven_zero]
    dsimp only [Fin.val_zero] at h0
    rw [hfirst, zero_add] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt := allPairs16_lt (Fin.succ k)
    dsimp only [Fin.val_succ] at hlt ⊢
    rw [defectEven_C_mul, defectEvenPairZ_eq_defectEven (by omega) hlt.2 pt fi]
    dsimp only [c, fi]; ring
  have hH'_zero : H' = 0 := by
    rw [← hH'_hom, homogSqPart_two_eq_sum_pairs', Fin.sum_univ_succ]
    have hp0 : allPairs16.getD 0 (0, 0) = (0, 1) := rfl
    have hfirst : C (H'.coeff (sqExp ({maskToV4 (allPairs16.getD 0 (0, 0)).1,
        maskToV4 (allPairs16.getD 0 (0, 0)).2} : Finset (Vertex 4)))) *
        (X (maskToV4 (allPairs16.getD 0 (0, 0)).1) * X (maskToV4 (allPairs16.getD 0 (0, 0)).2)) = 0 := by
      rw [hp0]; change C (H'.coeff (sqExp S0)) * _ = 0; rw [hH'_0, map_zero, zero_mul]
    dsimp only [Fin.val_zero]
    rw [hfirst, zero_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hc0 k
    dsimp only [c, Fin.val_succ] at hk ⊢
    rw [hk, map_zero, zero_mul]
  exact ⟨κ, sub_eq_zero.mp hH'_zero⟩

/-- **Degree-2 kernel of `defectPlus`:** spanned by `elemSym 2` (pure common Möbius!). -/
theorem ker_defectPlus_deg2 {K : Type*} [Field K] [CharZero K]
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus H z i = 0) :
    ∃ t : K, H = C (2 * t) * elemSym 2 := by
  have hst : homogSqPart 2 (signTwist H) = signTwist H := by
    rw [← signTwist_homogSqPart, hH]
  have hdef' : ∀ y i, defectEven (signTwist H) y i = 0 :=
    defectEven_signTwist_of_defectPlus_even ⟨1, rfl⟩ hH hdef
  obtain ⟨κ, hκ⟩ := ker_defectEven_deg2 (signTwist H) hst hdef'
  refine ⟨κ / 2, ?_⟩
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h2t : 2 * (κ / 2) = κ := mul_div_cancel₀ κ h2
  rw [h2t]
  apply signTwist_injective
  rw [map_mul, signTwist_C, signTwist_elemSym]
  exact hκ

/-! ## Higher-degree `defectEven` injectivity (`d = 3..16`) -/

/-- Linear defect operator `E_d : V d K →ₗ[K] (InitialData 4 K → Fin 5 → K)`. -/
noncomputable def defectEvenLinearMap (K : Type*) [CommRing K] (d : ℕ) :
    V d K →ₗ[K] (InitialData 4 K → Fin 5 → K) where
  toFun f z i := defectEven (toMvPoly d f) z i
  map_add' f g := by ext z i; simp [map_add, defectEven_add]
  map_smul' c f := by ext z i; simp [map_smul, defectEven_smul]

private theorem defectEvenLinearMap_actRev4 {K : Type*} [CommRing K] (d : ℕ) (f : V d K)
    (hf : defectEvenLinearMap K d f = 0) : defectEvenLinearMap K d (actRev4 d f) = 0 := by
  ext z i
  change defectEven (toMvPoly d (actRev4 d f)) z i = 0
  rw [toMvPoly_actRev4]
  have hrev : (rev4 : Vertex 4 → Vertex 4) = rev4V := by funext v; rfl
  rw [hrev]
  exact defectEven_rename_rev4 (fun z' i' ↦ congrFun (congrFun hf z') i') z i

private theorem defectEvenLinearMap_actAnti4 {K : Type*} [CommRing K] (d : ℕ) (f : V d K)
    (hf : defectEvenLinearMap K d f = 0) : defectEvenLinearMap K d (actAnti4 d f) = 0 := by
  ext z i
  change defectEven (toMvPoly d (actAnti4 d f)) z i = 0
  rw [toMvPoly_actAnti4]
  have hanti : (anti4 : Vertex 4 → Vertex 4) = anti4V := by funext v; rfl
  rw [hanti]
  exact defectEven_rename_anti4 (fun z' i' ↦ congrFun (congrFun hf z') i') z i

private theorem basis_elem_props' {deg : ℕ} {basis : List (List (Nat × Nat))}
    (hchk : basis.all (fun ps ↦ ps.length == deg &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * deg) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    {k : Nat} (hk : k < basis.length) :
    let ps := basis.getD k []
    ps.length = deg ∧
    (ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length = 2 * deg ∧
    ∀ p ∈ ps, p.1 < 16 ∧ p.2 < 16 := by
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hmem : basis.getD k [] ∈ basis := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk _ hmem
  exact ⟨h1, h2, h3⟩

private theorem block_even_injective_to_linear {K : Type*} [Field K] [CharZero K]
    {d N : ℕ} {negR negA : Bool} {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (hinj : ∀ (c : Fin N → K),
      (∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
        ∑ k : Fin N,
          (defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K) * c k = 0) →
      ∀ k : Fin N, c k = 0) :
    Function.Injective fun c : Fin N → K ↦
      defectEvenLinearMap K (d + 1) (∑ k : Fin N, c k • symBasisVec (d + 1) negR negA (basis.getD k.val [])) := by
  intro c₁ c₂ heq
  have hdiff : defectEvenLinearMap K (d + 1)
      (∑ k : Fin N, (c₁ k - c₂ k) • symBasisVec (d + 1) negR negA (basis.getD k.val [])) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub, heq, sub_self]
  have hzero : ∀ k : Fin N, c₁ k - c₂ k = 0 := by
    apply hinj
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) fi
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      defectEvenLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp := basis_elem_props' hchk (by omega : k.val < basis.length)
    rw [defectEven_symBasisVec_eq negR negA _ hp.1 hp.2.1 hp.2.2 pt fi, smul_eq_mul, mul_comm]
  funext k; exact sub_eq_zero.mp (hzero k)

set_option maxRecDepth 20000 in
private theorem block_even_injective_withF0Deg3_to_linear {K : Type*} [Field K] [CharZero K] :
    Function.Injective fun p : K × (Fin Certs.D3_PP.N0 → K) ↦
      defectEvenLinearMap K 3
        (p.1 • F0_deg3 +
          ∑ k : Fin Certs.D3_PP.N0,
            p.2 k • symBasisVec 3 Certs.D3_PP.negR Certs.D3_PP.negA (Certs.D3_PP.basis.getD k.val [])) := by
  have hlen_b : Certs.D3_PP.basis.length = Certs.D3_PP.N0 := rfl
  intro p₁ p₂ heq
  have hdiff : defectEvenLinearMap K 3
      ((p₁.1 - p₂.1) • F0_deg3 +
        ∑ k : Fin Certs.D3_PP.N0,
          (p₁.2 k - p₂.2 k) • symBasisVec 3 Certs.D3_PP.negR Certs.D3_PP.negA
            (Certs.D3_PP.basis.getD k.val [])) = 0 := by
    have : (p₁.1 - p₂.1) • (F0_deg3 (R := K)) +
        ∑ k : Fin Certs.D3_PP.N0,
          (p₁.2 k - p₂.2 k) • symBasisVec 3 Certs.D3_PP.negR Certs.D3_PP.negA
            (Certs.D3_PP.basis.getD k.val []) =
        (p₁.1 • F0_deg3 + ∑ k, p₁.2 k • symBasisVec 3 Certs.D3_PP.negR Certs.D3_PP.negA
          (Certs.D3_PP.basis.getD k.val [])) -
        (p₂.1 • F0_deg3 + ∑ k, p₂.2 k • symBasisVec 3 Certs.D3_PP.negR Certs.D3_PP.negA
          (Certs.D3_PP.basis.getD k.val [])) := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    dsimp only at heq
    rw [this, map_sub, heq, sub_self]
  let c : Fin (Certs.D3_PP.N0 + 1) → K := fun k ↦
    if hk : k.val < Certs.D3_PP.N0 then p₁.2 ⟨k.val, hk⟩ - p₂.2 ⟨k.val, hk⟩
    else p₁.1 - p₂.1
  have hzero : ∀ k : Fin (Certs.D3_PP.N0 + 1), c k = 0 := by
    apply Certs.D3_PP.block_injective
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := congrFun (congrFun hdiff (initOfPtK K pt)) fi
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      defectEvenLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [Fin.sum_univ_castSucc, ← h0, add_comm ((p₁.1 - p₂.1) • _)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, Fin.val_castSucc, k.isLt, ↓reduceIte, ↓reduceDIte]
      have hp := basis_elem_props' Certs.D3_PP.basis_nodup_ok (by omega : k.val < Certs.D3_PP.basis.length)
      rw [defectEven_symBasisVec_eq Certs.D3_PP.negR Certs.D3_PP.negA _ hp.1 hp.2.1 hp.2.2 pt fi,
        smul_eq_mul, mul_comm]
    · have hnot : ¬ (Fin.last Certs.D3_PP.N0).val < Certs.D3_PP.N0 := by simp
      simp only [c, hnot, ↓reduceIte, ↓reduceDIte]
      rw [defectEven_F0_deg3_eq pt fi, smul_eq_mul, mul_comm]
  apply Prod.ext
  · have := hzero (Fin.last Certs.D3_PP.N0)
    have hnot : ¬ (Fin.last Certs.D3_PP.N0).val < Certs.D3_PP.N0 := by simp
    simp only [c, hnot, ↓reduceDIte] at this
    exact sub_eq_zero.mp this
  · funext k
    have := hzero (Fin.castSucc k)
    simp only [c, Fin.val_castSucc, k.isLt, ↓reduceDIte] at this
    exact sub_eq_zero.mp this

private theorem sym_ker_all' {K : Type*} [CommRing K] {d N : ℕ} {negR negA : Bool}
    {basis : List (List (Nat × Nat))}
    (hlen_b : basis.length = N)
    (hchk : basis.all (fun ps ↦ ps.length == d + 1 &&
      ((ps.flatMap fun p ↦ [p.1, p.2]).eraseDups.length == 2 * (d + 1)) &&
      (ps.all fun p ↦ p.1 < 16 && p.2 < 16)) = true)
    (k : Fin N) :
    symBasisVec (K := K) (d + 1) negR negA (basis.getD k.val []) ∈ LinearMap.ker (deltaStep d (R := K)) := by
  have hp := basis_elem_props' hchk (by omega : k.val < basis.length)
  exact symBasisVec_mem_ker_delta negR negA _ hp.1 hp.2.1 hp.2.2

set_option maxRecDepth 20000 in
theorem deg3_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 3 K)
    (hspan : deltaStep 2 f ∈ Submodule.span K {ofMvPoly 2 (elemSymSigned 2)})
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 3 f) z i = 0) :
    f = 0 :=
  deg3_eq_zero_of_four_blocks (defectEvenLinearMap K 3)
    (defectEvenLinearMap_actRev4 3) (defectEvenLinearMap_actAnti4 3)
    (fun k : Fin Certs.D3_PP.N0 ↦ symBasisVec 3 false false (Certs.D3_PP.basis.getD k.val []))
    (fun k : Fin Certs.D3_PM.N ↦ symBasisVec 3 false true (Certs.D3_PM.basis.getD k.val []))
    (fun k : Fin Certs.D3_MP.N ↦ symBasisVec 3 true false (Certs.D3_MP.basis.getD k.val []))
    (fun k : Fin Certs.D3_MM.N ↦ symBasisVec 3 true true (Certs.D3_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D3_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D3_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D3_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D3_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 false false (Certs.D3_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 false false (Certs.D3_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 false true (Certs.D3_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 false true (Certs.D3_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 true false (Certs.D3_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 true false (Certs.D3_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 true true (Certs.D3_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 true true (Certs.D3_MM.basis.getD k.val []))
    block_even_injective_withF0Deg3_to_linear
    (block_even_injective_to_linear rfl Certs.D3_PM.basis_nodup_ok Certs.D3_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D3_MP.basis_nodup_ok Certs.D3_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D3_MM.basis_nodup_ok Certs.D3_MM.block_injective)
    (by decide)
    f hspan (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
theorem deg4_ker_delta_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 4 K) (hf : f ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 4 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectEvenLinearMap K 4)
    (defectEvenLinearMap_actRev4 4) (defectEvenLinearMap_actAnti4 4)
    (fun k : Fin Certs.D4_PP.N ↦ symBasisVec 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k : Fin Certs.D4_PM.N ↦ symBasisVec 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k : Fin Certs.D4_MP.N ↦ symBasisVec 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k : Fin Certs.D4_MM.N ↦ symBasisVec 4 true true (Certs.D4_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D4_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D4_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D4_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D4_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false false (Certs.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false true (Certs.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true false (Certs.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true true (Certs.D4_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true true (Certs.D4_MM.basis.getD k.val []))
    (block_even_injective_to_linear rfl Certs.D4_PP.basis_nodup_ok Certs.D4_PP.block_injective)
    (block_even_injective_to_linear rfl Certs.D4_PM.basis_nodup_ok Certs.D4_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D4_MP.basis_nodup_ok Certs.D4_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D4_MM.basis_nodup_ok Certs.D4_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
theorem deg5_ker_delta_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 5 K) (hf : f ∈ LinearMap.ker (deltaStep 4 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 5 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectEvenLinearMap K 5)
    (defectEvenLinearMap_actRev4 5) (defectEvenLinearMap_actAnti4 5)
    (fun k : Fin Certs.D5_PP.N ↦ symBasisVec 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k : Fin Certs.D5_PM.N ↦ symBasisVec 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k : Fin Certs.D5_MP.N ↦ symBasisVec 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k : Fin Certs.D5_MM.N ↦ symBasisVec 5 true true (Certs.D5_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D5_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D5_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D5_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D5_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 false false (Certs.D5_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 false true (Certs.D5_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 true false (Certs.D5_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 5 true true (Certs.D5_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 5 true true (Certs.D5_MM.basis.getD k.val []))
    (block_even_injective_to_linear rfl Certs.D5_PP.basis_nodup_ok Certs.D5_PP.block_injective)
    (block_even_injective_to_linear rfl Certs.D5_PM.basis_nodup_ok Certs.D5_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D5_MP.basis_nodup_ok Certs.D5_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D5_MM.basis_nodup_ok Certs.D5_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
theorem deg6_ker_delta_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 6 K) (hf : f ∈ LinearMap.ker (deltaStep 5 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 6 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectEvenLinearMap K 6)
    (defectEvenLinearMap_actRev4 6) (defectEvenLinearMap_actAnti4 6)
    (fun k : Fin Certs.D6_PP.N ↦ symBasisVec 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k : Fin Certs.D6_PM.N ↦ symBasisVec 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k : Fin Certs.D6_MP.N ↦ symBasisVec 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k : Fin Certs.D6_MM.N ↦ symBasisVec 6 true true (Certs.D6_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D6_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D6_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D6_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D6_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 false false (Certs.D6_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 false true (Certs.D6_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 true false (Certs.D6_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 6 true true (Certs.D6_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 6 true true (Certs.D6_MM.basis.getD k.val []))
    (block_even_injective_to_linear rfl Certs.D6_PP.basis_nodup_ok Certs.D6_PP.block_injective)
    (block_even_injective_to_linear rfl Certs.D6_PM.basis_nodup_ok Certs.D6_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D6_MP.basis_nodup_ok Certs.D6_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D6_MM.basis_nodup_ok Certs.D6_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
theorem deg7_ker_delta_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 7 K) (hf : f ∈ LinearMap.ker (deltaStep 6 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 7 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectEvenLinearMap K 7)
    (defectEvenLinearMap_actRev4 7) (defectEvenLinearMap_actAnti4 7)
    (fun k : Fin Certs.D7_PP.N ↦ symBasisVec 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k : Fin Certs.D7_PM.N ↦ symBasisVec 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k : Fin Certs.D7_MP.N ↦ symBasisVec 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k : Fin Certs.D7_MM.N ↦ symBasisVec 7 true true (Certs.D7_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D7_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D7_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D7_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D7_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 false false (Certs.D7_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 false true (Certs.D7_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 true false (Certs.D7_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 7 true true (Certs.D7_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 7 true true (Certs.D7_MM.basis.getD k.val []))
    (block_even_injective_to_linear rfl Certs.D7_PP.basis_nodup_ok Certs.D7_PP.block_injective)
    (block_even_injective_to_linear rfl Certs.D7_PM.basis_nodup_ok Certs.D7_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D7_MP.basis_nodup_ok Certs.D7_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D7_MM.basis_nodup_ok Certs.D7_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

set_option maxRecDepth 20000 in
theorem deg8_ker_delta_defectEven_injective {K : Type*} [Field K] [CharZero K]
    (f : V 8 K) (hf : f ∈ LinearMap.ker (deltaStep 7 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly 8 f) z i = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectEvenLinearMap K 8)
    (defectEvenLinearMap_actRev4 8) (defectEvenLinearMap_actAnti4 8)
    (fun k : Fin Certs.D8_PP.N ↦ symBasisVec 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k : Fin Certs.D8_PM.N ↦ symBasisVec 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k : Fin Certs.D8_MP.N ↦ symBasisVec 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k : Fin Certs.D8_MM.N ↦ symBasisVec 8 true true (Certs.D8_MM.basis.getD k.val []))
    (sym_ker_all' rfl Certs.D8_PP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D8_PM.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D8_MP.basis_nodup_ok)
    (sym_ker_all' rfl Certs.D8_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 false false (Certs.D8_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 false true (Certs.D8_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 true false (Certs.D8_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 8 true true (Certs.D8_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 8 true true (Certs.D8_MM.basis.getD k.val []))
    (block_even_injective_to_linear rfl Certs.D8_PP.basis_nodup_ok Certs.D8_PP.block_injective)
    (block_even_injective_to_linear rfl Certs.D8_PM.basis_nodup_ok Certs.D8_PM.block_injective)
    (block_even_injective_to_linear rfl Certs.D8_MP.basis_nodup_ok Certs.D8_MP.block_injective)
    (block_even_injective_to_linear rfl Certs.D8_MM.basis_nodup_ok Certs.D8_MM.block_injective)
    (by decide)
    f hf (by ext z i; exact hdef z i)

/-- **Master `defectEven` injectivity (`d ≥ 3`):**
For every `d ≥ 3` over any characteristic-zero field `K`, if `F` is homogeneous squarefree of
degree `d` and `∀ z i, defectEven F z i = 0`, then `F = 0`. -/
theorem defectEven_injective_of_ge_three {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 3 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven F z i = 0) :
    F = 0 := by
  suffices hV : ∀ (n : ℕ), 3 ≤ n → ∀ (f : V n K),
      (∀ (z : InitialData 4 K) (i : Fin 5), defectEven (toMvPoly n f) z i = 0) → f = 0 by
    have hf0 : ofMvPoly d F = 0 := hV d hd (ofMvPoly d F) (by rwa [toMvPoly_ofMvPoly, hF])
    rw [← hF, ← toMvPoly_ofMvPoly, hf0, map_zero]
  intro n
  induction n with
  | zero => intro h3; omega
  | succ m ih =>
    intro h3 f hf
    have hdelta_def : ∀ (z : InitialData 4 K) (i : Fin 5),
        defectEven (toMvPoly m (deltaStep m f)) z i = 0 := by
      intro z i
      rw [toMvPoly_deltaStep]
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      exact defectEven_delta_of_zero hf z i
    by_cases hm2 : m = 2
    · subst hm2
      have hspan : deltaStep 2 f ∈ Submodule.span K {ofMvPoly 2 (elemSymSigned 2)} := by
        obtain ⟨κ, hκ⟩ := ker_defectEven_deg2 (toMvPoly 2 (deltaStep 2 f))
          (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
        rw [Submodule.mem_span_singleton]
        refine ⟨κ, ?_⟩
        have hof := congrArg (ofMvPoly 2) hκ
        rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof
        exact hof.symm
      exact deg3_defectEven_injective f hspan hf
    · have hm3 : 3 ≤ m := by omega
      have hker : deltaStep m f = 0 := ih hm3 (deltaStep m f) hdelta_def
      by_cases hm3' : m = 3
      · subst hm3'; exact deg4_ker_delta_defectEven_injective f (LinearMap.mem_ker.mpr hker) hf
      · by_cases hm4 : m = 4
        · subst hm4; exact deg5_ker_delta_defectEven_injective f (LinearMap.mem_ker.mpr hker) hf
        · by_cases hm5 : m = 5
          · subst hm5; exact deg6_ker_delta_defectEven_injective f (LinearMap.mem_ker.mpr hker) hf
          · by_cases hm6 : m = 6
            · subst hm6; exact deg7_ker_delta_defectEven_injective f (LinearMap.mem_ker.mpr hker) hf
            · by_cases hm7 : m = 7
              · subst hm7; exact deg8_ker_delta_defectEven_injective f (LinearMap.mem_ker.mpr hker) hf
              · by_cases hm15 : m ≤ 15
                · exact deltaStep_injective_of_ge_eight (by omega) hm15 (by simpa [map_zero] using hker)
                · funext ⟨S, hS⟩
                  have hcard : S.card = m + 1 := hS
                  have hle : S.card ≤ 16 := by
                    calc S.card ≤ Fintype.card (Vertex 4) := Finset.card_le_univ S
                      _ = 16 := card_vertex4
                  omega

/-- **Master all-plus injectivity (`d ≥ 4`):**
For every `d ≥ 4` (both even and odd!) over any characteristic-zero field `K`, if `F` is
homogeneous squarefree of degree `d` and `∀ z i, defectPlus F z i = 0`, then `F = 0`. -/
theorem defectPlus_injective_of_ge_four {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 4 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus F z i = 0) :
    F = 0 := by
  rcases Nat.even_or_odd d with heven | hodd
  · have hst : homogSqPart d (signTwist F) = signTwist F := by
      rw [← signTwist_homogSqPart, hF]
    have hdef' := defectEven_signTwist_of_defectPlus_even heven hF hdef
    have h0 := defectEven_injective_of_ge_three (by omega) (signTwist F) hst hdef'
    exact signTwist_injective (by rw [h0, map_zero])
  · have hd5 : 5 ≤ d := by
      rcases hodd with ⟨k, rfl⟩; omega
    exact defectPlus_injective_of_odd_ge_five hd5 hodd F hF hdef

end IntegrableSystems.BHCC.AllDegConstBg
