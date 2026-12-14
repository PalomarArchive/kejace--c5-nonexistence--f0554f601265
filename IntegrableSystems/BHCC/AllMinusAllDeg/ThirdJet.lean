module

public import IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.Deg2
public import IntegrableSystems.BHCC.AllMinusAllDeg.Certs.Deg3

/-!
# Third-jet normal form and degree-3 kernel characterization

Bridges the pure-kernel `ZMod 3` + exact `ℤ` certificates `Certs.Deg2` (`109 × 109`) and
`Certs.Deg3` (`614 × 614`) with `JetBridge` to prove:
1. `ker_defectEval_deg3`: the kernel of `defectEval` on homogeneous squarefree cubics is spanned
   by `elemSymSigned 3`.
2. `allminus_third_jet_normal_form`: for any multiaffine `P` with `P(0) = 0`, `∇P(0) = g4`, and
   formal completions, `∃ t κ, homogSqPart 2 P = C t * M_poly ∧ homogSqPart 3 P = C (t²) * CM_poly + C κ * elemSymSigned 3`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Data
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge

private theorem homogSqPart_two_eq_sum_pairs {K : Type*} [CommRing K]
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
  have hf_ne : ∀ j : Fin 120,
      maskToV4 (allPairs16.getD j.val (0, 0)).1 ≠ maskToV4 (allPairs16.getD j.val (0, 0)).2 := by
    intro j h
    have hlt := allPairs16_lt j
    have := congrArg v4ToMask h
    rw [v4ToMask_maskToV4 _ (by omega), v4ToMask_maskToV4 _ hlt.2] at this
    omega
  have hf_mem : ∀ j : Fin 120, f j ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2 := fun j ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (hf_ne j)⟩
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have h1 := allPairs16_lt j1
    have h2 := allPairs16_lt j2
    set p1 := allPairs16.getD j1.val (0, 0)
    set p2 := allPairs16.getD j2.val (0, 0)
    have hmem : ∀ m < 16, (m = p1.1 ∨ m = p1.2) ↔ (m = p2.1 ∨ m = p2.2) := by
      intro m hm
      have := congrArg (maskToV4 m ∈ ·) heq
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at this
      have hinj : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
        ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
         fun h ↦ h ▸ rfl⟩
      rw [hinj m p1.1 hm (by omega), hinj m p1.2 hm h1.2,
        hinj m p2.1 hm (by omega), hinj m p2.2 hm h2.2] at this
      exact this.to_iff
    have ha1 := (hmem p1.1 (by omega)).mp (Or.inl rfl)
    have hb1 := (hmem p1.2 h1.2).mp (Or.inr rfl)
    have ha2 := (hmem p2.1 (by omega)).mpr (Or.inl rfl)
    have hb2 := (hmem p2.2 h2.2).mpr (Or.inr rfl)
    have hp : p1 = p2 := Prod.ext (by omega) (by omega)
    have hs1 := (pairIndex16_spec j1).1
    have hs2 := (pairIndex16_spec j2).1
    change pairIndex16 p1.1 p1.2 = j1.val at hs1
    change pairIndex16 p2.1 p2.2 = j2.val at hs2
    rw [hp] at hs1
    exact Fin.ext (hs1.symm.trans hs2)
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 2).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ, card_vertex4]
    decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 2 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]
  rw [Finset.prod_pair (hf_ne j)]

private theorem homogSqPart_three_eq_sum_triples {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) :
    homogSqPart 3 P =
      ∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        C (P.coeff (sqExp ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)))) *
          (X (maskToV4 t.1) * X (maskToV4 t.2.1) * X (maskToV4 t.2.2)) := by
  classical
  unfold homogSqPart
  let f : Fin 560 → Finset (Vertex 4) := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    {maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2}
  have hinj_m : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
    ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
     fun h ↦ h ▸ rfl⟩
  have hf_mem : ∀ j : Fin 560, f j ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3 := by
    intro j
    set t := allTriples16.getD j.val (0, 0, 0)
    have hlt : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 16 := allTriples16_lt j
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    change ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)).card = 3
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
        hinj_m t.1 t.2.1 (by omega) (by omega), hinj_m t.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton, hinj_m t.2.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.card_singleton]
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have h1 := allTriples16_lt j1
    have h2 := allTriples16_lt j2
    set t1 := allTriples16.getD j1.val (0, 0, 0)
    set t2 := allTriples16.getD j2.val (0, 0, 0)
    have hmem : ∀ m < 16, (m = t1.1 ∨ m = t1.2.1 ∨ m = t1.2.2) ↔
        (m = t2.1 ∨ m = t2.2.1 ∨ m = t2.2.2) := by
      intro m hm
      have := congrArg (maskToV4 m ∈ ·) heq
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at this
      rw [hinj_m m t1.1 hm (by omega), hinj_m m t1.2.1 hm (by omega), hinj_m m t1.2.2 hm h1.2.2,
        hinj_m m t2.1 hm (by omega), hinj_m m t2.2.1 hm (by omega), hinj_m m t2.2.2 hm h2.2.2] at this
      exact this.to_iff
    have ha1 := (hmem t1.1 (by omega)).mp (Or.inl rfl)
    have hb1 := (hmem t1.2.1 (by omega)).mp (Or.inr (Or.inl rfl))
    have hc1 := (hmem t1.2.2 h1.2.2).mp (Or.inr (Or.inr rfl))
    have ha2 := (hmem t2.1 (by omega)).mpr (Or.inl rfl)
    have hb2 := (hmem t2.2.1 (by omega)).mpr (Or.inr (Or.inl rfl))
    have hc2 := (hmem t2.2.2 h2.2.2).mpr (Or.inr (Or.inr rfl))
    have ht : t1 = t2 := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    exact allTriples16_inj ht
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 3).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ, card_vertex4]
    decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 3 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem j) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set t := allTriples16.getD j.val (0, 0, 0)
  have hlt : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 16 := allTriples16_lt j
  dsimp only [f]
  change C (P.coeff (sqExp ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)))) *
      (∏ v ∈ ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)), X v) = _
  rw [Finset.prod_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
      hinj_m t.1 t.2.1 (by omega) (by omega), hinj_m t.1 t.2.2 (by omega) hlt.2.2]; omega),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton, hinj_m t.2.1 t.2.2 (by omega) hlt.2.2]; omega),
    Finset.prod_singleton, mul_assoc]

private theorem g4MaskZ_cast_eq {K : Type*} [CommRing K] {m : Nat} (hm : m < 16) :
    (g4MaskZ m : K) = g4 (maskToV4 m) := by
  rw [g4MaskZ_eq_g4Z m hm]; simp [g4Z, g4, altSign]

private theorem elemSymSigned_three_eq_sum {K : Type*} [CommRing K] :
    elemSymSigned (n := 4) (R := K) 3 =
      ∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        C ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K) *
          (X (maskToV4 t.1) * X (maskToV4 t.2.1) * X (maskToV4 t.2.2)) := by
  have hhom : homogSqPart 3 (elemSymSigned (n := 4) (R := K) 3) = elemSymSigned 3 := by
    unfold homogSqPart elemSymSigned
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hcoeff : (∑ T ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
        ∏ v ∈ T, (C (altSign K v) * X v)).coeff (sqExp S) = ∏ v ∈ S, altSign K v := by
      rw [coeff_sum]
      rw [Finset.sum_eq_single S]
      · rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_left rfl, mul_one]
      · intro T _ hTS
        rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
      · intro hnot; exact absurd hS hnot
    rw [hcoeff]
  rw [← hhom, homogSqPart_three_eq_sum_triples]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  set t := allTriples16.getD j.val (0, 0, 0)
  have hlt : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 16 := allTriples16_lt j
  have hinj_m : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
    ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
     fun h ↦ h ▸ rfl⟩
  let S : Finset (Vertex 4) := {maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2}
  have hS3 : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
        hinj_m t.1 t.2.1 (by omega) (by omega), hinj_m t.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton, hinj_m t.2.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.card_singleton]
  have hcoeff : (elemSymSigned (n := 4) (R := K) 3).coeff (sqExp S) = ∏ v ∈ S, altSign K v := by
    unfold elemSymSigned
    rw [coeff_sum, Finset.sum_eq_single S]
    · rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_left rfl, mul_one]
    · intro T _ hTS
      rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS3⟩) hnot
  have hval : (elemSymSigned (n := 4) (R := K) 3).coeff (sqExp S) =
      ((g4MaskZ t.1 * g4MaskZ t.2.1 * g4MaskZ t.2.2 : Int) : K) := by
    rw [hcoeff]
    dsimp only [S]
    rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
        hinj_m t.1 t.2.1 (by omega) (by omega), hinj_m t.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.prod_insert (by
        simp only [Finset.mem_singleton, hinj_m t.2.1 t.2.2 (by omega) hlt.2.2]; omega),
      Finset.prod_singleton]
    push_cast
    rw [g4MaskZ_cast_eq (by omega), g4MaskZ_cast_eq (by omega), g4MaskZ_cast_eq hlt.2.2]
    simp only [g4]; ring
  dsimp only [S] at hval
  rw [hval]

/-- Kernel of `defectEval` on homogeneous squarefree cubics is spanned by `elemSymSigned 3`. -/
theorem ker_defectEval_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEval C3 z i = 0) :
    ofMvPoly 3 C3 ∈ Submodule.span K {ofMvPoly 3 (elemSymSigned 3)} := by
  let c : Fin 560 → K := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    C3.coeff (sqExp ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)))
  have hcv : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c j) +
      (∑ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        (defectForcingZ ab.1 ab.2 pt faceIdx : K) * (0 : K)) = 0 := by
    intro pt faceIdx _ h1 h4
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h0 := hdef (initOfPtK K pt) fi
    rw [← hC3, homogSqPart_three_eq_sum_triples, defectEval_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt := allTriples16_lt j
    rw [defectEval_C_mul, ← defectTripleZ_eq_defectEval (by omega) (by omega) hlt.2.2 pt fi]
    dsimp only [c, fi]; ring
  obtain ⟨lam, w, hc_eq, hw_eq⟩ := Certs.Deg3.deg3_kernel c 0 hcv
  -- Since `v = 0`, `R(w) = 0` forces `w = 0` (via pairs `(0, 0)` and `(0, b)` with `m_0 = -2 ≠ 0`)!
  have hm0 : (mobiusU.getD 0 0 : K) = (-2 : K) := by norm_num [mobiusU]
  have hm0ne : (mobiusU.getD 0 0 : K) ≠ 0 := by rw [hm0]; norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hw0 : w ⟨0, by decide⟩ = 0 := by
    have h0 := hw_eq ⟨0, by decide⟩
    have hp0 : allParamPairs11.getD 0 (0, 0) = (0, 0) := rfl
    simp only [Pi.zero_apply, hp0] at h0
    rw [Finset.sum_eq_single ⟨0, by decide⟩] at h0
    · simp only [RBasisZ, beq_self_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_ofNat] at h0
      have h2m0 : (2 : K) * (mobiusU.getD 0 0 : K) ≠ 0 := mul_ne_zero h2ne hm0ne
      exact (mul_eq_zero.mp h0.symm).resolve_right h2m0
    · intro r _ hr
      have hne : (0 == r.val) = false := by simp; exact fun h ↦ hr (Fin.ext h.symm)
      simp [RBasisZ, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_zero : ∀ b : Fin 11, w b = 0 := by
    intro b
    by_cases hb0 : b.val = 0
    · exact (Fin.ext hb0 : b = ⟨0, by decide⟩) ▸ hw0
    · have hb := hw_eq ⟨b.val, by omega⟩
      have hab : allParamPairs11.getD b.val (0, 0) = (0, b.val) := by
        have : ∀ b' : Fin 11, allParamPairs11.getD b'.val (0, 0) = (0, b'.val) := by decide
        exact this b
      simp only [Pi.zero_apply, hab] at hb
      have hne0b : (⟨0, by decide⟩ : Fin 11) ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
      have hpair : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
          w ⟨0, by decide⟩ * (mobiusU.getD b.val 0 : K) + w b * (mobiusU.getD 0 0 : K) := by
        have hsub : ∑ r : Fin 11, w r * (RBasisZ r.val 0 b.val : K) =
            ∑ r ∈ ({⟨0, by decide⟩, b} : Finset (Fin 11)), w r * (RBasisZ r.val 0 b.val : K) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
          have h2 : (0 == r.val) = false := by simp; exact fun h ↦ hr.1 (Fin.ext h.symm)
          have h3 : (b.val == r.val) = false := by simp; exact fun h ↦ hr.2 (Fin.ext h.symm)
          simp [RBasisZ, h1, h2, h3]
        rw [hsub, Finset.sum_pair hne0b]
        have h1 : (0 == b.val) = false := by simp; exact fun h ↦ hb0 h.symm
        have h2 : (b.val == 0) = false := by simp [hb0]
        simp [RBasisZ, h1, h2]
      rw [hpair, hw0, zero_mul, zero_add] at hb
      exact (mul_eq_zero.mp hb.symm).resolve_right hm0ne
  have hC3_eq : C3 = C lam * elemSymSigned 3 := by
    rw [← hC3, homogSqPart_three_eq_sum_triples, elemSymSigned_three_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj := hc_eq j
    simp only [hw_zero, zero_mul, Finset.sum_const_zero, add_zero] at hcj
    change C (c j) * _ = _
    rw [hcj, map_mul, mul_assoc]
  rw [Submodule.mem_span_singleton]
  refine ⟨lam, ?_⟩
  rw [hC3_eq, ← smul_eq_C_mul, map_smul]

/-- **All-minus third-jet normal form (`prop:allminus-third-jet`):**
Over any characteristic-zero field `K`, any multiaffine `P` with `P(0) = 0`, `∇P(0) = g4`, and
formal completions has quadratic and cubic parts of the exact Möbius + group-cubic form. -/
theorem allminus_third_jet_normal_form {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (hc : HasFormalCompletion P) :
    ∃ t κ : K,
      homogSqPart 2 P = C t * M_poly ∧
      homogSqPart 3 P = C (t ^ 2) * CM_poly + C κ * elemSymSigned 3 := by
  let h : Fin 120 → K := fun j ↦
    let pq := allPairs16.getD j.val (0, 0)
    P.coeff (sqExp ({maskToV4 pq.1, maskToV4 pq.2} : Finset (Vertex 4)))
  let c : Fin 560 → K := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0)
    P.coeff (sqExp ({maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2} : Finset (Vertex 4)))
  -- Step 1: Apply Degree 2 certificate to get `h = ∑ u_a H_a`
  have hh_def : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 120,
        let pq := allPairs16.getD j.val (0, 0)
        (defectPairZ pq.1 pq.2 pt faceIdx : K) * h j) = 0 := by
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h2 := deg2_defectEval_zero hP h0 hg hc (initOfPtK K pt) fi
    rw [homogSqPart_two_eq_sum_pairs, defectEval_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt := allPairs16_lt j
    rw [defectEval_C_mul, ← defectPairZ_eq_defectEval (by omega) hlt.2 pt fi]
    dsimp only [h, fi]; ring
  obtain ⟨u, hu⟩ := Certs.Deg2.deg2_kernel h hh_def
  -- Show `homogSqPart 2 P = ∑ a : Fin 11, C (u a) * map Int.castRingHom (HBasisPoly a)`
  have hH_eq : homogSqPart 2 P =
      ∑ a : Fin 11, C (u a) * MvPolynomial.map (Int.castRingHom K) (HBasisPoly a) := by
    rw [homogSqPart_two_eq_sum_pairs]
    have hmap : ∀ a : Fin 11,
        MvPolynomial.map (Int.castRingHom K) (HBasisPoly a) =
        ∑ j : Fin 120,
          let pq := allPairs16.getD j.val (0, 0)
          C ((HBasisZ.getD a.val []).getD j.val 0 : K) * (X (maskToV4 pq.1) * X (maskToV4 pq.2)) := by
      intro a
      unfold HBasisPoly
      simp [map_sum, map_mul, map_X]
    simp_rw [hmap, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change C (h j) * _ = _
    rw [hu j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, mul_assoc]
  -- Step 2: Apply Degree 3 certificate to `(c, v(u))`
  let v : Fin 66 → K := fun k ↦
    u ⟨(allParamPairs11.getD k.val (0, 0)).1, by have := allParamPairs11_lt k; omega⟩ *
    u ⟨(allParamPairs11.getD k.val (0, 0)).2, (allParamPairs11_lt k).2⟩
  have hcv : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      (∑ j : Fin 560,
        let t := allTriples16.getD j.val (0, 0, 0)
        (defectTripleZ t.1 t.2.1 t.2.2 pt faceIdx : K) * c j) +
      (∑ k : Fin 66,
        let ab := allParamPairs11.getD k.val (0, 0)
        (defectForcingZ ab.1 ab.2 pt faceIdx : K) * v k) = 0 := by
    intro pt faceIdx _ h1 h4
    let fi : Fin 5 := ⟨faceIdx, by omega⟩
    have h3 := deg3_joint_defect_zero hP h0 hg hc (initOfPtK K pt) fi
    rw [← h3]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [homogSqPart_three_eq_sum_triples, defectEval_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt := allTriples16_lt j
      rw [defectEval_C_mul, ← defectTripleZ_eq_defectEval (by omega) (by omega) hlt.2.2 pt fi]
      dsimp only [c, fi]; ring
    · rw [hH_eq]
      have hf := deg3Forcing_sum_C_mul_int (R := K) HBasisPoly homogSqPart_two_HBasisPoly u (initOfPt pt) fi
      change _ = deg3Forcing _ (initOfPtK K pt) fi
      rw [show initOfPtK K pt = fun w ↦ (initOfPt pt w : K) from rfl, hf]
      -- Biject `Fin 66` with `{(a, b) : Fin 11 × Fin 11 | a ≤ b}`
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin 11))
        (fun a : Fin 11 ↦ Finset.univ.filter (fun b : Fin 11 ↦ a ≤ b))
        (fun x ↦ u x.1 * u x.2 *
          ((if x.1 = x.2 then deg3ForcingBilin (HBasisPoly x.1) (HBasisPoly x.1) (initOfPt pt) fi
            else deg3ForcingBilin (HBasisPoly x.1) (HBasisPoly x.2) (initOfPt pt) fi +
              deg3ForcingBilin (HBasisPoly x.2) (HBasisPoly x.1) (initOfPt pt) fi : ℤ) : K))]
      let e : Fin 66 → Σ _ : Fin 11, Fin 11 := fun k ↦
        ⟨⟨(allParamPairs11.getD k.val (0, 0)).1, by have := allParamPairs11_lt k; omega⟩,
         ⟨(allParamPairs11.getD k.val (0, 0)).2, (allParamPairs11_lt k).2⟩⟩
      have he_inj : Function.Injective e := by
        have hmono : (allParamPairs11.zip allParamPairs11.tail).all (fun (p1, p2) ↦
            decide (p1.1 * 16 + p1.2 < p2.1 * 16 + p2.2)) = true := rfl
        let key : Fin 66 → Nat := fun k ↦
          let ab := allParamPairs11.getD k.val (0, 0)
          ab.1 * 16 + ab.2
        have hstep1 : ∀ k : Fin 65, key ⟨k.val, by omega⟩ < key ⟨k.val + 1, by omega⟩ := by
          intro k
          have hlt_zip : k.val < (allParamPairs11.zip allParamPairs11.tail).length := by
            rw [List.length_zip, List.length_tail, allParamPairs11_length]; omega
          have hmem := List.all_eq_true.mp hmono _ (List.getElem_mem hlt_zip)
          have h1' : k.val < allParamPairs11.length := by rw [allParamPairs11_length]; omega
          have h2' : k.val + 1 < allParamPairs11.length := by rw [allParamPairs11_length]; omega
          have htail : allParamPairs11.tail[k.val]'(by rw [List.length_tail, allParamPairs11_length]; omega) =
              allParamPairs11[k.val + 1]'h2' := by simp
          simp only [List.getElem_zip, htail] at hmem
          dsimp only [key]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1', Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
          exact of_decide_eq_true hmem
        have hsm : StrictMono key := by
          intro a b hab
          have hstep : ∀ n : Nat, ∀ ha : a.val + n + 1 < 66,
              key a < key ⟨a.val + n + 1, ha⟩ := by
            intro n; induction n with
            | zero => intro ha; exact hstep1 ⟨a.val, by omega⟩
            | succ n ih => intro ha; exact lt_trans (ih (by omega)) (hstep1 ⟨a.val + n + 1, by omega⟩)
          have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hb]; exact hstep (b.val - a.val - 1) (by omega)
        intro k1 k2 heq
        apply hsm.injective
        have h1' := congrArg (fun s : (Σ _ : Fin 11, Fin 11) ↦ s.1.val) heq
        have h2' := congrArg (fun s : (Σ _ : Fin 11, Fin 11) ↦ s.2.val) heq
        dsimp only [e, key] at h1' h2' ⊢
        rw [h1', h2']
      have he_mem : ∀ k : Fin 66, e k ∈ Finset.univ.sigma (fun a : Fin 11 ↦ Finset.univ.filter (fun b : Fin 11 ↦ a ≤ b)) := by
        intro k
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, e, Fin.le_def]
        exact (allParamPairs11_lt k).1
      have he_card : (Finset.univ.image e).card =
          (Finset.univ.sigma (fun a : Fin 11 ↦ Finset.univ.filter (fun b : Fin 11 ↦ a ≤ b))).card := by
        rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]
        decide
      have hbij : Finset.univ.sigma (fun a : Fin 11 ↦ Finset.univ.filter (fun b : Fin 11 ↦ a ≤ b)) =
          Finset.univ.image e :=
        (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact he_mem k) he_card.ge).symm
      rw [hbij, Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [e, v]
      have hfor := congrArg (Int.cast (R := K)) (defectForcingZ_eq_deg3ForcingBilin pt fi
        ⟨(allParamPairs11.getD k.val (0, 0)).1, by have := allParamPairs11_lt k; omega⟩
        ⟨(allParamPairs11.getD k.val (0, 0)).2, (allParamPairs11_lt k).2⟩)
      dsimp only [fi] at hfor ⊢
      rw [hfor]
      split_ifs <;> push_cast <;> ring
  obtain ⟨lam, w, hc_eq, hw_eq⟩ := Certs.Deg3.deg3_kernel c v hcv
  -- Step 3: Veronese algebra!
  obtain ⟨t, lam', hh_form, hc_form⟩ := veronese_normal_form h c u w lam hu hc_eq hw_eq
  refine ⟨t, lam', ?_, ?_⟩
  · -- `homogSqPart 2 P = C t * M_poly`
    rw [homogSqPart_two_eq_sum_pairs]
    have hM : M_poly (R := K) =
        ∑ j : Fin 120,
          let pq := allPairs16.getD j.val (0, 0)
          C ((g4MaskZ pq.1 + g4MaskZ pq.2 : Int) : K) * (X (maskToV4 pq.1) * X (maskToV4 pq.2)) := by
      have hhom : homogSqPart 2 (M_poly (R := K)) = M_poly := by
        unfold homogSqPart M_poly
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        congr 1; congr 1
        rw [coeff_sum, Finset.sum_eq_single S]
        · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
        · intro T _ hTS
          rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
        · intro hnot; exact absurd hS hnot
      rw [← hhom, homogSqPart_two_eq_sum_pairs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      set pq := allPairs16.getD j.val (0, 0)
      have hlt : pq.1 < pq.2 ∧ pq.2 < 16 := allPairs16_lt j
      have hne : maskToV4 pq.1 ≠ maskToV4 pq.2 := fun h ↦ by
        have := congrArg v4ToMask h
        rw [v4ToMask_maskToV4 pq.1 (by omega), v4ToMask_maskToV4 pq.2 hlt.2] at this; omega
      let S : Finset (Vertex 4) := {maskToV4 pq.1, maskToV4 pq.2}
      have hcoeff : (M_poly (R := K)).coeff (sqExp S) = ∑ v ∈ S, g4 v := by
        unfold M_poly
        rw [coeff_sum, Finset.sum_eq_single S]
        · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
        · intro T _ hTS
          rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩) hnot
      have hval : (M_poly (R := K)).coeff (sqExp S) = ((g4MaskZ pq.1 + g4MaskZ pq.2 : Int) : K) := by
        rw [hcoeff]
        dsimp only [S]
        rw [Finset.sum_pair hne]
        push_cast; rw [g4MaskZ_cast_eq (by omega), g4MaskZ_cast_eq hlt.2]
      dsimp only [S] at hval
      rw [hval]
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change C (h j) * _ = _
    rw [hh_form j, map_mul, mul_assoc]
  · -- `homogSqPart 3 P = C (t ^ 2) * CM_poly + C lam' * elemSymSigned 3`
    rw [homogSqPart_three_eq_sum_triples]
    have hCM : CM_poly (R := K) =
        ∑ j : Fin 560,
          let tr := allTriples16.getD j.val (0, 0, 0)
          C ((g4MaskZ tr.1 + g4MaskZ tr.2.1 + g4MaskZ tr.2.2 : Int) : K) *
            (X (maskToV4 tr.1) * X (maskToV4 tr.2.1) * X (maskToV4 tr.2.2)) := by
      have hhom : homogSqPart 3 (CM_poly (R := K)) = CM_poly := by
        unfold homogSqPart CM_poly
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        congr 1; congr 1
        rw [coeff_sum, Finset.sum_eq_single S]
        · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
        · intro T _ hTS
          rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
        · intro hnot; exact absurd hS hnot
      rw [← hhom, homogSqPart_three_eq_sum_triples]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      set tr := allTriples16.getD j.val (0, 0, 0)
      have hlt : tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ tr.2.2 < 16 := allTriples16_lt j
      have hinj_m : ∀ a b, a < 16 → b < 16 → (maskToV4 a = maskToV4 b ↔ a = b) := fun a b ha hb ↦
        ⟨fun h ↦ by have := congrArg v4ToMask h; rwa [v4ToMask_maskToV4 a ha, v4ToMask_maskToV4 b hb] at this,
         fun h ↦ h ▸ rfl⟩
      let S : Finset (Vertex 4) := {maskToV4 tr.1, maskToV4 tr.2.1, maskToV4 tr.2.2}
      have hS3 : S.card = 3 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
            hinj_m tr.1 tr.2.1 (by omega) (by omega), hinj_m tr.1 tr.2.2 (by omega) hlt.2.2]; omega),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton, hinj_m tr.2.1 tr.2.2 (by omega) hlt.2.2]; omega),
          Finset.card_singleton]
      have hcoeff : (CM_poly (R := K)).coeff (sqExp S) = ∑ v ∈ S, g4 v := by
        unfold CM_poly
        rw [coeff_sum, Finset.sum_eq_single S]
        · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
        · intro T _ hTS
          rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hTS (sqExp_injective h)), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS3⟩) hnot
      have hval : (CM_poly (R := K)).coeff (sqExp S) =
          ((g4MaskZ tr.1 + g4MaskZ tr.2.1 + g4MaskZ tr.2.2 : Int) : K) := by
        rw [hcoeff]
        dsimp only [S]
        rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
            hinj_m tr.1 tr.2.1 (by omega) (by omega), hinj_m tr.1 tr.2.2 (by omega) hlt.2.2]; omega),
          Finset.sum_insert (by
            simp only [Finset.mem_singleton, hinj_m tr.2.1 tr.2.2 (by omega) hlt.2.2]; omega),
          Finset.sum_singleton]
        push_cast
        rw [g4MaskZ_cast_eq (by omega), g4MaskZ_cast_eq (by omega), g4MaskZ_cast_eq hlt.2.2]
        ring
      dsimp only [S] at hval
      rw [hval]
    rw [hCM, elemSymSigned_three_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change C (c j) * _ = _
    rw [hc_form j, map_add, map_mul, map_mul]
    ring

end IntegrableSystems.BHCC.AllMinusAllDeg
