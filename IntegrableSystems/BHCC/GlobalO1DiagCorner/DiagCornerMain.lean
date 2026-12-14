module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCubicInfrastructure

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairJetBridge
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDeg
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
import IntegrableSystems.BHCC.GlobalO1DiagCorner.DiagCornerE1
import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym
import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Anti
import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg3Anti
import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg3Sym
public import IntegrableSystems.BHCC.GlobalO1.GlobalMain

/-!
# Complete Classification & E1 Exclusion at the Unique Projective Diagonal Corner `r = (1, 1, 1, 1)`

Closes the sole exceptional point `r = (1, 1, 1, 1)` of the projective 3-torus `(Kˣ)³` in O1
Branch I (`GlobalO1.exists_projSegrePair_of_allDegDisc_ne_zero`):

1. **`diag_corner_pair_classification`**: Over any field `K` of characteristic zero, every
   multiaffine pair `(Plo, Pup)` of arbitrary degree `d ≤ 16` with `Plo(0) = Pup(0) = 0`,
   `∇Plo(0) = ∇Pup(0) = (1, ..., 1)`, and `HasFormalCompletionPair Plo Pup` is a 6-level Möbius
   transform of `(QPlus κ, QPlus κ)`:
   `∃ (c : Fin 6 → K) (κ : K), Plo = mobius6Lo c (QPlus κ) ∧ Pup = mobius6Up c (QPlus κ)`.
2. **`not_e1Edge_of_normalized_diagCorner_pair`**: Every irreducible normalized consistent pair
   at `r = (1, 1, 1, 1)` fails `E1Edge`.
3. **`not_isBHCCPoly_of_projSegrePair_allOne`**: No `IsBHCCPoly P` can realize a 6-level affine
   Segre pair at `r = (1, 1, 1, 1)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.ConstBgAllDeg
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

section CertWiring

/-- Degree-four diagonal injectivity, specialized from Branch I. -/
theorem deg4_pair_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart 4 Flo = Flo) (hFup : homogSqPart 4 Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 :=
  diag4 hFlo hFup hdef

/-- Degree-five diagonal injectivity, specialized from Branch I. -/
theorem deg5_pair_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart 5 Flo = Flo) (hFup : homogSqPart 5 Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 :=
  diag5plus (by omega) hFlo hFup hdef

end CertWiring

/-! ## Section 3: Main Classification & E1-Exclusion Theorems at `r = (1, 1, 1, 1)` -/

section MainTheorems

/-- Gradient preservation is checked before specializing the variable type. -/
private theorem normalized_gradient_mobiusVec {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t : σ → R) {P : MvPolynomial σ R} (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    ∀ v, eval 0 (pderiv v (mobiusVec t P)) = 1 := by
  intro v
  rw [eval_zero_pderiv_mobiusVec _ h0 v, hg v]

/-- Transport at the function level keeps the Möbius polynomial opaque to conversion. -/
private theorem normalized_gradient_of_mobius_eq {σ R ι : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (w : σ → ι) (F : (ι → R) → MvPolynomial σ R → MvPolynomial σ R)
    (hF : F = fun c P ↦ mobiusVec (fun v ↦ c (w v)) P)
    (c : ι → R) {P : MvPolynomial σ R} (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    ∀ v, eval 0 (pderiv v (F c P)) = 1 := by
  subst F
  exact normalized_gradient_mobiusVec _ h0 hg

private theorem normalized_gradient_mobius6Lo {R : Type*} [CommRing R]
    (c : Fin 6 → R) {P : MvPolynomial (Vertex 4) R} (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    ∀ v, eval 0 (pderiv v (mobius6Lo c P)) = 1 :=
  normalized_gradient_of_mobius_eq (fun v ↦ (wt4 v).castSucc) mobius6Lo rfl c h0 hg

private theorem normalized_gradient_mobius6Up {R : Type*} [CommRing R]
    (c : Fin 6 → R) {P : MvPolynomial (Vertex 4) R} (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    ∀ v, eval 0 (pderiv v (mobius6Up c P)) = 1 :=
  normalized_gradient_of_mobius_eq (fun v ↦ (wt4 v).succ) mobius6Up rfl c h0 hg

private theorem homogSqPart_QPlus_four {R : Type*} [CommRing R] (κ : R) :
    homogSqPart 4 (QPlus κ) = 0 := by
  unfold QPlus
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Vertex 4) R),
      homogSqPart 4 (∑ r ∈ s, f r) = ∑ r ∈ s, homogSqPart 4 (f r) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [homogSqPart]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogSqPart_add, ih]
  rw [hsum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_right (by omega), mul_zero]

set_option maxRecDepth 200000 in
/-- **Complete Arbitrary-Degree Pair Classification at the Unique Projective Diagonal Corner
`r = (1, 1, 1, 1)` (`d ≤ 16`):**
Every multiaffine pair `(Plo, Pup)` over a field `K` of characteristic zero with
`Plo(0) = Pup(0) = 0`, `∇Plo(0) = ∇Pup(0) = (1, ..., 1)`, and `HasFormalCompletionPair Plo Pup`
is a 6-level Möbius transform of `(QPlus κ, QPlus κ)`! -/
theorem diag_corner_pair_classification {K : Type*} [Field K] [CharZero K]
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hc : HasFormalCompletionPair Plo Pup) :
    ∃ (c : Fin 6 → K) (κ : K),
      Plo = mobius6Lo c (QPlus κ) ∧ Pup = mobius6Up c (QPlus κ) := by
  -- Factor the classification over its independent rigidity statements.
  generalize hSym2_eq : @deg2_sym_eq_zero K inferInstance inferInstance = hSym2
  generalize hAnti2_eq : @deg2_anti_in_W10 K inferInstance inferInstance = hAnti2
  generalize hKill3_eq : @deg3_sym_and_W10_kill K inferInstance inferInstance = hKill3
  generalize hAnti3_eq : @deg3_anti_span_maj2 K inferInstance inferInstance = hAnti3
  generalize hHigh4_eq : @deg4_pair_eq_zero K inferInstance inferInstance = hHigh4
  generalize hHigh5_eq : @diag5plus K inferInstance inferInstance = hHigh5
  generalize hMaj_eq : @maj_coeff_eq_zero_of_deg2_deg4_zero K inferInstance inferInstance = hMaj
  clear hSym2_eq hAnti2_eq hKill3_eq hAnti3_eq hHigh4_eq hHigh5_eq hMaj_eq
  as_aux_lemma =>
    -- Step 1: Construct the exact 6-level Möbius gauge `c : Fin 6 → K` killing the 3 gauge pairs
    -- `{0, 1}, {1, 2}, {3, 5}` on BOTH `Plo'` and `antiPoly Pup'`.
    let v0 := maskToV4 0; let v1 := maskToV4 1; let v2 := maskToV4 2
    let v3 := maskToV4 3; let v5 := maskToV4 5
    let c1 : K := Plo.coeff (sqExp ({v1, v2} : Finset (Vertex 4))) / 2
    let c2 : K := Plo.coeff (sqExp ({v3, v5} : Finset (Vertex 4))) / 2
    let c0 : K := Plo.coeff (sqExp ({v0, v1} : Finset (Vertex 4))) - c1
    let c4 : K := (antiPoly Pup).coeff (sqExp ({v1, v2} : Finset (Vertex 4))) / 2
    let c3 : K := (antiPoly Pup).coeff (sqExp ({v3, v5} : Finset (Vertex 4))) / 2
    let c5 : K := (antiPoly Pup).coeff (sqExp ({v0, v1} : Finset (Vertex 4))) - c4
    let c : Fin 6 → K := ![c0, c1, c2, c3, c4, c5]
    set Plo' := mobius6Lo (-c) Plo
    set Pup' := mobius6Up (-c) Pup
    have hPlo'_ma : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ Plo
    have hPup'_ma : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ Pup
    have hPlo'_0 : eval 0 Plo' = 0 := eval_zero_mobiusVec _ hPlo0
    have hPup'_0 : eval 0 Pup' = 0 := eval_zero_mobiusVec _ hPup0
    have hPlo'_g : ∀ v, eval 0 (pderiv v Plo') = 1 :=
      normalized_gradient_mobius6Lo (-c) hPlo0 hPlog
    have hPup'_g : ∀ v, eval 0 (pderiv v Pup') = 1 :=
      normalized_gradient_mobius6Up (-c) hPup0 hPupg
    have hc' : HasFormalCompletionPair Plo' Pup' :=
      hasFormalCompletionPair_mobius6 (-c) hPlo hPup hc
    -- Verify the 6 gauge-pair cancellations!
    have hwt0 : (wt4 v0).castSucc = (0 : Fin 6) := by decide
    have hwt1 : (wt4 v1).castSucc = (1 : Fin 6) := by decide
    have hwt2 : (wt4 v2).castSucc = (1 : Fin 6) := by decide
    have hwt3 : (wt4 v3).castSucc = (2 : Fin 6) := by decide
    have hwt5 : (wt4 v5).castSucc = (2 : Fin 6) := by decide
    have hawt0 : (wt4 (anti4V v0)).succ = (5 : Fin 6) := by decide
    have hawt1 : (wt4 (anti4V v1)).succ = (4 : Fin 6) := by decide
    have hawt2 : (wt4 (anti4V v2)).succ = (4 : Fin 6) := by decide
    have hawt3 : (wt4 (anti4V v3)).succ = (3 : Fin 6) := by decide
    have hawt5 : (wt4 (anti4V v5)).succ = (3 : Fin 6) := by decide
    have hc0 : c 0 = c0 := rfl
    have hc1 : c 1 = c1 := rfl
    have hc2 : c 2 = c2 := rfl
    have hc3 : c 3 = c3 := rfl
    have hc4 : c 4 = c4 := rfl
    have hc5 : c 5 = c5 := rfl
    have hlo'_01 : Plo'.coeff (sqExp ({v0, v1} : Finset (Vertex 4))) = 0 := by
      rw [show Plo' = mobiusVec (fun v ↦ (-c) (wt4 v).castSucc) Plo from rfl,
          coeff_mobiusVec_pair _ hPlo0 hPlog (by decide : v0 ≠ v1)]
      simp only [hwt0, hwt1, Pi.neg_apply, hc0, hc1, c0, c1]; ring
    have hlo'_12 : Plo'.coeff (sqExp ({v1, v2} : Finset (Vertex 4))) = 0 := by
      rw [show Plo' = mobiusVec (fun v ↦ (-c) (wt4 v).castSucc) Plo from rfl,
          coeff_mobiusVec_pair _ hPlo0 hPlog (by decide : v1 ≠ v2)]
      simp only [hwt1, hwt2, Pi.neg_apply, hc1, c1]; ring
    have hlo'_35 : Plo'.coeff (sqExp ({v3, v5} : Finset (Vertex 4))) = 0 := by
      rw [show Plo' = mobiusVec (fun v ↦ (-c) (wt4 v).castSucc) Plo from rfl,
          coeff_mobiusVec_pair _ hPlo0 hPlog (by decide : v3 ≠ v5)]
      simp only [hwt3, hwt5, Pi.neg_apply, hc2, c2]; ring
    have haup'_01 : (antiPoly Pup').coeff (sqExp ({v0, v1} : Finset (Vertex 4))) = 0 := by
      rw [coeff_antiPoly_sqExp hPup'_ma, Finset.image_insert, Finset.image_singleton,
          show Pup' = mobiusVec (fun v ↦ (-c) (wt4 v).succ) Pup from rfl,
          coeff_mobiusVec_pair _ hPup0 hPupg (fun h ↦ (by decide : v0 ≠ v1) (anti4V_bijective.1 h)),
          ← Finset.image_singleton, ← Finset.image_insert, ← coeff_antiPoly_sqExp hPup]
      simp only [hawt0, hawt1, Pi.neg_apply, hc5, hc4, c5, c4]; ring
    have haup'_12 : (antiPoly Pup').coeff (sqExp ({v1, v2} : Finset (Vertex 4))) = 0 := by
      rw [coeff_antiPoly_sqExp hPup'_ma, Finset.image_insert, Finset.image_singleton,
          show Pup' = mobiusVec (fun v ↦ (-c) (wt4 v).succ) Pup from rfl,
          coeff_mobiusVec_pair _ hPup0 hPupg (fun h ↦ (by decide : v1 ≠ v2) (anti4V_bijective.1 h)),
          ← Finset.image_singleton, ← Finset.image_insert, ← coeff_antiPoly_sqExp hPup]
      simp only [hawt1, hawt2, Pi.neg_apply, hc4, c4]; ring
    have haup'_35 : (antiPoly Pup').coeff (sqExp ({v3, v5} : Finset (Vertex 4))) = 0 := by
      rw [coeff_antiPoly_sqExp hPup'_ma, Finset.image_insert, Finset.image_singleton,
          show Pup' = mobiusVec (fun v ↦ (-c) (wt4 v).succ) Pup from rfl,
          coeff_mobiusVec_pair _ hPup0 hPupg (fun h ↦ (by decide : v3 ≠ v5) (anti4V_bijective.1 h)),
          ← Finset.image_singleton, ← Finset.image_insert, ← coeff_antiPoly_sqExp hPup]
      simp only [hawt3, hawt5, Pi.neg_apply, hc3, c3]; ring
    -- Step 2: Degree-2 antipodal split → symmetric part = 0, antisymmetric part ∈ W_10!
    have hdeg2_def := deg2_pairDefectPlus_zero hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g hc'
    obtain ⟨hdeg2_sym, hdeg2_anti⟩ := (pairDefectPlus_eq_zero_iff_sym_anti _ _).mp hdeg2_def
    set Hlo' := homogSqPart 2 Plo'
    set Hup' := homogSqPart 2 Pup'
    have hHplus_hom : homogSqPart 2 (Hlo' + antiPoly Hup') = Hlo' + antiPoly Hup' := by
      rw [homogSqPart_add, homogSqPart_idemp, homogSqPart_antiPoly (degreeOf_homogSqPart_le_one 2 Pup'), homogSqPart_idemp]
    have hHminus_hom : homogSqPart 2 (Hlo' - antiPoly Hup') = Hlo' - antiPoly Hup' := by
      rw [homogSqPart_sub, homogSqPart_idemp, homogSqPart_antiPoly (degreeOf_homogSqPart_le_one 2 Pup'), homogSqPart_idemp]
    have hHlo_c (S : Finset (Vertex 4)) (hS : S.card = 2) : Hlo'.coeff (sqExp S) = Plo'.coeff (sqExp S) := by
      rw [coeff_homogSqPart_sqExp, ite_eq_left hS]
    have hHaup_c (S : Finset (Vertex 4)) (hS : S.card = 2) : (antiPoly Hup').coeff (sqExp S) = (antiPoly Pup').coeff (sqExp S) := by
      rw [← homogSqPart_antiPoly hPup'_ma, coeff_homogSqPart_sqExp, ite_eq_left hS]
    have hHplus0 : Hlo' + antiPoly Hup' = 0 :=
      hSym2 hHplus_hom hdeg2_sym
        (by rw [show (Hlo' + antiPoly Hup').coeff (sqExp {maskToV4 0, maskToV4 1}) =
              Hlo'.coeff (sqExp {maskToV4 0, maskToV4 1}) + (antiPoly Hup').coeff (sqExp {maskToV4 0, maskToV4 1})
              from Finsupp.add_apply _ _ _,
            hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_01, haup'_01, add_zero])
        (by rw [show (Hlo' + antiPoly Hup').coeff (sqExp {maskToV4 1, maskToV4 2}) =
              Hlo'.coeff (sqExp {maskToV4 1, maskToV4 2}) + (antiPoly Hup').coeff (sqExp {maskToV4 1, maskToV4 2})
              from Finsupp.add_apply _ _ _,
            hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_12, haup'_12, add_zero])
        (by rw [show (Hlo' + antiPoly Hup').coeff (sqExp {maskToV4 3, maskToV4 5}) =
              Hlo'.coeff (sqExp {maskToV4 3, maskToV4 5}) + (antiPoly Hup').coeff (sqExp {maskToV4 3, maskToV4 5})
              from Finsupp.add_apply _ _ _,
            hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_35, haup'_35, add_zero])
    have hHup_eq : Hup' = -antiPoly Hlo' := by
      have h1 : antiPoly Hup' = -Hlo' := eq_neg_of_add_eq_zero_right hHplus0
      have h2 := congrArg antiPoly h1
      rw [antiPoly_invol] at h2
      simpa [antiPoly] using h2
    obtain ⟨t_raw, ht_raw⟩ := hAnti2 hHminus_hom hdeg2_anti
      (by rw [coeff_sub, hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_01, haup'_01, sub_self])
      (by rw [coeff_sub, hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_12, haup'_12, sub_self])
      (by rw [coeff_sub, hHlo_c _ (by decide), hHaup_c _ (by decide), hlo'_35, haup'_35, sub_self])
    let t : Fin 10 → K := fun a ↦ t_raw a / 2
    have hHlo_W10 : Hlo' = ∑ a : Fin 10, C (t a) * w10Poly a := by
      have h2H : C (2 : K) * Hlo' = Hlo' - antiPoly Hup' := by
        have h1 : antiPoly Hup' = -Hlo' := eq_neg_of_add_eq_zero_right hHplus0
        rw [h1, show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring
      rw [ht_raw] at h2H
      have hinv : C (2⁻¹ : K) * (C (2 : K) * Hlo') = Hlo' := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
      rw [← hinv, h2H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
      congr 2; dsimp only [t]; ring
    -- Step 3: Order-3 joint kill of `W_10` (`t = 0`, hence `Hlo' = Hup' = 0`) + symmetric cubic rigidity!
    obtain ⟨ht0, κ, hCplus⟩ := hKill3 hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g hc' t hHlo_W10 hHup_eq
    have hPlo'_2 : homogSqPart 2 Plo' = 0 := by
      change Hlo' = 0; rw [hHlo_W10]; refine Finset.sum_eq_zero fun a _ ↦ by rw [ht0 a, map_zero, zero_mul]
    have hPup'_2 : homogSqPart 2 Pup' = 0 := by
      change Hup' = 0; rw [hHup_eq]; change -antiPoly (homogSqPart 2 Plo') = 0; rw [hPlo'_2]; simp [antiPoly]
    -- Step 4: Degree-3 antisymmetric kernel → `Clo' = κ e_3 + b maj2Lo`, `Cup' = κ e_3 + b maj2Up`!
    have hdeg3_def := deg3_pairDefectPlus_zero_of_deg2_zero hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g hPlo'_2 hPup'_2 hc'
    obtain ⟨_, hdeg3_anti⟩ := (pairDefectPlus_eq_zero_iff_sym_anti _ _).mp hdeg3_def
    have hCminus_hom : homogSqPart 3 (homogSqPart 3 Plo' - antiPoly (homogSqPart 3 Pup')) =
        homogSqPart 3 Plo' - antiPoly (homogSqPart 3 Pup') := by
      rw [homogSqPart_sub, homogSqPart_idemp, homogSqPart_antiPoly (degreeOf_homogSqPart_le_one 3 Pup'), homogSqPart_idemp]
    obtain ⟨b_raw, hb_raw⟩ := hAnti3 hCminus_hom hdeg3_anti
    set b : K := b_raw / 2
    have hCminus : homogSqPart 3 Plo' - antiPoly (homogSqPart 3 Pup') = C (2 * b) * maj2Lo := by
      rw [hb_raw]; congr 2; dsimp only [b]; ring
    have hPlo'_3 : homogSqPart 3 Plo' = C κ * elemSym 3 + C b * maj2Lo := by
      have h2 : C (2 : K) * homogSqPart 3 Plo' = C (2 : K) * (C κ * elemSym 3 + C b * maj2Lo) := by
        have hsum : (homogSqPart 3 Plo' + antiPoly (homogSqPart 3 Pup')) +
            (homogSqPart 3 Plo' - antiPoly (homogSqPart 3 Pup')) = C (2 * κ) * elemSym 3 + C (2 * b) * maj2Lo := by
          rw [hCplus, hCminus]
        have h2eq : C (2 : K) * homogSqPart 3 Plo' = homogSqPart 3 Plo' + homogSqPart 3 Plo' := by
          rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring
        rw [h2eq, show C (2 : K) * (C κ * elemSym 3 + C b * maj2Lo) =
            C (2 * κ) * elemSym 3 + C (2 * b) * maj2Lo by simp only [map_mul]; ring]
        linear_combination hsum
      have hinv : ∀ P : MvPolynomial (Vertex 4) K, C (2⁻¹ : K) * (C (2 : K) * P) = P := fun P ↦ by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
      rw [← hinv (homogSqPart 3 Plo'), h2, hinv]
    have hPup'_3 : homogSqPart 3 Pup' = C κ * elemSym 3 + C b * maj2Up := by
      have hanti_up : antiPoly (homogSqPart 3 Pup') = C κ * elemSym 3 - C b * maj2Lo := by
        have hdiff : (homogSqPart 3 Plo' + antiPoly (homogSqPart 3 Pup')) -
            (homogSqPart 3 Plo' - antiPoly (homogSqPart 3 Pup')) = C (2 * κ) * elemSym 3 - C (2 * b) * maj2Lo := by
          rw [hCplus, hCminus]
        have h2 : C (2 : K) * antiPoly (homogSqPart 3 Pup') = C (2 : K) * (C κ * elemSym 3 - C b * maj2Lo) := by
          have h2eq : C (2 : K) * antiPoly (homogSqPart 3 Pup') = antiPoly (homogSqPart 3 Pup') + antiPoly (homogSqPart 3 Pup') := by
            rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring
          rw [h2eq, show C (2 : K) * (C κ * elemSym 3 - C b * maj2Lo) =
              C (2 * κ) * elemSym 3 - C (2 * b) * maj2Lo by simp only [map_mul]; ring]
          linear_combination hdiff
        have hinv : ∀ P : MvPolynomial (Vertex 4) K, C (2⁻¹ : K) * (C (2 : K) * P) = P := fun P ↦ by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
        rw [← hinv (antiPoly (homogSqPart 3 Pup')), h2, hinv]
      have hanti_e3 : antiPoly (elemSym (n := 4) (R := K) 3) = elemSym 3 := by
        conv_lhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_antiPoly_le_one (degreeOf_elemSym_le_one 3))]
        conv_rhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_elemSym_le_one 3)]
        refine Finset.sum_congr rfl fun S _ ↦ congrArg (C · * _) ?_
        rw [coeff_antiPoly_sqExp (degreeOf_elemSym_le_one 3), coeff_elemSym_sqExp, coeff_elemSym_sqExp,
            Finset.card_image_of_injective _ anti4V_bijective.1]
      have h := congrArg antiPoly hanti_up
      rw [antiPoly_invol] at h
      rw [h]
      simp only [antiPoly, map_sub, map_mul, rename_C]
      change C κ * antiPoly (elemSym 3) - C b * antiPoly maj2Lo = _
      rw [hanti_e3, antiPoly_maj2Lo]; ring
    -- Step 5: Degree-4 pair injectivity → `homogSqPart 4 Plo' = 0 ∧ homogSqPart 4 Pup' = 0`!
    have hdeg4_def := deg4_pairDefectPlus_zero_of_deg2_zero hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g hPlo'_2 hPup'_2 hc'
    obtain ⟨hPlo'_4, hPup'_4⟩ := hHigh4 (homogSqPart_idemp 4 Plo') (homogSqPart_idemp 4 Pup') hdeg4_def
    -- Step 6: Order-5 zero-matrix `MAJ` kill (`-48 b^2 = 0` → `b = 0`)!
    have hb0 : b = 0 := hMaj hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g
      hPlo'_2 hPup'_2 hPlo'_3 hPup'_3 hPlo'_4 hPup'_4 hc'
    rw [hb0, map_zero, zero_mul, add_zero] at hPlo'_3 hPup'_3
    -- Step 7: Strong induction on `k` comparing `(Plo', Pup')` with `(QPlus κ, QPlus κ)` for all `k`!
    have hagree : ∀ k : ℕ, homogSqPart k Plo' = homogSqPart k (QPlus κ) ∧
        homogSqPart k Pup' = homogSqPart k (QPlus κ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind d ih =>
        by_cases hlt5 : d < 5
        · interval_cases d
          · simp only [homogSqPart_zero_deg, hPlo'_0, hPup'_0, eval_zero_QPlus, and_self]
          · have h1 (P : MvPolynomial (Vertex 4) K) (hg : ∀ v, eval 0 (pderiv v P) = 1) :
                homogSqPart 1 P = linPolyPlus := by
              unfold homogSqPart linPolyPlus
              have hsing : (Finset.univ : Finset (Vertex 4)).powersetCard 1 = Finset.univ.image (fun v ↦ {v}) := by
                ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_eq_one,
                  Finset.mem_image, Finset.mem_univ]
                constructor <;> rintro ⟨a, h⟩ <;> exact ⟨a, h.symm⟩
              rw [hsing, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← eval_zero_pderiv_eq_coeff_single, hg v, map_one, one_mul, Finset.prod_singleton]
            rw [homogSqPart_QPlus_one]; exact ⟨h1 Plo' hPlo'_g, h1 Pup' hPup'_g⟩
          · rw [homogSqPart_QPlus_two]; exact ⟨hPlo'_2, hPup'_2⟩
          · rw [homogSqPart_QPlus_three]; exact ⟨hPlo'_3, hPup'_3⟩
          · rw [homogSqPart_QPlus_four]; exact ⟨hPlo'_4, hPup'_4⟩
        · have hd5 : 5 ≤ d := by omega
          have hdef_d := first_diff_pairDefectPlus_zero hPlo'_ma hPup'_ma
            (degreeOf_QPlus_le_one κ) (degreeOf_QPlus_le_one κ)
            hPlo'_0 hPup'_0 (eval_zero_QPlus κ) (eval_zero_QPlus κ)
            hPlo'_g hPup'_g (eval_zero_pderiv_QPlus κ) (eval_zero_pderiv_QPlus κ)
            hc' (hasFormalCompletionPair_QPlus κ) (by omega)
            (fun m hm ↦ (ih m hm).1) (fun m hm ↦ (ih m hm).2)
          have hdiff0 : homogSqPart d (Plo' - QPlus κ) = 0 ∧ homogSqPart d (Pup' - QPlus κ) = 0 :=
            hHigh5 hd5 (homogSqPart_idemp d _) (homogSqPart_idemp d _) hdef_d
          rw [homogSqPart_sub, sub_eq_zero] at hdiff0
          rw [homogSqPart_sub, sub_eq_zero] at hdiff0
          exact hdiff0
    have hPlo'_eq : Plo' = QPlus κ := by
      rw [← sum_homogSqPart_of_multiaffine hPlo'_ma, ← sum_homogSqPart_of_multiaffine (degreeOf_QPlus_le_one κ)]
      exact Finset.sum_congr rfl fun k _ ↦ (hagree k).1
    have hPup'_eq : Pup' = QPlus κ := by
      rw [← sum_homogSqPart_of_multiaffine hPup'_ma, ← sum_homogSqPart_of_multiaffine (degreeOf_QPlus_le_one κ)]
      exact Finset.sum_congr rfl fun k _ ↦ (hagree k).2
    -- Step 8: Invert `mobius6 (-c)` via `mobiusLevel_comp` + `mobiusLevel_zero`!
    refine ⟨c, κ, ?_, ?_⟩
    · have hcomp := mobiusLevel_comp (fun k : Fin 5 ↦ c k.castSucc) (fun k : Fin 5 ↦ (-c) k.castSucc) Plo
      have hsum0 : (fun k : Fin 5 ↦ c k.castSucc) + (fun k : Fin 5 ↦ (-c) k.castSucc) = 0 := by
        funext k; simp
      rw [hsum0, mobiusLevel_zero hPlo] at hcomp
      rw [← hcomp]; exact congrArg (mobius6Lo c) hPlo'_eq
    · have hcomp := mobiusLevel_comp (fun k : Fin 5 ↦ c k.succ) (fun k : Fin 5 ↦ (-c) k.succ) Pup
      have hsum0 : (fun k : Fin 5 ↦ c k.succ) + (fun k : Fin 5 ↦ (-c) k.succ) = 0 := by
        funext k; simp
      rw [hsum0, mobiusLevel_zero hPup] at hcomp
      rw [← hcomp]; exact congrArg (mobius6Up c) hPup'_eq


/-- **E1-Edge Exclusion for Normalized Consistent Pairs at `r = (1, 1, 1, 1)`:**
Over any field `K` of characteristic zero, NO irreducible multiaffine pair `(Plo, Pup)` with
`Plo(0) = Pup(0) = 0`, `∇Plo(0) = ∇Pup(0) = (1, ..., 1)`, and `HasFormalCompletionPair Plo Pup`
can satisfy `E1Edge (polyFn Plo)`! -/
theorem not_e1Edge_of_normalized_diagCorner_pair {K : Type*} [Field K] [CharZero K]
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPloIrr : Irreducible Plo)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hc : HasFormalCompletionPair Plo Pup) :
    ¬ E1Edge (polyFn Plo) := by
  obtain ⟨c, κ, hlo_eq, _⟩ := diag_corner_pair_classification hPlo hPup hPlo0 hPup0 hPlog hPupg hc
  rw [hlo_eq] at hPloIrr ⊢
  exact not_e1Edge_of_mobiusLevel_QPlus (fun k : Fin 5 ↦ c k.castSucc) κ hPloIrr

/-- **Top-Level Branch I Diagonal Corner Exclusion (`r = (1, 1, 1, 1)`):**
Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` of arbitrary
degree `d ≤ 16` can realize a 6-level affine Segre pair at the diagonal corner `r = (1, 1, 1, 1)`! -/
theorem not_isBHCCPoly_of_projSegrePair_allOne {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P)
    (x lam : Fin 6 → K) (cLo cUp : K)
    (hlam : ∀ k, lam k ≠ 0) (hcLo : cLo ≠ 0) (hcUp : cUp ≠ 0)
    (hPlo0 : MvPolynomial.eval 0 (C cLo * AffineCubeConjugacy.substitute
      (fun v ↦ lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩)
      (layerProfileLower x) P) = 0)
    (hPup0 : MvPolynomial.eval 0 (C cUp * AffineCubeConjugacy.substitute
      (fun v ↦ lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩)
      (layerProfileUpper x) P) = 0)
    (hgrad : ∀ v : Vertex 4,
      MvPolynomial.eval 0 (pderiv v (C cLo * AffineCubeConjugacy.substitute
        (fun v ↦ lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩)
        (layerProfileLower x) P)) = segreVec (fun _ ↦ (1 : K)) v ∧
      MvPolynomial.eval 0 (pderiv v (C cUp * AffineCubeConjugacy.substitute
        (fun v ↦ lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩)
        (layerProfileUpper x) P)) = segreVec (fun _ ↦ (1 : K)) v) :
    False := by
  obtain ⟨hCand, hE1⟩ := allDegCandidate_of_isBHCCPoly h
  set scaleLo : Vertex 4 → K := fun v ↦ lam (wt4 v).castSucc
  set scaleUp : Vertex 4 → K := fun v ↦ lam (wt4 v).succ
  set Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
  set Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
  have hseg1 : ∀ v : Vertex 4, segreVec (fun _ ↦ (1 : K)) v = 1 := fun v ↦ by
    unfold segreVec; refine Finset.prod_eq_one fun i _ ↦ by split_ifs <;> rfl
  have hPlog : ∀ v, eval 0 (pderiv v Plo) = 1 := fun v ↦ (hgrad v).1.trans (hseg1 v)
  have hPupg : ∀ v, eval 0 (pderiv v Pup) = 1 := fun v ↦ (hgrad v).2.trans (hseg1 v)
  have hscLo : ∀ v, scaleLo v ≠ 0 := fun v ↦ hlam _
  have hscUp : ∀ v, scaleUp v ≠ 0 := fun v ↦ hlam _
  have hsubIrr : Irreducible (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    hCand.irreducible.map (affineSubstEquiv scaleLo (layerProfileLower x) hscLo).toMulEquiv
  have hsubMA : IsMultiAffine (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    fun v ↦ by rw [degreeOf_substitute_eq_allDeg scaleLo _ hscLo]; exact hCand.multiAffine v
  have hsubFS : FullSupport (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    fun v ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq_allDeg scaleLo _ hscLo]
      exact mem_vars_iff_degreeOf_ne_zero.mp (hCand.fullSupport v)
  have hLoIrr : Irreducible Plo := by
    have hu : Associated Plo (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 cLo⁻¹ (inv_ne_zero hcLo)), ?_⟩
      show Plo * C cLo⁻¹ = AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
      dsimp only [Plo]; rw [mul_comm (C cLo), mul_assoc, ← map_mul, mul_inv_cancel₀ hcLo, map_one, mul_one]
    exact hu.irreducible_iff.mpr hsubIrr
  have hLoMA : ∀ v, Plo.degreeOf v ≤ 1 := isMultiAffine_C_mul cLo hsubMA
  have hUpMA : ∀ v, Pup.degreeOf v ≤ 1 := isMultiAffine_C_mul cUp fun v ↦ by
    rw [degreeOf_substitute_eq_allDeg scaleUp _ hscUp]; exact hCand.multiAffine v
  have hLoE1 : E1Edge (polyFn Plo) :=
    (e1Edge_C_mul_iff hcLo hsubIrr hsubMA hsubFS).mpr
      ((e1Edge_substitute_iff scaleLo (layerProfileLower x) hscLo hCand.irreducible
        hCand.multiAffine hCand.fullSupport).mpr hE1)
  have hfc : HasFormalCompletionPair Plo Pup :=
    hasFormalCompletionPair_of_projSegrePair hCand.multiAffine hCand.consistent
      x lam cLo cUp hlam hcLo hcUp hPlo0 hPup0
      (by rw [hPlog top4V]; exact one_ne_zero)
      (by rw [hPupg top4V]; exact one_ne_zero)
  exact not_e1Edge_of_normalized_diagCorner_pair hLoMA hUpMA hLoIrr hPlo0 hPup0 hPlog hPupg hfc hLoE1

end MainTheorems

end IntegrableSystems.BHCC.GlobalO1DiagCorner

