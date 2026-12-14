module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairJetBridge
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

/-! ## Section 1: Coordinate reversal `rev4V`, `revPoly`, and polynomial–certificate bridges -/

section RevAndBridges

theorem degreeOf_homogSqPart_le_one_ring {R : Type*} [CommRing R]
    (d : ℕ) (F : MvPolynomial (Vertex 4) R) (v : Vertex 4) :
    (homogSqPart d F).degreeOf v ≤ 1 := by
  unfold homogSqPart
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

theorem homogSqPart_idemp {R : Type*} [CommRing R]
    (d : ℕ) (F : MvPolynomial (Vertex 4) R) :
    homogSqPart d (homogSqPart d F) = homogSqPart d F := by
  unfold homogSqPart
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  change C ((homogSqPart d F).coeff (sqExp S)) * _ = _
  rw [coeff_homogSqPart_sqExp, ite_eq_left hcard]

/-- Coordinate reversal on `Vertex 5`. -/
def rev5V (w : Vertex 5) : Vertex 5 := fun j ↦ w (Fin.rev j)

theorem rev5V_invol (w : Vertex 5) : rev5V (rev5V w) = w := by
  funext j; simp [rev5V]

theorem rev4V_eq_rev (v : Vertex 4) : rev4V v = fun j ↦ v (Fin.rev j) := by
  funext j; revert v j; decide

theorem rev4V_invol (v : Vertex 4) : rev4V (rev4V v) = v := by
  funext j; revert v j; decide

theorem rev4V_bijective : Function.Bijective rev4V :=
  Function.Involutive.bijective rev4V_invol

theorem rev4V_anti4V_comm (v : Vertex 4) : rev4V (anti4V v) = anti4V (rev4V v) := by
  funext j; simp [rev4V, anti4V]

theorem weight_rev4V (v : Vertex 4) : weight (rev4V v) = weight v := by
  revert v; decide

theorem weight_rev5V (w : Vertex 5) : weight (rev5V w) = weight w := by
  revert w; decide

theorem rev5V_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    rev5V (Fin.insertNth i b v) = Fin.insertNth (Fin.rev i) b (rev4V v) := by
  revert i b v; decide

/-- Coordinate-reversal pullback on 4-cube polynomials: `(revPoly F)(X) = F(X ∘ rev4V)`. -/
noncomputable def revPoly {R : Type*} [CommRing R] (F : MvPolynomial (Vertex 4) R) :
    MvPolynomial (Vertex 4) R :=
  rename rev4V F

theorem revPoly_invol {R : Type*} [CommRing R] (F : MvPolynomial (Vertex 4) R) :
    revPoly (revPoly F) = F := by
  unfold revPoly
  rw [rename_rename]
  have hcomp : rev4V ∘ rev4V = id := funext rev4V_invol
  rw [hcomp, rename_id]; rfl

theorem eval_revPoly {R : Type*} [CommRing R] (f : Vertex 4 → R) (F : MvPolynomial (Vertex 4) R) :
    eval f (revPoly F) = eval (f ∘ rev4V) F := by
  simp [revPoly, eval_rename]

theorem revPoly_antiPoly_comm {R : Type*} [CommRing R] (F : MvPolynomial (Vertex 4) R) :
    revPoly (antiPoly F) = antiPoly (revPoly F) := by
  unfold revPoly antiPoly
  rw [rename_rename, rename_rename]
  exact congrArg (fun g ↦ rename g F) (funext rev4V_anti4V_comm)

theorem mapDomain_rev4V_apply (m : Vertex 4 →₀ ℕ) (v : Vertex 4) :
    (m.mapDomain rev4V) (rev4V v) = m v := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hv : v ∈ m.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro a _ hav
      have hne : rev4V a ≠ rev4V v := fun h ↦ hav (rev4V_bijective.1 h)
      simp [hne]
    · intro h; exact absurd hv h
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hav : a ≠ v := fun h ↦ hv (h ▸ ha)
    have hne : rev4V a ≠ rev4V v := fun h ↦ hav (rev4V_bijective.1 h)
    simp [hne]

theorem degreeOf_revPoly_le_one {R : Type*} [CommRing R]
    {F : MvPolynomial (Vertex 4) R} (hF : ∀ v, F.degreeOf v ≤ 1) (v : Vertex 4) :
    (revPoly F).degreeOf v ≤ 1 := by
  unfold revPoly
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (rename rev4V F).coeff m ≠ 0 := mem_support_iff.mp hm
  have hm_eq : m = (m.mapDomain rev4V).mapDomain rev4V := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : rev4V ∘ rev4V = id := funext rev4V_invol
    rw [hcomp, Finsupp.mapDomain_id]
  rw [hm_eq, coeff_rename_mapDomain rev4V rev4V_bijective.1 F] at hne
  have hmem : m.mapDomain rev4V ∈ F.support := mem_support_iff.mpr hne
  have hle := (monomial_le_degreeOf (rev4V v) hmem).trans (hF (rev4V v))
  have hval : (m.mapDomain rev4V) (rev4V v) = m v := mapDomain_rev4V_apply m v
  omega

theorem coeff_revPoly_sqExp {R : Type*} [CommRing R] (F : MvPolynomial (Vertex 4) R)
    (S : Finset (Vertex 4)) :
    (revPoly F).coeff (sqExp S) = F.coeff (sqExp (S.image rev4V)) := by
  have hmap : (sqExp (S.image rev4V)).mapDomain rev4V = sqExp S := by
    ext v
    conv_lhs => rw [← rev4V_invol v]
    rw [mapDomain_rev4V_apply, sqExp_apply, sqExp_apply]
    have hmem : rev4V v ∈ S.image rev4V ↔ v ∈ S := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ rev4V_bijective.1 heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    simp [hmem]
  unfold revPoly
  rw [← hmap, coeff_rename_mapDomain rev4V rev4V_bijective.1 F]

theorem homogSqPart_revPoly {R : Type*} [CommRing R] {F : MvPolynomial (Vertex 4) R}
    (_hF : ∀ v, F.degreeOf v ≤ 1) (d : ℕ) :
    homogSqPart d (revPoly F) = revPoly (homogSqPart d F) := by
  have h1 := degreeOf_homogSqPart_le_one_ring d (revPoly F)
  have h2 := degreeOf_revPoly_le_one (degreeOf_homogSqPart_le_one_ring d F)
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (homogSqPart d (revPoly F)).coeff (sqExp S) =
      (revPoly (homogSqPart d F)).coeff (sqExp S) := by
    rw [coeff_homogSqPart_sqExp, coeff_revPoly_sqExp, coeff_revPoly_sqExp,
        coeff_homogSqPart_sqExp, Finset.card_image_of_injective _ rev4V_bijective.1]
  rw [hc]

theorem linSolPlus_rev5V {R : Type*} [CommRing R] (z : InitialData 4 R) :
    (fun w : Vertex 5 ↦ linSolPlus z (rev5V w)) =
      linSolPlus (fun v : InitialVertex 4 ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.property⟩) := by
  refine linSolPlus_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
  · exact linSolPlus_initial z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.property⟩
  · have hbij : ∑ v : Vertex 4, linSolPlus z (rev5V (Fin.insertNth j false v)) =
        ∑ u : Vertex 4, linSolPlus z (Fin.insertNth (Fin.rev j) false u) := by
      refine Fintype.sum_bijective rev4V rev4V_bijective _ _ fun v ↦ ?_
      rw [rev5V_insertNth]
    rw [hbij, linSolPlus_face]
  · have hbij : ∑ v : Vertex 4, linSolPlus z (rev5V (Fin.insertNth 0 true v)) =
        ∑ u : Vertex 4, linSolPlus z (Fin.insertNth (Fin.rev 0) true u) := by
      refine Fintype.sum_bijective rev4V rev4V_bijective _ _ fun v ↦ ?_
      rw [rev5V_insertNth]
    rw [hbij, linSolPlus_face]

theorem pairDefectPlus_rev {R : Type*} [CommRing R] (Flo Fup : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    pairDefectPlus (revPoly Flo) (revPoly Fup) z i =
      let z' : InitialData 4 R := fun v ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.property⟩
      pairDefectPlus Flo Fup z' (Fin.rev i) - pairDefectPlus Flo Fup z' (Fin.rev 0) := by
  set z' : InitialData 4 R := fun v ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.property⟩
  have hrev := linSolPlus_rev5V z
  have hL (j : Fin 5) : eval (linLowerPlus z j) (revPoly Flo) = eval (linLowerPlus z' (Fin.rev j)) Flo := by
    rw [eval_revPoly]
    refine congrArg (fun f ↦ eval f Flo) (funext fun v ↦ ?_)
    simp only [Function.comp_apply, linLowerPlus]
    have h1 := congrFun hrev (Fin.insertNth (Fin.rev j) false v)
    rw [rev5V_insertNth, Fin.rev_rev] at h1
    exact h1
  have hU (j : Fin 5) : eval (linUpperPlus z j) (revPoly Fup) = eval (linUpperPlus z' (Fin.rev j)) Fup := by
    rw [eval_revPoly]
    refine congrArg (fun f ↦ eval f Fup) (funext fun v ↦ ?_)
    simp only [Function.comp_apply, linUpperPlus]
    have h1 := congrFun hrev (Fin.insertNth (Fin.rev j) true v)
    rw [rev5V_insertNth, Fin.rev_rev] at h1
    exact h1
  unfold pairDefectPlus
  rw [hL i, hL 0, hU i, hU 0]; ring

theorem symDefectPlus_rev_zero {R : Type*} [CommRing R] {F : MvPolynomial (Vertex 4) R}
    (h : ∀ z i, symDefectPlus F z i = 0) :
    ∀ z i, symDefectPlus (revPoly F) z i = 0 := fun z i ↦ by
  unfold symDefectPlus at h ⊢
  rw [← revPoly_antiPoly_comm, pairDefectPlus_rev]
  dsimp only
  rw [h _ (Fin.rev i), h _ (Fin.rev 0), sub_self]

theorem antiDefectPlus_rev_zero {R : Type*} [CommRing R] {F : MvPolynomial (Vertex 4) R}
    (h : ∀ z i, antiDefectPlus F z i = 0) :
    ∀ z i, antiDefectPlus (revPoly F) z i = 0 := fun z i ↦ by
  unfold antiDefectPlus at h ⊢
  have hneg : -(antiPoly (revPoly F)) = revPoly (-antiPoly F) := by
    rw [← revPoly_antiPoly_comm]; exact (map_neg (rename rev4V) (antiPoly F)).symm
  rw [hneg, pairDefectPlus_rev]
  dsimp only
  rw [h _ (Fin.rev i), h _ (Fin.rev 0), sub_self]

theorem g4_rev4V {R : Type*} [CommRing R] (v : Vertex 4) : g4 (R := R) (rev4V v) = g4 v := by
  simp [g4, altSign, weight_rev4V]

theorem g4_anti4V {R : Type*} [CommRing R] (v : Vertex 4) : g4 (R := R) (anti4V v) = g4 v := by
  have hw : weight (anti4V v) + weight v = 4 := by revert v; decide
  have hle : weight v ≤ 4 := by revert v; decide
  simp only [g4, altSign]
  rcases Nat.even_or_odd (weight v) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : Even (weight (anti4V v)) := ⟨2 - k, by omega⟩
    rw [Even.neg_one_pow ⟨k, hk⟩, Even.neg_one_pow h2]
  · have h2 : Odd (weight (anti4V v)) := ⟨1 - k, by omega⟩
    rw [Odd.neg_one_pow ⟨k, hk⟩, Odd.neg_one_pow h2]

theorem g4_maskToV4 {R : Type*} [CommRing R] (u : Fin 16) :
    g4 (R := R) (maskToV4 u.val) = (g4MaskZ u.val : R) := by
  have hpar : ∀ v : Fin 16, (weight (maskToV4 v.val) % 2 == 0) = (g4MaskZ v.val == 1) := by decide
  have hg : g4MaskZ u.val = 1 ∨ g4MaskZ u.val = -1 := by unfold g4MaskZ; split_ifs <;> simp
  have hp := hpar u
  rcases hg with h1 | hm1
  · rw [h1] at hp
    have hev : Even (weight (maskToV4 u.val)) := Nat.even_iff.mpr (beq_iff_eq.mp (by simpa using hp))
    simp [g4, altSign, h1, Even.neg_one_pow hev]
  · rw [hm1] at hp
    have hodd : Odd (weight (maskToV4 u.val)) := by
      rw [Nat.odd_iff]
      have hne : weight (maskToV4 u.val) % 2 ≠ 0 := by
        intro h0; rw [h0] at hp; simp at hp
      omega
    simp [g4, altSign, hm1, Odd.neg_one_pow hodd]

theorem dirDeriv_g4_antiPoly {R : Type*} [CommRing R] {F : MvPolynomial (Vertex 4) R}
    (hF : ∀ v, F.degreeOf v ≤ 1) :
    dirDeriv (g4 (R := R)) (antiPoly F) = antiPoly (dirDeriv (g4 (R := R)) F) := by
  have h1 : ∀ u, (dirDeriv (g4 (R := R)) (antiPoly F)).degreeOf u ≤ 1 := fun u ↦ by
    unfold dirDeriv
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ (degreeOf_C_mul_le _ _ _).trans ?_)
    have hpd : (pderiv v (antiPoly F)).degreeOf u ≤ (antiPoly F).degreeOf u := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (pderiv v (antiPoly F)).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : (antiPoly F).coeff (m + Finsupp.single v 1) ≠ 0 := fun h ↦ hne (by simp [h])
      exact (show m u ≤ (m + Finsupp.single v (1 : ℕ)) u by rw [Finsupp.add_apply]; omega).trans
        (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))
    exact hpd.trans (degreeOf_antiPoly_le_one hF u)
  have hdir_ma : ∀ u, (dirDeriv (g4 (R := R)) F).degreeOf u ≤ 1 := fun u ↦ by
    unfold dirDeriv
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ (degreeOf_C_mul_le _ _ _).trans ?_)
    have hpd : (pderiv v F).degreeOf u ≤ F.degreeOf u := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (pderiv v F).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : F.coeff (m + Finsupp.single v 1) ≠ 0 := fun h ↦ hne (by simp [h])
      exact (show m u ≤ (m + Finsupp.single v (1 : ℕ)) u by rw [Finsupp.add_apply]; omega).trans
        (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))
    exact hpd.trans (hF u)
  have h2 : ∀ u, (antiPoly (dirDeriv (g4 (R := R)) F)).degreeOf u ≤ 1 :=
    degreeOf_antiPoly_le_one hdir_ma
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg (C · * _) ?_
  have hcoeff_dir (P : MvPolynomial (Vertex 4) R) (hP : ∀ v, P.degreeOf v ≤ 1) (U : Finset (Vertex 4)) :
      (dirDeriv (g4 (R := R)) P).coeff (sqExp U) =
        ∑ v : Vertex 4, if v ∈ U then 0 else g4 (R := R) v * P.coeff (sqExp (insert v U)) := by
    unfold dirDeriv; rw [coeff_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_pderiv]
    by_cases hv : v ∈ U
    · rw [ite_eq_left hv]
      have hnot : sqExp U + Finsupp.single v 1 ∉ P.support := fun hm ↦ by
        have := (monomial_le_degreeOf v hm).trans (hP v); simp [sqExp_apply, hv] at this
      rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
    · rw [ite_eq_right hv]
      have hsq : sqExp U + Finsupp.single v 1 = sqExp (insert v U) := by
        ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases huv : u = v <;> simp [huv, Ne.symm, hv]
      rw [hsq, show sqExp U v = 0 by simp [sqExp_apply, hv]]; simp
  rw [hcoeff_dir _ (degreeOf_antiPoly_le_one hF), coeff_antiPoly_sqExp hdir_ma, hcoeff_dir _ hF]
  refine Fintype.sum_bijective anti4V anti4V_bijective _ _ fun v ↦ ?_
  have hmem : anti4V v ∈ T.image anti4V ↔ v ∈ T := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ anti4V_bijective.1 heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv, ite_eq_left (hmem.mpr hv)]
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (hmem.mp h)), g4_anti4V,
        coeff_antiPoly_sqExp hF, Finset.image_insert]

theorem dirDeriv_g4_revPoly {R : Type*} [CommRing R] {F : MvPolynomial (Vertex 4) R}
    (hF : ∀ v, F.degreeOf v ≤ 1) :
    dirDeriv (g4 (R := R)) (revPoly F) = revPoly (dirDeriv (g4 (R := R)) F) := by
  have hdir_ma : ∀ (P : MvPolynomial (Vertex 4) R), (∀ v, P.degreeOf v ≤ 1) →
      ∀ u, (dirDeriv (g4 (R := R)) P).degreeOf u ≤ 1 := fun P hP u ↦ by
    unfold dirDeriv
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun v _ ↦ (degreeOf_C_mul_le _ _ _).trans ?_)
    have hpd : (pderiv v P).degreeOf u ≤ P.degreeOf u := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (pderiv v P).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : P.coeff (m + Finsupp.single v 1) ≠ 0 := fun h ↦ hne (by simp [h])
      exact (show m u ≤ (m + Finsupp.single v (1 : ℕ)) u by rw [Finsupp.add_apply]; omega).trans
        (Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))
    exact hpd.trans (hP u)
  rw [eq_sum_sqExp_of_multiaffine (hdir_ma _ (degreeOf_revPoly_le_one hF)),
      eq_sum_sqExp_of_multiaffine (degreeOf_revPoly_le_one (hdir_ma _ hF))]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg (C · * _) ?_
  have hcoeff_dir (P : MvPolynomial (Vertex 4) R) (hP : ∀ v, P.degreeOf v ≤ 1) (U : Finset (Vertex 4)) :
      (dirDeriv (g4 (R := R)) P).coeff (sqExp U) =
        ∑ v : Vertex 4, if v ∈ U then 0 else g4 (R := R) v * P.coeff (sqExp (insert v U)) := by
    unfold dirDeriv; rw [coeff_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_pderiv]
    by_cases hv : v ∈ U
    · rw [ite_eq_left hv]
      have hnot : sqExp U + Finsupp.single v 1 ∉ P.support := fun hm ↦ by
        have := (monomial_le_degreeOf v hm).trans (hP v); simp [sqExp_apply, hv] at this
      rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
    · rw [ite_eq_right hv]
      have hsq : sqExp U + Finsupp.single v 1 = sqExp (insert v U) := by
        ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases huv : u = v <;> simp [huv, Ne.symm, hv]
      rw [hsq, show sqExp U v = 0 by simp [sqExp_apply, hv]]; simp
  rw [hcoeff_dir _ (degreeOf_revPoly_le_one hF), coeff_revPoly_sqExp, hcoeff_dir _ hF]
  refine Fintype.sum_bijective rev4V rev4V_bijective _ _ fun v ↦ ?_
  have hmem : rev4V v ∈ T.image rev4V ↔ v ∈ T := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ rev4V_bijective.1 heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv, ite_eq_left (hmem.mpr hv)]
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (hmem.mp h)), g4_rev4V,
        coeff_revPoly_sqExp, Finset.image_insert]

/-! ### Bitmask and `revMask4Set` bridges -/

theorem revMask4_lt16 (u : Fin 16) : revMask4 u.val < 16 := by revert u; decide
theorem revMask4_invol (u : Fin 16) : revMask4 (revMask4 u.val) = u.val := by revert u; decide
theorem maskToV4_revMask4 (u : Fin 16) : maskToV4 (revMask4 u.val) = rev4V (maskToV4 u.val) := by
  revert u; decide
theorem vtxBit_maskToV4 (u : Fin 16) : (QuadricCert.vtxBit (maskToV4 u.val)).val = u.val := by
  revert u; decide
theorem maskToV4_vtxBit (v : Vertex 4) : maskToV4 (QuadricCert.vtxBit v).val = v := by
  revert v; decide
theorem vtx_eq_maskToV4 (u : Fin 16) : QuadricCert.vtx u = maskToV4 u.val := by revert u; decide

theorem revMask4Set_testBit (m : Nat) (u : Fin 16) :
    (revMask4Set m).testBit u.val = m.testBit (revMask4 u.val) := by
  unfold revMask4Set
  have hgen : ∀ n ≤ 16,
      ((List.range n).foldl (fun acc v ↦ if m.testBit v then acc ||| (1 <<< revMask4 v) else acc) 0).testBit u.val =
        (decide (revMask4 u.val < n) && m.testBit (revMask4 u.val)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrlt : revMask4 u.val < 16 := revMask4_lt16 u
      have hru_eq : revMask4 n = u.val ↔ n = revMask4 u.val := by
        have hn16 : n < 16 := by omega
        constructor
        · intro h; have := congrArg (fun x ↦ revMask4 x) h
          rw [revMask4_invol ⟨n, hn16⟩] at this; exact this
        · intro h; rw [h, revMask4_invol u]
      by_cases hmn : m.testBit n = true
      · rw [ite_eq_left hmn, Nat.testBit_or, ih (by omega),
            show (1 <<< revMask4 n).testBit u.val = decide (revMask4 n = u.val) by
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]]
        by_cases hne : n = revMask4 u.val
        · subst hne; simp [hmn, revMask4_invol u]
        · have hne' : revMask4 n ≠ u.val := fun h ↦ hne (hru_eq.mp h)
          have hlt_iff : revMask4 u.val < n + 1 ↔ revMask4 u.val < n := by omega
          simp [hne', hlt_iff]
      · rw [ite_eq_right hmn, ih (by omega)]
        by_cases hne : n = revMask4 u.val
        · rw [hne] at hmn
          have hmf : m.testBit (revMask4 u.val) = false := Bool.eq_false_iff.mpr hmn
          simp [hmf]
        · have hlt_iff : revMask4 u.val < n + 1 ↔ revMask4 u.val < n := by omega
          simp [hlt_iff]
  have h16 := hgen 16 le_rfl
  rw [decide_eq_true (revMask4_lt16 u), Bool.true_and] at h16
  exact h16

theorem revMask4Set_lt (m : Nat) : revMask4Set m < 65536 := by
  unfold revMask4Set
  have hgen : ∀ n ≤ 16,
      (List.range n).foldl (fun acc v ↦ if m.testBit v then acc ||| (1 <<< revMask4 v) else acc) 0 < 2 ^ 16 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · refine Nat.or_lt_two_pow (ih (by omega)) ?_
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (revMask4_lt16 ⟨n, by omega⟩)
      · exact ih (by omega)
  exact hgen 16 le_rfl

theorem revMask4Set_invol {m : Nat} (hm : m < 65536) : revMask4Set (revMask4Set m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · rw [revMask4Set_testBit _ ⟨k, hk⟩, revMask4Set_testBit _ ⟨revMask4 k, revMask4_lt16 ⟨k, hk⟩⟩,
        revMask4_invol ⟨k, hk⟩]
  · have hge : 16 ≤ k := by omega
    have h1 : (revMask4Set (revMask4Set m)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (revMask4Set_lt _) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge))
    have h2 : m.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge))
    rw [h1, h2]

theorem finsetOfMask_revMask4Set (m : Nat) :
    finsetOfMask (revMask4Set m) = (finsetOfMask m).image rev4V := by
  ext v
  simp only [finsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨maskToV4 (revMask4 u.val), ⟨⟨revMask4 u.val, revMask4_lt16 u⟩, ?_, ?_⟩, ?_⟩
    · rwa [revMask4Set_testBit] at hu
    · exact vtx_eq_maskToV4 _
    · rw [maskToV4_revMask4, rev4V_invol, vtx_eq_maskToV4]
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨⟨revMask4 u.val, revMask4_lt16 u⟩, ?_, ?_⟩
    · rw [revMask4Set_testBit, revMask4_invol u]; exact hu
    · rw [vtx_eq_maskToV4, vtx_eq_maskToV4, maskToV4_revMask4]

theorem maskOf_image_rev4V (S : Finset (Vertex 4)) :
    maskOf (S.image rev4V) = revMask4Set (maskOf S) := by
  have h1 : finsetOfMask (maskOf (S.image rev4V)) = finsetOfMask (revMask4Set (maskOf S)) := by
    rw [finsetOfMask_maskOf, finsetOfMask_revMask4Set, finsetOfMask_maskOf]
  have hlt1 : maskOf (S.image rev4V) < 65536 := by
    have : ∀ U : Finset (Vertex 4), maskOf U < 65536 := fun U ↦ by
      have hsub : maskOf U ≤ ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val := by
        unfold maskOf; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have htot : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = 65535 := by
        have hbij : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = ∑ u : Fin 16, 1 <<< u.val := by
          refine (Fintype.sum_bijective QuadricCert.vtx QuadricCert.vtxEquiv.bijective _ _ fun u ↦ ?_).symm
          simp [QuadricCert.vtxBit_vtx]
        rw [hbij]; decide +kernel
      omega
    exact this _
  have hlt2 : revMask4Set (maskOf S) < 65536 := revMask4Set_lt _
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · have hmem : ∀ a < 65536, a.testBit k = true ↔ QuadricCert.vtx ⟨k, hk⟩ ∈ finsetOfMask a := by
      intro a _; unfold finsetOfMask
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨⟨k, hk⟩, h, rfl⟩
      · rintro ⟨u, hu, heq⟩; have := QuadricCert.vtxEquiv.injective heq; subst this; exact hu
    have hiff : (maskOf (S.image rev4V)).testBit k = true ↔ (revMask4Set (maskOf S)).testBit k = true := by
      rw [hmem _ hlt1, hmem _ hlt2, h1]
    cases hb1 : (maskOf (S.image rev4V)).testBit k <;> cases hb2 : (revMask4Set (maskOf S)).testBit k
    · rfl
    · exfalso; have := hiff.mpr hb2; rw [hb1] at this; exact Bool.noConfusion this
    · exfalso; have := hiff.mp hb1; rw [hb2] at this; exact Bool.noConfusion this
    · rfl
  · have hge : 16 ≤ k := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge))]

theorem maskOf_finsetOfMask {m : Nat} (hm : m < 65536) : maskOf (finsetOfMask m) = m := by
  have hlt : maskOf (finsetOfMask m) < 65536 := by
    have hsub : maskOf (finsetOfMask m) ≤ ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val := by
      unfold maskOf; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have htot : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = 65535 := by
      have hbij : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = ∑ u : Fin 16, 1 <<< u.val := by
        refine (Fintype.sum_bijective QuadricCert.vtx QuadricCert.vtxEquiv.bijective _ _ fun u ↦ ?_).symm
        simp [QuadricCert.vtxBit_vtx]
      rw [hbij]; decide +kernel
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · have hmem : ∀ a < 65536, a.testBit k = true ↔ QuadricCert.vtx ⟨k, hk⟩ ∈ finsetOfMask a := by
      intro a _; unfold finsetOfMask
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨⟨k, hk⟩, h, rfl⟩
      · rintro ⟨u, hu, heq⟩; have := QuadricCert.vtxEquiv.injective heq; subst this; exact hu
    have hiff : (maskOf (finsetOfMask m)).testBit k = true ↔ m.testBit k = true := by
      rw [hmem _ hlt, hmem _ hm, finsetOfMask_maskOf]
    cases hb1 : (maskOf (finsetOfMask m)).testBit k <;> cases hb2 : m.testBit k
    · rfl
    · exfalso; have := hiff.mpr hb2; rw [hb1] at this; exact Bool.noConfusion this
    · exfalso; have := hiff.mp hb1; rw [hb2] at this; exact Bool.noConfusion this
    · rfl
  · have hge : 16 ≤ k := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge))]

theorem maskOf_lt_65536 (S : Finset (Vertex 4)) : maskOf S < 65536 := by
  have hsub : maskOf S ≤ ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val := by
    unfold maskOf; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have htot : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = 65535 := by
    have hbij : ∑ v : Vertex 4, 1 <<< (QuadricCert.vtxBit v).val = ∑ u : Fin 16, 1 <<< u.val := by
      refine (Fintype.sum_bijective QuadricCert.vtx QuadricCert.vtxEquiv.bijective _ _ fun u ↦ ?_).symm
      simp [QuadricCert.vtxBit_vtx]
    rw [hbij]; decide +kernel
  omega

/-- Fast `O(n log 65536)` `Nodup` proof via `IdxTrie.build`! -/
theorem nodup_of_idxTrie_check (mons : List Nat)
    (hok : (mons.zipIdx).all (fun p ↦ IdxTrie.get 16 (IdxTrie.build mons) p.1 == some p.2) = true) :
    mons.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi_mem : (mons[i.val]'i.isLt, i.val) ∈ mons.zipIdx := by
    have h := List.getElem_mem (l := mons.zipIdx) (n := i.val) (by simp [i.isLt])
    simpa [List.getElem_zipIdx] using h
  have hj_mem : (mons[j.val]'j.isLt, j.val) ∈ mons.zipIdx := by
    have h := List.getElem_mem (l := mons.zipIdx) (n := j.val) (by simp [j.isLt])
    simpa [List.getElem_zipIdx] using h
  have hi := beq_iff_eq.mp (List.all_eq_true.mp hok _ hi_mem)
  have hj := beq_iff_eq.mp (List.all_eq_true.mp hok _ hj_mem)
  dsimp only at hij hi hj
  rw [hij] at hi
  exact Fin.ext (Option.some.inj (hi.symm.trans hj))

/-- Evaluate `symDefectPlus F` / `antiDefectPlus F` at `initOfPt pt` as a sum over `S` of degree `d`. -/
theorem pairDefect_homog_initOfPt {K : Type*} [Field K]
    (isAnti : Bool) {d : ℕ} {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart d F = F) (pt : List Int) (i : Fin 5) :
    (if isAnti then antiDefectPlus F (initOfPt pt) i else symDefectPlus F (initOfPt pt) i) =
      ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (pairDefectMaskZ isAnti (maskOf S) pt i.val : K) * F.coeff (sqExp S) := by
  have hev_face (face : List Int) (f : Vertex 4 → K)
      (hf : ∀ u : Fin 16, (face.getD u.val 0 : K) = f (maskToV4 u.val)) :
      eval f F = ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (evalMaskZ (maskOf S) face : K) * F.coeff (sqExp S) := by
    conv_lhs => rw [← hF]
    unfold homogSqPart
    simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [evalMaskZ_eq_prod_finset face hf, finsetOfMask_maskOf, mul_comm]
  have hL (j : Fin 5) : eval (linLowerPlus (initOfPt pt) j) F =
      ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (evalMaskZ (maskOf S) (linLowerPlusFaceZ pt j.val) : K) * F.coeff (sqExp S) :=
    hev_face _ _ (linLowerPlusFaceZ_eq_linLowerPlus pt j)
  have hU (j : Fin 5) : eval (linUpperPlus (initOfPt pt) j) (antiPoly F) =
      ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (evalMaskZ (maskOf S) (antiFaceZ (linUpperPlusFaceZ pt (linLowerPlusTopsZ pt) j.val)) : K) *
          F.coeff (sqExp S) := by
    rw [eval_antiPoly]
    exact hev_face _ _ (antiFaceZ_linUpperPlusFaceZ_eq pt j)
  cases isAnti
  · simp only [Bool.false_eq_true, ↓reduceIte, symDefectPlus, pairDefectPlus]
    rw [hL i, hL 0, hU i, hU 0]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    unfold pairDefectMaskZ; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero]; push_cast; ring
  · simp only [↓reduceIte, antiDefectPlus, pairDefectPlus, map_neg]
    rw [hL i, hL 0, hU i, hU 0]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    unfold pairDefectMaskZ; simp only [↓reduceIte, Fin.val_zero]; push_cast; ring

/-- Collapse a sum over `S` of degree `d` into a `rev4`-orbit sum over `mons`! -/
theorem sum_revOrbit_collapse {K : Type*} [Field K] [CharZero K]
    (isAnti isOdd : Bool) {d N : ℕ} {mons : List Nat}
    (hN : mons.length = N) (hMlt : ∀ m ∈ mons, m < 65536) (hMnd : mons.Nodup)
    (hMle : ∀ m ∈ mons, m ≤ revMask4Set m)
    (hMcard : ∀ m ∈ mons, (finsetOfMask m).card = d)
    {F : MvPolynomial (Vertex 4) K}
    (hFrev : revPoly F = if isOdd then -F else F)
    (hsupp : ∀ S : Finset (Vertex 4), S.card = d → F.coeff (sqExp S) ≠ 0 →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons)
    (pt : List Int) (faceIdx : Nat) :
    ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard d,
        (pairDefectMaskZ isAnti (maskOf S) pt faceIdx : K) * F.coeff (sqExp S) =
      ∑ k : Fin N,
        (pairDefectRevMaskZ isAnti isOdd (mons.getD k.val 0) pt faceIdx : K) *
          F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) := by
  have hrev_coeff : ∀ S : Finset (Vertex 4),
      F.coeff (sqExp (S.image rev4V)) = if isOdd then -F.coeff (sqExp S) else F.coeff (sqExp S) := fun S ↦ by
    rw [← coeff_revPoly_sqExp, hFrev]; cases isOdd <;> simp
  have hterm_eq : ∀ k : Fin N,
      let m := mons.getD k.val 0
      (pairDefectRevMaskZ isAnti isOdd m pt faceIdx : K) * F.coeff (sqExp (finsetOfMask m)) =
        ∑ S ∈ ((Finset.univ : Finset (Vertex 4)).powersetCard d).filter
            (fun S ↦ min (maskOf S) (revMask4Set (maskOf S)) = m),
          (pairDefectMaskZ isAnti (maskOf S) pt faceIdx : K) * F.coeff (sqExp S) := by
    intro k
    have hk : k.val < mons.length := hN.symm ▸ k.isLt
    set m := mons.getD k.val 0
    have hm_mem : m ∈ mons := by
      have := List.getElem_mem hk
      rwa [show m = mons[k.val]'hk by simp [m, List.getD_eq_getElem?_getD, hk]]
    have hm_lt : m < 65536 := hMlt m hm_mem
    have hm_le : m ≤ revMask4Set m := hMle m hm_mem
    have hS1d : (finsetOfMask m).card = d := hMcard m hm_mem
    set S1 := finsetOfMask m
    set S2 := finsetOfMask (revMask4Set m)
    have hS2_eq : S2 = S1.image rev4V := finsetOfMask_revMask4Set m
    have hm1 : maskOf S1 = m := maskOf_finsetOfMask hm_lt
    have hm2 : maskOf S2 = revMask4Set m := maskOf_finsetOfMask (revMask4Set_lt m)
    have hrev2 : revMask4Set (revMask4Set m) = m := revMask4Set_invol hm_lt
    have hcard_eq : S2.card = S1.card := by
      rw [hS2_eq, Finset.card_image_of_injective _ rev4V_bijective.1]
    have hfilt : ((Finset.univ : Finset (Vertex 4)).powersetCard d).filter
        (fun S ↦ min (maskOf S) (revMask4Set (maskOf S)) = m) = {S1, S2} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmin⟩
        rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
        · left; rw [h] at hmin; rw [← finsetOfMask_maskOf S, hmin]
        · right; rw [h] at hmin
          have h1 : maskOf S = revMask4Set m := by
            rw [← revMask4Set_invol (maskOf_lt_65536 S), hmin]
          rw [← finsetOfMask_maskOf S, h1]
      · rintro (rfl | rfl)
        · exact ⟨hS1d, by rw [hm1, min_eq_left hm_le]⟩
        · exact ⟨hcard_eq.trans hS1d, by rw [hm2, hrev2, min_eq_right hm_le]⟩
    dsimp only; rw [hfilt]
    by_cases hfix : m = revMask4Set m
    · have hS12 : S1 = S2 := by simp [S1, S2, ← hfix]
      rw [hS12, Finset.pair_eq_singleton, Finset.sum_singleton, hm2, ← hfix]
      have hS12' : finsetOfMask m = S2 := hS12
      rw [hS12']
      cases isOdd
      · unfold pairDefectRevMaskZ pairDefectMaskZ evalRevMaskZ
        cases isAnti <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hfix]
      · have hc0 : F.coeff (sqExp S2) = 0 := by
          have := hrev_coeff S1
          rw [← hS2_eq, hS12] at this
          simp only [↓reduceIte] at this
          have h2 : (2 : K) * F.coeff (sqExp S2) = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        simp [hc0]
    · have hne : S1 ≠ S2 := fun h ↦ hfix (hm1.symm.trans ((congrArg maskOf h).trans hm2))
      rw [Finset.sum_pair hne, hm1, hm2, hS2_eq, hrev_coeff S1]
      unfold pairDefectRevMaskZ pairDefectMaskZ evalRevMaskZ
      cases isOdd <;> cases isAnti
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hfix]; push_cast; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hfix]; push_cast; ring
      · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      · simp only [↓reduceIte]; push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, ← Finset.sum_biUnion]
  · refine (Finset.sum_subset ?_ ?_).symm
    · intro S hS
      obtain ⟨k, _, hSk⟩ := Finset.mem_biUnion.mp hS
      exact (Finset.mem_filter.mp hSk).1
    · intro S hS hnot
      by_contra hnz
      have hc0 : F.coeff (sqExp S) ≠ 0 := fun h ↦ hnz (by rw [h, mul_zero])
      have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
      have hmem := hsupp S hcard hc0
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      apply hnot
      refine Finset.mem_biUnion.mpr ⟨⟨idx, hN ▸ hidx⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hS, ?_⟩⟩
      simpa [List.getD_eq_getElem?_getD, hidx] using heq.symm
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    have hm_eq : mons.getD k1.val 0 = mons.getD k2.val 0 := e1.symm.trans e2
    have hk1 : k1.val < mons.length := hN.symm ▸ k1.isLt
    have hk2 : k2.val < mons.length := hN.symm ▸ k2.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some] at hm_eq
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hMnd).mp hm_eq))

set_option maxRecDepth 20000 in
/-- Collapse `(dirDeriv g4 F).coeff (sqExp (finsetOfMask T)) = 0` into a `deltaCoeffZ` sum over `mons`! -/
theorem delta_revOrbit_collapse {K : Type*} [Field K] [CharZero K]
    (isOdd : Bool) {N : ℕ} {mons : List Nat}
    (hN : mons.length = N) (hMlt : ∀ m ∈ mons, m < 65536) (hMnd : mons.Nodup)
    {F : MvPolynomial (Vertex 4) K}
    (hFma : ∀ v, F.degreeOf v ≤ 1)
    (hFhom : homogSqPart 5 F = F)
    (hFrev : revPoly F = if isOdd then -F else F)
    (hsupp : ∀ S : Finset (Vertex 4), S.card = 5 → F.coeff (sqExp S) ≠ 0 →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons)
    (hdir0 : dirDeriv (g4 (R := K)) F = 0)
    (T : Nat) (hT : T < 65536) :
    ∑ k : Fin N, (deltaCoeffZ isOdd T (mons.getD k.val 0) : K) *
        F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) = 0 := by
  have _ := hMlt
  have hrev_coeff : ∀ S : Finset (Vertex 4),
      F.coeff (sqExp (S.image rev4V)) = if isOdd then -F.coeff (sqExp S) else F.coeff (sqExp S) := fun S ↦ by
    rw [← coeff_revPoly_sqExp, hFrev]; cases isOdd <;> simp
  have hcoeff_dir : (dirDeriv (g4 (R := K)) F).coeff (sqExp (finsetOfMask T)) =
      ∑ v : Vertex 4, if v ∈ finsetOfMask T then 0 else g4 (R := K) v * F.coeff (sqExp (insert v (finsetOfMask T))) := by
    unfold dirDeriv; rw [coeff_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_pderiv]
    by_cases hv : v ∈ finsetOfMask T
    · rw [ite_eq_left hv]
      have hnot : sqExp (finsetOfMask T) + Finsupp.single v 1 ∉ F.support := fun hm ↦ by
        have := (monomial_le_degreeOf v hm).trans (hFma v); simp [sqExp_apply, hv] at this
      rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
    · rw [ite_eq_right hv]
      have hsq : sqExp (finsetOfMask T) + Finsupp.single v 1 = sqExp (insert v (finsetOfMask T)) := by
        ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases huv : u = v <;> simp [huv, Ne.symm, hv]
      rw [hsq, show sqExp (finsetOfMask T) v = 0 by simp [sqExp_apply, hv]]; simp
  have hsum0 : ∑ u : Fin 16,
      (if T.testBit u.val then (0 : K)
       else (g4MaskZ u.val : K) * F.coeff (sqExp (finsetOfMask (T ||| (1 <<< u.val))))) = 0 := by
    have h0 : (dirDeriv (g4 (R := K)) F).coeff (sqExp (finsetOfMask T)) = 0 := by
      rw [hdir0]; simp
    rw [hcoeff_dir] at h0
    refine (Fintype.sum_bijective QuadricCert.vtx QuadricCert.vtxEquiv.bijective _ _ fun u ↦ ?_).trans h0
    have hmem : QuadricCert.vtx u ∈ finsetOfMask T ↔ T.testBit u.val = true := by
      unfold finsetOfMask; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ ↦ QuadricCert.vtxEquiv.injective h ▸ ha, fun h ↦ ⟨u, h, rfl⟩⟩
    by_cases hb : T.testBit u.val = true
    · rw [ite_eq_left hb, ite_eq_left (hmem.mpr hb)]
    · rw [ite_eq_right hb, ite_eq_right (fun h ↦ hb (hmem.mp h)), vtx_eq_maskToV4, g4_maskToV4]
      refine congrArg (fun S ↦ (g4MaskZ u.val : K) * F.coeff (sqExp S)) ?_
      ext v
      simp only [Finset.mem_insert, finsetOfMask, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ⟨a, ha | ha, rfl⟩
        · right; exact ⟨a, ha, rfl⟩
        · left
          have hbit : (1 <<< u.val).testBit a.val = decide (u.val = a.val) := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          rw [hbit] at ha
          have hau : u = a := Fin.ext (of_decide_eq_true ha)
          rw [← hau, vtx_eq_maskToV4]
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · refine ⟨u, Or.inr ?_, vtx_eq_maskToV4 u⟩
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
        · exact ⟨a, Or.inl ha, rfl⟩
  -- Expand `deltaCoeffZ` and swap the two finite sums (`k : Fin N` and `u : Fin 16`)!
  rw [← hsum0]
  have hswap : ∑ k : Fin N, (deltaCoeffZ isOdd T (mons.getD k.val 0) : K) *
        F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) =
      ∑ u : Fin 16, ∑ k : Fin N,
        (if T.testBit u.val then (0 : K)
         else
           let S := T ||| (1 <<< u.val)
           let Sr := revMask4Set S
           if min S Sr = mons.getD k.val 0 then
             ((if isOdd then (if S = Sr then 0 else if S < Sr then g4MaskZ u.val else -g4MaskZ u.val)
               else g4MaskZ u.val : Int) : K) * F.coeff (sqExp (finsetOfMask (mons.getD k.val 0)))
           else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold deltaCoeffZ
    rw [Int.cast_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hb : T.testBit u.val = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hb : T.testBit u.val = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    set S := T ||| (1 <<< u.val)
    set Sr := revMask4Set S
    have hS_lt : S < 65536 := Nat.or_lt_two_pow (show T < 2 ^ 16 from hT)
      (show (1 <<< u.val) < 2 ^ 16 by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) u.isLt)
    have hSr_lt : Sr < 65536 := revMask4Set_lt S
    have hmin_lt : min S Sr < 65536 := lt_of_le_of_lt (min_le_left S Sr) hS_lt
    by_cases hcard5 : (finsetOfMask S).card = 5
    · by_cases hmem : min S Sr ∈ mons
      · obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        have hidxN : idx < N := hN ▸ hidx
        have hget_idx : mons.getD idx 0 = min S Sr := by
          simpa [List.getD_eq_getElem?_getD, hidx] using heq
        rw [Finset.sum_eq_single ⟨idx, hidxN⟩]
        · rw [ite_eq_left hget_idx.symm, hget_idx]
          have hS_img : finsetOfMask Sr = (finsetOfMask S).image rev4V := finsetOfMask_revMask4Set S
          cases isOdd
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases min_choice S Sr with hmin | hmin
            · rw [hmin]
            · rw [hmin, hS_img, hrev_coeff (finsetOfMask S)]; simp
          · simp only [↓reduceIte]
            by_cases hfix : S = Sr
            · rw [ite_eq_left hfix, Int.cast_zero, zero_mul]
              have hc0 : F.coeff (sqExp (finsetOfMask S)) = 0 := by
                have := hrev_coeff (finsetOfMask S)
                rw [← hS_img, ← hfix] at this; simp only [↓reduceIte] at this
                have h2 : (2 : K) * F.coeff (sqExp (finsetOfMask S)) = 0 := by linear_combination this
                exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
              rw [hc0, mul_zero]
            · rw [ite_eq_right hfix]
              by_cases hlt : S < Sr
              · rw [ite_eq_left hlt, min_eq_left (le_of_lt hlt)]
              · have hgt : Sr < S := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hfix)
                rw [ite_eq_right hlt, min_eq_right (le_of_lt hgt), hS_img, hrev_coeff (finsetOfMask S)]
                simp only [↓reduceIte, Int.cast_neg]; ring
        · intro k _ hkne
          have hk : k.val < mons.length := hN.symm ▸ k.isLt
          have hne_m : min S Sr ≠ mons.getD k.val 0 := by
            intro h
            have h1 : mons[idx]'hidx = mons[k.val]'hk := by
              have h' := hget_idx.trans h
              simpa [List.getD_eq_getElem?_getD, hidx, hk] using h'
            exact hkne (Fin.ext ((List.Nodup.getElem_inj_iff hMnd).mp h1).symm)
          rw [ite_eq_right hne_m]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hc0 : F.coeff (sqExp (finsetOfMask S)) = 0 := by
          by_contra hnz
          have hm := hsupp (finsetOfMask S) hcard5 hnz
          rw [maskOf_finsetOfMask hS_lt] at hm
          exact hmem hm
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : k.val < mons.length := hN.symm ▸ k.isLt
        have hne_m : min S Sr ≠ mons.getD k.val 0 := fun h ↦ hmem (by
          rw [h]; have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk])
        rw [ite_eq_right hne_m]
    · -- `(finsetOfMask S).card ≠ 5`: both sides are 0 because `homogSqPart 5 F = F`!
      have hc0 : F.coeff (sqExp (finsetOfMask S)) = 0 := by
        rw [← hFhom, coeff_homogSqPart_sqExp, ite_eq_right hcard5]
      rw [hc0, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hmin : min S Sr = mons.getD k.val 0
      · rw [ite_eq_left hmin]
        have hcard_min : (finsetOfMask (min S Sr)).card ≠ 5 := by
          rcases min_choice S Sr with h | h
          · rw [h]; exact hcard5
          · rw [h, finsetOfMask_revMask4Set, Finset.card_image_of_injective _ rev4V_bijective.1]; exact hcard5
        have hcm : F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) = 0 := by
          rw [← hmin, ← hFhom, coeff_homogSqPart_sqExp, ite_eq_right hcard_min]
        rw [hcm, mul_zero]
      · rw [ite_eq_right hmin]

end RevAndBridges

/-! ## Section 2: Certificate-Wired Degree-2, 3, 4, 5 Theorems -/

section CertWiring

/-- Helper: `elemSym 3` is in `ker(symDefectPlus)` over any `[Field K] [CharZero K]`. -/
theorem symDefectPlus_elemSym3_zero {K : Type*} [Field K] [CharZero K]
    (z : InitialData 4 K) (i : Fin 5) :
    symDefectPlus (elemSym (n := 4) (R := K) 3) z i = 0 := by
  have hQ := deg3_pairDefectPlus_zero_of_deg2_zero
    (degreeOf_QPlus_le_one (1 : K)) (degreeOf_QPlus_le_one (1 : K))
    (eval_zero_QPlus 1) (eval_zero_QPlus 1)
    (eval_zero_pderiv_QPlus 1) (eval_zero_pderiv_QPlus 1)
    (homogSqPart_QPlus_two 1) (homogSqPart_QPlus_two 1)
    (hasFormalCompletionPair_QPlus 1) z i
  rw [homogSqPart_QPlus_three] at hQ
  simp only [map_one, one_mul] at hQ
  have hanti : antiPoly (elemSym (n := 4) (R := K) 3) = elemSym 3 := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_antiPoly_le_one (degreeOf_elemSym_le_one 3))]
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_elemSym_le_one 3)]
    refine Finset.sum_congr rfl fun S _ ↦ congrArg (C · * _) ?_
    rw [coeff_antiPoly_sqExp (degreeOf_elemSym_le_one 3), coeff_elemSym_sqExp, coeff_elemSym_sqExp,
        Finset.card_image_of_injective _ anti4V_bijective.1]
  unfold symDefectPlus
  rwa [hanti]

/-- **Degree-2 Symmetric Rigidity (`117 × 117`):**
If `homogSqPart 2 F = F`, `symDefectPlus F = 0`, and `F` vanishes on the 3 gauge pairs
`(0,1), (1,2), (3,5)`, then `F = 0`! -/
theorem deg2_sym_eq_zero {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 2 F = F)
    (hsym : ∀ z i, symDefectPlus F z i = 0)
    (hg0 : F.coeff (sqExp ({maskToV4 0, maskToV4 1} : Finset (Vertex 4))) = 0)
    (hg1 : F.coeff (sqExp ({maskToV4 1, maskToV4 2} : Finset (Vertex 4))) = 0)
    (hg2 : F.coeff (sqExp ({maskToV4 3, maskToV4 5} : Finset (Vertex 4))) = 0) :
    F = 0 := by
  have hM117 : deg2SymMasks.length = 117 := by decide +kernel
  have hMlt : ∀ m ∈ deg2SymMasks, m < 65536 := by
    have hall : deg2SymMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have hMnd : deg2SymMasks.Nodup :=
    nodup_of_idxTrie_check deg2SymMasks (by decide +kernel)
  have hcov_all : ∀ p q : Fin 16, p < q →
      let m := (1 <<< p.val) ||| (1 <<< q.val)
      m = 3 ∨ m = 6 ∨ m = 40 ∨ (IdxTrie.get 16 (IdxTrie.build deg2SymMasks) m).isSome = true := by
    decide +kernel
  have hc_zero : ∀ k : Fin 117, F.coeff (sqExp (finsetOfMask (deg2SymMasks.getD k.val 0))) = 0 := by
    refine plain_monom_injective_of_chunks hM117 Certs.Deg2Sym.colMasks_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg2Sym.brows_ok
      Certs.Deg2Sym.cov_ok Certs.Deg2Sym.allChunks_ok _ ?_
    intro pt faceIdx _ hf1 hf4
    have hi : faceIdx < 5 := by omega
    have h0 := hsym (initOfPt pt) ⟨faceIdx, hi⟩
    rw [show symDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ =
          if false then antiDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ else symDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ from rfl,
        pairDefect_homog_initOfPt false hF pt ⟨faceIdx, hi⟩] at h0
    rw [← h0]
    -- Biject non-gauge 2-subsets with `Fin 117` via `deg2SymMasks`!
    let emb : Fin 117 ↪ Finset (Vertex 4) :=
      ⟨fun k ↦ finsetOfMask (deg2SymMasks.getD k.val 0), fun a b hab ↦ by
        have ha : a.val < deg2SymMasks.length := hM117.symm ▸ a.isLt
        have hb : b.val < deg2SymMasks.length := hM117.symm ▸ b.isLt
        have hma : deg2SymMasks.getD a.val 0 < 65536 := hMlt _ (by have := List.getElem_mem ha; simp [List.getD_eq_getElem?_getD, ha])
        have hmb : deg2SymMasks.getD b.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hb; simp [List.getD_eq_getElem?_getD, hb])
        have heq := congrArg maskOf hab
        rw [maskOf_finsetOfMask hma, maskOf_finsetOfMask hmb] at heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hMnd).mp heq)⟩
    have hMcard : ∀ k : Fin 117, (finsetOfMask (deg2SymMasks.getD k.val 0)).card = 2 := by
      have hall : deg2SymMasks.all (fun m ↦ decide ((finsetOfMask m).card = 2)) = true := by decide +kernel
      intro k; have hk : k.val < deg2SymMasks.length := hM117.symm ▸ k.isLt
      exact of_decide_eq_true (List.all_eq_true.mp hall _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk]))
    have hsub : ∑ k : Fin 117, (pairDefectMaskZ false (deg2SymMasks.getD k.val 0) pt faceIdx : K) *
          F.coeff (sqExp (finsetOfMask (deg2SymMasks.getD k.val 0))) =
        ∑ S ∈ Finset.univ.map emb, (pairDefectMaskZ false (maskOf S) pt faceIdx : K) * F.coeff (sqExp S) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.val < deg2SymMasks.length := hM117.symm ▸ k.isLt
      have hmk : deg2SymMasks.getD k.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk])
      change (pairDefectMaskZ false (deg2SymMasks.getD k.val 0) pt faceIdx : K) * _ =
        (pairDefectMaskZ false (maskOf (finsetOfMask (deg2SymMasks.getD k.val 0))) pt faceIdx : K) * _
      rw [maskOf_finsetOfMask hmk]; rfl
    rw [show Certs.Deg2Sym.isAnti = false from rfl, hsub]
    refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hMcard k⟩
    · have hcard2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v
      have hbuv : bu ≠ bv := fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)
      have hmask_pair : maskOf ({u, v} : Finset (Vertex 4)) = (1 <<< bu.val) ||| (1 <<< bv.val) := by
        have h1 : ∀ a b : Fin 16, a ≠ b → maskOf ({maskToV4 a.val, maskToV4 b.val} : Finset (Vertex 4)) = (1 <<< a.val) ||| (1 <<< b.val) := by decide +kernel
        have := h1 bu bv hbuv
        rwa [maskToV4_vtxBit, maskToV4_vtxBit] at this
      have hlt_or : (bu < bv ∧ maskOf ({u, v} : Finset (Vertex 4)) = (1 <<< bu.val) ||| (1 <<< bv.val)) ∨
          (bv < bu ∧ maskOf ({u, v} : Finset (Vertex 4)) = (1 <<< bv.val) ||| (1 <<< bu.val)) := by
        rcases lt_or_gt_of_ne hbuv with h | h
        · exact Or.inl ⟨h, hmask_pair⟩
        · exact Or.inr ⟨h, by rw [hmask_pair, Nat.or_comm]⟩
      have hcases : maskOf ({u, v} : Finset (Vertex 4)) = 3 ∨
          maskOf ({u, v} : Finset (Vertex 4)) = 6 ∨
          maskOf ({u, v} : Finset (Vertex 4)) = 40 ∨
          (IdxTrie.get 16 (IdxTrie.build deg2SymMasks) (maskOf ({u, v} : Finset (Vertex 4)))).isSome = true := by
        rcases hlt_or with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
        · rw [hm]; exact hcov_all bu bv hlt
        · rw [hm]; exact hcov_all bv bu hlt
      rcases hcases with h3 | h6 | h40 | hsome
      · have hS3 : ({u, v} : Finset (Vertex 4)) = {maskToV4 0, maskToV4 1} := by
          rw [← finsetOfMask_maskOf {u, v}, h3]; decide +kernel
        rw [hS3, hg0, mul_zero]
      · have hS6 : ({u, v} : Finset (Vertex 4)) = {maskToV4 1, maskToV4 2} := by
          rw [← finsetOfMask_maskOf {u, v}, h6]; decide +kernel
        rw [hS6, hg1, mul_zero]
      · have hS40 : ({u, v} : Finset (Vertex 4)) = {maskToV4 3, maskToV4 5} := by
          rw [← finsetOfMask_maskOf {u, v}, h40]; decide +kernel
        rw [hS40, hg2, mul_zero]
      · exfalso; apply hnot
        have hget := IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 {u, v})
        rw [hget] at hsome
        cases hf : (deg2SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v} : Finset (Vertex 4))) with
        | none => rw [hf] at hsome; simp at hsome
        | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpred : p.1 = maskOf ({u, v} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v}) hf)
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
          simp only [List.length_zipIdx] at hidx
          simp only [List.getElem_zipIdx, Nat.zero_add] at heq
          refine Finset.mem_map.mpr ⟨⟨idx, hM117 ▸ hidx⟩, Finset.mem_univ _, ?_⟩
          change finsetOfMask (deg2SymMasks.getD idx 0) = {u, v}
          have hval : deg2SymMasks.getD idx 0 = maskOf ({u, v} : Finset (Vertex 4)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
                show deg2SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
          rw [hval, finsetOfMask_maskOf]
  rw [← hF]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
  set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v
  have hbuv : bu ≠ bv := fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)
  have hmask_pair : maskOf ({u, v} : Finset (Vertex 4)) = (1 <<< bu.val) ||| (1 <<< bv.val) := by
    have h1 : ∀ a b : Fin 16, a ≠ b → maskOf ({maskToV4 a.val, maskToV4 b.val} : Finset (Vertex 4)) = (1 <<< a.val) ||| (1 <<< b.val) := by decide +kernel
    have := h1 bu bv hbuv; rwa [maskToV4_vtxBit, maskToV4_vtxBit] at this
  have hcases : maskOf ({u, v} : Finset (Vertex 4)) = 3 ∨
      maskOf ({u, v} : Finset (Vertex 4)) = 6 ∨
      maskOf ({u, v} : Finset (Vertex 4)) = 40 ∨
      (IdxTrie.get 16 (IdxTrie.build deg2SymMasks) (maskOf ({u, v} : Finset (Vertex 4)))).isSome = true := by
    rcases lt_or_gt_of_ne hbuv with h | h
    · rw [hmask_pair]; exact hcov_all bu bv h
    · rw [hmask_pair, Nat.or_comm]; exact hcov_all bv bu h
  rcases hcases with h3 | h6 | h40 | hsome
  · have hS3 : ({u, v} : Finset (Vertex 4)) = {maskToV4 0, maskToV4 1} := by rw [← finsetOfMask_maskOf {u, v}, h3]; decide +kernel
    rw [hS3, hg0, map_zero, zero_mul]
  · have hS6 : ({u, v} : Finset (Vertex 4)) = {maskToV4 1, maskToV4 2} := by rw [← finsetOfMask_maskOf {u, v}, h6]; decide +kernel
    rw [hS6, hg1, map_zero, zero_mul]
  · have hS40 : ({u, v} : Finset (Vertex 4)) = {maskToV4 3, maskToV4 5} := by rw [← finsetOfMask_maskOf {u, v}, h40]; decide +kernel
    rw [hS40, hg2, map_zero, zero_mul]
  · have hget := IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 {u, v})
    rw [hget] at hsome
    cases hf : (deg2SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v} : Finset (Vertex 4))) with
    | none => rw [hf] at hsome; simp at hsome
    | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred : p.1 = maskOf ({u, v} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v}) hf)
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, Nat.zero_add] at heq
      have hc := hc_zero ⟨idx, hM117 ▸ hidx⟩
      have hval : deg2SymMasks.getD idx 0 = maskOf ({u, v} : Finset (Vertex 4)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
            show deg2SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
      rw [hval, finsetOfMask_maskOf] at hc
      rw [hc, map_zero, zero_mul]

/-- **Degree-2 Antisymmetric Kernel (`W_10`, `107 × 107`):**
If `homogSqPart 2 F = F`, `antiDefectPlus F = 0`, and `F` vanishes on the 3 gauge pairs,
then `F ∈ span_K(w10Poly 0, ..., w10Poly 9)`! -/
theorem deg2_anti_in_W10 {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 2 F = F)
    (hanti : ∀ z i, antiDefectPlus F z i = 0)
    (hg0 : F.coeff (sqExp ({maskToV4 0, maskToV4 1} : Finset (Vertex 4))) = 0)
    (hg1 : F.coeff (sqExp ({maskToV4 1, maskToV4 2} : Finset (Vertex 4))) = 0)
    (hg2 : F.coeff (sqExp ({maskToV4 3, maskToV4 5} : Finset (Vertex 4))) = 0) :
    ∃ t : Fin 10 → K, F = ∑ a : Fin 10, C (t a) * w10Poly a := by
  let pairSet : Fin 120 → Finset (Vertex 4) := fun j ↦
    let pq := allPairs16.getD j.val (0, 0); {maskToV4 pq.1, maskToV4 pq.2}
  have hp_bij : (Finset.univ : Finset (Vertex 4)).powersetCard 2 = Finset.univ.image pairSet ∧
      Function.Injective pairSet := by
    have hlt : ∀ j : Fin 120, (allPairs16.getD j.val (0, 0)).1 < (allPairs16.getD j.val (0, 0)).2 ∧
        (allPairs16.getD j.val (0, 0)).2 < 16 := by decide +kernel
    have hinj_p : ∀ j1 j2 : Fin 120, allPairs16.getD j1.val (0, 0) = allPairs16.getD j2.val (0, 0) → j1 = j2 := by decide +kernel
    have hm_inj : ∀ a b : Fin 16, maskToV4 a.val = maskToV4 b.val → a = b := by decide
    have hpinj : Function.Injective pairSet := by
      intro j1 j2 heq
      have h1 := hlt j1; have h2 := hlt j2
      set p1 := allPairs16.getD j1.val (0, 0); set p2 := allPairs16.getD j2.val (0, 0)
      have hmem : ∀ v, (v = maskToV4 p1.1 ∨ v = maskToV4 p1.2) ↔ (v = maskToV4 p2.1 ∨ v = maskToV4 p2.2) := fun v ↦ by
        have h := congrArg (v ∈ ·) heq; simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at h; exact iff_of_eq h
      have a1 : p1.1 = p2.1 ∨ p1.1 = p2.2 := by
        rcases (hmem (maskToV4 p1.1)).mp (Or.inl rfl) with h | h
        · left; exact congrArg Fin.val (hm_inj ⟨p1.1, by omega⟩ ⟨p2.1, by omega⟩ h)
        · right; exact congrArg Fin.val (hm_inj ⟨p1.1, by omega⟩ ⟨p2.2, h2.2⟩ h)
      have b1 : p1.2 = p2.1 ∨ p1.2 = p2.2 := by
        rcases (hmem (maskToV4 p1.2)).mp (Or.inr rfl) with h | h
        · left; exact congrArg Fin.val (hm_inj ⟨p1.2, h1.2⟩ ⟨p2.1, by omega⟩ h)
        · right; exact congrArg Fin.val (hm_inj ⟨p1.2, h1.2⟩ ⟨p2.2, h2.2⟩ h)
      have a2 : p2.1 = p1.1 ∨ p2.1 = p1.2 := by
        rcases (hmem (maskToV4 p2.1)).mpr (Or.inl rfl) with h | h
        · left; exact congrArg Fin.val (hm_inj ⟨p2.1, by omega⟩ ⟨p1.1, by omega⟩ h)
        · right; exact congrArg Fin.val (hm_inj ⟨p2.1, by omega⟩ ⟨p1.2, h1.2⟩ h)
      have hp_eq : p1 = p2 := by ext <;> omega
      exact hinj_p j1 j2 hp_eq
    have hsub : Finset.univ.image pairSet ⊆ (Finset.univ : Finset (Vertex 4)).powersetCard 2 := by
      intro S hS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
      have h := hlt j
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      change ({maskToV4 (allPairs16.getD j.val (0, 0)).1, maskToV4 (allPairs16.getD j.val (0, 0)).2} : Finset (Vertex 4)).card = 2
      rw [Finset.card_pair (fun heq ↦ by
        have := congrArg Fin.val (hm_inj ⟨(allPairs16.getD j.val (0, 0)).1, by omega⟩ ⟨(allPairs16.getD j.val (0, 0)).2, h.2⟩ heq)
        dsimp only at this; omega)]
    have hcard : (Finset.univ.image pairSet).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 2).card := by
      rw [Finset.card_image_of_injective _ hpinj, Finset.card_fin, Finset.card_powersetCard, Finset.card_univ]; decide
    exact ⟨(Finset.eq_of_subset_of_card_le hsub hcard.ge).symm, hpinj⟩
  let h : Fin 120 → K := fun j ↦ F.coeff (sqExp (pairSet j))
  have hmask_p : ∀ j : Fin 120, maskOf (pairSet j) =
      let pq := allPairs16.getD j.val (0, 0); (1 <<< pq.1) ||| (1 <<< pq.2) := by decide +kernel
  obtain ⟨t, ht⟩ := deg2_anti_kernel_of_chunks Certs.Deg2Anti.colMasks_ok
    (by decide +kernel) (by decide +kernel) Certs.Deg2Anti.brows_ok
    Certs.Deg2Anti.cov_ok Certs.Deg2Anti.allChunks_ok h
    (fun g ↦ by
      fin_cases g
      · exact hg0
      · exact hg1
      · exact hg2)
    (fun pt faceIdx _ hf1 hf4 ↦ by
      have hi : faceIdx < 5 := by omega
      have h0 := hanti (initOfPt pt) ⟨faceIdx, hi⟩
      rw [show antiDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ =
            if true then antiDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ else symDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ from rfl,
          pairDefect_homog_initOfPt true hF pt ⟨faceIdx, hi⟩,
          hp_bij.1, Finset.sum_image (fun a _ b _ heq ↦ hp_bij.2 heq)] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hmask_p j])
  refine ⟨t, ?_⟩
  rw [← hF]; unfold homogSqPart
  rw [hp_bij.1, Finset.sum_image (fun a _ b _ heq ↦ hp_bij.2 heq)]
  have hprod_p : ∀ j : Fin 120, ∏ v ∈ pairSet j, (X v : MvPolynomial (Vertex 4) K) =
      let pq := allPairs16.getD j.val (0, 0); X (maskToV4 pq.1) * X (maskToV4 pq.2) := fun j ↦ by
    have hne : maskToV4 (allPairs16.getD j.val (0, 0)).1 ≠ maskToV4 (allPairs16.getD j.val (0, 0)).2 := by
      have hall : ∀ k : Fin 120, maskToV4 (allPairs16.getD k.val (0, 0)).1 ≠ maskToV4 (allPairs16.getD k.val (0, 0)).2 := by decide +kernel
      exact hall j
    exact Finset.prod_pair hne
  calc ∑ j : Fin 120, C (F.coeff (sqExp (pairSet j))) * ∏ v ∈ pairSet j, X v
      = ∑ j : Fin 120, C (∑ a : Fin 10, t a * ((w10BasisZ.getD a.val []).getD j.val 0 : K)) *
          (let pq := allPairs16.getD j.val (0, 0); X (maskToV4 pq.1) * X (maskToV4 pq.2)) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← hprod_p j]; exact congrArg (C · * _) (ht j)
    _ = ∑ a : Fin 10, C (t a) * w10Poly a := by
        simp only [w10Poly, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinearity of `pairDeg3ForcingBilin` in `(Hlo₁, Hup₁)` and `(Hlo₂, Hup₂)`. -/
theorem pairDeg3ForcingBilin_sum {K : Type*} [CommRing K]
    (t : Fin 10 → K) (z : InitialData 4 K) (i : Fin 5) :
    let Hlo := ∑ a : Fin 10, C (t a) * w10Poly (K := K) a
    pairDeg3ForcingBilin Hlo (-antiPoly Hlo) Hlo (-antiPoly Hlo) z i =
      ∑ a : Fin 10, ∑ b : Fin 10, t a * t b *
        pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) z i := by
  intro Hlo
  have hanti_Hlo : -antiPoly Hlo = ∑ a : Fin 10, C (t a) * (-antiPoly (w10Poly (K := K) a)) := by
    simp only [Hlo, antiPoly, map_sum, map_mul, rename_C, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hbil_left : ∀ (f g : Vertex 4 → K),
      bilinH Hlo f g = ∑ a : Fin 10, t a * bilinH (w10Poly a) f g := fun f g ↦ by
    simp only [Hlo, bilinH, eval_sum, eval_mul, eval_C, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hbil_anti_left : ∀ (f g : Vertex 4 → K),
      bilinH (-antiPoly Hlo) f g = ∑ a : Fin 10, t a * bilinH (-antiPoly (w10Poly a)) f g := fun f g ↦ by
    rw [hanti_Hlo]
    simp only [bilinH, eval_sum, eval_mul, eval_C, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hbil_right : ∀ (a : Fin 10) (f : Vertex 4 → K) (g : Fin 10 → Vertex 4 → K),
      bilinH (w10Poly a) f (fun v ↦ ∑ b : Fin 10, t b * g b v) =
        ∑ b : Fin 10, t b * bilinH (w10Poly a) f (g b) := fun a f g ↦ by
    simp only [bilinH, w10Poly, eval_sum, eval_mul, eval_C, eval_X, Pi.add_apply,
      ← Finset.sum_sub_distrib]
    conv_rhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set c := ((w10BasisZ.getD a.val []).getD j.val 0 : K)
    set p := maskToV4 (allPairs16.getD j.val (0, 0)).1
    set q := maskToV4 (allPairs16.getD j.val (0, 0)).2
    have hterm : c * (f p + ∑ b : Fin 10, t b * g b p) * (f q + ∑ b : Fin 10, t b * g b q) -
        c * f p * f q - c * (∑ b : Fin 10, t b * g b p) * (∑ b : Fin 10, t b * g b q) =
        ∑ b : Fin 10, t b * (c * (f p + g b p) * (f q + g b q) - c * f p * f q - c * g b p * g b q) := by
      have hlhs : c * (f p + ∑ b : Fin 10, t b * g b p) * (f q + ∑ b : Fin 10, t b * g b q) -
          c * f p * f q - c * (∑ b : Fin 10, t b * g b p) * (∑ b : Fin 10, t b * g b q) =
          c * f p * (∑ b : Fin 10, t b * g b q) + c * (∑ b : Fin 10, t b * g b p) * f q := by ring
      rw [hlhs, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    exact hterm
  have hbil_anti_right : ∀ (a : Fin 10) (f : Vertex 4 → K) (g : Fin 10 → Vertex 4 → K),
      bilinH (-antiPoly (w10Poly a)) f (fun v ↦ ∑ b : Fin 10, t b * g b v) =
        ∑ b : Fin 10, t b * bilinH (-antiPoly (w10Poly a)) f (g b) := fun a f g ↦ by
    have hrew : ∀ u v : Vertex 4 → K,
        bilinH (-antiPoly (w10Poly (K := K) a)) u v = -bilinH (w10Poly a) (u ∘ anti4V) (v ∘ anti4V) := fun u v ↦ by
      simp only [bilinH, map_neg, eval_antiPoly]
      have hadd : (u + v) ∘ anti4V = u ∘ anti4V + v ∘ anti4V := rfl
      rw [hadd]; ring
    rw [hrew]
    have hcomp : (fun v ↦ ∑ b : Fin 10, t b * g b v) ∘ anti4V = fun v ↦ ∑ b : Fin 10, t b * (g b ∘ anti4V) v := rfl
    rw [hcomp, hbil_right a (f ∘ anti4V) (fun b ↦ g b ∘ anti4V), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [hrew]; ring
  have hlow2_sum : ∀ j : Fin 5, pairLow2 Hlo z j = ∑ b : Fin 10, t b * pairLow2 (w10Poly b) z j := fun j ↦ by
    simp only [pairLow2, Hlo, eval_sum, eval_mul, eval_C, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hupd_sum : ∀ j : Fin 5,
      Function.update (0 : Vertex 4 → K) top4V (pairLow2 Hlo z j) =
        fun v ↦ ∑ b : Fin 10, t b * Function.update (0 : Vertex 4 → K) top4V (pairLow2 (w10Poly b) z j) v := fun j ↦ by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [hlow2_sum j]
    · simp [Function.update_of_ne hv]
  have hup2_sum : ∀ k : Fin 5,
      pairUp2Face Hlo (-antiPoly Hlo) z k =
        fun v ↦ ∑ b : Fin 10, t b * pairUp2Face (w10Poly b) (-antiPoly (w10Poly b)) z k v := fun k ↦ by
    have hext_sum : ∀ x : Vertex 5, pairExt2 Hlo z x = ∑ b : Fin 10, t b * pairExt2 (w10Poly b) z x := fun x ↦ by
      unfold pairExt2; split_ifs
      · exact hlow2_sum _
      · simp
    funext v; by_cases hv : v = top4V
    · subst hv
      simp only [pairUp2Face, Function.update_self, hanti_Hlo, eval_sum, eval_mul, eval_C, hext_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by
        simp only [Finset.sum_neg_distrib]; ring
    · simp only [pairUp2Face, Function.update_of_ne hv, hext_sum]
  have hL (j : Fin 5) : pairLow3Bilin Hlo Hlo z j =
      ∑ a : Fin 10, ∑ b : Fin 10, t a * t b * pairLow3Bilin (w10Poly a) (w10Poly b) z j := by
    unfold pairLow3Bilin
    rw [hbil_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hupd_sum j, hbil_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hU (k : Fin 5) : pairUp3Bilin Hlo (-antiPoly Hlo) Hlo (-antiPoly Hlo) z k =
      ∑ a : Fin 10, ∑ b : Fin 10, t a * t b *
        pairUp3Bilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) z k := by
    unfold pairUp3Bilin
    rw [hbil_anti_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hup2_sum k, hbil_anti_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  unfold pairDeg3ForcingBilin
  rw [hL i, hL 0, hU i, hU 0]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem finset_triple_perm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} ∧
    ({a, b, c} : Finset α) = {b, a, c} ∧
    ({a, b, c} : Finset α) = {b, c, a} ∧
    ({a, b, c} : Finset α) = {c, a, b} ∧
    ({a, b, c} : Finset α) = {c, b, a} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

set_option maxRecDepth 20000 in
/-- **Order-3 Joint Kill of `W_10` + Symmetric Cubic Rigidity (`614 × 614`):**
Kills all 10 `W_10` Hessian parameters AND proves `homogSqPart 3 Plo + antiPoly (homogSqPart 3 Pup) = C (2a) * e_3`! -/
theorem deg3_sym_and_W10_kill {K : Type*} [Field K] [CharZero K]
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hc : HasFormalCompletionPair Plo Pup)
    (t : Fin 10 → K)
    (hHlo : homogSqPart 2 Plo = ∑ a : Fin 10, C (t a) * w10Poly a)
    (hHup : homogSqPart 2 Pup = -antiPoly (homogSqPart 2 Plo)) :
    (∀ a : Fin 10, t a = 0) ∧
      ∃ a : K, homogSqPart 3 Plo + antiPoly (homogSqPart 3 Pup) = C (2 * a) * elemSym 3 := by
  set Clo := homogSqPart 3 Plo
  set Cup := homogSqPart 3 Pup
  set Cplus := Clo + antiPoly Cup
  have hCplus_hom : homogSqPart 3 Cplus = Cplus := by
    rw [homogSqPart_add, homogSqPart_idemp, homogSqPart_antiPoly (degreeOf_homogSqPart_le_one 3 Pup), homogSqPart_idemp]
  set c012 : K := Cplus.coeff (sqExp ({maskToV4 0, maskToV4 1, maskToV4 2} : Finset (Vertex 4)))
  set Ctilde := Cplus - C c012 * elemSym 3
  have hCtilde_hom : homogSqPart 3 Ctilde = Ctilde := by
    rw [homogSqPart_sub, hCplus_hom, homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_left rfl]
  have hCtilde_012 : Ctilde.coeff (sqExp ({maskToV4 0, maskToV4 1, maskToV4 2} : Finset (Vertex 4))) = 0 := by
    rw [coeff_sub, coeff_C_mul, coeff_elemSym_sqExp, ite_eq_left (by decide), mul_one, sub_self]
  have hM559 : deg3SymMasks.length = 559 := by decide +kernel
  have hMlt : ∀ m ∈ deg3SymMasks, m < 65536 := by
    have hall : deg3SymMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have hMnd : deg3SymMasks.Nodup := nodup_of_idxTrie_check deg3SymMasks (by decide +kernel)
  have hMcard : ∀ k : Fin 559, (finsetOfMask (deg3SymMasks.getD k.val 0)).card = 3 := by
    have hall : deg3SymMasks.all (fun m ↦ decide ((finsetOfMask m).card = 3)) = true := by decide +kernel
    intro k; have hk : k.val < deg3SymMasks.length := hM559.symm ▸ k.isLt
    exact of_decide_eq_true (List.all_eq_true.mp hall _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk]))
  have hcov_all : ∀ a b c : Fin 16, a < b → b < c →
      let m := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
      m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by decide +kernel
  let c559 : Fin 559 → K := fun k ↦ Ctilde.coeff (sqExp (finsetOfMask (deg3SymMasks.getD k.val 0)))
  have h55_lt : ∀ p : Fin 55, (w10SymPairs55.getD p.val (0, 0)).1 ≤ (w10SymPairs55.getD p.val (0, 0)).2 ∧
      (w10SymPairs55.getD p.val (0, 0)).2 < 10 := by decide +kernel
  let q55 : Fin 55 → K := fun p ↦
    let ab := w10SymPairs55.getD p.val (0, 0)
    t ⟨ab.1, by have := h55_lt p; dsimp only [ab]; omega⟩ * t ⟨ab.2, (h55_lt p).2⟩
  have hkill : (∀ k : Fin 559, c559 k = 0) ∧ (∀ p : Fin 55, q55 p = 0) := by
    refine deg3_sym_and_W10_kill_of_chunks Certs.Deg3Sym.colMasks_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg3Sym.brows_ok
      Certs.Deg3Sym.cov_ok Certs.Deg3Sym.allChunks_ok c559 q55 ?_
    intro pt faceIdx _ hf1 hf4
    have hi : faceIdx < 5 := by omega
    set i : Fin 5 := ⟨faceIdx, hi⟩
    -- Joint order-3 identity at `pt` and `antiInitPtZ pt`!
    have h1 := deg3_pair_joint_defect_zero hPlo hPup hPlo0 hPup0 hPlog hPupg hc (initOfPt pt) i
    have h2 := deg3_pair_joint_defect_zero hPlo hPup hPlo0 hPup0 hPlog hPupg hc (initOfPt (antiInitPtZ pt)) i
    have hsym_sum : symDefectPlus Ctilde (initOfPt pt) i +
        (pairDeg3ForcingBilin (homogSqPart 2 Plo) (homogSqPart 2 Pup) (homogSqPart 2 Plo) (homogSqPart 2 Pup) (initOfPt pt) i +
         pairDeg3ForcingBilin (homogSqPart 2 Plo) (homogSqPart 2 Pup) (homogSqPart 2 Plo) (homogSqPart 2 Pup) (initOfPt (antiInitPtZ pt)) i) = 0 := by
      have hswap : pairDefectPlus (antiPoly Cup) (antiPoly Clo) (initOfPt pt) i =
          pairDefectPlus Clo Cup (initOfPt (antiInitPtZ pt)) i := by
        rw [initOfPt_antiInitPtZ pt, pairDefectPlus_swap]
      have hsym_plus : symDefectPlus Cplus (initOfPt pt) i =
          pairDefectPlus Clo Cup (initOfPt pt) i + pairDefectPlus (antiPoly Cup) (antiPoly Clo) (initOfPt pt) i := by
        unfold symDefectPlus Cplus
        have ha : antiPoly (Clo + antiPoly Cup) = antiPoly Clo + Cup := by
          rw [antiPoly, map_add]; change antiPoly Clo + antiPoly (antiPoly Cup) = _; rw [antiPoly_invol]
        rw [ha, add_comm (antiPoly Clo) Cup, pairDefectPlus_add]
      have hsym_tilde : symDefectPlus Ctilde (initOfPt pt) i = symDefectPlus Cplus (initOfPt pt) i := by
        unfold symDefectPlus Ctilde
        have ha : antiPoly (Cplus - C c012 * elemSym 3) = antiPoly Cplus - C c012 * antiPoly (elemSym 3) := by
          simp only [antiPoly, map_sub, map_mul, rename_C]
        rw [ha, pairDefectPlus_sub]
        have hsc : pairDefectPlus (C c012 * elemSym 3) (C c012 * antiPoly (elemSym 3)) (initOfPt pt) i =
            c012 * symDefectPlus (elemSym 3) (initOfPt pt) i := by
          unfold symDefectPlus pairDefectPlus; simp only [map_mul, eval_C]; ring
        rw [hsc, symDefectPlus_elemSym3_zero, mul_zero, sub_zero]
      rw [hsym_tilde, hsym_plus, hswap]
      linear_combination h1 + h2
    -- Identify the two summands in `hsym_sum` with the two sums in the goal!
    have hC_sum : ∑ k : Fin 559, (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * c559 k =
        symDefectPlus Ctilde (initOfPt pt) i := by
      rw [show symDefectPlus Ctilde (initOfPt pt) i =
            if false then antiDefectPlus Ctilde (initOfPt pt) i else symDefectPlus Ctilde (initOfPt pt) i from rfl,
          pairDefect_homog_initOfPt false hCtilde_hom pt i]
      let emb : Fin 559 ↪ Finset (Vertex 4) :=
        ⟨fun k ↦ finsetOfMask (deg3SymMasks.getD k.val 0), fun x y hxy ↦ by
          have hx : x.val < deg3SymMasks.length := hM559.symm ▸ x.isLt
          have hy : y.val < deg3SymMasks.length := hM559.symm ▸ y.isLt
          have hmx : deg3SymMasks.getD x.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hx; simp [List.getD_eq_getElem?_getD, hx])
          have hmy : deg3SymMasks.getD y.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hy; simp [List.getD_eq_getElem?_getD, hy])
          have heq := congrArg maskOf hxy
          rw [maskOf_finsetOfMask hmx, maskOf_finsetOfMask hmy] at heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some] at heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hMnd).mp heq)⟩
      have hsub : ∑ k : Fin 559, (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * c559 k =
          ∑ S ∈ Finset.univ.map emb, (pairDefectMaskZ false (maskOf S) pt faceIdx : K) * Ctilde.coeff (sqExp S) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.val < deg3SymMasks.length := hM559.symm ▸ k.isLt
        have hmk : deg3SymMasks.getD k.val 0 < 65536 := hMlt _ (by have := List.getElem_mem hk; simp [List.getD_eq_getElem?_getD, hk])
        change (pairDefectMaskZ false (deg3SymMasks.getD k.val 0) pt faceIdx : K) * _ =
          (pairDefectMaskZ false (maskOf (finsetOfMask (deg3SymMasks.getD k.val 0))) pt faceIdx : K) * _
        rw [maskOf_finsetOfMask hmk]; rfl
      rw [hsub]
      refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hMcard k⟩
      · have hcard3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
        have hm7 : maskOf S = 7 := by
          obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard3
          have htri : ∀ a b c : Fin 16, a ≠ b → a ≠ c → b ≠ c →
              let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
              m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
            intro a b c hab hac hbc
            have hord : ∀ x y z : Fin 16, x < y → y < z →
                maskOf ({maskToV4 x.val, maskToV4 y.val, maskToV4 z.val} : Finset (Vertex 4)) =
                  (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by decide +kernel
            -- Sort `(a, b, c)` in 6 cases:
            have hcase (x y z : Fin 16) (hxy : x < y) (hyz : y < z)
                (hset : ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4)) =
                  {maskToV4 x.val, maskToV4 y.val, maskToV4 z.val}) :
                let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
                m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
              dsimp only; rw [hset, hord x y z hxy hyz]; exact hcov_all x y z hxy hyz
            have hp := finset_triple_perm (maskToV4 a.val) (maskToV4 b.val) (maskToV4 c.val)
            rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;> rcases lt_or_gt_of_ne hac with h3 | h3
            · exact hcase a b c h1 h2 rfl
            · omega
            · exact hcase a c b h3 h2 hp.1
            · exact hcase c a b h3 h1 hp.2.2.2.1
            · exact hcase b a c h1 h3 hp.2.1
            · exact hcase b c a h2 h3 hp.2.2.1
            · omega
            · exact hcase c b a h2 h1 hp.2.2.2.2
          set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v; set bw := QuadricCert.vtxBit w
          have hne_b : bu ≠ bv ∧ bu ≠ bw ∧ bv ≠ bw :=
            ⟨fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
             fun h ↦ huw (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
             fun h ↦ hvw (by rw [← maskToV4_vtxBit v, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)⟩
          have hres := htri bu bv bw hne_b.1 hne_b.2.1 hne_b.2.2
          rw [maskToV4_vtxBit, maskToV4_vtxBit, maskToV4_vtxBit] at hres
          rcases hres with h7 | hsome
          · exact h7
          · exfalso; apply hnot
            rw [IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 _)] at hsome
            cases hf : (deg3SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v, w} : Finset (Vertex 4))) with
            | none => rw [hf] at hsome; simp at hsome
            | some p =>
              have hmem := List.mem_of_find?_eq_some hf
              have hpred : p.1 = maskOf ({u, v, w} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v, w}) hf)
              obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
              rw [List.length_zipIdx] at hidx
              rw [List.getElem_zipIdx, Nat.zero_add] at heq
              refine Finset.mem_map.mpr ⟨⟨idx, hM559 ▸ hidx⟩, Finset.mem_univ _, ?_⟩
              change finsetOfMask (deg3SymMasks.getD idx 0) = {u, v, w}
              have hval : deg3SymMasks.getD idx 0 = maskOf ({u, v, w} : Finset (Vertex 4)) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
                    show deg3SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
              rw [hval, finsetOfMask_maskOf]
        have hS7 : S = {maskToV4 0, maskToV4 1, maskToV4 2} := by
          rw [← finsetOfMask_maskOf S, hm7]; decide +kernel
        rw [hS7, hCtilde_012, mul_zero]
    have hF_sum : (∑ p : Fin 55,
          let ab := w10SymPairs55.getD p.val (0, 0)
          (symForcing3EntryZ (computeForcing3Raw pt) (computeForcing3Raw (antiInitPtZ pt)) faceIdx ab.1 ab.2 : K) * q55 p) =
        pairDeg3ForcingBilin (homogSqPart 2 Plo) (homogSqPart 2 Pup) (homogSqPart 2 Plo) (homogSqPart 2 Pup) (initOfPt pt) i +
        pairDeg3ForcingBilin (homogSqPart 2 Plo) (homogSqPart 2 Pup) (homogSqPart 2 Plo) (homogSqPart 2 Pup) (initOfPt (antiInitPtZ pt)) i := by
      rw [hHup, hHlo, pairDeg3ForcingBilin_sum, pairDeg3ForcingBilin_sum, ← Finset.sum_add_distrib]
      have hsym_split : ∀ g : Fin 10 → Fin 10 → K,
          ∑ a : Fin 10, ∑ b : Fin 10, (t a * t b * g a b) =
            ∑ p : Fin 55,
              let ab := w10SymPairs55.getD p.val (0, 0)
              let a : Fin 10 := ⟨ab.1, by have := h55_lt p; dsimp only [ab]; omega⟩
              let b : Fin 10 := ⟨ab.2, (h55_lt p).2⟩
              (if ab.1 == ab.2 then g a a else g a b + g b a) * (t a * t b) := by
        intro g
        let pair55 : Fin 55 → Fin 10 × Fin 10 := fun p ↦
          let ab := w10SymPairs55.getD p.val (0, 0)
          (⟨ab.1, by have := h55_lt p; dsimp only [ab]; omega⟩, ⟨ab.2, (h55_lt p).2⟩)
        have hbij55 : (Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ x.1.val ≤ x.2.val) =
            Finset.univ.image pair55 ∧ Function.Injective pair55 := by
          have hinj_raw : ∀ p1 p2 : Fin 55, w10SymPairs55.getD p1.val (0, 0) = w10SymPairs55.getD p2.val (0, 0) → p1 = p2 := by
            decide +kernel
          have hinj : Function.Injective pair55 := fun p1 p2 h ↦
            hinj_raw p1 p2 (Prod.ext (congrArg (fun x : Fin 10 × Fin 10 ↦ x.1.val) h)
              (congrArg (fun x : Fin 10 × Fin 10 ↦ x.2.val) h))
          refine ⟨?_, hinj⟩
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            have hall : ∀ a b : Fin 10, a.val ≤ b.val →
                ∃ p : Fin 55, w10SymPairs55.getD p.val (0, 0) = (a.val, b.val) := by decide +kernel
            obtain ⟨p, hp⟩ := hall x.1 x.2 (Finset.mem_filter.mp hx).2
            exact ⟨p, Prod.ext (Fin.ext (show (w10SymPairs55.getD p.val (0, 0)).1 = x.1.val by rw [hp]))
              (Fin.ext (show (w10SymPairs55.getD p.val (0, 0)).2 = x.2.val by rw [hp]))⟩
          · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]; decide +kernel
        rw [← Fintype.sum_prod_type']
        -- Split `Fin 10 × Fin 10` into `{a ≤ b}` and `{b < a}`:
        have hsplit_le : ∑ x : Fin 10 × Fin 10, t x.1 * t x.2 * g x.1 x.2 =
            ∑ x ∈ (Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ x.1.val ≤ x.2.val),
              (if x.1.val == x.2.val then g x.1 x.1 else g x.1 x.2 + g x.2 x.1) * (t x.1 * t x.2) := by
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 10 × Fin 10))
            (fun x ↦ x.1.val ≤ x.2.val) (fun x ↦ t x.1 * t x.2 * g x.1 x.2)).symm
          rw [hpart]
          have hswap_gt : ∑ x ∈ (Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ ¬ x.1.val ≤ x.2.val),
                t x.1 * t x.2 * g x.1 x.2 =
              ∑ x ∈ (Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ x.1.val ≤ x.2.val),
                if x.1.val == x.2.val then 0 else t x.1 * t x.2 * g x.2 x.1 := by
            have hflip : ∑ x ∈ (Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ x.1.val ≤ x.2.val),
                  (if x.1.val == x.2.val then 0 else t x.1 * t x.2 * g x.2 x.1) =
                ∑ x ∈ ((Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun x ↦ x.1.val ≤ x.2.val)).filter
                  (fun x ↦ x.1.val ≠ x.2.val), t x.1 * t x.2 * g x.2 x.1 := by
              conv_rhs => rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases h : x.1.val = x.2.val
              · simp [h]
              · simp [beq_false_of_ne h, h]
            rw [hflip]
            refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
            · intro x hx
              have hlt : x.2.val < x.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨le_of_lt hlt, ne_of_lt hlt⟩
            · intro x _ y _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              rcases hy with ⟨hle, hne⟩
              exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
            · intro x _; dsimp only; ring
          rw [hswap_gt, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases heq : x.1.val = x.2.val
          · have h12 : x.1 = x.2 := Fin.ext heq
            rw [h12]; simp; ring
          · rw [beq_false_of_ne heq]; simp; ring
        rw [hsplit_le, hbij55.1, Finset.sum_image (fun a _ b _ h ↦ hbij55.2 h)]
      have hcomb : ∑ a : Fin 10, (∑ b : Fin 10, t a * t b *
            pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt pt) i +
          ∑ b : Fin 10, t a * t b *
            pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt (antiInitPtZ pt)) i) =
          ∑ a : Fin 10, ∑ b : Fin 10, t a * t b *
            (pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt pt) i +
             pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt (antiInitPtZ pt)) i) := by
        refine Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hcomb, hsym_split]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [q55, symForcing3EntryZ]
      by_cases heq : (w10SymPairs55.getD p.val (0, 0)).1 = (w10SymPairs55.getD p.val (0, 0)).2
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
        congr 1
        set a : Fin 10 := ⟨(w10SymPairs55.getD p.val (0, 0)).1, by have := h55_lt p; omega⟩
        rw [Int.cast_add,
            show (((computeForcing3Raw pt).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).1 []).getD (w10SymPairs55.getD p.val (0, 0)).1 0 =
              (((computeForcing3Raw pt).getD i.val []).getD a.val []).getD a.val 0 from rfl,
            show (((computeForcing3Raw (antiInitPtZ pt)).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).1 []).getD (w10SymPairs55.getD p.val (0, 0)).1 0 =
              (((computeForcing3Raw (antiInitPtZ pt)).getD i.val []).getD a.val []).getD a.val 0 from rfl,
            computeForcing3Raw_eq_pairDeg3ForcingBilin pt i a a,
            computeForcing3Raw_eq_pairDeg3ForcingBilin (antiInitPtZ pt) i a a]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        congr 1
        set a : Fin 10 := ⟨(w10SymPairs55.getD p.val (0, 0)).1, by have := h55_lt p; omega⟩
        set b : Fin 10 := ⟨(w10SymPairs55.getD p.val (0, 0)).2, (h55_lt p).2⟩
        simp only [Int.cast_add]
        rw [show ((((computeForcing3Raw pt).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).1 []).getD (w10SymPairs55.getD p.val (0, 0)).2 0 : K) =
              pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt pt) i from
                computeForcing3Raw_eq_pairDeg3ForcingBilin pt i a b,
            show ((((computeForcing3Raw pt).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).2 []).getD (w10SymPairs55.getD p.val (0, 0)).1 0 : K) =
              pairDeg3ForcingBilin (w10Poly b) (-antiPoly (w10Poly b)) (w10Poly a) (-antiPoly (w10Poly a)) (initOfPt pt) i from
                computeForcing3Raw_eq_pairDeg3ForcingBilin pt i b a,
            show ((((computeForcing3Raw (antiInitPtZ pt)).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).1 []).getD (w10SymPairs55.getD p.val (0, 0)).2 0 : K) =
              pairDeg3ForcingBilin (w10Poly a) (-antiPoly (w10Poly a)) (w10Poly b) (-antiPoly (w10Poly b)) (initOfPt (antiInitPtZ pt)) i from
                computeForcing3Raw_eq_pairDeg3ForcingBilin (antiInitPtZ pt) i a b,
            show ((((computeForcing3Raw (antiInitPtZ pt)).getD faceIdx []).getD (w10SymPairs55.getD p.val (0, 0)).2 []).getD (w10SymPairs55.getD p.val (0, 0)).1 0 : K) =
              pairDeg3ForcingBilin (w10Poly b) (-antiPoly (w10Poly b)) (w10Poly a) (-antiPoly (w10Poly a)) (initOfPt (antiInitPtZ pt)) i from
                computeForcing3Raw_eq_pairDeg3ForcingBilin (antiInitPtZ pt) i b a]
        ring
    rw [hC_sum, hF_sum]; exact hsym_sum
  refine ⟨fun a ↦ ?_, ⟨c012 / 2, ?_⟩⟩
  · have hdiag : ∀ r : Fin 10, ∃ p : Fin 55, w10SymPairs55.getD p.val (0, 0) = (r.val, r.val) := by decide +kernel
    obtain ⟨p, hp⟩ := hdiag a
    have hq := hkill.2 p
    dsimp only [q55] at hq
    have h1 : (⟨(w10SymPairs55.getD p.val (0, 0)).1, by have := h55_lt p; omega⟩ : Fin 10) = a :=
      Fin.ext (show (w10SymPairs55.getD p.val (0, 0)).1 = a.val by rw [hp])
    have h2 : (⟨(w10SymPairs55.getD p.val (0, 0)).2, (h55_lt p).2⟩ : Fin 10) = a :=
      Fin.ext (show (w10SymPairs55.getD p.val (0, 0)).2 = a.val by rw [hp])
    rw [h1, h2] at hq
    exact mul_self_eq_zero.mp hq
  · have hCtilde0 : Ctilde = 0 := by
      rw [← hCtilde_hom]; unfold homogSqPart
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hcard3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard3
      have htri : ∀ a b c : Fin 16, a ≠ b → a ≠ c → b ≠ c →
          let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
          m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
        intro a b c hab hac hbc
        have hord : ∀ x y z : Fin 16, x < y → y < z →
            maskOf ({maskToV4 x.val, maskToV4 y.val, maskToV4 z.val} : Finset (Vertex 4)) =
              (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val) := by decide +kernel
        have hcase (x y z : Fin 16) (hxy : x < y) (hyz : y < z)
            (hset : ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4)) =
              {maskToV4 x.val, maskToV4 y.val, maskToV4 z.val}) :
            let m := maskOf ({maskToV4 a.val, maskToV4 b.val, maskToV4 c.val} : Finset (Vertex 4))
            m = 7 ∨ (IdxTrie.get 16 (IdxTrie.build deg3SymMasks) m).isSome = true := by
          dsimp only; rw [hset, hord x y z hxy hyz]; exact hcov_all x y z hxy hyz
        have hp := finset_triple_perm (maskToV4 a.val) (maskToV4 b.val) (maskToV4 c.val)
        rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;> rcases lt_or_gt_of_ne hac with h3 | h3
        · exact hcase a b c h1 h2 rfl
        · omega
        · exact hcase a c b h3 h2 hp.1
        · exact hcase c a b h3 h1 hp.2.2.2.1
        · exact hcase b a c h1 h3 hp.2.1
        · exact hcase b c a h2 h3 hp.2.2.1
        · omega
        · exact hcase c b a h2 h1 hp.2.2.2.2
      set bu := QuadricCert.vtxBit u; set bv := QuadricCert.vtxBit v; set bw := QuadricCert.vtxBit w
      have hne_b : bu ≠ bv ∧ bu ≠ bw ∧ bv ≠ bw :=
        ⟨fun h ↦ huv (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit v]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
         fun h ↦ huw (by rw [← maskToV4_vtxBit u, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h),
         fun h ↦ hvw (by rw [← maskToV4_vtxBit v, ← maskToV4_vtxBit w]; exact congrArg (fun x : Fin 16 ↦ maskToV4 x.val) h)⟩
      have hres := htri bu bv bw hne_b.1 hne_b.2.1 hne_b.2.2
      rw [maskToV4_vtxBit, maskToV4_vtxBit, maskToV4_vtxBit] at hres
      rcases hres with h7 | hsome
      · have hS7 : ({u, v, w} : Finset (Vertex 4)) = {maskToV4 0, maskToV4 1, maskToV4 2} := by
          rw [← finsetOfMask_maskOf {u, v, w}, h7]; decide +kernel
        rw [hS7, hCtilde_012, map_zero, zero_mul]
      · rw [IdxTrie.get_build_spec hMlt hMnd _ (maskOf_lt_65536 _)] at hsome
        cases hf : (deg3SymMasks.zipIdx).find? (fun p ↦ p.1 == maskOf ({u, v, w} : Finset (Vertex 4))) with
        | none => rw [hf] at hsome; simp at hsome
        | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpred : p.1 = maskOf ({u, v, w} : Finset (Vertex 4)) := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == maskOf {u, v, w}) hf)
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
          rw [List.length_zipIdx] at hidx
          rw [List.getElem_zipIdx, Nat.zero_add] at heq
          have hc := hkill.1 ⟨idx, hM559 ▸ hidx⟩
          dsimp only [c559] at hc
          have hval : deg3SymMasks.getD idx 0 = maskOf ({u, v, w} : Finset (Vertex 4)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
                show deg3SymMasks[idx] = p.1 from congrArg Prod.fst heq, hpred]
          rw [hval, finsetOfMask_maskOf] at hc
          rw [hc, map_zero, zero_mul]
    have h2 : (2 : K) * (c012 / 2) = c012 := by ring
    rw [h2]; exact sub_eq_zero.mp hCtilde0

/-- **Degree-3 Antisymmetric Kernel (`maj2Lo`, `559 × 559`):**
If `homogSqPart 3 F = F` and `antiDefectPlus F = 0`, then `F = C b * maj2Lo`! -/
theorem deg3_anti_span_maj2 {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F)
    (hanti : ∀ z i, antiDefectPlus F z i = 0) :
    ∃ b : K, F = C b * maj2Lo := by
  let triSet : Fin 560 → Finset (Vertex 4) := fun j ↦
    let t := allTriples16.getD j.val (0, 0, 0); {maskToV4 t.1, maskToV4 t.2.1, maskToV4 t.2.2}
  have hlt : ∀ j : Fin 560, (allTriples16.getD j.val (0, 0, 0)).1 < (allTriples16.getD j.val (0, 0, 0)).2.1 ∧
      (allTriples16.getD j.val (0, 0, 0)).2.1 < (allTriples16.getD j.val (0, 0, 0)).2.2 ∧
      (allTriples16.getD j.val (0, 0, 0)).2.2 < 16 := by decide +kernel
  have hmask_t : ∀ j : Fin 560, maskOf (triSet j) =
      let t := allTriples16.getD j.val (0, 0, 0); (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2) := by decide +kernel
  have hm_inj : ∀ a b : Fin 16, maskToV4 a.val = maskToV4 b.val → a = b := by decide
  have ht_inj : Function.Injective triSet := by
    intro j1 j2 heq
    have hm1 := hmask_t j1; have hm2 := hmask_t j2
    have hmeq : (let t := allTriples16.getD j1.val (0, 0, 0); (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) =
        (let t := allTriples16.getD j2.val (0, 0, 0); (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) := by
      rw [← hm1, ← hm2, heq]
    have hnd_m : ((allTriples16.map fun t ↦ (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2))).Nodup :=
      nodup_of_idxTrie_check _ (by decide +kernel)
    have hlen560 : allTriples16.length = 560 := by decide +kernel
    have hj1 : j1.val < (allTriples16.map fun t ↦ (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)).length := by
      simp [hlen560, j1.isLt]
    have hj2 : j2.val < (allTriples16.map fun t ↦ (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)).length := by
      simp [hlen560, j2.isLt]
    have hj1' : j1.val < allTriples16.length := hlen560.symm ▸ j1.isLt
    have hj2' : j2.val < allTriples16.length := hlen560.symm ▸ j2.isLt
    have hget : (allTriples16.map fun t ↦ (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2))[j1.val]'hj1 =
        (allTriples16.map fun t ↦ (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2))[j2.val]'hj2 := by
      simp only [List.getElem_map]
      simpa [List.getD_eq_getElem?_getD, hj1', hj2'] using hmeq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_m).mp hget)
  have ht_bij : (Finset.univ : Finset (Vertex 4)).powersetCard 3 = Finset.univ.image triSet := by
    have hsub : Finset.univ.image triSet ⊆ (Finset.univ : Finset (Vertex 4)).powersetCard 3 := by
      intro S hS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
      have h := hlt j
      set tr := allTriples16.getD j.val (0, 0, 0)
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      change ({maskToV4 tr.1, maskToV4 tr.2.1, maskToV4 tr.2.2} : Finset (Vertex 4)).card = 3
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun heq ↦ by have := congrArg Fin.val (hm_inj ⟨tr.1, by omega⟩ ⟨tr.2.1, by omega⟩ heq); dsimp only at this; omega,
                   fun heq ↦ by have := congrArg Fin.val (hm_inj ⟨tr.1, by omega⟩ ⟨tr.2.2, h.2.2⟩ heq); dsimp only at this; omega⟩),
          Finset.card_pair (fun heq ↦ by have := congrArg Fin.val (hm_inj ⟨tr.2.1, by omega⟩ ⟨tr.2.2, h.2.2⟩ heq); dsimp only at this; omega)]
    have hcard : (Finset.univ.image triSet).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 3).card := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin, Finset.card_powersetCard, Finset.card_univ]; decide
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  let c : Fin 560 → K := fun j ↦ F.coeff (sqExp (triSet j))
  obtain ⟨b, hb⟩ := deg3_anti_kernel_of_chunks Certs.Deg3Anti.colMasks_ok
    (by decide +kernel) (by decide +kernel) Certs.Deg3Anti.brows_ok
    Certs.Deg3Anti.cov_ok Certs.Deg3Anti.allChunks_ok c
    (fun pt faceIdx _ hf1 hf4 ↦ by
      have hi : faceIdx < 5 := by omega
      have h0 := hanti (initOfPt pt) ⟨faceIdx, hi⟩
      rw [show antiDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ =
            if true then antiDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ else symDefectPlus F (initOfPt pt) ⟨faceIdx, hi⟩ from rfl,
          pairDefect_homog_initOfPt true hF pt ⟨faceIdx, hi⟩,
          ht_bij, Finset.sum_image (fun a _ b _ heq ↦ ht_inj heq)] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hmask_t j])
  refine ⟨b, ?_⟩
  rw [← hF]; unfold homogSqPart maj2Lo
  rw [Finset.mul_sum, ht_bij, Finset.sum_image (fun a _ b _ heq ↦ ht_inj heq),
      Finset.sum_image (fun a _ b _ heq ↦ ht_inj heq)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← map_mul]
  congr 1; congr 1
  have h := hb j; dsimp only [c] at h; rw [h]
  congr 1
  have hltj := hlt j
  set t := allTriples16.getD j.val (0, 0, 0)
  have hbit : ∀ u : Fin 16, maskToV4 u.val = bitToV4 u := by decide
  have htri_eq : triSet j = {bitToV4 ⟨t.1, by omega⟩, bitToV4 ⟨t.2.1, by omega⟩, bitToV4 ⟨t.2.2, hltj.2.2⟩} := by
    rw [← hbit ⟨t.1, by omega⟩, ← hbit ⟨t.2.1, by omega⟩, ← hbit ⟨t.2.2, hltj.2.2⟩]
  rw [htri_eq, majWeightSet_eq_majWeight3Nat (show (⟨t.1, by omega⟩ : Fin 16) < ⟨t.2.1, by omega⟩ from hltj.1)
      (show (⟨t.2.1, by omega⟩ : Fin 16) < ⟨t.2.2, hltj.2.2⟩ from hltj.2.1)]

end CertWiring

end IntegrableSystems.BHCC.GlobalO1DiagCorner
