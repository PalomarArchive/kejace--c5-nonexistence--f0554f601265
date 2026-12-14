module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairJetBridge
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDeg
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.DiagCornerE1
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Anti
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg3Anti
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg3Sym
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PO
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4AE
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4AO
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PO
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5AE
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5AO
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

private theorem degreeOf_homogSqPart_le_one_ring {R : Type*} [CommRing R]
    (d : ℕ) (F : MvPolynomial (Vertex 4) R) (v : Vertex 4) :
    (homogSqPart d F).degreeOf v ≤ 1 := by
  unfold homogSqPart
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

private theorem homogSqPart_idemp {R : Type*} [CommRing R]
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

private theorem mapDomain_rev4V_apply (m : Vertex 4 →₀ ℕ) (v : Vertex 4) :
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
private theorem pairDeg3ForcingBilin_sum {K : Type*} [CommRing K]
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

private theorem finset_triple_perm {α : Type*} [DecidableEq α] (a b c : α) :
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

/-- Helper: kill a `rev4`-even or `rev4`-odd degree-4 polynomial in `ker(symDefectPlus)` or `ker(antiDefectPlus)`. -/
private theorem deg4_rev_block_zero {K : Type*} [Field K] [CharZero K]
    (isAnti isOdd : Bool) {N : ℕ} {mons : List Nat} {nonFixedMask : Nat} {colMasks1 colMasks2 : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)} {chunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : mons.length = N) (hMlt : ∀ m ∈ mons, m < 65536) (hMnd : mons.Nodup)
    (hMle : ∀ m ∈ mons, m ≤ revMask4Set m)
    (hMcard : ∀ m ∈ mons, (finsetOfMask m).card = 4)
    (hMcov : ∀ S : Finset (Vertex 4), S.card = 4 →
      (isOdd = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons)
    (hcol1 : colMasks1 = buildColMasks mons) (hcol2 : colMasks2 = buildColMasks (mons.map revMask4Set))
    (hnf : nonFixedMask = buildNonFixedMask mons)
    (hNb : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true) (hcov : checkPtChunkCoverage N chunks = true)
    (hchunks : ∀ ch ∈ chunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2 (buildTables bGroups) ch = true)
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 4 F = F)
    (hFrev : revPoly F = if isOdd then -F else F)
    (hdef : ∀ z i, (if isAnti then antiDefectPlus F z i else symDefectPlus F z i) = 0) :
    F = 0 := by
  have hrev_coeff : ∀ S : Finset (Vertex 4),
      F.coeff (sqExp (S.image rev4V)) = if isOdd then -F.coeff (sqExp S) else F.coeff (sqExp S) := fun S ↦ by
    rw [← coeff_revPoly_sqExp, hFrev]; cases isOdd <;> simp
  have hsupp : ∀ S : Finset (Vertex 4), S.card = 4 → F.coeff (sqExp S) ≠ 0 →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons := by
    intro S hS hnz
    refine hMcov S hS fun his hfix ↦ ?_
    apply hnz
    have hSimg : S.image rev4V = S := by
      rw [← finsetOfMask_maskOf (S.image rev4V), maskOf_image_rev4V, ← hfix, finsetOfMask_maskOf]
    have h := hrev_coeff S
    simp only [hSimg, his, ↓reduceIte] at h
    have h2 : (2 : K) * F.coeff (sqExp S) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hc0 : ∀ k : Fin N, F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) = 0 := by
    refine rev_monom_injective_of_chunks hN hcol1 hcol2 hnf hNb hsmall hb hcov hchunks _ ?_
    intro pt faceIdx _ hf1 hf4
    have hi : faceIdx < 5 := by omega
    rw [← sum_revOrbit_collapse isAnti isOdd hN hMlt hMnd hMle hMcard hFrev hsupp pt faceIdx,
        ← pairDefect_homog_initOfPt isAnti hF pt ⟨faceIdx, hi⟩]
    exact hdef (initOfPt pt) ⟨faceIdx, hi⟩
  rw [← hF]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
  by_contra hnz
  have hcS : F.coeff (sqExp S) ≠ 0 := fun h ↦ hnz (by rw [h, map_zero, zero_mul])
  have hmem := hsupp S hcard hcS
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
  have hget : mons.getD idx 0 = min (maskOf S) (revMask4Set (maskOf S)) := by
    simpa [List.getD_eq_getElem?_getD, hidx] using heq
  have h0 := hc0 ⟨idx, hN ▸ hidx⟩
  rw [hget] at h0
  rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with hm | hm
  · rw [hm, finsetOfMask_maskOf] at h0; exact hcS h0
  · rw [hm, finsetOfMask_revMask4Set, finsetOfMask_maskOf, hrev_coeff S] at h0
    cases isOdd <;> simp at h0 <;> exact hcS h0

/-- Pure-kernel binary walker over all `m < 2^k` of exact popcount `rem`.
Visits only `C(16, d)` masks (`1820` for `d = 4`, `4368` for `d = 5`)! -/
def checkPopRec (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, 0, acc => p acc
  | 0, _ + 1, _ => true
  | k + 1, rem, acc =>
    let b0 := if rem ≤ k then checkPopRec p k rem acc else true
    let b1 := match rem with
      | 0 => true
      | r + 1 => checkPopRec p k r (acc + (1 <<< k))
    b0 && b1

private theorem checkPopRec_spec (p : Nat → Bool) :
    ∀ k rem acc, checkPopRec p k rem acc = true →
      ∀ m < 2 ^ k, ((Finset.range k).filter fun j ↦ m.testBit j).card = rem →
      p (acc + m) = true := by
  intro k
  induction k with
  | zero =>
    intro rem acc hchk m hm hcard
    have hm0 : m = 0 := by omega
    subst hm0
    have hr0 : rem = 0 := by simpa using hcard.symm
    subst hr0
    simpa [checkPopRec] using hchk
  | succ k ih =>
    intro rem acc hchk m hm hcard
    simp only [checkPopRec, Bool.and_eq_true] at hchk
    obtain ⟨hb0, hb1⟩ := hchk
    have hsplit : ((Finset.range (k + 1)).filter fun j ↦ m.testBit j).card =
        ((Finset.range k).filter fun j ↦ m.testBit j).card + (if m.testBit k then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with htb
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    cases htb : m.testBit k with
    | false =>
      have hcard' : ((Finset.range k).filter fun j ↦ m.testBit j).card = rem := by
        rw [htb] at hsplit; simp at hsplit; omega
      have hrem_le : rem ≤ k := by
        rw [← hcard']
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      rw [ite_eq_left hrem_le] at hb0
      have hm_lt : m < 2 ^ k := by
        have hdiv : m / 2 ^ k < 2 := by
          have : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
          rw [this] at hm; exact Nat.div_lt_of_lt_mul hm
        have hmod : (m / 2 ^ k) % 2 = 0 := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at htb
          cases h : (m / 2 ^ k) % 2
          · rfl
          · exfalso
            have h1 : (m / 2 ^ k) % 2 = 1 := by omega
            rw [h1] at htb; simp at htb
        have hq0 : m / 2 ^ k = 0 := by
          revert hdiv hmod; generalize m / 2 ^ k = q; intros; omega
        have hdiv0 := Nat.div_eq_zero_iff.mp hq0
        exact hdiv0.resolve_left (by positivity)
      exact ih rem acc hb0 m hm_lt hcard'
    | true =>
      have hcard' : ((Finset.range k).filter fun j ↦ m.testBit j).card + 1 = rem := by
        rw [htb] at hsplit; simpa using hsplit.symm.trans hcard
      have hge : 2 ^ k ≤ m := by
        by_contra hlt
        have hlt' : m < 2 ^ k := Nat.lt_of_not_ge hlt
        rw [Nat.testBit_lt_two_pow hlt'] at htb; exact Bool.noConfusion htb
      set m' := m - 2 ^ k
      have hm_eq : m = 2 ^ k + m' := by omega
      have hm'_lt : m' < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have htb_m' : ∀ j < k, m'.testBit j = m.testBit j := fun j hj ↦ by
        rw [hm_eq]
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
        have hdiv : (2 ^ k + m') / 2 ^ j = 2 ^ (k - j) + m' / 2 ^ j := by
          rw [hpow, Nat.mul_add_div (by positivity)]
        have heven : 2 ^ (k - j) % 2 = 0 := by
          have hpos : 1 ≤ k - j := by omega
          rw [show k - j = (k - j - 1) + 1 by omega, pow_succ]; omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, hdiv]
        have : (2 ^ (k - j) + m' / 2 ^ j) % 2 = (m' / 2 ^ j) % 2 := by omega
        rw [this]
      have hcard_m' : ((Finset.range k).filter fun j ↦ m'.testBit j).card + 1 = rem := by
        rw [← hcard']; congr 2
        refine Finset.filter_congr fun j hj ↦ ?_
        rw [htb_m' j (Finset.mem_range.mp hj)]
      cases rem with
      | zero => omega
      | succ r =>
        dsimp only at hb1
        have hih := ih r (acc + (1 <<< k)) hb1 m' hm'_lt (by omega)
        have hsum : acc + (1 <<< k) + m' = acc + m := by
          rw [Nat.shiftLeft_eq, one_mul]; omega
        rwa [hsum] at hih

private theorem checkPopRec_maskOf (p : Nat → Bool) {d : ℕ}
    (hchk : checkPopRec p 16 d 0 = true)
    (S : Finset (Vertex 4)) (hS : S.card = d) :
    p (maskOf S) = true := by
  have hlt : maskOf S < 2 ^ 16 := maskOf_lt_65536 S
  have hcard : ((Finset.range 16).filter fun j ↦ (maskOf S).testBit j).card = d := by
    have hbij : (Finset.univ.filter fun u : Fin 16 ↦ (maskOf S).testBit u.val).card =
        ((Finset.range 16).filter fun j ↦ (maskOf S).testBit j).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro j hj; exact ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    rw [← hbij]
    have himg : (finsetOfMask (maskOf S)).card = (Finset.univ.filter fun u : Fin 16 ↦ (maskOf S).testBit u.val).card := by
      unfold finsetOfMask
      exact Finset.card_image_of_injective _ QuadricCert.vtxEquiv.injective
    rw [← himg, finsetOfMask_maskOf, hS]
  simpa using checkPopRec_spec p 16 d 0 hchk (maskOf S) hlt hcard

private theorem mem_of_idxTrie_isSome {mons : List Nat} (hMlt : ∀ m ∈ mons, m < 65536)
    (hMnd : mons.Nodup) {x : Nat} (hx : x < 65536)
    (hsome : (IdxTrie.get 16 (IdxTrie.build mons) x).isSome = true) :
    x ∈ mons := by
  rw [IdxTrie.get_build_spec hMlt hMnd x hx] at hsome
  cases hf : (mons.zipIdx).find? (fun p ↦ p.1 == x) with
  | none => rw [hf] at hsome; simp at hsome
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hp : p.1 = x := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat ↦ q.1 == x) hf)
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm
    rw [List.length_zipIdx] at hidx
    rw [List.getElem_zipIdx] at heq
    rw [← hp, ← congrArg Prod.fst heq]
    exact List.getElem_mem hidx

/-- Fast pure-`Nat` 16-bit popcount equal to `(finsetOfMask m).card`. -/
def popcount16 (m : Nat) : Nat :=
  (List.range 16).foldl (fun acc v ↦ if m.testBit v then acc + 1 else acc) 0

private theorem card_range_testBit_eq_popcount16 (m : Nat) :
    ((Finset.range 16).filter fun j ↦ m.testBit j).card = popcount16 m := by
  have hgen : ∀ n ≤ 16,
      ((Finset.range n).filter fun j ↦ m.testBit j).card =
        (List.range n).foldl (fun acc v ↦ if m.testBit v then acc + 1 else acc) 0 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.range_add_one, Finset.filter_insert]
      split_ifs with htb
      · rw [Finset.card_insert_of_notMem (by simp), ih (by omega)]
      · exact ih (by omega)
  exact hgen 16 le_rfl

private theorem card_finsetOfMask_eq_popcount16 (m : Nat) :
    (finsetOfMask m).card = popcount16 m := by
  rw [← card_range_testBit_eq_popcount16]
  unfold finsetOfMask
  rw [Finset.card_image_of_injective _ (show Function.Injective QuadricCert.vtx from QuadricCert.vtxEquiv.injective)]
  refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
  · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩

/-- Pure-kernel exact counter over all `m < 2^k` of exact popcount `rem` satisfying `p (acc + m)`.
Zero trie allocations: replaces `IdxTrie` membership checks with `O(C(16,d))` exact counting! -/
def countPopRec (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, 0, acc => if p acc then 1 else 0
  | 0, _ + 1, _ => 0
  | k + 1, rem, acc =>
    let c0 := if rem ≤ k then countPopRec p k rem acc else 0
    let c1 := match rem with
      | 0 => 0
      | r + 1 => countPopRec p k r (acc + (1 <<< k))
    c0 + c1

private theorem countPopRec_spec (p : Nat → Bool) :
    ∀ k rem acc,
      countPopRec p k rem acc =
        ((Finset.range (2 ^ k)).filter fun m ↦
          ((Finset.range k).filter fun j ↦ m.testBit j).card = rem ∧ p (acc + m) = true).card := by
  intro k
  induction k with
  | zero =>
    intro rem acc
    have hr1 : Finset.range (2 ^ 0) = {0} := by decide
    cases rem with
    | zero =>
      rw [hr1]; simp only [countPopRec, Finset.filter_singleton, Finset.range_zero, Finset.filter_empty,
        Finset.card_empty, true_and, add_zero]
      split_ifs <;> simp
    | succ r =>
      rw [hr1]; simp [countPopRec]
  | succ k ih =>
    intro rem acc
    simp only [countPopRec]
    set S := (Finset.range (2 ^ (k + 1))).filter fun m ↦
      ((Finset.range (k + 1)).filter fun j ↦ m.testBit j).card = rem ∧ p (acc + m) = true
    have hsplit_card : S.card = (S.filter fun m ↦ m < 2 ^ k).card + (S.filter fun m ↦ ¬ m < 2 ^ k).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit_card]
    have hcard_split : ∀ m : Nat,
        ((Finset.range (k + 1)).filter fun j ↦ m.testBit j).card =
          ((Finset.range k).filter fun j ↦ m.testBit j).card + (if m.testBit k then 1 else 0) := fun m ↦ by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem]
    have hlow : (if rem ≤ k then countPopRec p k rem acc else 0) = (S.filter fun m ↦ m < 2 ^ k).card := by
      by_cases hle : rem ≤ k
      · rw [ite_eq_left hle, ih rem acc]
        congr 1; ext m
        simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hm, hcard, hp⟩
          have hlt2 : m < 2 ^ (k + 1) := lt_trans hm (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
          have htb : m.testBit k = false := Nat.testBit_lt_two_pow hm
          refine ⟨⟨hlt2, ?_, hp⟩, hm⟩
          rw [hcard_split, htb]; simpa using hcard
        · rintro ⟨⟨_, hcard, hp⟩, hm⟩
          have htb : m.testBit k = false := Nat.testBit_lt_two_pow hm
          rw [hcard_split, htb] at hcard
          exact ⟨hm, by simpa using hcard, hp⟩
      · rw [ite_eq_right hle]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hlt
        have hc := (Finset.mem_filter.mp hm).2.1
        have htb : m.testBit k = false := Nat.testBit_lt_two_pow hlt
        rw [hcard_split, htb] at hc; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
        have hbound : ((Finset.range k).filter fun j ↦ m.testBit j).card ≤ k :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        omega
    have hhigh : (match (generalizing := false) rem with | 0 => 0 | r + 1 => countPopRec p k r (acc + (1 <<< k))) =
        (S.filter fun m ↦ ¬ m < 2 ^ k).card := by
      have htb_ge : ∀ m, 2 ^ k ≤ m → m < 2 ^ (k + 1) → m.testBit k = true := fun m hge hlt ↦ by
        have hdiv : m / 2 ^ k = 1 := by
          have h1 : 1 ≤ m / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
          have h2 : m / 2 ^ k < 2 := by
            have : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            rw [this] at hlt; exact Nat.div_lt_of_lt_mul hlt
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have htb_shift : ∀ m' < 2 ^ k, ∀ j < k, (2 ^ k + m').testBit j = m'.testBit j := fun m' _ j hj ↦ by
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
        have hdiv : (2 ^ k + m') / 2 ^ j = 2 ^ (k - j) + m' / 2 ^ j := by
          rw [hpow, Nat.mul_add_div (by positivity)]
        have heven : 2 ^ (k - j) % 2 = 0 := by
          rw [show k - j = (k - j - 1) + 1 by omega, pow_succ]; omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, hdiv]
        have : (2 ^ (k - j) + m' / 2 ^ j) % 2 = (m' / 2 ^ j) % 2 := by omega
        rw [this]
      cases rem with
      | zero =>
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hge
        obtain ⟨hlt, hc, _⟩ := Finset.mem_filter.mp hm
        have htb := htb_ge m (Nat.le_of_not_lt hge) (Finset.mem_range.mp hlt)
        rw [hcard_split, htb] at hc; simp at hc
      | succ r =>
        dsimp only
        rw [ih r (acc + (1 <<< k))]
        refine Finset.card_bij (fun m' _ ↦ 2 ^ k + m') ?_ ?_ ?_
        · intro m' hm'
          obtain ⟨hlt', hcard', hp'⟩ := Finset.mem_filter.mp hm'
          have hm'_lt : m' < 2 ^ k := Finset.mem_range.mp hlt'
          have hlt2 : 2 ^ k + m' < 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega
          have htbk := htb_ge (2 ^ k + m') (Nat.le_add_right _ _) hlt2
          have hcard_eq : ((Finset.range k).filter fun j ↦ (2 ^ k + m').testBit j).card = r := by
            rw [← hcard']; congr 1
            refine Finset.filter_congr fun j hj ↦ ?_
            rw [htb_shift m' hm'_lt j (Finset.mem_range.mp hj)]
          have hsum : acc + (1 <<< k) + m' = acc + (2 ^ k + m') := by rw [Nat.shiftLeft_eq, one_mul]; omega
          rw [hsum] at hp'
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2, ?_, hp'⟩, by omega⟩
          rw [hcard_split, htbk, hcard_eq]; simp
        · intro a _ b _ h; omega
        · intro m hm
          obtain ⟨hmS, hge⟩ := Finset.mem_filter.mp hm
          obtain ⟨hlt, hc, hp⟩ := Finset.mem_filter.mp hmS
          have hm_lt : m < 2 ^ (k + 1) := Finset.mem_range.mp hlt
          have hge' : 2 ^ k ≤ m := Nat.le_of_not_lt hge
          set m' := m - 2 ^ k
          have hm_eq : 2 ^ k + m' = m := by omega
          have hm'_lt : m' < 2 ^ k := by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega
          have htbk := htb_ge m hge' hm_lt
          rw [hcard_split, htbk] at hc; simp only [↓reduceIte] at hc
          have hcard' : ((Finset.range k).filter fun j ↦ m'.testBit j).card = r := by
            have hfilt : ((Finset.range k).filter fun j ↦ m'.testBit j) =
                ((Finset.range k).filter fun j ↦ m.testBit j) := by
              refine Finset.filter_congr fun j hj ↦ ?_
              rw [← hm_eq, htb_shift m' hm'_lt j (Finset.mem_range.mp hj)]
            rw [hfilt]; omega
          have hsum : acc + (1 <<< k) + m' = acc + m := by rw [Nat.shiftLeft_eq, one_mul]; omega
          exact ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm'_lt, hcard', by rwa [hsum]⟩, hm_eq⟩
    exact congrArg₂ (· + ·) hlow hhigh

private theorem mem_of_countPopRec_eq (p : Nat → Bool) {d N : ℕ} {mons : List Nat}
    (hN : mons.length = N) (hMnd : mons.Nodup)
    (hMspec : ∀ m ∈ mons, m < 65536 ∧ popcount16 m = d ∧ p m = true)
    (hcnt : countPopRec p 16 d 0 = N)
    {m : Nat} (hm : m < 65536) (hpop : popcount16 m = d) (hp : p m = true) :
    m ∈ mons := by
  let target := (Finset.range (2 ^ 16)).filter fun x ↦
    ((Finset.range 16).filter fun j ↦ x.testBit j).card = d ∧ p (0 + x) = true
  have hcard_t : target.card = N := (countPopRec_spec p 16 d 0).symm.trans hcnt
  have hsub : mons.toFinset ⊆ target := by
    intro x hx
    have hxm := List.mem_toFinset.mp hx
    obtain ⟨hlt, hpx, hpp⟩ := hMspec x hxm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
      by rw [card_range_testBit_eq_popcount16, zero_add]; exact ⟨hpx, hpp⟩⟩
  have hcard_m : mons.toFinset.card = N := by rw [List.toFinset_card_of_nodup hMnd, hN]
  have heq : mons.toFinset = target := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmt : m ∈ target :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,
      by rw [card_range_testBit_eq_popcount16, zero_add]; exact ⟨hpop, hp⟩⟩
  exact List.mem_toFinset.mp (heq ▸ hmt)

private theorem rtreeGetRank_le_15 : ∀ (k : ℕ) (t : PairHighDegData.RTree) (idx : ℕ), rtreeGetRank k t idx ≤ 15
  | _, .all15, _ => by simp [rtreeGetRank]
  | 0, .leaf bits, idx => by unfold rtreeGetRank; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 16))
  | k + 1, .node l r, idx => by unfold rtreeGetRank; split_ifs <;> exact rtreeGetRank_le_15 k _ _
  | 0, .node _ _, _ => by simp [rtreeGetRank]
  | _ + 1, .leaf _, _ => by simp [rtreeGetRank]

private theorem min_le_revMask4Set {x : Nat} (hx : x < 65536) :
    min x (revMask4Set x) ≤ revMask4Set (min x (revMask4Set x)) := by
  rcases min_choice x (revMask4Set x) with h | h
  · have hle := min_le_right x (revMask4Set x)
    rw [h] at hle ⊢; exact hle
  · have hle := min_le_left x (revMask4Set x)
    rw [h] at hle ⊢; rw [revMask4Set_invol hx]; exact hle

private theorem min_lt_revMask4Set {x : Nat} (hx : x < 65536) (hne : x ≠ revMask4Set x) :
    min x (revMask4Set x) < revMask4Set (min x (revMask4Set x)) := by
  rcases min_choice x (revMask4Set x) with h | h
  · have hle := min_le_right x (revMask4Set x)
    rw [h] at hle ⊢; exact lt_of_le_of_ne hle hne
  · have hle := min_le_left x (revMask4Set x)
    rw [h] at hle ⊢; rw [revMask4Set_invol hx]; exact lt_of_le_of_ne hle (Ne.symm hne)

set_option maxRecDepth 200000 in
private theorem deg4_even_count_ok :
    countPopRec (fun m ↦ decide (m ≤ revMask4Set m)) 16 4 0 = 936 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem deg4_odd_count_ok :
    countPopRec (fun m ↦ decide (m < revMask4Set m)) 16 4 0 = 884 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem deg5_rev_r15_ok :
    checkPopRec (fun m ↦
      (rtreeGetRank 12 PairHighDegData.treeDeg5 m == 15) ==
      (rtreeGetRank 12 PairHighDegData.treeDeg5 (revMask4Set m) == 15)) 16 5 0 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem deg5_even_count_ok :
    countPopRec (fun m ↦
      (rtreeGetRank 12 PairHighDegData.treeDeg5 m == 15) && decide (m ≤ revMask4Set m)) 16 5 0 = 998 := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem deg5_odd_count_ok :
    countPopRec (fun m ↦
      (rtreeGetRank 12 PairHighDegData.treeDeg5 m == 15) && decide (m < revMask4Set m)) 16 5 0 = 942 := by
  decide +kernel

/-- **Degree-4 Complete Pair Injectivity (`Deg4PE, Deg4PO, Deg4AE, Deg4AO`):** -/
theorem deg4_pair_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart 4 Flo = Flo) (hFup : homogSqPart 4 Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have h4e_len : deg4EvenMasks.length = 936 := by decide +kernel
  have h4o_len : deg4OddMasks.length = 884 := by decide +kernel
  have h4e_lt : ∀ m ∈ deg4EvenMasks, m < 65536 := by
    have hall : deg4EvenMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h4o_lt : ∀ m ∈ deg4OddMasks, m < 65536 := by
    have hall : deg4OddMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h4e_nd : deg4EvenMasks.Nodup := nodup_of_idxTrie_check deg4EvenMasks (by decide +kernel)
  have h4o_nd : deg4OddMasks.Nodup := nodup_of_idxTrie_check deg4OddMasks (by decide +kernel)
  have h4e_le : ∀ m ∈ deg4EvenMasks, m ≤ revMask4Set m := by
    have hall : deg4EvenMasks.all (fun m ↦ decide (m ≤ revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h4o_le : ∀ m ∈ deg4OddMasks, m ≤ revMask4Set m := by
    have hall : deg4OddMasks.all (fun m ↦ decide (m ≤ revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h4e_card : ∀ m ∈ deg4EvenMasks, (finsetOfMask m).card = 4 := by
    have hall : deg4EvenMasks.all (fun m ↦ popcount16 m == 4) = true := by decide +kernel
    exact fun m hm ↦ (card_finsetOfMask_eq_popcount16 m).trans (beq_iff_eq.mp (List.all_eq_true.mp hall m hm))
  have h4o_card : ∀ m ∈ deg4OddMasks, (finsetOfMask m).card = 4 := by
    have hall : deg4OddMasks.all (fun m ↦ popcount16 m == 4) = true := by decide +kernel
    exact fun m hm ↦ (card_finsetOfMask_eq_popcount16 m).trans (beq_iff_eq.mp (List.all_eq_true.mp hall m hm))
  have h4o_ltrev : ∀ m ∈ deg4OddMasks, m < revMask4Set m := by
    have hall : deg4OddMasks.all (fun m ↦ decide (m < revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h4e_cov : ∀ S : Finset (Vertex 4), S.card = 4 →
      (false = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ deg4EvenMasks := fun S hS _ ↦ by
    set m := min (maskOf S) (revMask4Set (maskOf S))
    have hm_lt : m < 65536 := lt_of_le_of_lt (min_le_left _ _) (maskOf_lt_65536 S)
    have hm_pop : popcount16 m = 4 := by
      rw [← card_finsetOfMask_eq_popcount16]
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h, finsetOfMask_maskOf, hS]
      · rw [show m = revMask4Set (maskOf S) from h, finsetOfMask_revMask4Set, finsetOfMask_maskOf,
            Finset.card_image_of_injective _ rev4V_bijective.1, hS]
    exact mem_of_countPopRec_eq (fun x ↦ decide (x ≤ revMask4Set x)) h4e_len h4e_nd
      (fun x hx ↦ ⟨h4e_lt x hx, (card_finsetOfMask_eq_popcount16 x).symm.trans (h4e_card x hx),
        decide_eq_true (h4e_le x hx)⟩)
      deg4_even_count_ok hm_lt hm_pop (decide_eq_true (min_le_revMask4Set (maskOf_lt_65536 S)))
  have h4o_cov : ∀ S : Finset (Vertex 4), S.card = 4 →
      (true = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ deg4OddMasks := fun S hS hne ↦ by
    set m := min (maskOf S) (revMask4Set (maskOf S))
    have hm_lt : m < 65536 := lt_of_le_of_lt (min_le_left _ _) (maskOf_lt_65536 S)
    have hm_pop : popcount16 m = 4 := by
      rw [← card_finsetOfMask_eq_popcount16]
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h, finsetOfMask_maskOf, hS]
      · rw [show m = revMask4Set (maskOf S) from h, finsetOfMask_revMask4Set, finsetOfMask_maskOf,
            Finset.card_image_of_injective _ rev4V_bijective.1, hS]
    exact mem_of_countPopRec_eq (fun x ↦ decide (x < revMask4Set x)) h4o_len h4o_nd
      (fun x hx ↦ ⟨h4o_lt x hx, (card_finsetOfMask_eq_popcount16 x).symm.trans (h4o_card x hx),
        decide_eq_true (h4o_ltrev x hx)⟩)
      deg4_odd_count_ok hm_lt hm_pop (decide_eq_true (min_lt_revMask4Set (maskOf_lt_65536 S) (hne rfl)))
  obtain ⟨hsym, hanti⟩ := (pairDefectPlus_eq_zero_iff_sym_anti Flo Fup).mp hdef
  have hFup_ma : ∀ v, Fup.degreeOf v ≤ 1 := by rw [← hFup]; exact degreeOf_homogSqPart_le_one 4 Fup
  have hFplus_hom : homogSqPart 4 (Flo + antiPoly Fup) = Flo + antiPoly Fup := by
    rw [homogSqPart_add, hFlo, homogSqPart_antiPoly hFup_ma, hFup]
  have hFminus_hom : homogSqPart 4 (Flo - antiPoly Fup) = Flo - antiPoly Fup := by
    rw [homogSqPart_sub, hFlo, homogSqPart_antiPoly hFup_ma, hFup]
  have hFplus_ma : ∀ v, (Flo + antiPoly Fup).degreeOf v ≤ 1 := by
    rw [← hFplus_hom]; exact degreeOf_homogSqPart_le_one 4 _
  have hFminus_ma : ∀ v, (Flo - antiPoly Fup).degreeOf v ≤ 1 := by
    rw [← hFminus_hom]; exact degreeOf_homogSqPart_le_one 4 _
  have hsym_add (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, symDefectPlus A z i = 0) (hB : ∀ z i, symDefectPlus B z i = 0) :
      ∀ z i, symDefectPlus (A + B) z i = 0 := fun z i ↦ by
    unfold symDefectPlus at hA hB ⊢
    rw [show antiPoly (A + B) = antiPoly A + antiPoly B from map_add _ _ _, pairDefectPlus_add, hA z i, hB z i, add_zero]
  have hsym_sub (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, symDefectPlus A z i = 0) (hB : ∀ z i, symDefectPlus B z i = 0) :
      ∀ z i, symDefectPlus (A - B) z i = 0 := fun z i ↦ by
    unfold symDefectPlus at hA hB ⊢
    rw [show antiPoly (A - B) = antiPoly A - antiPoly B from map_sub _ _ _, pairDefectPlus_sub, hA z i, hB z i, sub_self]
  have hanti_add (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, antiDefectPlus A z i = 0) (hB : ∀ z i, antiDefectPlus B z i = 0) :
      ∀ z i, antiDefectPlus (A + B) z i = 0 := fun z i ↦ by
    unfold antiDefectPlus at hA hB ⊢
    rw [show -(antiPoly (A + B)) = -antiPoly A + -antiPoly B by simp only [antiPoly, map_add]; ring,
        pairDefectPlus_add, hA z i, hB z i, add_zero]
  have hanti_sub (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, antiDefectPlus A z i = 0) (hB : ∀ z i, antiDefectPlus B z i = 0) :
      ∀ z i, antiDefectPlus (A - B) z i = 0 := fun z i ↦ by
    unfold antiDefectPlus at hA hB ⊢
    rw [show -(antiPoly (A - B)) = -antiPoly A - -antiPoly B by simp only [antiPoly, map_sub]; ring,
        pairDefectPlus_sub, hA z i, hB z i, sub_self]
  set Fp := Flo + antiPoly Fup
  set Fm := Flo - antiPoly Fup
  have hPE : Fp + revPoly Fp = 0 :=
    deg4_rev_block_zero false false h4e_len h4e_lt h4e_nd h4e_le h4e_card h4e_cov
      Certs.Deg4PE.col1_ok Certs.Deg4PE.col2_ok Certs.Deg4PE.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg4PE.brows_ok Certs.Deg4PE.cov_ok Certs.Deg4PE.allChunks_ok
      (by rw [homogSqPart_add, hFplus_hom, homogSqPart_revPoly hFplus_ma, hFplus_hom])
      (by show revPoly (Fp + revPoly Fp) = Fp + revPoly Fp
          rw [show revPoly (Fp + revPoly Fp) = revPoly Fp + revPoly (revPoly Fp) from map_add _ _ _, revPoly_invol, add_comm])
      (hsym_add Fp (revPoly Fp) hsym (symDefectPlus_rev_zero hsym))
  have hPO : Fp - revPoly Fp = 0 :=
    deg4_rev_block_zero false true h4o_len h4o_lt h4o_nd h4o_le h4o_card h4o_cov
      Certs.Deg4PO.col1_ok Certs.Deg4PO.col2_ok Certs.Deg4PO.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg4PO.brows_ok Certs.Deg4PO.cov_ok Certs.Deg4PO.allChunks_ok
      (by rw [homogSqPart_sub, hFplus_hom, homogSqPart_revPoly hFplus_ma, hFplus_hom])
      (by show revPoly (Fp - revPoly Fp) = -(Fp - revPoly Fp)
          rw [show revPoly (Fp - revPoly Fp) = revPoly Fp - revPoly (revPoly Fp) from map_sub _ _ _, revPoly_invol]; ring)
      (hsym_sub Fp (revPoly Fp) hsym (symDefectPlus_rev_zero hsym))
  have hAE : Fm + revPoly Fm = 0 :=
    deg4_rev_block_zero true false h4e_len h4e_lt h4e_nd h4e_le h4e_card h4e_cov
      Certs.Deg4AE.col1_ok Certs.Deg4AE.col2_ok Certs.Deg4AE.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg4AE.brows_ok Certs.Deg4AE.cov_ok Certs.Deg4AE.allChunks_ok
      (by rw [homogSqPart_add, hFminus_hom, homogSqPart_revPoly hFminus_ma, hFminus_hom])
      (by show revPoly (Fm + revPoly Fm) = Fm + revPoly Fm
          rw [show revPoly (Fm + revPoly Fm) = revPoly Fm + revPoly (revPoly Fm) from map_add _ _ _, revPoly_invol, add_comm])
      (hanti_add Fm (revPoly Fm) hanti (antiDefectPlus_rev_zero hanti))
  have hAO : Fm - revPoly Fm = 0 :=
    deg4_rev_block_zero true true h4o_len h4o_lt h4o_nd h4o_le h4o_card h4o_cov
      Certs.Deg4AO.col1_ok Certs.Deg4AO.col2_ok Certs.Deg4AO.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg4AO.brows_ok Certs.Deg4AO.cov_ok Certs.Deg4AO.allChunks_ok
      (by rw [homogSqPart_sub, hFminus_hom, homogSqPart_revPoly hFminus_ma, hFminus_hom])
      (by show revPoly (Fm - revPoly Fm) = -(Fm - revPoly Fm)
          rw [show revPoly (Fm - revPoly Fm) = revPoly Fm - revPoly (revPoly Fm) from map_sub _ _ _, revPoly_invol]; ring)
      (hanti_sub Fm (revPoly Fm) hanti (antiDefectPlus_rev_zero hanti))
  have hFp0 : Fp = 0 := by
    have h2 : (C (2 : K)) * Fp = 0 := by
      have : Fp + Fp = 0 := by linear_combination hPE + hPO
      rw [show (C (2 : K)) * Fp = Fp + Fp by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hFm0 : Fm = 0 := by
    have h2 : (C (2 : K)) * Fm = 0 := by
      have : Fm + Fm = 0 := by linear_combination hAE + hAO
      rw [show (C (2 : K)) * Fm = Fm + Fm by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hFlo0 : Flo = 0 := by
    have h2 : (C (2 : K)) * Flo = 0 := by
      have : Flo + Flo = 0 := by linear_combination hFp0 + hFm0
      rw [show (C (2 : K)) * Flo = Flo + Flo by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hanti0 : antiPoly Fup = 0 := by linear_combination hFp0 - hFlo0
  have hFup0 : Fup = 0 := by rw [← antiPoly_invol Fup, hanti0]; simp [antiPoly]
  exact ⟨hFlo0, hFup0⟩

/-- Helper: kill a `rev4`-even or `rev4`-odd degree-5 polynomial supported on `treeDeg5` rank-15
survivors with `dirDeriv g4 F = 0` and `sym/antiDefectPlus F = 0`. -/
private theorem deg5_rev_block_zero {K : Type*} [Field K] [CharZero K]
    (isAnti isOdd : Bool) {N : ℕ} {mons : List Nat} {nonFixedMask : Nat} {colMasks1 colMasks2 : List Nat}
    {bGroups : List (Nat × Nat × Nat × Nat)}
    {dChunks : List (List (Nat × Nat × Nat))}
    {pChunks : List (List (List Int × List (Nat × Nat × Nat)))}
    (hN : mons.length = N) (hMlt : ∀ m ∈ mons, m < 65536) (hMnd : mons.Nodup)
    (hMle : ∀ m ∈ mons, m ≤ revMask4Set m)
    (hMcard : ∀ m ∈ mons, (finsetOfMask m).card = 5)
    (hMcov : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) = 15 →
      (isOdd = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons)
    (hcol1 : colMasks1 = buildColMasks mons) (hcol2 : colMasks2 = buildColMasks (mons.map revMask4Set))
    (hnf : nonFixedMask = buildNonFixedMask mons)
    (hNb : N ≤ 4 * bGroups.length) (hsmall : 6 * (4 * bGroups.length) < laneBase)
    (hb : checkBRowsBound N bGroups = true) (hcov : checkMixedChunkCoverage N dChunks pChunks = true)
    (hdChunks : ∀ ch ∈ dChunks, checkDeltaChunk N isOdd (IdxTrie.build mons) (buildTables bGroups) ch = true)
    (hpChunks : ∀ ch ∈ pChunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2 (buildTables bGroups) ch = true)
    {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 5 F = F)
    (hFrev : revPoly F = if isOdd then -F else F)
    (hFtree : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → F.coeff (sqExp S) = 0)
    (hFdir : dirDeriv (g4 (R := K)) F = 0)
    (hdef : ∀ z i, (if isAnti then antiDefectPlus F z i else symDefectPlus F z i) = 0) :
    F = 0 := by
  have hFma : ∀ v, F.degreeOf v ≤ 1 := by rw [← hF]; exact degreeOf_homogSqPart_le_one 5 F
  have hrev_coeff : ∀ S : Finset (Vertex 4),
      F.coeff (sqExp (S.image rev4V)) = if isOdd then -F.coeff (sqExp S) else F.coeff (sqExp S) := fun S ↦ by
    rw [← coeff_revPoly_sqExp, hFrev]; cases isOdd <;> simp
  have hrank_le15 : ∀ m : Nat, rtreeGetRank 12 PairHighDegData.treeDeg5 m ≤ 15 := fun m ↦
    rtreeGetRank_le_15 12 PairHighDegData.treeDeg5 m
  have hsupp : ∀ S : Finset (Vertex 4), S.card = 5 → F.coeff (sqExp S) ≠ 0 →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ mons := by
    intro S hS hnz
    have hr15 : rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) = 15 := by
      have hle := hrank_le15 (maskOf S)
      by_contra hne
      exact hnz (hFtree S hS (by omega))
    refine hMcov S hS hr15 fun his hfix ↦ ?_
    apply hnz
    have hSimg : S.image rev4V = S := by
      rw [← finsetOfMask_maskOf (S.image rev4V), maskOf_image_rev4V, ← hfix, finsetOfMask_maskOf]
    have h := hrev_coeff S
    simp only [hSimg, his, ↓reduceIte] at h
    have h2 : (2 : K) * F.coeff (sqExp S) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hc0 : ∀ k : Fin N, F.coeff (sqExp (finsetOfMask (mons.getD k.val 0))) = 0 := by
    refine mixed_deg5_injective_of_chunks hN hMlt hMnd hcol1 hcol2 hnf hNb hsmall hb hcov hdChunks hpChunks _ ?_ ?_
    · intro T hT
      exact delta_revOrbit_collapse isOdd hN hMlt hMnd hFma hF hFrev hsupp hFdir T hT
    · intro pt faceIdx _ hf1 hf4
      have hi : faceIdx < 5 := by omega
      rw [← sum_revOrbit_collapse isAnti isOdd hN hMlt hMnd hMle hMcard hFrev hsupp pt faceIdx,
          ← pairDefect_homog_initOfPt isAnti hF pt ⟨faceIdx, hi⟩]
      exact hdef (initOfPt pt) ⟨faceIdx, hi⟩
  rw [← hF]; unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
  by_contra hnz
  have hcS : F.coeff (sqExp S) ≠ 0 := fun h ↦ hnz (by rw [h, map_zero, zero_mul])
  have hmem := hsupp S hcard hcS
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
  have hget : mons.getD idx 0 = min (maskOf S) (revMask4Set (maskOf S)) := by
    simpa [List.getD_eq_getElem?_getD, hidx] using heq
  have h0 := hc0 ⟨idx, hN ▸ hidx⟩
  rw [hget] at h0
  rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with hm | hm
  · rw [hm, finsetOfMask_maskOf] at h0; exact hcS h0
  · rw [hm, finsetOfMask_revMask4Set, finsetOfMask_maskOf, hrev_coeff S] at h0
    cases isOdd <;> simp at h0 <;> exact hcS h0

set_option maxRecDepth 200000 in
/-- **Degree-5 Complete Pair Injectivity (`Deg5PE, Deg5PO, Deg5AE, Deg5AO` + `treeDeg5`):** -/
theorem deg5_pair_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hFlo : homogSqPart 5 Flo = Flo) (hFup : homogSqPart 5 Fup = Fup)
    (hdef : ∀ z i, pairDefectPlus Flo Fup z i = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have h5e_len : deg5SurvEvenMasks.length = 998 := by decide +kernel
  have h5o_len : deg5SurvOddMasks.length = 942 := by decide +kernel
  have h5e_lt : ∀ m ∈ deg5SurvEvenMasks, m < 65536 := by
    have hall : deg5SurvEvenMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h5o_lt : ∀ m ∈ deg5SurvOddMasks, m < 65536 := by
    have hall : deg5SurvOddMasks.all (fun m ↦ decide (m < 65536)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h5e_nd : deg5SurvEvenMasks.Nodup := nodup_of_idxTrie_check deg5SurvEvenMasks (by decide +kernel)
  have h5o_nd : deg5SurvOddMasks.Nodup := nodup_of_idxTrie_check deg5SurvOddMasks (by decide +kernel)
  have h5e_le : ∀ m ∈ deg5SurvEvenMasks, m ≤ revMask4Set m := by
    have hall : deg5SurvEvenMasks.all (fun m ↦ decide (m ≤ revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h5o_le : ∀ m ∈ deg5SurvOddMasks, m ≤ revMask4Set m := by
    have hall : deg5SurvOddMasks.all (fun m ↦ decide (m ≤ revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h5e_card : ∀ m ∈ deg5SurvEvenMasks, (finsetOfMask m).card = 5 := by
    have hall : deg5SurvEvenMasks.all (fun m ↦ popcount16 m == 5) = true := by decide +kernel
    exact fun m hm ↦ (card_finsetOfMask_eq_popcount16 m).trans (beq_iff_eq.mp (List.all_eq_true.mp hall m hm))
  have h5o_card : ∀ m ∈ deg5SurvOddMasks, (finsetOfMask m).card = 5 := by
    have hall : deg5SurvOddMasks.all (fun m ↦ popcount16 m == 5) = true := by decide +kernel
    exact fun m hm ↦ (card_finsetOfMask_eq_popcount16 m).trans (beq_iff_eq.mp (List.all_eq_true.mp hall m hm))
  -- Zero-trie exact counting check for `treeDeg5` `rev4`-invariance and coverage by `deg5SurvEvenMasks` / `deg5SurvOddMasks`!
  have h5e_r15 : ∀ m ∈ deg5SurvEvenMasks, rtreeGetRank 12 PairHighDegData.treeDeg5 m = 15 := by
    have hall : deg5SurvEvenMasks.all (fun m ↦ rtreeGetRank 12 PairHighDegData.treeDeg5 m == 15) = true := by decide +kernel
    exact fun m hm ↦ beq_iff_eq.mp (List.all_eq_true.mp hall m hm)
  have h5o_r15 : ∀ m ∈ deg5SurvOddMasks, rtreeGetRank 12 PairHighDegData.treeDeg5 m = 15 := by
    have hall : deg5SurvOddMasks.all (fun m ↦ rtreeGetRank 12 PairHighDegData.treeDeg5 m == 15) = true := by decide +kernel
    exact fun m hm ↦ beq_iff_eq.mp (List.all_eq_true.mp hall m hm)
  have h5o_ltrev : ∀ m ∈ deg5SurvOddMasks, m < revMask4Set m := by
    have hall : deg5SurvOddMasks.all (fun m ↦ decide (m < revMask4Set m)) = true := by decide +kernel
    exact fun m hm ↦ of_decide_eq_true (List.all_eq_true.mp hall m hm)
  have h5_rev_r15_iff : ∀ S : Finset (Vertex 4), S.card = 5 →
      (rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) = 15 ↔
       rtreeGetRank 12 PairHighDegData.treeDeg5 (revMask4Set (maskOf S)) = 15) := fun S hS ↦ by
    have h := beq_iff_eq.mp (checkPopRec_maskOf _ deg5_rev_r15_ok S hS)
    constructor
    · intro hr; rw [beq_iff_eq.mpr hr] at h; exact beq_iff_eq.mp h.symm
    · intro hr; rw [beq_iff_eq.mpr hr] at h; exact beq_iff_eq.mp h
  have h5_rev_inv : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf (S.image rev4V)) < 15 := fun S hS hr ↦ by
    rw [maskOf_image_rev4V]
    have hle := rtreeGetRank_le_15 12 PairHighDegData.treeDeg5 (revMask4Set (maskOf S))
    have hne : rtreeGetRank 12 PairHighDegData.treeDeg5 (revMask4Set (maskOf S)) ≠ 15 := fun h15 ↦ by
      have := (h5_rev_r15_iff S hS).mpr h15; omega
    omega
  have h5e_cov : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) = 15 →
      (false = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ deg5SurvEvenMasks := fun S hS hr _ ↦ by
    set m := min (maskOf S) (revMask4Set (maskOf S))
    have hm_lt : m < 65536 := lt_of_le_of_lt (min_le_left _ _) (maskOf_lt_65536 S)
    have hm_pop : popcount16 m = 5 := by
      rw [← card_finsetOfMask_eq_popcount16]
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h, finsetOfMask_maskOf, hS]
      · rw [show m = revMask4Set (maskOf S) from h, finsetOfMask_revMask4Set, finsetOfMask_maskOf,
            Finset.card_image_of_injective _ rev4V_bijective.1, hS]
    have hm_r15 : rtreeGetRank 12 PairHighDegData.treeDeg5 m = 15 := by
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h]; exact hr
      · rw [show m = revMask4Set (maskOf S) from h]; exact (h5_rev_r15_iff S hS).mp hr
    exact mem_of_countPopRec_eq (fun x ↦ (rtreeGetRank 12 PairHighDegData.treeDeg5 x == 15) && decide (x ≤ revMask4Set x))
      h5e_len h5e_nd
      (fun x hx ↦ ⟨h5e_lt x hx, (card_finsetOfMask_eq_popcount16 x).symm.trans (h5e_card x hx),
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h5e_r15 x hx), decide_eq_true (h5e_le x hx)⟩⟩)
      deg5_even_count_ok hm_lt hm_pop
      (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hm_r15, decide_eq_true (min_le_revMask4Set (maskOf_lt_65536 S))⟩)
  have h5o_cov : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) = 15 →
      (true = true → maskOf S ≠ revMask4Set (maskOf S)) →
      min (maskOf S) (revMask4Set (maskOf S)) ∈ deg5SurvOddMasks := fun S hS hr hne ↦ by
    set m := min (maskOf S) (revMask4Set (maskOf S))
    have hm_lt : m < 65536 := lt_of_le_of_lt (min_le_left _ _) (maskOf_lt_65536 S)
    have hm_pop : popcount16 m = 5 := by
      rw [← card_finsetOfMask_eq_popcount16]
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h, finsetOfMask_maskOf, hS]
      · rw [show m = revMask4Set (maskOf S) from h, finsetOfMask_revMask4Set, finsetOfMask_maskOf,
            Finset.card_image_of_injective _ rev4V_bijective.1, hS]
    have hm_r15 : rtreeGetRank 12 PairHighDegData.treeDeg5 m = 15 := by
      rcases min_choice (maskOf S) (revMask4Set (maskOf S)) with h | h
      · rw [show m = maskOf S from h]; exact hr
      · rw [show m = revMask4Set (maskOf S) from h]; exact (h5_rev_r15_iff S hS).mp hr
    exact mem_of_countPopRec_eq (fun x ↦ (rtreeGetRank 12 PairHighDegData.treeDeg5 x == 15) && decide (x < revMask4Set x))
      h5o_len h5o_nd
      (fun x hx ↦ ⟨h5o_lt x hx, (card_finsetOfMask_eq_popcount16 x).symm.trans (h5o_card x hx),
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h5o_r15 x hx), decide_eq_true (h5o_ltrev x hx)⟩⟩)
      deg5_odd_count_ok hm_lt hm_pop
      (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hm_r15, decide_eq_true (min_lt_revMask4Set (maskOf_lt_65536 S) (hne rfl))⟩)
  -- Step 1: Signed lowering `δ_± = 0` via `deg4_pair_eq_zero`!
  have hFlo_ma : ∀ v, Flo.degreeOf v ≤ 1 := by rw [← hFlo]; exact degreeOf_homogSqPart_le_one 5 Flo
  have hFup_ma : ∀ v, Fup.degreeOf v ≤ 1 := by rw [← hFup]; exact degreeOf_homogSqPart_le_one 5 Fup
  have hdir_hom : ∀ (w : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K),
      homogSqPart 5 P = P → homogSqPart 4 (dirDeriv w P) = dirDeriv w P := by
    intro w P hP
    have hPma : ∀ v, P.degreeOf v ≤ 1 := by rw [← hP]; exact degreeOf_homogSqPart_le_one 5 P
    have hdir_ma : ∀ u, (dirDeriv w P).degreeOf u ≤ 1 := fun u ↦ by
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
      exact hpd.trans (hPma u)
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine (degreeOf_homogSqPart_le_one 4 _)]
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hdir_ma]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [coeff_homogSqPart_sqExp]
    by_cases hT4 : T.card = 4
    · rw [ite_eq_left hT4]
    · rw [ite_eq_right hT4]
      have h0 : (dirDeriv w P).coeff (sqExp T) = 0 := by
        unfold dirDeriv; rw [coeff_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [coeff_C_mul, coeff_pderiv]
        by_cases hv : v ∈ T
        · have hnot : sqExp T + Finsupp.single v 1 ∉ P.support := fun hm ↦ by
            have := (monomial_le_degreeOf v hm).trans (hPma v); simp [sqExp_apply, hv] at this
          rw [notMem_support_iff.mp hnot, zero_mul, mul_zero]
        · have hsq : sqExp T + Finsupp.single v 1 = sqExp (insert v T) := by
            ext u; simp only [Finsupp.add_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_insert]
            by_cases huv : u = v <;> simp [huv, Ne.symm, hv]
          have hcard : (insert v T).card ≠ 5 := by rw [Finset.card_insert_of_notMem hv]; omega
          have hcP0 : P.coeff (sqExp (insert v T)) = 0 := by
            rw [← hP, coeff_homogSqPart_sqExp, ite_eq_right hcard]
          rw [hsq, hcP0, zero_mul, mul_zero]
      rw [h0]
  have hlow4 := deg4_pair_eq_zero (hdir_hom _ Flo hFlo) (hdir_hom _ Fup hFup) (pair_signed_lowering hdef)
  have hdir_lo : dirDeriv (g4 (R := K)) Flo = 0 := hlow4.1
  have hdir_up : dirDeriv (g4 (R := K)) Fup = 0 := by
    have hneg : dirDeriv (-(g4 (R := K))) Fup = -dirDeriv (g4 (R := K)) Fup := by
      unfold dirDeriv; simp [Finset.sum_neg_distrib]
    have := hlow4.2; rw [hneg] at this; exact neg_eq_zero.mp this
  have hdir_aup : dirDeriv (g4 (R := K)) (antiPoly Fup) = 0 := by
    rw [dirDeriv_g4_antiPoly hFup_ma, hdir_up]; simp [antiPoly]
  -- Step 2: `treeDeg5` vanishing for `Flo` and `antiPoly Fup`!
  have htree_lo : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → Flo.coeff (sqExp S) = 0 :=
    fun S hS hr ↦ pair_deg5_tree_sound hFlo_ma hdef hS hr
  have htree_aup : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → (antiPoly Fup).coeff (sqExp S) = 0 :=
    fun S hS hr ↦ pair_deg5_tree_sound (degreeOf_antiPoly_le_one hFup_ma)
      (fun z i ↦ by rw [pairDefectPlus_swap]; exact hdef _ i) hS hr
  -- Step 3: Split into 4 `(sym/anti, rev-even/rev-odd)` blocks!
  obtain ⟨hsym, hanti⟩ := (pairDefectPlus_eq_zero_iff_sym_anti Flo Fup).mp hdef
  set Fp := Flo + antiPoly Fup
  set Fm := Flo - antiPoly Fup
  have hFp_hom : homogSqPart 5 Fp = Fp := by rw [homogSqPart_add, hFlo, homogSqPart_antiPoly hFup_ma, hFup]
  have hFm_hom : homogSqPart 5 Fm = Fm := by rw [homogSqPart_sub, hFlo, homogSqPart_antiPoly hFup_ma, hFup]
  have hFp_ma : ∀ v, Fp.degreeOf v ≤ 1 := by rw [← hFp_hom]; exact degreeOf_homogSqPart_le_one 5 Fp
  have hFm_ma : ∀ v, Fm.degreeOf v ≤ 1 := by rw [← hFm_hom]; exact degreeOf_homogSqPart_le_one 5 Fm
  have hFp_dir : dirDeriv (g4 (R := K)) Fp = 0 := by
    unfold Fp dirDeriv; simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hdir_lo hdir_aup |>.trans (add_zero 0)
  have hFm_dir : dirDeriv (g4 (R := K)) Fm = 0 := by
    unfold Fm dirDeriv; simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) hdir_lo hdir_aup |>.trans (sub_zero 0)
  have hdir_add (A B : MvPolynomial (Vertex 4) K) (hA : dirDeriv (g4 (R := K)) A = 0)
      (hB : dirDeriv (g4 (R := K)) B = 0) : dirDeriv (g4 (R := K)) (A + B) = 0 := by
    unfold dirDeriv at hA hB ⊢; simp only [map_add, mul_add, Finset.sum_add_distrib, hA, hB, add_zero]
  have hdir_sub (A B : MvPolynomial (Vertex 4) K) (hA : dirDeriv (g4 (R := K)) A = 0)
      (hB : dirDeriv (g4 (R := K)) B = 0) : dirDeriv (g4 (R := K)) (A - B) = 0 := by
    unfold dirDeriv at hA hB ⊢; simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hA, hB, sub_zero]
  have hFp_tree : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → Fp.coeff (sqExp S) = 0 :=
    fun S hS hr ↦ by simp [Fp, htree_lo S hS hr, htree_aup S hS hr]
  have hFm_tree : ∀ S : Finset (Vertex 4), S.card = 5 →
      rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → Fm.coeff (sqExp S) = 0 :=
    fun S hS hr ↦ by simp [Fm, htree_lo S hS hr, htree_aup S hS hr]
  have hrev_tree (A : MvPolynomial (Vertex 4) K)
      (hAt : ∀ S : Finset (Vertex 4), S.card = 5 →
        rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → A.coeff (sqExp S) = 0) :
      ∀ S : Finset (Vertex 4), S.card = 5 →
        rtreeGetRank 12 PairHighDegData.treeDeg5 (maskOf S) < 15 → (revPoly A).coeff (sqExp S) = 0 :=
    fun S hS hr ↦ by
      rw [coeff_revPoly_sqExp]
      exact hAt (S.image rev4V) (by rw [Finset.card_image_of_injective _ rev4V_bijective.1, hS]) (h5_rev_inv S hS hr)
  have hsym_add (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, symDefectPlus A z i = 0) (hB : ∀ z i, symDefectPlus B z i = 0) :
      ∀ z i, symDefectPlus (A + B) z i = 0 := fun z i ↦ by
    unfold symDefectPlus at hA hB ⊢
    rw [show antiPoly (A + B) = antiPoly A + antiPoly B from map_add _ _ _, pairDefectPlus_add, hA z i, hB z i, add_zero]
  have hsym_sub (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, symDefectPlus A z i = 0) (hB : ∀ z i, symDefectPlus B z i = 0) :
      ∀ z i, symDefectPlus (A - B) z i = 0 := fun z i ↦ by
    unfold symDefectPlus at hA hB ⊢
    rw [show antiPoly (A - B) = antiPoly A - antiPoly B from map_sub _ _ _, pairDefectPlus_sub, hA z i, hB z i, sub_self]
  have hanti_add (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, antiDefectPlus A z i = 0) (hB : ∀ z i, antiDefectPlus B z i = 0) :
      ∀ z i, antiDefectPlus (A + B) z i = 0 := fun z i ↦ by
    unfold antiDefectPlus at hA hB ⊢
    rw [show -(antiPoly (A + B)) = -antiPoly A + -antiPoly B by simp only [antiPoly, map_add]; ring,
        pairDefectPlus_add, hA z i, hB z i, add_zero]
  have hanti_sub (A B : MvPolynomial (Vertex 4) K)
      (hA : ∀ z i, antiDefectPlus A z i = 0) (hB : ∀ z i, antiDefectPlus B z i = 0) :
      ∀ z i, antiDefectPlus (A - B) z i = 0 := fun z i ↦ by
    unfold antiDefectPlus at hA hB ⊢
    rw [show -(antiPoly (A - B)) = -antiPoly A - -antiPoly B by simp only [antiPoly, map_sub]; ring,
        pairDefectPlus_sub, hA z i, hB z i, sub_self]
  have hPE : Fp + revPoly Fp = 0 :=
    deg5_rev_block_zero false false h5e_len h5e_lt h5e_nd h5e_le h5e_card h5e_cov
      Certs.Deg5PE.col1_ok Certs.Deg5PE.col2_ok Certs.Deg5PE.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg5PE.brows_ok Certs.Deg5PE.cov_ok
      Certs.Deg5PE.allDChunks_ok Certs.Deg5PE.allPChunks_ok
      (by rw [homogSqPart_add, hFp_hom, homogSqPart_revPoly hFp_ma, hFp_hom])
      (by show revPoly (Fp + revPoly Fp) = Fp + revPoly Fp
          rw [show revPoly (Fp + revPoly Fp) = revPoly Fp + revPoly (revPoly Fp) from map_add _ _ _, revPoly_invol, add_comm])
      (fun S hS hr ↦ by simp [hFp_tree S hS hr, hrev_tree Fp hFp_tree S hS hr])
      (hdir_add _ _ hFp_dir (by rw [dirDeriv_g4_revPoly hFp_ma, hFp_dir]; simp [revPoly]))
      (hsym_add Fp (revPoly Fp) hsym (symDefectPlus_rev_zero hsym))
  have hPO : Fp - revPoly Fp = 0 :=
    deg5_rev_block_zero false true h5o_len h5o_lt h5o_nd h5o_le h5o_card h5o_cov
      Certs.Deg5PO.col1_ok Certs.Deg5PO.col2_ok Certs.Deg5PO.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg5PO.brows_ok Certs.Deg5PO.cov_ok
      Certs.Deg5PO.allDChunks_ok Certs.Deg5PO.allPChunks_ok
      (by rw [homogSqPart_sub, hFp_hom, homogSqPart_revPoly hFp_ma, hFp_hom])
      (by show revPoly (Fp - revPoly Fp) = -(Fp - revPoly Fp)
          rw [show revPoly (Fp - revPoly Fp) = revPoly Fp - revPoly (revPoly Fp) from map_sub _ _ _, revPoly_invol]; ring)
      (fun S hS hr ↦ by simp [hFp_tree S hS hr, hrev_tree Fp hFp_tree S hS hr])
      (hdir_sub _ _ hFp_dir (by rw [dirDeriv_g4_revPoly hFp_ma, hFp_dir]; simp [revPoly]))
      (hsym_sub Fp (revPoly Fp) hsym (symDefectPlus_rev_zero hsym))
  have hAE : Fm + revPoly Fm = 0 :=
    deg5_rev_block_zero true false h5e_len h5e_lt h5e_nd h5e_le h5e_card h5e_cov
      Certs.Deg5AE.col1_ok Certs.Deg5AE.col2_ok Certs.Deg5AE.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg5AE.brows_ok Certs.Deg5AE.cov_ok
      Certs.Deg5AE.allDChunks_ok Certs.Deg5AE.allPChunks_ok
      (by rw [homogSqPart_add, hFm_hom, homogSqPart_revPoly hFm_ma, hFm_hom])
      (by show revPoly (Fm + revPoly Fm) = Fm + revPoly Fm
          rw [show revPoly (Fm + revPoly Fm) = revPoly Fm + revPoly (revPoly Fm) from map_add _ _ _, revPoly_invol, add_comm])
      (fun S hS hr ↦ by simp [hFm_tree S hS hr, hrev_tree Fm hFm_tree S hS hr])
      (hdir_add _ _ hFm_dir (by rw [dirDeriv_g4_revPoly hFm_ma, hFm_dir]; simp [revPoly]))
      (hanti_add Fm (revPoly Fm) hanti (antiDefectPlus_rev_zero hanti))
  have hAO : Fm - revPoly Fm = 0 :=
    deg5_rev_block_zero true true h5o_len h5o_lt h5o_nd h5o_le h5o_card h5o_cov
      Certs.Deg5AO.col1_ok Certs.Deg5AO.col2_ok Certs.Deg5AO.nf_ok
      (by decide +kernel) (by decide +kernel) Certs.Deg5AO.brows_ok Certs.Deg5AO.cov_ok
      Certs.Deg5AO.allDChunks_ok Certs.Deg5AO.allPChunks_ok
      (by rw [homogSqPart_sub, hFm_hom, homogSqPart_revPoly hFm_ma, hFm_hom])
      (by show revPoly (Fm - revPoly Fm) = -(Fm - revPoly Fm)
          rw [show revPoly (Fm - revPoly Fm) = revPoly Fm - revPoly (revPoly Fm) from map_sub _ _ _, revPoly_invol]; ring)
      (fun S hS hr ↦ by simp [hFm_tree S hS hr, hrev_tree Fm hFm_tree S hS hr])
      (hdir_sub _ _ hFm_dir (by rw [dirDeriv_g4_revPoly hFm_ma, hFm_dir]; simp [revPoly]))
      (hanti_sub Fm (revPoly Fm) hanti (antiDefectPlus_rev_zero hanti))
  have hFp0 : Fp = 0 := by
    have h2 : (C (2 : K)) * Fp = 0 := by
      have : Fp + Fp = 0 := by linear_combination hPE + hPO
      rw [show (C (2 : K)) * Fp = Fp + Fp by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hFm0 : Fm = 0 := by
    have h2 : (C (2 : K)) * Fm = 0 := by
      have : Fm + Fm = 0 := by linear_combination hAE + hAO
      rw [show (C (2 : K)) * Fm = Fm + Fm by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hFlo0 : Flo = 0 := by
    have h2 : (C (2 : K)) * Flo = 0 := by
      have : Flo + Flo = 0 := by linear_combination hFp0 + hFm0
      rw [show (C (2 : K)) * Flo = Flo + Flo by rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring]
      exact this
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hanti0 : antiPoly Fup = 0 := by linear_combination hFp0 - hFlo0
  have hFup0 : Fup = 0 := by rw [← antiPoly_invol Fup, hanti0]; simp [antiPoly]
  exact ⟨hFlo0, hFup0⟩

end CertWiring

/-! ## Section 3: Main Classification & E1-Exclusion Theorems at `r = (1, 1, 1, 1)` -/

section MainTheorems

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
  have hPlo'_g : ∀ v, eval 0 (pderiv v Plo') = 1 := fun v ↦ by
    change eval 0 (pderiv v (mobiusVec (fun w ↦ (-c) (wt4 w).castSucc) Plo)) = 1
    rw [eval_zero_pderiv_mobiusVec _ hPlo0 v, hPlog v]
  have hPup'_g : ∀ v, eval 0 (pderiv v Pup') = 1 := fun v ↦ by
    change eval 0 (pderiv v (mobiusVec (fun w ↦ (-c) (wt4 w).succ) Pup)) = 1
    rw [eval_zero_pderiv_mobiusVec _ hPup0 v, hPupg v]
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
    deg2_sym_eq_zero hHplus_hom hdeg2_sym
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
  obtain ⟨t_raw, ht_raw⟩ := deg2_anti_in_W10 hHminus_hom hdeg2_anti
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
  obtain ⟨ht0, κ, hCplus⟩ := deg3_sym_and_W10_kill hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g hc' t hHlo_W10 hHup_eq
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
  obtain ⟨b_raw, hb_raw⟩ := deg3_anti_span_maj2 hCminus_hom hdeg3_anti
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
  obtain ⟨hPlo'_4, hPup'_4⟩ := deg4_pair_eq_zero (homogSqPart_idemp 4 Plo') (homogSqPart_idemp 4 Pup') hdeg4_def
  -- Step 6: Order-5 zero-matrix `MAJ` kill (`-48 b^2 = 0` → `b = 0`)!
  have hb0 : b = 0 := maj_coeff_eq_zero_of_deg2_deg4_zero hPlo'_ma hPup'_ma hPlo'_0 hPup'_0 hPlo'_g hPup'_g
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
        have hdiff0 : homogSqPart d (Plo' - QPlus κ) = 0 ∧ homogSqPart d (Pup' - QPlus κ) = 0 := by
          by_cases hd5' : d = 5
          · subst hd5'; exact deg5_pair_eq_zero (homogSqPart_idemp 5 _) (homogSqPart_idemp 5 _) hdef_d
          · by_cases hd6' : d = 6
            · subst hd6'
              exact pair_deg6_eq_zero_of_deg5_inj (fun A B hA hB hAB ↦ deg5_pair_eq_zero hA hB hAB)
                (homogSqPart_idemp 6 _) (homogSqPart_idemp 6 _) hdef_d
            · exact pair_ge7_eq_zero (by omega) (homogSqPart_idemp d _) (homogSqPart_idemp d _) hdef_d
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

