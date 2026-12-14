module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagMaster
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Base
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseIIb
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFinalGeo

/-!
# The singular two-lag bridge

The centered pencil is transferred at its actual lowest order. The same reduced
cleared factors supply the multipliers for every member of that pencil.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagSingBridge

open MvPolynomial Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.RegCascade
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open TwoLagProjection TwoLagMaster

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
/-- Recover exactly the prescribed gradient support at a nondegenerate point. -/
theorem normG_support {Q : MvPolynomial (Vertex 4) K} {T : Finset (Fin 4)}
    (hT : SingW3SuppEq Q T) {x : Fin 4 → K} (hx : NondegOnW3 Q T x) :
    (∀ q ∈ T, normG Q x q ≠ 0) ∧ (∀ q ∉ T, normG Q x q = 0) := by
  constructor
  · intro q hq
    have he := hx.2.2 q hq
    rw [eval_clearedGradX Q (lagW3 q) x hx.1] at he
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul he)) hx.2.1
  · intro q hq
    have hz : clearedGradX Q (lagW3 q) = 0 := not_not.mp (fun hn ↦ hq ((hT q).mp hn))
    have he := eval_clearedGradX Q (lagW3 q) x hx.1
    rw [hz, map_zero] at he
    have hd := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx.1)
    simp [normG, hd]

/-- A regular point with the full prescribed support exists. -/
theorem exists_nondeg {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {T : Finset (Fin 4)} (hT : SingW3SuppEq Q T) :
    ∃ x : Fin 4 → K, NondegOnW3 Q T x := by
  classical
  obtain ⟨x, hα, hA, _, hn, _⟩ := exists_generic_x_of_sing h.hQ h.hα
    (T.image lagW3) (by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact (hT q).mpr hq)
  refine ⟨x, hα, hA, ?_⟩
  intro q hq
  rw [eval_clearedGradX Q (lagW3 q) x hα]
  exact mul_ne_zero (pow_ne_zero _ hα) (hn _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩))

omit [CharZero K] [IsAlgClosed K] in
/-- Coprime forms vanishing at the origin generate a two-dimensional pencil. -/
theorem centered_pencil_independent {A B : MvPolynomial (Fin 15) K}
    (hcop : IsRelPrime A B) (hA0 : eval (0 : Fin 15 → K) A = 0)
    (hB0 : eval (0 : Fin 15 → K) B = 0) :
    ∀ s t : K, C s * A + C t * B = 0 → s = 0 ∧ t = 0 := by
  intro s t he
  have hAn := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have ht : t = 0 := by
    by_contra ht
    have hd : A ∣ C t * B := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_left A (C s))
    have hu : IsUnit A := isUnit_of_dvd_unit (hcop.dvd_of_dvd_mul_right hd)
      ((isUnit_iff_ne_zero.mpr ht).map C)
    have hv := hu.map (eval (0 : Fin 15 → K))
    rw [hA0] at hv
    exact not_isUnit_zero hv
  refine ⟨?_, ht⟩
  simp only [ht, map_zero, zero_mul, add_zero] at he
  exact C_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hAn)

/-- The actual first-order matrices at the common layered point. -/
theorem layered_matrix {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) :
    ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η :=
  tauUp_eq_tauMat_of_hW123
    (tauUp_layB_lagW3_eq_w123_of_splitProfX
      (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine h.hΔ hα hA)

/-- Method E2 for every member and every lowest order, with one common character. -/
theorem pencil_transfer {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (b : Fin 5) (hb : eval (baseInit x) (G b) ≠ 0)
    (s t : K) {d : ℕ} (hl : Lowest (C s * centerA Q x + C t * centerB Q x) d)
    (i : Fin 5) :
    RegCascade.pull (regM Q (baseInit x) i)
        (homogeneousComponent d (C s * centerA Q x + C t * centerB Q x)) =
      C (eval (baseInit x) (G i) / eval (baseInit x) (G b)) *
        RegCascade.pull (regM Q (baseInit x) b)
          (homogeneousComponent d (C s * centerA Q x + C t * centerB Q x)) := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨_, _, _, _, _, hF0, hF1, _⟩ := sing_reg_setup h hα hA
  obtain ⟨hclA, hclB⟩ := layered_taylor_clearing hMA hA
    (upLimB_layB_eq_layU hMA h.hΔ hα hA)
  let H : Fin 5 → InitRing K := fun j ↦ C s * hatA Q j + C t * hatB Q j
  have hclear (j : Fin 5) : taylor (baseInit x) (H j) =
      chartMu Q (baseInit x) j * aeval (regF Q (baseInit x) (upperPoint Q x) j)
        (C s * centerA Q x + C t * centerB Q x) := by
    simp only [H, map_add, map_mul, hclA, hclB, aeval_C]
    simp [taylor]
    ring
  have hfactor : H i * G b = H b * G i :=
    pencil_factor_cross hfacA hfacB (C s) (C t) b i
  have hc := congrArg (taylor (baseInit x)) hfactor
  rw [map_mul, map_mul, hclear i, hclear b] at hc
  have ht := transfer_of_series_cross _ hF0 _ hF1
    (fun j ↦ taylor (baseInit x) (G j)) (chartMu Q (baseInit x))
    (fun j ↦ eval (baseInit x) (G j)) ((eval x (allDegA Q)) ^ 4)
    (pow_ne_zero _ hA) (fun j ↦ constantCoeff_taylor _ _)
    (constantCoeff_chartMu hMA x) (mem_pow_iff_hc.mpr hl.2) b i hc
  apply mul_left_cancel₀ (C_ne_zero.mpr hb)
  rw [ht, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb]

/-- Bridge from `SingData` and five nonzero cleared-factor values to the master
obstruction. These values give the same multipliers for the entire centered pencil. -/
theorem twoLag_singData_allUsable_false {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {T : Finset (Fin 4)}
    (hTcase : T = {0,1} ∨ T = {0,2} ∨ T = {0,3} ∨ T = {1,2})
    (hT : SingW3SuppEq Q T) {x : Fin 4 → K} (hx : NondegOnW3 Q T x)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hG : ∀ i, eval (baseInit x) (G i) ≠ 0) : False := by
  obtain ⟨hcop, hA0, hB0, hAm, hBm, _, _, _⟩ := sing_reg_setup h hx.1 hx.2.1
  obtain ⟨hgn, hgz⟩ := normG_support hT hx
  apply twoLag_allUsable_false T hTcase (normG Q x) hgn hgz
    (normC Q x) (normA Q x) (centerA Q x) (centerB Q x)
    (centered_pencil_independent hcop hA0 hB0) hAm hBm
    ⟨by simpa only [eval_zero, constantCoeff_eq] using hA0, by simpa only [eval_zero, constantCoeff_eq] using hB0⟩
    (fun i ↦ eval (baseInit x) (G i) / eval (baseInit x) (G 0))
    (fun i ↦ div_ne_zero (hG i) (hG 0)) 0
  intro s t d hl i z
  have ht := congrArg (eval (embedV5 z))
    (pencil_transfer h hx.1 hx.2.1 hfacA hfacB 0 (hG 0) s t hl i)
  simp only [map_mul, eval_C, RegCascade.eval_pull] at ht
  simpa only [act_regM, layered_matrix h hx.1 hx.2.1,
    restrictV5_embedV5, tauPrimal, Matrix.mulVecLin_apply] using ht

/-- Four-private inverse on face zero, retaining arbitrary lower gradients. -/
def zeroLift (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (y : Fin 15 → K) : Fin 26 → K :=
  sparseVec [
    (1, y 0),
    (6, y 1),
    (7, y 2),
    (8, y 3),
    (9, y 4),
    (21, y 5),
    (20, y 6),
    (19, y 7),
    (18, y 8),
    (17, y 9),
    (16, y 10),
    (25, (y 11 - (c 0 * y 0 + a 5 * y 2 + a 4 * y 3 + a 3 * y 4 + g 1 * y 5 + g 2 * y 6 + g 3 * y 7)) / g 0),
    (24, (y 12 - (c 0 * y 0 + a 5 * y 1 + a 4 * y 3 + a 3 * y 4 + g 1 * y 5 + g 2 * y 8 + g 3 * y 9)) / g 0),
    (23, (y 13 - (c 0 * y 0 + a 5 * y 1 + a 4 * y 2 + a 3 * y 4 + g 1 * y 6 + g 2 * y 8 + g 3 * y 10)) / g 0),
    (22, (y 14 - (c 0 * y 0 + a 5 * y 1 + a 4 * y 2 + a 3 * y 3 + g 1 * y 7 + g 2 * y 9 + g 3 * y 10)) / g 0)]

omit [CharZero K] [IsAlgClosed K] in
/-- Each symmetric target has a symmetric preimage. -/
theorem zeroLift_delta (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (pair : Fin 3) (w : Fin 11 → K) :
    DeltaDirection pair.succ (zeroLift c a g (sigmaEmbed pair w)) := by
  intro col
  fin_cases pair <;> fin_cases col <;>
    simp [zeroLift, sigmaEmbed, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

/-- A finite entry table for the face-zero matrix. -/
def zeroMatrix (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) :
    Matrix (Fin 15) (Fin 26) K :=
  ![Pi.single 1 1,
    Pi.single 6 1,
    Pi.single 7 1,
    Pi.single 8 1,
    Pi.single 9 1,
    Pi.single 21 1,
    Pi.single 20 1,
    Pi.single 19 1,
    Pi.single 18 1,
    Pi.single 17 1,
    Pi.single 16 1,
    ![0, c 0, 0, c 1, c 2, c 3, 0, a 5, a 4, a 3, 0, 0, 0, a 2, a 1, a 0, 0, 0, 0, g 3, g 2, g 1, 0, 0, 0, g 0],
    ![0, c 0, c 1, 0, c 2, c 3, a 5, 0, a 4, a 3, 0, a 2, a 1, 0, 0, a 0, 0, g 3, g 2, 0, 0, g 1, 0, 0, g 0, 0],
    ![0, c 0, c 1, c 2, 0, c 3, a 5, a 4, 0, a 3, a 2, 0, a 1, 0, a 0, 0, g 3, 0, g 2, 0, g 1, 0, 0, g 0, 0, 0],
    ![0, c 0, c 1, c 2, c 3, 0, a 5, a 4, a 3, 0, a 2, a 1, 0, a 0, 0, 0, g 3, g 2, 0, g 1, 0, 0, g 0, 0, 0, 0]]

omit [CharZero K] [IsAlgClosed K] in
theorem zeroMatrix_eq (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) :
    tauMat (fun _ ↦ cagVec c a g) 0 = zeroMatrix c a g := by
  ext r k
  fin_cases r <;> fin_cases k <;> rfl

omit [CharZero K] [IsAlgClosed K] in
/-- The explicit inverse identity for all fourteen gradient entries. -/
theorem zeroLift_image (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hg : g 0 ≠ 0) (y : Fin 15 → K) :
    tauPrimal c a g 0 (zeroLift c a g y) = y := by
  change tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ zeroLift c a g y = y
  rw [zeroMatrix_eq]
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, zeroMatrix, zeroLift, sparseVec,
      Pi.single_apply]
  all_goals (field_simp [hg]; ring)

/-- Surjectivity of the actual series differential at a private-pivot anchor. -/
theorem layered_anchor_onto {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (b : Fin 5) (hb : Anchor (normG Q x) b) :
    Function.Surjective (RegCascade.act (regM Q (baseInit x) b)) := by
  intro y
  obtain ⟨z, hz⟩ := tauPrimal_anchor_surjective (normC Q x) (normA Q x) (normG Q x) b hb y
  refine ⟨embedV5 z, ?_⟩
  rw [act_regM, layered_matrix h hα hA, restrictV5_embedV5]
  exact hz

/-- Once one factor is a unit, an onto face has nonzero multiplier by Method E2. -/
theorem factor_nonzero_of_onto {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (b : Fin 5) (hb : eval (baseInit x) (G b) ≠ 0)
    (i : Fin 5) (hi : Function.Surjective (RegCascade.act (regM Q (baseInit x) i))) :
    eval (baseInit x) (G i) ≠ 0 := by
  obtain ⟨hcop, _, hB0, _, _, _, _, _⟩ := sing_reg_setup h hα hA
  obtain ⟨d, hd⟩ := exists_lowest (centerA Q x)
    (ne_zero_of_isRelPrime_of_eval_zero hcop hB0)
  intro hz
  have ht := pencil_transfer h hα hA hfacA hfacB b hb 1 0 (by simpa using hd) i
  simp only [map_one, one_mul, map_zero, zero_mul, add_zero, hz, zero_div] at ht
  exact pull_ne_zero hi hd.1 (by simpa using ht)

omit [CharZero K] in
/-- The restricted first-order map is onto in nineteen source directions. -/
theorem zero_geoRestrictedM_onto {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) (pair : Fin 3) :
    Function.Surjective (RegCascade.act (geoRestrictedM Q x pair)) := by
  intro w
  let z : Fin 19 → K :=
    fun j ↦ zeroLift c a g (sigmaEmbed pair w) (delta19Rep pair j)
  have hz : restrictV5 (fun S ↦ z (geoDirectionIndex pair S)) =
      zeroLift c a g (sigmaEmbed pair w) := by
    funext col
    simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
      delta19Rep_index]
    exact zeroLift_delta c a g pair w col
  refine ⟨z, ?_⟩
  funext r
  rw [geoRestrictedM_act]
  have hh := hG (fun S ↦ z (geoDirectionIndex pair S))
  rw [hz, show tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ zeroLift c a g (sigmaEmbed pair w) = sigmaEmbed pair w from zeroLift_image c a g hg0 _] at hh
  have he := congrFun (act_regM Q (baseInit x) 0 (fun S ↦ z (geoDirectionIndex pair S)))
    (sigmaRows pair r)
  rw [hh] at he
  exact he.trans (by rw [sigmaEmbed_project, sigmaProject_rows])

omit [CharZero K] in
/-- The nonlinear cleared helper is nonzero on each of the three symmetric loci. -/
theorem zero_geo_l3_hatA_nonzero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) (pair : Fin 3) : deltaMap pair.succ (hatA Q 0) ≠ 0 := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  let μ := geoSeries pair (chartMu Q (baseInit x) 0)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSeries pair (chartMu Q (baseInit x) 0)) = 0 at he
    rw [constantCoeff_geoSeries, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirectionMap, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  apply cleared_nonzero_of_onto
    ((geoSeries pair).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap pair.succ (hatA Q 0)) μ hμ (geoRestrictedF Q x pair)
    (constantCoeff_geoRestrictedF hreg hU pair) (geoRestrictedM Q x pair)
    (coeff_one_geoRestrictedF hreg pair) (zero_geoRestrictedM_onto hG hg0 pair)
    (geoSigmaA_ne_zero hMA hA pair)
  change geoSeries pair (taylor (baseInit x) (deltaMap pair.succ (hatA Q 0))) = _
  rw [geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).1 0, map_mul,
    geoRestrictedF_aeval hMA hA]
  rfl


/-- All two-lag supports containing zero close by the private face-zero chart.
N01 is used only when the second lag is zero; otherwise face one is onto. -/
theorem singData_zero_support_false {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {T : Finset (Fin 4)}
    (hcase : T = {0,1} ∨ T = {0,2} ∨ T = {0,3})
    (hT : SingW3SuppEq Q T) : False := by
  obtain ⟨x, hx⟩ := exists_nondeg h hT
  obtain ⟨hgn, _⟩ := normG_support hT hx
  have hg0 : normG Q x 0 ≠ 0 := hgn 0 (by rcases hcase with rfl | rfl | rfl <;> decide)
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact one_ne_zero
  obtain ⟨N, D, G, _, _, hfacA, hfacB⟩ :=
    cleared_reduced hCQ.multiAffine hCQ.consistent
      (hatA_ne_zero hCQ.multiAffine hCQ.irreducible ht 0)
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (G i)
  have hγ0 : γ 0 ≠ 0 := anchor_unit_zero hCQ.multiAffine hCQ.irreducible h.hΔ
    hx.1 hx.2.1 hg0 (hfacA 0) (hfacB 0)
  have hrest (p : Fin 3) : γ p.succ.castSucc = γ p.succ.succ :=
    gamma_link hfacA hfacB x p.succ
      ⟨0, Or.inl (zero_geo_l3_hatA_nonzero hCQ.multiAffine h.hΔ hx.1 hx.2.1
        (fun η ↦ layered_matrix h hx.1 hx.2.1 η 0) hg0 p)⟩
  have hγ1 : γ 1 ≠ 0 := by
    by_cases hg1 : normG Q x 1 = 0
    · have hnv := Sing0N01.not_van01 hCQ.multiAffine hCQ.irreducible
        h.hQ.degreeOf_eq_one h.hΔ hx.1 hx.2.1 hg0
        (by rw [hg1, add_zero]; exact hg0) hfacA hfacB
      have hlink : deltaMap 0 (G 0) = deltaMap 0 (G 1) := by
        by_cases hD : deltaMap 0 D = 0
        · have hN : deltaMap 0 N ≠ 0 := fun hz ↦ hnv ⟨hz, hD⟩
          have he := delta_hatB Q 0
          change deltaMap 0 (hatB Q 0) = deltaMap 0 (hatB Q 1) at he
          rw [hfacB 0, hfacB 1, map_mul, map_mul, map_neg, map_neg] at he
          exact mul_right_cancel₀ hN (neg_injective (by simpa only [neg_mul] using he))
        · have he := delta_hatA Q 0
          change deltaMap 0 (hatA Q 0) = deltaMap 0 (hatA Q 1) at he
          rw [hfacA 0, hfacA 1, map_mul, map_mul] at he
          exact mul_right_cancel₀ hD he
      have he := congrArg (eval (baseInit x)) hlink
      have he' : γ 0 = γ 1 := by simpa only [eval_deltaMap_layered] using he
      exact he' ▸ hγ0
    · exact factor_nonzero_of_onto h hx.1 hx.2.1 hfacA hfacB 0 hγ0 1
        (layered_anchor_onto h hx.1 hx.2.1 1 (by
          constructor <;> intro p hp <;> fin_cases p <;> simp_all))
  apply twoLag_singData_allUsable_false h
    (by rcases hcase with h01 | h02 | h03
        · exact Or.inl h01
        · exact Or.inr (Or.inl h02)
        · exact Or.inr (Or.inr (Or.inl h03))) hT hx hfacA hfacB
  intro i
  have h12 : γ 1 = γ 2 := hrest 0
  have h23 : γ 2 = γ 3 := hrest 1
  have h34 : γ 3 = γ 4 := hrest 2
  fin_cases i
  · exact hγ0
  · exact hγ1
  · change γ 2 ≠ 0
    rw [← h12]
    exact hγ1
  · change γ 3 ≠ 0
    rw [← h23, ← h12]
    exact hγ1
  · change γ 4 ≠ 0
    rw [← h34, ← h23, ← h12]
    exact hγ1

/-- Unconditional closure of singular support `{0,1}`. -/
theorem singCell01_direct (Q : MvPolynomial (Vertex 4) K)
    (h : SingData Q) (hT : SingW3SuppEq Q {0,1}) : False :=
  singData_zero_support_false h (Or.inl rfl) hT

/-- Unconditional closure of singular support `{0,2}`. -/
theorem singCell02_direct (Q : MvPolynomial (Vertex 4) K)
    (h : SingData Q) (hT : SingW3SuppEq Q {0,2}) : False :=
  singData_zero_support_false h (Or.inr (Or.inl rfl)) hT

/-- Unconditional closure of singular support `{0,3}`. -/
theorem singCell03_direct (Q : MvPolynomial (Vertex 4) K)
    (h : SingData Q) (hT : SingW3SuppEq Q {0,3}) : False :=
  singData_zero_support_false h (Or.inr (Or.inr rfl)) hT

/-- The face-one matrix on the six-coordinate zero stratum. -/
def oneMatrix (a0 a1 a3 g1 g2 : K) : Matrix (Fin 15) (Fin 26) K :=
  ![Pi.single 2 1,
    Pi.single 6 1,
    Pi.single 10 1,
    Pi.single 11 1,
    Pi.single 12 1,
    Pi.single 24 1,
    Pi.single 23 1,
    Pi.single 22 1,
    Pi.single 18 1,
    Pi.single 17 1,
    Pi.single 16 1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a3, 0, a1, a0, 0, 0, 0, 0, 0, 0, 0, g2, g1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, a3, 0, 0, a1, 0, 0, a0, 0, 0, g2, 0, 0, g1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, a3, 0, 0, a1, 0, a0, 0, 0, 0, g2, 0, g1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, a3, 0, 0, a1, 0, a0, 0, 0, 0, g2, 0, g1, 0, 0, 0, 0, 0, 0]]

omit [CharZero K] [IsAlgClosed K] in
theorem oneMatrix_eq (a0 a1 a3 g1 g2 : K) :
    tauMat (fun _ ↦ cagVec (fun _ ↦ 0) ![a0,a1,0,a3,0,0] ![0,g1,g2,0]) 1 =
      oneMatrix a0 a1 a3 g1 g2 := by
  ext r k
  fin_cases r <;> fin_cases k <;> rfl

/-- Three private orbits complete the eight direct symmetric coordinates. -/
def oneLift (a0 a1 a3 g1 g2 : K) (w : Fin 11 → K) : Fin 26 → K :=
  let z := (w 8 - (a3 * w 3 + g1 * w 4 + g2 * w 4)) / (a0 + a1)
  let t := (w 9 - (a1 * w 3 + g2 * w 6) - a0 * z) / g1
  let u := (w 10 - (a1 * w 2 + g2 * w 7)) / g1
  sparseVec [
    (2, w 0),
    (6, w 1),
    (10, w 2),
    (11, w 2),
    (12, w 3),
    (24, w 4),
    (23, w 4),
    (22, w 5),
    (18, w 6),
    (17, w 7),
    (16, w 7),
    (14, z), (15, z), (20, t), (21, t), (19, u)]

omit [CharZero K] [IsAlgClosed K] in
/-- Symmetry of the constructed source direction. -/
theorem oneLift_delta (a0 a1 a3 g1 g2 : K) (w : Fin 11 → K) :
    DeltaDirection 2 (oneLift a0 a1 a3 g1 g2 w) := by
  intro k
  fin_cases k <;>
    simp [oneLift, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

omit [CharZero K] [IsAlgClosed K] in
/-- The extra weight-two pivot is exactly `a0 + a1`. -/
theorem oneLift_image (a0 a1 a3 g1 g2 : K) (hg1 : g1 ≠ 0)
    (ha : a0 + a1 ≠ 0) (w : Fin 11 → K) :
    tauMat (fun _ ↦ cagVec (fun _ ↦ 0) ![a0,a1,0,a3,0,0] ![0,g1,g2,0]) 1 *ᵥ
      oneLift a0 a1 a3 g1 g2 w = sigmaEmbed 1 w := by
  rw [oneMatrix_eq]
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, oneMatrix, oneLift, sparseVec,
      Pi.single_apply, sigmaEmbed]
  all_goals (field_simp [hg1, ha]; ring)

/-- Finite nonlinear output codes on face one and the pair-23 locus. -/
def oneUpperCode (r : Fin 15) : Option (InitialVertex 4 ⊕ Fin 5) :=
  let S := Fin.insertNth (1 : Fin 5) true (v4Low r)
  if h : weight S < 4 then some (Sum.inl (deltaRep 2 ⟨S, h⟩))
  else if weight S = 4 then some (Sum.inr (geoFaceRep 1 (missCoord S)))
  else none

omit [Field K] [CharZero K] [IsAlgClosed K] in
theorem oneUpperCode_project (r : Fin 15) :
    oneUpperCode r = oneUpperCode (sigmaRows 1 (sigmaProject 1 r)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simp_all
  apply hinj
  apply Prod.ext
  · revert r; decide
  · revert r; decide

omit [CharZero K] in
/-- The fifteen upper series fold into eleven independent target coordinates. -/
theorem one_upper_code {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (r : Fin 15) :
    geoSeries 1 (regUpSer Q (baseInit x) 1 (v4Low r)) =
      (oneUpperCode r).elim 0 (Sum.elim
        (fun M ↦ geoSeries 1 (regPath (baseInit x) M))
        (fun m ↦ -geoSeries 1 (regSB Q (baseInit x) m) *
          geoSeries 1 (regInv Q (baseInit x) m))) := by
  unfold regUpSer oneUpperCode
  dsimp only
  split_ifs with hw hw4
  · simp only [Option.elim_some, Sum.elim_inl]
    exact (geoSeries_regPath_delta x 1 _).symm
  · simp only [map_mul, map_neg, Option.elim_some, Sum.elim_inr, geoFaceRep]
    split_ifs with hm
    · rw [hm, geoSeries_lowerB_pair hMA x 1, geoSeries_inverse_pair hMA hA 1]
    · rfl
  · simp

def oneF (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r : Fin 11) :
    Ser (Fin 19) K :=
  geoSeries 1 (regF Q (baseInit x) (upperPoint Q x) 1 (sigmaRows 1 r))

omit [CharZero K] in
theorem oneF_image {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (r : Fin 15) :
    geoSeries 1 (regF Q (baseInit x) (upperPoint Q x) 1 r) = oneF Q x (sigmaProject 1 r) := by
  unfold oneF regF
  simp only [map_sub, geoSeries, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    geoDirectionMap]
  change geoSeries 1 (regUpSer Q (baseInit x) 1 (v4Low r)) - _ =
    geoSeries 1 (regUpSer Q (baseInit x) 1 (v4Low (sigmaRows 1 (sigmaProject 1 r)))) - _
  rw [one_upper_code hMA hA, one_upper_code hMA hA,
    oneUpperCode_project, geo_upperPoint_project]

def oneM (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (r : Fin 11) (j : Fin 19) : K :=
  ∑ S : Vertex 5, regM Q (baseInit x) 1 (sigmaRows 1 r) S *
    if geoDirectionIndex 1 S = j then 1 else 0

omit [CharZero K] in
theorem oneM_linForm (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r : Fin 11) :
    geoDirectionMap 1 (linForm (regM Q (baseInit x) 1 (sigmaRows 1 r))) =
      linForm (oneM Q x r) := by
  apply MvPolynomial.funext
  intro w
  rw [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.eval_linForm]
  simp only [oneM, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp [Function.comp_apply, mul_ite, ite_mul]

omit [CharZero K] in
theorem oneM_act (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (w : Fin 19 → K) (r : Fin 11) :
    RegCascade.act (oneM Q x) w r =
      RegCascade.act (regM Q (baseInit x) 1) (fun S ↦ w (geoDirectionIndex 1 S)) (sigmaRows 1 r) := by
  have he := congrArg (eval w) (oneM_linForm Q x r)
  simpa only [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.act,
    Function.comp_apply] using he.symm

/-- The pair-23 helper links whenever the extra weight-two pivot is nonzero. -/
theorem one_hatA_nonzero {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) {a0 a1 a3 g1 g2 : K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 1) =
      tauMat (fun _ ↦ cagVec (fun _ ↦ 0) ![a0,a1,0,a3,0,0] ![0,g1,g2,0]) 1 *ᵥ restrictV5 η)
    (hg1 : g1 ≠ 0) (ha : a0 + a1 ≠ 0) : deltaMap 2 (hatA Q 1) ≠ 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]; exact hA
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  have honto : Function.Surjective (RegCascade.act (oneM Q x)) := by
    intro w
    let z : Fin 19 → K := fun j ↦ oneLift a0 a1 a3 g1 g2 w (delta19Rep 1 j)
    have hz : restrictV5 (fun S ↦ z (geoDirectionIndex 1 S)) = oneLift a0 a1 a3 g1 g2 w := by
      funext col
      simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
        delta19Rep_index]
      exact oneLift_delta a0 a1 a3 g1 g2 w col
    refine ⟨z, ?_⟩
    funext r
    rw [oneM_act]
    have hh := hG (fun S ↦ z (geoDirectionIndex 1 S))
    rw [hz, oneLift_image a0 a1 a3 g1 g2 hg1 ha] at hh
    have he := congrFun (act_regM Q (baseInit x) 1 (fun S ↦ z (geoDirectionIndex 1 S)))
      (sigmaRows 1 r)
    rw [hh] at he
    exact he.trans (by rw [sigmaEmbed_project, sigmaProject_rows])
  have hF0 (r : Fin 11) : PowerSeries.constantCoeff (oneF Q x r) = 0 := by
    rw [oneF, constantCoeff_geoSeries, constantCoeff_regF hreg hU, map_zero]
  have hF1 (r : Fin 11) : PowerSeries.coeff 1 (oneF Q x r) = linForm (oneM Q x r) := by
    rw [oneF, coeff_geoSeries, coeff_one_regF hreg, oneM_linForm]
  have hμ : geoSeries 1 (chartMu Q (baseInit x) 1) ≠ 0 := by
    intro hz
    have he := congrArg (fun S ↦ eval (0 : Fin 19 → K) (PowerSeries.constantCoeff S)) hz
    simp only [constantCoeff_geoSeries, constantCoeff_chartMu hMA, geoDirectionMap,
      rename_C, eval_C, map_zero] at he
    exact pow_ne_zero 4 hA he
  apply cleared_nonzero_of_onto
    ((geoSeries 1).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap 2 (hatA Q 1)) _ hμ (oneF Q x) hF0 (oneM Q x) hF1 honto
    (geoSigmaA_ne_zero hMA hA 1)
  change geoSeries 1 (taylor (baseInit x) (deltaMap 2 (hatA Q 1))) = _
  have hd : geoSeries 1 (taylor (baseInit x) (deltaMap 2 (hatA Q 1))) =
      geoSeries 1 (taylor (baseInit x) (hatA Q 1)) := geoSeries_taylor_delta x 1 (hatA Q 1)
  rw [hd, (layered_taylor_clearing hMA hA hU).1 1, map_mul]
  congr 1
  change geoSeries 1 (aeval (regF Q (baseInit x) (upperPoint Q x) 1) (centerA Q x)) =
    aeval (oneF Q x) (rename (sigmaProject 1) (centerA Q x))
  induction (centerA Q x) using MvPolynomial.induction_on with
  | C a => simp [geoSeries, geoDirectionMap]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P r hP => simp only [map_mul, aeval_X, rename_X, hP]; rw [oneF_image hMA hA]

omit [CharZero K] [IsAlgClosed K] in
/-- Any one of the six private lower coefficients completes face three to rank fifteen. -/
theorem three_onto (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 : K) (hg2 : g2 ≠ 0)
    (hn : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ a2 = 0 ∧ a4 = 0 ∧ a5 = 0)) :
    S03Onto (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) 3 := by
  intro U hU
  have h11 : U 11 = 0 := (mul_eq_zero.mp (by simpa only [s12ColN_3_23] using hU 23)).resolve_right hg2
  have h12 : U 12 = 0 := (mul_eq_zero.mp (by simpa only [s12ColN_3_20] using hU 20)).resolve_right hg2
  have h13 : U 13 = 0 := (mul_eq_zero.mp (by simpa only [s12ColN_3_18] using hU 18)).resolve_right hg2
  have h14 : U 14 = 0 := by
    by_contra hu
    apply hn
    have hc0 : U 14 * c0 = 0 := by simpa [s12ColN_3_1, h12, h13] using hU 1
    have hc1 : U 14 * c1 = 0 := by simpa [s12ColN_3_2, h11, h13] using hU 2
    have hc2 : U 14 * c2 = 0 := by simpa [s12ColN_3_3, h11, h12] using hU 3
    have ha2 : U 14 * a2 = 0 := by simpa [s12ColN_3_10, h11] using hU 10
    have ha4 : U 14 * a4 = 0 := by simpa [s12ColN_3_7, h12] using hU 7
    have ha5 : U 14 * a5 = 0 := by simpa [s12ColN_3_6, h13] using hU 6
    exact ⟨(mul_eq_zero.mp hc0).resolve_left hu, (mul_eq_zero.mp hc1).resolve_left hu,
      (mul_eq_zero.mp hc2).resolve_left hu, (mul_eq_zero.mp ha2).resolve_left hu,
      (mul_eq_zero.mp ha4).resolve_left hu, (mul_eq_zero.mp ha5).resolve_left hu⟩
  funext r
  fin_cases r
  · simpa [s12ColN_3_4, h11, h12, h13, h14] using hU 4
  · simpa [s12ColN_3_8, h11, h12, h13, h14] using hU 8
  · simpa [s12ColN_3_11, h11, h12, h13, h14] using hU 11
  · simpa [s12ColN_3_13, h11, h12, h13, h14] using hU 13
  · simpa [s12ColN_3_15, h11, h12, h13, h14] using hU 15
  · simpa [s12ColN_3_25, h11, h12, h13, h14] using hU 25
  · simpa [s12ColN_3_24, h11, h12, h13, h14] using hU 24
  · simpa [s12ColN_3_22, h11, h12, h13, h14] using hU 22
  · simpa [s12ColN_3_21, h11, h12, h13, h14] using hU 21
  · simpa [s12ColN_3_19, h11, h12, h13, h14] using hU 19
  · simpa [s12ColN_3_17, h11, h12, h13, h14] using hU 17
  · exact h11
  · exact h12
  · exact h13
  · exact h14

/-- A zero face-three multiplier forces precisely the retained `Z4c` leaf. -/
theorem three_zero_Z4c {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {1,2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {1,2} x)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hb : eval (baseInit x) (G 2) ≠ 0) (hz : eval (baseInit x) (G 3) = 0) :
    S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5) := by
  obtain ⟨hgn, hgz⟩ := normG_support hT hx
  have hg0 := hgz 0 (by decide)
  have hg3 := hgz 3 (by decide)
  have hg1 := hgn 1 (by decide)
  have hg2 := hgn 2 (by decide)
  have hν : cagVec (normC Q x) (normA Q x) (normG Q x) =
      s12Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3)
        (normA Q x 4) (normA Q x 5) (normG Q x 1) (normG Q x 2) := by
    funext r; fin_cases r <;> simp [cagVec, s12Nu, hg0, hg3]
  have hG := layered_matrix h hx.1 hx.2.1
  rw [hν] at hG
  have hsix : normC Q x 0 = 0 ∧ normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧
      normA Q x 2 = 0 ∧ normA Q x 4 = 0 ∧ normA Q x 5 = 0 := by
    by_contra hn
    exact factor_nonzero_of_onto h hx.1 hx.2.1 hfacA hfacB 2 hb 3
      (regM_onto hG (three_onto _ _ _ _ _ _ _ _ _ _ _ _ hg2 hn)) hz
  obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5⟩ := hsix
  have hc3 : normC Q x 3 = 0 := by
    have hs := sum_norm_w1_eq_zero_of_wronskian0
      (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine h.hΔ h.hW0 hx.1
    change normC Q x 0 + normC Q x 1 + normC Q x 2 + normC Q x 3 = 0 at hs
    simpa [hc0, hc1, hc2] using hs
  have ha01 : normA Q x 0 + normA Q x 1 = 0 := by
    by_contra hn
    have hspec : cagVec (normC Q x) (normA Q x) (normG Q x) =
        cagVec (fun _ ↦ 0) ![normA Q x 0,normA Q x 1,0,normA Q x 3,0,0]
          ![0,normG Q x 1,normG Q x 2,0] := by
      funext r; fin_cases r <;> simp [cagVec, hc0, hc1, hc2, hc3, ha2, ha4, ha5, hg0, hg3]
    have hh := one_hatA_nonzero h hx.1 hx.2.1
      (fun η ↦ by simpa only [hspec] using layered_matrix h hx.1 hx.2.1 η 1) hg1 hn
    have hl : eval (baseInit x) (G 2) = eval (baseInit x) (G 3) :=
      gamma_link hfacA hfacB x 2 ⟨1, Or.inl hh⟩
    exact hb (hl.trans hz)
  exact ⟨ha5, ha4, ha2, ha01, hc3, hc2, hc1, hc0⟩

/-- Polynomial values of a cleared factor on the full layered profile space. -/
def layeredFactor (P : InitRing K) : MvPolynomial (Fin 4) K :=
  aeval (IntegrableSystems.BHCC.GlobalO1LevelIdeal.w3PerturbInit
    (X 0) (X 1) (X 2) (X 3) (fun _ ↦ 0) 0) P

omit [CharZero K] [IsAlgClosed K] in
theorem eval_layeredFactor (P : InitRing K) (x : Fin 4 → K) :
    eval x (layeredFactor P) = eval (baseInit x) P := by
  rw [layeredFactor, RegCascade.eval_aeval_rc]
  apply congrArg (fun f : InitialVertex 4 → K ↦ eval f P)
  funext M
  simp only [IntegrableSystems.BHCC.GlobalO1LevelIdeal.w3PerturbInit,
    baseInit, layB, zero_mul, add_zero]
  split_ifs <;> simp

/-- A nonzero auxiliary polynomial can be avoided while retaining exact support. -/
theorem exists_nondeg_avoiding {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {T : Finset (Fin 4)} (hT : SingW3SuppEq Q T)
    {E : MvPolynomial (Fin 4) K} (hE : E ≠ 0) :
    ∃ x : Fin 4 → K, NondegOnW3 Q T x ∧ eval x E ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := exists_nondeg h hT
  have hmid (x : Fin 4 → K) : x ∘ Fin.succ = midTriple x := by
    funext i; fin_cases i <;> rfl
  have hα : rename Fin.succ (allDegAlpha Q) ≠ 0 := by
    intro hz
    apply hy.1
    have he := congrArg (eval y) hz
    simpa only [eval_rename, hmid, map_zero] using he
  have hA : allDegA Q ≠ 0 := fun hz ↦ hy.2.1 (by rw [hz, map_zero])
  have hprod : (∏ q ∈ T, clearedGradX Q (lagW3 q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq ↦ (hT q).mpr hq)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hA) hprod) hE)
  simp only [map_mul, eval_rename, hmid, map_prod, mul_ne_zero_iff] at hx
  exact ⟨x, ⟨hx.1.1.1, hx.1.1.2, Finset.prod_ne_zero_iff.mp hx.1.2⟩, hx.2⟩

/-- The two outer links make multipliers one and three sufficient in support `{1,2}`. -/
theorem sing12_nonzero_false {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {1,2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {1,2} x)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (h1 : eval (baseInit x) (G 1) ≠ 0) (h3 : eval (baseInit x) (G 3) ≠ 0) : False := by
  obtain ⟨hgn, _⟩ := normG_support hT hx
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hb := Sing12Core.anchor_unit_two hCQ.multiAffine hCQ.irreducible h.hΔ hx.1 hx.2.1
    (hgn 1 (by decide)) (hgn 2 (by decide)) (hfacA 2) (hfacB 2)
  have h01 : eval (baseInit x) (G 0) = eval (baseInit x) (G 1) :=
    gamma_link hfacA hfacB x 0
      ⟨2, Or.inl (delta01_hatA2_ne_zero h hx.1 hx.2.1 (hgn 2 (by decide)))⟩
  have h34 : eval (baseInit x) (G 3) = eval (baseInit x) (G 4) :=
    gamma_link hfacA hfacB x 3
      ⟨2, Or.inl (Sing12Core.delta34_hatA2_ne_zero h hx.1 hx.2.1 (hgn 1 (by decide)))⟩
  apply twoLag_singData_allUsable_false h (Or.inr (Or.inr (Or.inr rfl))) hT hx hfacA hfacB
  intro i
  fin_cases i
  · exact h01.symm ▸ h1
  · exact h1
  · exact hb
  · exact h3
  · exact h34 ▸ h3

omit [CharZero K] [IsAlgClosed K] in
/-- Layered evaluation is invariant under reversal of the initial directions. -/
private theorem eval_revInitRing_layered (P : InitRing K) (x : Fin 4 → K) :
    eval (baseInit x) (Sing12Core.revInitRing P) = eval (baseInit x) P := by
  rw [Sing12Core.revInitRing, eval_rename]
  apply congrArg (fun f : InitialVertex 4 → K ↦ eval f P)
  funext M
  simp [baseInit, layB, IntegrableSystems.BHCC.GlobalO1LevelIdeal.w3PerturbInit,
    Sing12Core.revInitVertex, Sing12Core.weight_revVertex5, Function.comp_apply]

/-- Close a globally vanishing face-three multiplier using the one retained leaf. -/
theorem sing12_three_zero_false
    (hZ4c : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1,2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1,2} x →
        S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False)
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1,2})
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hz : ∀ x : Fin 4 → K, eval (baseInit x) (G 3) = 0) : False := by
  apply hZ4c Q h hT
  intro x hx
  obtain ⟨hgn, _⟩ := normG_support hT hx
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  exact three_zero_Z4c h hT hx hfacA hfacB
    (Sing12Core.anchor_unit_two hCQ.multiAffine hCQ.irreducible h.hΔ hx.1 hx.2.1
      (hgn 1 (by decide)) (hgn 2 (by decide)) (hfacA 2) (hfacB 2)) (hz x)

/-- Closure of `{1,2}` from the single genuine `Z4c` leaf. Reversal supplies `Z5c`.
The product of the two layered multiplier polynomials selects one global alternative. -/
theorem singCell12_of_Z4c
    (hZ4c : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1,2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1,2} x →
        S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False)
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1,2}) : False := by
  classical
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact one_ne_zero
  obtain ⟨N, D, G, _, _, hfacA, hfacB⟩ :=
    cleared_reduced hCQ.multiAffine hCQ.consistent
      (hatA_ne_zero hCQ.multiAffine hCQ.irreducible ht 0)
  have hzero : layeredFactor (G 3) = 0 ∨ layeredFactor (G 1) = 0 := by
    by_cases h3 : layeredFactor (G 3) = 0
    · exact Or.inl h3
    right
    by_contra h1
    obtain ⟨x, hx, he⟩ := exists_nondeg_avoiding h hT (mul_ne_zero h1 h3)
    have he' : eval (baseInit x) (G 1) ≠ 0 ∧ eval (baseInit x) (G 3) ≠ 0 := by
      simpa only [map_mul, mul_ne_zero_iff, eval_layeredFactor] using he
    exact sing12_nonzero_false h hT hx hfacA hfacB he'.1 he'.2
  rcases hzero with h3 | h1
  · apply sing12_three_zero_false hZ4c h hT hfacA hfacB
    intro x
    rw [← eval_layeredFactor, h3, map_zero]
  · have hTr : SingW3SuppEq (revDirPoly Q) {1,2} := by
      have hi : ({1,2} : Finset (Fin 4)).image Fin.rev = {1,2} := by decide
      simpa only [hi] using singW3SuppEq_revDirPoly hT
    let Gr : Fin 5 → InitRing K := fun i ↦ Sing12Core.revInitRing (G i.rev)
    have hfacAr (i : Fin 5) :
        hatA (revDirPoly Q) i = Gr i * Sing12Core.revInitRing D := by
      have he := Sing12Core.revInitRing_hatA Q i.rev
      rw [Fin.rev_rev] at he
      rw [← he, hfacA, map_mul]
    have hfacBr (i : Fin 5) :
        hatB (revDirPoly Q) i = -Gr i * Sing12Core.revInitRing N := by
      have he := Sing12Core.revInitRing_hatB Q i.rev
      rw [Fin.rev_rev] at he
      rw [← he, hfacB, map_mul, map_neg]
    apply sing12_three_zero_false hZ4c (singData_revDirPoly h) hTr hfacAr hfacBr
    intro x
    change eval (baseInit x) (Sing12Core.revInitRing (G 1)) = 0
    rw [eval_revInitRing_layered, ← eval_layeredFactor, h1, map_zero]

/-- The assembly interface ignores its now redundant cofactor locus. -/
theorem o1SingCell01_direct : O1SingCell01 K :=
  fun Q h hT _ ↦ singCell01_direct Q h hT

/-- The assembly interface ignores its now redundant cofactor locus. -/
theorem o1SingCell02_direct : O1SingCell02 K :=
  fun Q h hT _ ↦ singCell02_direct Q h hT

/-- The assembly interface ignores its now redundant cofactor locus. -/
theorem o1SingCell03_direct : O1SingCell03 K :=
  fun Q h hT _ ↦ singCell03_direct Q h hT

/-- The fourth assembly interface needs only the genuine retained `Z4c` leaf. -/
theorem o1SingCell12_of_Z4c
    (hZ4c : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1,2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1,2} x →
        S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False) :
    O1SingCell12 K :=
  fun Q h hT _ ↦ singCell12_of_Z4c hZ4c Q h hT

#print axioms twoLag_singData_allUsable_false
#print axioms singCell01_direct
#print axioms singCell02_direct
#print axioms singCell03_direct
#print axioms singCell12_of_Z4c
#print axioms o1SingCell01_direct
#print axioms o1SingCell02_direct
#print axioms o1SingCell03_direct
#print axioms o1SingCell12_of_Z4c

end IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagSingBridge

end
