/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly01Sing
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSheetN
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksChart
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksL3Cert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCert

/-!
# Sing {0,1}: two-anchor and two-form consumers, conditional drafts

NOT COMPILED. No added assumption supplies either `Sing01GeometryAvailable` or
`Sing01ClassificationAvailable`. The declarations at the end therefore do NOT
establish unconditional residual leaves or unconditional `O1SingCell01 K`.
The first hook is the unfinished E2 local-chart/L3 construction. The second
is the invariant-polynomial and finite-coefficient bridge to the exact generated
certificates. All orders are included, with no order-two assumption.

The scratch companions `World2S2ZSing01USClassify` and
`World2S2ZSing01USPivotCharts` now contain source-only translation and pivot-section
drafts. `World2S2ZSing01USAssembly` contains the exact chart dispatcher and R handlers.
Its alternative endpoint still requires twelve exceptional polynomial bounds;
it does not discharge `Sing01ClassificationAvailable`. The existing signatures
below therefore retain that hypothesis. See `DESIGN_01_CLASSIFY.md` for the gap.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open MvPolynomial Function Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade (Ser linForm)
open UnitLinks
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Two anchor units and only links 12, 23, 34. There is no link-01 input. -/
structure Sing01Geometry (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) where
  N : InitRing K
  D : InitRing K
  G : Fin 5 → InitRing K
  denominator_ne_zero : D ≠ 0
  reduced : IsRelPrime N D
  factorA : ∀ i, hatA Q i = G i * D
  factorB : ∀ i, hatB Q i = -G i * N
  unit0 : eval (baseInit x) (G 0) ≠ 0
  unit1 : eval (baseInit x) (G 1) ≠ 0
  helpers : ∀ c : Fin 4, c ≠ 0 → ∃ d : Fin 5,
    deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0

/-- The remaining geometric construction, explicitly unproved. -/
def Sing01GeometryAvailable (K : Type*) [Field K] : Prop :=
  ∀ (Q : MvPolynomial (Vertex 4) K), SingData Q → SingW3SuppEq Q {0, 1} →
    ∀ (x : Fin 4 → K), NondegOnW3 Q {0, 1} x → Nonempty (Sing01Geometry Q x)

namespace Sing01Geometry
variable {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}

def gamma (data : Sing01Geometry Q x) (i : Fin 5) : K := eval (baseInit x) (data.G i)

theorem gamma_ne_zero (data : Sing01Geometry Q x) : ∀ i, data.gamma i ≠ 0 := by
  have h12 : data.gamma 1 = data.gamma 2 :=
    gamma_link data.factorA data.factorB x 1 (data.helpers 1 (by decide))
  have h23 : data.gamma 2 = data.gamma 3 :=
    gamma_link data.factorA data.factorB x 2 (data.helpers 2 (by decide))
  have h34 : data.gamma 3 = data.gamma 4 :=
    gamma_link data.factorA data.factorB x 3 (data.helpers 3 (by decide))
  intro i
  fin_cases i
  · exact data.unit0
  · exact data.unit1
  · exact fun hz ↦ data.unit1 (h12.trans hz)
  · exact fun hz ↦ data.unit1 (h12.trans (h23.trans hz))
  · exact fun hz ↦ data.unit1 (h12.trans (h23.trans (h34.trans hz)))

theorem gamma_eq_one (data : Sing01Geometry Q x) (i : Fin 5) (hi : i ≠ 0) :
    data.gamma i = data.gamma 1 := by
  have h12 := gamma_link data.factorA data.factorB x 1 (data.helpers 1 (by decide))
  have h23 := gamma_link data.factorA data.factorB x 2 (data.helpers 2 (by decide))
  have h34 := gamma_link data.factorA data.factorB x 3 (data.helpers 3 (by decide))
  fin_cases i
  · exact False.elim (hi rfl)
  · rfl
  · exact h12.symm
  · exact h23.symm.trans h12.symm
  · exact h34.symm.trans (h23.symm.trans h12.symm)
end Sing01Geometry

/-- The fixed nonzero eigenvalue is shared by every member of the pencil. -/
def Sing01Admissible (M : Fin 5 → Fin 15 → Vertex 5 → K) (q : K)
    (P : MvPolynomial (Fin 15) K) : Prop :=
  ∀ i : Fin 5, i ≠ 0 → C q * RegCascade.pull (M i) P = RegCascade.pull (M 0) P

/-- Pure first-order polynomial classification. Exact coefficient certificates support
this interface, but its arbitrary-polynomial bridge and branch assembly are NOT proved here. -/
structure Sing01LinearBound (M : Fin 5 → Fin 15 → Vertex 5 → K) (q : K) : Prop where
  degree : ∀ (P : MvPolynomial (Fin 15) K) (d : ℕ), 0 < d → P.IsHomogeneous d →
    (∀ r, P.degreeOf r ≤ 1) → Sing01Admissible M q P → P ≠ 0 → d = 1
  line : ∀ (P R : MvPolynomial (Fin 15) K), P.IsHomogeneous 1 → R.IsHomogeneous 1 →
    (∀ r, P.degreeOf r ≤ 1) → (∀ r, R.degreeOf r ≤ 1) →
    Sing01Admissible M q P → Sing01Admissible M q R → P ≠ 0 →
      ∃ c : K, R = C c * P

/-- An algebraic hook, not a supplied theorem or a restatement of the Sing contradiction. -/
def Sing01ClassificationAvailable (K : Type*) [Field K] : Prop :=
  ∀ (Q : MvPolynomial (Vertex 4) K), SingData Q → SingW3SuppEq Q {0, 1} →
    ∀ (x : Fin 4 → K), NondegOnW3 Q {0, 1} x →
      S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
        (normG Q x 0) (normG Q x 1) →
      ∀ q : K, q ≠ 0 → Sing01LinearBound (regM Q (baseInit x)) q

private theorem pencil_ma {A B : MvPolynomial (Fin 15) K}
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1) (s t : K) :
    ∀ r, (C s * A + C t * B).degreeOf r ≤ 1 := by
  intro r
  exact (degreeOf_add_le r _ _).trans (max_le
    ((degreeOf_C_mul_le A r s).trans (hA r))
    ((degreeOf_C_mul_le B r t).trans (hB r)))

private theorem degreeOf_homogeneousComponent_le (n : ℕ)
    (P : MvPolynomial (Fin 15) K) (r : Fin 15) :
    (homogeneousComponent n P).degreeOf r ≤ P.degreeOf r := by
  classical
  apply degreeOf_le_iff.mpr
  intro e he
  rw [support_homogeneousComponent] at he
  exact monomial_le_degreeOf r (Finset.mem_filter.mp he).1

private theorem order_pos {P : MvPolynomial (Fin 15) K} {n : ℕ}
    (h0 : eval (0 : Fin 15 → K) P = 0) (hL : homogeneousComponent n P ≠ 0) : 0 < n := by
  have hcoeff : P.coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using h0
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  exact hL (by simp [homogeneousComponent_zero, hcoeff])

private theorem mem_one {P : MvPolynomial (Fin 15) K}
    (h0 : eval (0 : Fin 15 → K) P = 0) : P ∈ idealOfVars (Fin 15) K ^ 1 := by
  apply RegCascade.mem_pow_iff_hc.mpr
  intro m hm
  have hm0 : m = 0 := by omega
  subst m
  have hcoeff : P.coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using h0
  simp [homogeneousComponent_zero, hcoeff]

/-- Two-form cancellation. The remainder is a constant linear combination, so it
stays multiaffine. No order-two hypothesis occurs in the statement. -/
theorem sing01_twoForm_false {A B : MvPolynomial (Fin 15) K}
    (hcop : IsRelPrime A B) (hA0 : eval (0 : Fin 15 → K) A = 0)
    (hB0 : eval (0 : Fin 15 → K) B = 0)
    (hdegree : ∀ (s t : K) (n : ℕ),
      (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (C s * A + C t * B) ≠ 0 → n = 1)
    (hline : homogeneousComponent 1 A ≠ 0 → ∃ c : K,
      homogeneousComponent 1 B = C c * homogeneousComponent 1 A) : False := by
  have hA := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨a, ha, hLa, -⟩ := RegCascade.exists_order hA
  have ha1 : a = 1 := hdegree 1 0 a (by simpa using ha) (by simpa using hLa)
  subst a
  obtain ⟨c, hc⟩ := hline hLa
  have hcop' : IsRelPrime A (B - C c * A) := by simpa using hcop
  have hP : B - C c * A ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop'.symm hA0
  obtain ⟨n, hn, hLn, -⟩ := RegCascade.exists_order hP
  have hident : C (-c) * A + C 1 * B = B - C c * A := by
    rw [map_neg, map_one]
    ring
  have hn1 : n = 1 := hdegree (-c) 1 n (by rwa [hident]) (by rwa [hident])
  subst n
  apply hLn
  rw [map_sub, homogeneousComponent_C_mul, hc]
  ring

/-- The E2 transfer for every pencil member, using the actual common Taylor scale. -/
theorem sing01_pencil_transfer {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 1} x) (data : Sing01Geometry Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff
      (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1
      (regF Q (baseInit x) (upperPoint Q x) i r) = linForm (regM Q (baseInit x) i r))
    (s t : K) {n : ℕ}
    (hP : (C s * centerA Q x + C t * centerB Q x) ∈ idealOfVars (Fin 15) K ^ n) :
    Sing01Admissible (regM Q (baseInit x)) (data.gamma 0 / data.gamma 1)
      (homogeneousComponent n (C s * centerA Q x + C t * centerB Q x)) := by
  let P := C s * centerA Q x + C t * centerB Q x
  let H : Fin 5 → InitRing K := fun i ↦ C s * hatA Q i + C t * hatB Q i
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hMA hx.2.1
    (upLimB_layB_eq_layU hMA h.hΔ hx.1 hx.2.1)
  have hc (i : Fin 5) : taylor (baseInit x) (H i) = chartMu Q (baseInit x) i *
      aeval (regF Q (baseInit x) (upperPoint Q x) i) P := by
    dsimp only [H, P]
    simp only [map_add, map_mul, algHom_C, hclearA, hclearB]
    ring
  have hfac (i : Fin 5) : H i * data.G 0 = H 0 * data.G i := by
    dsimp only [H]
    rw [data.factorA i, data.factorA 0, data.factorB i, data.factorB 0]
    ring
  intro i hi
  have hid := congrArg (taylor (baseInit x)) (hfac i)
  rw [map_mul, map_mul, hc i, hc 0] at hid
  have he := transfer_of_series_cross _ hF0 _ hF1
    (fun i ↦ taylor (baseInit x) (data.G i)) (chartMu Q (baseInit x)) data.gamma
    (eval x (allDegA Q) ^ 4) (pow_ne_zero 4 hx.2.1)
    (fun i ↦ constantCoeff_taylor _ _) (constantCoeff_chartMu hMA x) hP 0 i hid
  rw [data.gamma_eq_one i hi] at he
  have hγ : (C (data.gamma 1) : MvPolynomial (Vertex 5) K) ≠ 0 := by
    exact C_ne_zero.mpr data.unit1
  apply mul_left_cancel₀ hγ
  have hq : (C (data.gamma 1) : MvPolynomial (Vertex 5) K) *
      C (data.gamma 0 / data.gamma 1) = C (data.gamma 0) := by
    rw [← map_mul, mul_div_cancel₀ _ (show data.gamma 1 ≠ 0 from data.unit1)]
  rw [← mul_assoc, hq]
  exact he

/-- Complete point consumer conditional on the two explicit interfaces. -/
theorem sing01US_point {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 1}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 1} x)
    (data : Sing01Geometry Q x)
    (hbound : ∀ q : K, q ≠ 0 → Sing01LinearBound (regM Q (baseInit x)) q) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, hAma, hBma, hF0, hF1, -⟩ := sing_reg_setup h hx.1 hx.2.1
  let q := data.gamma 0 / data.gamma 1
  have hq : q ≠ 0 := div_ne_zero data.unit0 data.unit1
  have hb := hbound q hq
  have hma (s t : K) (n : ℕ) :
      ∀ r, (homogeneousComponent n (C s * centerA Q x + C t * centerB Q x)).degreeOf r ≤ 1 :=
    fun r ↦ (degreeOf_homogeneousComponent_le _ _ _).trans (pencil_ma hAma hBma s t r)
  have hadm (s t : K) (n : ℕ)
      (hP : (C s * centerA Q x + C t * centerB Q x) ∈ idealOfVars (Fin 15) K ^ n) :=
    sing01_pencil_transfer h hx data hF0 hF1 s t hP
  have hzero (s t : K) : eval (0 : Fin 15 → K)
      (C s * centerA Q x + C t * centerB Q x) = 0 := by
    simp only [map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero]
  apply sing01_twoForm_false hcop hA0 hB0
  · intro s t n hn hL
    exact hb.degree _ n (order_pos (hzero s t) hL)
      (homogeneousComponent_isHomogeneous _ _) (hma s t n) (hadm s t n hn) hL
  · intro hA1
    have hAmem := mem_one hA0
    have hBmem := mem_one hB0
    exact hb.line _ _ (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_isHomogeneous _ _)
      (fun r ↦ (degreeOf_homogeneousComponent_le _ _ _).trans (hAma r))
      (fun r ↦ (degreeOf_homogeneousComponent_le _ _ _).trans (hBma r))
      (by simpa using hadm 1 0 1 (by simpa using hAmem))
      (by simpa using hadm 0 1 1 (by simpa using hBmem)) hA1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

namespace IntegrableSystems.BHCC.GlobalO1
open MvPolynomial IntegrableSystems.Cube IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Conditional residual Z11; both unresolved interfaces remain visible. -/
theorem o1Sing01Z11 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z11 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inl (hall x hnx)
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z12; both unresolved interfaces remain visible. -/
theorem o1Sing01Z12 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z12 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inl (hall x hnx))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z13; both unresolved interfaces remain visible. -/
theorem o1Sing01Z13 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z13 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inl (hall x hnx)))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z14; both unresolved interfaces remain visible. -/
theorem o1Sing01Z14 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z14 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z16; both unresolved interfaces remain visible. -/
theorem o1Sing01Z16 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z16 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx)))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z17; both unresolved interfaces remain visible. -/
theorem o1Sing01Z17 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z17 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z18; both unresolved interfaces remain visible. -/
theorem o1Sing01Z18 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z18 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx)))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z32; both unresolved interfaces remain visible. -/
theorem o1Sing01Z32 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z32 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx))))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z35; both unresolved interfaces remain visible. -/
theorem o1Sing01Z35 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z35 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx)))))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z311; both unresolved interfaces remain visible. -/
theorem o1Sing01Z311 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z311 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hall x hnx))))))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional residual Z344; both unresolved interfaces remain visible. -/
theorem o1Sing01Z344 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1Sing01Z344 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s01NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 1} x := s01_nondeg_of_eval hx
  obtain ⟨data⟩ := hgeo Q h hT x hnx
  have hExc : S01ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
      (normG Q x 0) (normG Q x 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hall x hnx))))))))))
  exact sing01US_point h hT hnx data (hfinite Q h hT x hnx hExc)

/-- Conditional eleven-leaf assembly. This is not an unconditional cell closure. -/
theorem o1SingCell01 (hgeo : Sing01GeometryAvailable K)
    (hfinite : Sing01ClassificationAvailable K) : O1SingCell01 K :=
  o1SingCell01_of_residual
    (o1Sing01Z11 hgeo hfinite)
    (o1Sing01Z12 hgeo hfinite)
    (o1Sing01Z13 hgeo hfinite)
    (o1Sing01Z14 hgeo hfinite)
    (o1Sing01Z16 hgeo hfinite)
    (o1Sing01Z17 hgeo hfinite)
    (o1Sing01Z18 hgeo hfinite)
    (o1Sing01Z32 hgeo hfinite)
    (o1Sing01Z35 hgeo hfinite)
    (o1Sing01Z311 hgeo hfinite)
    (o1Sing01Z344 hgeo hfinite)

end IntegrableSystems.BHCC.GlobalO1

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open MvPolynomial Function Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open UnitLinks
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The two anchors and the last three links suffice for all usable sources. -/
theorem sing01US_usable {M : Fin 5 → Fin 15 → Vertex 5 → K}
    {L : MvPolynomial (Fin 15) K} {q : K}
    (honto0 : Function.Surjective (RegCascade.act (M 0))) (hL : L ≠ 0)
    (hAd : Sing01Admissible M q L) :
    ∀ i ∈ (Set.univ : Set (Fin 5)), RegCascade.pull (M i) L ≠ 0 := by
  have h0 := RegCascade.pull_ne_zero honto0 hL
  intro i _ hz
  by_cases hi : i = 0
  · subst i
    exact h0 hz
  · have he := hAd i hi
    rw [hz, mul_zero] at he
    exact h0 he.symm

/-- Conversion of a generated line certificate to the exact primal R interface. -/
theorem sing01US_regClosure {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {nu lam : Fin 15 → K} (Dom : Finset (Fin 5))
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ nu) i *ᵥ restrictV5 η)
    (hc : ∀ W : Set (Fin 15 → K), RLDualInv Dom Finset.univ nu W →
      ∀ U ∈ W, ∃ t : K, U = t • lam) :
    ∀ T : Submodule K (Fin 15 → K),
      (∀ i ∈ (Dom : Set (Fin 5)), ∀ j ∈ (Set.univ : Set (Fin 5)),
        ∀ n : Vertex 5 → K, RegCascade.act (regM Q (baseInit x) j) n ∈ T →
          RegCascade.act (regM Q (baseInit x) i) n ∈ T) →
      ∀ e : Fin 15 → K, ∑ v, lam v * e v = 0 → e ∈ T := by
  classical
  intro T hT e he
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Finset.univ T
    (fun i hi j _ n hn ↦ hT i (by simpa using hi) j (Set.mem_univ _) n hn)
  refine hW2 e fun U hU ↦ ?_
  obtain ⟨t, rfl⟩ := hc W hW1 U hU
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]

/-- R closes every rank-fourteen chart, with no finite-classification hypothesis.
Both orders of A and B are covered, including order one. -/
theorem sing01US_R_point {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 1}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 1} x)
    (data : Sing01Geometry Q x) {nu lam : Fin 15 → K} (Dom : Finset (Fin 5))
    (hzero : (0 : Fin 5) ∈ Dom)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ nu) i *ᵥ restrictV5 η)
    (hon : ∀ i ∈ Dom, S03Onto nu i)
    (hc : ∀ W : Set (Fin 15 → K), RLDualInv Dom Finset.univ nu W →
      ∀ U ∈ W, ∃ t : K, U = t • lam) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hx.1 hx.2.1
  have honto : ∀ i ∈ (Dom : Set (Fin 5)),
      Function.Surjective (RegCascade.act (regM Q (baseInit x) i)) :=
    fun i hi ↦ regM_onto hG (hon i (by simpa using hi))
  have honto0 := regM_onto hG (hon 0 hzero)
  have hA : centerA Q x ≠ 0 := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : centerB Q x ≠ 0 := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := RegCascade.exists_order hA
  obtain ⟨b, hBb, hLb, -⟩ := RegCascade.exists_order hB
  rcases le_total a b with hab | hba
  · have hAd : Sing01Admissible (regM Q (baseInit x))
        (data.gamma 0 / data.gamma 1) (homogeneousComponent a (centerA Q x)) := by
      simpa using sing01_pencil_transfer h hx data hF0 hF1 1 0 (by simpa using hAa)
    exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa (Dom : Set (Fin 5)) Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ hcr i j) honto
      (sing01US_usable honto0 hLa hAd) lam (sing01US_regClosure Dom hG hc)
  · have hAd : Sing01Admissible (regM Q (baseInit x))
        (data.gamma 0 / data.gamma 1) (homogeneousComponent b (centerB Q x)) := by
      simpa using sing01_pencil_transfer h hx data hF0 hF1 0 1 (by simpa using hBb)
    exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop.symm hB0 b hBb (Ideal.pow_le_pow_right hba hAa) hLb (Dom : Set (Fin 5)) Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ by linear_combination hcr j i) honto
      (sing01US_usable honto0 hLb hAd) lam (sing01US_regClosure Dom hG hc)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
