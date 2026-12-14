/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFinalGeo
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreCharacters
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreOrder
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain

/-!
# Sing `{1,2}` Core: `g₁ ≠ 0` Scaling Normalization, Tangent Linearization, and Order Bounds

This module connects the geometric bridge (`World2S2ZSing12CoreFinalGeo`) with the normalized
core character collapse (`World2S2ZSing12CoreCharacters`) and order bounds
(`World2S2ZSing12CoreOrder`):

1. **`coreNorm g₁`**: exact diagonal + `legacyRow` automorphism sending arbitrary `g₁ ≠ 0, g₂ ≠ 0`
   to the normalized Jacobian `J (g₂ / g₁) d`.
2. **Lemma 6 linearization at `Y₀ = layU Q x`**:
   - `sigma12_outer_dvd_leading`: `sigmaOuter0 (1 + ρ) * sigmaOuter3 (1 + ρ)` divides
     `rename sigma12Slot (homogeneousComponent n (coreNorm g₁ P))`;
   - `tangent01_leading_zero` & `tangent23_leading_zero`: vanishing on `Tangent01 ρ` and
     `Tangent23 ρ` via formal power-series graph lifts;
   - `tangent12_leading_zero`: vanishing on `Tangent12` when `φ = c₀` is constant (`ρ = -1`).
3. **Pointwise order bounds**:
   - `sing12_core_order_ge_four`: for every `NondegOnW3 Q {1,2} x` on the core under `DoubleVAN`,
     both `centerA Q x` and `centerB Q x` lie in `idealOfVars (Fin 15) K ^ 4`.
   - `sing12_core_const_phi_order_ge_five`: if additionally `phi.p = Polynomial.C c₀ * phi.q`,
     then `C c₀ * centerA Q x + centerB Q x ∈ idealOfVars (Fin 15) K ^ 5`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: The `g₁ ≠ 0` Scaling Normalization `coreNorm` -/

/-- Diagonal weight scaling the four lag variables (`11..14`) by `h` and fixing `0..10`. -/
def coreScale (h : K) (r : Fin 15) : K :=
  if r.val < 11 then 1 else h

/-- Normalization automorphism sending `v4Low` coordinates with `(g₁, g₂)` to normalized
`legacyRow` coordinates with `(1, g₂ / g₁)`. -/
def coreNorm (h : K) : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 15) K :=
  aeval fun r ↦ C (coreScale h r) * X (legacyRow r)

private theorem legacyRow_involutive : ∀ r : Fin 15, legacyRow (legacyRow r) = r := by decide

private theorem legacyRow_injective : Function.Injective legacyRow :=
  Function.Involutive.injective legacyRow_involutive

private theorem coreScale_legacyRow (h : K) (r : Fin 15) :
    coreScale h (legacyRow r) = coreScale h r := by
  fin_cases r <;> rfl

private theorem coreScale_mul (h1 h2 : K) (r : Fin 15) :
    coreScale h1 r * coreScale h2 r = coreScale (h1 * h2) r := by
  fin_cases r <;> simp [coreScale]

private theorem coreScale_one (r : Fin 15) : coreScale (1 : K) r = 1 := by
  fin_cases r <;> simp [coreScale]

theorem coreNorm_comp_inv {h : K} (hh : h ≠ 0) (P : MvPolynomial (Fin 15) K) :
    coreNorm h⁻¹ (coreNorm h P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [coreNorm]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, map_mul, hp]
    simp only [coreNorm, aeval_X, aeval_C, map_mul, MvPolynomial.algebraMap_eq,
      legacyRow_involutive, coreScale_legacyRow]
    rw [← mul_assoc (C (coreScale h r)), ← map_mul, coreScale_mul, mul_inv_cancel₀ hh,
      coreScale_one, map_one, one_mul]

theorem coreNorm_inv_comp {h : K} (hh : h ≠ 0) (P : MvPolynomial (Fin 15) K) :
    coreNorm h (coreNorm h⁻¹ P) = P := by
  simpa only [inv_inv] using coreNorm_comp_inv (inv_ne_zero hh) P

/-- `coreNorm h` as an algebra equivalence for `h ≠ 0`. -/
def coreNormEquiv {h : K} (hh : h ≠ 0) :
    MvPolynomial (Fin 15) K ≃ₐ[K] MvPolynomial (Fin 15) K :=
  AlgEquiv.ofAlgHom (coreNorm h) (coreNorm h⁻¹)
    (AlgHom.ext (coreNorm_inv_comp hh)) (AlgHom.ext (coreNorm_comp_inv hh))

theorem isRelPrime_coreNorm {h : K} (hh : h ≠ 0) {A B : MvPolynomial (Fin 15) K}
    (hcop : IsRelPrime A B) : IsRelPrime (coreNorm h A) (coreNorm h B) := by
  intro r hrA hrB
  have hrA' : coreNorm h⁻¹ r ∣ A := by
    obtain ⟨u, hu⟩ := hrA
    refine ⟨coreNorm h⁻¹ u, ?_⟩
    have := congrArg (coreNorm h⁻¹) hu
    rwa [coreNorm_comp_inv hh, map_mul] at this
  have hrB' : coreNorm h⁻¹ r ∣ B := by
    obtain ⟨u, hu⟩ := hrB
    refine ⟨coreNorm h⁻¹ u, ?_⟩
    have := congrArg (coreNorm h⁻¹) hu
    rwa [coreNorm_comp_inv hh, map_mul] at this
  have hu : IsUnit (coreNorm h⁻¹ r) := hcop hrA' hrB'
  have hm := hu.map (coreNorm h).toRingHom
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coreNorm_inv_comp hh] using hm

theorem eval_coreNorm (h : K) (y : Fin 15 → K) (P : MvPolynomial (Fin 15) K) :
    eval y (coreNorm h P) = eval (fun r ↦ coreScale h r * y (legacyRow r)) P := by
  rw [coreNorm, RegCascade.eval_aeval_rc]
  refine congrArg (fun f ↦ eval f P) (funext fun r ↦ by simp)

theorem eval_zero_coreNorm (h : K) {P : MvPolynomial (Fin 15) K}
    (h0 : eval (0 : Fin 15 → K) P = 0) : eval (0 : Fin 15 → K) (coreNorm h P) = 0 := by
  rw [eval_coreNorm]
  have hz : (fun r : Fin 15 ↦ coreScale h r * (0 : Fin 15 → K) (legacyRow r)) = 0 := by
    funext r; simp
  rw [hz]
  exact h0

private theorem coreNorm_monomial (h : K) (m : Fin 15 →₀ ℕ) (a : K) :
    coreNorm h (monomial m a) =
      monomial (m.mapDomain legacyRow) (a * ∏ r : Fin 15, coreScale h r ^ m r) := by
  rw [coreNorm, aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← mul_assoc, ← map_mul]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1
  refine Finset.prod_bij (fun r _ ↦ legacyRow r) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hEq ↦ legacyRow_injective hEq)
    (fun r _ ↦ ⟨legacyRow r, Finset.mem_univ _, legacyRow_involutive r⟩) fun r _ ↦ ?_
  rw [Finsupp.mapDomain_apply_of_injective legacyRow_injective]

theorem coreNorm_isHomogeneous (h : K) {n : ℕ} {P : MvPolynomial (Fin 15) K}
    (hP : P.IsHomogeneous n) : (coreNorm h P).IsHomogeneous n := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [coreNorm_monomial]
  have hd : ∑ r ∈ m.support, m r = n := (hP.degree_eq_sum_deg_support hm).symm
  have hdeg : (m.mapDomain legacyRow).degree = n := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
    have hsum : ∑ r : Fin 15, (m.mapDomain legacyRow) r = ∑ r : Fin 15, m r := by
      refine Finset.sum_bij (fun r _ ↦ legacyRow r) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hEq ↦ legacyRow_injective hEq)
        (fun r _ ↦ ⟨legacyRow r, Finset.mem_univ _, legacyRow_involutive r⟩) fun r _ ↦ ?_
      have h1 := Finsupp.mapDomain_apply_of_injective legacyRow_injective m (legacyRow r)
      rw [legacyRow_involutive] at h1
      exact h1
    rw [hsum, ← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), hd]
  exact isHomogeneous_monomial _ hdeg

theorem homogeneousComponent_coreNorm (h : K) (n : ℕ) (P : MvPolynomial (Fin 15) K) :
    homogeneousComponent n (coreNorm h P) = coreNorm h (homogeneousComponent n P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single n]
  · exact homogeneousComponent_eq_self (coreNorm_isHomogeneous h (homogeneousComponent_isHomogeneous n P))
  · intro b _ hb
    have hhom := coreNorm_isHomogeneous h (homogeneousComponent_isHomogeneous b P)
    ext d
    simp only [coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hdn
    · exact hhom.coeff_eq_zero (by omega)
    · rfl
  · intro hn
    have hz : homogeneousComponent n P = 0 :=
      homogeneousComponent_eq_zero n P (by
        by_contra hle; exact hn (Finset.mem_range.mpr (by omega)))
    rw [hz, map_zero, map_zero]

private theorem rename_isHomogeneous {σ τ : Type*} (f : σ → τ) {n : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsHomogeneous n) : (rename f P).IsHomogeneous n := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [rename_monomial]
  have hd : m.degree = n := by
    rw [Finsupp.degree_apply]
    exact (hP.degree_eq_sum_deg_support hm).symm
  have hdeg : (m.mapDomain f).degree = n := by
    change (m.mapDomain f).sum (fun _ k ↦ k) = n
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact hd
  exact isHomogeneous_monomial _ hdeg

private theorem homogeneousComponent_rename {σ τ : Type*} (f : σ → τ) (n : ℕ)
    (P : MvPolynomial σ K) :
    homogeneousComponent n (rename f P) = rename f (homogeneousComponent n P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single n]
  · exact homogeneousComponent_eq_self (rename_isHomogeneous f (homogeneousComponent_isHomogeneous n P))
  · intro b _ hb
    have hhom := rename_isHomogeneous f (homogeneousComponent_isHomogeneous b P)
    ext d
    simp only [coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hdn
    · exact hhom.coeff_eq_zero (by omega)
    · rfl
  · intro hn
    have hz : homogeneousComponent n P = 0 :=
      homogeneousComponent_eq_zero n P (by
        by_contra hle; exact hn (Finset.mem_range.mpr (by omega)))
    rw [hz, map_zero, map_zero]

theorem mem_idealOfVars_pow_coreNorm_iff {h : K} (hh : h ≠ 0) {n : ℕ}
    {P : MvPolynomial (Fin 15) K} :
    coreNorm h P ∈ idealOfVars (Fin 15) K ^ n ↔ P ∈ idealOfVars (Fin 15) K ^ n := by
  rw [RegCascade.mem_pow_iff_hc, RegCascade.mem_pow_iff_hc]
  constructor
  · intro hm m hmn
    have h1 := hm m hmn
    rw [homogeneousComponent_coreNorm] at h1
    have h2 := congrArg (coreNorm h⁻¹) h1
    rwa [coreNorm_comp_inv hh, map_zero] at h2
  · intro hm m hmn
    rw [homogeneousComponent_coreNorm, hm m hmn, map_zero]

theorem degreeOf_coreNorm_le (h : K) (P : MvPolynomial (Fin 15) K) (r : Fin 15) :
    (coreNorm h P).degreeOf r ≤ P.degreeOf (legacyRow r) := by
  rw [P.as_sum, map_sum, degreeOf_le_iff]
  intro d hd
  have hsup := support_sum hd
  rw [Finset.mem_biUnion] at hsup
  obtain ⟨m, hm, hdm⟩ := hsup
  rw [coreNorm_monomial] at hdm
  have heq : d = m.mapDomain legacyRow :=
    Finset.mem_singleton.mp (support_monomial_subset hdm)
  have hmr : (m.mapDomain legacyRow) r = m (legacyRow r) := by
    have h1 := Finsupp.mapDomain_apply_of_injective legacyRow_injective m (legacyRow r)
    rwa [legacyRow_involutive] at h1
  rw [heq, hmr, ← P.as_sum]
  exact monomial_le_degreeOf (legacyRow r) hm

/-! ### Section 2: Intertwining `tauMat` / `regM` with `J rho d` -/

private theorem tauMat_core_col0 (g1 g2 : K) (d : Fin 5) (r : Fin 15) :
    tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 0 0 0 g1 g2) d r 0 = 0 := by
  rw [tauMat_const_eq_s03EntryCode]
  have hcode : ∀ (d' : Fin 5) (r' : Fin 15),
      s03EntryCode d' r' 0 = none ∨ s03EntryCode d' r' 0 = some (some 0) := by decide
  rcases hcode d r with h | h <;> simp [h, s12Nu]

theorem tauMat_core_eq_J {g1 g2 : K} (hg1 : g1 ≠ 0) (d : Fin 5) (r : Fin 15) (c : Fin 25) :
    tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 0 0 0 g1 g2) d (legacyRow r) c.succ =
      coreScale g1 r * J (g2 / g1) d r c := by
  rw [J_eq_tauMat, tauMat_const_eq_s03EntryCode, tauMat_const_eq_s03EntryCode]
  have hcode : ∀ (d' : Fin 5) (r' : Fin 15) (c' : Fin 25),
      (match s03EntryCode d' (legacyRow r') c'.succ with
      | none => true
      | some none => decide (r'.val < 11)
      | some (some _) => decide (¬ (r'.val < 11))) = true := by decide
  have hc := hcode d r c
  cases h : s03EntryCode d (legacyRow r) c.succ with
  | none => simp
  | some opt =>
    rw [h] at hc
    cases opt with
    | none =>
      have hlt : r.val < 11 := of_decide_eq_true hc
      simp [coreScale, hlt]
    | some k =>
      have hnlt : ¬ r.val < 11 := of_decide_eq_true hc
      simp only [coreScale, hnlt, ite_false]
      fin_cases k <;> simp [nu, s12Nu, mul_div_cancel₀ _ hg1]

theorem core_regM_intertwine {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc : ∀ p : Fin 4, normC Q x p = 0) (ha : ∀ r : Fin 6, normA Q x r = 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (d : Fin 5) (u : Fin 25 → K) (P : MvPolynomial (Fin 15) K) :
    eval (J (normG Q x 2 / normG Q x 1) d *ᵥ u) (coreNorm (normG Q x 1) P) =
      eval (embedV5 (Fin.cons 0 u)) (RegCascade.pull (regM Q (baseInit x) d) P) := by
  have hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 0 0 0 (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by
    have h0 := tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA hΔ hα hA)
    have hnu : cagVec (normC Q x) (normA Q x) (normG Q x) =
        s12Nu 0 0 0 0 0 0 0 0 0 0 (normG Q x 1) (normG Q x 2) := by
      rw [cagVec_eq_s12Nu _ _ _ hg0 hg3]
      simp [hc, ha]
    change ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η at h0
    simpa only [hnu] using h0
  rw [RegCascade.eval_pull, regM_embedV5 hG, eval_coreNorm]
  refine congrArg (fun f ↦ eval f P) (funext fun r ↦ ?_)
  have hr : r = legacyRow (legacyRow r) := (legacyRow_involutive r).symm
  conv_rhs => rw [hr]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ (n := 25)]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tauMat_core_eq_J hg1 d (legacyRow r) c, coreScale_legacyRow, mul_assoc]

theorem pull_J_eq_zero_of_pull_regM_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc : ∀ p : Fin 4, normC Q x p = 0) (ha : ∀ r : Fin 6, normA Q x r = 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (d : Fin 5) {P : MvPolynomial (Fin 15) K}
    (hp : RegCascade.pull (regM Q (baseInit x) d) P = 0) :
    RegCascade.pull (J (normG Q x 2 / normG Q x 1) d) (coreNorm (normG Q x 1) P) = 0 := by
  apply MvPolynomial.funext
  intro u
  have hev : eval u (RegCascade.pull (J (normG Q x 2 / normG Q x 1) d) (coreNorm (normG Q x 1) P)) =
      eval (J (normG Q x 2 / normG Q x 1) d *ᵥ u) (coreNorm (normG Q x 1) P) :=
    RegCascade.eval_pull (M := (J (normG Q x 2 / normG Q x 1) d : Fin 15 → Fin 25 → K)) u _
  rw [hev, map_zero, core_regM_intertwine hMA hΔ hα hA hc ha hg0 hg3 hg1 d u P, hp, map_zero]

/-! ### Section 3: Formal Power Series Linearization & Lemma 6 Tangents -/

private theorem coeff_aeval_powerSeries_of_mem {σ : Type*} [Fintype σ]
    {F : σ → PowerSeries K} (hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0)
    {P : MvPolynomial σ K} {n : ℕ} (hP : P ∈ idealOfVars σ K ^ n) :
    PowerSeries.coeff n (aeval F P) =
      eval (fun v ↦ PowerSeries.coeff 1 (F v)) (homogeneousComponent n P) := by
  choose G hG using fun v ↦ PowerSeries.X_dvd_iff.mpr (hF0 v)
  have hFG : F = fun v ↦ PowerSeries.X * G v := funext hG
  have hc1 : (fun v ↦ PowerSeries.coeff 1 (F v)) = fun v ↦ PowerSeries.constantCoeff (G v) := by
    funext v
    rw [hG v, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_succ_X_mul 0 (G v)
  have hhom : aeval F (homogeneousComponent n P) =
      PowerSeries.X ^ n * aeval G (homogeneousComponent n P) := by
    have hP0 := homogeneousComponent_isHomogeneous n P
    have hsum : ∀ f : σ → PowerSeries K,
        aeval f (homogeneousComponent n P) =
          ∑ s ∈ (homogeneousComponent n P).support,
            aeval f (monomial s ((homogeneousComponent n P).coeff s)) := fun f ↦ by
      conv_lhs => rw [(homogeneousComponent n P).as_sum]
      rw [map_sum]
    rw [hsum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hd : ∑ i ∈ s.support, s i = n := (hP0.degree_eq_sum_deg_support hs).symm
    rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
    simp only [hFG, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
    ring
  have hrem : (PowerSeries.X : PowerSeries K) ^ (n + 1) ∣ aeval F (P - homogeneousComponent n P) := by
    have h1 : idealOfVars σ K ≤ Ideal.comap (aeval F) (Ideal.span {(PowerSeries.X : PowerSeries K)}) := by
      rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, aeval_X, Ideal.mem_span_singleton]
      exact PowerSeries.X_dvd_iff.mpr (hF0 v)
    have h3 := ((Ideal.pow_right_mono h1 (n + 1)).trans (Ideal.le_comap_pow _ (n + 1)))
      (RegCascade.sub_hc_mem hP)
    rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  obtain ⟨r, hr⟩ := hrem
  have hsplit : aeval F P = PowerSeries.X ^ n * (aeval G (homogeneousComponent n P) + PowerSeries.X * r) := by
    have hadd : P = homogeneousComponent n P + (P - homogeneousComponent n P) := by ring
    conv_lhs => rw [hadd]
    rw [map_add, hhom, hr, pow_succ]
    ring
  have h0n : PowerSeries.coeff n (PowerSeries.X ^ n * (aeval G (homogeneousComponent n P) + PowerSeries.X * r)) =
      PowerSeries.constantCoeff (aeval G (homogeneousComponent n P) + PowerSeries.X * r) := by
    simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      PowerSeries.coeff_X_pow_mul (aeval G (homogeneousComponent n P) + PowerSeries.X * r) n 0
  rw [hsplit, h0n, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero, hc1]
  induction homogeneousComponent n P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp => simp [map_mul, hp]

private theorem powerSeries_coeff1_mul (f g : PowerSeries K) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul,
    show (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide),
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem powerSeries_poly_eval₂_coeff0 (g : Polynomial K) (a b : K) :
    PowerSeries.constantCoeff (g.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)) =
      g.eval a := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n c => simp [Polynomial.eval₂_monomial]

private theorem powerSeries_poly_eval₂_coeff1 (g : Polynomial K) (a b : K) :
    PowerSeries.coeff 1 (g.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)) =
      (Polynomial.derivative g).eval a * b := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]; ring
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have hpow : ∀ m : ℕ,
        PowerSeries.coeff 1 ((PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ m) =
          (m : K) * a ^ (m - 1) * b := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, powerSeries_coeff1_mul]
        have h0 : PowerSeries.constantCoeff ((PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ k) =
            a ^ k := by
          rw [map_pow, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, mul_zero, add_zero]
        have h1 : PowerSeries.coeff 1 (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) = b := by
          simp
        have h0' : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) = a := by
          simp
        rw [h0, h1, h0', ih]
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel, Nat.cast_succ]
          ring
    rw [PowerSeries.coeff_C_mul, hpow n]
    ring

private theorem powerSeries_quot_curve {p q : Polynomial K} {a b : K} (hq : q.eval a ≠ 0) :
    let Pser := p.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)
    let Qser := q.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)
    ∃ u : (PowerSeries K)ˣ, (u : PowerSeries K) = Qser ∧
      let γ : PowerSeries K := Pser * (↑(u⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)
      PowerSeries.constantCoeff γ = 0 ∧
      PowerSeries.coeff 1 γ =
        ((Polynomial.derivative p).eval a * q.eval a - p.eval a * (Polynomial.derivative q).eval a) /
          q.eval a ^ 2 * b := by
  intro Pser Qser
  have hu_is : IsUnit Qser :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [powerSeries_poly_eval₂_coeff0]; exact isUnit_iff_ne_zero.mpr hq)
  obtain ⟨u, hu⟩ := hu_is
  have hmul_u : (u : PowerSeries K) * (↑(u⁻¹) : PowerSeries K) = 1 := Units.mul_inv u
  have hinv0 : PowerSeries.constantCoeff (↑(u⁻¹) : PowerSeries K) = (q.eval a)⁻¹ := by
    have h1 := congrArg PowerSeries.constantCoeff hmul_u
    rw [map_mul, map_one, hu, powerSeries_poly_eval₂_coeff0] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hγ0 : PowerSeries.constantCoeff
      (Pser * (↑(u⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)) = 0 := by
    simp only [Pser, map_sub, map_mul, PowerSeries.constantCoeff_C, powerSeries_poly_eval₂_coeff0, hinv0,
      div_eq_mul_inv, sub_self]
  refine ⟨u, hu, hγ0, ?_⟩
  set γ : PowerSeries K := Pser * (↑(u⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)
  have hmul : Qser * γ = Pser - PowerSeries.C (p.eval a / q.eval a) * Qser := by
    have h1 : Qser * (↑(u⁻¹) : PowerSeries K) = 1 := by rw [← hu]; exact hmul_u
    calc
      Qser * γ = Pser * (Qser * (↑(u⁻¹) : PowerSeries K)) - PowerSeries.C (p.eval a / q.eval a) * Qser := by ring
      _ = Pser - PowerSeries.C (p.eval a / q.eval a) * Qser := by rw [h1, mul_one]
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [powerSeries_coeff1_mul, hγ0, mul_zero, add_zero, powerSeries_poly_eval₂_coeff0] at hc1
  conv_rhs at hc1 =>
    rw [map_sub, PowerSeries.coeff_C_mul, powerSeries_poly_eval₂_coeff1, powerSeries_poly_eval₂_coeff1]
  apply mul_left_cancel₀ hq
  rw [hc1]
  field_simp [hq]

/-! #### Linearization of Lemma 6(2)–(3) on `Σ₁₂` -/

private def swap23 : Fin 15 → Fin 15 :=
  fun r ↦ if r = 2 then 3 else if r = 3 then 2 else r

private theorem swap23_involutive : ∀ r : Fin 15, swap23 (swap23 r) = r := by decide

private theorem sigma12Vertex_v4Low_eq :
    ∀ r : Fin 15, sigma12Vertex (v4Low r) = v4Low (legacyRow (swap23 (sigma12Slot (legacyRow r)))) := by
  decide

private theorem layU_eq_sigma12Vertex {Q : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    (v : Vertex 4) :
    layU Q (x 0) (x 1) (x 2) (x 3) (sigma12Vertex v) = layU Q (x 0) (x 1) (x 2) (x 3) v := by
  have hw : weight (sigma12Vertex v) = weight v := by
    have : ∀ u : Vertex 4, weight (sigma12Vertex u) = weight u := by decide
    exact this v
  simp [layU, topProfile, hw]

private theorem vec4_eq_self (x : Fin 4 → K) : ![x 0, x 1, x 2, x 3] = x := by
  funext i; fin_cases i <;> rfl

private theorem regPsi_X_v4Low (U : Vertex 4 → K) (r : Fin 15) :
    regPsi U (X (v4Low r)) = X r + C (U (v4Low r)) := by
  simp [regPsi, regG15, v4LowIdx_v4Low]

private theorem coreNorm_regPsi_sigma12Map {Q : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    (h : K) (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
    coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (sigma12Map F)) =
      rename (swap23 ∘ sigma12Slot) (coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) F)) := by
  have hcomp : ∀ v : Vertex 4, v ≠ top4V →
      coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (sigma12Map (X v))) =
        rename (swap23 ∘ sigma12Slot) (coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (X v))) := by
    intro v hv
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    have hsig_r := sigma12Vertex_v4Low_eq r
    have hscale : coreScale h (legacyRow (swap23 (sigma12Slot (legacyRow r)))) = coreScale h r := by
      fin_cases r <;> rfl
    simp only [sigma12Map, rename_X, hsig_r, regPsi_X_v4Low, map_add, coreNorm, aeval_X, aeval_C,
      MvPolynomial.algebraMap_eq, legacyRow_involutive, Function.comp_apply, rename_C, map_mul,
      hscale]
    rw [← hsig_r, layU_eq_sigma12Vertex]
  have hL : coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (sigma12Map F)) =
      eval₂ C (fun v ↦ coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (sigma12Map (X v)))) F := by
    rw [sigma12Map, rename_eq_aeval, regPsi, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      comp_aeval, aeval_def]
    congr 1; funext v; simp [sigma12Map, regPsi]
  have hR : rename (swap23 ∘ sigma12Slot) (coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) F)) =
      eval₂ C (fun v ↦ rename (swap23 ∘ sigma12Slot)
        (coreNorm h (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (X v)))) F := by
    rw [regPsi, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1; funext v; simp [regPsi]
  rw [hL, hR]
  exact eval₂_eq_of_degreeOf_zero_bt C hFtop hcomp

private theorem poly_eval₂_regPsi_order1 (g : Polynomial K) (r : Fin 15) (a : K) :
    let E : MvPolynomial (Fin 15) K := g.eval₂ C (X r + C a)
    E - C (g.eval a) ∈ idealOfVars (Fin 15) K ^ 1 ∧
      homogeneousComponent 1 (E - C (g.eval a)) = C ((Polynomial.derivative g).eval a) * X r := by
  intro E
  have hhom : ∀ k : ℕ,
      (X r + C a : MvPolynomial (Fin 15) K) ^ k - C (a ^ k) ∈ idealOfVars (Fin 15) K ^ 1 ∧
      homogeneousComponent 1 ((X r + C a : MvPolynomial (Fin 15) K) ^ k - C (a ^ k)) =
        C ((k : K) * a ^ (k - 1)) * X r := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hdecomp : (X r + C a : MvPolynomial (Fin 15) K) ^ (m + 1) - C (a ^ (m + 1)) =
          X r * ((X r + C a) ^ m - C (a ^ m)) + C (a ^ m) * X r +
            C a * ((X r + C a) ^ m - C (a ^ m)) := by
        rw [pow_succ, pow_succ, map_mul]; ring
      have hX1 : (X r : MvPolynomial (Fin 15) K) ∈ idealOfVars (Fin 15) K ^ 1 := by
        rw [pow_one]; exact Ideal.subset_span ⟨r, rfl⟩
      have hX2 : X r * ((X r + C a) ^ m - C (a ^ m)) ∈ idealOfVars (Fin 15) K ^ 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add]
        exact Ideal.mul_mem_mul hX1 ih.1
      constructor
      · rw [hdecomp]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ ih.1)
        · exact Ideal.mul_mem_right _ _ hX1
        · exact Ideal.mul_mem_left _ _ hX1
      · rw [hdecomp, map_add, map_add, RegCascade.mem_pow_iff_hc.mp hX2 1 (by omega), zero_add,
          homogeneousComponent_C_mul, homogeneousComponent_C_mul, ih.2]
        have hXh : homogeneousComponent 1 (X r : MvPolynomial (Fin 15) K) = X r :=
          homogeneousComponent_eq_self (isHomogeneous_X K r)
        rw [hXh]
        cases m with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel, Nat.cast_succ, map_mul, map_add, map_one, pow_succ]
          ring
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hEq : (p + q).eval₂ (C : K →+* MvPolynomial (Fin 15) K) (X r + C a) - C ((p + q).eval a) =
        (p.eval₂ C (X r + C a) - C (p.eval a)) + (q.eval₂ C (X r + C a) - C (q.eval a)) := by
      simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add]; ring
    rw [hEq]
    refine ⟨Ideal.add_mem _ hp.1 hq.1, ?_⟩
    rw [map_add, hp.2, hq.2, Polynomial.derivative_add, Polynomial.eval_add, map_add]
    ring
  | monomial k c =>
    have hEq : (Polynomial.monomial k c).eval₂ (C : K →+* MvPolynomial (Fin 15) K) (X r + C a) -
        C ((Polynomial.monomial k c).eval a) =
        C c * ((X r + C a) ^ k - C (a ^ k)) := by
      simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul]; ring
    rw [hEq]
    refine ⟨Ideal.mul_mem_left _ _ (hhom k).1, ?_⟩
    rw [homogeneousComponent_C_mul, (hhom k).2, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, ← mul_assoc, ← map_mul]
    congr 2; ring

private theorem outerFactor_order1 {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (rW rL : Fin 15) (hrW_lt : rW.val < 11) (hrL_ge : ¬ rL.val < 11)
    (hUW : layU Q (x 0) (x 1) (x 2) (x 3) (v4Low rW) = x 3)
    (hUL : layU Q (x 0) (x 1) (x 2) (x 3) (v4Low rL) = x4Val Q x) :
    let E : MvPolynomial (Fin 15) K :=
      coreNorm (normG Q x 1) (regPsi (layU Q (x 0) (x 1) (x 2) (x 3))
        (phi.q.eval₂ C (X (v4Low rW)) * X (v4Low rL) - phi.p.eval₂ C (X (v4Low rW))))
    E ∈ idealOfVars (Fin 15) K ^ 1 ∧
      homogeneousComponent 1 E =
        C (phi.q.eval (x 3) * normG Q x 1) *
          (X (legacyRow rL) - C (1 + normG Q x 2 / normG Q x 1) * X (legacyRow rW)) := by
  intro E
  have hq0 := phi.eval_q_ne_zero hα
  have hx4 := phi.x4Val_eq_div hα
  have hderiv := phi.deriv_identity hMA hΔ hα hA hg0 hg3
  have hreg_poly (g : Polynomial K) :
      regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (g.eval₂ C (X (v4Low rW))) =
        g.eval₂ C (X rW + C (x 3)) := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.eval₂_add, map_add, ha, hb]
    | monomial n c => simp [Polynomial.eval₂_monomial, regPsi_X_v4Low, hUW]
  let Er : MvPolynomial (Fin 15) K :=
    phi.q.eval₂ C (X rW + C (x 3)) * (X rL + C (x4Val Q x)) - phi.p.eval₂ C (X rW + C (x 3))
  have hE_eq : E = coreNorm (normG Q x 1) Er := by
    dsimp only [E, Er]
    rw [map_sub, map_mul, hreg_poly, hreg_poly, regPsi_X_v4Low, hUL]
  have hq1 := poly_eval₂_regPsi_order1 phi.q rW (x 3)
  have hp1 := poly_eval₂_regPsi_order1 phi.p rW (x 3)
  let δq := phi.q.eval₂ (C : K →+* MvPolynomial (Fin 15) K) (X rW + C (x 3)) - C (phi.q.eval (x 3))
  let δp := phi.p.eval₂ (C : K →+* MvPolynomial (Fin 15) K) (X rW + C (x 3)) - C (phi.p.eval (x 3))
  have hEr_decomp : Er = C (phi.q.eval (x 3)) * X rL + C (x4Val Q x) * δq - δp + δq * X rL := by
    dsimp only [Er, δq, δp]
    have hc : phi.q.eval (x 3) * x4Val Q x - phi.p.eval (x 3) = 0 := by
      rw [hx4, mul_div_cancel₀ _ hq0, sub_self]
    have hC0 : (C (phi.q.eval (x 3)) * C (x4Val Q x) - C (phi.p.eval (x 3)) : MvPolynomial (Fin 15) K) = 0 := by
      rw [← map_mul, ← map_sub, hc, map_zero]
    linear_combination hC0
  have hXL : (X rL : MvPolynomial (Fin 15) K) ∈ idealOfVars (Fin 15) K ^ 1 := by
    rw [pow_one]; exact Ideal.subset_span ⟨rL, rfl⟩
  have hδqX : δq * X rL ∈ idealOfVars (Fin 15) K ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add]
    exact Ideal.mul_mem_mul hq1.1 hXL
  have hEr_mem : Er ∈ idealOfVars (Fin 15) K ^ 1 := by
    rw [hEr_decomp]
    refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ hXL) (Ideal.mul_mem_left _ _ hq1.1)) hp1.1)
      (Ideal.mul_mem_left _ _ hXL)
  have hEr_hc1 : homogeneousComponent 1 Er =
      C (phi.q.eval (x 3)) * (X rL - C (normG Q x 1 + normG Q x 2) * X rW) := by
    rw [hEr_decomp, map_add, map_sub, map_add,
      RegCascade.mem_pow_iff_hc.mp hδqX 1 (by omega), add_zero,
      homogeneousComponent_C_mul, homogeneousComponent_C_mul,
      homogeneousComponent_eq_self (isHomogeneous_X K rL), hq1.2, hp1.2]
    have hcoeff : x4Val Q x * (Polynomial.derivative phi.q).eval (x 3) -
        (Polynomial.derivative phi.p).eval (x 3) =
        -(phi.q.eval (x 3) * (normG Q x 1 + normG Q x 2)) := by
      rw [hx4]
      apply mul_left_cancel₀ hq0
      have h1 : phi.q.eval (x 3) * (phi.p.eval (x 3) / phi.q.eval (x 3) *
          (Polynomial.derivative phi.q).eval (x 3)) =
          phi.p.eval (x 3) * (Polynomial.derivative phi.q).eval (x 3) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hq0]
      linear_combination -hderiv + h1
    have hC : C (x4Val Q x) * C ((Polynomial.derivative phi.q).eval (x 3)) -
        C ((Polynomial.derivative phi.p).eval (x 3)) =
        -(C (phi.q.eval (x 3)) * C (normG Q x 1 + normG Q x 2) : MvPolynomial (Fin 15) K) := by
      rw [← map_mul, ← map_sub, hcoeff, map_neg, map_mul]
    linear_combination hC * X rW
  rw [hE_eq]
  refine ⟨(mem_idealOfVars_pow_coreNorm_iff hg1).mpr hEr_mem, ?_⟩
  rw [homogeneousComponent_coreNorm, hEr_hc1]
  simp only [map_mul, map_sub, coreNorm, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
    coreScale, hrW_lt, hrL_ge, ite_true, ite_false, map_one, one_mul]
  have hratio : normG Q x 1 * (1 + normG Q x 2 / normG Q x 1) = normG Q x 1 + normG Q x 2 := by
    field_simp [hg1]
  have hC2 : (C (normG Q x 1) * C (1 + normG Q x 2 / normG Q x 1) : MvPolynomial (Fin 15) K) =
      C (normG Q x 1 + normG Q x 2) := by
    rw [← map_mul, hratio]
  linear_combination C (phi.q.eval (x 3)) * X (legacyRow rW) * hC2

/-- Linearization of **Lemma 6(2)–(3)** at `Y₀ = layU Q x`: for any pencil member `P ∈ 𝔪^n`,
`sigmaOuter0 (1 + ρ) * sigmaOuter3 (1 + ρ)` divides `rename sigma12Slot (homogeneousComponent n (coreNorm g₁ P))`. -/
theorem sigma12_outer_dvd_leading [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (s t : K) (n : ℕ)
    (hm : C s * coreNorm (normG Q x 1) (centerA Q x) + C t * coreNorm (normG Q x 1) (centerB Q x) ∈
      idealOfVars (Fin 15) K ^ n)
    (hne : homogeneousComponent n (C s * coreNorm (normG Q x 1) (centerA Q x) +
      C t * coreNorm (normG Q x 1) (centerB Q x)) ≠ 0) :
    sigmaOuter0 (1 + normG Q x 2 / normG Q x 1) * sigmaOuter3 (1 + normG Q x 2 / normG Q x 1) ∣
      rename sigma12Slot (homogeneousComponent n
        (C s * coreNorm (normG Q x 1) (centerA Q x) + C t * coreNorm (normG Q x 1) (centerB Q x))) := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set g1 := normG Q x 1
  set g2 := normG Q x 2
  set ρ := g2 / g1
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set F4 : MvPolynomial (Vertex 4) K := C s * pderiv top4V Q + C t * killVarBT top4V Q
  have hF4_top : F4.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le)
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_killVarBT_self top4V Q).le)))
  have hP_eq : C s * coreNorm g1 (centerA Q x) + C t * coreNorm g1 (centerB Q x) =
      coreNorm g1 (regPsi U F4) := by
    simp only [F4, centerA, centerB, upperPoint, U, map_add, map_mul, regPsi, aeval_C, coreNorm,
      MvPolynomial.algebraMap_eq]
  obtain ⟨hdA, hdB⟩ := lemma6_sigma12_dvd h hT phi hvan12 hvan23
  have hl0 : lagW3 0 = v4Low 11 := by decide
  have hl3 : lagW3 3 = v4Low 14 := by decide
  rw [hl0, hl3] at hdA hdB
  let E0_4 : MvPolynomial (Vertex 4) K :=
    phi.q.eval₂ C (X (v4Low 5)) * X (v4Low 11) - phi.p.eval₂ C (X (v4Low 5))
  let E3_4 : MvPolynomial (Vertex 4) K :=
    phi.q.eval₂ C (X (v4Low 9)) * X (v4Low 14) - phi.p.eval₂ C (X (v4Low 9))
  have hdvd4 : E0_4 * E3_4 ∣ sigma12Map F4 := by
    simp only [F4, map_add, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_right hdB _)
  obtain ⟨R4, hR4⟩ := hdvd4
  have hmap := congrArg (fun M ↦ coreNorm g1 (regPsi U M)) hR4
  rw [coreNorm_regPsi_sigma12Map x g1 F4 hF4_top, map_mul, map_mul, map_mul, map_mul] at hmap
  set E0 := coreNorm g1 (regPsi U E0_4)
  set E3 := coreNorm g1 (regPsi U E3_4)
  set R := coreNorm g1 (regPsi U R4)
  have hU5 : U (v4Low 5) = x 3 := by
    simp [U, layU, topProfile, show weight (v4Low 5) = 2 by decide]
  have hU9 : U (v4Low 9) = x 3 := by
    simp [U, layU, topProfile, show weight (v4Low 9) = 2 by decide]
  have hU11 : U (v4Low 11) = x4Val Q x := by
    simp [U, layU, topProfile, show weight (v4Low 11) = 3 by decide, vec4_eq_self]
  have hU14 : U (v4Low 14) = x4Val Q x := by
    simp [U, layU, topProfile, show weight (v4Low 14) = 3 by decide, vec4_eq_self]
  have hE0_raw := outerFactor_order1 phi hMA h.hΔ hα hA hg0 hg3 hg1 5 11
    (by decide) (by decide) hU5 hU11
  have hE3_raw := outerFactor_order1 phi hMA h.hΔ hα hA hg0 hg3 hg1 9 14
    (by decide) (by decide) hU9 hU14
  have hleg5 : legacyRow 5 = 10 := by decide
  have hleg11 : legacyRow 11 = 11 := by decide
  have hleg9 : legacyRow 9 = 6 := by decide
  have hleg14 : legacyRow 14 = 14 := by decide
  have hE0 : E0 ∈ idealOfVars (Fin 15) K ^ 1 ∧
      homogeneousComponent 1 E0 = C (phi.q.eval (x 3) * g1) * sigmaOuter0 (1 + ρ) := by
    refine ⟨hE0_raw.1, ?_⟩
    rw [hE0_raw.2, hleg5, hleg11]
    rfl
  have hE3 : E3 ∈ idealOfVars (Fin 15) K ^ 1 ∧
      homogeneousComponent 1 E3 = C (phi.q.eval (x 3) * g1) * sigmaOuter3 (1 + ρ) := by
    refine ⟨hE3_raw.1, ?_⟩
    rw [hE3_raw.2, hleg9, hleg14]
    rfl
  have hE0E3_mem : E0 * E3 ∈ idealOfVars (Fin 15) K ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add]
    exact Ideal.mul_mem_mul hE0.1 hE3.1
  have hE0E3_hc2 : homogeneousComponent 2 (E0 * E3) =
      C ((phi.q.eval (x 3) * g1) ^ 2) * (sigmaOuter0 (1 + ρ) * sigmaOuter3 (1 + ρ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, RegCascade.hc_mul_of_mem hE0.1 hE3.1, hE0.2, hE3.2]
    simp only [map_pow, map_mul]
    ring
  have hE0E3_hc2_ne : homogeneousComponent 2 (E0 * E3) ≠ 0 := by
    rw [hE0E3_hc2]
    have hq_ne : (phi.q.eval (x 3) * g1) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (phi.eval_q_ne_zero hα) hg1)
    have h0_ne : sigmaOuter0 (1 + ρ) ≠ 0 := by
      intro hz
      have h1 := congrArg (eval (Pi.single 11 1)) hz
      simp [sigmaOuter0] at h1
    have h3_ne : sigmaOuter3 (1 + ρ) ≠ 0 := by
      intro hz
      have h1 := congrArg (eval (Pi.single 14 1)) hz
      simp [sigmaOuter3] at h1
    exact mul_ne_zero (C_ne_zero.mpr hq_ne) (mul_ne_zero h0_ne h3_ne)
  -- Apply `rename swap23` to `hmap` to get `rename sigma12Slot (coreNorm g1 (regPsi U F4)) = rename swap23 (E0 * E3) * rename swap23 R`!
  have hswap_E0 : rename swap23 (sigmaOuter0 (1 + ρ)) = sigmaOuter0 (1 + ρ) := by
    simp [sigmaOuter0, swap23]
  have hswap_E3 : rename swap23 (sigmaOuter3 (1 + ρ)) = sigmaOuter3 (1 + ρ) := by
    simp [sigmaOuter3, swap23]
  rw [hP_eq] at hm ⊢
  have hsig_mem : rename (swap23 ∘ sigma12Slot) (coreNorm g1 (regPsi U F4)) ∈ idealOfVars (Fin 15) K ^ n := by
    rw [RegCascade.mem_pow_iff_hc] at hm ⊢
    intro m hmn
    rw [homogeneousComponent_rename, hm m hmn, map_zero]
  by_cases hsig0 : rename (swap23 ∘ sigma12Slot) (homogeneousComponent n (coreNorm g1 (regPsi U F4))) = 0
  · have hz : rename sigma12Slot (homogeneousComponent n (coreNorm g1 (regPsi U F4))) = 0 := by
      have h1 := congrArg (rename swap23) hsig0
      rw [rename_rename, map_zero] at h1
      have hid : swap23 ∘ (swap23 ∘ sigma12Slot) = sigma12Slot := funext fun r ↦ swap23_involutive _
      rwa [hid] at h1
    rw [hz]
    exact dvd_zero _
  · have hR_ne : R ≠ 0 := by
      intro hR0
      apply hsig0
      rw [← homogeneousComponent_rename, hmap, hR0, mul_zero, map_zero]
    obtain ⟨k, hRk_mem, hRk_ne, -⟩ := RegCascade.exists_order hR_ne
    have hprod_ne : homogeneousComponent (2 + k) (E0 * E3 * R) ≠ 0 := by
      rw [RegCascade.hc_mul_of_mem hE0E3_mem hRk_mem]
      exact mul_ne_zero hE0E3_hc2_ne hRk_ne
    have h2k_ge : n ≤ 2 + k := by
      by_contra hlt
      apply hprod_ne
      rw [← hmap]
      exact RegCascade.mem_pow_iff_hc.mp hsig_mem (2 + k) (by omega)
    have hsig_ne_ord : homogeneousComponent n (E0 * E3 * R) ≠ 0 := by
      rw [← hmap, homogeneousComponent_rename]
      exact hsig0
    have h2k_le : 2 + k ≤ n := by
      by_contra hlt
      have hmem2k : E0 * E3 * R ∈ idealOfVars (Fin 15) K ^ (2 + k) := by
        rw [pow_add]; exact Ideal.mul_mem_mul hE0E3_mem hRk_mem
      exact hsig_ne_ord (RegCascade.mem_pow_iff_hc.mp hmem2k n (by omega))
    have hn_eq : n = 2 + k := le_antisymm h2k_ge h2k_le
    have hhc : rename (swap23 ∘ sigma12Slot) (homogeneousComponent n (coreNorm g1 (regPsi U F4))) =
        C ((phi.q.eval (x 3) * g1) ^ 2) * (sigmaOuter0 (1 + ρ) * sigmaOuter3 (1 + ρ)) *
          homogeneousComponent k R := by
      rw [← homogeneousComponent_rename, hmap, hn_eq,
        RegCascade.hc_mul_of_mem hE0E3_mem hRk_mem, hE0E3_hc2]
    have hback := congrArg (rename swap23) hhc
    rw [rename_rename] at hback
    have hid : swap23 ∘ (swap23 ∘ sigma12Slot) = sigma12Slot := funext fun r ↦ swap23_involutive _
    rw [hid, map_mul, map_mul, map_mul, rename_C, hswap_E0, hswap_E3] at hback
    refine ⟨C ((phi.q.eval (x 3) * g1) ^ 2) * rename swap23 (homogeneousComponent k R), ?_⟩
    rw [hback]; ring

/-! #### Linearization of Lemma 6(4a), 6(4b), and Constant-`φ` Lemma 6(1) -/

private theorem swap01_v4Low_eq :
    ∀ v : Vertex 4, v ≠ top4V →
      (fun k : Fin 4 ↦ v (Equiv.swap 0 1 k)) =
        v4Low (match v4LowIdx v with
          | some 1 => 2 | some 2 => 1
          | some 6 => 8 | some 8 => 6
          | some 7 => 9 | some 9 => 7
          | some 11 => 12 | some 12 => 11
          | some r => r | none => 0) := by decide

private theorem swap23_v4Low_eq :
    ∀ v : Vertex 4, v ≠ top4V →
      (fun k : Fin 4 ↦ v (Equiv.swap 2 3 k)) =
        v4Low (match v4LowIdx v with
          | some 3 => 4 | some 4 => 3
          | some 6 => 7 | some 7 => 6
          | some 8 => 9 | some 9 => 8
          | some 13 => 14 | some 14 => 13
          | some r => r | none => 0) := by decide

/-- Helper: vanishing of a multiaffine-in-`(r1, r2)` polynomial `P ∈ 𝔪^n` along the formal graph
curve `δ_r = z r * ε` (`r ∉ {r1, r2}`), `δ_{r1} = φ(x₃ + z s1 * ε) - φ(x₃)`,
`δ_{r2} = φ(x₃ + z s2 * ε) - φ(x₃)` forces `eval z (homogeneousComponent n P) = 0`. -/
private theorem leading_zero_of_two_graph_curve [Infinite K]
    {P : MvPolynomial (Fin 15) K} {n : ℕ} (hPmem : P ∈ idealOfVars (Fin 15) K ^ n)
    {r1 r2 s1 s2 : Fin 15} (hr12 : r1 ≠ r2)
    (hPr1 : P.degreeOf r1 ≤ 1) (hPr2 : P.degreeOf r2 ≤ 1)
    {p q : Polynomial K} {a slope : K} (hq : q.eval a ≠ 0)
    (hderiv : (Polynomial.derivative p).eval a * q.eval a -
        p.eval a * (Polynomial.derivative q).eval a = slope * q.eval a ^ 2)
    {z : Fin 15 → K} (hz1 : z r1 = slope * z s1) (hz2 : z r2 = slope * z s2)
    (hvan : ∀ t : K, q.eval (a + z s1 * t) ≠ 0 → q.eval (a + z s2 * t) ≠ 0 →
      eval (fun r : Fin 15 ↦
        if r = r1 then p.eval (a + z s1 * t) / q.eval (a + z s1 * t) - p.eval a / q.eval a
        else if r = r2 then p.eval (a + z s2 * t) / q.eval (a + z s2 * t) - p.eval a / q.eval a
        else z r * t) P = 0) :
    eval z (homogeneousComponent n P) = 0 := by
  obtain ⟨u1, hu1, hγ1_0, hγ1_1⟩ := powerSeries_quot_curve (p := p) (q := q) (a := a) (b := z s1) hq
  obtain ⟨u2, hu2, hγ2_0, hγ2_1⟩ := powerSeries_quot_curve (p := p) (q := q) (a := a) (b := z s2) hq
  let Pser1 := p.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C (z s1) * PowerSeries.X)
  let Qser1 := q.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C (z s1) * PowerSeries.X)
  let Pser2 := p.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C (z s2) * PowerSeries.X)
  let Qser2 := q.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C (z s2) * PowerSeries.X)
  let γ1 : PowerSeries K := Pser1 * (↑(u1⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)
  let γ2 : PowerSeries K := Pser2 * (↑(u2⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)
  let γ : Fin 15 → PowerSeries K := fun r ↦
    if r = r1 then γ1 else if r = r2 then γ2 else PowerSeries.C (z r) * PowerSeries.X
  have hγ0 : ∀ r, PowerSeries.constantCoeff (γ r) = 0 := by
    intro r; dsimp only [γ]; split_ifs
    · exact hγ1_0
    · exact hγ2_0
    · simp
  have hγ1 : (fun r ↦ PowerSeries.coeff 1 (γ r)) = z := by
    funext r; dsimp only [γ]; split_ifs with h1 h2
    · subst h1; rw [hγ1_1, hderiv, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq), hz1]
    · subst h2; rw [hγ2_1, hderiv, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq), hz2]
    · simp
  have hcoeff := coeff_aeval_powerSeries_of_mem hγ0 hPmem
  rw [hγ1] at hcoeff
  rw [← hcoeff]
  -- Expand `P` linearly in `r1, r2` and clear `Qser1 * Qser2` into `Polynomial K`!
  let P0 := killVarBT r1 P
  let P1 := pderiv r1 P
  have hsplit1 : P = P0 + X r1 * P1 := eq_killVarBT_add_X_mul_pderiv hPr1
  have hdeg2_0 : P0.degreeOf r2 ≤ 1 := (GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hPr2
  have hdeg2_1 : P1.degreeOf r2 ≤ 1 := (pderiv_degreeOf_le_bt _ _ _).trans hPr2
  let C00 := killVarBT r2 P0
  let C01 := pderiv r2 P0
  let C10 := killVarBT r2 P1
  let C11 := pderiv r2 P1
  have hsplit2_0 : P0 = C00 + X r2 * C01 := eq_killVarBT_add_X_mul_pderiv hdeg2_0
  have hsplit2_1 : P1 = C10 + X r2 * C11 := eq_killVarBT_add_X_mul_pderiv hdeg2_1
  let qPoly1 : Polynomial K := q.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C (z s1) * Polynomial.X)
  let pPoly1 : Polynomial K := p.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C (z s1) * Polynomial.X)
  let qPoly2 : Polynomial K := q.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C (z s2) * Polynomial.X)
  let pPoly2 : Polynomial K := p.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C (z s2) * Polynomial.X)
  let num1 : Polynomial K := pPoly1 - Polynomial.C (p.eval a / q.eval a) * qPoly1
  let num2 : Polynomial K := pPoly2 - Polynomial.C (p.eval a / q.eval a) * qPoly2
  let linPoly : Fin 15 → Polynomial K := fun r ↦ Polynomial.C (z r) * Polynomial.X
  let H : Polynomial K :=
    qPoly1 * qPoly2 * aeval linPoly C00 + qPoly1 * num2 * aeval linPoly C01 +
    num1 * qPoly2 * aeval linPoly C10 + num1 * num2 * aeval linPoly C11
  have hev_poly (g : Polynomial K) (b t : K) :
      (g.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C b * Polynomial.X)).eval t = g.eval (a + b * t) := by
    induction g using Polynomial.induction_on' with
    | add f1 f2 h1 h2 => simp [Polynomial.eval₂_add, h1, h2]
    | monomial m c => simp [Polynomial.eval₂_monomial]
  have hev_lin (R : MvPolynomial (Fin 15) K) (t : K) :
      (aeval linPoly R).eval t = eval (fun r ↦ z r * t) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add f1 f2 h1 h2 => simp [h1, h2]
    | mul_X f r hf => simp [hf, linPoly]
  have hH_zero : H = 0 := by
    have hqprod_ne : qPoly1 * qPoly2 ≠ 0 := by
      intro hz
      have h0 := congrArg (Polynomial.eval 0) hz
      simp only [qPoly1, qPoly2, Polynomial.eval_mul, hev_poly, mul_zero, add_zero, Polynomial.eval_zero] at h0
      exact mul_ne_zero hq hq h0
    have hprod : (qPoly1 * qPoly2) * H = 0 := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_zero]
      by_cases hq1t : qPoly1.eval t = 0
      · simp [hq1t]
      by_cases hq2t : qPoly2.eval t = 0
      · simp [hq2t]
      have hq1t' : q.eval (a + z s1 * t) ≠ 0 := by
        simpa only [qPoly1, hev_poly] using hq1t
      have hq2t' : q.eval (a + z s2 * t) ≠ 0 := by
        simpa only [qPoly2, hev_poly] using hq2t
      let w : Fin 15 → K := fun r ↦
        if r = r1 then p.eval (a + z s1 * t) / q.eval (a + z s1 * t) - p.eval a / q.eval a
        else if r = r2 then p.eval (a + z s2 * t) / q.eval (a + z s2 * t) - p.eval a / q.eval a
        else z r * t
      have hC_eq (R : MvPolynomial (Fin 15) K) (h1 : R.degreeOf r1 = 0) (h2 : R.degreeOf r2 = 0) :
          eval (fun r ↦ z r * t) R = eval w R := by
        change eval₂ (RingHom.id K) (fun r ↦ z r * t) R = eval₂ (RingHom.id K) w R
        exact eval₂_eq_of_two_degreeOf_zero (RingHom.id K) h1 h2 (fun r hr1 hr2 ↦ by
          dsimp only [w]
          rw [if_neg hr1, if_neg hr2])
      have hP_exp := congrArg (eval w) hsplit1
      rw [hsplit2_0, hsplit2_1] at hP_exp
      have hPw0 : eval w P = 0 := hvan t hq1t' hq2t'
      simp only [hPw0, map_add, map_mul, eval_X] at hP_exp
      have hC00 : eval (fun r ↦ z r * t) C00 = eval w C00 :=
        hC_eq C00 (Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (degreeOf_killVarBT_self _ _).le))
          (degreeOf_killVarBT_self _ _)
      have hC01 : eval (fun r ↦ z r * t) C01 = eval w C01 :=
        hC_eq C01 (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_killVarBT_self _ _).le))
          (degreeOf_pderiv_self_eq_zero_bt hdeg2_0)
      have hC10 : eval (fun r ↦ z r * t) C10 = eval w C10 :=
        hC_eq C10 (Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt hPr1).le))
          (degreeOf_killVarBT_self _ _)
      have hC11 : eval (fun r ↦ z r * t) C11 = eval w C11 :=
        hC_eq C11 (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt hPr1).le))
          (degreeOf_pderiv_self_eq_zero_bt hdeg2_1)
      have hH_t : H.eval t = 0 := by
        simp only [H, num1, num2, qPoly1, pPoly1, qPoly2, pPoly2,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, hev_poly, hev_lin, hC00, hC01, hC10, hC11]
        have hw1 : q.eval (a + z s1 * t) * w r1 =
            p.eval (a + z s1 * t) - p.eval a / q.eval a * q.eval (a + z s1 * t) := by
          dsimp only [w]; rw [if_pos rfl]
          field_simp [hq1t']
        have hw2 : q.eval (a + z s2 * t) * w r2 =
            p.eval (a + z s2 * t) - p.eval a / q.eval a * q.eval (a + z s2 * t) := by
          dsimp only [w]; rw [if_neg hr12.symm, if_pos rfl]
          field_simp [hq2t']
        rw [← hw1, ← hw2]
        linear_combination -(q.eval (a + z s1 * t) * q.eval (a + z s2 * t)) * hP_exp
      rw [hH_t, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left hqprod_ne
  -- Embed `H = 0` into `PowerSeries K` via `Polynomial.coeToPowerSeries.ringHom` and cancel `Qser1 * Qser2`!
  let emb : Polynomial K →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  have hemb_C (c : K) : emb (Polynomial.C c) = PowerSeries.C c := by
    simp [emb, Polynomial.coeToPowerSeries.ringHom_apply]
  have hemb_X : emb Polynomial.X = PowerSeries.X := by
    simp [emb, Polynomial.coeToPowerSeries.ringHom_apply]
  have hcoe_poly (g : Polynomial K) (b : K) :
      emb (g.eval₂ Polynomial.C (Polynomial.C a + Polynomial.C b * Polynomial.X)) =
        g.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) := by
    induction g using Polynomial.induction_on' with
    | add f1 f2 h1 h2 =>
      simp only [Polynomial.eval₂_add, map_add, h1, h2]
    | monomial m c =>
      simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_add, hemb_C, hemb_X]
  have hcoe_C (R : MvPolynomial (Fin 15) K) (h1 : R.degreeOf r1 = 0) (h2 : R.degreeOf r2 = 0) :
      emb (aeval linPoly R) = aeval γ R := by
    have h1' : emb (aeval linPoly R) =
        aeval (fun r ↦ PowerSeries.C (z r) * PowerSeries.X) R := by
      clear h1 h2
      induction R using MvPolynomial.induction_on with
      | C c => simp [hemb_C]
      | add f1 f2 ha hb => simp only [map_add, ha, hb]
      | mul_X f r hf => simp only [map_mul, aeval_X, hf, linPoly, hemb_C, hemb_X]
    rw [h1', aeval_def, aeval_def]
    exact eval₂_eq_of_two_degreeOf_zero (algebraMap K (PowerSeries K)) h1 h2 (fun r hr1 hr2 ↦ by
      dsimp only [γ]; rw [if_neg hr1, if_neg hr2])
  have hmul_ser : Qser1 * Qser2 * aeval γ P = emb H := by
    have hP_ser := congrArg (aeval γ) hsplit1
    rw [hsplit2_0, hsplit2_1] at hP_ser
    simp only [map_add, map_mul, aeval_X] at hP_ser
    have hγr1 : Qser1 * γ r1 = Pser1 - PowerSeries.C (p.eval a / q.eval a) * Qser1 := by
      dsimp only [γ]; rw [if_pos rfl]
      dsimp only [γ1]
      have h1 : Qser1 * (↑(u1⁻¹) : PowerSeries K) = 1 := by
        dsimp only [Qser1]; rw [← hu1]; exact Units.mul_inv u1
      calc
        Qser1 * (Pser1 * (↑(u1⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)) =
          Pser1 * (Qser1 * (↑(u1⁻¹) : PowerSeries K)) - PowerSeries.C (p.eval a / q.eval a) * Qser1 := by ring
        _ = Pser1 - PowerSeries.C (p.eval a / q.eval a) * Qser1 := by rw [h1, mul_one]
    have hγr2 : Qser2 * γ r2 = Pser2 - PowerSeries.C (p.eval a / q.eval a) * Qser2 := by
      dsimp only [γ]; rw [if_neg hr12.symm, if_pos rfl]
      dsimp only [γ2]
      have h2 : Qser2 * (↑(u2⁻¹) : PowerSeries K) = 1 := by
        dsimp only [Qser2]; rw [← hu2]; exact Units.mul_inv u2
      calc
        Qser2 * (Pser2 * (↑(u2⁻¹) : PowerSeries K) - PowerSeries.C (p.eval a / q.eval a)) =
          Pser2 * (Qser2 * (↑(u2⁻¹) : PowerSeries K)) - PowerSeries.C (p.eval a / q.eval a) * Qser2 := by ring
        _ = Pser2 - PowerSeries.C (p.eval a / q.eval a) * Qser2 := by rw [h2, mul_one]
    have hC00 := hcoe_C C00 (Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (degreeOf_killVarBT_self _ _).le))
      (degreeOf_killVarBT_self _ _)
    have hC01 := hcoe_C C01 (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_killVarBT_self _ _).le))
      (degreeOf_pderiv_self_eq_zero_bt hdeg2_0)
    have hC10 := hcoe_C C10 (Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt hPr1).le))
      (degreeOf_killVarBT_self _ _)
    have hC11 := hcoe_C C11 (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt hPr1).le))
      (degreeOf_pderiv_self_eq_zero_bt hdeg2_1)
    have hembH : emb H =
        Qser1 * Qser2 * aeval γ C00 + Qser1 * (Pser2 - PowerSeries.C (p.eval a / q.eval a) * Qser2) * aeval γ C01 +
        (Pser1 - PowerSeries.C (p.eval a / q.eval a) * Qser1) * Qser2 * aeval γ C10 +
        (Pser1 - PowerSeries.C (p.eval a / q.eval a) * Qser1) * (Pser2 - PowerSeries.C (p.eval a / q.eval a) * Qser2) * aeval γ C11 := by
      simp only [H, num1, num2, qPoly1, pPoly1, qPoly2, pPoly2, map_add, map_sub, map_mul,
        hemb_C, hcoe_poly, hC00, hC01, hC10, hC11]
      rfl
    rw [hembH, hP_ser, ← hγr1, ← hγr2]
    ring
  rw [hH_zero, map_zero] at hmul_ser
  have haeval0 : aeval γ P = 0 := by
    have hinv := congrArg (fun S ↦ (↑(u1⁻¹) : PowerSeries K) * (↑(u2⁻¹) : PowerSeries K) * S) hmul_ser
    rw [mul_zero] at hinv
    have h1 : (↑(u1⁻¹) : PowerSeries K) * Qser1 = 1 := by
      dsimp only [Qser1]; rw [← hu1]; exact Units.inv_mul u1
    have h2 : (↑(u2⁻¹) : PowerSeries K) * Qser2 = 1 := by
      dsimp only [Qser2]; rw [← hu2]; exact Units.inv_mul u2
    calc
      aeval γ P = ((↑(u1⁻¹) : PowerSeries K) * Qser1) * ((↑(u2⁻¹) : PowerSeries K) * Qser2) * aeval γ P := by
        rw [h1, h2, one_mul, one_mul]
      _ = (↑(u1⁻¹) : PowerSeries K) * (↑(u2⁻¹) : PowerSeries K) * (Qser1 * Qser2 * aeval γ P) := by ring
      _ = 0 := hinv
  rw [haeval0, map_zero]

/-- **Tangent01 vanishing** for any pencil member `P ∈ 𝔪^n`, from Lemma 6(4a). -/
theorem tangent01_leading_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (s t : K) {n : ℕ}
    (hPmem : C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ n)
    (y : Fin 15 → K) (hy : Tangent01 (normG Q x 2 / normG Q x 1) y) :
    eval y (homogeneousComponent n (coreNorm (normG Q x 1) (C s * centerA Q x + C t * centerB Q x))) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set g1 := normG Q x 1
  set g2 := normG Q x 2
  set ρ := g2 / g1
  set P := C s * centerA Q x + C t * centerB Q x
  set z : Fin 15 → K := fun r ↦ coreScale g1 r * y (legacyRow r)
  rw [homogeneousComponent_coreNorm, eval_coreNorm]
  have hPma (r : Fin 15) : P.degreeOf r ≤ 1 := by
    have hsetup := sing_reg_setup h hα hA
    exact (degreeOf_add_le r _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (hsetup.2.2.2.1 r))
      ((degreeOf_C_mul_le _ _ _).trans (hsetup.2.2.2.2.1 r)))
  have hz13 : z 13 = (g1 + g2) * z 6 := by
    rcases hy with ⟨-, -, h79, -, -, h13⟩
    have hscale : g1 * (1 + ρ) = g1 + g2 := by dsimp only [ρ]; field_simp [hg1]
    have hl13 : legacyRow 13 = 13 := by decide
    have hl6 : legacyRow 6 = 9 := by decide
    have hs13 : coreScale g1 13 = g1 := by simp [coreScale]
    have hs6 : coreScale g1 6 = 1 := by simp [coreScale]
    dsimp only [z]
    rw [hl13, hl6, hs13, hs6, h13, ← h79]
    linear_combination y 7 * hscale
  have hz14 : z 14 = (g1 + g2) * z 7 := by
    rcases hy with ⟨-, -, -, -, h14, -⟩
    have hscale : g1 * (1 + ρ) = g1 + g2 := by dsimp only [ρ]; field_simp [hg1]
    have hl14 : legacyRow 14 = 14 := by decide
    have hl7 : legacyRow 7 = 8 := by decide
    have hs14 : coreScale g1 14 = g1 := by simp [coreScale]
    have hs7 : coreScale g1 7 = 1 := by simp [coreScale]
    dsimp only [z]
    rw [hl14, hl7, hs14, hs7, h14]
    linear_combination y 8 * hscale
  apply leading_zero_of_two_graph_curve hPmem (r1 := 13) (r2 := 14) (s1 := 6) (s2 := 7)
    (by decide) (hPma 13) (hPma 14) (phi.eval_q_ne_zero hα)
    (phi.deriv_identity hMA h.hΔ hα hA hg0 hg3) hz13 hz14
  intro τ hq6 hq7
  let δ : Fin 15 → K := fun r ↦
    if r = 13 then phi.p.eval (x 3 + z 6 * τ) / phi.q.eval (x 3 + z 6 * τ) - phi.p.eval (x 3) / phi.q.eval (x 3)
    else if r = 14 then phi.p.eval (x 3 + z 7 * τ) / phi.q.eval (x 3 + z 7 * τ) - phi.p.eval (x 3) / phi.q.eval (x 3)
    else z r * τ
  let w : Vertex 4 → K := embedV4 δ + layU Q (x 0) (x 1) (x 2) (x 3)
  have hw_v4Low (r : Fin 15) : w (v4Low r) = δ r + layU Q (x 0) (x 1) (x 2) (x 3) (v4Low r) := by
    simp [w, embedV4_v4Low]
  have hw01 : OnSigma01 w := by
    intro v
    by_cases hv : v = top4V
    · subst hv
      have htop : (fun k : Fin 4 ↦ top4V (Equiv.swap 0 1 k)) = top4V := by decide
      rw [htop]
    · rw [swap01_v4Low_eq v hv]
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      rw [v4LowIdx_v4Low]
      rcases hy with ⟨h12, h68, h79, h1112, -, -⟩
      fin_cases r <;> simp [hw_v4Low, δ, z, coreScale, legacyRow, layU, topProfile,
        show weight (v4Low 1) = 1 by decide, show weight (v4Low 2) = 1 by decide,
        show weight (v4Low 6) = 2 by decide, show weight (v4Low 8) = 2 by decide,
        show weight (v4Low 7) = 2 by decide, show weight (v4Low 9) = 2 by decide,
        show weight (v4Low 11) = 3 by decide, show weight (v4Low 12) = 3 by decide,
        h12, h68, h79, h1112]
  have hw6 : w (v4Low 6) = x 3 + z 6 * τ := by
    rw [hw_v4Low]; simp [δ, layU, topProfile, show weight (v4Low 6) = 2 by decide]; ring
  have hw7 : w (v4Low 7) = x 3 + z 7 * τ := by
    rw [hw_v4Low]; simp [δ, layU, topProfile, show weight (v4Low 7) = 2 by decide]; ring
  have hwl2 : w (lagW3 2) = phi.p.eval (w (v4Low 6)) / phi.q.eval (w (v4Low 6)) := by
    change w (v4Low 13) = _
    rw [hw_v4Low, hw6]
    simp [δ, layU, topProfile, show weight (v4Low 13) = 3 by decide, vec4_eq_self, phi.x4Val_eq_div hα]
  have hwl3 : w (lagW3 3) = phi.p.eval (w (v4Low 7)) / phi.q.eval (w (v4Low 7)) := by
    change w (v4Low 14) = _
    rw [hw_v4Low, hw7]
    simp [δ, layU, topProfile, show weight (v4Low 14) = 3 by decide, vec4_eq_self, phi.x4Val_eq_div hα]
  obtain ⟨hAw, hBw⟩ := lemma6_sigma01_vanish h hT phi hvan12 hvan23 w hw01
    (by rwa [hw6]) (by rwa [hw7]) hwl2 hwl3
  simp only [P, centerA, centerB, upperPoint, map_add, map_mul, eval_C, eval_regPsi]
  change s * eval w (pderiv top4V Q) + t * eval w (killVarBT top4V Q) = 0
  rw [hAw, hBw, mul_zero, mul_zero, add_zero]

/-- **Tangent23 vanishing** for any pencil member `P ∈ 𝔪^n`, from Lemma 6(4b). -/
theorem tangent23_leading_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) (hg1 : normG Q x 1 ≠ 0)
    (s t : K) {n : ℕ}
    (hPmem : C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ n)
    (y : Fin 15 → K) (hy : Tangent23 (normG Q x 2 / normG Q x 1) y) :
    eval y (homogeneousComponent n (coreNorm (normG Q x 1) (C s * centerA Q x + C t * centerB Q x))) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set g1 := normG Q x 1
  set g2 := normG Q x 2
  set ρ := g2 / g1
  set P := C s * centerA Q x + C t * centerB Q x
  set z : Fin 15 → K := fun r ↦ coreScale g1 r * y (legacyRow r)
  rw [homogeneousComponent_coreNorm, eval_coreNorm]
  have hPma (r : Fin 15) : P.degreeOf r ≤ 1 := by
    have hsetup := sing_reg_setup h hα hA
    exact (degreeOf_add_le r _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (hsetup.2.2.2.1 r))
      ((degreeOf_C_mul_le _ _ _).trans (hsetup.2.2.2.2.1 r)))
  have hz11 : z 11 = (g1 + g2) * z 7 := by
    rcases hy with ⟨-, -, -, -, h11, -⟩
    have hscale : g1 * (1 + ρ) = g1 + g2 := by dsimp only [ρ]; field_simp [hg1]
    have hl11 : legacyRow 11 = 11 := by decide
    have hl7 : legacyRow 7 = 8 := by decide
    have hs11 : coreScale g1 11 = g1 := by simp [coreScale]
    have hs7 : coreScale g1 7 = 1 := by simp [coreScale]
    dsimp only [z]
    rw [hl11, hl7, hs11, hs7, h11]
    linear_combination y 8 * hscale
  have hz12 : z 12 = (g1 + g2) * z 8 := by
    rcases hy with ⟨-, -, -, -, -, h12⟩
    have hscale : g1 * (1 + ρ) = g1 + g2 := by dsimp only [ρ]; field_simp [hg1]
    have hl12 : legacyRow 12 = 12 := by decide
    have hl8 : legacyRow 8 = 7 := by decide
    have hs12 : coreScale g1 12 = g1 := by simp [coreScale]
    have hs8 : coreScale g1 8 = 1 := by simp [coreScale]
    dsimp only [z]
    rw [hl12, hl8, hs12, hs8, h12]
    linear_combination y 7 * hscale
  apply leading_zero_of_two_graph_curve hPmem (r1 := 11) (r2 := 12) (s1 := 7) (s2 := 8)
    (by decide) (hPma 11) (hPma 12) (phi.eval_q_ne_zero hα)
    (phi.deriv_identity hMA h.hΔ hα hA hg0 hg3) hz11 hz12
  intro τ hq7 hq8
  let δ : Fin 15 → K := fun r ↦
    if r = 11 then phi.p.eval (x 3 + z 7 * τ) / phi.q.eval (x 3 + z 7 * τ) - phi.p.eval (x 3) / phi.q.eval (x 3)
    else if r = 12 then phi.p.eval (x 3 + z 8 * τ) / phi.q.eval (x 3 + z 8 * τ) - phi.p.eval (x 3) / phi.q.eval (x 3)
    else z r * τ
  let w : Vertex 4 → K := embedV4 δ + layU Q (x 0) (x 1) (x 2) (x 3)
  have hw_v4Low (r : Fin 15) : w (v4Low r) = δ r + layU Q (x 0) (x 1) (x 2) (x 3) (v4Low r) := by
    simp [w, embedV4_v4Low]
  have hw23 : OnSigma23 w := by
    intro v
    by_cases hv : v = top4V
    · subst hv
      have htop : (fun k : Fin 4 ↦ top4V (Equiv.swap 2 3 k)) = top4V := by decide
      rw [htop]
    · rw [swap23_v4Low_eq v hv]
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      rw [v4LowIdx_v4Low]
      rcases hy with ⟨h34, h67, h89, h1314, -, -⟩
      fin_cases r <;> simp [hw_v4Low, δ, z, coreScale, legacyRow, layU, topProfile,
        show weight (v4Low 3) = 1 by decide, show weight (v4Low 4) = 1 by decide,
        show weight (v4Low 6) = 2 by decide, show weight (v4Low 7) = 2 by decide,
        show weight (v4Low 8) = 2 by decide, show weight (v4Low 9) = 2 by decide,
        show weight (v4Low 13) = 3 by decide, show weight (v4Low 14) = 3 by decide,
        h34, h67, h89, h1314]
  have hw7 : w (v4Low 7) = x 3 + z 7 * τ := by
    rw [hw_v4Low]; simp [δ, layU, topProfile, show weight (v4Low 7) = 2 by decide]; ring
  have hw8 : w (v4Low 8) = x 3 + z 8 * τ := by
    rw [hw_v4Low]; simp [δ, layU, topProfile, show weight (v4Low 8) = 2 by decide]; ring
  have hwl0 : w (lagW3 0) = phi.p.eval (w (v4Low 7)) / phi.q.eval (w (v4Low 7)) := by
    change w (v4Low 11) = _
    rw [hw_v4Low, hw7]
    simp [δ, layU, topProfile, show weight (v4Low 11) = 3 by decide, vec4_eq_self, phi.x4Val_eq_div hα]
  have hwl1 : w (lagW3 1) = phi.p.eval (w (v4Low 8)) / phi.q.eval (w (v4Low 8)) := by
    change w (v4Low 12) = _
    rw [hw_v4Low, hw8]
    simp [δ, layU, topProfile, show weight (v4Low 12) = 3 by decide, vec4_eq_self, phi.x4Val_eq_div hα]
  obtain ⟨hAw, hBw⟩ := lemma6_sigma23_vanish h hT phi hvan12 hvan23 w hw23
    (by rwa [hw7]) (by rwa [hw8]) hwl0 hwl1
  simp only [P, centerA, centerB, upperPoint, map_add, map_mul, eval_C, eval_regPsi]
  change s * eval w (pderiv top4V Q) + t * eval w (killVarBT top4V Q) = 0
  rw [hAw, hBw, mul_zero, mul_zero, add_zero]

/-- **Tangent12 vanishing** for `C c₀ * centerA Q x + centerB Q x` when `phi.p = C c₀ * phi.q`. -/
theorem tangent12_leading_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q) (c0 : K) (hconst : phi.p = Polynomial.C c0 * phi.q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {n : ℕ}
    (hPmem : C c0 * centerA Q x + centerB Q x ∈ idealOfVars (Fin 15) K ^ n)
    (y : Fin 15 → K) (hy : Tangent12 y) :
    eval y (homogeneousComponent n (coreNorm (normG Q x 1) (C c0 * centerA Q x + centerB Q x))) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hratio := lemma6_sigma12_ratio h hT phi hvan12 hvan23
  have hp_eq : phi.p.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (lagW3 1)) =
      C c0 * phi.q.eval₂ C (X (lagW3 1)) := by
    rw [hconst, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  rw [hp_eq] at hratio
  have hprod : phi.q.eval₂ C (X (lagW3 1)) *
      sigma12Map (C c0 * pderiv top4V Q + killVarBT top4V Q) = 0 := by
    rw [map_add, map_mul, show sigma12Map (C c0) = C c0 from rename_C _ _]
    linear_combination hratio
  have hsig0 : sigma12Map (C c0 * pderiv top4V Q + killVarBT top4V Q) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (phi.eval₂_q_ne_zero (lagW3 1))
  set F4 : MvPolynomial (Vertex 4) K := C c0 * pderiv top4V Q + killVarBT top4V Q
  have hF4_top : F4.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le)
      (degreeOf_killVarBT_self top4V Q).le))
  have hP_eq : C c0 * centerA Q x + centerB Q x = regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) F4 := by
    simp [F4, centerA, centerB, upperPoint, map_add, map_mul, regPsi]
  have hsig_core := coreNorm_regPsi_sigma12Map (Q := Q) x (normG Q x 1) F4 hF4_top
  rw [hsig0, map_zero, map_zero, ← hP_eq] at hsig_core
  have hhc := congrArg (homogeneousComponent n) hsig_core.symm
  rw [map_zero, homogeneousComponent_rename] at hhc
  have hev := congrArg (eval (y ∘ swap23)) hhc
  rw [map_zero, eval_rename] at hev
  have hcomp : ((y ∘ swap23) ∘ (swap23 ∘ sigma12Slot)) = y := by
    rcases hy with ⟨h23, h56, h910, h1213⟩
    funext r
    fin_cases r <;> simp [Function.comp_apply, swap23, sigma12Slot, h23, h56, h910, h1213]
  rwa [hcomp] at hev

/-! ### Section 4: Unconditional Pointwise Order Bounds (`ord ≥ 4` and Constant-`φ` `ord ≥ 5`) -/

/-- At every nondegenerate `{1,2}` core point under `DoubleVAN`, both `centerA Q x` and
`centerB Q x` vanish to order at least `4` at the origin (uniformly for all `ρ = g₂/g₁ ≠ 0`). -/
theorem sing12_core_order_ge_four [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc : ∀ p : Fin 4, normC Q x p = 0) (ha : ∀ r : Fin 6, normA Q x r = 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0) :
    centerA Q x ∈ idealOfVars (Fin 15) K ^ 4 ∧ centerB Q x ∈ idealOfVars (Fin 15) K ^ 4 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set g1 := normG Q x 1
  set g2 := normG Q x 2
  set ρ := g2 / g1
  have hρ : ρ ≠ 0 := div_ne_zero hg2 hg1
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA hg1 hg2
  obtain ⟨hlink01, hlink34⟩ := anchor_two_links data
  obtain ⟨hcop_raw, hA0_raw, hB0_raw, hAma_raw, hBma_raw, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  set An := coreNorm g1 (centerA Q x)
  set Bn := coreNorm g1 (centerB Q x)
  have hcop : IsRelPrime An Bn := isRelPrime_coreNorm hg1 hcop_raw
  have hA0 : eval (0 : Fin 15 → K) An = 0 := eval_zero_coreNorm g1 hA0_raw
  have hB0 : eval (0 : Fin 15 → K) Bn = 0 := eval_zero_coreNorm g1 hB0_raw
  have hAma : ∀ r, An.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hAma_raw _)
  have hBma : ∀ r, Bn.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hBma_raw _)
  let e : Fin 5 → K := fun d ↦ eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)
  have he01 : e 0 = e 1 := by simp only [e, hlink01]
  have he34 : e 3 = e 4 := by simp only [e, hlink34]
  have htrans (s t : K) (n : ℕ) (hm : C s * An + C t * Bn ∈ idealOfVars (Fin 15) K ^ n)
      (d : Fin 5) (u : Fin 25 → K) :
      eval (J ρ d *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) =
        e d * eval (J ρ 2 *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) := by
    have hcomb : C s * An + C t * Bn = coreNorm g1 (C s * centerA Q x + C t * centerB Q x) := by
      simp [An, Bn, map_add, map_mul, coreNorm]
    rw [hcomb] at hm ⊢
    have hm_raw : C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ n :=
      (mem_idealOfVars_pow_coreNorm_iff hg1).mp hm
    have htr := pencil_transfer_at_two data hF0 hF1 s t hm_raw d
    have hev := congrArg (eval (embedV5 (Fin.cons 0 u))) htr
    simp only [map_mul, eval_C] at hev
    rw [homogeneousComponent_coreNorm,
      core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 d u,
      core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 2 u]
    exact hev
  have hdiv (s t : K) (n : ℕ) (hm : C s * An + C t * Bn ∈ idealOfVars (Fin 15) K ^ n)
      (hne : homogeneousComponent n (C s * An + C t * Bn) ≠ 0) :
      sigmaOuter0 (1 + ρ) * sigmaOuter3 (1 + ρ) ∣
        rename sigma12Slot (homogeneousComponent n (C s * An + C t * Bn)) :=
    sigma12_outer_dvd_leading h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 s t n hm hne
  obtain ⟨-, he1, he3, -⟩ := core_characters_vanish hρ hcop hA0 hB0 hAma hBma e he01 he34 htrans hdiv
  -- Deduce `ord(centerA) ≥ 4` and `ord(centerB) ≥ 4` via `order_ge_four_of_tangents`!
  have hord (s t : K) (hneP : C s * centerA Q x + C t * centerB Q x ≠ 0) :
      C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ 4 := by
    obtain ⟨r, hr_mem, hr_ne, -⟩ := RegCascade.exists_order hneP
    have hcomb : coreNorm g1 (C s * centerA Q x + C t * centerB Q x) = C s * An + C t * Bn := by
      simp [An, Bn, map_add, map_mul, coreNorm]
    have hL_ne : homogeneousComponent r (coreNorm g1 (C s * centerA Q x + C t * centerB Q x)) ≠ 0 := by
      rw [homogeneousComponent_coreNorm]
      intro hz
      apply hr_ne
      have := congrArg (coreNorm g1⁻¹) hz
      rwa [coreNorm_comp_inv hg1, map_zero] at this
    have hL_ma : ∀ v, (homogeneousComponent r (coreNorm g1 (C s * centerA Q x + C t * centerB Q x))).degreeOf v ≤ 1 := by
      intro v
      have h1 : (homogeneousComponent r (coreNorm g1 (C s * centerA Q x + C t * centerB Q x))).degreeOf v ≤
          (coreNorm g1 (C s * centerA Q x + C t * centerB Q x)).degreeOf v := by
        rw [degreeOf_le_iff]
        intro d hd
        rw [support_homogeneousComponent] at hd
        exact monomial_le_degreeOf v (Finset.mem_filter.mp hd).1
      conv_rhs at h1 => rw [hcomb]
      exact h1.trans ((degreeOf_add_le v _ _).trans (max_le
        ((degreeOf_C_mul_le _ _ _).trans (hAma v))
        ((degreeOf_C_mul_le _ _ _).trans (hBma v))))
    have hp1_raw : RegCascade.pull (regM Q (baseInit x) 1)
        (homogeneousComponent r (C s * centerA Q x + C t * centerB Q x)) = 0 := by
      have htr := pencil_transfer_at_two data hF0 hF1 s t hr_mem 1
      change _ = C (e 1) * _ at htr
      rw [he1, map_zero, zero_mul] at htr
      exact htr
    have hp3_raw : RegCascade.pull (regM Q (baseInit x) 3)
        (homogeneousComponent r (C s * centerA Q x + C t * centerB Q x)) = 0 := by
      have htr := pencil_transfer_at_two data hF0 hF1 s t hr_mem 3
      change _ = C (e 3) * _ at htr
      rw [he3, map_zero, zero_mul] at htr
      exact htr
    have hp1 : RegCascade.pull (J ρ 1) (homogeneousComponent r (coreNorm g1 (C s * centerA Q x + C t * centerB Q x))) = 0 := by
      rw [homogeneousComponent_coreNorm]
      exact pull_J_eq_zero_of_pull_regM_eq_zero hMA h.hΔ hα hA hc ha hg0 hg3 hg1 1 hp1_raw
    have hp3 : RegCascade.pull (J ρ 3) (homogeneousComponent r (coreNorm g1 (C s * centerA Q x + C t * centerB Q x))) = 0 := by
      rw [homogeneousComponent_coreNorm]
      exact pull_J_eq_zero_of_pull_regM_eq_zero hMA h.hΔ hα hA hc ha hg0 hg3 hg1 3 hp3_raw
    have h4 : 4 ≤ r := order_ge_four_of_tangents hρ hL_ne hL_ma (homogeneousComponent_isHomogeneous r _)
      hp1 hp3
      (tangent01_leading_zero h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 s t hr_mem)
      (tangent23_leading_zero h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 s t hr_mem)
    exact RegCascade.mem_pow_iff_hc.mpr fun m hm ↦
      RegCascade.mem_pow_iff_hc.mp hr_mem m (lt_of_lt_of_le hm h4)
  constructor
  · by_cases hAz : centerA Q x = 0
    · rw [hAz]; exact Ideal.zero_mem _
    · simpa using hord 1 0 (by simpa using hAz)
  · by_cases hBz : centerB Q x = 0
    · rw [hBz]; exact Ideal.zero_mem _
    · simpa using hord 0 1 (by simpa using hBz)

/-- In the constant-`φ` case (`phi.p = C c₀ * phi.q`, forcing `ρ = -1`), the combination
`C c₀ * centerA Q x + centerB Q x` vanishes to order at least `5` at every nondegenerate core point. -/
theorem sing12_core_const_phi_order_ge_five [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q) (c0 : K) (hconst : phi.p = Polynomial.C c0 * phi.q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc : ∀ p : Fin 4, normC Q x p = 0) (ha : ∀ r : Fin 6, normA Q x r = 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0) :
    C c0 * centerA Q x + centerB Q x ∈ idealOfVars (Fin 15) K ^ 5 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set g1 := normG Q x 1
  set g2 := normG Q x 2
  -- First deduce `g1 + g2 = 0`, hence `ρ = g2 / g1 = -1`!
  have hderiv := phi.deriv_identity hMA h.hΔ hα hA hg0 hg3
  have hp'_eq : Polynomial.derivative phi.p = Polynomial.C c0 * Polynomial.derivative phi.q := by
    rw [hconst, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  rw [hp'_eq, hconst] at hderiv
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hderiv
  have hsum0 : g1 + g2 = 0 := by
    have h0 : (g1 + g2) * phi.q.eval (x 3) ^ 2 = 0 := by linear_combination -hderiv
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (phi.eval_q_ne_zero hα))
  have hρ_eq : g2 / g1 = -1 := by
    field_simp [hg1]
    linear_combination hsum0
  set F := C c0 * centerA Q x + centerB Q x
  by_cases hFz : F = 0
  · rw [hFz]; exact Ideal.zero_mem _
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA hg1 hg2
  obtain ⟨hlink01, hlink34⟩ := anchor_two_links data
  obtain ⟨hcop_raw, hA0_raw, hB0_raw, hAma_raw, hBma_raw, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  set An := coreNorm g1 (centerA Q x)
  set Bn := coreNorm g1 (centerB Q x)
  have hcop : IsRelPrime An Bn := isRelPrime_coreNorm hg1 hcop_raw
  have hA0 : eval (0 : Fin 15 → K) An = 0 := eval_zero_coreNorm g1 hA0_raw
  have hB0 : eval (0 : Fin 15 → K) Bn = 0 := eval_zero_coreNorm g1 hB0_raw
  have hAma : ∀ r, An.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hAma_raw _)
  have hBma : ∀ r, Bn.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hBma_raw _)
  let e : Fin 5 → K := fun d ↦ eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)
  have he01 : e 0 = e 1 := by simp only [e, hlink01]
  have he34 : e 3 = e 4 := by simp only [e, hlink34]
  have hρ : g2 / g1 ≠ 0 := div_ne_zero hg2 hg1
  have htrans (s t : K) (n : ℕ) (hm : C s * An + C t * Bn ∈ idealOfVars (Fin 15) K ^ n)
      (d : Fin 5) (u : Fin 25 → K) :
      eval (J (g2 / g1) d *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) =
        e d * eval (J (g2 / g1) 2 *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) := by
    have hcomb : C s * An + C t * Bn = coreNorm g1 (C s * centerA Q x + C t * centerB Q x) := by
      simp [An, Bn, map_add, map_mul, coreNorm]
    rw [hcomb] at hm ⊢
    have hm_raw : C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ n :=
      (mem_idealOfVars_pow_coreNorm_iff hg1).mp hm
    have htr := pencil_transfer_at_two data hF0 hF1 s t hm_raw d
    have hev := congrArg (eval (embedV5 (Fin.cons 0 u))) htr
    simp only [map_mul, eval_C] at hev
    rw [homogeneousComponent_coreNorm,
      core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 d u,
      core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 2 u]
    exact hev
  have hdiv (s t : K) (n : ℕ) (hm : C s * An + C t * Bn ∈ idealOfVars (Fin 15) K ^ n)
      (hne : homogeneousComponent n (C s * An + C t * Bn) ≠ 0) :
      sigmaOuter0 (1 + g2 / g1) * sigmaOuter3 (1 + g2 / g1) ∣
        rename sigma12Slot (homogeneousComponent n (C s * An + C t * Bn)) :=
    sigma12_outer_dvd_leading h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 s t n hm hne
  obtain ⟨-, he1, he3, -⟩ := core_characters_vanish hρ hcop hA0 hB0 hAma hBma e he01 he34 htrans hdiv
  obtain ⟨r, hr_mem, hr_ne, -⟩ := RegCascade.exists_order hFz
  have hF_comb : F = C c0 * centerA Q x + C 1 * centerB Q x := by simp [F]
  have hL_ne : homogeneousComponent r (coreNorm g1 F) ≠ 0 := by
    rw [homogeneousComponent_coreNorm]
    intro hz
    apply hr_ne
    have := congrArg (coreNorm g1⁻¹) hz
    rwa [coreNorm_comp_inv hg1, map_zero] at this
  have hL_ma : ∀ v, (homogeneousComponent r (coreNorm g1 F)).degreeOf v ≤ 1 := by
    intro v
    have h1 : (homogeneousComponent r (coreNorm g1 F)).degreeOf v ≤ (coreNorm g1 F).degreeOf v := by
      rw [degreeOf_le_iff]
      intro d hd
      rw [support_homogeneousComponent] at hd
      exact monomial_le_degreeOf v (Finset.mem_filter.mp hd).1
    have h2 : coreNorm g1 F = C c0 * An + Bn := by simp [F, An, Bn, map_add, map_mul, coreNorm]
    conv_rhs at h1 => rw [h2]
    exact h1.trans ((degreeOf_add_le v _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (hAma v)) (hBma v)))
  have hp1_raw : RegCascade.pull (regM Q (baseInit x) 1) (homogeneousComponent r F) = 0 := by
    rw [hF_comb]
    have htr := pencil_transfer_at_two data hF0 hF1 c0 1 (hF_comb ▸ hr_mem) 1
    change _ = C (e 1) * _ at htr
    rw [he1, map_zero, zero_mul] at htr
    exact htr
  have hp3_raw : RegCascade.pull (regM Q (baseInit x) 3) (homogeneousComponent r F) = 0 := by
    rw [hF_comb]
    have htr := pencil_transfer_at_two data hF0 hF1 c0 1 (hF_comb ▸ hr_mem) 3
    change _ = C (e 3) * _ at htr
    rw [he3, map_zero, zero_mul] at htr
    exact htr
  have hp1 : RegCascade.pull (J (-1) 1) (homogeneousComponent r (coreNorm g1 F)) = 0 := by
    rw [← hρ_eq, homogeneousComponent_coreNorm]
    exact pull_J_eq_zero_of_pull_regM_eq_zero hMA h.hΔ hα hA hc ha hg0 hg3 hg1 1 hp1_raw
  have hp3 : RegCascade.pull (J (-1) 3) (homogeneousComponent r (coreNorm g1 F)) = 0 := by
    rw [← hρ_eq, homogeneousComponent_coreNorm]
    exact pull_J_eq_zero_of_pull_regM_eq_zero hMA h.hΔ hα hA hc ha hg0 hg3 hg1 3 hp3_raw
  have h01 : ∀ y, Tangent01 (-1) y → eval y (homogeneousComponent r (coreNorm g1 F)) = 0 := by
    intro y hy
    rw [← hρ_eq] at hy
    have := tangent01_leading_zero h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 c0 1 (hF_comb ▸ hr_mem) y hy
    simpa [F] using this
  have h23 : ∀ y, Tangent23 (-1) y → eval y (homogeneousComponent r (coreNorm g1 F)) = 0 := by
    intro y hy
    rw [← hρ_eq] at hy
    have := tangent23_leading_zero h hT phi hvan12 hvan23 hα hA hg0 hg3 hg1 c0 1 (hF_comb ▸ hr_mem) y hy
    simpa [F] using this
  have h12 : ∀ y, Tangent12 y → eval y (homogeneousComponent r (coreNorm g1 F)) = 0 :=
    tangent12_leading_zero h hT phi c0 hconst hvan12 hvan23 hα hA hr_mem
  have h5 : 5 ≤ r := order_ge_five_of_tangents hL_ne hL_ma (homogeneousComponent_isHomogeneous r _)
    hp1 hp3 h01 h23 h12
  exact RegCascade.mem_pow_iff_hc.mpr fun m hm ↦
    RegCascade.mem_pow_iff_hc.mp hr_mem m (lt_of_lt_of_le hm h5)

#print axioms coreNorm_comp_inv
#print axioms core_regM_intertwine
#print axioms sigma12_outer_dvd_leading
#print axioms tangent01_leading_zero
#print axioms tangent23_leading_zero
#print axioms tangent12_leading_zero
#print axioms sing12_core_order_ge_four
#print axioms sing12_core_const_phi_order_ge_five

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
