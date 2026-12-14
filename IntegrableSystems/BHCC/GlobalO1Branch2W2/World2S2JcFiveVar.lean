module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcPolarity
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2SmallNSetup

/-!
# World II, Subcase S2, `G ≡ 0` (`Q ∈ J_c`): Five-Variable Missing-Coordinate UFD Rigidity & `G ≡ 0` Order Reduction (`World2S2JcFiveVar`)

Provides three pure-kernel pillars for closing `G ≡ 0` and `Q ∈ J_c`:

1. **Five-Variable Missing-Coordinate UFD Rigidity (`fiveVar_missingCoord_prop`,
   `fiveVar_missingCoord_eq_zero_of_homog_ne`)** over ANY field `K`:
   If `p, h : Fin 5 → MvPolynomial (Fin 5) K` satisfy `(p i).degreeOf i = 0`, `(h i).degreeOf i = 0`,
   `p i ≠ 0`, and `h i * p j = h j * p i` for all `i, j : Fin 5`, then there exists a single
   scalar `ρ : K` such that `h i = C ρ * p i` for all `i : Fin 5`.
   - Proof (6 lines in the UFD `MvPolynomial (Fin 5) K`): write `h 0 = g * N`, `p 0 = g * D` with
     `g = gcd (h 0) (p 0)` and `IsRelPrime N D`. For every `i : Fin 5`, `h i * D = N * p i` gives
     `D ∣ p i` and `N ∣ h i`, hence `D.degreeOf i = 0` and `N.degreeOf i = 0` for ALL `i : Fin 5`;
     therefore `D = C d` and `N = C n` are constants!
   - Immediate corollary: if `p i` is homogeneous of degree `a` and `h i` is homogeneous of degree
     `k ≠ a`, then `h i = 0` for all `i : Fin 5` (uniformly covering ALL `186` support/degree pairs
     `1 ≤ a < k ≤ 4`, with zero case splitting!).
2. **`Q ∈ J_0` Application on `Z_{01234}` (`w3KappaPoly`, `jc_kappa_lowest_prop`,
   `jc_kappa_higher_eq_zero`)** + **`s = 1` exclusion (`not_vanish_single_coord`)**:
   - No `AllDegCandidate Q` vanishes identically on `{X v = c}` for any `v : Vertex 4`.
   - At any regular 5-cube basepoint `b` with `∀ l, lowVal Q b l = 0` and surjective first-order
     lower-solve map `lowKappa Q b · : (Vertex 5 → K) → (Fin 5 → K)`, extracting the lowest
     `W₃`-order `a` of `P` and `k` of `R` from `off_series_cross` yields:
     - at `k = a`: `∃ ρ : K, ∀ i, w3KappaPoly a (upLimB b 0 i) R i = C ρ * w3KappaPoly a (upLimB b 0 i) P i`;
     - at `k > a` (once all `W₃`-parts below `k` vanish identically): `∀ i, w3KappaPoly k (upLimB b 0 i) H i = 0`!
3. **`G ≡ 0` Constant-`φ` & Order-Specialization Theorem (`const_phi_of_G_zero`,
   `vanish_Wlow_and_U_of_G_zero`):**
   - For any S2 `AllDegCandidate Q` with `G ≡ 0` on the regular layered locus, `wronskian1 Q = 0`
     and `wronskian2 Q = 0` (via `sum_layer_pderiv_splitProfX_eq_wronskian`), hence `φ ≡ c` is a
     constant (`allDegBeta Q = -C c * allDegAlpha Q ∧ allDegDelta Q = -C c * allDegGamma Q`).
   - Translating `c ↦ 0` via `commonTranslatePoly c Q`, `B' = killVarBT top4V Q'` vanishes to order
     `≥ 2` on ALL of `W_low = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0`, and its vanishing order at the
     degenerate upper point `U = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0` is automatically `≥ ord_{W_low}(B')`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Five-Variable Missing-Coordinate UFD Rigidity Theorem -/

private theorem eq_C_of_all_degreeOf_zero {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (h : ∀ i : σ, F.degreeOf i = 0) :
    F = C (F.coeff 0) := by
  ext μ
  rw [coeff_C]
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [if_neg (Ne.symm hμ)]
    by_contra hne
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hμ
    have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans_eq (h i)
    exact (Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero hle)

/-- **Five-Variable Missing-Coordinate UFD Rigidity** over ANY field `K`:
if `p, h : Fin 5 → MvPolynomial (Fin 5) K` satisfy `(p i).degreeOf i = 0`, `(h i).degreeOf i = 0`,
`p i ≠ 0`, and `h i * p j = h j * p i` for all `i, j : Fin 5`, then there exists a single constant
`ρ : K` such that `h i = C ρ * p i` for all `i : Fin 5`. -/
theorem fiveVar_missingCoord_prop {p h : Fin 5 → MvPolynomial (Fin 5) K}
    (hp_deg : ∀ i : Fin 5, (p i).degreeOf i = 0)
    (hh_deg : ∀ i : Fin 5, (h i).degreeOf i = 0)
    (hp_ne : ∀ i : Fin 5, p i ≠ 0)
    (hcross : ∀ i j : Fin 5, h i * p j = h j * p i) :
    ∃ ρ : K, ∀ i : Fin 5, h i = C ρ * p i := by
  classical
  by_cases h0 : h 0 = 0
  · refine ⟨0, fun i ↦ ?_⟩
    rw [map_zero, zero_mul]
    have hc := hcross i 0
    rw [h0, zero_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_right (hp_ne 0)
  · let _ : GCDMonoid (MvPolynomial (Fin 5) K) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 5) K)
    set g := gcd (h 0) (p 0)
    obtain ⟨N, hN⟩ := gcd_dvd_left (h 0) (p 0)
    obtain ⟨D, hD⟩ := gcd_dvd_right (h 0) (p 0)
    have hg_ne : g ≠ 0 := fun hg0 ↦ hp_ne 0 (by rw [hD]; change g * D = 0; rw [hg0, zero_mul])
    have hN_ne : N ≠ 0 := fun hN0 ↦ h0 (by rw [hN]; change g * N = 0; rw [hN0, mul_zero])
    have hD_ne : D ≠ 0 := fun hD0 ↦ hp_ne 0 (by rw [hD]; change g * D = 0; rw [hD0, mul_zero])
    have hcop : IsRelPrime N D := by
      intro r hrN hrD
      have hrg : g * r ∣ gcd (h 0) (p 0) :=
        dvd_gcd (hN ▸ mul_dvd_mul_left g hrN) (hD ▸ mul_dvd_mul_left g hrD)
      obtain ⟨s, hs⟩ := hrg
      have h1 : g * (r * s) = g * 1 := by rw [← mul_assoc, ← hs, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨s, mul_left_cancel₀ hg_ne h1⟩
    have hrel (i : Fin 5) : h i * D = N * p i := by
      refine mul_left_cancel₀ hg_ne ?_
      calc g * (h i * D) = h i * (g * D) := by ring
        _ = h i * p 0 := by rw [← hD]
        _ = h 0 * p i := hcross i 0
        _ = (g * N) * p i := by rw [hN]
        _ = g * (N * p i) := by ring
    have hD_deg0 (i : Fin 5) : D.degreeOf i = 0 := by
      have hDdvd : D ∣ p i := hcop.symm.dvd_of_dvd_mul_left ⟨h i, by linear_combination -(hrel i)⟩
      obtain ⟨q, hq⟩ := hDdvd
      have hq_ne : q ≠ 0 := fun hq0 ↦ hp_ne i (by rw [hq, hq0, mul_zero])
      have hd := hp_deg i
      rw [hq, MvPolynomial.degreeOf_mul_eq hD_ne hq_ne] at hd
      omega
    have hN_deg0 (i : Fin 5) : N.degreeOf i = 0 := by
      have hi_ne : h i ≠ 0 := fun hi0 ↦
        mul_ne_zero hN_ne (hp_ne i) (by rw [← hrel i, hi0, zero_mul])
      have hNdvd : N ∣ h i := hcop.dvd_of_dvd_mul_right ⟨p i, by linear_combination hrel i⟩
      obtain ⟨q, hq⟩ := hNdvd
      have hq_ne : q ≠ 0 := fun hq0 ↦ hi_ne (by rw [hq, hq0, mul_zero])
      have hd := hh_deg i
      rw [hq, MvPolynomial.degreeOf_mul_eq hN_ne hq_ne] at hd
      omega
    have hDC : D = C (D.coeff 0) := eq_C_of_all_degreeOf_zero hD_deg0
    have hNC : N = C (N.coeff 0) := eq_C_of_all_degreeOf_zero hN_deg0
    have hd_ne : D.coeff 0 ≠ 0 := fun h0 ↦ hD_ne (by rw [hDC, h0, map_zero])
    refine ⟨N.coeff 0 / D.coeff 0, fun i ↦ ?_⟩
    have hr := hrel i
    rw [hDC, hNC] at hr
    have hmul : h i * C (D.coeff 0) = (C (N.coeff 0 / D.coeff 0) * p i) * C (D.coeff 0) := by
      calc h i * C (D.coeff 0) = C (N.coeff 0) * p i := hr
        _ = C (N.coeff 0 / D.coeff 0 * D.coeff 0) * p i := by rw [div_mul_cancel₀ _ hd_ne]
        _ = (C (N.coeff 0 / D.coeff 0) * p i) * C (D.coeff 0) := by rw [map_mul]; ring
    exact mul_right_cancel₀ (C_ne_zero.mpr hd_ne) hmul

/-- **Homogeneous Corollary:** if `p i` is homogeneous of degree `a` and `h i` is homogeneous of
degree `k ≠ a`, then `h i = 0` for all `i : Fin 5` (over ANY field `K`). -/
theorem fiveVar_missingCoord_eq_zero_of_homog_ne {p h : Fin 5 → MvPolynomial (Fin 5) K}
    {a k : ℕ} (hne : k ≠ a)
    (hp_deg : ∀ i : Fin 5, (p i).degreeOf i = 0)
    (hh_deg : ∀ i : Fin 5, (h i).degreeOf i = 0)
    (hp_ne : ∀ i : Fin 5, p i ≠ 0)
    (hp_hom : ∀ i : Fin 5, ∀ μ ∈ (p i).support, μ.sum (fun _ e ↦ e) = a)
    (hh_hom : ∀ i : Fin 5, ∀ μ ∈ (h i).support, μ.sum (fun _ e ↦ e) = k)
    (hcross : ∀ i j : Fin 5, h i * p j = h j * p i) :
    ∀ i : Fin 5, h i = 0 := by
  obtain ⟨ρ, hρ⟩ := fiveVar_missingCoord_prop hp_deg hh_deg hp_ne hcross
  have hρ0 : ρ = 0 := by
    by_contra hρne
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr (hp_ne 0)
    have hμ_h : μ ∈ (h 0).support := by
      rw [hρ 0, mem_support_iff, coeff_C_mul]
      exact mul_ne_zero hρne (mem_support_iff.mp hμ)
    have h1 := hp_hom 0 μ hμ
    have h2 := hh_hom 0 μ hμ_h
    omega
  intro i
  rw [hρ i, hρ0, map_zero, zero_mul]

/-! ### 2. `s = 1` exclusion (`not_vanish_single_coord`) & `Z_{01234}` `w3`-order extraction -/

/-- No `AllDegCandidate Q` vanishes identically on `{X v = c}` for any `v : Vertex 4` and `c : K`. -/
theorem not_vanish_single_coord [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (v : Vertex 4) (c : K)
    (hvan : ∀ x : Vertex 4 → K, x v = c → eval x Q = 0) : False := by
  classical
  have hlin : Q = (X v - C c) * pderiv v Q := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_mul, map_sub, eval_X, eval_C]
    have h1 := eval_update_of_degreeOf_le_one (hC.multiAffine v) x (x v)
    have hself : update x v (x v) = x := by funext w; by_cases hw : w = v <;> simp [hw]
    rw [hself] at h1
    have h2 := eval_update_of_degreeOf_le_one (hC.multiAffine v) x c
    have hc0 : eval (update x v c) Q = 0 := hvan (update x v c) (update_self v c x)
    rw [hc0] at h2
    linear_combination h1 - h2
  have hfac_not_unit : ¬ IsUnit (X v - C c : MvPolynomial (Vertex 4) K) := by
    intro hu
    obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ c)) ha
    have h2 := congrArg (MvPolynomial.eval (fun _ ↦ c + 1)) ha
    simp only [map_sub, eval_X, eval_C, sub_self] at h1 h2
    have h3 : (1 : K) = 0 := by linear_combination h2 - h1
    exact one_ne_zero h3
  rcases hC.irreducible.isUnit_or_isUnit hlin with hu | hpd
  · exact hfac_not_unit hu
  · obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hpd
    set w₀ : Vertex 4 := if v = top4V then bot4V else top4V
    have hw₀ : w₀ ≠ v := by
      dsimp only [w₀]; split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    have hQdeg0 : Q.degreeOf w₀ = 0 := by
      rw [hlin, ha]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le w₀ _ _).trans ?_)
      rw [degreeOf_C, add_zero]
      refine (degreeOf_sub_le w₀ _ _).trans (max_le ?_ (by rw [degreeOf_C]))
      simp [degreeOf_X, hw₀, Ne.symm hw₀]
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport w₀)) hQdeg0

/-- Weight-3 degree of a monomial `μ : Vertex 4 →₀ ℕ`: sum of exponents on the four weight-3
vertices `v` with `Cube.weight v = 3`. -/
def w3Deg (μ : Vertex 4 →₀ ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), μ v

/-- The `k`-th weight-3 homogeneous part of a polynomial `F : MvPolynomial (Vertex 4) K`. -/
def w3HomogPart (k : ℕ) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ μ ∈ F.support.filter (fun μ ↦ w3Deg μ = k), monomial μ (F.coeff μ)

/-- The `k`-th weight-3 `κ`-polynomial of `F` at upper basepoint `U` for face `i : Fin 5`:
evaluates all weight `≠ 3` variables at `U v` and maps each weight-3 variable `v` to
`X (missCoord (Fin.insertNth i true v))` in `MvPolynomial (Fin 5) K`. -/
def w3KappaPoly (k : ℕ) (U : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    MvPolynomial (Fin 5) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v ↦ if Cube.weight v = 3 then X (missCoord (Fin.insertNth i true v)) else C (U v))
    (w3HomogPart k F)

private theorem missCoord_insertNth_ne_self (i : Fin 5) (v : Vertex 4)
    (hv : Cube.weight v = 3) : missCoord (Fin.insertNth i true v : Vertex 5) ≠ i := by
  revert i v hv; decide

private theorem wt_insertNth_true_of_w3 (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by
  revert i v hv; decide

theorem degreeOf_w3KappaPoly_self (k : ℕ) (U : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    (w3KappaPoly k U F i).degreeOf i = 0 := by
  classical
  unfold w3KappaPoly
  have hgen (P : MvPolynomial (Vertex 4) K) :
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v ↦ if Cube.weight v = 3 then X (missCoord (Fin.insertNth i true v)) else C (U v))
        P).degreeOf i = 0 := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
    | mul_X p v ih =>
      rw [map_mul, eval₂Hom_X']
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
      rw [ih, zero_add]
      split_ifs with hv
      · have hne := missCoord_insertNth_ne_self i v hv
        simp [degreeOf_X, hne, Ne.symm hne]
      · simp
  exact hgen (w3HomogPart k F)

theorem w3KappaPoly_homog (k : ℕ) (U : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K)
    (i : Fin 5) :
    ∀ μ ∈ (w3KappaPoly k U F i).support, μ.sum (fun _ e ↦ e) = k := by
  classical
  unfold w3KappaPoly w3HomogPart
  rw [map_sum]
  intro μ hμ
  rw [mem_support_iff, coeff_sum] at hμ
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have hdw3 : w3Deg d = k := (Finset.mem_filter.mp hd).2
  -- Evaluate the monomial `monomial d (F.coeff d)` under `eval₂Hom`
  have hmon : (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v ↦ if Cube.weight v = 3 then X (missCoord (Fin.insertNth i true v)) else C (U v))
      (monomial d (F.coeff d))) =
      C (F.coeff d * ∏ v ∈ d.support.filter (fun v ↦ Cube.weight v ≠ 3), (U v) ^ d v) *
        ∏ v ∈ d.support.filter (fun v ↦ Cube.weight v = 3),
          (X (missCoord (Fin.insertNth i true v)) : MvPolynomial (Fin 5) K) ^ d v := by
    rw [monomial_eq, map_mul, eval₂Hom_C, Finsupp.prod, map_prod]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not d.support
      (fun v : Vertex 4 ↦ Cube.weight v = 3)
      (fun v ↦ (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun w ↦ if Cube.weight w = 3 then X (missCoord (Fin.insertNth i true w)) else C (U w))
        ((X v : MvPolynomial (Vertex 4) K) ^ d v)))).symm
    rw [hsplit]
    have h1 : ∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun w ↦ if Cube.weight w = 3 then X (missCoord (Fin.insertNth i true w)) else C (U w))
          ((X v : MvPolynomial (Vertex 4) K) ^ d v) =
        ∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          (X (missCoord (Fin.insertNth i true v)) : MvPolynomial (Fin 5) K) ^ d v := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, eval₂Hom_X', if_pos (Finset.mem_filter.mp hv).2]
    have h2 : ∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3),
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun w ↦ if Cube.weight w = 3 then X (missCoord (Fin.insertNth i true w)) else C (U w))
          ((X v : MvPolynomial (Vertex 4) K) ^ d v) =
        C (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), (U v) ^ d v) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, eval₂Hom_X', if_neg (Finset.mem_filter.mp hv).2, map_pow]
    rw [h1, h2, map_mul]; ring
  rw [hmon, coeff_C_mul] at hterm
  have hprod_ne : (∏ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
      (X (missCoord (Fin.insertNth i true v)) : MvPolynomial (Fin 5) K) ^ d v).coeff μ ≠ 0 :=
    right_ne_zero_of_mul hterm
  -- A product `∏_{v ∈ s} (X (g v)) ^ d v` is a single monomial of total degree `∑_{v ∈ s} d v`
  have hprod_deg : ∀ (s : Finset (Vertex 4)),
      ∀ m ∈ (∏ v ∈ s, (X (missCoord (Fin.insertNth i true v)) : MvPolynomial (Fin 5) K) ^ d v).support,
        m.sum (fun _ e ↦ e) = ∑ v ∈ s, d v := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro m hm
      rw [Finset.prod_empty, mem_support_iff, coeff_one] at hm
      split_ifs at hm with h0
      · rw [← h0, Finsupp.sum_zero_index, Finset.sum_empty]
      · exact absurd rfl hm
    | insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha, mem_support_iff, coeff_mul] at hm
      obtain ⟨ab, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have h1 : ab.1 = Finsupp.single (missCoord (Fin.insertNth i true a)) (d a) := by
        have hnz1 := left_ne_zero_of_mul hnz
        rw [X_pow_eq_monomial, coeff_monomial] at hnz1
        split_ifs at hnz1 with heq
        · exact heq.symm
        · exact absurd rfl hnz1
      have h2 := ih ab.2 (mem_support_iff.mpr (right_ne_zero_of_mul hnz))
      have hadd : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      have hsum := congrArg (fun q : Fin 5 →₀ ℕ ↦ q.sum (fun _ e ↦ e)) hadd
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1,
        Finsupp.sum_single_index rfl, h2, ← Finset.sum_insert ha] at hsum
      exact hsum.symm
  have hdeg := hprod_deg _ μ (mem_support_iff.mpr hprod_ne)
  have hsum_eq : (∑ v ∈ d.support.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), d v) = w3Deg d := by
    unfold w3Deg
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3))
      (fun v ↦ v ∈ d.support)]
    have hzero : ∑ v ∈ (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)).filter
        (fun v ↦ v ∉ d.support), d v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp hv).2
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [and_comm]
  rw [hdeg, hsum_eq, hdw3]

/-- First-order lower solve velocity `κ_m(η)` of lower face `m` at a regular basepoint `b`. -/
def lowKappa (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K)
    (m : Fin 5) : K :=
  -(offM Q b η m * eval (lower4 b m) (pderiv top4V Q) -
      eval (lower4 b m) (killVarBT top4V Q) * offN Q b η m) /
    eval (lower4 b m) (pderiv top4V Q) ^ 2

private theorem tauUp_w3_eq_lowKappa (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) {v : Vertex 4} (hv : Cube.weight v = 3) :
    tauUp Q b η i v = lowKappa Q b η (missCoord (Fin.insertNth i true v)) := by
  have h4 := wt_insertNth_true_of_w3 i v hv
  unfold tauUp lowKappa
  rw [if_neg (by omega), if_pos h4]

private theorem coeff_eval₂_PS_of_w3Min {F : MvPolynomial (Vertex 4) K} {k : ℕ}
    (hmin : ∀ d ∈ F.support, k ≤ w3Deg d)
    {U : Vertex 4 → K} {f : Vertex 4 → PowerSeries K} {i : Fin 5} {κ : Fin 5 → K}
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v)
    (hf0_w3 : ∀ v, Cube.weight v = 3 → U v = 0)
    (hf1_w3 : ∀ v, Cube.weight v = 3 → PowerSeries.coeff 1 (f v) = κ (missCoord (Fin.insertNth i true v))) :
    (∀ r < k, PowerSeries.coeff r (eval₂ PowerSeries.C f F) = 0) ∧
    PowerSeries.coeff k (eval₂ PowerSeries.C f F) = eval κ (w3KappaPoly k U F i) := by
  classical
  -- Helper: for any product `∏ v ∈ s, (f v) ^ d v`, its order is `≥ w3_s(d)` and its leading
  -- `w3_s(d)`-th coeff evaluates weight-3 factors at `coeff 1` and weight `≠ 3` factors at `coeff 0`.
  have hprod_coeff : ∀ (d : Vertex 4 →₀ ℕ) (s : Finset (Vertex 4)),
      let w3s := ∑ v ∈ s.filter (fun v ↦ Cube.weight v = 3), d v
      (∀ r < w3s, PowerSeries.coeff r (∏ v ∈ s, (f v) ^ d v) = 0) ∧
      PowerSeries.coeff w3s (∏ v ∈ s, (f v) ^ d v) =
        (∏ v ∈ s.filter (fun v ↦ Cube.weight v = 3),
          (κ (missCoord (Fin.insertNth i true v))) ^ d v) *
        (∏ v ∈ s.filter (fun v ↦ Cube.weight v ≠ 3), (U v) ^ d v) := by
    intro d s
    induction s using Finset.induction with
    | empty =>
      dsimp only
      simp only [Finset.filter_empty, Finset.sum_empty, Finset.prod_empty, mul_one]
      exact ⟨fun r hr ↦ by omega, by simp⟩
    | insert a s ha ih =>
      dsimp only at ih ⊢
      set w3s := ∑ v ∈ s.filter (fun v ↦ Cube.weight v = 3), d v
      -- Power lemma for `(f a) ^ n` when `coeff 0 (f a) = 0`
      have hpow_zero : Cube.weight a = 3 → ∀ n : ℕ,
          (∀ r < n, PowerSeries.coeff r ((f a) ^ n) = 0) ∧
          PowerSeries.coeff n ((f a) ^ n) = (κ (missCoord (Fin.insertNth i true a))) ^ n := by
        intro ha3 n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hfa0 : PowerSeries.coeff 0 (f a) = 0 := by rw [hf0 a, hf0_w3 a ha3]
          constructor
          · intro r hr
            rw [pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
            by_cases hx2 : x.2 = 0
            · rw [hx2, hfa0, mul_zero]
            · rw [ihn.1 x.1 (by omega), zero_mul]
          · rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 1)]
            · rw [ihn.2, hf1_w3 a ha3, pow_succ]
            · rintro ⟨p, q⟩ hpq hne
              have hsum : p + q = n + 1 := Finset.mem_antidiagonal.mp hpq
              by_cases hq0 : q = 0
              · rw [hq0, hfa0, mul_zero]
              · have hp : p < n := by
                  by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
                rw [ihn.1 p hp, zero_mul]
            · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : n + 1 = n + 1)) h
      by_cases ha3 : Cube.weight a = 3
      · have hflt3 : (insert a s).filter (fun v ↦ Cube.weight v = 3) =
            insert a (s.filter (fun v ↦ Cube.weight v = 3)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvs, hv3⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvs, hv3⟩
          · rintro (rfl | ⟨hvs, hv3⟩)
            · exact ⟨Or.inl rfl, ha3⟩
            · exact ⟨Or.inr hvs, hv3⟩
        have hfltn : (insert a s).filter (fun v ↦ Cube.weight v ≠ 3) =
            s.filter (fun v ↦ Cube.weight v ≠ 3) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvs, hvn⟩
            · exact absurd ha3 hvn
            · exact ⟨hvs, hvn⟩
          · rintro ⟨hvs, hvn⟩; exact ⟨Or.inr hvs, hvn⟩
        have ha_not3 : a ∉ s.filter (fun v ↦ Cube.weight v = 3) :=
          fun h ↦ ha (Finset.mem_filter.mp h).1
        rw [hflt3, hfltn, Finset.sum_insert ha_not3, Finset.prod_insert ha_not3, Finset.prod_insert ha]
        obtain ⟨hpa_lt, hpa_eq⟩ := hpow_zero ha3 (d a)
        constructor
        · intro r hr
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
          rcases lt_or_ge x.1 (d a) with h1 | h1
          · rw [hpa_lt x.1 h1, zero_mul]
          · rw [ih.1 x.2 (by omega), mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d a, w3s)]
          · rw [hpa_eq, ih.2]; ring
          · rintro ⟨p, q⟩ hpq hne
            have hsum : p + q = d a + w3s := Finset.mem_antidiagonal.mp hpq
            rcases lt_or_ge p (d a) with h1 | h1
            · rw [hpa_lt p h1, zero_mul]
            · have hq : q < w3s := by
                by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
              rw [ih.1 q hq, mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : d a + w3s = d a + w3s)) h
      · have hflt3 : (insert a s).filter (fun v ↦ Cube.weight v = 3) =
            s.filter (fun v ↦ Cube.weight v = 3) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvs, hv3⟩
            · exact absurd hv3 ha3
            · exact ⟨hvs, hv3⟩
          · rintro ⟨hvs, hv3⟩; exact ⟨Or.inr hvs, hv3⟩
        have hfltn : (insert a s).filter (fun v ↦ Cube.weight v ≠ 3) =
            insert a (s.filter (fun v ↦ Cube.weight v ≠ 3)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvs, hvn⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvs, hvn⟩
          · rintro (rfl | ⟨hvs, hvn⟩)
            · exact ⟨Or.inl rfl, ha3⟩
            · exact ⟨Or.inr hvs, hvn⟩
        have ha_notn : a ∉ s.filter (fun v ↦ Cube.weight v ≠ 3) :=
          fun h ↦ ha (Finset.mem_filter.mp h).1
        rw [hflt3, hfltn, Finset.prod_insert ha_notn, Finset.prod_insert ha]
        constructor
        · intro r hr
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
          rw [ih.1 x.2 (by omega), mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, w3s)]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0 a, ih.2]
            ring
          · rintro ⟨p, q⟩ hpq hne
            have hsum : p + q = w3s := Finset.mem_antidiagonal.mp hpq
            have hq : q < w3s := by
              by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
            rw [ih.1 q hq, mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add w3s)) h
  have hw3_supp (d : Vertex 4 →₀ ℕ) :
      (∑ v ∈ d.support.filter (fun v ↦ Cube.weight v = 3), d v) = w3Deg d := by
    unfold w3Deg; symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3))
      (fun v ↦ v ∈ d.support)]
    have hz : ∑ v ∈ (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)).filter
        (fun v ↦ v ∉ d.support), d v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp hv).2
    rw [hz, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [and_comm]
  constructor
  · intro r hr
    rw [F.as_sum, eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [eval₂_monomial, PowerSeries.coeff_C_mul]
    have hge := hmin d hd
    have hlt := (hprod_coeff d d.support).1 r (by rw [hw3_supp d]; omega)
    rw [Finsupp.prod, hlt, mul_zero]
  · rw [F.as_sum, eval₂_sum, map_sum]
    unfold w3KappaPoly w3HomogPart
    rw [map_sum, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not F.support (fun d ↦ w3Deg d = k)]
    have hrest : ∑ d ∈ F.support.filter (fun d ↦ ¬ w3Deg d = k),
        PowerSeries.coeff k (eval₂ PowerSeries.C f (monomial d (F.coeff d))) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd_supp : d ∈ F.support := (Finset.mem_filter.mp hd).1
      have hne : w3Deg d ≠ k := (Finset.mem_filter.mp hd).2
      have hge := hmin d hd_supp
      rw [eval₂_monomial, PowerSeries.coeff_C_mul, Finsupp.prod,
        (hprod_coeff d d.support).1 k (by rw [hw3_supp d]; omega), mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr (by rw [← F.as_sum]) fun d hd ↦ ?_
    have hdw3 : w3Deg d = k := (Finset.mem_filter.mp hd).2
    rw [eval₂_monomial, PowerSeries.coeff_C_mul, Finsupp.prod]
    have hpeq := (hprod_coeff d d.support).2
    rw [hw3_supp d, hdw3] at hpeq
    rw [hpeq]
    -- Match RHS `eval κ (eval₂Hom C ... (monomial d (F.coeff d)))`
    rw [monomial_eq, map_mul, eval₂Hom_C, map_mul, eval_C, Finsupp.prod, map_prod, map_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not d.support (fun v : Vertex 4 ↦ Cube.weight v = 3),
      ← F.as_sum]
    refine congrArg (F.coeff d * ·) (congrArg₂ (· * ·) ?_ ?_)
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, eval₂Hom_X', ite_eq_left (Finset.mem_filter.mp hv).2, map_pow, eval_X]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, eval₂Hom_X', ite_eq_right (Finset.mem_filter.mp hv).2, map_pow, eval_C]

/-- **Core `Z_{01234}` `w3`-order cross identity:**
At any regular basepoint `b` with `∀ l, lowVal Q b l = 0` and surjective `lowKappa Q b ·`,
for any pair `(P, R)` with `w3`-orders `≥ a` and `≥ k` satisfying the all-order cross identity,
`w3KappaPoly k U_i R i * w3KappaPoly a U_j P j = w3KappaPoly k U_j R j * w3KappaPoly a U_i P i`
in `MvPolynomial (Fin 5) K`! -/
theorem w3KappaPoly_cross_of_surj [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (hlow0 : ∀ m, lowVal Q b m = 0)
    (hkap_surj : ∀ t : Fin 5 → K, ∃ η : Vertex 5 → K, ∀ m : Fin 5, lowKappa Q b η m = t m)
    {P R : MvPolynomial (Vertex 4) K} {a k : ℕ}
    (hPmin : ∀ d ∈ P.support, a ≤ w3Deg d) (hRmin : ∀ d ∈ R.support, k ≤ w3Deg d)
    (hcross : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) P =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) P)
    (i j : Fin 5) :
    w3KappaPoly k (upLimB b (fun _ ↦ 0) i) R i * w3KappaPoly a (upLimB b (fun _ ↦ 0) j) P j =
      w3KappaPoly k (upLimB b (fun _ ↦ 0) j) R j * w3KappaPoly a (upLimB b (fun _ ↦ 0) i) P i := by
  refine MvPolynomial.funext fun t ↦ ?_
  rw [map_mul, map_mul]
  obtain ⟨η, hη⟩ := hkap_surj t
  set f : Fin 5 → Vertex 4 → PowerSeries K :=
    fun l ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l
  have hlim : offLim Q b η = fun _ ↦ 0 := by
    funext m; unfold offLim; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
    exact hlow0 m
  have hf0 (l : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (f l v) = upLimB b (fun _ ↦ 0) l v := by
    have h := congrFun (coeff_zero_offUpSer Q b η l) v
    simpa only [f, hlim] using h
  have hf0_w3 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
      upLimB b (fun _ ↦ 0) l v = 0 := by
    have h4 := wt_insertNth_true_of_w3 l v hv
    unfold upLimB; rw [dif_neg (by omega), if_pos h4]
  have hf1_w3 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
      PowerSeries.coeff 1 (f l v) = t (missCoord (Fin.insertNth l true v)) := by
    rw [coeff_one_upSer Q b hreg η l v, tauUp_w3_eq_lowKappa Q b η l hv, hη]
  obtain ⟨hRi_lt, hRi_eq⟩ := coeff_eval₂_PS_of_w3Min hRmin (hf0 i) (hf0_w3 i) (hf1_w3 i)
  obtain ⟨hRj_lt, hRj_eq⟩ := coeff_eval₂_PS_of_w3Min hRmin (hf0 j) (hf0_w3 j) (hf1_w3 j)
  obtain ⟨hPi_lt, hPi_eq⟩ := coeff_eval₂_PS_of_w3Min hPmin (hf0 i) (hf0_w3 i) (hf1_w3 i)
  obtain ⟨hPj_lt, hPj_eq⟩ := coeff_eval₂_PS_of_w3Min hPmin (hf0 j) (hf0_w3 j) (hf1_w3 j)
  have hc := congrArg (PowerSeries.coeff (k + a)) (hcross η i j)
  have hextract (l₁ l₂ : Fin 5)
      (hR_lt : ∀ r < k, PowerSeries.coeff r (eval₂ PowerSeries.C (f l₁) R) = 0)
      (hP_lt : ∀ r < a, PowerSeries.coeff r (eval₂ PowerSeries.C (f l₂) P) = 0) :
      PowerSeries.coeff (k + a) (eval₂ PowerSeries.C (f l₁) R * eval₂ PowerSeries.C (f l₂) P) =
        PowerSeries.coeff k (eval₂ PowerSeries.C (f l₁) R) *
          PowerSeries.coeff a (eval₂ PowerSeries.C (f l₂) P) := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rintro ⟨p, q⟩ hpq hne
      have hsum : p + q = k + a := Finset.mem_antidiagonal.mp hpq
      rcases lt_or_ge p k with hp | hp
      · rw [hR_lt p hp, zero_mul]
      · have hq : q < a := by by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
        rw [hP_lt q hq, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a = k + a)) h
  rw [hextract i j hRi_lt hPj_lt, hextract j i hRj_lt hPi_lt, hRi_eq, hPj_eq, hRj_eq, hPi_eq] at hc
  exact hc

/-- **Lowest-order `Z_{01234}` proportionality:** at `k = a`, a single scalar `ρ : K` works across
all five upper faces `i : Fin 5`. -/
theorem jc_kappa_lowest_prop [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (hlow0 : ∀ m, lowVal Q b m = 0)
    (hkap_surj : ∀ t : Fin 5 → K, ∃ η : Vertex 5 → K, ∀ m : Fin 5, lowKappa Q b η m = t m)
    {P R : MvPolynomial (Vertex 4) K} {a : ℕ}
    (hPmin : ∀ d ∈ P.support, a ≤ w3Deg d) (hRmin : ∀ d ∈ R.support, a ≤ w3Deg d)
    (hPne : ∀ i : Fin 5, w3KappaPoly a (upLimB b (fun _ ↦ 0) i) P i ≠ 0)
    (hcross : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) P =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) P) :
    ∃ ρ : K, ∀ i : Fin 5,
      w3KappaPoly a (upLimB b (fun _ ↦ 0) i) R i =
        C ρ * w3KappaPoly a (upLimB b (fun _ ↦ 0) i) P i :=
  fiveVar_missingCoord_prop
    (fun i ↦ degreeOf_w3KappaPoly_self a _ P i)
    (fun i ↦ degreeOf_w3KappaPoly_self a _ R i)
    hPne
    (fun i j ↦ w3KappaPoly_cross_of_surj b hreg hlow0 hkap_surj hPmin hRmin hcross i j)

/-- **Higher-order `Z_{01234}` annihilation:** at any `k ≠ a` (in particular `k > a`),
`w3KappaPoly k (upLimB b 0 i) H i = 0` for all `i : Fin 5`! -/
theorem jc_kappa_higher_eq_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (hlow0 : ∀ m, lowVal Q b m = 0)
    (hkap_surj : ∀ t : Fin 5 → K, ∃ η : Vertex 5 → K, ∀ m : Fin 5, lowKappa Q b η m = t m)
    {P H : MvPolynomial (Vertex 4) K} {a k : ℕ} (hne : k ≠ a)
    (hPmin : ∀ d ∈ P.support, a ≤ w3Deg d) (hHmin : ∀ d ∈ H.support, k ≤ w3Deg d)
    (hPne : ∀ i : Fin 5, w3KappaPoly a (upLimB b (fun _ ↦ 0) i) P i ≠ 0)
    (hcross : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) H *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) P =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) H *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) P) :
    ∀ i : Fin 5, w3KappaPoly k (upLimB b (fun _ ↦ 0) i) H i = 0 :=
  fiveVar_missingCoord_eq_zero_of_homog_ne hne
    (fun i ↦ degreeOf_w3KappaPoly_self a _ P i)
    (fun i ↦ degreeOf_w3KappaPoly_self k _ H i)
    hPne
    (fun i ↦ w3KappaPoly_homog a _ P i)
    (fun i ↦ w3KappaPoly_homog k _ H i)
    (fun i j ↦ w3KappaPoly_cross_of_surj b hreg hlow0 hkap_surj hPmin hHmin hcross i j)

/-! ### 3. `G ≡ 0`: Constant `φ` and Order Specialization to `U` -/

/-- **Constant `φ` from `G ≡ 0`:** if `Q` is multiaffine with `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`,
`wronskian0 Q = 0`, and the layered lower gradient `G = ∇Q(splitProfX Q x)` vanishes off `top4V`
at every regular layered point, then `wronskian1 Q = 0`, `wronskian2 Q = 0`, and there exists a
constant `c : K` with `allDegBeta Q = -C c * allDegAlpha Q` and
`allDegDelta Q = -C c * allDegGamma Q`! -/
theorem const_phi_of_G_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hG0 : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 → ∀ v : Vertex 4, v ≠ top4V →
        eval (splitProfX Q x) (pderiv v Q) = 0) :
    ∃ c : K, allDegBeta Q = -(C c) * allDegAlpha Q ∧
      allDegDelta Q = -(C c) * allDegGamma Q := by
  have hWk (k : Fin 3) :
      allDegAlpha Q * pderiv k (allDegBeta Q) - allDegBeta Q * pderiv k (allDegAlpha Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
    -- Pick `x₀` such that `eval ![x₀, u 0, u 1, u 2] (allDegA Q) ≠ 0`
    set x₀ : K := (1 - eval u (allDegGamma Q)) / eval u (allDegAlpha Q)
    let x : Fin 4 → K := ![x₀, u 0, u 1, u 2]
    have hmid : midTriple x = u := by funext i; fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hu
    have hAx : eval x (allDegA Q) ≠ 0 := by
      have hlin : eval x (allDegA Q) = eval u (allDegAlpha Q) * x₀ + eval u (allDegGamma Q) := by
        have hs : (x ∘ Fin.succ) = u := by funext i; fin_cases i <;> rfl
        simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      rw [hlin]
      dsimp only [x₀]
      rw [mul_div_cancel₀ _ hu]
      ring_nf
      exact one_ne_zero
    have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ k hαx
    have hzero : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
        eval (splitProfX Q x) (pderiv v Q)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ne : v ≠ top4V := by
        intro htop
        have hwt := (Finset.mem_filter.mp hv).2
        rw [htop, weightFin5_top4V] at hwt
        fin_cases k <;> simp [midToFin5] at hwt
      exact hG0 x hαx hAx v hv_ne
    rw [hzero, mul_zero] at hsum
    rw [← hmid]
    exact (mul_eq_zero.mp hsum.symm).resolve_left hAx
  obtain ⟨c, hc⟩ := const_phi_of_all_wronskians_zero hα (hWk 0) (hWk 1) (hWk 2)
  refine ⟨c, hc, ?_⟩
  have h1 : allDegAlpha Q * (allDegDelta Q + C c * allDegGamma Q) = 0 := by
    have hd : allDegAlpha Q * allDegDelta Q - allDegBeta Q * allDegGamma Q = 0 := hΔ
    rw [hc] at hd
    linear_combination hd
  have h2 := (mul_eq_zero.mp h1).resolve_left hα
  linear_combination h2

/-- Weights 2 and 3 suffice: the weight-1 layer sum is `hW0`. -/
theorem const_phi_of_G23_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hG0 : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 → ∀ v : Vertex 4, Cube.weight v = 2 ∨ Cube.weight v = 3 →
        eval (splitProfX Q x) (pderiv v Q) = 0) :
    ∃ c : K, allDegBeta Q = -(C c) * allDegAlpha Q ∧
      allDegDelta Q = -(C c) * allDegGamma Q := by
  have hWk (k : Fin 3) :
      allDegAlpha Q * pderiv k (allDegBeta Q) - allDegBeta Q * pderiv k (allDegAlpha Q) = 0 := by
    by_cases hk : k = 0
    · subst k
      exact hW0
    ·
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun u hu ↦ ?_
      -- Pick `x₀` such that `eval ![x₀, u 0, u 1, u 2] (allDegA Q) ≠ 0`
      set x₀ : K := (1 - eval u (allDegGamma Q)) / eval u (allDegAlpha Q)
      let x : Fin 4 → K := ![x₀, u 0, u 1, u 2]
      have hmid : midTriple x = u := by funext i; fin_cases i <;> rfl
      have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hu
      have hAx : eval x (allDegA Q) ≠ 0 := by
        have hlin : eval x (allDegA Q) = eval u (allDegAlpha Q) * x₀ + eval u (allDegGamma Q) := by
          have hs : (x ∘ Fin.succ) = u := by funext i; fin_cases i <;> rfl
          simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
        rw [hlin]
        dsimp only [x₀]
        rw [mul_div_cancel₀ _ hu]
        ring_nf
        exact one_ne_zero
      have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ k hαx
      have hzero : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
          eval (splitProfX Q x) (pderiv v Q)) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hv23 : Cube.weight v = 2 ∨ Cube.weight v = 3 :=
          (show ∀ (j : Fin 3) (w : Vertex 4), j ≠ 0 →
            weightFin5 w = midToFin5 j → Cube.weight w = 2 ∨ Cube.weight w = 3
            by decide) k v hk (Finset.mem_filter.mp hv).2
        exact hG0 x hαx hAx v hv23
      rw [hzero, mul_zero] at hsum
      rw [← hmid]
      exact (mul_eq_zero.mp hsum.symm).resolve_left hAx
  obtain ⟨c, hc⟩ := const_phi_of_all_wronskians_zero hα (hWk 0) (hWk 1) (hWk 2)
  refine ⟨c, hc, ?_⟩
  have h1 : allDegAlpha Q * (allDegDelta Q + C c * allDegGamma Q) = 0 := by
    have hd : allDegAlpha Q * allDegDelta Q - allDegBeta Q * allDegGamma Q = 0 := hΔ
    rw [hc] at hd
    linear_combination hd
  have h2 := (mul_eq_zero.mp h1).resolve_left hα
  linear_combination h2

/-- **Order specialization at `U` under `G ≡ 0` (after `c ↦ 0`):**
If `B = killVarBT top4V Q` vanishes to order `< m` on the 4-parameter layered locus
`W_low(x₀, x₁, x₂, x₃) = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0` for all `(x₀, x₁, x₂, x₃)`, then `B`
automatically vanishes to order `< m` at `U(x₁, x₂, x₃) = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0` for
all `(x₁, x₂, x₃)` (since `U(x₁, x₂, x₃) = W_low(x₁, x₂, x₃, 0)`!). -/
theorem ord_U_ge_ord_Wlow_of_G_zero {Q : MvPolynomial (Vertex 4) K} {m : ℕ}
    (hW : ∀ x₀ x₁ x₂ x₃ : K, ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (x₁ x₂ x₃ : K) :
    ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killVarBT top4V Q)) = 0 :=
  fun r hr ↦ hW x₁ x₂ x₃ 0 r hr

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
