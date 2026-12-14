module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank2AllDeg

/-!
# Bottom-Top Discriminant `botTopDisc P` & `s → ∞` Pole Expansion (All Degrees `d ≤ 16`)

This module provides the shared all-degree (`d ≤ 16`) infrastructure used to close both the
`n₀ = 0, R_bot = 0` Rank-1 subcase (`OneStepWorldIRank1AllDeg.lean`) and the entire Rank-0
branch (`OneStepWorldIRank0AllDeg.lean`) of World I:

1. **Bottom-Top Decomposition & Grand Identity (`botTop_grand_identity`, `botTopDisc_ne_zero`):**
   For every multiaffine `P : MvPolynomial (Vertex 4) K`, write
   `P = c₁₁ X_bot X_top + c₁₀ X_bot + c₀₁ X_top + c₀₀` with `c_ij ∈ K[mid4]` (independent of
   `bot4V` and `top4V`), and define `botTopDisc P := c₁₁ c₀₀ - c₁₀ c₀₁`.
   - `botTopC11 P * P = pderiv top4V P * pderiv bot4V P + botTopDisc P`.
   - For every `AllDegCandidate P`, `botTopDisc P ≠ 0` (immediate from `Irreducible P` + `FullSupport P`).
2. **Minimal Vanishing Order & Leading Homogeneous Part:**
   At any middle profile `m : Fin 3 → K`, `shiftPolyBT (midProf m) (botTopDisc P) ≠ 0` has a
   well-defined minimal total degree `r` and nonzero homogeneous leading part `homogPartBT r ...`.
3. **Exact `s → ∞` Lower-Face & Upper-Face Pole Expansion:**
   Parameterizing the free `x₀`-coordinate by `xShift0 P x s := update x 0 (s - γ / α)` (so
   `eval (xShift0 P x s) (allDegA P) = α * s`, while `midTriple`, `x4Val`, and `oneStepProfY`
   are 100% independent of `s`!), we define `infLowerZ`, `infUpSer`, `infUpASer`, `infUpBSer`,
   prove `genLowerZ P (xShift0 P x s) u j - infLowerZ P x u j = -Δ(lower_j) / (c₁₁(lower_j) * A_j(s))`,
   and extract exact `coeff n` formulas for `n < r`, `n = r`, and (at a full singular point `y`,
   `r ≥ 2`) `n = r + 1`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock singletonBlock_row_sub
   revVertex revInitVertex singInit revDirPoly revDirPoly_involutive
   eval_revDirPoly pderiv_revDirPoly degreeOf_revDirPoly isMultiAffine_revDirPoly
   revVertex_singV revVertex_lagW3 revVertex_involutive weight_revVertex
   consistent5_revDirPoly)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

section BotTopDisc

variable {K : Type*} [Field K]

theorem oneStepProfY_eq_weightFin5_bt (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : K) :
    oneStepProfY P x c = fun v ↦ ![x 1, x 2, x 3, x4Val P x, c] (weightFin5 v) := by
  funext v
  unfold oneStepProfY
  have hlt : weight v < 5 := Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)
  change ![x 1, x 2, x 3, x4Val P x, c] ⟨weight v, hlt⟩ =
    ![x 1, x 2, x 3, x4Val P x, c] (weightFin5 v)
  rfl

/-- Substitute `X v ↦ 0` in a multivariate polynomial. -/
def killVarBT {σ : Type*} [DecidableEq σ] (v : σ) (Q : MvPolynomial σ K) :
    MvPolynomial σ K :=
  eval₂ C (Function.update X v 0) Q

theorem eval₂_killVarBT {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (φ : K →+* R) (f : σ → R) (v : σ) (Q : MvPolynomial σ K) :
    eval₂ φ f (killVarBT v Q) = eval₂ φ (Function.update f v 0) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [killVarBT]
  | add p q hp hq => simp only [killVarBT, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w ih =>
    simp only [killVarBT, eval₂_mul, eval₂_X] at ih ⊢
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv, ih]

theorem eval_killVarBT {σ : Type*} [DecidableEq σ] (v : σ) (Q : MvPolynomial σ K) (f : σ → K) :
    MvPolynomial.eval f (killVarBT v Q) = MvPolynomial.eval (Function.update f v 0) Q :=
  eval₂_killVarBT (RingHom.id K) f v Q

theorem coeff_killVarBT {σ : Type*} [DecidableEq σ] (v : σ) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (killVarBT v Q).coeff m = if m v = 0 then Q.coeff m else 0 := by
  classical
  have hmon (s : σ →₀ ℕ) (a : K) :
      killVarBT v (monomial s a) = if s v = 0 then monomial s a else 0 := by
    unfold killVarBT
    rw [eval₂_monomial]
    by_cases hsv : s v = 0
    · rw [ite_eq_left hsv]
      have hprod : (s.prod fun w e ↦ (Function.update (X : σ → MvPolynomial σ K) v 0 w) ^ e) =
          s.prod fun w e ↦ X w ^ e := by
        refine Finsupp.prod_congr fun w hw ↦ ?_
        have hwv : w ≠ v := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hw hsv
        rw [update_of_ne hwv]
      rw [hprod, ← monomial_eq]
    · rw [ite_eq_right hsv]
      have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hsv
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, update_self, zero_pow hsv, zero_mul, mul_zero]
  conv_lhs => rw [Q.as_sum]
  rw [show killVarBT v (∑ s ∈ Q.support, monomial s (Q.coeff s)) =
      ∑ s ∈ Q.support, killVarBT v (monomial s (Q.coeff s)) by
    unfold killVarBT; rw [eval₂_sum]]
  rw [coeff_sum]
  by_cases hmv : m v = 0
  · rw [ite_eq_left hmv]
    by_cases hms : m ∈ Q.support
    · rw [Finset.sum_eq_single m]
      · rw [hmon, ite_eq_left hmv, coeff_monomial, ite_eq_left rfl]
      · intro s _ hsm
        rw [hmon]; split_ifs
        · rw [coeff_monomial, ite_eq_right hsm]
        · simp
      · intro hm; exact absurd hms hm
    · rw [show Q.coeff m = 0 from Classical.not_not.mp (by simpa [mem_support_iff] using hms)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s ≠ m := fun h ↦ hms (h ▸ hs)
      rw [hmon]; split_ifs
      · rw [coeff_monomial, ite_eq_right hsm]
      · simp
  · rw [ite_eq_right hmv]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hmon]; split_ifs with hsv
    · have hsm : s ≠ m := fun h ↦ hmv (h ▸ hsv)
      rw [coeff_monomial, ite_eq_right hsm]
    · simp

theorem degreeOf_killVarBT_self {σ : Type*} [DecidableEq σ] (v : σ) (Q : MvPolynomial σ K) :
    (killVarBT v Q).degreeOf v = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  have hne : (killVarBT v Q).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_killVarBT] at hne
  by_cases hmv : m v = 0
  · exact hmv.le
  · exact absurd (ite_eq_right hmv) hne

theorem degreeOf_killVarBT_le {σ : Type*} [DecidableEq σ] (v w : σ) (Q : MvPolynomial σ K) :
    (killVarBT v Q).degreeOf w ≤ Q.degreeOf w := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (killVarBT v Q).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_killVarBT] at hne
  have hQne : Q.coeff m ≠ 0 := by
    by_cases hmv : m v = 0
    · rwa [ite_eq_left hmv] at hne
    · exact absurd (ite_eq_right hmv) hne
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s w) (mem_support_iff.mpr hQne)

theorem pderiv_degreeOf_le_bt {σ : Type*} [DecidableEq σ] (u v : σ) (Q : MvPolynomial σ K) :
    (pderiv u Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (pderiv u Q).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hQne : Q.coeff (m + Finsupp.single u 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hle : ((m + Finsupp.single u 1 : σ →₀ ℕ) v) ≤ Q.support.sup (fun s ↦ s v) :=
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (mem_support_iff.mpr hQne)
  exact (Nat.le_add_right (m v) (Finsupp.single u 1 v)).trans hle

theorem degreeOf_pderiv_self_eq_zero_bt {σ : Type*} [DecidableEq σ] {v : σ}
    {Q : MvPolynomial σ K} (hMA : Q.degreeOf v ≤ 1) :
    (pderiv v Q).degreeOf v = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  have hne : (pderiv v Q).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hQne : Q.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hle : ((m + Finsupp.single v 1 : σ →₀ ℕ) v) ≤ 1 :=
    (monomial_le_degreeOf v (mem_support_iff.mpr hQne)).trans hMA
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

theorem pderiv_comm_bt {σ : Type*} [DecidableEq σ] (u v : σ) (Q : MvPolynomial σ K) :
    pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih, Pi.single_apply]
    split_ifs <;> simp_all <;> ring

theorem eq_killVarBT_add_X_mul_pderiv {σ : Type*} [DecidableEq σ] {v : σ}
    {Q : MvPolynomial σ K} (hdeg : Q.degreeOf v ≤ 1) :
    Q = killVarBT v Q + X v * pderiv v Q := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_killVarBT, mul_comm (X v), coeff_mul_X']
  by_cases hmv : m v = 0
  · have hnm : v ∉ m.support := Finsupp.notMem_support_iff.mpr hmv
    rw [ite_eq_left hmv, ite_eq_right hnm, add_zero]
  · have hm_mem : v ∈ m.support := Finsupp.mem_support_iff.mpr hmv
    have hle_s : Finsupp.single v 1 ≤ m := by
      intro w
      by_cases hwv : w = v
      · subst hwv; simp; omega
      · simp [hwv]
    have hsub : m - Finsupp.single v 1 + Finsupp.single v 1 = m := tsub_add_cancel_of_le hle_s
    rw [ite_eq_right hmv, zero_add, ite_eq_left hm_mem, coeff_pderiv, hsub]
    by_cases hm1 : m v = 1
    · have hsub0 : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) = 0 := by
        simp [Finsupp.tsub_apply, hm1]
      rw [hsub0]; simp
    · have hge2 : 2 ≤ m v := by omega
      have hQ0 : Q.coeff m = 0 := by
        by_contra hne
        have := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans hdeg
        omega
      rw [hQ0, zero_mul]

theorem eval₂_eq_of_degreeOf_zero_bt {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (φ : K →+* R) {Q : MvPolynomial σ K} {v : σ} (hdeg : Q.degreeOf v = 0)
    {f g : σ → R} (hfg : ∀ w, w ≠ v → f w = g w) :
    eval₂ φ f Q = eval₂ φ g Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  refine Finsupp.prod_congr fun w hw ↦ ?_
  have hwv : w ≠ v := fun h ↦ by
    subst h
    have h0 : s w = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf w hs).trans_eq hdeg)
    exact Finsupp.mem_support_iff.mp hw h0
  rw [hfg w hwv]

/-! ### Bottom-Top Decomposition and Grand Identity -/

def botTopC11 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  pderiv bot4V (pderiv top4V P)

def botTopC10 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  pderiv bot4V (killVarBT top4V P)

def botTopC01 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVarBT bot4V (pderiv top4V P)

def botTopC00 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVarBT bot4V (killVarBT top4V P)

/-- The bottom-top resultant/discriminant `Δ_{bot, top}(P) = c₁₁ c₀₀ - c₁₀ c₀₁ ∈ K[mid4]`. -/
def botTopDisc (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  botTopC11 P * botTopC00 P - botTopC10 P * botTopC01 P

theorem botTopC11_deg_bot_top {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (botTopC11 P).degreeOf bot4V = 0 ∧ (botTopC11 P).degreeOf top4V = 0 :=
  ⟨degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V)),
   Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))⟩

theorem botTopC10_deg_bot_top {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (botTopC10 P).degreeOf bot4V = 0 ∧ (botTopC10 P).degreeOf top4V = 0 :=
  ⟨degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V bot4V P).trans (hMA bot4V)),
   Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq (degreeOf_killVarBT_self top4V P))⟩

theorem botTopC01_deg_bot_top {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (botTopC01 P).degreeOf bot4V = 0 ∧ (botTopC01 P).degreeOf top4V = 0 :=
  ⟨degreeOf_killVarBT_self bot4V _,
   Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))⟩

theorem botTopC00_deg_bot_top (P : MvPolynomial (Vertex 4) K) :
    (botTopC00 P).degreeOf bot4V = 0 ∧ (botTopC00 P).degreeOf top4V = 0 :=
  ⟨degreeOf_killVarBT_self bot4V _,
   Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq (degreeOf_killVarBT_self top4V P))⟩

theorem botTopDisc_deg_bot_top {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (botTopDisc P).degreeOf bot4V = 0 ∧ (botTopDisc P).degreeOf top4V = 0 := by
  have h11 := botTopC11_deg_bot_top hMA
  have h10 := botTopC10_deg_bot_top hMA
  have h01 := botTopC01_deg_bot_top hMA
  have h00 := botTopC00_deg_bot_top P
  constructor
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le bot4V _ _).trans (max_le
      ((degreeOf_mul_le bot4V _ _).trans (by rw [h11.1, h00.1]))
      ((degreeOf_mul_le bot4V _ _).trans (by rw [h10.1, h01.1]))))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le
      ((degreeOf_mul_le top4V _ _).trans (by rw [h11.2, h00.2]))
      ((degreeOf_mul_le top4V _ _).trans (by rw [h10.2, h01.2]))))

theorem pderiv_top4V_eq_botTop {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    pderiv top4V P = botTopC01 P + X bot4V * botTopC11 P :=
  eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V))

theorem killVarBT_top4V_eq_botTop {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    killVarBT top4V P = botTopC00 P + X bot4V * botTopC10 P :=
  eq_killVarBT_add_X_mul_pderiv ((degreeOf_killVarBT_le top4V bot4V P).trans (hMA bot4V))

theorem pderiv_bot4V_eq_botTop {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    pderiv bot4V P = botTopC10 P + X top4V * botTopC11 P := by
  have hP : P = killVarBT top4V P + X top4V * pderiv top4V P :=
    eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hne : top4V ≠ bot4V := by decide
  conv_lhs => rw [hP]
  rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hne,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  rfl

/-- **Exact Grand Identity (ALL degrees `d ≤ 16`):**
`botTopC11 P * P = pderiv top4V P * pderiv bot4V P + botTopDisc P`. -/
theorem botTop_grand_identity {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    botTopC11 P * P = pderiv top4V P * pderiv bot4V P + botTopDisc P := by
  have hP : P = killVarBT top4V P + X top4V * pderiv top4V P :=
    eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  calc botTopC11 P * P
      = botTopC11 P * (killVarBT top4V P + X top4V * pderiv top4V P) := by rw [← hP]
    _ = botTopC11 P * ((botTopC00 P + X bot4V * botTopC10 P) + X top4V * (botTopC01 P + X bot4V * botTopC11 P)) := by
        rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA]
    _ = (botTopC01 P + X bot4V * botTopC11 P) * (botTopC10 P + X top4V * botTopC11 P) +
        (botTopC11 P * botTopC00 P - botTopC10 P * botTopC01 P) := by ring
    _ = pderiv top4V P * pderiv bot4V P + botTopDisc P := by
        rw [← pderiv_top4V_eq_botTop hMA, ← pderiv_bot4V_eq_botTop hMA, botTopDisc]

/-- For any `AllDegCandidate P` (`Irreducible P`, `IsMultiAffine P`, `FullSupport P`),
`botTopDisc P ≠ 0`! -/
theorem botTopDisc_ne_zero {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    botTopDisc P ≠ 0 := by
  intro h0
  have hid := botTop_grand_identity h.multiAffine
  rw [h0, add_zero] at hid
  have hdvd : P ∣ pderiv top4V P * pderiv bot4V P := ⟨botTopC11 P, by linear_combination -hid⟩
  have hpderiv_ne (v : Vertex 4) : pderiv v P ≠ 0 := by
    intro hp0
    have hdeg0 : P.degreeOf v = 0 := by
      have hP := eq_killVarBT_add_X_mul_pderiv (h.multiAffine v)
      rw [hp0, mul_zero, add_zero] at hP
      rw [hP]; exact degreeOf_killVarBT_self v P
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport v) hdeg0
  rcases h.irreducible.prime.dvd_or_dvd hdvd with ⟨R, hR⟩ | ⟨R, hR⟩
  · have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hpderiv_ne top4V)
    have hdeg : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (h.multiAffine top4V)
    rw [hR, degreeOf_mul_eq h.irreducible.ne_zero hRne] at hdeg
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport top4V) (Nat.eq_zero_of_add_eq_zero_right hdeg)
  · have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hpderiv_ne bot4V)
    have hdeg : (pderiv bot4V P).degreeOf bot4V = 0 := degreeOf_pderiv_self_eq_zero_bt (h.multiAffine bot4V)
    rw [hR, degreeOf_mul_eq h.irreducible.ne_zero hRne] at hdeg
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport bot4V) (Nat.eq_zero_of_add_eq_zero_right hdeg)

/-! ### Evaluation of `botTopC11`, `botTopC10`, `botTopDisc` on Layer Profiles -/

/-- Middle-layer profile on `Vertex 4` with `0` at `bot4V` and `top4V`, and `m 0, m 1, m 2` on
weights 1, 2, 3. -/
def midProf (m : Fin 3 → K) : Vertex 4 → K :=
  fun v ↦ ![0, m 0, m 1, m 2, 0] (weightFin5 v)

theorem splitProfX_eq_midProf_of_ne (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {v : Vertex 4} (hb : v ≠ bot4V) (ht : v ≠ top4V) :
    splitProfX P x v = midProf (midTriple x) v := by
  rw [congrFun (splitProfX_eq_weightFin5 P x) v, midProf]
  have hw0 : weightFin5 v ≠ 0 := fun h0 ↦ hb ((weightFin5_eq_zero_iff v).mp h0)
  have hw4 : weightFin5 v ≠ 4 := fun h4 ↦ ht ((weightFin5_eq_four_iff v).mp h4)
  generalize hk : weightFin5 v = k
  rw [hk] at hw0 hw4
  fin_cases k
  · exact absurd rfl hw0
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hw4

theorem eval_allDegA_eq (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    MvPolynomial.eval x (allDegA P) =
      MvPolynomial.eval (midTriple x) (allDegAlpha P) * x 0 +
      MvPolynomial.eval (midTriple x) (allDegGamma P) := by
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_X, eval_rename, hmid]

theorem eval_botTopC11_splitProfX {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) :
    MvPolynomial.eval (splitProfX P x) (botTopC11 P) = MvPolynomial.eval (midTriple x) (allDegAlpha P) := by
  have h1 := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V))
    (splitProfX P x) 1
  have h0 := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V))
    (splitProfX P x) 0
  have hup (t : K) : update (splitProfX P x) bot4V t = splitProfX P (update x 0 t) := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; rw [update_self, congrFun (splitProfX_eq_weightFin5 P _) bot4V, weightFin5_bot4V]; simp
    · rw [update_of_ne hv, congrFun (splitProfX_eq_weightFin5 P x) v,
        congrFun (splitProfX_eq_weightFin5 P (update x 0 t)) v]
      have hmid : midTriple (update x 0 t) = midTriple x := by funext i; fin_cases i <;> rfl
      have hx4 : x4Val P (update x 0 t) = x4Val P x := by unfold x4Val; rw [hmid]
      rw [hx4]
      have hw0 : weightFin5 v ≠ 0 := fun h ↦ hv ((weightFin5_eq_zero_iff v).mp h)
      generalize hk : weightFin5 v = k
      rw [hk] at hw0
      fin_cases k
      · exact absurd rfl hw0
      · rfl
      · rfl
      · rfl
      · rfl
  have h0' : MvPolynomial.eval (update (splitProfX P x) bot4V 0) (pderiv top4V P) =
      MvPolynomial.eval (midTriple x) (allDegGamma P) := by
    rw [hup 0, eval_pderiv_top4V_splitProfX hMA, eval_allDegA_eq]
    have hmid0 : midTriple (update x 0 0) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [hmid0, update_self, mul_zero, zero_add]
  rw [hup 1, eval_pderiv_top4V_splitProfX hMA, eval_allDegA_eq, h0'] at h1
  have hmid1 : midTriple (update x 0 1) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid1, update_self] at h1
  unfold botTopC11
  linear_combination -h1

theorem eval_botTopC10_splitProfX {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval (splitProfX P x) (botTopC10 P) =
      -(x4Val P x * MvPolynomial.eval (midTriple x) (allDegAlpha P)) := by
  have _ := hΔ
  have h1 := congrArg (MvPolynomial.eval (splitProfX P x)) (pderiv_bot4V_eq_botTop hMA)
  rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hα, map_add, map_mul, eval_X,
    eval_botTopC11_splitProfX hMA] at h1
  have htop : splitProfX P x top4V = x4Val P x := by
    rw [congrFun (splitProfX_eq_weightFin5 P x) top4V, weightFin5_top4V]; rfl
  rw [htop] at h1
  linear_combination -h1

theorem eval_botTopDisc_splitProfX {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval (splitProfX P x) (botTopDisc P) = 0 := by
  have h := congrArg (MvPolynomial.eval (splitProfX P x)) (botTop_grand_identity hMA)
  rw [map_mul, map_add, map_mul, eval_splitProfX_eq_zero hMA hΔ hα, mul_zero,
    eval_pderiv_bot4V_splitProfX_eq_zero hMA hα, mul_zero, zero_add] at h
  exact h.symm

/-! ### Minimal Vanishing Order & Leading Homogeneous Part of `botTopDisc P` -/

/-- Homogeneous part of total degree `d` of a multivariate polynomial. -/
def homogPartBT {σ : Type*} [DecidableEq σ] (d : ℕ) (Q : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ s ∈ Q.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = d), monomial s (Q.coeff s)

theorem coeff_homogPartBT {σ : Type*} [DecidableEq σ] (d : ℕ) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (homogPartBT d Q).coeff m = if m.sum (fun _ e ↦ e) = d then Q.coeff m else 0 := by
  classical
  unfold homogPartBT
  rw [coeff_sum]
  by_cases hmd : m.sum (fun _ e ↦ e) = d
  · rw [ite_eq_left hmd]
    by_cases hms : m ∈ Q.support
    · rw [Finset.sum_eq_single m]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro s _ hsm; rw [coeff_monomial, ite_eq_right hsm]
      · intro hm; exact absurd (Finset.mem_filter.mpr ⟨hms, hmd⟩) hm
    · rw [show Q.coeff m = 0 from Classical.not_not.mp (by simpa [mem_support_iff] using hms)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s ≠ m := fun h ↦ hms (h ▸ (Finset.mem_filter.mp hs).1)
      rw [coeff_monomial, ite_eq_right hsm]
  · rw [ite_eq_right hmd]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsd : s.sum (fun _ e ↦ e) = d := (Finset.mem_filter.mp hs).2
    have hsm : s ≠ m := fun h ↦ hmd (h ▸ hsd)
    rw [coeff_monomial, ite_eq_right hsm]

theorem homogPartBT_isHomogeneous {σ : Type*} [DecidableEq σ] (d : ℕ) (Q : MvPolynomial σ K) :
    (homogPartBT d Q).IsHomogeneous d := by
  intro m hm
  rw [coeff_homogPartBT] at hm
  by_contra hne
  have hne' : m.sum (fun _ e ↦ e) ≠ d := by
    intro heq; apply hne
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using heq
  exact hm (ite_eq_right hne')

theorem exists_homogPartBT_ne_zero {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    ∃ d : ℕ, homogPartBT d Q ≠ 0 := by
  classical
  have hne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  obtain ⟨m, hm⟩ := hne
  refine ⟨m.sum (fun _ e ↦ e), fun h0 ↦ ?_⟩
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) h0
  rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
  exact mem_support_iff.mp hm hc

/-- Shifted polynomial `Q(X + C base)`. -/
def shiftPolyBT {σ : Type*} [DecidableEq σ] (base : σ → K) (Q : MvPolynomial σ K) :
    MvPolynomial σ K :=
  eval₂ C (fun v ↦ X v + C (base v)) Q

theorem shiftPolyBT_inv {σ : Type*} [DecidableEq σ] (base : σ → K) (Q : MvPolynomial σ K) :
    eval₂ C (fun v ↦ X v - C (base v)) (shiftPolyBT base Q) = Q := by
  unfold shiftPolyBT
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C] at ih ⊢
    rw [ih]; ring

theorem shiftPolyBT_ne_zero {σ : Type*} [DecidableEq σ] (base : σ → K) {Q : MvPolynomial σ K}
    (hQ : Q ≠ 0) : shiftPolyBT base Q ≠ 0 := by
  intro h0
  apply hQ
  have hcomp := shiftPolyBT_inv base Q
  rw [h0, eval₂_zero] at hcomp
  exact hcomp.symm

theorem eval₂_PS_eq_shiftPolyBT {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K)
    (base : σ → K) (δ : σ → PowerSeries K) :
    eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (base v) + δ v) Q =
      eval₂ PowerSeries.C δ (shiftPolyBT base Q) := by
  unfold shiftPolyBT
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C] at ih ⊢
    rw [ih, add_comm]

theorem degreeOf_shiftPolyBT_eq_zero {σ : Type*} [DecidableEq σ] (base : σ → K)
    {Q : MvPolynomial σ K} {v : σ} (hdeg : Q.degreeOf v = 0) :
    (shiftPolyBT base Q).degreeOf v = 0 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [Q.as_sum]
  rw [eval₂_sum]
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_))
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le v _ _).trans ?_
  refine Nat.le_of_eq (Finset.sum_eq_zero fun w hw ↦ ?_)
  have hwv : w ≠ v := fun h ↦ by
    subst h
    have h0 : s w = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf w hs).trans_eq hdeg)
    exact Finsupp.mem_support_iff.mp hw h0
  refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le v _ _).trans ?_)
  have h0 : (X w + C (base w) : MvPolynomial σ K).degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le
      (by rw [degreeOf_X, ite_eq_right hwv.symm]) (by rw [degreeOf_C])))
  rw [h0, mul_zero]

theorem degreeOf_homogPartBT_le {σ : Type*} [DecidableEq σ] (d : ℕ) (v : σ) (Q : MvPolynomial σ K) :
    (homogPartBT d Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (homogPartBT d Q).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_homogPartBT] at hne
  have hQne : Q.coeff m ≠ 0 := by
    by_cases hmd : m.sum (fun _ e ↦ e) = d
    · rwa [ite_eq_left hmd] at hne
    · exact absurd (ite_eq_right hmd) hne
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (mem_support_iff.mpr hQne)

/-- Key Taylor order lemma: if `Q` has `homogPartBT k Q = 0` for all `k < r`, and `δ v` has
`coeff 0 (δ v) = 0` for all `v`, then `eval₂ PowerSeries.C δ Q` vanishes at orders `n < r`, and at
order `r` equals `eval (fun v ↦ coeff 1 (δ v)) (homogPartBT r Q)`! -/
theorem coeff_eval₂_PS_of_minOrder {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Q : MvPolynomial σ K} {r : ℕ} (hvan : ∀ k < r, homogPartBT k Q = 0)
    {δ : σ → PowerSeries K} (hδ0 : ∀ v : σ, PowerSeries.coeff 0 (δ v) = 0) :
    (∀ n < r, PowerSeries.coeff n (eval₂ PowerSeries.C δ Q) = 0) ∧
    PowerSeries.coeff r (eval₂ PowerSeries.C δ Q) =
      MvPolynomial.eval (fun v ↦ PowerSeries.coeff 1 (δ v)) (homogPartBT r Q) := by
  classical
  have hpow_lt (f : PowerSeries K) (hf0 : PowerSeries.coeff 0 f = 0) :
      ∀ (e n : ℕ), n < e → PowerSeries.coeff n (f ^ e) = 0 := by
    intro e
    induction e with
    | zero => intro n hn; omega
    | succ e ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hf0, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  have hpow_eq (f : PowerSeries K) (hf0 : PowerSeries.coeff 0 f = 0) :
      ∀ e : ℕ, PowerSeries.coeff e (f ^ e) = (PowerSeries.coeff 1 f) ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (e, 1)]
      · rw [ih]
      · intro ab hab hne
        have hsum : ab.1 + ab.2 = e + 1 := Finset.mem_antidiagonal.mp hab
        by_cases hb0 : ab.2 = 0
        · rw [hb0, hf0, mul_zero]
        · have ha : ab.1 < e := by
            rcases ab with ⟨a, b⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne
            omega
          rw [hpow_lt f hf0 e ab.1 ha, zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hprod_lt (S : Finset σ) (s : σ →₀ ℕ) :
      ∀ n < ∑ v ∈ S, s v, PowerSeries.coeff n (∏ v ∈ S, (δ v) ^ s v) = 0 := by
    induction S using Finset.induction_on with
    | empty => intro n hn; simp at hn
    | insert a S ha ih =>
      intro n hn
      rw [Finset.sum_insert ha] at hn
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < s a
      · rw [hpow_lt (δ a) (hδ0 a) (s a) ab.1 h1, zero_mul]
      · rw [ih ab.2 (by omega), mul_zero]
  have hprod_eq (S : Finset σ) (s : σ →₀ ℕ) :
      PowerSeries.coeff (∑ v ∈ S, s v) (∏ v ∈ S, (δ v) ^ s v) =
        ∏ v ∈ S, (PowerSeries.coeff 1 (δ v)) ^ s v := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul,
        Finset.sum_eq_single (s a, ∑ v ∈ S, s v)]
      · rw [hpow_eq (δ a) (hδ0 a) (s a), ih]
      · intro ab hab hne
        have hsum : ab.1 + ab.2 = s a + ∑ v ∈ S, s v := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < s a
        · rw [hpow_lt (δ a) (hδ0 a) (s a) ab.1 h1, zero_mul]
        · have h2 : ab.2 < ∑ v ∈ S, s v := by
            rcases ab with ⟨x, y⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne
            omega
          rw [hprod_lt S s ab.2 h2, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hge_r : ∀ s ∈ Q.support, r ≤ s.sum (fun _ e ↦ e) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) (hvan (s.sum (fun _ e ↦ e)) hlt)
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  have heval_sum : eval₂ PowerSeries.C δ Q =
      ∑ s ∈ Q.support, PowerSeries.C (Q.coeff s) * ∏ v ∈ s.support, (δ v) ^ s v := by
    conv_lhs => rw [Q.as_sum]
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [eval₂_monomial, Finsupp.prod]
  constructor
  · intro n hn
    rw [heval_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [PowerSeries.coeff_C_mul]
    have hlt : n < ∑ v ∈ s.support, s v := lt_of_lt_of_le hn (hge_r s hs)
    rw [hprod_lt s.support s n hlt, mul_zero]
  · rw [heval_sum, map_sum]
    unfold homogPartBT
    rw [map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun s ↦ s.sum (fun _ e ↦ e) = r)]
    have hrest : ∑ s ∈ Q.support.filter (fun s ↦ ¬ s.sum (fun _ e ↦ e) = r),
        PowerSeries.coeff r (PowerSeries.C (Q.coeff s) * ∏ v ∈ s.support, (δ v) ^ s v) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hge := hge_r s (Finset.mem_filter.mp hs).1
      have hne := (Finset.mem_filter.mp hs).2
      have hlt : r < ∑ v ∈ s.support, s v := by
        change r < s.sum (fun _ e ↦ e); omega
      rw [PowerSeries.coeff_C_mul, hprod_lt s.support s r hlt, mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : ∑ v ∈ s.support, s v = r := (Finset.mem_filter.mp hs).2
    rw [PowerSeries.coeff_C_mul, ← hsr, hprod_eq s.support s, eval_monomial, Finsupp.prod]

/-! ### Exact `s → ∞` Parameterization `xShift0` and `infLowerZ` Pole Expansion -/

/-- Parameterize the free `x₀` coordinate so `eval (xShift0 P x s) (allDegA P) = α * s`,
leaving `midTriple`, `x4Val`, and `oneStepProfY` 100% independent of `s`. -/
def xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) : Fin 4 → K :=
  Function.update x 0 (s - MvPolynomial.eval (midTriple x) (allDegGamma P) /
    MvPolynomial.eval (midTriple x) (allDegAlpha P))

theorem midTriple_xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) :
    midTriple (xShift0 P x s) = midTriple x := by
  funext i; fin_cases i <;> rfl

theorem x4Val_xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) :
    x4Val P (xShift0 P x s) = x4Val P x := by
  unfold x4Val; rw [midTriple_xShift0]

theorem shift4Val_xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) :
    shift4Val P (xShift0 P x s) = shift4Val P x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact x4Val_xShift0 P x s

theorem oneStepProfY_xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s c : K) :
    oneStepProfY P (xShift0 P x s) c = oneStepProfY P x c := by
  rw [oneStepProfY_eq_weightFin5_bt, oneStepProfY_eq_weightFin5_bt, x4Val_xShift0]
  rfl

theorem eval_allDegA_xShift0 (P : MvPolynomial (Vertex 4) K) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) (s : K) :
    MvPolynomial.eval (xShift0 P x s) (allDegA P) =
      MvPolynomial.eval (midTriple x) (allDegAlpha P) * s := by
  rw [eval_allDegA_eq, midTriple_xShift0, xShift0, update_self]
  field_simp [hα]; ring

/-- Lower-face `Vertex 4`-indexed power series assignment for a formal curve `u`. -/
def lowerCurveSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) (v : Vertex 4) : PowerSeries K :=
  if hv : v ≠ top4V then
    PowerSeries.C (oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) +
      u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩
  else 0

theorem oneStepBg5_xShift0_eq (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K)
    (M : Cube.InitialVertex 4) (hM : weight M.val ≠ 0) :
    oneStepBg5 P (xShift0 P x s) M = oneStepBg5 P x M := by
  unfold oneStepBg5
  rw [x4Val_xShift0]
  have hlt : weight M.val < 4 := M.property
  generalize hk : (⟨weight M.val, by omega⟩ : Fin 5) = k
  have hkval : k.val = weight M.val := congrArg Fin.val hk.symm
  have hk0 : k ≠ 0 := fun h ↦ hM (by rw [← hkval, h]; rfl)
  have hk4 : k ≠ 4 := fun h ↦ by have : k.val = 4 := congrArg Fin.val h; omega
  fin_cases k
  · exact absurd rfl hk0
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hk4

theorem lowerCurveSer_eq_of_ne_bot_top (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) (s : K)
    {v : Vertex 4} (hb : v ≠ bot4V) (ht : v ≠ top4V) :
    lowerCurveSer P (xShift0 P x s) u j v = lowerCurveSer P x u j v := by
  unfold lowerCurveSer
  rw [dite_eq_left ht, dite_eq_left ht]
  congr 2
  have hwt : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
  have hne0 : weight (Fin.insertNth j false v : Vertex 5) ≠ 0 := by
    rw [hwt j v]
    intro h0; exact hb ((weightFin5_eq_zero_iff v).mp (Fin.ext h0))
  exact oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth j false v, lower4_of_ne_top j ht⟩ hne0

private theorem eval₂_eval₂_C {σ τ R : Type*} [CommSemiring R]
    (φ : K →+* R) (f : σ → MvPolynomial τ K) (g : τ → R) (Q : MvPolynomial σ K) :
    eval₂ φ g (eval₂ C f Q) = eval₂ φ (fun v ↦ eval₂ φ g (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X] at ih ⊢; rw [ih]

theorem eval₂_lowerA4_eq_pderiv_top4V [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K) (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) :
    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerA4 (polyFn P) j) =
      eval₂ PowerSeries.C (lowerCurveSer P x u j) (pderiv top4V P) := by
  have hpoly : lowerA4 (polyFn P) j =
      eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0)
        (pderiv top4V P) := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
    have hs : slope4 (polyFn P) (lower4 y j) = MvPolynomial.eval (lower4 y j) (pderiv top4V P) := by
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y j) 1
      have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y j) 0
      unfold slope4 polyFn
      linear_combination h1 - h0
    rw [hs]
    change eval₂ (RingHom.id K) (lower4 y j) (pderiv top4V P) =
      eval₂ (RingHom.id K) y (eval₂ C _ (pderiv top4V P))
    rw [eval₂_eval₂_C]
    congr 1
    funext v
    by_cases hv : v ≠ top4V
    · simp only [dite_eq_left hv, eval₂_X, lower4, ext0, lower4_of_ne_top j hv, dite_true]
    · push Not at hv; subst hv
      have hw4 : ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
        have : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4 := by decide
        have := this j; omega
      simp [lower4, ext0, hw4]
  rw [hpoly, eval₂_eval₂_C]
  congr 1
  funext v
  unfold lowerCurveSer
  by_cases hv : v ≠ top4V
  · simp [hv]
  · simp [hv]

theorem eval₂_lowerB4_eq_killVarBT_top4V [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K) (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) :
    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerB4 (polyFn P) j) =
      eval₂ PowerSeries.C (lowerCurveSer P x u j) (killVarBT top4V P) := by
  have hpoly : lowerB4 (polyFn P) j =
      eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0)
        (killVarBT top4V P) := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_lowerB4 (multiAffine4_polyFn hMA)]
    unfold polyFn
    have hlow_top : update (lower4 y j) top4V 0 = lower4 y j := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have hw4 : ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
          have : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4 := by decide
          have := this j; omega
        simp [lower4, ext0, hw4]
      · rw [update_of_ne hv]
    rw [← hlow_top, ← eval_killVarBT top4V P (lower4 y j)]
    change eval₂ (RingHom.id K) (lower4 y j) (killVarBT top4V P) =
      eval₂ (RingHom.id K) y (eval₂ C _ (killVarBT top4V P))
    rw [eval₂_eval₂_C]
    congr 1
    funext v
    by_cases hv : v ≠ top4V
    · simp only [dite_eq_left hv, eval₂_X, lower4, ext0, lower4_of_ne_top j hv, dite_true]
    · push Not at hv; subst hv
      have hw4 : ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
        have : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4 := by decide
        have := this j; omega
      simp [lower4, ext0, hw4]
  rw [hpoly, eval₂_eval₂_C]
  congr 1
  funext v
  unfold lowerCurveSer
  by_cases hv : v ≠ top4V
  · simp [hv]
  · simp [hv]

/-- The `s → ∞` limit of the lower-face power series solve: `Z_j^{inf} = -c₁₀(lower_j) / c₁₁(lower_j)`,
which is **100% independent of `x 0` (hence of `s`)**! -/
def infLowerZ (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) : PowerSeries K :=
  -(eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopC10 P)) *
    (eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopC11 P))⁻¹

/-- The `s → ∞` limit of `genUpSer`. -/
def infUpSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) (c : K) (v : Vertex 4) : PowerSeries K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
    PowerSeries.C (oneStepBg5 P x ⟨Fin.insertNth i true v, h⟩) + u ⟨Fin.insertNth i true v, h⟩
  else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
    infLowerZ P x u (missCoord (Fin.insertNth i true v))
  else PowerSeries.C c

/-- The `s → ∞` limit of `genUpBSer`. -/
def infUpBSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) (c : K) : PowerSeries K :=
  eval₂ PowerSeries.C (infUpSer P x u i c) P

/-- The `s → ∞` limit of `genUpASer`. -/
def infUpASer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) : PowerSeries K :=
  eval₂ PowerSeries.C (infUpSer P x u i 0) (pderiv top4V P)

theorem coeff_zero_eval₂_PS_bt {σ : Type*} (f : σ → PowerSeries K) (Q : MvPolynomial σ K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C f Q) =
      MvPolynomial.eval (fun w ↦ PowerSeries.coeff 0 (f w)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, ih, map_mul, eval_X]

theorem coeff_zero_eval₂_lowerCurveSer {Q : MvPolynomial (Vertex 4) K}
    (hdegTop : Q.degreeOf top4V = 0)
    (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (lowerCurveSer P x u j) Q) =
      MvPolynomial.eval (splitProfX P x) Q := by
  rw [coeff_zero_eval₂_PS_bt]
  refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdegTop fun v hv ↦ ?_
  unfold lowerCurveSer
  rw [dite_eq_left hv, map_add, PowerSeries.coeff_zero_C, hu0, add_zero,
    oneStepBg5, congrFun (splitProfX_eq_weightFin5 P x) v]
  have hwt : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
  congr 1; exact Fin.ext (hwt j v)

theorem coeff_zero_infLowerZ {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    PowerSeries.coeff 0 (infLowerZ P x u j) = x4Val P x := by
  unfold infLowerZ
  set f11 := eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopC11 P)
  set f10 := eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopC10 P)
  have hc11 : PowerSeries.coeff 0 f11 = MvPolynomial.eval (midTriple x) (allDegAlpha P) := by
    rw [coeff_zero_eval₂_lowerCurveSer (botTopC11_deg_bot_top hMA).2 P x hu0 j,
      eval_botTopC11_splitProfX hMA]
  have hc10 : PowerSeries.coeff 0 f10 = -(x4Val P x * MvPolynomial.eval (midTriple x) (allDegAlpha P)) := by
    rw [coeff_zero_eval₂_lowerCurveSer (botTopC10_deg_bot_top hMA).2 P x hu0 j,
      eval_botTopC10_splitProfX hMA hΔ hα]
  have hmul : f11 * f11⁻¹ = 1 := PowerSeries.mul_inv_cancel f11
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hc11]; exact hα)
  have hinv0 : PowerSeries.coeff 0 f11⁻¹ = (MvPolynomial.eval (midTriple x) (allDegAlpha P))⁻¹ := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hc11] at h0
    field_simp [hα]; linear_combination h0
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_neg,
    ← PowerSeries.coeff_zero_eq_constantCoeff, hc10, hinv0]
  field_simp [hα]

private theorem frac_sub_alg {R : Type*} [CommRing R]
    (c11 c10 c01 c00 x A B c11i Ai : R)
    (hA : A = c01 + x * c11) (hB : B = c00 + x * c10)
    (h11 : c11 * c11i = 1) (hAi : A * Ai = 1) :
    -B * Ai - -c10 * c11i = -(c11 * c00 - c10 * c01) * c11i * Ai := by
  have h1 : c11 * B - c10 * A = c11 * c00 - c10 * c01 := by rw [hA, hB]; ring
  calc -B * Ai - -c10 * c11i
      = (-B * (c11 * c11i)) * Ai + (c10 * (A * Ai)) * c11i := by rw [h11, hAi]; ring
    _ = -(c11 * B - c10 * A) * c11i * Ai := by ring
    _ = -(c11 * c00 - c10 * c01) * c11i * Ai := by rw [h1]

theorem eval₂_PS_eq_of_degreeOf_two_zero_bt {σ : Type*} [DecidableEq σ]
    {Q : MvPolynomial σ K} {v₁ v₂ : σ}
    (hdeg₁ : Q.degreeOf v₁ = 0) (hdeg₂ : Q.degreeOf v₂ = 0)
    {f g : σ → PowerSeries K} (hfg : ∀ w, w ≠ v₁ → w ≠ v₂ → f w = g w) :
    eval₂ PowerSeries.C f Q = eval₂ PowerSeries.C g Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  refine Finsupp.prod_congr fun w hw ↦ ?_
  have hw1 : w ≠ v₁ := fun h ↦ by
    subst h
    have h0 : s w = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf w hs).trans_eq hdeg₁)
    exact Finsupp.mem_support_iff.mp hw h0
  have hw2 : w ≠ v₂ := fun h ↦ by
    subst h
    have h0 : s w = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf w hs).trans_eq hdeg₂)
    exact Finsupp.mem_support_iff.mp hw h0
  rw [hfg w hw1 hw2]

/-- **Exact `PowerSeries` Difference Identity (`genLowerZ - infLowerZ`):** -/
theorem genLowerZ_xShift0_sub_infLowerZ [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {s : K} (hs : s ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    genLowerZ P (xShift0 P x s) u j - infLowerZ P x u j =
      -(eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopDisc P)) *
        (eval₂ PowerSeries.C (lowerCurveSer P x u j) (botTopC11 P))⁻¹ *
        (eval₂ PowerSeries.C (lowerCurveSer P (xShift0 P x s) u j) (pderiv top4V P))⁻¹ := by
  let xs := xShift0 P x s
  let f := lowerCurveSer P x u j
  let fs := lowerCurveSer P xs u j
  have heq_deg {Q : MvPolynomial (Vertex 4) K} (hb : Q.degreeOf bot4V = 0) (ht : Q.degreeOf top4V = 0) :
      eval₂ PowerSeries.C fs Q = eval₂ PowerSeries.C f Q :=
    eval₂_PS_eq_of_degreeOf_two_zero_bt hb ht (fun w hwb hwt ↦
      lowerCurveSer_eq_of_ne_bot_top P x u j s hwb hwt)
  set c11 := eval₂ PowerSeries.C f (botTopC11 P)
  set c10 := eval₂ PowerSeries.C f (botTopC10 P)
  set c01 := eval₂ PowerSeries.C f (botTopC01 P)
  set c00 := eval₂ PowerSeries.C f (botTopC00 P)
  set A_s := eval₂ PowerSeries.C fs (pderiv top4V P)
  set B_s := eval₂ PowerSeries.C fs (killVarBT top4V P)
  have hA_eq : A_s = c01 + fs bot4V * c11 := by
    dsimp only [A_s, c01, c11]
    rw [pderiv_top4V_eq_botTop hMA, eval₂_add, eval₂_mul, eval₂_X,
      heq_deg (botTopC01_deg_bot_top hMA).1 (botTopC01_deg_bot_top hMA).2,
      heq_deg (botTopC11_deg_bot_top hMA).1 (botTopC11_deg_bot_top hMA).2]
  have hB_eq : B_s = c00 + fs bot4V * c10 := by
    dsimp only [B_s, c00, c10]
    rw [killVarBT_top4V_eq_botTop hMA, eval₂_add, eval₂_mul, eval₂_X,
      heq_deg (botTopC00_deg_bot_top P).1 (botTopC00_deg_bot_top P).2,
      heq_deg (botTopC10_deg_bot_top hMA).1 (botTopC10_deg_bot_top hMA).2]
  have hDisc : eval₂ PowerSeries.C f (botTopDisc P) = c11 * c00 - c10 * c01 := by
    simp [botTopDisc, c11, c10, c01, c00]
  have hc11_0 : PowerSeries.coeff 0 c11 = MvPolynomial.eval (midTriple x) (allDegAlpha P) := by
    dsimp only [c11, f]
    rw [coeff_zero_eval₂_lowerCurveSer (botTopC11_deg_bot_top hMA).2 P x hu0 j,
      eval_botTopC11_splitProfX hMA]
  have hA_0 : PowerSeries.coeff 0 A_s = MvPolynomial.eval (midTriple x) (allDegAlpha P) * s := by
    dsimp only [A_s, fs, xs]
    rw [coeff_zero_eval₂_lowerCurveSer (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) P (xShift0 P x s) hu0 j,
      eval_pderiv_top4V_splitProfX hMA, eval_allDegA_xShift0 P hα s]
  have hc11_inv : c11 * c11⁻¹ = 1 := PowerSeries.mul_inv_cancel c11
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hc11_0]; exact hα)
  have hA_inv : A_s * A_s⁻¹ = 1 := PowerSeries.mul_inv_cancel A_s
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA_0]; exact mul_ne_zero hα hs)
  have hgen : genLowerZ P xs u j = -B_s * A_s⁻¹ := by
    unfold genLowerZ
    rw [eval₂_lowerA4_eq_pderiv_top4V hMA, eval₂_lowerB4_eq_killVarBT_top4V hMA]
  have hinf : infLowerZ P x u j = -c10 * c11⁻¹ := rfl
  rw [hgen, hinf, hDisc]
  exact frac_sub_alg c11 c10 c01 c00 (fs bot4V) A_s B_s c11⁻¹ A_s⁻¹ hA_eq hB_eq hc11_inv hA_inv

/-- **Exact Order-`< r` and Order-`r` Pole Formula for `genLowerZ` at `xShift0 P x s`:** -/
theorem coeff_genLowerZ_xShift0_le_r [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {r : ℕ} (hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {s : K} (hs : s ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    let D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let u_low : Vertex 4 → K := fun v ↦
      if hv : v ≠ top4V then PowerSeries.coeff 1 (u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0
    (∀ n < r, PowerSeries.coeff n (genLowerZ P (xShift0 P x s) u j) =
      PowerSeries.coeff n (infLowerZ P x u j)) ∧
    PowerSeries.coeff r (genLowerZ P (xShift0 P x s) u j) =
      PowerSeries.coeff r (infLowerZ P x u j) -
        s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ * MvPolynomial.eval u_low D_r := by
  intro D_r u_low
  have hdiff := genLowerZ_xShift0_sub_infLowerZ hMA hα hs hu0 j
  set f := lowerCurveSer P x u j
  set Δ_ps := eval₂ PowerSeries.C f (botTopDisc P)
  set c11 := eval₂ PowerSeries.C f (botTopC11 P)
  set A_s := eval₂ PowerSeries.C (lowerCurveSer P (xShift0 P x s) u j) (pderiv top4V P)
  let δ : Vertex 4 → PowerSeries K := fun v ↦
    if hv : v ≠ top4V then u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0
  have hδ0 (v : Vertex 4) : PowerSeries.coeff 0 (δ v) = 0 := by
    dsimp only [δ]; split_ifs <;> simp [hu0]
  have hδ1 (v : Vertex 4) : PowerSeries.coeff 1 (δ v) = u_low v := by
    dsimp only [δ, u_low]; split_ifs <;> simp
  have hΔ_eq : Δ_ps = eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (midProf (midTriple x) v) + δ v) (botTopDisc P) := by
    dsimp only [Δ_ps, f]
    have hdeg := botTopDisc_deg_bot_top hMA
    refine eval₂_PS_eq_of_degreeOf_two_zero_bt hdeg.1 hdeg.2 fun v hvb hvt ↦ ?_
    dsimp only [lowerCurveSer, δ]
    rw [dite_eq_left hvt, dite_eq_left hvt]
    congr 2
    have hbg : oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hvt⟩ = splitProfX P x v := by
      unfold oneStepBg5; rw [congrFun (splitProfX_eq_weightFin5 P x) v]
      have hwt : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
      congr 1; exact Fin.ext (hwt j v)
    rw [hbg, splitProfX_eq_midProf_of_ne P x hvb hvt]
  rw [eval₂_PS_eq_shiftPolyBT] at hΔ_eq
  obtain ⟨hΔ_lt, hΔ_r⟩ := coeff_eval₂_PS_of_minOrder hvan hδ0
  rw [← hΔ_eq] at hΔ_lt hΔ_r
  have hΔ_r' : PowerSeries.coeff r Δ_ps = MvPolynomial.eval u_low D_r := by
    rw [hΔ_r]; exact congrArg (fun g ↦ MvPolynomial.eval g D_r) (funext hδ1)
  set α := MvPolynomial.eval (midTriple x) (allDegAlpha P)
  have hc11_inv0 : PowerSeries.coeff 0 c11⁻¹ = α⁻¹ := by
    have hc11_0 : PowerSeries.coeff 0 c11 = α := by
      dsimp only [c11, f, α]
      rw [coeff_zero_eval₂_lowerCurveSer (botTopC11_deg_bot_top hMA).2 P x hu0 j,
        eval_botTopC11_splitProfX hMA]
    have hmul := PowerSeries.mul_inv_cancel c11 (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hc11_0]; exact hα)
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hc11_0] at h0
    field_simp [hα]; linear_combination h0
  have hA_inv0 : PowerSeries.coeff 0 A_s⁻¹ = (α * s)⁻¹ := by
    have hA_0 : PowerSeries.coeff 0 A_s = α * s := by
      dsimp only [A_s, α]
      rw [coeff_zero_eval₂_lowerCurveSer (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) P (xShift0 P x s) hu0 j,
        eval_pderiv_top4V_splitProfX hMA, eval_allDegA_xShift0 P hα s]
    have hmul := PowerSeries.mul_inv_cancel A_s (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA_0]; exact mul_ne_zero hα hs)
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hA_0] at h0
    have hαs : α * s ≠ 0 := mul_ne_zero hα hs
    field_simp [hαs]; linear_combination h0
  set G := c11⁻¹ * A_s⁻¹
  have hG0 : PowerSeries.coeff 0 G = s⁻¹ * (α ^ 2)⁻¹ := by
    dsimp only [G]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hc11_inv0, hA_inv0]
    field_simp [hα, hs]
  have hdiff' : genLowerZ P (xShift0 P x s) u j - infLowerZ P x u j = -(Δ_ps * G) := by
    rw [hdiff, show -(Δ_ps * G) = -Δ_ps * c11⁻¹ * A_s⁻¹ by
      dsimp only [G]; ring]
  constructor
  · intro n hn
    have h0 := congrArg (PowerSeries.coeff n) hdiff'
    rw [map_sub, map_neg, PowerSeries.coeff_mul] at h0
    have hsum0 : ∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 Δ_ps * PowerSeries.coeff ab.2 G = 0 := by
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have h1 : ab.1 < r := by have := Finset.mem_antidiagonal.mp hab; omega
      rw [hΔ_lt ab.1 h1, zero_mul]
    rw [hsum0, neg_zero] at h0
    exact sub_eq_zero.mp h0
  · have h0 := congrArg (PowerSeries.coeff r) hdiff'
    rw [map_sub, map_neg, PowerSeries.coeff_mul, Finset.sum_eq_single (r, 0)] at h0
    · rw [hΔ_r', hG0] at h0
      linear_combination h0
    · intro ab hab hne
      have h1 : ab.1 < r := by
        rcases ab with ⟨a, b⟩
        have hsum := Finset.mem_antidiagonal.mp hab
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne
        omega
      rw [hΔ_lt ab.1 h1, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) h

/-- **General PowerSeries Perturbation Lemma (Order `≤ r`):** -/
theorem coeff_eval₂_PS_diff_le_r {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) {r : ℕ} (hr : 1 ≤ r)
    {f g : σ → PowerSeries K}
    (hlt : ∀ v : σ, ∀ n < r, PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v)) :
    (∀ n < r, PowerSeries.coeff n (eval₂ PowerSeries.C f Q) = PowerSeries.coeff n (eval₂ PowerSeries.C g Q)) ∧
    PowerSeries.coeff r (eval₂ PowerSeries.C f Q) - PowerSeries.coeff r (eval₂ PowerSeries.C g Q) =
      ∑ v : σ, MvPolynomial.eval (fun w ↦ PowerSeries.coeff 0 (g w)) (pderiv v Q) *
        (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    constructor
    · intro n _; simp
    · simp
  | add p q hp hq =>
    constructor
    · intro n hn; simp only [eval₂_add, map_add, hp.1 n hn, hq.1 n hn]
    · simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
      linear_combination hp.2 + hq.2
  | mul_X p v ih =>
    constructor
    · intro n hn
      simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      rw [ih.1 ab.1 (by omega), hlt v ab.2 (by omega)]
    · simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul]
      have hdiff_sum :
          (∑ ab ∈ Finset.antidiagonal r, PowerSeries.coeff ab.1 (eval₂ PowerSeries.C f p) * PowerSeries.coeff ab.2 (f v)) -
          (∑ ab ∈ Finset.antidiagonal r, PowerSeries.coeff ab.1 (eval₂ PowerSeries.C g p) * PowerSeries.coeff ab.2 (g v)) =
          (PowerSeries.coeff r (eval₂ PowerSeries.C f p) - PowerSeries.coeff r (eval₂ PowerSeries.C g p)) *
            PowerSeries.coeff 0 (g v) +
          PowerSeries.coeff 0 (eval₂ PowerSeries.C g p) * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
        rw [← Finset.sum_sub_distrib]
        have hmem1 : (r, 0) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (add_zero r)
        have hmem2 : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (zero_add r)
        have hne12 : (0, r) ≠ (r, 0) := fun h ↦ by
          have := congrArg Prod.fst h; dsimp at this; omega
        rw [← Finset.add_sum_erase _ _ hmem1,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, hmem2⟩)]
        have hmid0 : ∑ ab ∈ ((Finset.antidiagonal r).erase (r, 0)).erase (0, r),
            (PowerSeries.coeff ab.1 (eval₂ PowerSeries.C f p) * PowerSeries.coeff ab.2 (f v) -
             PowerSeries.coeff ab.1 (eval₂ PowerSeries.C g p) * PowerSeries.coeff ab.2 (g v)) = 0 := by
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hne2 := Finset.ne_of_mem_erase hab
          have hab1 := Finset.mem_of_mem_erase hab
          have hne1 := Finset.ne_of_mem_erase hab1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab1)
          have ha_lt : ab.1 < r := by
            rcases ab with ⟨a, b⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne1; omega
          have hb_lt : ab.2 < r := by
            rcases ab with ⟨a, b⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne2; omega
          rw [ih.1 ab.1 ha_lt, hlt v ab.2 hb_lt, sub_self]
        rw [hmid0, add_zero, ih.1 0 (by omega), hlt v 0 (by omega)]
        ring
      rw [hdiff_sum, ih.2, coeff_zero_eval₂_PS_bt g p]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
        add_mul, Finset.sum_add_distrib, Pi.single_apply]
      rw [Finset.sum_mul, add_comm]
      congr 1
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hwv; simp [Ne.symm hwv]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      · refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- **General PowerSeries Perturbation Lemma (Order `r + 1` for `r ≥ 2`):** -/
theorem coeff_eval₂_PS_diff_r_succ {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) {r : ℕ} (hr : 2 ≤ r)
    {f g : σ → PowerSeries K}
    (hlt : ∀ v : σ, ∀ n < r, PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v)) :
    PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C f Q) - PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C g Q) =
      (∑ v : σ, MvPolynomial.eval (fun w ↦ PowerSeries.coeff 0 (g w)) (pderiv v Q) *
        (PowerSeries.coeff (r + 1) (f v) - PowerSeries.coeff (r + 1) (g v))) +
      (∑ v : σ, (∑ w : σ, MvPolynomial.eval (fun w' ↦ PowerSeries.coeff 0 (g w')) (pderiv w (pderiv v Q)) *
        PowerSeries.coeff 1 (g w)) * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) := by
  classical
  let g₀ : σ → K := fun w ↦ PowerSeries.coeff 0 (g w)
  have hr1 : 1 ≤ r := by omega
  have hc1 (p : MvPolynomial σ K) :
      PowerSeries.coeff 1 (eval₂ PowerSeries.C g p) =
        ∑ w : σ, MvPolynomial.eval g₀ (pderiv w p) * PowerSeries.coeff 1 (g w) :=
    coeff_one_eval₂_PS_w1 p g
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    linear_combination hp + hq
  | mul_X p v ih =>
    obtain ⟨hp_lt, hp_r⟩ := coeff_eval₂_PS_diff_le_r p hr1 hlt
    have hdiff_sum :
        PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C f (p * X v)) -
        PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C g (p * X v)) =
        (PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C f p) - PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C g p)) *
          PowerSeries.coeff 0 (g v) +
        PowerSeries.coeff 0 (eval₂ PowerSeries.C g p) * (PowerSeries.coeff (r + 1) (f v) - PowerSeries.coeff (r + 1) (g v)) +
        (PowerSeries.coeff r (eval₂ PowerSeries.C f p) - PowerSeries.coeff r (eval₂ PowerSeries.C g p)) *
          PowerSeries.coeff 1 (g v) +
        PowerSeries.coeff 1 (eval₂ PowerSeries.C g p) * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
      simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
      let S0 := Finset.antidiagonal (r + 1)
      have hm1 : (r + 1, 0) ∈ S0 := Finset.mem_antidiagonal.mpr (add_zero _)
      have hm2 : (0, r + 1) ∈ S0.erase (r + 1, 0) :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
          Finset.mem_antidiagonal.mpr (zero_add _)⟩
      have hm3 : (r, 1) ∈ (S0.erase (r + 1, 0)).erase (0, r + 1) :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
            Finset.mem_antidiagonal.mpr (by omega)⟩⟩
      have hm4 : (1, r) ∈ ((S0.erase (r + 1, 0)).erase (0, r + 1)).erase (r, 1) :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
              Finset.mem_antidiagonal.mpr (by omega)⟩⟩⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        ← Finset.add_sum_erase _ _ hm3, ← Finset.add_sum_erase _ _ hm4]
      have hrest0 : ∑ ab ∈ (((S0.erase (r + 1, 0)).erase (0, r + 1)).erase (r, 1)).erase (1, r),
          (PowerSeries.coeff ab.1 (eval₂ PowerSeries.C f p) * PowerSeries.coeff ab.2 (f v) -
           PowerSeries.coeff ab.1 (eval₂ PowerSeries.C g p) * PowerSeries.coeff ab.2 (g v)) = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hne4 := Finset.ne_of_mem_erase hab
        have h3 := Finset.mem_of_mem_erase hab
        have hne3 := Finset.ne_of_mem_erase h3
        have h2 := Finset.mem_of_mem_erase h3
        have hne2 := Finset.ne_of_mem_erase h2
        have h1 := Finset.mem_of_mem_erase h2
        have hne1 := Finset.ne_of_mem_erase h1
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase h1)
        rcases ab with ⟨a, b⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne1 hne2 hne3 hne4
        have ha : a < r := by omega
        have hb : b < r := by omega
        rw [hp_lt a ha, hlt v b hb, sub_self]
      rw [hrest0, add_zero, hp_lt 0 (by omega), hlt v 0 (by omega), hp_lt 1 (by omega), hlt v 1 (by omega)]
      ring
    have hpd1 (u : σ) : MvPolynomial.eval g₀ (pderiv u (p * X v)) =
        MvPolynomial.eval g₀ (pderiv u p) * g₀ v + (if v = u then MvPolynomial.eval g₀ p else 0) := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, Pi.single_apply]
      split_ifs <;> simp <;> ring
    have hpd2 (u w : σ) : MvPolynomial.eval g₀ (pderiv w (pderiv u (p * X v))) =
        MvPolynomial.eval g₀ (pderiv w (pderiv u p)) * g₀ v +
        (if v = w then MvPolynomial.eval g₀ (pderiv u p) else 0) +
        (if v = u then MvPolynomial.eval g₀ (pderiv w p) else 0) := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases hvu : v = u
      · rw [ite_eq_left hvu, ite_eq_left hvu, mul_one, map_add, Derivation.leibniz, pderiv_X]
        simp only [smul_eq_mul, Pi.single_apply, map_add, map_mul, eval_X]
        by_cases hvw : v = w
        · rw [ite_eq_left hvw, ite_eq_left hvw, map_one]; ring
        · rw [ite_eq_right hvw, ite_eq_right hvw, map_zero]; ring
      · rw [ite_eq_right hvu, ite_eq_right hvu, mul_zero, zero_add, Derivation.leibniz, pderiv_X]
        simp only [smul_eq_mul, Pi.single_apply, map_add, map_mul, eval_X]
        by_cases hvw : v = w
        · rw [ite_eq_left hvw, ite_eq_left hvw, map_one]; ring
        · rw [ite_eq_right hvw, ite_eq_right hvw, map_zero]; ring
    have hS1 : (∑ u : σ, MvPolynomial.eval g₀ (pderiv u (p * X v)) *
        (PowerSeries.coeff (r + 1) (f u) - PowerSeries.coeff (r + 1) (g u))) =
        (∑ u : σ, MvPolynomial.eval g₀ (pderiv u p) *
          (PowerSeries.coeff (r + 1) (f u) - PowerSeries.coeff (r + 1) (g u))) * g₀ v +
        MvPolynomial.eval g₀ p * (PowerSeries.coeff (r + 1) (f v) - PowerSeries.coeff (r + 1) (g v)) := by
      simp_rw [hpd1, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [Ne.symm huv]
        · intro h; exact absurd (Finset.mem_univ v) h
    have hS2 : (∑ u : σ, (∑ w : σ, MvPolynomial.eval g₀ (pderiv w (pderiv u (p * X v))) * PowerSeries.coeff 1 (g w)) *
        (PowerSeries.coeff r (f u) - PowerSeries.coeff r (g u))) =
        (∑ u : σ, (∑ w : σ, MvPolynomial.eval g₀ (pderiv w (pderiv u p)) * PowerSeries.coeff 1 (g w)) *
          (PowerSeries.coeff r (f u) - PowerSeries.coeff r (g u))) * g₀ v +
        (∑ u : σ, MvPolynomial.eval g₀ (pderiv u p) * (PowerSeries.coeff r (f u) - PowerSeries.coeff r (g u))) *
          PowerSeries.coeff 1 (g v) +
        (∑ w : σ, MvPolynomial.eval g₀ (pderiv w p) * PowerSeries.coeff 1 (g w)) *
          (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
      have hinner (u : σ) :
          (∑ w : σ, MvPolynomial.eval g₀ (pderiv w (pderiv u (p * X v))) * PowerSeries.coeff 1 (g w)) =
          (∑ w : σ, MvPolynomial.eval g₀ (pderiv w (pderiv u p)) * PowerSeries.coeff 1 (g w)) * g₀ v +
          MvPolynomial.eval g₀ (pderiv u p) * PowerSeries.coeff 1 (g v) +
          (if v = u then ∑ w : σ, MvPolynomial.eval g₀ (pderiv w p) * PowerSeries.coeff 1 (g w) else 0) := by
        simp_rw [hpd2, add_mul, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ by ring
          · rw [Finset.sum_eq_single v]
            · simp
            · intro w _ hwv; simp [Ne.symm hwv]
            · intro h; exact absurd (Finset.mem_univ v) h
        · split_ifs
          · rfl
          · simp
      simp_rw [hinner, add_mul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by ring
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [Ne.symm huv]
        · intro h; exact absurd (Finset.mem_univ v) h
    change PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C f (p * X v)) -
      PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C g (p * X v)) =
      (∑ u : σ, MvPolynomial.eval g₀ (pderiv u (p * X v)) *
        (PowerSeries.coeff (r + 1) (f u) - PowerSeries.coeff (r + 1) (g u))) +
      (∑ u : σ, (∑ w : σ, MvPolynomial.eval g₀ (pderiv w (pderiv u (p * X v))) *
        PowerSeries.coeff 1 (g w)) * (PowerSeries.coeff r (f u) - PowerSeries.coeff r (g u)))
    rw [hS1, hS2, hdiff_sum, ih, hp_r, coeff_zero_eval₂_PS_bt g p, hc1 p]
    ring

/-- **Exact Order-`r` Pole Formula for `genUpASer` at `xShift0 P x s`:** -/
theorem coeff_genUpASer_xShift0_le_r [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {s : K} (hs : s ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) :
    let D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    let u_low (j : Fin 5) : Vertex 4 → K := fun v ↦
      if hv : v ≠ top4V then PowerSeries.coeff 1 (u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0
    (∀ n < r, PowerSeries.coeff n (genUpASer P (xShift0 P x s) u i) =
      PowerSeries.coeff n (infUpASer P x u i)) ∧
    PowerSeries.coeff r (genUpASer P (xShift0 P x s) u i) =
      PowerSeries.coeff r (infUpASer P x u i) -
        s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, h1 (lagW3 q) * MvPolynomial.eval (u_low (i.succAbove q)) D_r := by
  intro D_r h1 u_low
  let f := genUpSer P (xShift0 P x s) u i 0
  let g := infUpSer P x u i 0
  have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hfg_lt (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v) := by
    dsimp only [f, g, genUpSer, infUpSer]
    split_ifs with hlt4 heq4
    · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by rw [hwt_true i v]; omega
      rw [oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 _).1 n hn
    · rfl
  have hfg_r (v : Vertex 4) :
      PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v) =
        if hw : weight v = 3 then
          -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)
        else 0 := by
    dsimp only [f, g, genUpSer, infUpSer]
    have hwt := hwt_true i v
    by_cases hw3 : weight v = 3
    · have hlt4 : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, dite_eq_left hw3]
      have hcr := (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 (missCoord (Fin.insertNth i true v))).2
      linear_combination hcr
    · rw [dite_eq_right hw3]
      have hle4 : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
      · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4,
          oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
      · have heq4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
  have hg0 : (fun w ↦ PowerSeries.coeff 0 (g w)) = oneStepProfY P x 0 := by
    funext w
    dsimp only [g, infUpSer]
    have hwt := hwt_true i w
    split_ifs with hlt4 heq4
    · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5,
        congrFun (oneStepProfY_eq_weightFin5_bt P x 0) w]
      have hwlt3 : weight w < 3 := by omega
      interval_cases hw : weight w
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 0 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 1 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 2 := Fin.ext hw
        rw [h1', h2']; rfl
    · rw [coeff_zero_infLowerZ hMA hΔ hα hu0, congrFun (oneStepProfY_eq_weightFin5_bt P x 0) w]
      have hw3 : weightFin5 w = 3 := Fin.ext (show weight w = 3 by omega)
      rw [hw3]; rfl
    · rw [PowerSeries.coeff_zero_C, congrFun (oneStepProfY_eq_weightFin5_bt P x 0) w]
      have hle4 : weight w ≤ 4 := Cube.CountingCompletion.weight_le w
      have hw4 : weightFin5 w = 4 := Fin.ext (show weight w = 4 by omega)
      rw [hw4]; rfl
  obtain ⟨hA_lt, hA_r⟩ := coeff_eval₂_PS_diff_le_r (pderiv top4V P) hr hfg_lt
  constructor
  · exact hA_lt
  · rw [hg0] at hA_r
    have hmiss_all : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
    have hsum_w3 :
        (∑ v : Vertex 4, h1 v * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
        -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, h1 (lagW3 q) * MvPolynomial.eval (u_low (i.succAbove q)) D_r) := by
      have hfilt : (∑ v : Vertex 4, h1 v * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3),
            h1 v * (-(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
              MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hfg_r v]; split_ifs <;> simp
      rw [hfilt]
      have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3) =
          Finset.image lagW3 Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        revert v; decide
      have hinj : Function.Injective lagW3 := by decide
      rw [hset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmiss_all i q]; ring
    change PowerSeries.coeff r (eval₂ PowerSeries.C f (pderiv top4V P)) =
      PowerSeries.coeff r (eval₂ PowerSeries.C g (pderiv top4V P)) - _
    linear_combination hA_r + hsum_w3

/-- **Order-`(r+1)` Pole Formula for `genUpBSer` at a Full Singular Point `y` (`r ≥ 2`):** -/
theorem coeff_genUpBSer_xShift0_le_r_succ [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    {c : K} (hsing : ∀ v : Vertex 4, MvPolynomial.eval (oneStepProfY P x c) (pderiv v P) = 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {s : K} (hs : s ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) :
    let D_r := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))
    let y := oneStepProfY P x c
    let u_low (j : Fin 5) : Vertex 4 → K := fun v ↦
      if hv : v ≠ top4V then PowerSeries.coeff 1 (u ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0
    (∀ n ≤ r, PowerSeries.coeff n (genUpBSer P (xShift0 P x s) u i c) =
      PowerSeries.coeff n (infUpBSer P x u i c)) ∧
    PowerSeries.coeff (r + 1) (genUpBSer P (xShift0 P x s) u i c) =
      PowerSeries.coeff (r + 1) (infUpBSer P x u i c) -
        s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4,
            (∑ v : Vertex 4, MvPolynomial.eval y (pderiv v (pderiv (lagW3 q) P)) *
              PowerSeries.coeff 1 (infUpSer P x u i c v)) *
            MvPolynomial.eval (u_low (i.succAbove q)) D_r := by
  intro D_r y u_low
  let f := genUpSer P (xShift0 P x s) u i c
  let g := infUpSer P x u i c
  have hr1 : 1 ≤ r := by omega
  have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hfg_lt (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v) := by
    dsimp only [f, g, genUpSer, infUpSer]
    split_ifs with hlt4 heq4
    · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by rw [hwt_true i v]; omega
      rw [oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 _).1 n hn
    · rfl
  have hfg_r (v : Vertex 4) :
      PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v) =
        if hw : weight v = 3 then
          -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
            MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)
        else 0 := by
    dsimp only [f, g, genUpSer, infUpSer]
    have hwt := hwt_true i v
    by_cases hw3 : weight v = 3
    · have hlt4 : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, dite_eq_left hw3]
      have hcr := (coeff_genLowerZ_xShift0_le_r hMA hα hvan hs hu0 (missCoord (Fin.insertNth i true v))).2
      linear_combination hcr
    · rw [dite_eq_right hw3]
      have hle4 : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4
      · have hne0 : weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4,
          oneStepBg5_xShift0_eq P x s ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
      · have heq4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
  have hg0 : (fun w ↦ PowerSeries.coeff 0 (g w)) = y := by
    funext w
    dsimp only [g, y, infUpSer]
    have hwt := hwt_true i w
    split_ifs with hlt4 heq4
    · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero, oneStepBg5,
        congrFun (oneStepProfY_eq_weightFin5_bt P x c) w]
      have hwlt3 : weight w < 3 := by omega
      interval_cases hw : weight w
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 1 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 0 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 2 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 1 := Fin.ext hw
        rw [h1', h2']; rfl
      · have h1' : (⟨weight (Fin.insertNth i true w : Vertex 5), by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hwt])
        have h2' : weightFin5 w = 2 := Fin.ext hw
        rw [h1', h2']; rfl
    · rw [coeff_zero_infLowerZ hMA hΔ hα hu0, congrFun (oneStepProfY_eq_weightFin5_bt P x c) w]
      have hw3 : weightFin5 w = 3 := Fin.ext (show weight w = 3 by omega)
      rw [hw3]; rfl
    · rw [PowerSeries.coeff_zero_C, congrFun (oneStepProfY_eq_weightFin5_bt P x c) w]
      have hle4 : weight w ≤ 4 := Cube.CountingCompletion.weight_le w
      have hw4 : weightFin5 w = 4 := Fin.ext (show weight w = 4 by omega)
      rw [hw4]; rfl
  constructor
  · intro n hn
    obtain ⟨hlt', hr'⟩ := coeff_eval₂_PS_diff_le_r P hr1 hfg_lt
    rcases lt_or_eq_of_le hn with hlt_n | hEq
    · exact hlt' n hlt_n
    · rw [hEq]
      rw [hg0] at hr'
      have h0 : ∑ v : Vertex 4, MvPolynomial.eval y (pderiv v P) * (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [hsing v, zero_mul]
      rw [h0] at hr'
      exact sub_eq_zero.mp hr'
  · have hr1' := coeff_eval₂_PS_diff_r_succ P hr hfg_lt
    rw [hg0] at hr1'
    have hsing0 : ∑ v : Vertex 4, MvPolynomial.eval y (pderiv v P) *
        (PowerSeries.coeff (r + 1) (f v) - PowerSeries.coeff (r + 1) (g v)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hsing v, zero_mul]
    rw [hsing0, zero_add] at hr1'
    have hmiss_all : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
    have hsum_w3 :
        (∑ v : Vertex 4, (∑ w : Vertex 4, MvPolynomial.eval y (pderiv w (pderiv v P)) * PowerSeries.coeff 1 (g w)) *
          (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
        -(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4,
            (∑ w : Vertex 4, MvPolynomial.eval y (pderiv w (pderiv (lagW3 q) P)) * PowerSeries.coeff 1 (g w)) *
            MvPolynomial.eval (u_low (i.succAbove q)) D_r) := by
      have hfilt : (∑ v : Vertex 4, (∑ w : Vertex 4, MvPolynomial.eval y (pderiv w (pderiv v P)) * PowerSeries.coeff 1 (g w)) *
            (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3),
            (∑ w : Vertex 4, MvPolynomial.eval y (pderiv w (pderiv v P)) * PowerSeries.coeff 1 (g w)) *
            (-(s⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
              MvPolynomial.eval (u_low (missCoord (Fin.insertNth i true v))) D_r)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hfg_r v]; split_ifs <;> simp
      rw [hfilt]
      have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3) =
          Finset.image lagW3 Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        revert v; decide
      have hinj : Function.Injective lagW3 := by decide
      rw [hset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmiss_all i q]; ring
    change PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C f P) =
      PowerSeries.coeff (r + 1) (eval₂ PowerSeries.C g P) - _
    linear_combination hr1' + hsum_w3

end BotTopDisc

end IntegrableSystems.BHCC.GlobalO1Branch2

end
